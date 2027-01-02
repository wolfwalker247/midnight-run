/* Midnight Run - PSP edition (v0.4)
 * All art is built in code at start-up (meshes, textures, font), so no data files are needed.
 */
#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspctrl.h>
#include <pspgu.h>
#include <pspgum.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

PSP_MODULE_INFO("MidnightRun", 0, 1, 0);
PSP_MAIN_THREAD_ATTR(THREAD_ATTR_USER | THREAD_ATTR_VFPU);

#define RGB(r,g,b) (0xff000000u | ((unsigned)(b) << 16) | ((unsigned)(g) << 8) | (unsigned)(r))
#define RGBA(r,g,b,a) (((unsigned)(a) << 24) | ((unsigned)(b) << 16) | ((unsigned)(g) << 8) | (unsigned)(r))
#define WHITE 0xffffffffu
#define FOG RGB(52,50,96)
#define PI 3.14159265f
#define NRIV 3
#define TRACK_LEN 3000.0f     /* the standard road */
#define NTRAF 10
#define NPICK 6
#define NKIND 5           /* traffic body styles */

typedef struct { unsigned int c; float x, y, z; } Vtx;
typedef struct { float u, v; unsigned int c; float x, y, z; } TVtx;
typedef struct { float s, x, v; unsigned int col; int hit; } Car;
typedef struct { float x, y, z; } V3;
typedef struct { int first, count; } Mesh;

#define CFMT (GU_COLOR_8888 | GU_VERTEX_32BITF)
#define TFMT (GU_TEXTURE_32BITF | GU_COLOR_8888 | GU_VERTEX_32BITF)

static unsigned int __attribute__((aligned(16))) list[262144];
static int running = 1;

static float clampf(float v, float a, float b) { return v < a ? a : v > b ? b : v; }
static float lerpf(float a, float b, float t) { return a + (b - a) * t; }
static unsigned int hash(int n) { unsigned int h = (unsigned int)n * 2654435761u; h ^= h >> 15; h *= 2246822519u; return h ^ (h >> 13); }
static float frand(int n) { return (hash(n) & 0xffff) / 65535.0f; }
static unsigned int mixc(unsigned int a, unsigned int b, float t) {
    int i; unsigned int o = 0;
    for (i = 0; i < 32; i += 8) o |= (unsigned)lerpf((float)((a >> i) & 255), (float)((b >> i) & 255), t) << i;
    return o;
}
static unsigned int scalec(unsigned int c, float k) {
    float r = (c & 255) * k, g = ((c >> 8) & 255) * k, b = ((c >> 16) & 255) * k;
    return RGBA(r > 255 ? 255 : (int)r, g > 255 ? 255 : (int)g, b > 255 ? 255 : (int)b, c >> 24);
}

/* ---------- system ---------- */
static int exitCb(int a, int b, void *c) { (void)a; (void)b; (void)c; running = 0; return 0; }
static int cbThread(SceSize n, void *p) {
    (void)n; (void)p;
    sceKernelRegisterExitCallback(sceKernelCreateCallback("exit", exitCb, NULL));
    sceKernelSleepThreadCB();
    return 0;
}
static void initGu(void) {
    sceGuInit();
    sceGuStart(GU_DIRECT, list);
    sceGuDrawBuffer(GU_PSM_8888, (void *)0, 512);
    sceGuDispBuffer(480, 272, (void *)0x88000, 512);
    sceGuDepthBuffer((void *)0x110000, 512);
    sceGuOffset(2048 - 240, 2048 - 136);
    sceGuViewport(2048, 2048, 480, 272);
    sceGuDepthRange(65535, 0);
    sceGuScissor(0, 0, 480, 272);
    sceGuEnable(GU_SCISSOR_TEST);
    sceGuDepthFunc(GU_GEQUAL);
    sceGuEnable(GU_CLIP_PLANES);
    sceGuShadeModel(GU_SMOOTH);
    sceGuEnable(GU_DITHER);
    sceGuFinish();
    sceGuSync(0, 0);
    sceDisplayWaitVblankStart();
    sceGuDisplay(GU_TRUE);
}

/* =====================================================================
 * Textures
 * ===================================================================== */
typedef struct { int w, h, levels; unsigned int *mip[6]; } Tex;
static unsigned int __attribute__((aligned(16))) texMem[240000];
static int texUsed;
static unsigned int *texAlloc(int words) {
    unsigned int *p = texMem + texUsed;
    texUsed += (words + 3) & ~3;
    return p;
}
/* the PSP reads textures far faster when stored in 16-byte x 8-row blocks */
static void swizzle(unsigned int *dst, const unsigned int *src, int w, int h) {
    int bx, by, y;
    for (by = 0; by < h / 8; by++)
        for (bx = 0; bx < w / 4; bx++)
            for (y = 0; y < 8; y++, dst += 4) memcpy(dst, src + (by * 8 + y) * w + bx * 4, 16);
}
static unsigned int work[256 * 256], half[128 * 128];
/* takes the picture in work[], builds smaller copies for the distance */
static void texMake(Tex *t, int w, int h, int levels) {
    int l, x, y, i;
    t->w = w; t->h = h; t->levels = levels;
    for (l = 0; l < levels; l++) {
        t->mip[l] = texAlloc(w * h);
        swizzle(t->mip[l], work, w, h);
        if (l + 1 == levels) break;
        for (y = 0; y < h / 2; y++)
            for (x = 0; x < w / 2; x++) {
                unsigned int a = work[y * 2 * w + x * 2], b = work[y * 2 * w + x * 2 + 1],
                             c = work[(y * 2 + 1) * w + x * 2], d = work[(y * 2 + 1) * w + x * 2 + 1], o = 0;
                for (i = 0; i < 32; i += 8)
                    o |= ((((a >> i) & 255) + ((b >> i) & 255) + ((c >> i) & 255) + ((d >> i) & 255)) / 4) << i;
                half[y * (w / 2) + x] = o;
            }
        w /= 2; h /= 2;
        memcpy(work, half, w * h * 4);
    }
}
static void texUse(const Tex *t) {
    int l;
    sceGuEnable(GU_TEXTURE_2D);
    sceGuTexMode(GU_PSM_8888, t->levels - 1, 0, 1);
    for (l = 0; l < t->levels; l++) sceGuTexImage(l, t->w >> l, t->h >> l, t->w >> l, t->mip[l]);
    sceGuTexFunc(GU_TFX_MODULATE, GU_TCC_RGBA);
    sceGuTexFilter(t->levels > 1 ? GU_LINEAR_MIPMAP_NEAREST : GU_LINEAR, GU_LINEAR);
    sceGuTexWrap(GU_REPEAT, GU_REPEAT);
    sceGuTexScale(1, 1);
    sceGuTexOffset(0, 0);
    sceGuTexFlush();
}
static void texOff(void) { sceGuDisable(GU_TEXTURE_2D); }

static float vnoise(float u, float v, int n) { /* tiling value noise */
    float x = u * n, y = v * n;
    int i = (int)x, j = (int)y;
    float a = x - i, b = y - j, f = a * a * (3 - 2 * a), g = b * b * (3 - 2 * b);
#define Q(p,q) frand((((q) % n) * 977 + ((p) % n)) ^ (n * 7919))
    return lerpf(lerpf(Q(i, j), Q(i + 1, j), f), lerpf(Q(i, j + 1), Q(i + 1, j + 1), f), g);
#undef Q
}

static Tex texRoad, texSand, texGlow, texShadow, texFont, texTuft, texSign[3], texRock;

/* ---------- stroke font: rounded, anti-aliased, made at start-up ----------
 * points are (x 0..4, y 0..a) pairs; capitals sit on y 0..8, small letters on 3..8 */
typedef struct { char ch; const char *s; } Glyph;
static const Glyph GLYPHS[] = {
    {'%',"40 08,00 01 11 10 00,37 38 48 47 37"}, {'$',"41 30 10 01 03 14 34 45 47 38 18 07,20 29"}, {'\'',"20 22"},
    {'A',"08 20 48,15 35"}, {'B',"00 08 38 47 45 34 04,00 30 41 43 34"}, {'C',"41 30 10 01 07 18 38 47"},
    {'D',"00 08 28 46 42 20 00"}, {'E',"40 00 08 48,04 34"}, {'F',"40 00 08,04 34"}, {'G',"41 30 10 01 07 18 38 47 44 24"},
    {'H',"00 08,40 48,04 44"}, {'I',"10 30,20 28,18 38"}, {'J',"40 46 38 18 07"}, {'K',"00 08,40 04 48"}, {'L',"00 08 48"},
    {'M',"08 00 24 40 48"}, {'N',"08 00 48 40"}, {'O',"10 30 41 47 38 18 07 01 10"}, {'P',"08 00 30 41 43 34 04"},
    {'Q',"10 30 41 47 38 18 07 01 10,26 48"}, {'R',"08 00 30 41 43 34 04,24 48"}, {'S',"41 30 10 01 03 14 34 45 47 38 18 07"},
    {'T',"00 40,20 28"}, {'U',"00 07 18 38 47 40"}, {'V',"00 28 40"}, {'W',"00 18 23 38 40"}, {'X',"00 48,40 08"},
    {'Y',"00 24 40,24 28"}, {'Z',"00 40 08 48"},
    {'a',"13 33 44 48,45 15 06 07 18 38 47"}, {'b',"00 08,04 13 33 44 47 38 18 07"}, {'c',"44 33 13 04 07 18 38 47"},
    {'d',"40 48,44 33 13 04 07 18 38 47"}, {'e',"05 45 44 33 13 04 07 18 38 47"}, {'f',"40 30 21 28,03 43"},
    {'g',"44 33 13 04 06 17 37 46,43 49 3a 1a"}, {'h',"00 08,04 13 33 44 48"}, {'i',"23 28,20 20"}, {'j',"33 39 2a 1a,30 30"},
    {'k',"00 08,43 06 48,15 48"}, {'l',"10 20 27 38"}, {'m',"03 08,04 13 24 28,24 33 44 48"}, {'n',"03 08,04 13 33 44 48"},
    {'o',"13 33 44 47 38 18 07 04 13"}, {'p',"03 0a,04 13 33 44 47 38 18 07"}, {'q',"43 4a,44 33 13 04 07 18 38 47"},
    {'r',"03 08,05 23 33 44"}, {'s',"44 33 13 04 15 35 46 37 18 07"}, {'t',"20 27 38 48,03 43"}, {'u',"03 07 18 38 47,43 48"},
    {'v',"03 28 43"}, {'w',"03 18 25 38 43"}, {'x',"03 48,43 08"}, {'y',"03 26,43 1a"}, {'z',"03 43 08 48"},
    {'0',"10 30 41 47 38 18 07 01 10"}, {'1',"11 20 28,18 38"}, {'2',"01 10 30 41 43 08 48"},
    {'3',"00 40 23 33 44 47 38 18 07"}, {'4',"38 30 05 45"}, {'5',"40 00 03 33 44 47 38 18 07"},
    {'6',"30 10 01 07 18 38 47 45 34 04"}, {'7',"00 40 18"}, {'8',"10 30 41 43 34 14 03 01 10,14 05 07 18 38 47 45 34"},
    {'9',"44 14 03 01 10 30 41 47 38 18"}, {'.',"28 28"}, {':',"23 23,27 27"}, {'-',"14 34"}, {'!',"20 25,28 28"},
    {'/',"40 08"}, {'+',"22 26,04 44"},
};
#define NGLYPH ((int)(sizeof GLYPHS / sizeof GLYPHS[0]))
static unsigned char glyphIndex[128];
static float segDist(float px, float py, float ax, float ay, float bx, float by) {
    float dx = bx - ax, dy = by - ay, l = dx * dx + dy * dy;
    float t = l > 0 ? clampf(((px - ax) * dx + (py - ay) * dy) / l, 0, 1) : 0;
    dx = px - ax - dx * t; dy = py - ay - dy * t;
    return sqrtf(dx * dx + dy * dy);
}
static int hexv(char c) { return c >= 'a' ? c - 'a' + 10 : c - '0'; }
/* paint one glyph into a picture; (ox,oy) is the top left of the letter, sx/sy the grid size in pixels */
static void rasterGlyph(unsigned int *img, int stride, int x0, int y0, int cw, int ch,
                        const char *s, float ox, float oy, float sx, float sy, float rad, unsigned int col) {
    float cover[24 * 32];
    float lx = 0, ly = 0;
    int have = 0, x, y;
    memset(cover, 0, sizeof cover);
    while (*s) {
        float px, py;
        if (*s == ' ') { s++; continue; }
        if (*s == ',') { have = 0; s++; continue; }
        px = ox + hexv(s[0]) * sx; py = oy + hexv(s[1]) * sy; s += 2;
        if (have || *s == 0 || *s == ',') {
            if (!have) { lx = px; ly = py; }
            for (y = 0; y < ch; y++)
                for (x = 0; x < cw; x++) {
                    float a = clampf(rad + 0.5f - segDist(x + 0.5f, y + 0.5f, lx, ly, px, py), 0, 1);
                    if (a > cover[y * cw + x]) cover[y * cw + x] = a;
                }
        }
        lx = px; ly = py; have = 1;
    }
    for (y = 0; y < ch; y++)
        for (x = 0; x < cw; x++) {
            float a = cover[y * cw + x];
            unsigned int *d = &img[(y0 + y) * stride + x0 + x];
            if (a > 0) *d = mixc(*d, col, a) | 0xff000000u;
        }
}
#define CW 24
#define CH 32
static void makeFont(void) {
    int i;
    for (i = 0; i < 256 * 256; i++) work[i] = 0x00ffffffu;
    for (i = 0; i < NGLYPH; i++) {
        int x0 = (i % 10) * CW, y0 = (i / 10) * CH, x, y;
        static unsigned int tmp[CW * CH];
        memset(tmp, 0, sizeof tmp);
        rasterGlyph(tmp, CW, 0, 0, CW, CH, GLYPHS[i].s, 4.5f, 3.5f, 3.75f, 2.65f, 2.4f, WHITE);
        for (y = 0; y < CH; y++)
            for (x = 0; x < CW; x++) /* coverage goes to alpha, colour stays white */
                work[(y0 + y) * 256 + x0 + x] = 0x00ffffffu | ((tmp[y * CW + x] & 255) << 24);
        glyphIndex[(int)GLYPHS[i].ch] = i + 1;
    }
    texMake(&texFont, 256, 256, 1);
}
/* a roadside advert: two lines of lettering on a coloured board */
static void makeSign(Tex *t, unsigned int bg, const char *a, const char *b) {
    int x, y, line;
    for (y = 0; y < 64; y++)
        for (x = 0; x < 128; x++)
            work[y * 128 + x] = (x < 3 || x > 124 || y < 3 || y > 60) ? RGB(235,235,240) : mixc(bg, RGB(0,0,0), y / 150.0f);
    for (line = 0; line < 2; line++) {
        const char *s = line ? b : a;
        int n = strlen(s), i;
        float sc = line ? 1.6f : 2.4f, adv = 5.6f * sc, x0 = 64 - n * adv * 0.5f, y0 = line ? 38 : 9;
        for (i = 0; i < n; i++) {
            int g = glyphIndex[(int)s[i]];
            if (g) rasterGlyph(work, 128, (int)(x0 + i * adv), y0, 16, (int)(8 * sc) + 5, GLYPHS[g - 1].s, 2, 2, sc, sc, sc * 0.55f, WHITE);
        }
    }
    texMake(t, 128, 64, 3);
}

static void makeTextures(void) {
    int x, y;
    /* road: 14 m across, 16 m along */
    for (y = 0; y < 256; y++)
        for (x = 0; x < 256; x++) {
            float u = x / 256.0f, v = y / 256.0f, mx = u * 14 - 7, mz = v * 16;
            float grain = vnoise(u, v, 128) * 0.6f + vnoise(u, v, 61) * 0.4f, blot = vnoise(u, v, 7);
            float lane = fmodf(mx + 7, 3.5f), rut = fminf(fabsf(lane - 0.9f), fabsf(lane - 2.6f));
            float c = 50 + grain * 30 + blot * 16 - (rut < 0.45f ? (0.45f - rut) * 22 : 0);
            unsigned int col = RGB((int)c, (int)(c + 2), (int)(c + 14));
            float wear = 0.82f + vnoise(u, v, 90) * 0.3f;
            if ((fabsf(mx) < 0.09f || fabsf(fabsf(mx) - 3.5f) < 0.09f) && fmodf(mz, 8.0f) < 3.6f) col = scalec(RGB(222,224,232), wear);
            if (fabsf(mx - 6.65f) < 0.09f) col = scalec(RGB(222,224,232), wear);
            if (fabsf(mx + 6.65f) < 0.09f) col = scalec(RGB(250,188,44), wear);
            work[y * 256 + x] = col;
        }
    texMake(&texRoad, 256, 256, 5);
    /* sand: wind ripples and pebbles (grey-ish so it can be tinted) */
    for (y = 0; y < 128; y++)
        for (x = 0; x < 128; x++) {
            float u = x / 128.0f, v = y / 128.0f;
            float n = vnoise(u, v, 5) * 0.5f + vnoise(u, v, 17) * 0.3f + vnoise(u, v, 64) * 0.2f;
            float rip = sinf((v * 9 + vnoise(u, v, 4) * 2.2f) * 2 * PI) * 9;
            int c = (int)clampf(168 + n * 110 + rip - (frand(y * 131 + x) > 0.975f ? 55 : 0), 0, 255);
            work[y * 128 + x] = RGB(c, c, c);
        }
    texMake(&texSand, 128, 128, 4);
    /* rock strata */
    for (y = 0; y < 64; y++)
        for (x = 0; x < 64; x++) {
            float u = x / 64.0f, v = y / 64.0f;
            float band = vnoise(0.3f, v, 13), n = vnoise(u, v, 8) * 0.6f + vnoise(u, v, 32) * 0.4f;
            int c = (int)clampf(130 + band * 100 + n * 60 - (vnoise(u, v * 0.15f, 16) > 0.7f ? 35 : 0), 0, 255);
            work[y * 64 + x] = RGB(c, c, c);
        }
    texMake(&texRock, 64, 64, 3);
    /* soft round glow */
    for (y = 0; y < 64; y++)
        for (x = 0; x < 64; x++) {
            float dx = (x - 31.5f) / 31.5f, dy = (y - 31.5f) / 31.5f, d = clampf(1 - sqrtf(dx * dx + dy * dy), 0, 1);
            work[y * 64 + x] = 0x00ffffffu | ((unsigned)(d * d * 255) << 24);
        }
    texMake(&texGlow, 64, 64, 1);
    /* car shadow: a blurred rounded rectangle */
    for (y = 0; y < 64; y++)
        for (x = 0; x < 64; x++) {
            float ax = clampf((32 - fabsf(x - 31.5f)) / 13.0f, 0, 1), ay = clampf((32 - fabsf(y - 31.5f)) / 11.0f, 0, 1);
            work[y * 64 + x] = (unsigned)(ax * ax * (3 - 2 * ax) * ay * ay * (3 - 2 * ay) * 205) << 24;
        }
    texMake(&texShadow, 64, 64, 1);
    /* dry grass tuft */
    memset(work, 0, 64 * 64 * 4);
    for (x = 0; x < 34; x++) {
        float bx = 20 + frand(x * 3) * 24, h = 24 + frand(x * 3 + 1) * 36, lean = (frand(x * 3 + 2) - 0.5f) * 30;
        for (y = 0; y < (int)h; y++) {
            float t = y / h;
            int px = (int)(bx + lean * t * t), py = 63 - y, k;
            unsigned int col = mixc(RGB(92,74,40), RGB(222,190,112), t);
            for (k = 0; k < (t < 0.5f ? 2 : 1); k++)
                if (px + k >= 0 && px + k < 64) work[py * 64 + px + k] = col;
        }
    }
    texMake(&texTuft, 64, 64, 1);
    makeFont();
    makeSign(&texSign[0], RGB(179,36,44), "NOVA", "FUEL");
    makeSign(&texSign[1], RGB(20,64,107), "APEX", "TYRES");
    makeSign(&texSign[2], RGB(12,107,69), "COAST", "ROAD 2 km");
}

/* =====================================================================
 * Meshes: built once, with the night lighting baked into the colours
 * ===================================================================== */
#define MAXV 90000
static Vtx __attribute__((aligned(16))) arena[MAXV];
static int nv, meshStart;
enum { PAINT, MATTE, GLASS, CHROME, EMIT, ROCK, PLANT };

static V3 v3(float x, float y, float z) { V3 v = { x, y, z }; return v; }
static V3 sub(V3 a, V3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static V3 add3(V3 a, V3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static V3 mul(V3 a, float k) { return v3(a.x * k, a.y * k, a.z * k); }
static float dot(V3 a, V3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static V3 cross(V3 a, V3 b) { return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x); }
static V3 norm(V3 a) { float l = sqrtf(dot(a, a)); return l > 1e-6f ? mul(a, 1 / l) : v3(0, 1, 0); }

static unsigned int lit(unsigned int base, V3 n, int mat, float y) {
    V3 L = norm(v3(-0.45f, 0.8f, 0.25f)), L2 = norm(v3(0.7f, 0.35f, 0.55f)), view = norm(v3(0, 0.38f, 1));
    float r = (float)(base & 255), g = (float)((base >> 8) & 255), b = (float)((base >> 16) & 255);
    float up = n.y * 0.5f + 0.5f, d = fmaxf(0, dot(n, L)), d2 = fmaxf(0, dot(n, L2));
    float lr = lerpf(0.46f, 0.66f, up) + d * 0.55f + d2 * 0.30f;
    float lg = lerpf(0.40f, 0.70f, up) + d * 0.57f + d2 * 0.18f;
    float lb = lerpf(0.42f, 0.90f, up) + d * 0.62f + d2 * 0.14f;
    float sr = 0, sg = 0, sb = 0;
    if (mat == EMIT) return base;
    if (mat == PAINT || mat == GLASS || mat == CHROME) {
        V3 h = norm(add3(L, view));
        float s = powf(fmaxf(0, dot(n, h)), mat == PAINT ? 24 : 40);
        V3 ref = sub(mul(n, 2 * dot(n, view)), view);                     /* mirror the sky in the bodywork */
        float horizon = powf(fmaxf(0, 1 - fabsf(ref.y - 0.12f) * 3.2f), 2), sky = clampf(ref.y, 0, 1);
        float k = mat == PAINT ? 0.34f : mat == GLASS ? 0.75f : 1.0f;
        sr = s * 150 + k * (horizon * 120 + sky * 30);
        sg = s * 160 + k * (horizon * 82 + sky * 50);
        sb = s * 190 + k * (horizon * 150 + sky * 105);
        if (mat == CHROME) { lr *= 0.62f; lg *= 0.64f; lb *= 0.7f; }
    }
    if (mat == PAINT || mat == MATTE) { /* ground darkens the sills */
        float ao = clampf(0.62f + y * 0.75f, 0.55f, 1);
        lr *= ao; lg *= ao; lb *= ao;
    }
    return RGB((int)fminf(255, r * lr + sr), (int)fminf(255, g * lg + sg), (int)fminf(255, b * lb + sb));
}
static void push(V3 p, unsigned int c) {
    if (nv < MAXV) { arena[nv].x = p.x; arena[nv].y = p.y; arena[nv].z = p.z; arena[nv].c = c; nv++; }
}
static void meshBegin(void) { meshStart = nv; }
static Mesh meshEnd(void) { Mesh m = { meshStart, nv - meshStart }; return m; }
static void triN(V3 a, V3 b, V3 c, V3 na, V3 nb, V3 nc, unsigned int col, int mat) {
    push(a, lit(col, na, mat, a.y)); push(b, lit(col, nb, mat, b.y)); push(c, lit(col, nc, mat, c.y));
}
/* flat triangle whose normal points away from "inside" */
static void triOut(V3 a, V3 b, V3 c, V3 inside, unsigned int col, int mat) {
    V3 n = norm(cross(sub(b, a), sub(c, a)));
    if (dot(n, sub(a, inside)) < 0) n = mul(n, -1);
    triN(a, b, c, n, n, n, col, mat);
}
static void quadOut(V3 a, V3 b, V3 c, V3 d, V3 in, unsigned int col, int mat) { triOut(a, b, c, in, col, mat); triOut(a, c, d, in, col, mat); }
/* tapered box: bottom w0 x (zf0..zb0), top w1 x (zf1..zb1) */
static void mwedge(float x, float y0, float y1, float w0, float w1, float zf0, float zb0, float zf1, float zb1, unsigned int c, int mat) {
    V3 p[8], in = v3(x, (y0 + y1) * 0.5f, (zf0 + zb0 + zf1 + zb1) * 0.25f);
    static const unsigned char F[6][4] = { {4,5,6,7}, {1,0,3,2}, {0,4,7,3}, {5,1,2,6}, {7,6,2,3}, {0,1,5,4} };
    int i;
    for (i = 0; i < 8; i++) {
        int right = (i & 3) == 1 || (i & 3) == 2, top = (i & 3) >= 2, back = i >= 4;
        p[i] = v3(x + (right ? 0.5f : -0.5f) * (top ? w1 : w0), top ? y1 : y0, top ? (back ? zb1 : zf1) : (back ? zb0 : zf0));
    }
    for (i = 0; i < 5; i++) quadOut(p[F[i][0]], p[F[i][1]], p[F[i][2]], p[F[i][3]], in, c, mat);
}
/* box centred on x,y,z */
static void mbox(float x, float y, float z, float w, float h, float d, unsigned int c, int mat) {
    mwedge(x, y - h / 2, y + h / 2, w, w, z - d / 2, z + d / 2, z - d / 2, z + d / 2, c, mat);
}
/* a ring of quads between two circles: axis 0 = x (wheels), 1 = y (poles, cacti) */
static V3 onAxis(int axis, V3 o, float along, float r, float a) {
    return axis == 0 ? v3(o.x + along, o.y + cosf(a) * r, o.z + sinf(a) * r) : v3(o.x + cosf(a) * r, o.y + along, o.z + sinf(a) * r);
}
static V3 axisNormal(int axis, float nr, float na, float a) {
    return norm(axis == 0 ? v3(na, cosf(a) * nr, sinf(a) * nr) : v3(cosf(a) * nr, na, sinf(a) * nr));
}
static void mband(int axis, V3 o, float a0, float r0, float a1, float r1, int seg, unsigned int c, int mat) {
    float nr = a1 - a0, na = r0 - r1; /* outward normal of the slope */
    float len = sqrtf(nr * nr + na * na);
    int i;
    if (len < 1e-5f) return;
    nr /= len; na /= len;
    if (nr < -0.001f) { nr = -nr; na = -na; }
    for (i = 0; i < seg; i++) {
        float p = i * 2 * PI / seg, q = (i + 1) * 2 * PI / seg;
        V3 A = onAxis(axis, o, a0, r0, p), B = onAxis(axis, o, a0, r0, q), C = onAxis(axis, o, a1, r1, q), D = onAxis(axis, o, a1, r1, p);
        V3 n0 = axisNormal(axis, nr, na, p), n1 = axisNormal(axis, nr, na, q);
        triN(A, B, C, n0, n1, n1, c, mat); triN(A, C, D, n0, n1, n0, c, mat);
    }
}
static void mbeam(V3 a, V3 b, float w, unsigned int c, int mat) { /* square bar between two points */
    V3 d = norm(sub(b, a)), s = norm(cross(d, fabsf(d.y) > 0.9f ? v3(1, 0, 0) : v3(0, 1, 0))), t = cross(d, s);
    V3 in = mul(add3(a, b), 0.5f);
    V3 p[8];
    int i;
    for (i = 0; i < 8; i++) {
        float u = (i & 3) == 1 || (i & 3) == 2 ? 0.5f : -0.5f, v = (i & 3) >= 2 ? 0.5f : -0.5f;
        p[i] = add3(i >= 4 ? b : a, add3(mul(s, u * w), mul(t, v * w)));
    }
    quadOut(p[0], p[1], p[5], p[4], in, c, mat); quadOut(p[1], p[2], p[6], p[5], in, c, mat);
    quadOut(p[2], p[3], p[7], p[6], in, c, mat); quadOut(p[3], p[0], p[4], p[7], in, c, mat);
}

static int detail = 1;
/* ---------- car bodies: smooth cross-sections, same numbers as the original ---------- */
typedef struct { float k[5]; } St; /* z, then four measurements */
static float curve(const St *st, int n, float z, int k) {
    int i = 0;
    const float *a, *b, *c, *d;
    float h, t, m1, m2, t2, t3;
    while (i < n - 2 && z > st[i + 1].k[0]) i++;
    a = st[i > 0 ? i - 1 : 0].k; b = st[i].k; c = st[i + 1].k; d = st[i + 2 < n ? i + 2 : n - 1].k;
    h = c[0] - b[0];
    t = clampf((z - b[0]) / h, 0, 1);
    m1 = (c[k] - a[k]) / (c[0] - a[0]) * h; m2 = (d[k] - b[k]) / (d[0] - b[0]) * h;
    t2 = t * t; t3 = t2 * t;
    return (2 * t3 - 3 * t2 + 1) * b[k] + (t3 - 2 * t2 + t) * m1 + (-2 * t3 + 3 * t2) * c[k] + (t3 - t2) * m2;
}
#define RINGH 9
#define RINGN 16
#define MAXROW 40
static V3 grid[MAXROW][RINGN], gn[MAXROW][RINGN];
typedef unsigned int (*Pick)(int seg, float z, int *mat);
static unsigned int curPaint;
static int stripeOn;
static unsigned int curStripe;

/* join the rows of cross-sections into a smooth skin */
static void loftEmit(int rows, Pick pick) {
    int i, j, m = RINGN;
    memset(gn, 0, sizeof gn);
    for (i = 0; i < rows - 1; i++)
        for (j = 0; j < m; j++) {
            int j1 = (j + 1) % m;
            V3 n = cross(sub(grid[i + 1][j1], grid[i][j]), sub(grid[i + 1][j], grid[i][j1]));
            V3 mid = mul(add3(grid[i][j], grid[i + 1][j1]), 0.5f);
            if (dot(n, v3(mid.x, mid.y - 0.65f, 0)) < 0) n = mul(n, -1);
            n = norm(n);
            gn[i][j] = add3(gn[i][j], n); gn[i][j1] = add3(gn[i][j1], n);
            gn[i + 1][j] = add3(gn[i + 1][j], n); gn[i + 1][j1] = add3(gn[i + 1][j1], n);
        }
    for (i = 0; i < rows; i++) for (j = 0; j < m; j++) gn[i][j] = norm(gn[i][j]);
    for (i = 0; i < rows - 1; i++)
        for (j = 0; j < m; j++) {
            int j1 = (j + 1) % m, mat = PAINT, seg = j < RINGH - 1 ? j : m - 1 - j;
            unsigned int c = pick(seg, (grid[i][0].z + grid[i + 1][0].z) * 0.5f, &mat);
            triN(grid[i][j], grid[i][j1], grid[i + 1][j], gn[i][j], gn[i][j1], gn[i + 1][j], c, mat);
            triN(grid[i][j1], grid[i + 1][j1], grid[i + 1][j], gn[i][j1], gn[i + 1][j1], gn[i + 1][j], c, mat);
        }
    for (i = 0; i < 2; i++) { /* end caps */
        int row = i ? rows - 1 : 0, mat = PAINT;
        unsigned int c = pick(2, grid[row][0].z, &mat);
        V3 mid = v3(0, 0, grid[row][0].z), n = v3(0, 0, i ? 1.0f : -1.0f);
        for (j = 0; j < m; j++) mid.y += grid[row][j].y / m;
        for (j = 0; j < m; j++) triN(mid, grid[row][j], grid[row][(j + 1) % m], n, n, n, c, mat);
    }
}
static void setRow(int i, float z, const float h[RINGH][2]) {
    int j;
    for (j = 0; j < RINGH; j++) grid[i][j] = v3(h[j][0], h[j][1], z);
    for (j = 1; j < RINGH - 1; j++) grid[i][RINGN - j] = v3(-h[j][0], h[j][1], z);
}
static unsigned int pickHull(int seg, float z, int *mat) {
    (void)z;
    if (seg < 1) { *mat = MATTE; return RGB(20,21,26); }
    *mat = PAINT; return curPaint;
}
static float roofA, roofB;
static unsigned int pickCab(int seg, float z, int *mat) {
    if (seg == 3) { *mat = PAINT; return curPaint; }
    if (stripeOn && seg == 6 && z > roofA) { *mat = PAINT; return curStripe; }
    if (seg > 3 && z > roofA && z < roofB) {
        *mat = PAINT; return curPaint;
    }
    if (seg < 2) { *mat = MATTE; return RGB(20,21,26); }
    *mat = GLASS; return RGB(30,44,66);
}
static void hull(const St *st, int n, float ax0, float ax1, int sections) {
    float z0 = st[0].k[0], z1 = st[n - 1].k[0];
    float H = fmaxf(curve(st, n, -0.75f, 3), 0.84f), wide = curve(st, n, ax0, 1) * 0.95f;
    int flat = curve(st, n, -0.75f, 3) < 1.01f, i, a;
    for (i = 0; i < sections; i++) {
        float z = lerpf(z0, z1, (float)i / (sections - 1));
        int nose = flat && z < -0.75f;
        float w = nose ? fmaxf(curve(st, n, z, 1), wide) : curve(st, n, z, 1), f = curve(st, n, z, 2), y = f, s, t;
        for (a = 0; a < 2; a++) { /* wheel arches */
            float ax = a ? ax1 : ax0, r = 0.53f, d = fabsf(z - ax);
            if (d < r) y = fmaxf(y, 0.42f + sqrtf(r * r - d * d));
        }
        s = nose ? fmaxf(H - 0.07f * (-0.75f - z) / (-0.75f - z0), y + 0.02f) : fmaxf(curve(st, n, z, 3), y + 0.07f);
        t = nose ? s + 0.025f : fmaxf(curve(st, n, z, 4), s + 0.02f);
        {
            float h[RINGH][2] = { {0,y}, {w*0.9f,y}, {w*0.985f,y+(s-y)*0.18f}, {w,y+(s-y)*0.55f}, {w*0.975f,s-0.03f},
                                  {w*0.9f,s+0.025f}, {w*0.66f,t-0.012f}, {w*0.3f,t+0.008f}, {0,t+0.012f} };
            setRow(i, z, h);
        }
    }
    loftEmit(sections, pickHull);
}
static void cabin(const St *st, int n, float r0, float r1, int sections) {
    float z0 = st[0].k[0], z1 = st[n - 1].k[0];
    int i;
    for (i = 0; i < sections; i++) {
        float z = lerpf(z0, z1, (float)i / (sections - 1));
        float w = curve(st, n, z, 1), b = curve(st, n, z, 2), r = curve(st, n, z, 3), t = fmaxf(curve(st, n, z, 4), b + 0.02f), f = b - 0.08f;
        float h[RINGH][2] = { {0,f}, {w*0.8f,f}, {w*0.99f,b+0.04f}, {lerpf(w,r,0.82f),lerpf(b,t,0.84f)}, {r*0.93f,t-0.015f},
                              {r*0.72f,t+0.012f}, {r*0.5f,t+0.022f}, {r*0.16f,t+0.028f}, {0,t+0.03f} };
        setRow(i, z, h);
    }
    roofA = r0; roofB = r1;
    loftEmit(sections, pickCab);
}
/* a stripe painted along the engine cover / bonnet, following the body */
static void stripe(const St *st, int n, float x, float w, float z0, float z1, unsigned int c) {
    int i;
    for (i = 0; i < 6; i++) {
        float a = lerpf(z0, z1, i / 6.0f), b = lerpf(z0, z1, (i + 1) / 6.0f);
        float ya = curve(st, n, a, 4) + 0.03f, yb = curve(st, n, b, 4) + 0.03f;
        V3 up = v3(0, 1, 0);
        V3 p = v3(x - w / 2, ya, a), q = v3(x + w / 2, ya, a), r = v3(x + w / 2, yb, b), s = v3(x - w / 2, yb, b);
        triN(p, q, r, up, up, up, c, PAINT); triN(p, r, s, up, up, up, c, PAINT);
    }
}
static void archRim(float x, float z) {
    int i;
    if (!detail) return;
    for (i = 0; i < 10; i++) {
        float a = i * PI / 10, b = (i + 1) * PI / 10;
        mbeam(v3(x, 0.42f + sinf(a) * 0.52f, z + cosf(a) * 0.52f), v3(x, 0.42f + sinf(b) * 0.52f, z + cosf(b) * 0.52f), 0.055f, RGB(18,19,24), MATTE);
    }
}
static void mirrors(float z, float y, float x, unsigned int col) {
    int k;
    if (!detail) return;
    for (k = -1; k <= 1; k += 2) {
        mbox(k * (x - 0.02f), y - 0.05f, z, 0.2f, 0.04f, 0.07f, RGB(20,20,26), MATTE);
        mwedge(k * (x + 0.13f), y - 0.07f, y + 0.08f, 0.26f, 0.2f, z - 0.09f, z + 0.08f, z - 0.03f, z + 0.07f, col, PAINT);
    }
}
static void plate(float y, float z) { mbox(0, y, z, 0.56f, 0.14f, 0.012f, RGB(226,224,210), EMIT); mbox(0, y, z + 0.008f, 0.4f, 0.045f, 0.004f, RGB(40,42,56), EMIT); }

enum { SUPER, SPORT, SEDAN, HATCH, VAN, TRUCK, POLICE };
#define S(z,a,b,c,d) { { z, a, b, c, d } }
#define CNT(a) ((int)(sizeof a / sizeof a[0]))
static Mesh carBody(int style, unsigned int col, int hi) {
    int k, i, hs = hi ? 34 : 18, cs = hi ? 20 : 11;
    detail = hi;
    unsigned int matte = RGB(22,23,28), chrome = RGB(205,212,224), white = RGB(255,246,221), red = RGB(226,24,40), navy = RGB(34,50,104);
    meshBegin();
    curPaint = col; stripeOn = 0; curStripe = navy;
    if (style == SUPER) {
        static const St H[] = { S(-2.32f,.7f,.3f,.4f,.44f), S(-2.05f,.93f,.24f,.56f,.6f), S(-1.45f,1.04f,.24f,.9f,.76f), S(-.85f,.94f,.24f,.74f,.83f),
            S(0,.89f,.24f,.76f,.88f), S(.7f,.99f,.24f,.93f,.92f), S(1.4f,1.08f,.26f,1.0f,.93f), S(1.95f,1.02f,.34f,.94f,.94f), S(2.26f,.92f,.46f,.86f,.9f) };
        static const St C[] = { S(-1.05f,.7f,.8f,.5f,.83f), S(-.55f,.74f,.83f,.52f,1.08f), S(0,.76f,.86f,.54f,1.25f), S(.45f,.74f,.89f,.52f,1.22f), S(1.55f,.55f,.91f,.36f,.96f) };
        hull(H, CNT(H), -1.45f, 1.4f, hs);
        stripeOn = 1; cabin(C, CNT(C), -0.15f, 0.55f, cs);
        for (k = -1; k <= 1; k += 2) {
            stripe(H, CNT(H), k * 0.17f, 0.17f, -2.25f, -1.08f, navy);
            stripe(H, CNT(H), k * 0.17f, 0.17f, 1.52f, 2.2f, navy);
            mbox(k * 0.95f, 0.66f, 0.5f, 0.06f, 0.26f, 0.55f, matte, MATTE);          /* side intakes */
            mbox(k * 0.99f, 0.8f, 0.48f, 0.02f, 0.025f, 0.55f, chrome, CHROME);
            mbox(k * 0.97f, 0.3f, 0, 0.1f, 0.12f, 1.8f, matte, MATTE);                /* skirts */
            mbox(k * 0.74f, 1.03f, 2.06f, 0.07f, 0.24f, 0.14f, matte, MATTE);         /* wing posts */
            mbox(k * 0.99f, 1.16f, 2.1f, 0.05f, 0.18f, 0.42f, col, PAINT);            /* end plates */
            mbox(k * 0.55f, 0.57f, -2.31f, 0.34f, 0.06f, 0.06f, white, EMIT);         /* headlamps */
        }
        mwedge(0, 1.12f, 1.17f, 1.96f, 1.96f, 1.92f, 2.26f, 1.94f, 2.3f, RGB(26,27,34), PAINT); /* wing */
        mbox(0, 0.74f, 2.27f, 1.74f, 0.27f, 0.04f, matte, MATTE);                      /* tail panel */
        mbox(0, 0.8f, 2.295f, 1.6f, 0.035f, 0.02f, red, EMIT);                         /* light bar */
        for (k = -1; k <= 1; k += 2) {
            mbox(k * 0.66f, 0.73f, 2.297f, 0.36f, 0.04f, 0.02f, red, EMIT);
            mbox(k * 0.79f, 0.765f, 2.297f, 0.05f, 0.1f, 0.02f, red, EMIT);
        }
        for (i = 0; i < 9 && hi; i++) mbox(-0.6f + i * 0.15f, 0.91f, 2.2f, 0.08f, 0.035f, 0.16f, matte, MATTE);
        for (k = -1; k <= 1; k += 2) /* twin round exhausts */
            for (i = 0; i < 12; i++) {
                float a = i * PI / 6, b = (i + 1) * PI / 6, cx = k * 0.3f;
                V3 n = v3(0, 0, 1), o = v3(cx, 0.6f, 2.33f);
                V3 p0 = v3(cx + cosf(a) * 0.125f, 0.6f + sinf(a) * 0.125f, 2.33f), p1 = v3(cx + cosf(b) * 0.125f, 0.6f + sinf(b) * 0.125f, 2.33f);
                triN(o, p0, p1, n, n, n, i < 6 ? chrome : RGB(140,146,160), EMIT);
                o.z = p0.z = p1.z = 2.338f;
                p0 = v3(cx + cosf(a) * 0.082f, 0.6f + sinf(a) * 0.082f, 2.338f); p1 = v3(cx + cosf(b) * 0.082f, 0.6f + sinf(b) * 0.082f, 2.338f);
                triN(o, p0, p1, n, n, n, RGB(12,10,14), EMIT);
            }
        plate(0.4f, 2.305f);
        mbox(0, 0.36f, 2.18f, 1.8f, 0.14f, 0.2f, matte, MATTE);
        for (i = -3; i < 4; i++) mbox(i * 0.26f, 0.29f, 2.24f, 0.03f, 0.18f, 0.3f, matte, MATTE); /* diffuser fins */
        mirrors(-0.72f, 0.96f, 0.86f, col);
        archRim(-0.99f, -1.45f); archRim(0.99f, -1.45f); archRim(-1.08f, 1.4f); archRim(1.08f, 1.4f);
    } else if (style == SPORT || style == POLICE) {
        static const St H[] = { S(-2.22f,.72f,.34f,.52f,.58f), S(-2,.9f,.27f,.66f,.72f), S(-1.42f,.99f,.27f,.9f,.86f), S(-.75f,.93f,.27f,.84f,.9f),
            S(0,.9f,.27f,.85f,.93f), S(.8f,.95f,.27f,.92f,.98f), S(1.42f,1.0f,.28f,.98f,.99f), S(1.95f,.95f,.34f,.94f,.97f), S(2.22f,.85f,.42f,.85f,.9f) };
        static const St C[] = { S(-.95f,.76f,.87f,.55f,.9f), S(-.45f,.79f,.89f,.6f,1.2f), S(.1f,.8f,.91f,.62f,1.37f), S(.65f,.78f,.95f,.58f,1.33f), S(1.45f,.68f,.96f,.46f,1.02f) };
        hull(H, CNT(H), -1.42f, 1.42f, hs);
        stripeOn = style == SPORT; cabin(C, CNT(C), -0.1f, 0.7f, cs);
        if (style == SPORT) {
            mbox(0, 1.27f, 1.98f, 1.9f, 0.06f, 0.38f, matte, MATTE);
            for (k = -1; k <= 1; k += 2) {
                mbox(k * 0.62f, 1.1f, 1.96f, 0.07f, 0.32f, 0.16f, matte, MATTE);
                mbox(k * 0.95f, 1.27f, 1.98f, 0.05f, 0.18f, 0.44f, col, PAINT);
                stripe(H, CNT(H), k * 0.17f, 0.15f, -2.15f, -1.0f, navy);
                stripe(H, CNT(H), k * 0.17f, 0.15f, 1.5f, 2.15f, navy);
            }
        } else {
            for (k = -1; k <= 1; k += 2) {
                mbox(k * 0.945f, 0.62f, 0.0f, 0.02f, 0.36f, 1.7f, RGB(28,30,40), PAINT);   /* black doors */
                mbox(k * 0.955f, 0.72f, 0.0f, 0.02f, 0.05f, 1.7f, RGB(60,110,255), EMIT);
            }
            mbox(0, 1.41f, 0.25f, 1.0f, 0.05f, 0.34f, matte, MATTE);
        }
        for (k = -1; k <= 1; k += 2) {
            mbox(k * 0.56f, 0.76f, 2.235f, 0.54f, 0.2f, 0.04f, matte, MATTE);
            mbox(k * 0.56f, 0.76f, 2.258f, 0.46f, 0.11f, 0.02f, red, EMIT);
            mbox(k * 0.72f, 0.76f, 2.268f, 0.1f, 0.1f, 0.02f, RGB(255,150,30), EMIT);
            mbox(k * 0.5f, 0.53f, -2.25f, 0.36f, 0.09f, 0.06f, white, EMIT);
            mbox(k * 0.9f, 0.33f, 0, 0.1f, 0.13f, 1.9f, matte, MATTE);
            mbox(k * 0.45f, 0.42f, 2.25f, 0.16f, 0.13f, 0.1f, chrome, CHROME);
        }
        mbox(0, 0.42f, 2.18f, 1.5f, 0.18f, 0.12f, matte, MATTE);
        plate(0.59f, 2.245f);
        mirrors(-0.66f, 0.98f, 0.9f, col);
        archRim(-0.98f, -1.42f); archRim(0.98f, -1.42f); archRim(-1.0f, 1.42f); archRim(1.0f, 1.42f);
    } else if (style == SEDAN || style == HATCH) {
        int hatch = style == HATCH;
        St H[] = { S(-2.2f,.74f,.4f,.6f,.66f), S(-1.95f,.88f,.3f,.76f,.82f), S(-1.42f,.95f,.3f,.94f,.92f), S(-.7f,.93f,.3f,.92f,.98f), S(0,.93f,.3f,.93f,1.0f),
            S(1,.94f,.3f,.96f,1.02f), S(1.42f,.95f,.32f,.98f,1.04f), S(2,.92f,.38f,.96f,1.04f), S(2.2f,.82f,.46f,.86f,.92f) };
        static const St CH_[] = { S(-1.05f,.82f,.95f,.6f,.98f), S(-.55f,.84f,.97f,.66f,1.42f), S(0,.85f,.99f,.68f,1.64f), S(1.6f,.83f,1.02f,.66f,1.62f), S(2.08f,.76f,1,.6f,1.2f), S(2.18f,.72f,.98f,.56f,1.02f) };
        static const St CS_[] = { S(-1,.8f,.95f,.58f,.98f), S(-.5f,.82f,.97f,.62f,1.33f), S(.05f,.83f,.99f,.64f,1.5f), S(.8f,.81f,1,.62f,1.46f), S(1.55f,.72f,1.01f,.52f,1.05f) };
        hull(H, CNT(H), -1.42f, 1.42f, hs - 4);
        if (hatch) cabin(CH_, CNT(CH_), -0.25f, 1.75f, cs); else cabin(CS_, CNT(CS_), -0.15f, 0.95f, cs);
        for (k = -1; k <= 1; k += 2) {
            float y = hatch ? 0.82f : 0.8f;
            mbox(k * 0.55f, y, 2.22f, 0.46f, 0.18f, 0.04f, matte, MATTE);
            mbox(k * 0.55f, y, 2.245f, 0.38f, 0.11f, 0.02f, red, EMIT);
            mbox(k * 0.52f, 0.62f, -2.22f, 0.36f, 0.1f, 0.06f, white, EMIT);
        }
        plate(0.62f, 2.235f);
        mbox(0, 0.45f, 2.17f, 1.6f, 0.2f, 0.12f, matte, MATTE);
        mirrors(-0.72f, 1.08f, 0.9f, col);
        archRim(-0.94f, -1.42f); archRim(0.94f, -1.42f); archRim(-0.95f, 1.42f); archRim(0.95f, 1.42f);
    } else if (style == VAN) {
        static const St H[] = { S(-2.2f,.8f,.4f,.7f,.76f), S(-1.95f,.93f,.34f,.88f,.96f), S(-1.42f,.98f,.34f,1,1.06f), S(0,.98f,.34f,1.02f,1.08f), S(2,.98f,.36f,1.02f,1.08f), S(2.2f,.94f,.42f,1,1.06f) };
        static const St C[] = { S(-1.72f,.88f,1.01f,.68f,1.04f), S(-1.25f,.91f,1.03f,.76f,1.72f), S(-.8f,.92f,1.04f,.8f,2.03f), S(1.9f,.92f,1.04f,.8f,2.04f), S(2.19f,.9f,1.02f,.78f,1.96f) };
        hull(H, CNT(H), -1.42f, 1.42f, hs - 6);
        cabin(C, CNT(C), -0.95f, 2.3f, cs);
        mbox(0, 1.45f, 2.19f, 1.6f, 0.85f, 0.04f, col, PAINT);
        mbox(0, 1.4f, 2.215f, 0.015f, 0.9f, 0.01f, matte, MATTE);
        mbox(0, 1.72f, 2.22f, 1.3f, 0.36f, 0.012f, RGB(34,48,74), GLASS);
        for (k = -1; k <= 1; k += 2) { mbox(k * 0.72f, 0.85f, 2.23f, 0.22f, 0.2f, 0.03f, red, EMIT); mbox(k * 0.56f, 0.68f, -2.22f, 0.36f, 0.1f, 0.06f, white, EMIT); }
        plate(0.68f, 2.24f);
        mbox(0, 0.46f, 2.17f, 1.85f, 0.22f, 0.14f, matte, MATTE);
        mirrors(-1.2f, 1.18f, 0.96f, col);
    } else { /* box truck */
        static const St H[] = { S(-2.45f,.86f,.5f,.9f,.96f), S(-2.2f,.98f,.44f,1.1f,1.16f), S(-1.6f,.99f,.44f,1.15f,1.2f), S(-1,.98f,.44f,1.12f,1.18f) };
        static const St C[] = { S(-2.38f,.9f,1.12f,.78f,1.15f), S(-2.15f,.93f,1.14f,.84f,2.02f), S(-1.9f,.94f,1.15f,.86f,2.25f), S(-1.1f,.94f,1.15f,.86f,2.26f) };
        float z;
        hull(H, CNT(H), -1.6f, 1.45f, hs - 10);
        cabin(C, CNT(C), -2.0f, 0.0f, cs - 5);
        mbox(0, 0.62f, 0.9f, 1.3f, 0.24f, 3.3f, matte, MATTE);
        mbox(0, 2.02f, 0.72f, 2.12f, 2.1f, 3.36f, RGB(200,202,212), PAINT);
        for (z = -0.8f; z < 2.4f && hi; z += 0.4f) for (k = -1; k <= 1; k += 2) mbox(k * 1.065f, 2.02f, z, 0.012f, 2.04f, 0.025f, RGB(120,124,138), MATTE);
        for (k = -1; k <= 1; k += 2) {
            mbox(k * 1.05f, 2.02f, 2.405f, 0.07f, 2.12f, 0.04f, chrome, CHROME);
            mbox(k * 0.72f, 0.64f, 2.44f, 0.32f, 0.14f, 0.04f, red, EMIT);
            mbox(k * 0.9f, 0.55f, 2.0f, 0.4f, 0.55f, 0.04f, matte, MATTE);
        }
        mbox(0, 2.02f, 2.41f, 0.05f, 2.0f, 0.02f, chrome, CHROME);
        mbox(0, 3.06f, 2.405f, 2.14f, 0.07f, 0.04f, col, EMIT);
        mbox(0, 0.62f, 2.38f, 2.0f, 0.14f, 0.1f, matte, MATTE);
        plate(0.85f, 2.42f);
        mirrors(-2.1f, 1.55f, 0.98f, col);
    }
    return meshEnd();
}
/* one wheel, centred on its hub, outer face towards +x */
static Mesh wheelMesh(int seg, int spokes, int hi) {
    V3 o = v3(0, 0, 0);
    unsigned int tyre = RGB(20,20,24), rim = RGB(196,200,212), disc = RGB(92,94,104);
    static const float T[][2] = { {-.16f,.29f}, {-.15f,.405f}, {-.09f,.425f}, {.09f,.425f}, {.15f,.405f}, {.16f,.29f} };
    int i;
    meshBegin();
    if (hi) for (i = 0; i < 5; i++) mband(0, o, T[i][0], T[i][1], T[i + 1][0], T[i + 1][1], seg, tyre, MATTE);
    else { mband(0, o, -.16f, .425f, .16f, .425f, seg, tyre, MATTE); mband(0, o, .16f, .425f, .161f, .29f, seg, tyre, MATTE); }
    mband(0, o, 0.04f, 0.0f, 0.041f, 0.28f, seg, disc, MATTE);          /* brake disc */
    mband(0, o, 0.165f, 0.30f, 0.17f, 0.255f, seg, rim, CHROME);        /* lip */
    if (hi) mband(0, o, 0.19f, 0.0f, 0.15f, 0.085f, seg, rim, CHROME);  /* hub */
    for (i = 0; i < spokes; i++) {
        float a = i * 2 * PI / spokes;
        V3 n = v3(1, 0, 0);
        V3 p = v3(0.165f, cosf(a - 0.3f) * 0.07f, sinf(a - 0.3f) * 0.07f), q = v3(0.165f, cosf(a + 0.3f) * 0.07f, sinf(a + 0.3f) * 0.07f);
        V3 r = v3(0.165f, cosf(a + 0.14f) * 0.27f, sinf(a + 0.14f) * 0.27f), t = v3(0.165f, cosf(a - 0.14f) * 0.27f, sinf(a - 0.14f) * 0.27f);
        triN(p, q, r, n, n, n, rim, CHROME); triN(p, r, t, n, n, n, rim, CHROME);
    }
    return meshEnd();
}

/* ---------- scenery ---------- */
static Mesh mCactus, mRock[3], mMesa[3], mRail, mRailFar, mLamp, mArch;
static void buildCactus(void) {
    unsigned int c = RGB(62,128,80);
    static const float P[][4] = { {0,0,.24f,3}, {.82f,1.4f,.14f,.95f}, {-.72f,1.85f,.13f,.8f} };
    int i;
    meshBegin();
    for (i = 0; i < 3; i++) {
        float x = P[i][0], y = P[i][1], r = P[i][2], h = P[i][3];
        V3 o = v3(x, 0, 0);
        mband(1, o, y, r, y + h, r, 6, c, PLANT);
        mband(1, o, y + h, r, y + h + r * 0.75f, r * 0.6f, 6, c, PLANT);
        mband(1, o, y + h + r * 0.75f, r * 0.6f, y + h + r, 0.0f, 6, c, PLANT);
    }
    mbeam(v3(0, 1.45f, 0), v3(.9f, 1.45f, 0), 0.23f, c, PLANT);
    mbeam(v3(0, 1.9f, 0), v3(-.8f, 1.9f, 0), 0.21f, c, PLANT);
    mCactus = meshEnd();
}
/* a lumpy tapered column; used for boulders and mesas, flat shaded */
static Mesh lumpy(int seed, int seg, int rings, const float *ry, unsigned int c, unsigned int c2, float jag) {
    static V3 p[8][16];
    int i, j;
    meshBegin();
    for (j = 0; j < rings; j++)
        for (i = 0; i < seg; i++) {
            float a = i * 2 * PI / seg, k = 1 - jag + frand(seed * 977 + i * 31 + (j / 2) * 7) * jag * 2 + frand(seed + i * 13 + j * 101) * jag * 0.35f;
            p[j][i] = v3(cosf(a) * ry[j * 2] * k, ry[j * 2 + 1], sinf(a) * ry[j * 2] * k);
        }
    for (j = 0; j < rings - 1; j++)
        for (i = 0; i < seg; i++) {
            int n = (i + 1) % seg;
            unsigned int col = (j & 1) ? c2 : c;
            V3 in = v3(0, (p[j][i].y + p[j + 1][i].y) * 0.5f, 0);
            triOut(p[j][i], p[j][n], p[j + 1][n], in, col, ROCK);
            triOut(p[j][i], p[j + 1][n], p[j + 1][i], in, col, ROCK);
        }
    for (i = 0; i < seg; i++) {
        V3 top = v3(0, ry[(rings - 1) * 2 + 1], 0);
        triOut(top, p[rings - 1][i], p[rings - 1][(i + 1) % seg], v3(0, -9, 0), scalec(c2, 1.08f), ROCK);
    }
    return meshEnd();
}
static void buildScenery(void) {
    int i;
    static const float R[] = { 1.0f,0, 1.08f,0.35f, 0.74f,0.8f, 0.3f,1.0f };
    static const float M[] = { 1.18f,0, 0.92f,0.28f, 0.74f,0.34f, 0.70f,0.62f, 0.62f,0.66f, 0.58f,0.95f, 0.50f,1.0f };
    buildCactus();
    for (i = 0; i < 3; i++) mRock[i] = lumpy(i + 3, 7, 4, R, RGB(148,106,88), RGB(164,118,94), 0.22f);
    for (i = 0; i < 3; i++) mMesa[i] = lumpy(i + 21, 11, 7, M, RGB(150,88,72), RGB(176,106,80), 0.16f);
    meshBegin(); /* guard rail, 4 m, right-hand side (road is towards -x): only the faces you can see */
    {
        static const float Y[] = { 0.83f, 0.79f, 0.73f, 0.63f, 0.57f, 0.53f };
        static const unsigned int C[] = { RGB(222,228,240), RGB(150,160,182), RGB(182,192,214), RGB(112,120,142), RGB(160,170,192) };
        V3 n = v3(-1, 0.25f, 0), up = v3(0, 1, 0);
        for (i = 0; i < 5; i++) {
            V3 a = v3(-0.03f, Y[i], 0), b = v3(-0.03f, Y[i], -4), c = v3(-0.03f, Y[i + 1], -4), d = v3(-0.03f, Y[i + 1], 0);
            triN(a, b, c, n, n, n, C[i], MATTE); triN(a, c, d, n, n, n, C[i], MATTE);
        }
        triN(v3(-0.03f, 0.83f, 0), v3(0.05f, 0.83f, 0), v3(0.05f, 0.83f, -4), up, up, up, C[0], MATTE);
        triN(v3(-0.03f, 0.83f, 0), v3(0.05f, 0.83f, -4), v3(-0.03f, 0.83f, -4), up, up, up, C[0], MATTE);
    }
    mbox(0.07f, 0.4f, -0.5f, 0.09f, 0.85f, 0.09f, RGB(80,84,98), MATTE);
    mbox(0.07f, 0.4f, -2.5f, 0.09f, 0.85f, 0.09f, RGB(80,84,98), MATTE);
    mbox(-0.05f, 0.68f, -0.5f, 0.02f, 0.08f, 0.16f, RGB(255,176,46), EMIT);
    mRail = meshEnd();
    meshBegin(); /* the same rail for the distance */
    {
        V3 n = v3(-1, 0.25f, 0), a = v3(-0.03f, 0.83f, 0), b = v3(-0.03f, 0.83f, -8), c = v3(-0.03f, 0.55f, -8), d = v3(-0.03f, 0.55f, 0);
        triN(a, b, c, n, n, n, RGB(172,182,204), MATTE); triN(a, c, d, n, n, n, RGB(172,182,204), MATTE);
    }
    mRailFar = meshEnd();
    meshBegin(); /* street lamp on the right side, arm reaching over the road */
    mband(1, v3(0, 0, 0), 0, 0.14f, 7.6f, 0.08f, 6, RGB(150,156,176), CHROME);
    mbeam(v3(0, 7.5f, 0), v3(-2.3f, 7.6f, 0), 0.11f, RGB(150,156,176), CHROME);
    mbox(-2.4f, 7.52f, 0, 0.72f, 0.16f, 0.34f, RGB(110,116,134), MATTE);
    mbox(-2.4f, 7.43f, 0, 0.6f, 0.04f, 0.28f, RGB(255,244,214), EMIT);
    mLamp = meshEnd();
    meshBegin(); /* finish gantry */
    for (i = -1; i <= 1; i += 2) mbox(i * 8.6f, 3.2f, 0, 0.5f, 6.4f, 0.5f, RGB(206,208,220), CHROME);
    for (i = 0; i < 34; i++) {
        mbox(-8.25f + i * 0.5f, 5.35f, 0, 0.5f, 0.5f, 0.3f, (i & 1) ? RGB(20,20,24) : RGB(245,245,250), EMIT);
        mbox(-8.25f + i * 0.5f, 5.85f, 0, 0.5f, 0.5f, 0.3f, (i & 1) ? RGB(245,245,250) : RGB(20,20,24), EMIT);
    }
    mArch = meshEnd();
}

static Mesh mHero, mRiv[NRIV], mRivLo[NRIV], mTraf[NKIND], mCop, mWheel[3];
static const unsigned int RIVCOL[NRIV] = { RGB(52,196,66), RGB(196,28,132), RGB(244,172,26) };
static const unsigned int TRAFCOL[NKIND] = { RGB(30,99,235), RGB(224,156,34), RGB(222,226,236), RGB(26,150,156), RGB(128,48,206) };
static const int TRAFSTYLE[NKIND] = { SEDAN, TRUCK, HATCH, SPORT, VAN };

/* =====================================================================
 * Drawing helpers
 * ===================================================================== */
static void identity(void) { sceGumMatrixMode(GU_MODEL); sceGumLoadIdentity(); }
static void place_(float x, float y, float z, float yaw, float sx, float sy, float sz) {
    ScePspFVector3 t = { x, y, z }, s = { sx, sy, sz };
    identity();
    sceGumTranslate(&t);
    if (yaw != 0) sceGumRotateY(yaw);
    if (sx != 1 || sy != 1 || sz != 1) sceGumScale(&s);
}
static void drawMesh(Mesh m) { sceGumDrawArray(GU_TRIANGLES, CFMT | GU_TRANSFORM_3D, m.count, 0, arena + m.first); }
/* textured quad in the world: corners a b c d, uv (0,0) (1,0) (1,1) (0,1) scaled */
static void tquad(V3 a, V3 b, V3 c, V3 d, float u0, float v0, float u1, float v1, unsigned int ca, unsigned int cc) {
    TVtx *v = sceGuGetMemory(6 * sizeof(TVtx));
    V3 p[4] = { a, b, c, d };
    float u[4] = { u0, u1, u1, u0 }, w[4] = { v0, v0, v1, v1 };
    unsigned int col[4] = { ca, ca, cc, cc };
    static const int T[6] = { 0, 1, 2, 0, 2, 3 };
    int i;
    for (i = 0; i < 6; i++) { int k = T[i]; v[i].u = u[k]; v[i].v = w[k]; v[i].c = col[k]; v[i].x = p[k].x; v[i].y = p[k].y; v[i].z = p[k].z; }
    sceGumDrawArray(GU_TRIANGLES, TFMT | GU_TRANSFORM_3D, 6, 0, v);
}
static void cquad(V3 a, V3 b, V3 c, V3 d, unsigned int ca, unsigned int cc) {
    Vtx *v = sceGuGetMemory(6 * sizeof(Vtx));
    V3 p[4] = { a, b, c, d };
    unsigned int col[4] = { ca, ca, cc, cc };
    static const int T[6] = { 0, 1, 2, 0, 2, 3 };
    int i;
    for (i = 0; i < 6; i++) { int k = T[i]; v[i].c = col[k]; v[i].x = p[k].x; v[i].y = p[k].y; v[i].z = p[k].z; }
    sceGumDrawArray(GU_TRIANGLES, CFMT | GU_TRANSFORM_3D, 6, 0, v);
}
static void additiveOn(void) { sceGuEnable(GU_BLEND); sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_FIX, 0, 0xffffff); sceGuDepthMask(GU_TRUE); }
static void blendOn(void) { sceGuEnable(GU_BLEND); sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0); }
static void blendOff(void) { sceGuDepthMask(GU_FALSE); sceGuDisable(GU_BLEND); }
/* glow facing the camera (bind texGlow first) */
static void halo(float x, float y, float z, float rx, float ry, unsigned int c) {
    tquad(v3(x - rx, y + ry, z), v3(x + rx, y + ry, z), v3(x + rx, y - ry, z), v3(x - rx, y - ry, z), 0, 0, 1, 1, c, c);
}
/* flat patch on the ground */
static void decal(float x, float y, float z, float rx, float rz, unsigned int c) {
    tquad(v3(x - rx, y, z - rz), v3(x + rx, y, z - rz), v3(x + rx, y, z + rz), v3(x - rx, y, z + rz), 0, 0, 1, 1, c, c);
}

/* =====================================================================
 * Game state, saved progress, upgrades and race modes
 * ===================================================================== */
enum { MENU, MODESEL, GARAGE, COUNT, RACE, PAUSE, DONE };
enum { M_RACE, M_KO, M_ELIM, M_CHECK, M_CHAMP, M_TRIAL, M_CHASE, NMODE };  /* same order as the cards */
enum { U_ENGINE, U_NITRO, U_HANDLING, U_ARMOUR, U_SPONSOR, NUP };
#define CUP 4
#define GHOSTN 1800
#define SAVE_MAGIC 0x4d52554eu
typedef struct {
    unsigned int magic;
    int cr, up[NUP], diff, mode, round, pts[4], ghostN;
    float best[NMODE], ghostT, ghostS[GHOSTN], ghostX[GHOSTN];
} Save;
static Save sv;
static int state = MENU, drifting, boosting, copOn, copUsed, place = 4;
static int menuSel, modeSel, upSel, mode, gate, smashes, recN, won, prize, finalCup, showPts[4];
static float dist, x, speed, nitro, timer, count, heat, noteT, chaseT, clockT, steerVis, spin, camX, fovNow = 58;
static float trackLen = TRACK_LEN, clk, doneWait, wreck[NTRAF], recS[GHOSTN], recX[GHOSTN];
static char note[48], resTitle[40], resMsg[64];
static Car traf[NTRAF], pick[NPICK], cop, riv[NRIV];   /* riv[i].hit means knocked out or not racing */
static const char *RIVNAME[NRIV] = { "Nova", "Kwame", "Yuki" };
static const char *ORD[4] = { "1st", "2nd", "3rd", "4th" };
static const char *UPNAME[NUP] = { "Engine", "Nitro", "Handling", "Armour", "Sponsor" };
static const char *LEVEL[3] = { "Easy", "Normal", "Hard" };
static unsigned int seed = 1;

static void defaults(void) { memset(&sv, 0, sizeof sv); sv.magic = SAVE_MAGIC; sv.diff = 1; }
static void loadSave(void) {
    FILE *f = fopen("midnight.sav", "rb");
    int i, ok = 0;
    if (f) { ok = fread(&sv, sizeof sv, 1, f) == 1 && sv.magic == SAVE_MAGIC; fclose(f); }
    if (!ok) defaults();
    for (i = 0; i < NUP; i++) if (sv.up[i] < 0 || sv.up[i] > 5) sv.up[i] = 0;
    if (sv.diff < 0 || sv.diff > 2) sv.diff = 1;
    if (sv.mode < 0 || sv.mode >= NMODE) sv.mode = 0;
    if (sv.round < 0 || sv.round >= CUP) sv.round = 0;
    if (sv.ghostN < 0 || sv.ghostN > GHOSTN) sv.ghostN = 0;
    modeSel = sv.mode;
}
static void store(void) {
    FILE *f = fopen("midnight.sav", "wb");
    if (f) { fwrite(&sv, sizeof sv, 1, f); fclose(f); }
}
static int upCost(int i) { return 250 * (sv.up[i] + 1); }

/* its own random numbers, so a time trial has the same traffic every run */
static int luck(int n) { seed = seed * 1103515245u + 12345u; return (int)((seed >> 16) % (unsigned)n); }
static float rnd(float a, float b) { return a + (b - a) * luck(10000) / 10000.0f; }
static void say(const char *m) { snprintf(note, sizeof note, "%s", m); noteT = 2.2f; }
static void spawnTraffic(Car *c, float s) {
    c->s = s; c->x = -5.25f + 3.5f * luck(4); c->v = rnd(17, 27); c->col = luck(NKIND); c->hit = 0;
}
static int hasRivals(void) { return mode == M_RACE || mode == M_KO || mode == M_ELIM || mode == M_CHAMP; }
static void reset(void) {
    static const float CUPLEN[CUP] = { 3000, 3600, 4200, 3600 };
    int i;
    mode = sv.mode;
    trackLen = mode == M_CHAMP ? CUPLEN[sv.round] : mode == M_CHECK ? 3600.0f : TRACK_LEN;
    seed = mode == M_TRIAL ? 12345u : (unsigned)rand() + 1u;
    dist = 0; x = 1.75f; speed = 0; nitro = 1; timer = 0; count = 3.0f; heat = 0; noteT = 0;
    copOn = drifting = boosting = 0;
    copUsed = !(mode == M_RACE || mode == M_CHAMP);
    place = 4; chaseT = 0; camX = x; steerVis = 0; recN = 0; gate = 1; clk = mode == M_ELIM ? 15.0f : 18.0f;
    smashes = sv.up[U_ARMOUR] >= 5 ? 7 : 0;
    for (i = 0; i < NRIV; i++) {
        riv[i].s = 8 + i * 7; riv[i].x = -5.25f + 3.5f * (i == 2 ? 3 : i);
        riv[i].v = 0; riv[i].col = i; riv[i].hit = !hasRivals();
        if (riv[i].hit) riv[i].s = -100000;
    }
    for (i = 0; i < NTRAF; i++) { spawnTraffic(&traf[i], 60 + i * 32); wreck[i] = 0; }
    for (i = 0; i < NPICK; i++) { pick[i].s = 250 + i * (trackLen - 400) / NPICK; pick[i].x = -5.25f + 3.5f * luck(4); pick[i].hit = 0; }
    cop.s = -40; cop.x = -1.75f; cop.v = 0;
    if (mode == M_CHASE) { copOn = 1; cop.s = -30; }
    state = COUNT;
    if (mode == M_CHAMP) { char b[32]; snprintf(b, sizeof b, "ROUND %d OF %d", sv.round + 1, CUP); say(b); }
}
static int placing(void) {
    int i, p = 1;
    for (i = 0; i < NRIV; i++) if (!riv[i].hit && riv[i].s > dist) p++;
    return p;
}
static void finish(int w) {
    static const int PRIZE[4] = { 500, 300, 200, 100 }, POINTS[4] = { 10, 7, 5, 3 };
    static const float DIFF[3] = { 0.8f, 1.0f, 1.4f };
    int i, j;
    state = DONE; doneWait = 0.8f; boosting = drifting = 0; copOn = 0; won = w; finalCup = 0; prize = 0;
    place = placing();
    snprintf(resMsg, sizeof resMsg, "Time %d.%d s", (int)timer, (int)(timer * 10) % 10);
    if (mode == M_RACE || mode == M_CHAMP) {
        prize = (int)(PRIZE[place - 1] * DIFF[sv.diff] * (1 + sv.up[U_SPONSOR] * 0.08f));
        snprintf(resTitle, sizeof resTitle, "%s place!", ORD[place - 1]);
        won = place == 1;
        if (mode == M_RACE && (sv.best[mode] == 0 || timer < sv.best[mode])) sv.best[mode] = timer;
    }
    if (mode == M_CHAMP) {
        float at[4] = { dist, riv[0].s, riv[1].s, riv[2].s };
        for (i = 0; i < 4; i++) {
            int better = 0;
            for (j = 0; j < 4; j++) if (at[j] > at[i] || (at[j] == at[i] && j < i)) better++;
            sv.pts[i] += POINTS[better];
        }
        memcpy(showPts, sv.pts, sizeof showPts);
        sv.round++;
        snprintf(resTitle, sizeof resTitle, "Round %d: %s", sv.round, ORD[place - 1]);
        if (sv.round >= CUP) {
            static const int BONUS[4] = { 1500, 700, 300, 0 };
            int rank = 0;
            for (j = 1; j < 4; j++) if (sv.pts[j] > sv.pts[0]) rank++;
            prize += BONUS[rank]; finalCup = 1;
            if (rank) snprintf(resTitle, sizeof resTitle, "Championship: %s", ORD[rank]);
            else snprintf(resTitle, sizeof resTitle, "Champion!");
            sv.round = 0; memset(sv.pts, 0, sizeof sv.pts);
        }
    } else if (mode == M_KO || mode == M_ELIM || mode == M_CHECK) {
        prize = w ? 600 : 100;
        snprintf(resTitle, sizeof resTitle, "%s", w ? "You win!" : mode == M_CHECK ? "Out of time" : "Knocked out");
    } else if (mode == M_CHASE) {
        prize = (int)(timer * 5) + (w ? 300 : 0);
        snprintf(resTitle, sizeof resTitle, "%s", w ? "You escaped!" : "Busted");
    } else if (mode == M_TRIAL) {
        int had = sv.ghostN > 0, beat = !had || timer < sv.ghostT;
        if (had) snprintf(resMsg, sizeof resMsg, "Time %d.%02d s  (ghost %d.%02d)", (int)timer, (int)(timer * 100) % 100, (int)sv.ghostT, (int)(sv.ghostT * 100) % 100);
        snprintf(resTitle, sizeof resTitle, "%s", beat ? (had ? "New record!" : "Ghost saved") : "Time trial");
        if (beat) {
            sv.ghostT = timer; sv.ghostN = recN; sv.best[mode] = timer;
            memcpy(sv.ghostS, recS, recN * sizeof(float)); memcpy(sv.ghostX, recX, recN * sizeof(float));
            if (had) prize = 150;
        }
    }
    sv.cr += prize;
    store();
}
/* knockout and elimination: whoever is last goes */
static void dropLast(void) {
    int i, last = -1, left = 0;
    float low = dist;
    for (i = 0; i < NRIV; i++) if (!riv[i].hit && riv[i].s < low) { low = riv[i].s; last = i; }
    if (last < 0) { finish(0); return; }
    riv[last].hit = 1; riv[last].s = -100000;
    for (i = 0; i < NRIV; i++) left += !riv[i].hit;
    { char b[32]; snprintf(b, sizeof b, "%s IS OUT!", RIVNAME[last]); say(b); }
    if (!left) finish(1);
}
static void menus(unsigned int pressed) {
    /* card to the left / right / above / below */
    static const int LEFT[NMODE] = { 0, 0, 1, 2, 3, 1, 5 }, RIGHT[NMODE] = { 1, 2, 3, 4, 4, 6, 4 };
    static const int VERT[NMODE] = { 0, 1, 5, 6, 4, 2, 3 };
    int ok = (pressed & (PSP_CTRL_CROSS | PSP_CTRL_START)) != 0;
    if (state == MENU) {
        if (pressed & PSP_CTRL_LEFT) menuSel = 1;
        if (pressed & PSP_CTRL_RIGHT) menuSel = 0;
        if (pressed & PSP_CTRL_SQUARE) { state = GARAGE; return; }
        if (ok) state = menuSel ? GARAGE : MODESEL;
    } else if (state == MODESEL) {
        if (pressed & PSP_CTRL_LEFT) modeSel = LEFT[modeSel];
        if (pressed & PSP_CTRL_RIGHT) modeSel = RIGHT[modeSel];
        if (pressed & (PSP_CTRL_UP | PSP_CTRL_DOWN)) modeSel = VERT[modeSel];
        if ((pressed & PSP_CTRL_LTRIGGER) && sv.diff > 0) sv.diff--;
        if ((pressed & PSP_CTRL_RTRIGGER) && sv.diff < 2) sv.diff++;
        if (pressed & PSP_CTRL_CIRCLE) { state = MENU; store(); }
        else if (ok) { sv.mode = modeSel; store(); reset(); }
    } else { /* garage */
        if ((pressed & PSP_CTRL_LEFT) && upSel > 0) upSel--;
        if ((pressed & PSP_CTRL_RIGHT) && upSel < NUP - 1) upSel++;
        if (pressed & PSP_CTRL_CIRCLE) { state = MENU; noteT = 0; return; }
        if (ok) {
            if (sv.up[upSel] >= 5) say("Already maxed");
            else if (sv.cr < upCost(upSel)) say("Not enough credits - go and race!");
            else {
                char b[40];
                sv.cr -= upCost(upSel); sv.up[upSel]++; store();
                snprintf(b, sizeof b, "%s upgraded to level %d", UPNAME[upSel], sv.up[upSel]); say(b);
            }
        }
    }
}
static void update(float dt, unsigned int held, unsigned int pressed, float stick) {
    static const float RIVSKILL[3] = { 0.92f, 1.0f, 1.07f };
    int i, boost, brake;
    float steer = stick, top, grip, soft;

    clockT += dt;
    if (state == MENU || state == MODESEL || state == GARAGE) {
        boosting = 0;
        if (noteT > 0) noteT -= dt;
        menus(pressed);
        return;
    }
    if (state == DONE) {
        doneWait -= dt;
        if (doneWait > 0) return;
        if (pressed & (PSP_CTRL_CROSS | PSP_CTRL_START)) reset();
        else if (pressed & PSP_CTRL_CIRCLE) { state = MODESEL; noteT = 0; }
        return;
    }
    if (pressed & PSP_CTRL_START) { state = state == PAUSE ? RACE : PAUSE; return; }
    if (state == PAUSE) { if (pressed & PSP_CTRL_CIRCLE) { state = MODESEL; noteT = 0; } return; }
    if (state == COUNT) { count -= dt; if (count <= 0) state = RACE; return; }

    if (held & PSP_CTRL_LEFT) steer = -1;
    if (held & PSP_CTRL_RIGHT) steer = 1;
    boost = (held & (PSP_CTRL_CROSS | PSP_CTRL_RTRIGGER)) && nitro > 0;
    brake = (held & (PSP_CTRL_SQUARE | PSP_CTRL_LTRIGGER)) != 0;

    boosting = boost;
    top = boost ? 72 + sv.up[U_NITRO] * 2.0f : 55 + sv.up[U_ENGINE] * 2.5f;
    if (brake) speed -= (drifting ? 12 : 30) * dt;
    else if (speed < top) speed += (boost ? 30 : 14) * (1 + sv.up[U_ENGINE] * 0.05f) * dt;
    else speed -= 12 * dt;
    if (speed < 0) speed = 0;

    drifting = brake && fabsf(steer) > 0.4f && speed > 20;
    if (boost) nitro -= 0.25f * (1 - sv.up[U_NITRO] * 0.1f) * dt;
    if (drifting) nitro += 0.22f * dt;
    nitro = nitro < 0 ? 0 : nitro > 1 ? 1 : nitro;

    grip = 1 + sv.up[U_HANDLING] * 0.0875f;
    x += steer * (drifting ? 12 : 8) * grip * dt * (speed < 15 ? speed / 15 : 1);
    if (fabsf(x) > 7) { x = x > 0 ? 7 : -7; speed -= 20 * dt; if (speed < 0) speed = 0; }
    steerVis += (steer - steerVis) * fminf(1, dt * 9);
    dist += speed * dt;
    timer += dt;
    while (recN < GHOSTN && recN <= timer * 10) { recS[recN] = dist; recX[recN] = x; recN++; }

    soft = 1 - sv.up[U_ARMOUR] * 0.1f;
    for (i = 0; i < NTRAF; i++) {
        Car *c = &traf[i];
        c->s += c->v * dt;
        if (wreck[i] > 0) wreck[i] += dt;
        if (c->s < dist - 45) { spawnTraffic(c, dist + rnd(190, 320)); wreck[i] = 0; }
        if (!c->hit && fabsf(c->s - dist) < 4 && fabsf(c->x - x) < 1.9f) {
            c->hit = 1;
            if (smashes > 0 && speed > 28) { smashes--; wreck[i] = 0.001f; c->v = speed * 1.15f; say("SMASH!"); }
            else { speed *= 1 - 0.5f * soft; x += c->x > x ? -1 : 1; c->v += 8; say("CRASH!"); }
        }
    }
    for (i = 0; i < NRIV; i++) {
        Car *r = &riv[i];
        float goal = (52.0f + i * 2.0f) * RIVSKILL[sv.diff], lane = -5.25f + 3.5f * ((i + (int)(r->s / 260)) % 4);
        int j;
        if (r->hit) continue;
        if (r->s < dist - 60) goal += 7;      /* catch up a little */
        if (r->s > dist + 90) goal -= 7;      /* or wait a little */
        if (r->v < goal) r->v += 13 * dt; else r->v -= 8 * dt;
        for (j = 0; j < NTRAF; j++) /* steer round traffic */
            if (traf[j].s > r->s && traf[j].s - r->s < 30 && fabsf(traf[j].x - lane) < 2)
                lane += lane > 0 ? -3.5f : 3.5f;
        r->x += fmaxf(-5 * dt, fminf(5 * dt, lane - r->x));
        r->s += r->v * dt;
        if (fabsf(r->s - dist) < 4.5f && fabsf(r->x - x) < 2.1f) { /* solid: no driving through each other */
            if (r->s < dist) { r->s = dist - 4.5f; if (r->v > speed) r->v = speed; }
            else { dist = r->s - 4.5f; if (speed > r->v) speed = r->v * 0.96f; }
        }
    }
    place = placing();
    for (i = 0; i < NPICK; i++)
        if (!pick[i].hit && fabsf(pick[i].s - dist) < 3 && fabsf(pick[i].x - x) < 1.7f) {
            pick[i].hit = 1; nitro = nitro + 0.45f > 1 ? 1 : nitro + 0.45f; say("+ NITRO");
        }

    if (!copUsed && dist > trackLen * 0.34f) {
        copUsed = copOn = 1;
        cop.s = dist - 34; cop.x = x > 0 ? x - 4 : x + 4; cop.v = speed + 6; cop.hit = 0;
        heat = 0; chaseT = 0; say("POLICE! OUTRUN THEM");
    }
    if (copOn) {
        float gap = dist - cop.s, goal, dv, dx, chase;
        chaseT += dt;
        if (mode == M_CHASE && gap > 45) { cop.s = dist - 45; gap = 45; }
        chase = mode == M_CHASE ? 47.0f + sv.diff * 3 + fminf(6, chaseT * 0.12f) : 57.0f;
        goal = gap > 45 ? 61 : gap < -3 ? speed - 14 : gap < 3 ? speed : chase;
        dv = goal - cop.v;
        cop.v += dv > 22 * dt ? 22 * dt : dv < -40 * dt ? -40 * dt : dv;
        cop.s += cop.v * dt;
        dx = (gap < 14 ? x + (x > 0 ? -2.2f : 2.2f) : x) - cop.x;
        cop.x += dx > 8 * dt ? 8 * dt : dx < -8 * dt ? -8 * dt : dx;
        heat = fabsf(dist - cop.s) < 7 ? heat + dt : heat - dt * 0.6f;
        if (heat < 0) heat = 0;
        if (mode == M_CHASE) { if (heat > 3) { finish(0); return; } }
        else if (heat > 3) { copOn = 0; speed *= 0.25f; say("BUSTED! +10 SECONDS"); timer += 10; }
        else if (gap > 80 || chaseT > 28) { copOn = 0; say("YOU SHOOK THEM OFF"); }
    }
    if (noteT > 0) noteT -= dt;

    if (mode == M_CHECK) {
        static const float BONUS[3] = { 10.0f, 8.8f, 8.0f };
        clk -= dt;
        if (dist >= gate * 400 && gate * 400 < trackLen) { gate++; clk += BONUS[sv.diff]; say("CHECKPOINT!"); }
        if (clk <= 0 && dist < trackLen) { finish(0); return; }
    } else if (mode == M_KO) {
        if (gate < 4 && dist >= gate * trackLen / 4) { gate++; dropLast(); }
    } else if (mode == M_ELIM) {
        clk -= dt;
        if (clk <= 0) { clk = 12; dropLast(); }
    }
    if (state == RACE && dist >= trackLen)
        finish(mode == M_KO || mode == M_ELIM ? placing() == 1 : 1);
}

/* =====================================================================
 * The world
 * ===================================================================== */
static float curveK, hillBase, hillSlope;
static float hillY(float s) { return sinf(s * 0.011f) * 3.2f + sinf(s * 0.027f) * 0.8f; }
static void setBend(void) {
    curveK = 0.00055f * sinf(dist * 0.0047f) + 0.00025f * sinf(dist * 0.0121f);
    hillBase = hillY(dist);
    hillSlope = (hillY(dist + 1) - hillY(dist - 1)) * 0.5f;
}
/* how far the road has moved sideways and up at world depth z (negative is ahead) */
static float bx(float z) { return z < 0 ? curveK * z * z : 0; }
static float by(float z) { float a = z < 0 ? -z : 0; return (hillY(dist + a) - hillBase - hillSlope * a) * (a > 0); }

/* one band of ground between two x positions, following the road */
static void band(float x0, float x1, float y, float z0, float z1, float u0, float u1, float v0, float v1, unsigned int c) {
    float a0 = bx(z0), a1 = bx(z1), h0 = by(z0) + y, h1 = by(z1) + y;
    tquad(v3(x0 + a1, h1, z1), v3(x1 + a1, h1, z1), v3(x1 + a0, h0, z0), v3(x0 + a0, h0, z0), u0, v1, u1, v0, c, c);
}
static float frac(float v) { return v - floorf(v); }
/* s is distance along the track; z = dist - s */
static void drawGround(float sNear, float sFar) {
    float s = floorf(sNear / 4) * 4;
    identity();
    while (s < sFar) {
        float ahead = s - dist, len = fabsf(ahead) < 48 ? 4.0f : fabsf(ahead) < 104 ? 8.0f : 16.0f;
        float z0 = dist - s, z1 = dist - (s + len);
        int k, i;
        /* road */
        texUse(&texRoad);
        {
            float v0 = frac(s / 16), v1 = v0 + len / 16;
            int cols = fabsf(ahead) < 40 ? 4 : 2;
            for (i = 0; i < cols; i++)
                band(-7 + 14.0f * i / cols, -7 + 14.0f * (i + 1) / cols, 0, z0, z1, (float)i / cols, (float)(i + 1) / cols, v0, v1, RGB(236,236,248));
        }
        /* gravel shoulder and sand */
        texUse(&texSand);
        for (k = -1; k <= 1; k += 2) {
            static const float E[] = { 8.0f, 10.4f, 14.5f, 20, 28, 42, 70 };
            static const unsigned int C[] = { RGB(108,96,100), RGB(192,140,96), RGB(180,130,90), RGB(166,118,86), RGB(140,100,82), RGB(112,82,80) };
            int from = len > 8 ? 1 : 0;
            if (from) band(k > 0 ? 8.0f : -10.4f, k > 0 ? 10.4f : -8.0f, 0, z0, z1, 0, 0.5f, frac(s / 8), frac(s / 8) + len / 8, C[0]);
            for (i = from; i < 6; i++) {
                float a = k > 0 ? E[i] : -E[i + 1], b = k > 0 ? E[i + 1] : -E[i];
                float u = frac(a / 9), v = frac(s / 9);
                band(a, b, i > 1 ? -0.02f : 0, z0, z1, u, u + (b - a) / 9, v, v + len / 9, C[i]);
            }
        }
        /* red and white kerbs */
        texOff();
        for (k = -1; k <= 1; k += 2) {
            int pieces = len < 8 ? 2 : 1;
            for (i = 0; i < pieces; i++) {
                float a = z0 - len * i / pieces, b = z0 - len * (i + 1) / pieces;
                unsigned int c = pieces == 2 ? (i ? RGB(232,232,242) : RGB(196,34,52)) : RGB(210,130,146);
                float x0 = k > 0 ? 7.0f : -8.0f, x1 = x0 + 1;
                cquad(v3(x0 + bx(b), by(b), b), v3(x1 + bx(b), by(b), b), v3(x1 + bx(a), by(a), a), v3(x0 + bx(a), by(a), a), c, c);
            }
        }
        s += len;
    }
}

static int mirroring;
static float viewX; /* camera's sideways position */
/* skip anything that is off the sides of the screen */
static int inView(float px, float z, float radius) {
    float depth = mirroring ? z : 7.1f - z;
    if (mirroring) return 1;
    return fabsf(px - viewX) < fmaxf(depth, 0) * 1.12f + radius;
}
/* scenery is tied to fixed places along the road */
static void drawScenery(float sNear, float sFar, int hills) {
    int id, k;
    float s, z;
    /* guard rails: short detailed pieces close by, long plain ones further off */
    for (s = floorf(sNear / 8) * 8; s < sFar && s - dist < 140; s += 8) {
        int far = s - dist > 36 || mirroring, n = far ? 1 : 2, j;
        float len = 8.0f / n;
        for (j = 0; j < n; j++) {
            z = dist - (s + j * len);
            for (k = -1; k <= 1; k += 2) { /* the model is shared: mirrored for the left side */
                float ex = bx(z - len) - bx(z), dy = by(z - len) - by(z);
                if (!inView(k * 10.4f + bx(z - len), z - len, 2)) continue;
                place_(k * 10.4f + bx(z), by(z), z, atanf(-ex / len), (float)k, 1, 1);
                if (dy != 0) sceGumRotateX(atanf(dy / len));
                drawMesh(far ? mRailFar : mRail);
            }
        }
    }
    /* lamps every 30 m, alternating sides */
    for (id = (int)ceilf((sNear - 15) / 30); id * 30 + 15 < sFar; id++) {
        s = id * 30.0f + 15; z = dist - s; k = (id & 1) ? 1 : -1;
        place_(k * 11.1f + bx(z), by(z), z, 0, (float)k, 1, 1);
        drawMesh(mLamp);
    }
    /* cacti, boulders, tufts */
    for (id = (int)floorf(sNear / 6); id * 6 < sFar; id++)
        for (k = -1; k <= 1; k += 2) {
            int h = id * 4 + (k > 0);
            float a = frand(h * 11 + 1), sc;
            s = id * 6.0f + frand(h * 11 + 2) * 5; z = dist - s;
            if (a < (mirroring ? 0.15f : 0.34f) && s - dist < 120) {
                sc = 0.65f + frand(h * 11 + 3) * 0.65f;
                {
                    float px = k * (12.4f + frand(h * 11 + 4) * 20) + bx(z);
                    if (inView(px, z, 2)) { place_(px, by(z), z, frand(h * 11 + 5) * 6, sc, sc, sc); drawMesh(mCactus); }
                }
            }
            if (frand(h * 11 + 6) < 0.45f) {
                float px = 12.0f + frand(h * 11 + 7) * 17;
                sc = 0.35f + frand(h * 11 + 8) * 1.0f;
                if (inView(k * px + bx(z - 2), z - 2, 2) && s - dist < 100) {
                    place_(k * px + bx(z - 2), by(z - 2) - 0.1f, z - 2, frand(h * 11 + 9) * 6, sc * 1.25f, sc * 0.85f, sc);
                    drawMesh(mRock[(unsigned)h % 3]);
                }
            }
        }
    /* mesas on the horizon */
    if (hills)
        for (id = (int)floorf(sNear / 30); id * 30 < sFar; id++)
            for (k = -1; k <= 1; k += 2) {
                int h = id * 2 + (k > 0) + 9000;
                float w = 9 + frand(h * 7) * 10, ht = 8 + frand(h * 7 + 1) * 15;
                s = id * 30.0f + frand(h * 7 + 2) * 14; z = dist - s;
                if (z > -14 || !inView(k * (46 + frand(h * 7 + 3) * 22) + bx(z), z, w + 4)) continue;
                place_(k * (46 + frand(h * 7 + 3) * 22) + bx(z), by(z) - 0.6f, z, frand(h * 7 + 4) * 6, w, ht, w);
                drawMesh(mMesa[(unsigned)h % 3]);
            }
}
static void drawTufts(float sNear, float sFar) {
    int id, k;
    sceGuEnable(GU_ALPHA_TEST);
    sceGuAlphaFunc(GU_GREATER, 96, 0xff);
    texUse(&texTuft);
    identity();
    for (id = (int)floorf(sNear / 3); id * 3 < sFar && id * 3 - dist < 46; id++)
        for (k = -1; k <= 1; k += 2) {
            int h = id * 2 + (k > 0) + 555;
            float s = id * 3.0f + frand(h * 5) * 2.5f, z = dist - s, sz = 0.35f + frand(h * 5 + 1) * 0.5f;
            float px = k * (10.9f + frand(h * 5 + 2) * frand(h * 5 + 3) * 13) + bx(z), y = by(z);
            if (frand(h * 5 + 4) > 0.7f) continue;
            tquad(v3(px - sz, y + sz * 1.5f, z), v3(px + sz, y + sz * 1.5f, z), v3(px + sz, y, z), v3(px - sz, y, z), 0, 0, 1, 1, RGB(214,200,196), RGB(190,170,160));
        }
    texOff();
    sceGuDisable(GU_ALPHA_TEST);
}
/* advert boards every 190 m */
static void drawSigns(float sNear, float sFar) {
    int id;
    for (id = (int)ceilf((sNear - 90) / 190); id * 190 + 90 < sFar; id++) {
        float s = id * 190.0f + 90, z = dist - s, k = (id & 1) ? -1.0f : 1.0f;
        float cx = k * 14.2f + bx(z), y = by(z);
        if (id < 0) continue;
        identity();
        texOff();
        cquad(v3(cx - 2.0f, y + 2.8f, z), v3(cx - 1.75f, y + 2.8f, z), v3(cx - 1.75f, y, z), v3(cx - 2.0f, y, z), RGB(90,94,112), RGB(50,52,66));
        cquad(v3(cx + 1.75f, y + 2.8f, z), v3(cx + 2.0f, y + 2.8f, z), v3(cx + 2.0f, y, z), v3(cx + 1.75f, y, z), RGB(90,94,112), RGB(50,52,66));
        texUse(&texSign[id % 3]);
        tquad(v3(cx - 3.0f, y + 5.6f, z), v3(cx + 3.0f, y + 5.6f, z), v3(cx + 3.0f, y + 2.6f, z), v3(cx - 3.0f, y + 2.6f, z), 0, 0, 1, 1, WHITE, RGB(200,200,214));
        texOff();
    }
}

static int trafficModel(const Car *c) { return (int)c->col % NKIND; }
static void drawCar(Mesh body, Mesh wheel, float px, float y, float z, float yaw, float wx, float a0, float a1) {
    int k, i;
    place_(px, y, z, yaw, 1, 1, 1);
    drawMesh(body);
    for (k = -1; k <= 1; k += 2)
        for (i = 0; i < 2; i++) {
            ScePspFVector3 t = { px, y, z }, o = { k * wx, 0.425f, i ? a1 : a0 };
            identity();
            sceGumTranslate(&t);
            if (yaw != 0) sceGumRotateY(yaw);
            sceGumTranslate(&o);
            if (k < 0) sceGumRotateY(PI);
            sceGumRotateX(k * -spin);
            drawMesh(wheel);
        }
}
static int visible(float z, float zNear, float zFar) { return z < zNear && z > zFar; }
static void drawTrafficCar(int model, float px, float s, float zNear, float zFar, float w) {
    float z = dist - s, yaw = 0, up = 0;
    int truck = TRAFSTYLE[model] == TRUCK;
    if (!visible(z, zNear, zFar) || !inView(px + bx(z), z, 8)) return;
    if (w > 0) { /* smashed: spins off the road */
        float t = fminf(w, 1.1f);
        yaw = t * 7; up = fmaxf(0, 9 * t - 8.5f * t * t); px += (px > x ? 1 : -1) * t * 9;
    }
    drawCar(mTraf[model], mWheel[2], px + bx(z), by(z) + up, z, yaw, truck ? 0.9f : 0.84f, truck ? -1.6f : -1.42f, truck ? 1.45f : 1.42f);
}
static void carShadow(float px, float s, float len, float zNear, float zFar) {
    float z = dist - s;
    if (visible(z, zNear, zFar)) decal(px + bx(z), by(z) + 0.04f, z, 1.5f, len, WHITE);
}
static float heroYaw(void) { return -steerVis * (drifting ? 0.26f : 0.07f) * clampf(speed / 20, 0, 1); }

static void drawTraffic(float zNear, float zFar) {
    int i;
    float cz = dist - cop.s;
    for (i = 0; i < NTRAF; i++) drawTrafficCar(trafficModel(&traf[i]), traf[i].x, traf[i].s, zNear, zFar, wreck[i]);
    for (i = 0; i < NRIV; i++) {
        float z = dist - riv[i].s;
        if (!riv[i].hit && visible(z, zNear, zFar) && inView(riv[i].x + bx(z), z, 3)) {
            int close = z > -16 && !mirroring;
            drawCar(close ? mRiv[i] : mRivLo[i], mWheel[close ? 1 : 2], riv[i].x + bx(z), by(z), z, 0, 0.86f, -1.42f, 1.42f);
        }
    }
    if (copOn && visible(cz, zNear, zFar)) drawCar(mCop, mWheel[1], cop.x + bx(cz), by(cz), cz, 0, 0.86f, -1.42f, 1.42f);
}

static void camera(float ex, float ey, float ez, float ax, float ay, float az, float fov, float aspect, int mirrored) {
    ScePspFVector3 eye = { ex, ey, ez }, at = { ax, ay, az }, up = { 0, 1, 0 }, flip = { -1, 1, 1 };
    sceGumMatrixMode(GU_PROJECTION); sceGumLoadIdentity();
    if (mirrored) sceGumScale(&flip);
    sceGumPerspective(fov, aspect, 1.0f, 260);
    sceGumMatrixMode(GU_VIEW); sceGumLoadIdentity(); sceGumLookAt(&eye, &at, &up);
    identity();
}

/* ---------- 2D drawing ---------- */
static void rect2(float x0, float y0, float x1, float y1, unsigned int top, unsigned int bot) {
    Vtx *v = sceGuGetMemory(6 * sizeof(Vtx));
    float px[6] = { x0, x1, x1, x0, x1, x0 }, py[6] = { y0, y0, y1, y0, y1, y1 };
    unsigned int c[6] = { top, top, bot, top, bot, bot };
    int i;
    for (i = 0; i < 6; i++) { v[i].c = c[i]; v[i].x = px[i]; v[i].y = py[i]; v[i].z = 0; }
    sceGuDrawArray(GU_TRIANGLES, CFMT | GU_TRANSFORM_2D, 6, 0, v);
}
static void rect(float x0, float y0, float w, float h, unsigned int c) { rect2(x0, y0, x0 + w, y0 + h, c, c); }
static void quad2(float ax, float ay, float bx_, float by_, float cx, float cy, float dx, float dy, unsigned int top, unsigned int bot) {
    Vtx *v = sceGuGetMemory(6 * sizeof(Vtx));
    float px[6] = { ax, bx_, cx, ax, cx, dx }, py[6] = { ay, by_, cy, ay, cy, dy };
    unsigned int c[6] = { top, top, bot, top, bot, bot };
    int i;
    for (i = 0; i < 6; i++) { v[i].c = c[i]; v[i].x = px[i]; v[i].y = py[i]; v[i].z = 0; }
    sceGuDrawArray(GU_TRIANGLES, CFMT | GU_TRANSFORM_2D, 6, 0, v);
}
/* rounded rectangle with a vertical colour gradient */
static void rrect(float x0, float y0, float w, float h, float r, unsigned int top, unsigned int bot) {
    Vtx *v = sceGuGetMemory(22 * sizeof(Vtx));
    int i, n = 0;
    float cx = x0 + w / 2, cy = y0 + h / 2;
    v[n].x = cx; v[n].y = cy; v[n].z = 0; v[n++].c = mixc(top, bot, 0.5f);
    for (i = 0; i <= 20; i++) {
        int q = (i % 20) / 5, j = (i % 20) % 5;
        float a = (q * 90 + j * 22.5f) * PI / 180;
        float ox = (q == 0 || q == 3) ? x0 + w - r : x0 + r, oy = q < 2 ? y0 + h - r : y0 + r;
        float px = ox + cosf(a) * r, py = oy + sinf(a) * r;
        v[n].x = px; v[n].y = py; v[n].z = 0; v[n++].c = mixc(top, bot, clampf((py - y0) / h, 0, 1));
    }
    sceGuDrawArray(GU_TRIANGLE_FAN, CFMT | GU_TRANSFORM_2D, n, 0, v);
}
static void arc(float cx, float cy, float r0, float r1, float a0, float a1, unsigned int c) {
    int i, n = 2 + (int)(fabsf(a1 - a0) * 8);
    Vtx *v = sceGuGetMemory((n + 1) * 2 * sizeof(Vtx));
    for (i = 0; i <= n; i++) {
        float a = a0 + (a1 - a0) * i / n;
        v[i * 2].x = cx + cosf(a) * r0; v[i * 2].y = cy + sinf(a) * r0;
        v[i * 2 + 1].x = cx + cosf(a) * r1; v[i * 2 + 1].y = cy + sinf(a) * r1;
        v[i * 2].z = v[i * 2 + 1].z = 0; v[i * 2].c = v[i * 2 + 1].c = c;
    }
    sceGuDrawArray(GU_TRIANGLE_STRIP, CFMT | GU_TRANSFORM_2D, (n + 1) * 2, 0, v);
}
static void line2d(float x0, float y0, float x1, float y1, unsigned int c0, unsigned int c1) {
    Vtx *v = sceGuGetMemory(2 * sizeof(Vtx));
    v[0].x = x0; v[0].y = y0; v[0].z = 0; v[0].c = c0;
    v[1].x = x1; v[1].y = y1; v[1].z = 0; v[1].c = c1;
    sceGuDrawArray(GU_LINES, CFMT | GU_TRANSFORM_2D, 2, 0, v);
}
/* ---------- text ---------- */
#define SLANT 0.2f
static float advance(char ch) { return ch == ' ' ? 10 : (ch == 'i' || ch == 'l' || ch == '.' || ch == ':' || ch == '!' || ch == 'I' || ch == '1') ? 13 : (ch == 'm' || ch == 'w' || ch == 'M' || ch == 'W') ? 22 : 20; }
static float textWidth(const char *t, float s) { float w = 0; for (; *t; t++) w += advance(*t) * s; return w; }
/* size is the capital height in pixels */
static void text(float px, float py, float size, unsigned int c, const char *t) {
    float s = size / 21.2f;
    int len = strlen(t), n = 0;
    TVtx *v = sceGuGetMemory((len + 1) * 6 * sizeof(TVtx));
    texUse(&texFont);
    sceGuTexFilter(GU_LINEAR, GU_LINEAR);
    for (; *t; px += advance(*t) * s, t++) {
        int g = glyphIndex[(int)(unsigned char)*t & 127], i;
        float u, w, x0, y0, x1, y1, sl, ax[4], ay[4], au[4], av[4];
        static const int T[6] = { 0, 1, 2, 0, 2, 3 };
        if (!g) continue;
        g--; u = (float)((g % 10) * CW); w = (float)((g / 10) * CH);
        x0 = px + (advance(*t) * s - CW * s) * 0.5f; y0 = py - 3.5f * s; x1 = x0 + CW * s; y1 = y0 + CH * s; sl = SLANT * CH * s * 0.5f;
        ax[0] = x0 + sl; ax[1] = x1 + sl; ax[2] = x1 - sl; ax[3] = x0 - sl;
        ay[0] = ay[1] = y0; ay[2] = ay[3] = y1;
        au[0] = au[3] = u; au[1] = au[2] = u + CW; av[0] = av[1] = w; av[2] = av[3] = w + CH;
        for (i = 0; i < 6; i++, n++) { int k = T[i]; v[n].u = au[k]; v[n].v = av[k]; v[n].c = c; v[n].x = ax[k]; v[n].y = ay[k]; v[n].z = 0; }
    }
    if (n) sceGuDrawArray(GU_TRIANGLES, TFMT | GU_TRANSFORM_2D, n, 0, v);
    texOff();
}
static void stext(float px, float py, float size, unsigned int c, unsigned int shadow, float off, const char *t) {
    text(px + off, py + off, size, shadow, t);
    text(px, py, size, c, t);
}
static void centre(float cx, float py, float size, unsigned int c, const char *t) {
    stext(cx - textWidth(t, size / 21.2f) / 2, py, size, c, RGBA(0,0,0,170), 1, t);
}

/* ---------- sky ---------- */
static void ridge(float base, float amp, float shift, int seed, unsigned int top, unsigned int bot) {
    int i, n = 61;
    Vtx *v = sceGuGetMemory(n * 2 * sizeof(Vtx));
    float off = frac(shift / 512) * 64;
    int o = (int)off;
    for (i = 0; i < n; i++) {
        int k = (i + o) & 63;
        float h = frand(seed + k / 4 * 17) * (1 - (k % 4) / 4.0f) + frand(seed + ((k / 4 + 1) & 15) * 17) * ((k % 4) / 4.0f);
        h = h * h * amp + frand(seed + 900 + k) * amp * 0.16f;
        v[i * 2].x = v[i * 2 + 1].x = (i - (off - o)) * 8.4f - 8;
        v[i * 2].y = base - h; v[i * 2 + 1].y = base + 2;
        v[i * 2].c = top; v[i * 2 + 1].c = bot;
        v[i * 2].z = v[i * 2 + 1].z = 0;
    }
    sceGuDrawArray(GU_TRIANGLE_STRIP, CFMT | GU_TRANSFORM_2D, n * 2, 0, v);
}
static void glow2d(float cx, float cy, float rx, float ry, unsigned int c) {
    TVtx *v = sceGuGetMemory(2 * sizeof(TVtx));
    v[0].u = 0; v[0].v = 0; v[0].c = c; v[0].x = cx - rx; v[0].y = cy - ry; v[0].z = 0;
    v[1].u = 64; v[1].v = 64; v[1].c = c; v[1].x = cx + rx; v[1].y = cy + ry; v[1].z = 0;
    sceGuDrawArray(GU_SPRITES, TFMT | GU_TRANSFORM_2D, 2, 0, v);
}
static void sky(float hz) {
    int i;
    float pan = dist * 0.05f + curveK * 260000.0f * 0.35f;
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    rect2(0, 0, 480, hz * 0.55f, RGB(7,10,30), RGB(22,32,78));
    rect2(0, hz * 0.55f, 480, hz, RGB(22,32,78), RGB(104,68,124));
    rect2(0, hz, 480, 272, FOG, FOG);
    for (i = 0; i < 110; i++) { /* stars */
        unsigned int h = hash(i + 11);
        int px = ((int)(h % 520) - (int)(pan * 0.2f)) % 480;
        int b = 120 + (h >> 24) % 135;
        if (px < 0) px += 480;
        rect((float)px, (float)((h >> 9) % (int)(hz - 22)), (h & 31) == 0 ? 2 : 1, (h & 31) == 0 ? 2 : 1, RGB(b * 9 / 10, b * 9 / 10, b));
    }
    additiveOn();
    texUse(&texGlow);
    glow2d(368 - curveK * 40000, hz - 72, 46, 46, RGBA(120,140,220,110));
    glow2d(240, hz + 2, 260, 34, RGBA(190,80,150,120));
    texOff();
    sceGuDisable(GU_BLEND);
    sceGuDepthMask(GU_FALSE);
    arc(368 - curveK * 40000, hz - 72, 0, 9, 0, 2 * PI, RGB(232,234,255));
    ridge(hz + 1, 34, pan * 0.5f, 40, RGB(58,50,104), RGB(82,62,116));
    ridge(hz + 2, 18, pan, 140, RGB(38,32,70), RGB(60,46,92));
    blendOn();
    texUse(&texGlow);
    for (i = 0; i < 80; i++) { /* city lights */
        unsigned int h = hash(i + 500);
        static const unsigned int L[4] = { RGB(255,190,110), RGB(150,200,255), RGB(255,100,180), RGB(255,235,180) };
        float px = (float)(((int)(h % 480) - (int)pan) % 480), py = hz - 1 - (float)((h >> 10) % 11) * ((h >> 16) % 3 == 0 ? 1.4f : 0.5f);
        float r = (h & 15) == 0 ? 3.5f : 1.6f;
        if (px < 0) px += 480;
        glow2d(px, py, r, r, L[(h >> 20) & 3]);
    }
    texOff();
    sceGuDisable(GU_BLEND);
}

/* ---------- glows and other see-through things ---------- */
static void carLights(float px, float s, float y0, float zNear, float zFar, unsigned int c) {
    float z = dist - s;
    int k;
    if (!visible(z, zNear, zFar)) return;
    for (k = -1; k <= 1; k += 2) halo(px + bx(z) + k * 0.62f, by(z) + y0, z + 2.36f, 0.48f, 0.24f, c);
}
static void flame(float px, float y, float z) {
    float len = 0.9f + (rand() % 100) / 130.0f;
    unsigned int a = RGBA(255,236,170,235), b = RGBA(255,90,20,0);
    cquad(v3(px - 0.09f, y, z), v3(px + 0.09f, y, z), v3(px + 0.02f, y - 0.02f, z + len), v3(px - 0.02f, y - 0.02f, z + len), a, b);
    cquad(v3(px, y + 0.09f, z), v3(px, y - 0.09f, z), v3(px, y - 0.02f, z + len), v3(px, y + 0.02f, z + len), a, b);
}
static void effects(float zFar) {
    int i, id, k;
    float cz = dist - cop.s, z;
    int blink = (int)(timer * 6) & 1;
    identity();
    additiveOn();
    texUse(&texGlow);
    for (id = (int)ceilf((dist - 2 - 15) / 30); id * 30 + 15 < dist - zFar; id++) { /* street lamps */
        z = dist - (id * 30.0f + 15); k = (id & 1) ? 1 : -1;
        halo(k * 8.7f + bx(z), by(z) + 7.45f, z, 1.5f, 1.15f, RGBA(255,214,150,190));
        decal(k * 6.6f + bx(z), by(z) + 0.06f, z, 5.0f, 8.0f, RGBA(255,168,84,90));
    }
    for (i = 0; i < NRIV; i++) if (!riv[i].hit) carLights(riv[i].x, riv[i].s, 0.76f, 3, -110, RGBA(255,40,50,130));
    for (i = 0; i < NTRAF; i++) if (wreck[i] == 0) carLights(traf[i].x, traf[i].s, TRAFSTYLE[trafficModel(&traf[i])] == TRUCK ? 0.64f : 0.8f, 3, -110, RGBA(255,40,50,120));
    for (i = 0; i < NPICK; i++) {
        z = dist - pick[i].s;
        if (!pick[i].hit && visible(z, 3, -140)) {
            halo(pick[i].x + bx(z), by(z) + 1.0f, z, 1.5f, 1.5f, RGBA(39,224,255,170));
            decal(pick[i].x + bx(z), by(z) + 0.07f, z, 1.5f, 2.4f, RGBA(39,224,255,90));
        }
    }
    if (copOn && cz < 4) {
        halo(cop.x + bx(cz) + (blink ? -0.35f : 0.35f), by(cz) + 1.55f, cz + 0.3f, 2.4f, 1.4f, blink ? RGBA(255,30,30,210) : RGBA(40,90,255,210));
        decal(cop.x + bx(cz), by(cz) + 0.07f, cz, 4.0f, 5.0f, blink ? RGBA(255,30,30,90) : RGBA(40,90,255,90));
    }
    /* the player's tail lights, underglow and headlight wash */
    decal(x, 0.06f, 0.2f, 2.1f, 3.2f, RGBA(255,50,160,75));
    decal(x - steerVis, 0.07f, -12.0f, 3.6f, 9.0f, RGBA(160,180,255,55));
    for (k = -1; k <= 1; k += 2) halo(x + k * 0.66f, 0.76f, 2.42f, 0.5f, 0.24f, RGBA(255,30,40,150));
    texOff();
    if (boosting) {
        for (k = -1; k <= 1; k += 2) flame(x + k * 0.3f + sinf(heroYaw()) * 2.35f, 0.6f, 2.36f * cosf(heroYaw()));
        texUse(&texGlow);
        for (k = -1; k <= 1; k += 2) halo(x + k * 0.3f + sinf(heroYaw()) * 2.4f, 0.6f, 2.45f, 0.45f, 0.4f, RGBA(255,160,60,200));
        texOff();
    }
    blendOff();
}

/* your best time trial, as a see-through car */
static int ghostAt(float t, float *s, float *gx) {
    float f = t * 10;
    int i = (int)f, j;
    if (sv.ghostN < 2) return 0;
    if (i >= sv.ghostN - 1) { *s = trackLen + 20; *gx = sv.ghostX[sv.ghostN - 1]; return 1; }
    j = i + 1; f -= i;
    *s = lerpf(sv.ghostS[i], sv.ghostS[j], f); *gx = lerpf(sv.ghostX[i], sv.ghostX[j], f);
    return 1;
}
static void drawGhost(void) {
    float s, gx, z;
    if (!ghostAt(timer, &s, &gx)) return;
    z = dist - s;
    if (!visible(z, 4, -150)) return;
    sceGuEnable(GU_BLEND);
    sceGuBlendFunc(GU_ADD, GU_FIX, GU_FIX, 0x00806040, 0x00b0b0b0);
    sceGuDepthMask(GU_TRUE);
    drawCar(mRivLo[0], mWheel[2], gx + bx(z), by(z), z, 0, 0.86f, -1.42f, 1.42f);
    blendOff();
}

/* ---------- the race view ---------- */
static void drawWorld(void) {
    int i;
    float fov = fovNow, horizon, cx = camX * 0.85f, z;
    float pitch = atanf((2.85f - 0.9f) / (7.1f + 8.0f)), focal = 136.0f / tanf(fov * PI / 360);
    horizon = 136 - tanf(pitch) * focal;
    setBend();
    sky(horizon);
    mirroring = 0; viewX = cx;
    camera(cx, 2.85f, 7.1f, camX * 0.92f, 0.9f, -8, fov, 480.0f / 272.0f, 0);
    sceGuEnable(GU_DEPTH_TEST);
    sceGuDepthMask(GU_FALSE);
    sceGuFog(45, 215, FOG);
    sceGuEnable(GU_FOG);

    drawGround(dist - 5, dist + 200);
    /* soft shadows lie on the road, under everything else */
    identity();
    blendOn(); sceGuDepthMask(GU_TRUE);
    texUse(&texShadow);
    for (i = 0; i < NTRAF; i++) if (wreck[i] == 0) carShadow(traf[i].x, traf[i].s, TRAFSTYLE[trafficModel(&traf[i])] == TRUCK ? 3.2f : 2.7f, 4, -90);
    for (i = 0; i < NRIV; i++) if (!riv[i].hit) carShadow(riv[i].x, riv[i].s, 2.7f, 4, -90);
    if (copOn) carShadow(cop.x, cop.s, 2.7f, 4, -90);
    decal(x, 0.04f, 0.15f, 1.55f, 2.75f, WHITE);
    texOff();
    blendOff();

    drawScenery(dist - 3, dist + 205, 1);
    drawTufts(dist - 3, dist + 70);
    drawSigns(dist - 3, dist + 180);
    drawTraffic(4.5f, -180);
    for (i = 0; i < NPICK; i++) {
        z = dist - pick[i].s;
        if (!pick[i].hit && visible(z, 4, -170)) {
            float a = clockT * 2.5f + i, r = 0.5f, px = pick[i].x + bx(z), y = by(z) + 1.0f + sinf(clockT * 3 + i) * 0.12f;
            int k;
            identity();
            for (k = 0; k < 4; k++) { /* spinning nitro crystal */
                float p = a + k * PI / 2, q = p + PI / 2;
                V3 A = v3(px + cosf(p) * r, y, z + sinf(p) * r), B = v3(px + cosf(q) * r, y, z + sinf(q) * r);
                unsigned int c = (k & 1) ? RGB(39,224,255) : RGB(150,245,255);
                cquad(v3(px, y + 0.7f, z), v3(px, y + 0.7f, z), B, A, c, c);
                cquad(v3(px, y - 0.7f, z), v3(px, y - 0.7f, z), A, B, RGB(20,140,200), RGB(20,140,200));
            }
        }
    }
    { /* checkpoint and lap gates, then the finish */
        float step = mode == M_CHECK ? 400.0f : mode == M_KO ? trackLen / 4 : trackLen;
        for (i = 1; i * step <= trackLen + 1; i++) {
            z = dist - i * step;
            if (visible(z, 5, -190)) { place_(bx(z), by(z), z, 0, 1, 1, 1); drawMesh(mArch); }
        }
    }
    drawCar(mHero, mWheel[0], x, 0, 0, heroYaw(), 0.93f, -1.45f, 1.4f);
    if (copOn && dist - cop.s < 6) { /* roof light bar */
        int blink = (int)(timer * 6) & 1, k;
        z = dist - cop.s;
        identity();
        for (k = -1; k <= 1; k += 2) {
            float px = cop.x + bx(z) + k * 0.25f, y = by(z) + 1.43f;
            unsigned int c = k < 0 ? (blink ? RGB(255,40,40) : RGB(100,10,14)) : (blink ? RGB(20,30,110) : RGB(70,130,255));
            cquad(v3(px - 0.22f, y + 0.17f, z + 0.42f), v3(px + 0.22f, y + 0.17f, z + 0.42f), v3(px + 0.22f, y, z + 0.42f), v3(px - 0.22f, y, z + 0.42f), c, c);
            cquad(v3(px - 0.22f, y + 0.17f, z + 0.08f), v3(px + 0.22f, y + 0.17f, z + 0.08f), v3(px + 0.22f, y + 0.17f, z + 0.42f), v3(px - 0.22f, y + 0.17f, z + 0.42f), scalec(c, 1.3f), c);
        }
    }
    if (mode == M_TRIAL && sv.ghostN > 1) drawGhost();
    effects(-170);
}
/* rear-view mirror: a second, smaller view looking back */
#define MIRX 170
#define MIRY 22
#define MIRW 140
#define MIRH 36
static void mirror(void) {
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    rect(MIRX - 2, MIRY - 2, MIRW + 4, MIRH + 4, RGB(74,80,108));
    sceGuScissor(MIRX, MIRY, MIRW, MIRH);
    sceGuViewport(2048 - 240 + MIRX + MIRW / 2, 2048 - 136 + MIRY + MIRH / 2, MIRW, MIRH);
    sceGuClearDepth(0);
    sceGuClear(GU_DEPTH_BUFFER_BIT);
    rect2(MIRX, MIRY, MIRX + MIRW, MIRY + MIRH * 0.5f, RGB(12,18,48), RGB(84,60,112));
    rect(MIRX, MIRY + MIRH * 0.5f, MIRW, MIRH * 0.5f, FOG);
    camera(x, 2.2f, 1.6f, x, 1.5f, 20, 24, (float)MIRW / MIRH, 1);
    sceGuEnable(GU_DEPTH_TEST);
    sceGuEnable(GU_FOG);
    sceGuFog(30, 130, FOG);
    mirroring = 1;
    drawGround(dist - 96, dist - 2);
    drawScenery(dist - 56, dist - 8, 0);
    drawTraffic(70, 5);
    mirroring = 0;
    sceGuViewport(2048, 2048, 480, 272);
    sceGuScissor(0, 0, 480, 272);
}

/* ---------- title screen and garage: the car on a turntable ---------- */
static void showroom(int garage) {
    int i, k;
    float a = 2.25f + clockT * 0.35f;
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    rect2(0, 0, 480, 150, RGB(8,9,22), RGB(30,26,66));
    rect2(0, 150, 480, 272, RGB(30,26,66), RGB(7,9,20));
    if (garage) sceGuViewport(2048 + 80, 2048 - 10, 480, 272); /* move the car right of the stats */
    camera(sinf(a) * 9.4f, 3.3f, cosf(a) * 9.4f, 0, 0.75f, 0, garage ? 38 : 36, 480.0f / 272.0f, 0);
    sceGuEnable(GU_DEPTH_TEST);
    sceGuDepthMask(GU_FALSE);
    identity();
    for (i = 0; i < 48; i++) {
        float p = i * 2 * PI / 48, q = (i + 1) * 2 * PI / 48;
        static const float R0[5] = { 0, 2.0f, 3.25f, 3.38f, 4.3f }, R1[5] = { 2.0f, 3.25f, 3.38f, 3.46f, 4.36f };
        static const unsigned int C0[5] = { RGB(84,90,112), RGB(66,72,94), RGB(110,232,255), RGB(30,60,100), RGB(244,90,170) };
        static const unsigned int C1[5] = { RGB(66,72,94), RGB(40,46,66), RGB(110,232,255), RGB(16,30,60), RGB(244,90,170) };
        for (k = 0; k < (garage ? 4 : 5); k++)
            cquad(v3(cosf(p) * R0[k], 0, sinf(p) * R0[k]), v3(cosf(q) * R0[k], 0, sinf(q) * R0[k]),
                  v3(cosf(q) * R1[k], 0, sinf(q) * R1[k]), v3(cosf(p) * R1[k], 0, sinf(p) * R1[k]), C0[k], C1[k]);
    }
    blendOn(); sceGuDepthMask(GU_TRUE);
    texUse(&texShadow); decal(0, 0.02f, 0.1f, 1.55f, 2.8f, WHITE); texOff();
    blendOff();
    spin = 0;
    drawCar(mHero, mWheel[0], 0, 0, 0, 0, 0.93f, -1.45f, 1.4f);
    additiveOn();
    texUse(&texGlow);
    identity();
    decal(0, 0.05f, 0, 2.2f, 3.3f, RGBA(255,50,160,110));
    texOff();
    blendOff();
    sceGuViewport(2048, 2048, 480, 272);
}

/* ---------- mode selection: a card for each mode, each with its own car ---------- */
typedef struct { short x, y, w, h; const char *name, *line1, *line2; unsigned int top, bot; } Card;
static const Card CARDS[NMODE] = {
    {   8, 40, 76, 194, "Race",          "Beat three",      "rivals",          RGB(216,30,60),  RGB(70,8,18) },
    {  88, 40, 76, 194, "Knockout",      "Last place",      "drops each lap",  RGB(31,123,255), RGB(120,24,60) },
    { 168, 40, 106, 95, "Elimination",   "Don't be last",   "when time is up", RGB(255,138,31), RGB(90,30,0) },
    { 278, 40, 106, 95, "Checkpoint",    "Reach each",      "gate in time",    RGB(60,60,70),   RGB(24,24,30) },
    { 388, 40, 84, 194, "Championship",  "Score points",    "over 4 rounds",   RGB(255,194,31), RGB(70,48,0) },
    { 168, 139, 106, 95, "Time trial",   "Race your",       "ghost",           RGB(20,200,216), RGB(4,40,60) },
    { 278, 139, 106, 95, "Police chase", "Outrun the",      "police",          RGB(30,40,140),  RGB(130,10,40) },
};
static Mesh mCard[NMODE];
static void modeCards(void) {
    int i, k;
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    rect2(0, 0, 480, 272, RGB(36,70,108), RGB(10,20,36));
    for (i = 0; i < NMODE; i++) {
        const Card *c = &CARDS[i];
        float a = (c->h > 100 ? 2.88f : 2.3f) + (i == modeSel ? sinf(clockT * 1.3f) * 0.3f : 0);
        float d = c->h > 100 ? 19.0f : 10.5f;
        int car = i == M_CHASE;
        rect2(c->x, c->y, c->x + c->w, c->y + c->h, c->top, c->bot);
        if (i == M_CHECK)
            for (k = 0; k < 56; k++) if (((k % 8) + k / 8) & 1) {
                float cw = c->w / 8.0f, ch = c->h / 7.0f;
                rect(c->x + (k % 8) * cw, c->y + (k / 8) * ch, cw + 0.5f, ch + 0.5f, RGB(140,50,56));
            }
        sceGuScissor(c->x, c->y, c->w, c->h);
        sceGuViewport(2048 - 240 + c->x + c->w / 2, 2048 - 136 + c->y + c->h / 2, c->w, c->h);
        sceGuClearDepth(0);
        sceGuClear(GU_DEPTH_BUFFER_BIT);
        camera(sinf(a) * d, 2.9f, cosf(a) * d, 0, 0.6f, 0, 30, (float)c->w / c->h, 0);
        sceGuEnable(GU_DEPTH_TEST);
        sceGuDepthMask(GU_FALSE);
        blendOn(); sceGuDepthMask(GU_TRUE);
        texUse(&texShadow); identity(); decal(0, 0.02f, 0, 1.55f, 2.8f, WHITE); texOff();
        blendOff();
        drawCar(car ? mCop : mCard[i], mWheel[2], 0, 0, 0, 0, 0.88f, -1.42f, 1.42f);
        sceGuDisable(GU_DEPTH_TEST);
        sceGuViewport(2048, 2048, 480, 272);
        sceGuScissor(0, 0, 480, 272);
    }
}
static void frameRect(float px, float py, float w, float h, float t, unsigned int c) {
    rect(px - t, py - t, w + t * 2, t, c); rect(px - t, py + h, w + t * 2, t, c);
    rect(px - t, py, t, h, c); rect(px + w, py, t, h, c);
}
static void coins(float px, float py, float size, int value) {
    char b[16];
    float w;
    snprintf(b, sizeof b, "%d", value);
    w = textWidth(b, size / 21.2f) + size * 2.6f;
    rrect(px, py, w, size * 2.2f, size * 1.05f, RGB(255,196,46), RGB(255,196,46));
    rrect(px + 1, py + 1, w - 2, size * 2.2f - 2, size, RGB(16,20,48), RGB(11,14,34));
    arc(px + size * 1.15f, py + size * 1.1f, 0, size * 0.8f, 0, 2 * PI, RGB(255,196,46));
    centre(px + size * 1.15f, py + size * 0.65f, size * 0.9f, RGB(106,66,0), "$");
    stext(px + size * 2.2f, py + size * 0.6f, size, RGB(255,214,96), 0, 0, b);
}
static void modeHud(void) {
    int i;
    char b[48];
    rect(0, 6, 480, 24, RGBA(18,58,94,235));
    rect(0, 6, 480, 2, RGB(79,180,232));
    for (i = 0; i < 40; i++) quad2(i * 12, 30, i * 12 + 6, 30, i * 12 + 3, 34, i * 12 - 3, 34, RGB(255,194,31), RGB(255,194,31));
    centre(240, 12, 13, WHITE, "MODE SELECTION");
    for (i = 0; i < NMODE; i++) {
        const Card *c = &CARDS[i];
        int on = i == modeSel;
        frameRect(c->x, c->y, c->w, c->h, on ? 3 : 1, on ? RGB(255,210,31) : RGB(111,208,255));
        rect(c->x, c->y, c->w, 14, RGBA(13,51,86,225));
        centre(c->x + c->w / 2.0f, c->y + 4, 6.5f, on ? RGB(255,226,90) : WHITE, c->name);
        rect(c->x, c->y + c->h - 22, c->w, 22, RGBA(5,9,18,200));
        centre(c->x + c->w / 2.0f, c->y + c->h - 19, 5.8f, WHITE, c->line1);
        centre(c->x + c->w / 2.0f, c->y + c->h - 9, 5.8f, WHITE, c->line2);
    }
    rrect(8, 243, 104, 21, 3, RGB(18,58,94), RGB(18,58,94));
    centre(60, 250, 7.5f, WHITE, "Circle: back");
    snprintf(b, sizeof b, "L  %s  R", LEVEL[sv.diff]);
    centre(240, 249, 10, RGB(255,210,31), b);
    rrect(368, 243, 104, 21, 3, RGB(255,79,160), RGB(224,18,108));
    centre(420, 250, 7.5f, WHITE, "X: play");
    if (modeSel == M_CHAMP && sv.round) {
        snprintf(b, sizeof b, "Round %d next", sv.round + 1);
        centre(430, 210, 6, RGB(255,226,90), b);
    }
}
static void bar(float py, const char *name, const char *value, float now, float next) {
    stext(14, py, 7, RGB(220,224,240), 0, 0, name);
    text(148 - textWidth(value, 7 / 21.2f), py, 7, WHITE, value);
    rect(14, py + 11, 136, 5, RGBA(255,255,255,45));
    if (next > now) rect(14, py + 11, 136 * clampf(next, 0, 1), 5, RGB(255,196,46));
    rect(14, py + 11, 136 * clampf(now, 0, 1), 5, RGB(39,184,255));
}
static void garageHud(void) {
    int i, k, l = sv.up[upSel], up = l < 5;
    int e = sv.up[U_ENGINE], n = sv.up[U_NITRO], h = sv.up[U_HANDLING];
    char b[64];
    rect(0, 0, 480, 30, RGBA(5,6,12,235));
    quad2(10, 8, 18, 8, 13, 23, 5, 23, RGB(255,154,31), RGB(255,154,31));
    quad2(20, 8, 28, 8, 23, 23, 15, 23, RGB(255,232,31), RGB(255,232,31));
    text(36, 10, 11, WHITE, "GARAGE");
    coins(380, 4, 10, sv.cr);

    rect(6, 36, 152, 158, RGBA(11,13,24,225));
    rect(6, 36, 152, 3, RGB(255,184,31));
    text(14, 44, 8, RGB(255,210,31), "PERFORMANCE");
    snprintf(b, sizeof b, "%d km/h", (int)((55 + e * 2.5f) * 3.6f));
    bar(60, "Top speed", b, (55 + e * 2.5f) / 75, upSel == U_ENGINE && up ? (57.5f + e * 2.5f) / 75 : 0);
    snprintf(b, sizeof b, "%d%%", 100 + e * 5);
    bar(82, "Acceleration", b, 0.5f + e * 0.08f, upSel == U_ENGINE && up ? 0.58f + e * 0.08f : 0);
    snprintf(b, sizeof b, "%d%%", (int)(100 + h * 8.75f));
    bar(104, "Handling", b, 0.5f + h * 0.08f, upSel == U_HANDLING && up ? 0.58f + h * 0.08f : 0);
    snprintf(b, sizeof b, "%.1f s", 4.0f / (1 - n * 0.1f));
    bar(126, "Nitro tank", b, 0.5f / (1 - n * 0.1f), upSel == U_NITRO && up ? 0.5f / (1 - (n + 1) * 0.1f) : 0);
    snprintf(b, sizeof b, "%d%%", sv.up[U_ARMOUR] * 10);
    bar(148, "Armour", b, sv.up[U_ARMOUR] / 5.0f, upSel == U_ARMOUR && up ? (sv.up[U_ARMOUR] + 1) / 5.0f : 0);
    snprintf(b, sizeof b, "+%d%%", sv.up[U_SPONSOR] * 8);
    bar(170, "Race prizes", b, sv.up[U_SPONSOR] / 5.0f, upSel == U_SPONSOR && up ? (sv.up[U_SPONSOR] + 1) / 5.0f : 0);

    {
        static const char *WHAT[NUP] = { "Higher top speed and faster off the line", "Longer burn and a faster boost",
            "Quicker, sharper steering", "Crashes slow you less. Level 5: 7 smashes", "Bigger prizes in races and championships" };
        centre(318, 184, 6.5f, RGB(206,212,234), WHAT[upSel]);
    }
    if (noteT > 0) centre(318, 40, 9, RGB(255,196,46), note);
    rect(0, 198, 480, 74, RGBA(16,18,29,242));
    for (i = 0; i < NUP; i++) {
        float px = 6 + i * 94.0f;
        int on = i == upSel, lv = sv.up[i];
        rect(px, 202, 90, 50, on ? RGB(40,44,66) : RGB(27,30,46));
        rect(px, 202, 90, 3, on ? RGB(255,232,31) : RGB(150,154,170));
        if (on) frameRect(px, 202, 90, 50, 2, RGB(255,200,31));
        centre(px + 45, 210, 8, on ? RGB(255,226,60) : WHITE, UPNAME[i]);
        for (k = 0; k < 5; k++) rect(px + 11 + k * 14.0f, 224, 12, 6, k < lv ? RGB(39,224,255) : RGBA(255,255,255,45));
        if (lv >= 5) centre(px + 45, 237, 8, RGB(125,255,138), "MAXED");
        else {
            snprintf(b, sizeof b, "$ %d", upCost(i));
            centre(px + 45, 237, 8, sv.cr >= upCost(i) ? RGB(255,214,96) : RGB(150,130,130), b);
        }
    }
    text(10, 259, 7, RGB(190,196,220), "Circle: back");
    text(470 - textWidth("X: upgrade", 7 / 21.2f), 259, 7, RGB(255,140,196), "X: upgrade");
}

/* ---------- heads-up display ---------- */
static void panel(float px, float py, float w, float h) {
    rrect(px, py, w, h, 5, RGBA(10,13,30,200), RGBA(8,10,24,200));
}
static void dial(float cx, float cy) {
    char b[8];
    int kmh = (int)(speed * 3.6f), gear = speed < 1 ? 0 : speed < 14 ? 1 : speed < 26 ? 2 : speed < 38 ? 3 : speed < 50 ? 4 : 5;
    float f = clampf(speed / 72.0f, 0, 1), a0 = 0.75f * PI, span = 1.5f * PI;
    arc(cx, cy, 0, 34, 0, 2 * PI, RGBA(12,14,30,215));
    arc(cx, cy, 29, 33, a0, a0 + span, RGBA(255,255,255,40));
    if (f > 0) arc(cx, cy, 29, 33, a0, a0 + span * f, RGB(255,76,62));
    arc(cx, cy, 24, 27, a0, a0 + span * nitro, RGB(39,224,255));
    snprintf(b, sizeof b, "%d", kmh);
    centre(cx, cy - 12, 15, WHITE, b);
    centre(cx, cy + 7, 7, RGB(190,196,220), "km/h");
    if (gear) snprintf(b, sizeof b, "%d", gear); else strcpy(b, "N");
    centre(cx, cy + 20, 8, RGB(255,196,46), b);
}
static void minimap(void) {
    float px = 388, py = 40, w = 84, h = 64, t;
    int i;
    rrect(px - 1, py - 1, w + 2, h + 2, 4, RGBA(255,196,46,150), RGBA(255,196,46,150));
    panel(px, py, w, h);
    for (i = 0; i < 3; i++) rect(px + 4, py + 17 + i * 14, 62, 1, RGBA(255,255,255,30));
#define MAPCAR(cx, cs, col) do { t = ((cs) - dist) / 90.0f; if (t > -0.35f && t < 1) \
        rect(px + 6 + ((cx) + 7) / 14 * 56 - 2.5f, py + h - 18 - t * 44 - 3, 5, 7, col); } while (0)
    for (i = 0; i < NTRAF; i++) MAPCAR(traf[i].x, traf[i].s, RGB(140,146,164));
    for (i = 0; i < NRIV; i++) if (!riv[i].hit) MAPCAR(riv[i].x, riv[i].s, RIVCOL[i]);
    if (copOn) MAPCAR(cop.x, cop.s, RGB(80,130,255));
    MAPCAR(x, dist, RGB(255,60,70));
#undef MAPCAR
    rect(px + 74, py + 5, 2, h - 10, RGBA(255,255,255,60)); /* whole race */
    for (i = 0; i < NRIV; i++) if (!riv[i].hit) rect(px + 73, py + h - 8 - (h - 12) * clampf(riv[i].s / trackLen, 0, 1), 4, 3, RIVCOL[i]);
    arc(px + 75, py + h - 6 - (h - 12) * clampf(dist / trackLen, 0, 1), 0, 3.5f, 0, 2 * PI, RGB(255,60,70));
}
static void weather(void) { /* light rain, plus speed lines */
    int i;
    for (i = 0; i < 34; i++) {
        unsigned int h = hash(i + 900);
        float y = fmodf((h >> 9) % 272 + clockT * (330 + h % 120), 272.0f), px = (float)(h % 480);
        float dx = (px - 240) * 0.03f * (speed / 60.0f);
        line2d(px, y, px + dx, y + 9 + speed * 0.08f, RGBA(160,190,255,0), RGBA(190,215,255,80));
    }
    if (speed > 45)
        for (i = 0; i < (boosting ? 28 : 10); i++) {
            float a = (rand() % 628) / 100.0f, r = 170.0f + rand() % 90, c = cosf(a), s = sinf(a), l = boosting ? 70.0f : 34.0f;
            line2d(240 + c * r, 130 + s * r * 0.6f, 240 + c * (r + l), 130 + s * (r + l) * 0.6f, RGBA(200,230,255,0), RGBA(200,230,255,boosting ? 150 : 80));
        }
}
static void menuHud(void) {
    float pulse = 0.5f + 0.5f * sinf(clockT * 4), w = textWidth("Midnight Run", 34 / 21.2f);
    unsigned int glowc = RGBA(255,255,255,(int)(120 + pulse * 135));
    stext(240 - w / 2, 40, 34, WHITE, RGB(255,46,136), 3, "Midnight Run");
    centre(240, 83, 8.5f, RGB(206,210,232), "Brake while steering to drift and refill nitro.");
    coins(8, 8, 10, sv.cr);

    /* garage tile */
    if (menuSel == 1) rrect(9, 221, 86, 45, 9, glowc, glowc);
    rrect(11, 223, 82, 41, 8, RGB(28,36,80), RGB(11,16,36));
    arc(45, 235, 3, 6, 0.9f, 2 * PI + 0.3f, RGB(255,176,46));
    quad2(48, 237, 51, 235, 61, 244, 58, 246, RGB(255,176,46), RGB(255,176,46));
    centre(52, 251, 8, WHITE, "Garage");

    if (menuSel == 0) rrect(335, 219, 134, 42, 13, glowc, glowc);
    rrect(338, 222, 128, 36, 11, WHITE, WHITE);
    rrect(340, 224, 124, 32, 9, RGB(255,79,160), RGB(224,18,108));
    quad2(358, 233, 371, 240, 371, 240, 358, 247, WHITE, WHITE);
    text(381, 232, 15, WHITE, "Start");
    centre(216, 253, 7, RGB(150,156,190), "Left / Right to choose, X to select");
}
static void results(void) {
    int i, j, cup = mode == M_CHAMP, order[4] = { 0, 1, 2, 3 };
    float top = cup ? 40 : 58, h = cup ? 206 : 160;
    char b[64];
    float s = 24;
    rrect(100, top, 280, h, 12, RGBA(16,20,48,238), RGBA(8,10,24,238));
    if (textWidth(resTitle, s / 21.2f) > 264) s = 17;
    stext(240 - textWidth(resTitle, s / 21.2f) / 2, top + 14, s, WHITE, RGB(255,154,31), 2, resTitle);
    centre(240, top + 50, 9, WHITE, resMsg);
    coins(240 - 36, top + 66, 10, prize);
    if (cup) {
        for (i = 0; i < 4; i++)
            for (j = i + 1; j < 4; j++)
                if (showPts[order[j]] > showPts[order[i]]) { int t = order[i]; order[i] = order[j]; order[j] = t; }
        for (i = 0; i < 4; i++) {
            unsigned int c = order[i] ? WHITE : RGB(39,224,255);
            text(150, top + 98 + i * 17, 9, c, ORD[i]);
            text(190, top + 98 + i * 17, 9, c, order[i] ? RIVNAME[order[i] - 1] : "You");
            snprintf(b, sizeof b, "%d pts", showPts[order[i]]);
            text(290, top + 98 + i * 17, 9, c, b);
        }
    } else {
        snprintf(b, sizeof b, "You now have %d credits", sv.cr);
        centre(240, top + 100, 8, RGB(255,211,92), b);
        if (mode == M_RACE && sv.best[mode] > 0) {
            snprintf(b, sizeof b, "Best %d.%d s", (int)sv.best[mode], (int)(sv.best[mode] * 10) % 10);
            centre(240, top + 116, 8, RGB(190,196,220), b);
        }
    }
    if (doneWait <= 0)
        centre(240, top + h - 20, 8, RGB(190,196,220), cup && !finalCup ? "X: next round    Circle: modes" : "X: race again    Circle: modes");
}
static void hud(void) {
    char b[48];
    float left, prog;
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    blendOn();
    if (state == MENU) { menuHud(); sceGuDisable(GU_BLEND); return; }
    if (state == MODESEL) { modeHud(); sceGuDisable(GU_BLEND); return; }
    if (state == GARAGE) { garageHud(); sceGuDisable(GU_BLEND); return; }
    weather();
    /* along the top, clear of on-screen emulator buttons */
    quad2(8, 8, 74, 8, 68, 34, 8, 34, RGB(255,168,32), RGB(255,232,20));
    if (mode == M_CHECK) snprintf(b, sizeof b, "%.1f", clk > 0 ? clk : 0);
    else if (mode == M_TRIAL) snprintf(b, sizeof b, "TT");
    else if (mode == M_CHASE) snprintf(b, sizeof b, "!!");
    else snprintf(b, sizeof b, "%s", ORD[place - 1]);
    stext(15, 13, 17, RGB(16,18,29), 0, 0, b);
    b[0] = 0;
    if (mode == M_KO) snprintf(b, sizeof b, "Lap %d/4", gate > 4 ? 4 : gate);
    else if (mode == M_ELIM) snprintf(b, sizeof b, "Out in %d", (int)ceilf(clk > 0 ? clk : 0));
    else if (mode == M_CHECK) snprintf(b, sizeof b, "Gate %d", gate);
    else if (mode == M_CHAMP) snprintf(b, sizeof b, "Round %d", state == DONE ? (finalCup ? CUP : sv.round) : sv.round + 1);
    else if (mode == M_CHASE) snprintf(b, sizeof b, "Escape!");
    else if (mode == M_TRIAL && sv.ghostN > 1) {
        float gs, gx;
        if (ghostAt(timer, &gs, &gx)) snprintf(b, sizeof b, "Ghost %+d m", (int)(dist - gs));
    }
    if (b[0]) stext(9, 40, 7.5f, WHITE, RGBA(0,0,0,200), 1, b);
    if (smashes > 0) { snprintf(b, sizeof b, "Smash x%d", smashes); stext(9, 53, 7.5f, RGB(255,196,46), RGBA(0,0,0,200), 1, b); }
    dial(112, 42);
    left = trackLen - (dist < trackLen ? dist : trackLen);
    rect(354, 8, 118, 26, RGBA(7,10,20,190));
    rect(470, 8, 4, 26, RGB(255,200,31));
    snprintf(b, sizeof b, "%d.%02d km left", (int)(left / 1000), (int)(left / 10) % 100);
    text(466 - textWidth(b, 8 / 21.2f), 11, 8, WHITE, b);
    snprintf(b, sizeof b, "%d.%d s", (int)timer, (int)(timer * 10) % 10);
    text(466 - textWidth(b, 8 / 21.2f), 23, 8, RGB(190,196,220), b);
    /* progress line */
    prog = clampf(dist / trackLen, 0, 1);
    rrect(170, 8, 140, 4, 2, RGB(70,76,108), RGB(70,76,108));
    rrect(170, 8, 4 + 136 * prog, 4, 2, RGB(255,79,160), RGB(255,79,160));
    arc(172 + 136 * prog, 10, 0, 5, 0, 2 * PI, WHITE);
    arc(172 + 136 * prog, 10, 0, 3.5f, 0, 2 * PI, RGB(255,46,136));
    rect(311, 5, 3, 5, WHITE); rect(314, 10, 3, 5, WHITE);
    minimap();
    /* nitro bar */
    text(354, 261, 7, RGB(39,224,255), "NITRO");
    rrect(390, 260, 82, 8, 3, RGBA(20,24,48,220), RGBA(20,24,48,220));
    if (nitro > 0.03f) rrect(390, 260, 82 * nitro, 8, 3, boosting ? RGB(255,120,180) : RGB(140,240,255), boosting ? RGB(226,30,116) : RGB(20,180,230));

    if (drifting) centre(240, 92, 16, RGB(39,224,255), "DRIFT");
    if (noteT > 0 && (state == RACE || state == COUNT)) {
        float w = textWidth(note, 14 / 21.2f);
        rrect(240 - w / 2 - 10, 66, w + 20, 22, 7, RGBA(10,13,30,200), RGBA(10,13,30,200));
        centre(240, 70, 14, RGB(255,150,90), note);
    }
    if (copOn) {
        if ((int)(timer * 6) & 1) quad2(0, 0, 60, 0, 60, 272, 0, 272, RGBA(255,20,50,60), RGBA(255,20,50,60));
        else quad2(420, 0, 480, 0, 480, 272, 420, 272, RGBA(30,90,255,60), RGBA(30,90,255,60));
    }
    if (state == COUNT) {
        float t = count - floorf(count), sz = 52 + t * 22;
        snprintf(b, sizeof b, "%d", count > 2 ? 3 : (int)count + 1);
        stext(240 - textWidth(b, sz / 21.2f) / 2, 130 - sz / 2, sz, WHITE, RGB(255,154,31), 4, b);
    }
    if (state == PAUSE) {
        rect(0, 0, 480, 272, RGBA(7,10,20,190));
        stext(240 - textWidth("Paused", 30 / 21.2f) / 2, 90, 30, WHITE, RGB(255,46,136), 3, "Paused");
        centre(240, 150, 10, WHITE, "Start: resume");
        centre(240, 168, 10, RGB(190,196,220), "Circle: modes");
    }
    if (state == DONE) results();
    sceGuDisable(GU_BLEND);
}
static void scene(void) {
    if (state == MENU || state == GARAGE) { showroom(state == GARAGE); return; }
    if (state == MODESEL) { modeCards(); return; }
    drawWorld();
    mirror();
}

/* ---------- loading ---------- */
static void frameBegin(void) {
    sceGuStart(GU_DIRECT, list);
    sceGuClearColor(FOG);
    sceGuClearDepth(0);
    sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
}
static void frameEnd(void) { sceGuFinish(); sceGuSync(0, 0); }
static void loading(float p) {
    frameBegin();
    sceGuDisable(GU_DEPTH_TEST);
    rect2(0, 0, 480, 136, RGB(5,6,15), RGB(34,27,74));
    rect2(0, 136, 480, 272, RGB(34,27,74), RGB(5,6,15));
    if (texFont.w) { /* the title appears as soon as the font exists */
        blendOn();
        stext(240 - textWidth("Midnight Run", 28 / 21.2f) / 2, 82, 28, WHITE, RGB(255,46,136), 3, "Midnight Run");
        centre(240, 162, 10, WHITE, "Loading...");
        sceGuDisable(GU_BLEND);
    }
    rrect(140, 132, 200, 8, 4, RGB(62,58,96), RGB(62,58,96));
    quad2(140, 132, 140 + 200 * p, 132, 140 + 200 * p, 140, 140, 140, RGB(90,190,245), RGB(90,190,245));
    frameEnd();
    sceDisplayWaitVblankStart();
    sceGuSwapBuffers();
}
static void buildAll(void) {
    int i;
    loading(0.05f);
    makeTextures();
    sceKernelDcacheWritebackAll();
    loading(0.35f);
    mHero = carBody(SUPER, RGB(220,26,38), 1);
    for (i = 0; i < NRIV; i++) { mRiv[i] = carBody(SPORT, RIVCOL[i], 1); mRivLo[i] = carBody(SPORT, RIVCOL[i], 0); }
    sceKernelDcacheWritebackAll();
    loading(0.6f);
    for (i = 0; i < NKIND; i++) mTraf[i] = carBody(TRAFSTYLE[i], TRAFCOL[i], 0);
    mCop = carBody(POLICE, RGB(226,230,240), 0);
    mCard[M_RACE] = carBody(SUPER, RGB(220,26,38), 0);
    mCard[M_KO] = mCard[M_RACE];
    mCard[M_CHECK] = mCard[M_RACE];
    mCard[M_ELIM] = carBody(SUPER, RGB(255,140,30), 0);
    mCard[M_CHAMP] = carBody(SPORT, RGB(24,110,60), 0);
    mCard[M_TRIAL] = carBody(SUPER, RGB(120,220,50), 0);
    mWheel[0] = wheelMesh(16, 7, 1);
    mWheel[1] = wheelMesh(12, 5, 1);
    mWheel[2] = wheelMesh(8, 5, 0);
    sceKernelDcacheWritebackAll();
    loading(0.85f);
    buildScenery();
    sceKernelDcacheWritebackAll();
    loading(1.0f);
}

static void tick(float dt) { /* things that only affect how it looks */
    spin = fmodf(spin + speed * dt / 0.425f, 2 * PI);
    camX += (x - camX) * fminf(1, dt * 7);
    fovNow += ((boosting ? 68.0f : 58.0f) - fovNow) * fminf(1, dt * 5);
    if (state == MENU || state == MODESEL || state == GARAGE) { speed = 0; spin = 0; }
}

#ifndef HOST_PREVIEW
int main(void) {
    SceCtrlData pad;
    unsigned int old = 0, last;
    int th = sceKernelCreateThread("cb", cbThread, 0x11, 0xFA0, 0, 0);
    if (th >= 0) sceKernelStartThread(th, 0, 0);
    initGu();
    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);
    buildAll();
    loadSave();
    last = sceKernelGetSystemTimeLow();

    while (running) {
        float stick, dt;
        unsigned int now = sceKernelGetSystemTimeLow();
        dt = clampf((now - last) / 1000000.0f, 0.001f, 0.05f); /* real time, so speed never changes with frame rate */
        last = now;
        sceCtrlReadBufferPositive(&pad, 1);
        stick = (pad.Lx - 128) / 127.0f;
        if (fabsf(stick) < 0.25f) stick = 0;
        {   /* the analog stick also moves through menus */
            unsigned int held = pad.Buttons;
            if (state == MENU || state == MODESEL || state == GARAGE) {
                if (stick < -0.5f) held |= PSP_CTRL_LEFT;
                if (stick > 0.5f) held |= PSP_CTRL_RIGHT;
            }
            update(dt, held, held & ~old, stick);
            old = held;
        }
        if (state != PAUSE) tick(dt);

        frameBegin();
        scene();
        hud();
        frameEnd();
        sceDisplayWaitVblankStart();
        sceGuSwapBuffers();
    }
    sceGuTerm();
    sceKernelExitGame();
    return 0;
}
#endif
