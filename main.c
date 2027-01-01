/* Midnight Run - PSP edition (v0.2) */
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

#define RGB(r,g,b) (0xff000000u | ((b) << 16) | ((g) << 8) | (r))
#define RGBA(r,g,b,a) (((unsigned int)(a) << 24) | ((b) << 16) | ((g) << 8) | (r))
#define FOG RGB(34,42,86)
#define NRIV 3
#define TRACK_LEN 3000.0f
#define NTRAF 10
#define NPICK 6

typedef struct { unsigned int c; float x, y, z; } Vtx;
typedef struct { float s, x, v; unsigned int col; int hit; } Car;

static unsigned int __attribute__((aligned(16))) list[262144];
static int running = 1;

/* ---------- system ---------- */
static int exitCb(int a, int b, void *c) { running = 0; return 0; }
static int cbThread(SceSize n, void *p) {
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
    sceGuFinish();
    sceGuSync(0, 0);
    sceDisplayWaitVblankStart();
    sceGuDisplay(GU_TRUE);
}

/* ---------- 3D drawing ---------- */
static unsigned int shade(unsigned int c, int pct) {
    int r = (c & 255) * pct / 100, g = ((c >> 8) & 255) * pct / 100, b = ((c >> 16) & 255) * pct / 100;
    return RGB(r, g, b);
}
static void draw3d(int prim, int n, Vtx *v) {
    sceGumDrawArray(prim, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, n, 0, v);
}
static void vset(Vtx *v, float x, float y, float z, unsigned int c) { v->c = c; v->x = x; v->y = y; v->z = z; }
/* four corners in order, one colour each */
static void quad(const float p[4][3], const unsigned int c[4]) {
    static const int T[6] = { 0, 1, 2, 0, 2, 3 };
    Vtx *v = sceGuGetMemory(6 * sizeof(Vtx));
    int i;
    for (i = 0; i < 6; i++) vset(&v[i], p[T[i]][0], p[T[i]][1], p[T[i]][2], c[T[i]]);
    draw3d(GU_TRIANGLES, 6, v);
}
/* a tapered box: bottom is w0 x (zf0..zb0) at y0, top is w1 x (zf1..zb1) at y1 */
static void wedge(float x, float y0, float y1, float w0, float w1, float zf0, float zb0, float zf1, float zb1, unsigned int c) {
    static const unsigned char F[5][4] = { {4,5,6,7}, {1,0,3,2}, {0,4,7,3}, {5,1,2,6}, {7,6,2,3} };
    static const int S[5] = { 82, 55, 68, 68, 115 };
    static const int T[6] = { 0, 1, 2, 0, 2, 3 };
    float p[8][3];
    int i, k;
    Vtx *v = sceGuGetMemory(30 * sizeof(Vtx)), *o = v;
    for (i = 0; i < 8; i++) {
        int right = (i & 3) == 1 || (i & 3) == 2, top = (i & 3) >= 2, back = i >= 4;
        p[i][0] = x + (right ? 0.5f : -0.5f) * (top ? w1 : w0);
        p[i][1] = top ? y1 : y0;
        p[i][2] = top ? (back ? zb1 : zf1) : (back ? zb0 : zf0);
    }
    for (i = 0; i < 5; i++) {
        int pc = S[i], r = (c & 255) * pc / 100, g = ((c >> 8) & 255) * pc / 100, b = ((c >> 16) & 255) * pc / 100;
        unsigned int fc = RGB(r > 255 ? 255 : r, g > 255 ? 255 : g, b > 255 ? 255 : b);
        for (k = 0; k < 6; k++, o++) vset(o, p[F[i][T[k]]][0], p[F[i][T[k]]][1], p[F[i][T[k]]][2], fc);
    }
    draw3d(GU_TRIANGLES, 30, v);
}
/* box centred on x,z, standing on y */
static void box(float x, float y, float z, float w, float h, float d, unsigned int c) {
    wedge(x, y, y + h, w, w, z - d * 0.5f, z + d * 0.5f, z - d * 0.5f, z + d * 0.5f, c);
}
/* flat strip on the ground, cut into short pieces so the PSP can clip it */
static void ground(float x0, float x1, float y, float z0, float z1, unsigned int c) {
    float p[4][3] = { {x0,y,z0}, {x1,y,z0}, {x1,y,z1}, {x0,y,z1} };
    unsigned int cc[4] = { c, c, c, c };
    quad(p, cc);
}
/* glows: added on top of the picture, never hide anything */
static void glowOn(void) {
    sceGuEnable(GU_BLEND);
    sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_FIX, 0, 0xffffff);
    sceGuDepthMask(GU_TRUE);
}
static void glowOff(void) { sceGuDepthMask(GU_FALSE); sceGuDisable(GU_BLEND); }
/* soft round blob; flat = lying on the road, otherwise facing the camera */
static void glow(float x, float y, float z, float rx, float ry, unsigned int c, int flat) {
    Vtx *v = sceGuGetMemory(10 * sizeof(Vtx));
    int i;
    vset(&v[0], x, y, z, c);
    for (i = 0; i <= 8; i++) {
        float a = i * 0.785398f, dx = cosf(a) * rx, dy = sinf(a) * ry;
        vset(&v[i + 1], x + dx, flat ? y : y + dy, flat ? z + dy : z, c & 0xffffff);
    }
    draw3d(GU_TRIANGLE_FAN, 10, v);
}
static void wheel(float x, float z, float side) {
    Vtx *v = sceGuGetMemory(30 * sizeof(Vtx));
    int i;
    box(x, 0.02f, z, 0.36f, 0.74f, 0.56f, RGB(18,18,22));
    box(x, 0.13f, z, 0.34f, 0.52f, 0.80f, RGB(18,18,22));
    for (i = 0; i < 10; i++) { /* gold rim */
        float a = i * 0.628319f, b = (i + 1) * 0.628319f, fx = x + side * 0.19f;
        unsigned int c = (i & 1) ? RGB(214,178,84) : RGB(150,120,60);
        vset(&v[i * 3], fx, 0.39f, z, c);
        vset(&v[i * 3 + 1], fx, 0.39f + sinf(a) * 0.27f, z + cosf(a) * 0.27f, c);
        vset(&v[i * 3 + 2], fx, 0.39f + sinf(b) * 0.27f, z + cosf(b) * 0.27f, c);
    }
    draw3d(GU_TRIANGLES, 30, v);
}
/* the car faces -z */
static void carModel(float x, float z, unsigned int col) {
    unsigned int dark = RGB(22,22,28), stripe = RGB(30,42,92), glass = RGB(52,74,104);
    int k;
    ground(x - 1.15f, x + 1.15f, 0.03f, z - 2.35f, z + 2.35f, RGB(12,12,18));
    for (k = -1; k <= 1; k += 2) {
        wheel(x + k * 0.93f, z - 1.35f, (float)k);
        wheel(x + k * 0.93f, z + 1.35f, (float)k);
    }
    wedge(x, 0.24f, 0.62f, 1.72f, 1.88f, z - 2.2f, z + 2.15f, z - 2.15f, z + 2.15f, col); /* body */
    wedge(x, 0.62f, 0.84f, 1.88f, 1.66f, z - 2.15f, z + 2.15f, z - 0.9f, z + 2.05f, col); /* sloped hood */
    for (k = -1; k <= 1; k += 2) { /* wide arches */
        wedge(x + k * 0.9f, 0.62f, 0.92f, 0.36f, 0.24f, z + 0.75f, z + 2.05f, z + 1.0f, z + 1.85f, col);
        wedge(x + k * 0.9f, 0.58f, 0.82f, 0.34f, 0.22f, z - 1.9f, z - 0.8f, z - 1.6f, z - 1.0f, col);
        box(x + k * 1.0f, 0.86f, z - 0.55f, 0.26f, 0.14f, 0.2f, col); /* mirror */
    }
    wedge(x, 0.82f, 1.30f, 1.46f, 1.02f, z - 0.8f, z + 1.1f, z - 0.05f, z + 0.75f, glass);
    box(x, 1.29f, z + 0.35f, 1.04f, 0.05f, 0.72f, col); /* roof */
    for (k = -1; k <= 1; k += 2) { /* racing stripes: roof and rear deck */
        box(x + k * 0.24f, 1.33f, z + 0.35f, 0.22f, 0.02f, 0.74f, stripe);
        box(x + k * 0.24f, 0.845f, z + 1.6f, 0.22f, 0.02f, 0.9f, stripe);
        box(x + k * 0.62f, 0.82f, z + 2.0f, 0.1f, 0.5f, 0.14f, dark); /* wing posts */
        box(x + k * 1.06f, 1.24f, z + 2.08f, 0.08f, 0.30f, 0.52f, col);
    }
    box(x, 1.30f, z + 2.08f, 2.1f, 0.09f, 0.42f, dark); /* wing */
    box(x, 0.36f, z + 2.17f, 1.5f, 0.3f, 0.05f, dark);  /* rear panel */
    box(x, 0.16f, z + 2.1f, 1.7f, 0.14f, 0.2f, dark);   /* diffuser */
    for (k = -1; k <= 1; k += 2) {
        box(x + k * 0.66f, 0.64f, z + 2.17f, 0.44f, 0.11f, 0.05f, RGB(255,60,70));
        box(x + k * 0.22f, 0.40f, z + 2.21f, 0.18f, 0.16f, 0.08f, RGB(150,150,160));
        box(x + k * 0.55f, 0.55f, z - 2.21f, 0.40f, 0.12f, 0.05f, RGB(255,246,221));
    }
}
static void carGlow(float x, float z, unsigned int under, int flames) {
    int k;
    glow(x, 0.05f, z, 1.9f, 3.1f, under, 1);
    for (k = -1; k <= 1; k += 2) {
        glow(x + k * 0.66f, 0.70f, z + 2.23f, 0.45f, 0.22f, RGBA(255,40,50,170), 0);
        if (flames) {
            float len = 1.2f + (rand() % 100) / 120.0f;
            float a[4][3] = { {x+k*0.22f-0.13f,0.48f,z+2.25f}, {x+k*0.22f+0.13f,0.48f,z+2.25f},
                              {x+k*0.22f+0.02f,0.46f,z+2.25f+len}, {x+k*0.22f-0.02f,0.46f,z+2.25f+len} };
            unsigned int c[4] = { RGBA(255,230,150,255), RGBA(255,230,150,255), RGBA(255,110,20,0), RGBA(255,110,20,0) };
            quad(a, c);
            glow(x + k * 0.22f, 0.48f, z + 2.3f, 0.4f, 0.4f, RGBA(255,170,60,220), 0);
        }
    }
}

/* ---------- 2D drawing ---------- */
static void rect(int x, int y, int w, int h, unsigned int c) {
    Vtx *v = sceGuGetMemory(2 * sizeof(Vtx));
    v[0].c = c; v[0].x = x;     v[0].y = y;     v[0].z = 0;
    v[1].c = c; v[1].x = x + w; v[1].y = y + h; v[1].z = 0;
    sceGuDrawArray(GU_SPRITES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_2D, 2, 0, v);
}
/* 3x5 font: each glyph is 15 bits, top row first */
static unsigned short glyph(char ch) {
    static const unsigned short D[10] = { 0x7B6F,0x2C97,0x73E7,0x72CF,0x5BC9,0x79CF,0x79EF,0x7249,0x7BEF,0x7BCF };
    static const unsigned short A[26] = { 0x2BED,0x6BAE,0x3923,0x6B6E,0x79A7,0x79A4,0x396B,0x5BED,0x7497,0x126A,0x5BAD,0x4927,0x5FED,
                                          0x6B6D,0x2B6A,0x6BA4,0x2B73,0x6BAD,0x388E,0x7492,0x5B6F,0x5B6A,0x5BFD,0x5AAD,0x5A92,0x72A7 };
    if (ch >= '0' && ch <= '9') return D[ch - '0'];
    if (ch >= 'A' && ch <= 'Z') return A[ch - 'A'];
    if (ch == ':') return 0x0410;
    if (ch == '-') return 0x01C0;
    if (ch == '!') return 0x2482;
    if (ch == '.') return 0x0002;
    if (ch == '/') return 0x12A4;
    if (ch == '+') return 0x05D0;
    return 0;
}
static void text(int x, int y, int s, unsigned int c, const char *t) {
    for (; *t; t++, x += 4 * s) {
        unsigned short g = glyph(*t);
        int i;
        for (i = 0; i < 15; i++)
            if (g & (1 << (14 - i))) rect(x + (i % 3) * s, y + (i / 3) * s, s, s, c);
    }
}
/* slanted 5x7 letters, only for the title */
static void title(int x, int y, int s, unsigned int c, const char *t) {
    static const char *CH = "MIDNGHTRU";
    static const unsigned char F[9][7] = {
        {17,27,21,21,17,17,17}, {31,4,4,4,4,4,31}, {30,17,17,17,17,17,30}, {17,25,21,19,17,17,17}, {14,17,16,23,17,17,14},
        {17,17,17,31,17,17,17}, {31,4,4,4,4,4,4}, {30,17,17,30,20,18,17}, {17,17,17,17,17,17,14} };
    for (; *t; t++, x += 6 * s) {
        const char *p = strchr(CH, *t);
        int i, j;
        if (!p) continue;
        for (j = 0; j < 7; j++)
            for (i = 0; i < 5; i++)
                if (F[p - CH][j] & (16 >> i)) rect(x + i * s + (6 - j) * s / 3, y + j * s, s, s, c);
    }
}
static void centre(int y, int s, unsigned int c, const char *t) {
    text(240 - (int)strlen(t) * 2 * s, y, s, c, t);
}

/* ---------- game ---------- */
enum { MENU, COUNT, RACE, PAUSE, DONE };
static int state = MENU, drifting, boosting, copOn, copUsed, busted, place = 4;
static float dist, x, speed, nitro, timer, count, best, heat, noteT, chaseT, clockT;
static char note[48];
static Car traf[NTRAF], pick[NPICK], cop, riv[NRIV];
static const unsigned int RIVCOL[NRIV] = { RGB(70,200,60), RGB(190,30,130), RGB(240,170,30) };

static float rnd(float a, float b) { return a + (b - a) * (rand() % 10000) / 10000.0f; }
static void say(const char *m) { snprintf(note, sizeof note, "%s", m); noteT = 2.2f; }
static void spawnTraffic(Car *c, float s) {
    static const unsigned int P[5] = { RGB(23,99,255), RGB(224,165,38), RGB(232,236,242), RGB(34,197,94), RGB(138,43,226) };
    c->s = s; c->x = -5.25f + 3.5f * (rand() % 4); c->v = rnd(17, 27); c->col = P[rand() % 5]; c->hit = 0;
}
static void reset(void) {
    int i;
    dist = 0; x = 1.75f; speed = 0; nitro = 1; timer = 0; count = 3.5f; heat = 0; noteT = 0;
    copOn = copUsed = busted = drifting = boosting = 0;
    place = 4; chaseT = 0;
    for (i = 0; i < NRIV; i++) {
        riv[i].s = 8 + i * 7; riv[i].x = -5.25f + 3.5f * (i == 2 ? 3 : i);
        riv[i].v = 0; riv[i].col = RIVCOL[i]; riv[i].hit = 0;
    }
    for (i = 0; i < NTRAF; i++) spawnTraffic(&traf[i], 60 + i * 32);
    for (i = 0; i < NPICK; i++) { pick[i].s = 250 + i * 430; pick[i].x = -5.25f + 3.5f * (rand() % 4); pick[i].hit = 0; }
    state = COUNT;
}
static void update(float dt, unsigned int held, unsigned int pressed, float stick) {
    int i, boost, brake;
    float steer = stick, top;

    clockT += dt;
    if (state == MENU || state == DONE) {
        boosting = 0;
        if (pressed & (PSP_CTRL_CROSS | PSP_CTRL_START)) reset();
        return;
    }
    if (pressed & PSP_CTRL_START) { state = state == PAUSE ? RACE : PAUSE; return; }
    if (state == PAUSE) return;
    if (state == COUNT) { count -= dt; if (count <= 0) state = RACE; return; }

    if (held & PSP_CTRL_LEFT) steer = -1;
    if (held & PSP_CTRL_RIGHT) steer = 1;
    boost = (held & (PSP_CTRL_CROSS | PSP_CTRL_RTRIGGER)) && nitro > 0;
    brake = (held & (PSP_CTRL_SQUARE | PSP_CTRL_LTRIGGER)) != 0;

    boosting = boost;
    top = boost ? 72 : 55;
    if (brake) speed -= (drifting ? 12 : 30) * dt;
    else if (speed < top) speed += (boost ? 30 : 14) * dt;
    else speed -= 12 * dt;
    if (speed < 0) speed = 0;

    drifting = brake && fabsf(steer) > 0.4f && speed > 20;
    if (boost) nitro -= 0.25f * dt;
    if (drifting) nitro += 0.22f * dt;
    nitro = nitro < 0 ? 0 : nitro > 1 ? 1 : nitro;

    x += steer * (drifting ? 12 : 8) * dt * (speed < 15 ? speed / 15 : 1);
    if (fabsf(x) > 7) { x = x > 0 ? 7 : -7; speed -= 20 * dt; if (speed < 0) speed = 0; }
    dist += speed * dt;
    timer += dt;

    for (i = 0; i < NTRAF; i++) {
        Car *c = &traf[i];
        c->s += c->v * dt;
        if (c->s < dist - 20) spawnTraffic(c, dist + rnd(190, 320));
        if (!c->hit && fabsf(c->s - dist) < 4 && fabsf(c->x - x) < 1.9f) {
            c->hit = 1; speed *= 0.5f; x += c->x > x ? -1 : 1; c->v += 8; say("CRASH!");
        }
    }
    place = 1;
    for (i = 0; i < NRIV; i++) {
        Car *r = &riv[i];
        float goal = 52.0f + i * 2.0f, lane = -5.25f + 3.5f * ((i + (int)(r->s / 260)) % 4);
        int j;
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
        if (r->s > dist) place++;
    }
    for (i = 0; i < NPICK; i++)
        if (!pick[i].hit && fabsf(pick[i].s - dist) < 3 && fabsf(pick[i].x - x) < 1.7f) {
            pick[i].hit = 1; nitro = nitro + 0.45f > 1 ? 1 : nitro + 0.45f; say("+ NITRO");
        }

    if (!copUsed && dist > TRACK_LEN * 0.34f) {
        copUsed = copOn = 1;
        cop.s = dist - 34; cop.x = x > 0 ? x - 4 : x + 4; cop.v = speed + 6; cop.hit = 0;
        heat = 0; chaseT = 0; say("POLICE! OUTRUN THEM");
    }
    if (copOn) {
        float gap = dist - cop.s, goal, dv, dx;
        chaseT += dt;
        goal = gap > 45 ? 61 : gap < -3 ? speed - 14 : gap < 3 ? speed : 57;
        dv = goal - cop.v;
        cop.v += dv > 22 * dt ? 22 * dt : dv < -40 * dt ? -40 * dt : dv;
        cop.s += cop.v * dt;
        dx = (gap < 14 ? x + (x > 0 ? -2.2f : 2.2f) : x) - cop.x;
        cop.x += dx > 8 * dt ? 8 * dt : dx < -8 * dt ? -8 * dt : dx;
        heat = fabsf(dist - cop.s) < 7 ? heat + dt : heat - dt * 0.6f;
        if (heat < 0) heat = 0;
        if (heat > 3) { copOn = 0; busted = 1; speed *= 0.25f; say("BUSTED! +10 SECONDS"); timer += 10; }
        else if (gap > 80 || chaseT > 28) { copOn = 0; say("YOU SHOOK THEM OFF"); }
    }
    if (noteT > 0) noteT -= dt;
    if (dist >= TRACK_LEN) {
        state = DONE; copOn = 0;
        if (best == 0 || timer < best) best = timer;
    }
}
static unsigned int hash(int n) { unsigned int h = (unsigned int)n * 2654435761u; return h ^ (h >> 15); }

static void vgrad(int y0, int y1, unsigned int top, unsigned int bot) {
    Vtx *v = sceGuGetMemory(4 * sizeof(Vtx));
    vset(&v[0], 0, y0, 0, top); vset(&v[1], 480, y0, 0, top);
    vset(&v[2], 0, y1, 0, bot); vset(&v[3], 480, y1, 0, bot);
    sceGuDrawArray(GU_TRIANGLE_STRIP, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_2D, 4, 0, v);
}
static void sky(void) {
    int i;
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    vgrad(0, 60, RGB(8,10,32), RGB(22,34,82));
    vgrad(60, 106, RGB(22,34,82), RGB(70,52,112));
    vgrad(106, 272, FOG, FOG);
    for (i = 0; i < 70; i++) { /* stars */
        unsigned int h = hash(i + 11);
        rect(h % 480, (h >> 9) % 78, 1, 1, (h & 7) ? RGB(130,145,200) : RGB(255,255,255));
    }
    for (i = 0; i < 90; i++) { /* far city lights */
        unsigned int h = hash(i + 500);
        static const unsigned int L[4] = { RGB(255,190,110), RGB(150,200,255), RGB(255,110,180), RGB(255,235,180) };
        rect(h % 480, 88 + (h >> 10) % 15, 1 + ((h >> 5) & 1), 1, L[(h >> 20) & 3]);
    }
}
static void cactus(float x, float z, float h) {
    unsigned int c = RGB(46,116,74);
    box(x, 0, z, 0.45f, h, 0.45f, c);
    box(x - 0.55f, h * 0.45f, z, 0.75f, 0.25f, 0.3f, c);
    box(x - 0.85f, h * 0.45f, z, 0.25f, h * 0.35f, 0.3f, c);
    box(x + 0.55f, h * 0.6f, z, 0.75f, 0.25f, 0.3f, c);
    box(x + 0.85f, h * 0.6f, z, 0.25f, h * 0.28f, 0.3f, c);
}
static void desert(void) {
    int i, k;
    float off = fmodf(dist, 4.0f), z;

    for (z = 12 + off; z > -172; z -= 4) {
        int seg = (int)floorf((dist - z) / 4.0f + 0.5f);
        int shadeR = hash(seg) % 5;
        unsigned int tar = RGB(46 + shadeR, 49 + shadeR, 62 + shadeR);
        ground(-7, 7, 0, z - 4, z, tar);
        for (k = -1; k <= 1; k += 2) {
            float a = k * 7.0f, b = k * 8.0f;
            ground(a, b, 0.01f, z - 4, z - 2, RGB(190,34,46));
            ground(a, b, 0.01f, z - 2, z, RGB(226,226,232));
            ground(b, k * 10.4f, 0, z - 4, z, RGB(82,74,76));
            ground(k * 10.4f, k * 24.0f, -0.01f, z - 4, z, (seg & 1) ? RGB(164,126,84) : RGB(156,119,80));
            ground(k * 24.0f, k * 60.0f, -0.02f, z - 4, z, RGB(118,90,72));
            ground(a - k * 0.35f - 0.07f, a - k * 0.35f + 0.07f, 0.02f, z - 4, z, k < 0 ? RGB(255,196,46) : RGB(220,220,228));
            if (seg & 1) ground(k * 3.5f - 0.09f, k * 3.5f + 0.09f, 0.02f, z - 4, z, RGB(225,225,235));
            ground(-0.09f + k * 0.02f, 0.09f + k * 0.02f, 0.02f, z - 4, z - 1, RGB(200,200,214));
            /* guard rail */
            {
                float r[4][3] = { {k*10.3f,0.80f,z-4}, {k*10.3f,0.80f,z}, {k*10.3f,0.45f,z}, {k*10.3f,0.45f,z-4} };
                unsigned int c[4] = { RGB(176,184,202), RGB(176,184,202), RGB(82,88,108), RGB(82,88,108) };
                quad(r, c);
                if (z > -90) box(k * 10.4f, 0, z - 2, 0.16f, 0.75f, 0.16f, RGB(60,64,78));
            }
        }
    }
    /* cacti and rocks, tied to fixed places along the road */
    for (i = 0; i < 20; i++) {
        int id = (int)(dist / 9) + i - 1;
        float pz = dist - id * 9.0f;
        for (k = -1; k <= 1; k += 2) {
            unsigned int h = hash(id * 2 + (k > 0));
            float px = k * (11.8f + (h % 90) / 10.0f);
            if ((h >> 8) % 3 == 0) cactus(px, pz, 1.8f + ((h >> 11) % 18) / 10.0f);
            else if ((h >> 8) % 3 == 1) {
                float s = 0.7f + ((h >> 13) % 14) / 10.0f;
                wedge(px, 0, s * 0.8f, s * 1.9f, s * 0.9f, pz - s, pz + s, pz - s * 0.4f, pz + s * 0.5f, RGB(128,104,100));
            }
        }
    }
    /* mesas */
    for (i = 0; i < 6; i++) {
        int id = (int)(dist / 34) + i;
        float pz = dist - id * 34.0f;
        for (k = -1; k <= 1; k += 2) {
            unsigned int h = hash(id * 13 + k + 5);
            float px = k * (32.0f + h % 16), w = 12.0f + (h >> 6) % 10, ht = 6.0f + (h >> 12) % 10;
            wedge(px, 0, ht * 0.55f, w * 1.4f, w, pz - 8, pz + 8, pz - 6, pz + 6, RGB(122,84,90));
            wedge(px, ht * 0.55f, ht, w * 0.85f, w * 0.65f, pz - 5, pz + 5, pz - 4, pz + 4, RGB(146,102,102));
        }
    }
    /* street lamps every 30 m */
    for (i = 0; i < 6; i++) {
        int id = (int)(dist / 30) + i;
        float pz = dist - id * 30.0f;
        k = (id & 1) ? 1 : -1;
        box(k * 10.8f, 0, pz, 0.2f, 6.0f, 0.2f, RGB(110,118,140));
        box(k * 9.4f, 5.9f, pz, 3.0f, 0.14f, 0.14f, RGB(110,118,140));
        box(k * 8.0f, 5.75f, pz, 0.9f, 0.2f, 0.4f, RGB(255,240,200));
    }
}
static void lampGlow(void) {
    int i;
    for (i = 0; i < 6; i++) {
        int id = (int)(dist / 30) + i;
        float pz = dist - id * 30.0f;
        int k = (id & 1) ? 1 : -1;
        if (pz > 4) continue;
        glow(k * 8.0f, 5.75f, pz, 1.5f, 1.1f, RGBA(255,220,150,150), 0);
        glow(k * 6.5f, 0.04f, pz, 4.5f, 6.0f, RGBA(255,215,160,45), 1);
    }
}
static void camera(float ex, float ey, float ez, float ax, float ay, float az, float fov) {
    ScePspFVector3 eye = { ex, ey, ez }, at = { ax, ay, az }, up = { 0, 1, 0 };
    sceGumMatrixMode(GU_PROJECTION); sceGumLoadIdentity(); sceGumPerspective(fov, 16.0f / 9.0f, 0.5f, 220);
    sceGumMatrixMode(GU_VIEW);       sceGumLoadIdentity(); sceGumLookAt(&eye, &at, &up);
    sceGumMatrixMode(GU_MODEL);      sceGumLoadIdentity();
}
/* title screen: the car on a turntable */
static void showroom(void) {
    int i, k;
    float a = clockT * 0.5f;
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    vgrad(0, 272, RGB(8,9,18), RGB(16,18,34));
    camera(sinf(a) * 7.0f, 3.2f, cosf(a) * 7.0f, 0, 0.9f, 0, 48);
    sceGuEnable(GU_DEPTH_TEST);
    for (i = 0; i < 32; i++) {
        float p = i * 0.19635f, q = (i + 1) * 0.19635f;
        for (k = 0; k < 3; k++) {
            static const float R0[3] = { 0, 3.3f, 4.1f }, R1[3] = { 3.3f, 3.45f, 4.18f };
            static const unsigned int C[3] = { RGB(52,56,68), RGB(110,232,255), RGB(240,84,160) };
            float s[4][3] = { {cosf(p)*R0[k],0,sinf(p)*R0[k]}, {cosf(p)*R1[k],0,sinf(p)*R1[k]},
                              {cosf(q)*R1[k],0,sinf(q)*R1[k]}, {cosf(q)*R0[k],0,sinf(q)*R0[k]} };
            unsigned int c[4] = { C[k], C[k], C[k], C[k] };
            quad(s, c);
        }
    }
    carModel(0, 0, RGB(212,28,40));
    glowOn();
    carGlow(0, 0, RGBA(255,60,170,90), 0);
    glowOff();
}
static void scene(void) {
    float pz;
    int i, blink = (int)(timer * 6) & 1;
    float cz = dist - cop.s;

    if (state == MENU) { showroom(); return; }
    sky();
    camera(x * 0.75f, 3.2f, 7.5f, x * 0.9f, 0.8f, -8, boosting ? 72 : 65);
    sceGuEnable(GU_DEPTH_TEST);
    sceGuFog(55, 172, FOG);
    sceGuEnable(GU_FOG);

    desert();
    for (i = 0; i < NTRAF; i++) {
        pz = dist - traf[i].s;
        if (pz < 6 && pz > -170) carModel(traf[i].x, pz, traf[i].col);
    }
    for (i = 0; i < NRIV; i++) {
        pz = dist - riv[i].s;
        if (pz < 6 && pz > -170) carModel(riv[i].x, pz, riv[i].col);
    }
    for (i = 0; i < NPICK; i++) {
        pz = dist - pick[i].s;
        if (!pick[i].hit && pz < 6 && pz > -170) box(pick[i].x, 0.6f, pz, 0.8f, 0.8f, 0.8f, RGB(39,224,255));
    }
    if (copOn && cz < 6) {
        carModel(cop.x, cz, RGB(232,236,242));
        box(cop.x - 0.3f, 1.34f, cz + 0.35f, 0.5f, 0.18f, 0.3f, blink ? RGB(255,30,30) : RGB(90,10,10));
        box(cop.x + 0.3f, 1.34f, cz + 0.35f, 0.5f, 0.18f, 0.3f, blink ? RGB(10,20,90) : RGB(40,80,255));
    }
    /* the finish gate */
    pz = dist - TRACK_LEN;
    if (pz > -170 && pz < 6) {
        box(-8.6f, 0, pz, 0.5f, 6, 0.5f, RGB(200,200,210));
        box(8.6f, 0, pz, 0.5f, 6, 0.5f, RGB(200,200,210));
        for (i = 0; i < 18; i++) {
            box(-8.5f + i, 5.0f, pz, 1, 0.6f, 0.3f, (i & 1) ? RGB(20,20,24) : RGB(255,255,255));
            box(-8.5f + i, 5.6f, pz, 1, 0.6f, 0.3f, (i & 1) ? RGB(255,255,255) : RGB(20,20,24));
        }
    }
    carModel(x, 0, RGB(212,28,40));

    glowOn();
    lampGlow();
    carGlow(x, 0, RGBA(255,60,170,85), boosting);
    for (i = 0; i < NRIV; i++) {
        pz = dist - riv[i].s;
        if (pz < 4 && pz > -110) carGlow(riv[i].x, pz, RGBA(80,160,255,40), 0);
    }
    for (i = 0; i < NTRAF; i++) {
        pz = dist - traf[i].s;
        if (pz < 4 && pz > -110) carGlow(traf[i].x, pz, 0, 0);
    }
    for (i = 0; i < NPICK; i++) {
        pz = dist - pick[i].s;
        if (!pick[i].hit && pz < 4 && pz > -130) glow(pick[i].x, 1.0f, pz, 1.4f, 1.4f, RGBA(39,224,255,150), 0);
    }
    if (copOn && cz < 4) glow(cop.x, 1.5f, cz, 3.0f, 1.8f, blink ? RGBA(255,30,30,150) : RGBA(40,80,255,150), 0);
    glowOff();
}
static void line2d(float x0, float y0, float x1, float y1, unsigned int c0, unsigned int c1) {
    Vtx *v = sceGuGetMemory(2 * sizeof(Vtx));
    vset(&v[0], x0, y0, 0, c0); vset(&v[1], x1, y1, 0, c1);
    sceGuDrawArray(GU_LINES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_2D, 2, 0, v);
}
static void blendOn(void) { sceGuEnable(GU_BLEND); sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0); }
static void weather(void) { /* rain, plus speed lines when boosting */
    int i;
    for (i = 0; i < 45; i++) {
        unsigned int h = hash(i + 900);
        float y = fmodf((h >> 9) % 272 + clockT * (330 + h % 120), 272.0f), px = h % 480;
        float dx = (px - 240) * 0.02f * (speed / 60.0f);
        line2d(px, y, px + dx, y + 9, RGBA(160,190,255,0), RGBA(190,215,255,110));
    }
    if (boosting)
        for (i = 0; i < 26; i++) {
            float a = (rand() % 628) / 100.0f, r = 150 + rand() % 90, c = cosf(a), s = sinf(a);
            line2d(240 + c * r, 120 + s * r * 0.6f, 240 + c * (r + 60), 120 + s * (r + 60) * 0.6f,
                   RGBA(200,230,255,0), RGBA(200,230,255,120));
        }
}
static void dial(int cx, int cy) {
    char b[16];
    int i, kmh = (int)(speed * 3.6f);
    float f = speed / 72.0f;
    rect(cx - 36, cy - 30, 72, 58, RGBA(10,12,28,170));
    for (i = 0; i < 24; i++) {
        float a = 2.35f + i * 0.205f;
        unsigned int c = i < f * 24 ? (i > 18 ? RGB(255,70,60) : RGB(39,224,255)) : RGB(60,66,96);
        line2d(cx + cosf(a) * 27, cy + sinf(a) * 27, cx + cosf(a) * 35, cy + sinf(a) * 35, c, c);
    }
    snprintf(b, sizeof b, "%d", kmh);
    text(cx - (int)strlen(b) * 6 + 1, cy - 10, 3, RGB(255,255,255), b);
    text(cx - 12, cy + 10, 2, RGB(190,196,220), "KM/H");
}
static void hud(void) {
    static const char *ORD[4] = { "1ST", "2ND", "3RD", "4TH" };
    char b[48];
    int i;
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    blendOn();
    if (state == MENU) {
        title(28, 20, 6, RGB(236,72,140), "MIDNIGHT RUN");
        title(25, 17, 6, RGB(255,255,255), "MIDNIGHT RUN");
        centre(62, 2, RGB(190,196,220), "BRAKE WHILE STEERING TO DRIFT");
        rect(150, 226, 180, 26, RGB(226,54,126));
        centre(234, 2, RGB(255,255,255), "PRESS X TO START");
        rect(140, 256, 200, 13, RGBA(8,9,18,235));
        centre(260, 1, RGB(150,156,190), "X OR R: NITRO   SQUARE OR L: BRAKE");
        sceGuDisable(GU_BLEND);
        return;
    }
    weather();
    /* everything sits along the top so on-screen emulator buttons do not hide it */
    rect(8, 8, 60, 28, RGB(255,196,40));
    text(15, 14, 4, RGB(20,16,30), ORD[place - 1]);
    dial(112, 38);
    rect(352, 6, 122, 44, RGBA(10,12,28,170));
    snprintf(b, sizeof b, "%d.%02d KM LEFT", (int)((TRACK_LEN - (dist < TRACK_LEN ? dist : TRACK_LEN)) / 1000),
             (int)((TRACK_LEN - (dist < TRACK_LEN ? dist : TRACK_LEN)) / 10) % 100);
    text(358, 10, 2, RGB(255,255,255), b);
    snprintf(b, sizeof b, "TIME %d.%d", (int)timer, (int)(timer * 10) % 10);
    text(358, 23, 2, RGB(190,196,220), b);
    text(358, 38, 1, RGB(39,224,255), "NITRO");
    rect(382, 37, 86, 8, RGB(40,44,70));
    rect(382, 37, (int)(86 * nitro), 8, boosting ? RGB(236,72,140) : RGB(39,224,255));
    /* race progress */
    rect(180, 12, 150, 3, RGB(70,76,108));
    for (i = 0; i < NRIV; i++) rect(178 + (int)(148 * fminf(riv[i].s / TRACK_LEN, 1)), 10, 5, 7, riv[i].col);
    rect(177 + (int)(148 * fminf(dist / TRACK_LEN, 1)), 9, 7, 9, RGB(255,50,60));
    if (drifting) centre(80, 3, RGB(39,224,255), "DRIFT");
    if (noteT > 0) centre(58, 3, RGB(255,120,80), note);
    if (copOn) rect(0, 0, 480, 4, (int)(timer * 6) & 1 ? RGB(255,30,30) : RGB(40,80,255));
    if (state == COUNT) {
        snprintf(b, sizeof b, "%d", count > 3 ? 3 : (int)count + 1);
        centre(85, 12, RGB(255,196,40), b);
    }
    if (state == PAUSE) centre(110, 6, RGB(255,255,255), "PAUSED");
    if (state == DONE) {
        rect(90, 70, 300, 130, RGBA(12,14,30,225));
        snprintf(b, sizeof b, "%s PLACE!", ORD[place - 1]);
        centre(85, 5, RGB(255,196,40), b);
        snprintf(b, sizeof b, "TIME %d.%d   BEST %d.%d", (int)timer, (int)(timer * 10) % 10, (int)best, (int)(best * 10) % 10);
        centre(130, 2, RGB(255,255,255), b);
        centre(170, 2, RGB(190,196,220), "PRESS X TO RACE AGAIN");
    }
    sceGuDisable(GU_BLEND);
}

int main(void) {
    SceCtrlData pad;
    unsigned int old = 0;
    int th = sceKernelCreateThread("cb", cbThread, 0x11, 0xFA0, 0, 0);
    if (th >= 0) sceKernelStartThread(th, 0, 0);
    initGu();
    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);

    while (running) {
        float stick;
        sceCtrlReadBufferPositive(&pad, 1);
        stick = (pad.Lx - 128) / 127.0f;
        if (fabsf(stick) < 0.25f) stick = 0;
        update(1.0f / 30.0f, pad.Buttons, pad.Buttons & ~old, stick);
        old = pad.Buttons;

        sceGuStart(GU_DIRECT, list);
        sceGuClearColor(FOG);
        sceGuClearDepth(0);
        sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
        scene();
        hud();
        sceGuFinish();
        sceGuSync(0, 0);
        sceDisplayWaitVblankStart(); /* two vblanks = steady 30 fps */
        sceDisplayWaitVblankStart();
        sceGuSwapBuffers();
    }
    sceGuTerm();
    sceKernelExitGame();
    return 0;
}
