/* Midnight Run - PSP edition (v0.1) */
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
#define FOG RGB(23,29,54)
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
/* box centred on x,z, standing on y */
static void box(float x, float y, float z, float w, float h, float d, unsigned int c) {
    static const unsigned char F[5][4] = { {4,5,6,7}, {1,0,3,2}, {0,4,7,3}, {5,1,2,6}, {7,6,2,3} };
    static const int S[5] = { 100, 60, 75, 75, 100 };
    float p[8][3];
    int i, k;
    Vtx *v = sceGuGetMemory(30 * sizeof(Vtx)), *o = v;
    for (i = 0; i < 8; i++) {
        p[i][0] = x + (((i & 3) == 1 || (i & 3) == 2) ? w : -w) * 0.5f;
        p[i][1] = y + (((i & 3) >= 2) ? h : 0);
        p[i][2] = z + ((i >= 4) ? d : -d) * 0.5f;
    }
    for (i = 0; i < 5; i++) {
        static const int T[6] = { 0, 1, 2, 0, 2, 3 };
        unsigned int fc = shade(c, S[i]);
        for (k = 0; k < 6; k++, o++) {
            const float *q = p[F[i][T[k]]];
            o->c = fc; o->x = q[0]; o->y = q[1]; o->z = q[2];
        }
    }
    draw3d(GU_TRIANGLES, 30, v);
}
/* flat strip on the ground, cut into short pieces so the PSP can clip it */
static void ground(float x0, float x1, float y, float z0, float z1, unsigned int c) {
    Vtx *v = sceGuGetMemory(6 * sizeof(Vtx));
    float q[6][2] = { {x0,z0}, {x1,z0}, {x1,z1}, {x0,z0}, {x1,z1}, {x0,z1} };
    int i;
    for (i = 0; i < 6; i++) { v[i].c = c; v[i].x = q[i][0]; v[i].y = y; v[i].z = q[i][1]; }
    draw3d(GU_TRIANGLES, 6, v);
}
static void carModel(float x, float z, unsigned int col) {
    int k;
    box(x, 0.25f, z, 1.9f, 0.55f, 4.2f, col);
    box(x, 0.80f, z + 0.3f, 1.6f, 0.5f, 1.9f, shade(col, 55));
    for (k = -1; k <= 1; k += 2) {
        box(x + k * 0.9f, 0, z - 1.3f, 0.3f, 0.6f, 0.7f, RGB(12,12,14));
        box(x + k * 0.9f, 0, z + 1.3f, 0.3f, 0.6f, 0.7f, RGB(12,12,14));
        box(x + k * 0.6f, 0.55f, z + 2.12f, 0.45f, 0.18f, 0.05f, RGB(255,40,40));
        box(x + k * 0.6f, 0.50f, z - 2.12f, 0.40f, 0.18f, 0.05f, RGB(255,246,221));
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
static void centre(int y, int s, unsigned int c, const char *t) {
    text(240 - (int)strlen(t) * 2 * s, y, s, c, t);
}

/* ---------- game ---------- */
enum { MENU, COUNT, RACE, PAUSE, DONE };
static int state = MENU, drifting, copOn, copUsed, busted;
static float dist, x, speed, nitro, timer, count, best, heat, noteT;
static char note[48];
static Car traf[NTRAF], pick[NPICK], cop;

static float rnd(float a, float b) { return a + (b - a) * (rand() % 10000) / 10000.0f; }
static void say(const char *m) { snprintf(note, sizeof note, "%s", m); noteT = 2.2f; }
static void spawnTraffic(Car *c, float s) {
    static const unsigned int P[5] = { RGB(23,99,255), RGB(224,165,38), RGB(232,236,242), RGB(34,197,94), RGB(138,43,226) };
    c->s = s; c->x = -5.25f + 3.5f * (rand() % 4); c->v = rnd(17, 27); c->col = P[rand() % 5]; c->hit = 0;
}
static void reset(void) {
    int i;
    dist = 0; x = 1.75f; speed = 0; nitro = 1; timer = 0; count = 3.5f; heat = 0; noteT = 0;
    copOn = copUsed = busted = drifting = 0;
    for (i = 0; i < NTRAF; i++) spawnTraffic(&traf[i], 60 + i * 32);
    for (i = 0; i < NPICK; i++) { pick[i].s = 250 + i * 430; pick[i].x = -5.25f + 3.5f * (rand() % 4); pick[i].hit = 0; }
    state = COUNT;
}
static void update(float dt, unsigned int held, unsigned int pressed, float stick) {
    int i, boost, brake;
    float steer = stick, top;

    if (state == MENU || state == DONE) {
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
    for (i = 0; i < NPICK; i++)
        if (!pick[i].hit && fabsf(pick[i].s - dist) < 3 && fabsf(pick[i].x - x) < 1.7f) {
            pick[i].hit = 1; nitro = nitro + 0.45f > 1 ? 1 : nitro + 0.45f; say("+ NITRO");
        }

    if (!copUsed && dist > TRACK_LEN * 0.34f) {
        copUsed = copOn = 1;
        cop.s = dist - 34; cop.x = x > 0 ? x - 4 : x + 4; cop.v = speed + 6; cop.hit = 0;
        heat = 0; count = 0; say("POLICE! OUTRUN THEM");
    }
    if (copOn) {
        float gap = dist - cop.s, goal, dv, dx;
        count += dt; /* reused as chase time once the race has started */
        goal = gap > 45 ? 61 : gap < -3 ? speed - 14 : gap < 3 ? speed : 57;
        dv = goal - cop.v;
        cop.v += dv > 22 * dt ? 22 * dt : dv < -40 * dt ? -40 * dt : dv;
        cop.s += cop.v * dt;
        dx = (gap < 14 ? x + (x > 0 ? -2.2f : 2.2f) : x) - cop.x;
        cop.x += dx > 8 * dt ? 8 * dt : dx < -8 * dt ? -8 * dt : dx;
        heat = fabsf(dist - cop.s) < 7 ? heat + dt : heat - dt * 0.6f;
        if (heat < 0) heat = 0;
        if (heat > 3) { copOn = 0; busted = 1; speed *= 0.25f; say("BUSTED! +10 SECONDS"); timer += 10; }
        else if (gap > 80 || count > 28) { copOn = 0; say("YOU SHOOK THEM OFF"); }
    }
    if (noteT > 0) noteT -= dt;
    if (dist >= TRACK_LEN) {
        state = DONE; copOn = 0;
        if (best == 0 || timer < best) best = timer;
    }
}
static void scene(void) {
    ScePspFVector3 eye = { x * 0.75f, 3.2f, 7.5f }, at = { x * 0.9f, 0.8f, -8 }, up = { 0, 1, 0 };
    float off = fmodf(dist, 8.0f), z;
    int i, k;

    sceGumMatrixMode(GU_PROJECTION); sceGumLoadIdentity(); sceGumPerspective(65, 16.0f / 9.0f, 0.5f, 220);
    sceGumMatrixMode(GU_VIEW);       sceGumLoadIdentity(); sceGumLookAt(&eye, &at, &up);
    sceGumMatrixMode(GU_MODEL);      sceGumLoadIdentity();
    sceGuEnable(GU_DEPTH_TEST);
    sceGuFog(45, 170, FOG);
    sceGuEnable(GU_FOG);

    for (z = 8 + off; z > -170; z -= 4) {
        int dash = ((int)floorf((dist - z) / 4.0f)) & 1;
        for (k = -2; k < 2; k++) ground(k * 3.5f, (k + 1) * 3.5f, 0, z - 4, z, RGB(34,36,44));
        ground(-12, -7, 0, z - 4, z, RGB(14,16,24));
        ground(7, 12, 0, z - 4, z, RGB(14,16,24));
        for (k = -1; k <= 1; k += 2) {
            ground(k * 7.0f - 0.12f, k * 7.0f + 0.12f, 0.02f, z - 4, z, RGB(220,220,230));
            if (dash) ground(k * 3.5f - 0.08f, k * 3.5f + 0.08f, 0.02f, z - 4, z, RGB(190,190,200));
        }
        ground(-0.1f, 0.1f, 0.02f, z - 4, z, RGB(255,196,46));
    }
    /* buildings and street lamps repeat every 24 m */
    for (i = 0; i < 8; i++) {
        int id = (int)(dist / 24) + i;
        float bz = -(id * 24 - dist);
        for (k = -1; k <= 1; k += 2) {
            int r = (id * 7919 + (k + 2) * 131) & 1023;
            float h = 6 + r % 13, bx = k * (17 + r % 5);
            int w;
            box(bx, 0, bz, 8, h, 14, RGB(26 + r % 18, 30 + r % 14, 52 + r % 24));
            for (w = 0; w < (int)h / 3; w++)
                box(bx - k * 4.05f, 1.5f + w * 3, bz + (float)((r >> w) & 3) * 2 - 3, 0.1f, 1.2f, 2,
                    (r >> w) & 4 ? RGB(255,213,138) : RGB(159,216,255));
            box(k * 9.0f, 0, bz - 12, 0.18f, 5.5f, 0.18f, RGB(120,126,140));
            box(k * 8.2f, 5.4f, bz - 12, 1.6f, 0.2f, 0.4f, RGB(255,230,160));
        }
    }
    for (i = 0; i < NTRAF; i++) {
        float tz = -(traf[i].s - dist);
        if (tz < 6 && tz > -170) carModel(traf[i].x, tz, traf[i].col);
    }
    for (i = 0; i < NPICK; i++) {
        float pz = -(pick[i].s - dist);
        if (!pick[i].hit && pz < 6 && pz > -170) box(pick[i].x, 0.6f, pz, 0.9f, 0.9f, 0.9f, RGB(39,224,255));
    }
    if (copOn && dist - cop.s < 6) {
        float cz = dist - cop.s;
        int blink = (int)(timer * 6) & 1;
        carModel(cop.x, cz, RGB(232,236,242));
        box(cop.x - 0.35f, 1.3f, cz + 0.3f, 0.6f, 0.22f, 0.35f, blink ? RGB(255,30,30) : RGB(90,10,10));
        box(cop.x + 0.35f, 1.3f, cz + 0.3f, 0.6f, 0.22f, 0.35f, blink ? RGB(10,20,90) : RGB(40,80,255));
    }
    carModel(x, 0, RGB(212,20,28));
}
static void hud(void) {
    char b[48];
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    if (state == MENU) {
        centre(60, 8, RGB(255,200,31), "MIDNIGHT RUN");
        centre(140, 3, RGB(255,255,255), "PRESS X TO START");
        centre(190, 2, RGB(190,196,220), "X OR R: NITRO    SQUARE OR L: BRAKE");
        centre(210, 2, RGB(190,196,220), "BRAKE WHILE STEERING TO DRIFT");
        return;
    }
    snprintf(b, sizeof b, "%d KM/H", (int)(speed * 3.6f));
    text(12, 240, 4, RGB(255,255,255), b);
    rect(340, 246, 128, 12, RGB(40,44,70));
    rect(340, 246, (int)(128 * nitro), 12, RGB(39,224,255));
    text(340, 232, 2, RGB(39,224,255), "NITRO");
    snprintf(b, sizeof b, "TIME %d.%d", (int)timer, (int)(timer * 10) % 10);
    text(12, 10, 3, RGB(255,255,255), b);
    rect(340, 14, 128, 6, RGB(40,44,70));
    rect(340, 14, (int)(128 * (dist < TRACK_LEN ? dist / TRACK_LEN : 1)), 6, RGB(255,200,31));
    if (drifting) centre(80, 3, RGB(39,224,255), "DRIFT");
    if (noteT > 0) centre(44, 3, RGB(255,120,80), note);
    if (copOn) rect(0, 0, 480, 4, (int)(timer * 6) & 1 ? RGB(255,30,30) : RGB(40,80,255));
    if (state == COUNT) {
        snprintf(b, sizeof b, "%d", (int)count + 1);
        centre(90, 12, RGB(255,200,31), count > 3 ? "3" : b);
    }
    if (state == PAUSE) centre(110, 6, RGB(255,255,255), "PAUSED");
    if (state == DONE) {
        rect(90, 70, 300, 130, RGB(12,14,30));
        centre(85, 5, RGB(255,200,31), "FINISH!");
        snprintf(b, sizeof b, "TIME %d.%d   BEST %d.%d", (int)timer, (int)(timer * 10) % 10, (int)best, (int)(best * 10) % 10);
        centre(130, 2, RGB(255,255,255), b);
        centre(170, 2, RGB(190,196,220), "PRESS X TO RACE AGAIN");
    }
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
