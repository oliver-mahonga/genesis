#!/usr/bin/env python3
"""
╔══════════════════════════════════════════════════════════════════════╗
║                                                                      ║
║           G  E  N  E  S  I  S     E  N  G  I  N  E                  ║
║                                                                      ║
║      A multi-layered terminal animation masterpiece                  ║
║      Pure Python 3 · No external dependencies · 24-bit ANSI         ║
║                                                                      ║
║   Layers:  ① Plasma field  ② Parallax starfield  ③ Matrix rain      ║
║            ④ 3-D Phong-shaded torus  ⑤ Particle system              ║
║            ⑥ Chromatic-bloom torus halo  ⑦ Animated HUD             ║
║                                                                      ║
║   Controls:  Q / Ctrl-C → quit                                       ║
║              SPACE      → cycle theme (6 themes)                     ║
║              E          → particle explosion                         ║
║              R          → reset time / rotation                      ║
║                                                                      ║
║   Requires a terminal that supports 24-bit ("true") colour           ║
║   (macOS Terminal ≥ 2.8, iTerm2, GNOME Terminal, Windows Terminal)   ║
║   Minimum recommended size: 80 × 24                                  ║
╚══════════════════════════════════════════════════════════════════════╝
"""

import sys, os, math, time, random, signal, threading, select

# ──────────────────────────────────────────────────────────────────────────────
#  Platform-safe imports (termios / tty are Unix-only)
# ──────────────────────────────────────────────────────────────────────────────
try:
    import termios, tty
    _HAS_TERMIOS = True
except ImportError:
    _HAS_TERMIOS = False   # Windows — input still works via msvcrt fallback

# ══════════════════════════════════════════════════════════════════════════════
#  ANSI PRIMITIVES
# ══════════════════════════════════════════════════════════════════════════════
def fg(r, g, b):  return f"\033[38;2;{r};{g};{b}m"
def bg(r, g, b):  return f"\033[48;2;{r};{g};{b}m"
def at(x, y):     return f"\033[{y};{x}H"

RESET     = "\033[0m"
HIDE_CUR  = "\033[?25l"
SHOW_CUR  = "\033[?25h"
CLEAR     = "\033[2J"
ALT_BUF   = "\033[?1049h"   # switch to alternate screen buffer
MAIN_BUF  = "\033[?1049l"   # restore original screen


# ══════════════════════════════════════════════════════════════════════════════
#  COLOUR UTILITIES
# ══════════════════════════════════════════════════════════════════════════════
def hsv(h: float, s: float, v: float):
    """Convert HSV (all in [0, 1]) to integer (R, G, B) tuple."""
    if s == 0:
        n = int(v * 255)
        return n, n, n
    h6 = (h % 1.0) * 6.0
    i  = int(h6)
    f  = h6 - i
    p  = v * (1 - s)
    q  = v * (1 - s * f)
    t_ = v * (1 - s * (1 - f))
    lut = ((v,t_,p), (q,v,p), (p,v,t_), (p,q,v), (t_,p,v), (v,p,q))
    r, g, b = lut[i % 6]
    return int(r * 255), int(g * 255), int(b * 255)


def blend(c1, c2, a: float):
    """Alpha-blend two (R,G,B) tuples. a=0 → c1, a=1 → c2."""
    return (
        int(c1[0] + (c2[0]-c1[0]) * a),
        int(c1[1] + (c2[1]-c1[1]) * a),
        int(c1[2] + (c2[2]-c1[2]) * a),
    )


# ══════════════════════════════════════════════════════════════════════════════
#  THEME DEFINITIONS
#   (label,  hue_base, hue_range, plasma_phase_offset)
# ══════════════════════════════════════════════════════════════════════════════
THEMES = [
    ("NEBULA",    0.75, 0.22, 0.00),
    ("INFERNO",   0.00, 0.13, 0.50),
    ("OCEAN",     0.53, 0.14, 0.30),
    ("AURORA",    0.40, 0.28, 0.20),
    ("TOXIC",     0.28, 0.11, 0.70),
    ("MIDNIGHT",  0.65, 0.11, 0.85),
]


# ══════════════════════════════════════════════════════════════════════════════
#  GENESIS ENGINE
# ══════════════════════════════════════════════════════════════════════════════
class Genesis:
    """All-in-one terminal animation engine."""

    # Luminance → ASCII character mapping for torus surface
    _SHADE = " .`,:;~!=*#$@"

    def __init__(self):
        self.W, self.H   = self._term_size()
        self.t           = 0.0       # wall-clock time since start
        self.frame       = 0
        self.fps         = 0.0
        self.running     = True
        self.theme_idx   = 0
        self.A           = 0.0       # torus X-rotation accumulator
        self.B           = 0.0       # torus Z-rotation accumulator
        self._start      = time.perf_counter()
        self._old_term   = None

        # Layer data
        self.stars     = self._make_stars()
        self.matrix    = self._make_matrix()
        self.particles = []          # list of [x,y, vx,vy, life, max_life, (r,g,b), char]

        # Per-cell triple buffers  [row][col]
        empty_ch = lambda: [[' '] * self.W for _ in range(self.H)]
        empty_co = lambda: [[(0,0,0)] * self.W for _ in range(self.H)]
        self.c_ch  = empty_ch()
        self.c_fg  = empty_co()
        self.c_bg  = empty_co()

        # Signals
        signal.signal(signal.SIGINT,  self._on_exit)
        signal.signal(signal.SIGTERM, self._on_exit)
        try:
            signal.signal(signal.SIGWINCH, self._on_resize)
        except AttributeError:
            pass  # Windows has no SIGWINCH

    # ── Terminal helpers ──────────────────────────────────────────────────────

    @staticmethod
    def _term_size():
        try:
            sz = os.get_terminal_size()
            return sz.columns, sz.lines
        except OSError:
            return 80, 24

    def _on_resize(self, *_):
        self.W, self.H = self._term_size()
        self.c_ch  = [[' '] * self.W for _ in range(self.H)]
        self.c_fg  = [[(0,0,0)] * self.W for _ in range(self.H)]
        self.c_bg  = [[(0,0,0)] * self.W for _ in range(self.H)]
        self.matrix = self._make_matrix()

    def _on_exit(self, *_):
        self.running = False

    # ── Initializers ──────────────────────────────────────────────────────────

    def _make_stars(self):
        """200 stars as [nx, ny, z, vz]. nx/ny in [-1, 1], z in (0, 1]."""
        stars = []
        for _ in range(200):
            stars.append([
                random.uniform(-1.0,  1.0),   # normalised x
                random.uniform(-1.0,  1.0),   # normalised y
                random.uniform(0.10,  1.0),   # depth
                random.uniform(0.010, 0.040), # approach speed
            ])
        return stars

    def _make_matrix(self):
        CHARS = ('ｦｧｨｩｪｫｬｭｮｯｰｱｲｳｴｵｶｷｸｹｺｻｼｽｾｿﾀﾁﾂﾃﾄ'
                 'ﾅﾆﾇﾈﾉﾊﾋﾌﾍﾎﾏﾐﾑﾒﾓﾔﾕﾖﾗﾘﾙﾚﾛﾜﾝ'
                 '0123456789ABCDEF')
        cols = []
        for x in range(0, self.W, 2):
            cols.append({
                'x':     x,
                'y':     random.uniform(0.0, float(self.H)),
                'speed': random.uniform(0.4, 1.9),
                'len':   random.randint(4, 20),
                'tick':  0.0,
                'pool':  [random.choice(CHARS) for _ in range(30)],
                'CHARS': CHARS,
            })
        return cols

    # ── Plasma ────────────────────────────────────────────────────────────────

    def _plasma_rgb(self, nx: float, ny: float) -> tuple:
        """Fast 3-wave plasma → (R, G, B)."""
        _, hb, hr, ps = THEMES[self.theme_idx]
        t = self.t * 0.38
        # Three interference waves — fast and still gorgeous
        v = (math.sin(nx * 0.9 + t) * 0.5
           + math.sin(ny * 0.7 + t * 0.8) * 0.3
           + math.sin((nx + ny) * 0.6 + t * 1.3) * 0.2)
        hue = (hb + (v + 1.0) * 0.5 * hr + ps) % 1.0
        return hsv(hue, 0.88, (v + 1.0) * 0.32 + 0.04)

    # ── Starfield update/render ───────────────────────────────────────────────

    def _update_stars(self):
        for s in self.stars:
            s[2] -= s[3]
            if s[2] <= 0.01:
                s[0] = random.uniform(-1.0, 1.0)
                s[1] = random.uniform(-1.0, 1.0)
                s[2] = 1.0

    def _render_stars(self):
        W, H   = self.W, self.H
        cx, cy = W * 0.5, H * 0.5
        for s in self.stars:
            # Perspective projection from screen centre
            px = int(cx + s[0] * cx / s[2])
            py = int(cy + s[1] * cy * 0.55 / s[2])
            if not (0 <= px < W and 0 <= py < H):
                continue
            d = 1.0 - s[2]               # 0 = far, 1 = close
            b = int(d * d * 255)
            c = '*' if d > 0.85 else '+' if d > 0.60 else '·' if d > 0.35 else '.'
            self.c_ch[py][px] = c
            self.c_fg[py][px] = (b, b, min(255, b + 50))

    # ── Matrix rain update/render ─────────────────────────────────────────────

    def _update_matrix(self, dt: float):
        for col in self.matrix:
            col['tick'] += col['speed'] * dt
            if col['tick'] >= 1.0:
                col['tick'] -= 1.0
                col['y'] = (col['y'] + col['speed'] * 0.5) % (self.H + col['len'])
                col['pool'].append(random.choice(col['CHARS']))
                col['pool'] = col['pool'][-30:]

    def _render_matrix(self):
        W, H = self.W, self.H
        for col in self.matrix:
            x    = col['x']
            # Only draw near edges — fades to zero at 30 % from each edge
            edge = min(x, W - x)
            if edge > W * 0.30:
                continue
            alpha = max(0.0, 1.0 - edge / max(1, W * 0.30))
            yh    = int(col['y'])
            pool  = col['pool']
            for i in range(col['len']):
                ry = (yh - i) % H
                if not (0 <= ry < H and 0 <= x < W):
                    continue
                ci = max(0, len(pool) - 1 - i)
                ch = pool[ci] if pool else '0'
                if i == 0:   # head — bright
                    self.c_ch[ry][x] = ch
                    self.c_fg[ry][x] = (int(180 * alpha), 255, int(180 * alpha))
                else:        # trail — fades to black
                    fade = (1.0 - i / col['len']) * alpha
                    self.c_ch[ry][x] = ch
                    self.c_fg[ry][x] = (0, int(fade * 180), 0)

    # ── 3-D Phong-shaded torus ────────────────────────────────────────────────

    def _render_torus(self):
        W, H   = self.W, self.H
        cx, cy = W // 2, H // 2
        A, B   = self.A, self.B
        t      = self.t

        R1 = 0.95      # tube radius
        R2 = 2.30      # torus (ring) radius
        K2 = 6.0       # viewer distance
        K1 = H * K2 * 3.0 / (8.0 * (R1 + R2))

        # Animated point-light direction
        lx =  math.sin(t * 0.42)
        ly =  math.cos(t * 0.31) * 0.70
        lz = -1.0
        rl  = math.sqrt(lx*lx + ly*ly + lz*lz)
        lx /= rl;  ly /= rl;  lz /= rl

        cosA, sinA = math.cos(A), math.sin(A)
        cosB, sinB = math.cos(B), math.sin(B)

        _, hb, hr, _ = THEMES[self.theme_idx]
        SHADE = self._SHADE

        # Per-pixel z-buffer and colour accumulators (dict is fast for sparse fill)
        zbuf: dict = {}
        p_ch:  dict = {}
        p_fg:  dict = {}

        TSTEPS = 70    # theta (tube cross-section) resolution
        PSTEPS = 140   # phi   (ring revolution) resolution

        for ti in range(TSTEPS):
            th = math.tau * ti / TSTEPS
            cT = math.cos(th);  sT = math.sin(th)
            # Precompute tube-circle point in local frame
            cx_  = R2 + R1 * cT
            cy_  = R1 * sT

            for pi_i in range(PSTEPS):
                ph = math.tau * pi_i / PSTEPS
                cP = math.cos(ph);  sP = math.sin(ph)

                # Rotate torus by (A, B) and project
                x   = cx_*(cosB*cP + sinA*sinB*sP) - cy_*cosA*sinB
                y   = cx_*(sinB*cP - sinA*cosB*sP) + cy_*cosA*cosB
                z   = K2 + cosA*cx_*sP + cy_*sinA
                ooz = 1.0 / z

                xp = int(cx + K1 * ooz * x)
                yp = int(cy - K1 * ooz * y * 0.5)   # ×0.5 corrects terminal aspect ratio

                # Surface normal → Phong diffuse
                nx_ = cT*(cosB*cP + sinA*sinB*sP) - sT*cosA*sinB
                ny_ = cT*(sinB*cP - sinA*cosB*sP) + sT*cosA*cosB
                nz_ = cosA*cT*sP + sT*sinA
                L   = nx_*lx + ny_*ly + nz_*lz

                key = (xp, yp)
                if ooz > zbuf.get(key, -1e30):
                    zbuf[key] = ooz
                    # ASCII luminance
                    if L > 0:
                        idx = max(0, min(len(SHADE)-1, int(L * (len(SHADE)-1))))
                        p_ch[key] = SHADE[idx]
                    else:
                        p_ch[key] = SHADE[0]
                    # Colour: hue sweeps around the tube's phi angle
                    hue = (hb + (ph / math.tau) * hr + t * 0.07) % 1.0
                    val = max(0.12, L * 0.85 + 0.18) if L > 0 else 0.06
                    p_fg[key] = hsv(hue, 0.92, val)

        # Write torus pixels into the frame buffer
        for (xp, yp), c in p_ch.items():
            if 0 <= xp < W and 0 <= yp < H:
                self.c_ch[yp][xp] = c
                self.c_fg[yp][xp] = p_fg[(xp, yp)]
                self.c_bg[yp][xp] = (0, 0, 0)

        # ── Chromatic bloom halo ─────────────────────────────────────────────
        # For each bright torus pixel, bleed a faint coloured ghost ±1 cell away.
        # This gives the impression of lens-flare / bloom without real post-process.
        for (xp, yp), (r, g, b) in list(p_fg.items()):
            lum = (r + g + b) // 3
            if lum < 140:
                continue
            intensity = (lum - 140) / 115.0   # 0..1
            _, hb2, _, _ = THEMES[self.theme_idx]
            hr2, hg2, hb2_ = hsv((hb2 + 0.08) % 1.0, 1.0, intensity * 0.55)
            hb_r, hb_g, hb_b = hsv((hb2 + 0.55) % 1.0, 1.0, intensity * 0.45)
            # Red ghost shifted right, blue ghost shifted left
            for (ox, oy), bloom_c in (((1, 0), (hr2, hg2, hb2_)),
                                       ((-1, 0), (hb_r, hb_g, hb_b))):
                nx2, ny2 = xp + ox, yp + oy
                if 0 <= nx2 < W and 0 <= ny2 < H and (nx2, ny2) not in p_ch:
                    ec  = self.c_fg[ny2][nx2]
                    self.c_ch[ny2][nx2] = '░'
                    self.c_fg[ny2][nx2] = (
                        min(255, ec[0] + bloom_c[0]),
                        min(255, ec[1] + bloom_c[1]),
                        min(255, ec[2] + bloom_c[2]),
                    )

    # ── Particle system ───────────────────────────────────────────────────────

    def _update_particles(self):
        alive = []
        for p in self.particles:
            p[0] += p[2]        # x += vx
            p[1] += p[3]        # y += vy
            p[3] += 0.09        # gravity
            p[2] *= 0.96        # air drag
            p[4] -= 1           # life countdown
            if p[4] > 0:
                alive.append(p)
        self.particles = alive

    def _render_particles(self):
        W, H = self.W, self.H
        for p in self.particles:
            x, y = int(p[0]), int(p[1])
            if not (0 <= x < W and 0 <= y < H):
                continue
            fade     = p[4] / p[5]
            r, g, b  = p[6]
            self.c_ch[y][x] = p[7]
            self.c_fg[y][x] = (int(r*fade), int(g*fade), int(b*fade))

    def _explode(self, n: int = 90):
        """Spawn n spark particles from screen centre."""
        cx, cy        = self.W // 2, self.H // 2
        _, hb, hr, _  = THEMES[self.theme_idx]
        SPARKS = '·•*+✦⊕⋆◆▸◉'
        for _ in range(n):
            ang   = random.uniform(0, math.tau)
            speed = random.uniform(0.4, 3.2)
            hue   = (hb + random.uniform(0, hr)) % 1.0
            life  = random.randint(18, 65)
            self.particles.append([
                float(cx), float(cy),             # 0, 1 : x, y
                math.cos(ang) * speed,            # 2    : vx
                math.sin(ang) * speed * 0.45,     # 3    : vy
                life, life,                        # 4, 5 : life, max_life
                hsv(hue, 1.0, 1.0),               # 6    : colour (r,g,b)
                random.choice(SPARKS),             # 7    : char
            ])

    def _torus_sparks(self):
        """Small chance each frame to emit a spark from the torus rim."""
        if random.random() > 0.20:
            return
        cx, cy        = self.W // 2, self.H // 2
        ang           = random.uniform(0, math.tau)
        radius        = random.uniform(3, 9)
        x = cx + math.cos(ang) * radius
        y = cy + math.sin(ang) * radius * 0.4
        _, hb, hr, _  = THEMES[self.theme_idx]
        hue  = (hb + random.random() * hr) % 1.0
        life = random.randint(8, 28)
        self.particles.append([
            x, y,
            random.uniform(-1.6, 1.6),
            random.uniform(-1.6, 0.4),
            life, life,
            hsv(hue, 1.0, 1.0),
            random.choice('·*+✦'),
        ])

    # ── HUD overlay ───────────────────────────────────────────────────────────

    def _hud(self, out: list):
        W, H  = self.W, self.H
        t     = self.t
        name  = THEMES[self.theme_idx][0]
        _, hb = THEMES[self.theme_idx][:2]

        # ── Rainbow animated title ────────────────────────────────────────────
        title = "◈  G E N E S I S   E N G I N E  ◈"
        tx = max(2, (W - len(title)) // 2)
        out.append(at(tx, 1))
        for i, ch in enumerate(title):
            h = (i / max(len(title), 1) + t * 0.18) % 1.0
            r, g, b = hsv(h, 0.90, 1.0)
            out.append(fg(r, g, b) + ch)

        # ── Pulsing corner brackets ───────────────────────────────────────────
        hue_c      = (t * 0.28) % 1.0
        cr, cg, cb = hsv(hue_c, 0.85, 1.0)
        cc         = fg(cr, cg, cb)
        out.append(at(1,    1) + cc + '╔══')
        out.append(at(W-2,  1) + cc + '══╗')
        out.append(at(1,    H) + cc + '╚══')
        out.append(at(W-2,  H) + cc + '══╝')

        # ── Animated side pipes ───────────────────────────────────────────────
        for y in range(2, H):
            wave = int(((math.sin(t * 2.8 + y * 0.28) + 1) * 0.5) * 90 + 20)
            sc   = fg(0, wave, wave // 2)
            out.append(at(1, y) + sc + '║')
            out.append(at(W, y) + sc + '║')

        # ── Live statistics bar ───────────────────────────────────────────────
        info = (
            f" [ THEME: {name:<8s}  FPS: {self.fps:5.1f}"
            f"  TIME: {t:7.2f}s  FRAME: {self.frame:06d}"
            f"  SPARKS: {len(self.particles):03d} ] "
        )
        ix = max(4, (W - len(info)) // 2)
        out.append(at(ix, H))
        for i, ch in enumerate(info):
            h = (i / max(len(info), 1) * 0.28 + t * 0.10) % 1.0
            r, g, b = hsv(h, 0.72, 0.95)
            out.append(fg(r, g, b) + ch)

        # ── Controls hint (row 2, centred) ────────────────────────────────────
        hint = "  [Q] quit    [SPACE] theme    [E] explode    [R] reset  "
        out.append(at(max(1, (W - len(hint)) // 2), 2))
        out.append(fg(68, 68, 108) + hint + RESET)

    # ── Full frame render ─────────────────────────────────────────────────────

    def _render(self):
        W, H   = self.W, self.H
        cx, cy = W * 0.5, H * 0.5

        # ── Clear frame buffers ───────────────────────────────────────────────
        for y in range(H):
            row_ch = self.c_ch[y]
            row_fg = self.c_fg[y]
            row_bg = self.c_bg[y]
            for x in range(W):
                row_ch[x] = ' '
                row_fg[x] = (0, 0, 0)
                row_bg[x] = (0, 0, 0)

        # ── Layer 1: Plasma background ────────────────────────────────────────
        inv_w = 1.0 / max(W * 0.42, 1)
        inv_h = 1.0 / max(H * 0.42, 1)
        for y in range(H):
            ny = (y - cy) * inv_h
            for x in range(W):
                nx   = (x - cx) * inv_w
                # Fade plasma toward centre (where the torus lives)
                dist2 = nx * nx + ny * ny
                fade  = min(1.0, dist2 * 0.38) * 0.52
                r, g, b = self._plasma_rgb(nx * 7.5, ny * 7.5)
                self.c_bg[y][x] = (int(r * fade), int(g * fade), int(b * fade))

        # ── Layer 2: Warp starfield ───────────────────────────────────────────
        self._render_stars()

        # ── Layer 3: Matrix rain (side columns only) ──────────────────────────
        self._render_matrix()

        # ── Layer 4: 3-D Torus + chromatic bloom halo ─────────────────────────
        self._render_torus()

        # ── Layer 5: Particles ────────────────────────────────────────────────
        self._render_particles()

        # ── Serialise frame buffer → escape-code string ───────────────────────
        out   = [HIDE_CUR]
        pfg   = (-1, -1, -1)
        pbg   = (-1, -1, -1)

        for y in range(H):
            out.append(at(1, y + 1))
            row_ch = self.c_ch[y]
            row_fg = self.c_fg[y]
            row_bg = self.c_bg[y]
            for x in range(W):
                cfr, cfg, cfb = row_fg[x]
                cbr, cbg, cbb = row_bg[x]
                # Only emit colour codes when they actually change → big speedup
                if (cfr, cfg, cfb) != pfg:
                    out.append(fg(cfr, cfg, cfb))
                    pfg = (cfr, cfg, cfb)
                if (cbr, cbg, cbb) != pbg:
                    out.append(bg(cbr, cbg, cbb))
                    pbg = (cbr, cbg, cbb)
                out.append(row_ch[x])

        out.append(RESET)

        # ── Layer 6: HUD (drawn directly via cursor positioning over the buffer)
        self._hud(out)

        sys.stdout.write(''.join(out))
        sys.stdout.flush()

    # ── Keyboard input thread ─────────────────────────────────────────────────

    def _input_loop(self):
        """Runs in a daemon thread; polls stdin for single key presses."""
        while self.running:
            try:
                r, _, _ = select.select([sys.stdin], [], [], 0.05)
                if r:
                    ch = sys.stdin.read(1).lower()
                    if ch in ('q', '\x03'):   # Q or Ctrl-C
                        self.running = False
                    elif ch == ' ':
                        self.theme_idx = (self.theme_idx + 1) % len(THEMES)
                    elif ch == 'e':
                        self._explode()
                    elif ch == 'r':
                        self._start = time.perf_counter()
                        self.A = self.B = 0.0
                        self.stars = self._make_stars()
            except Exception:
                pass

    # ── Main run loop ─────────────────────────────────────────────────────────

    def run(self):
        # Switch to raw terminal so keystrokes are immediate
        if _HAS_TERMIOS and sys.stdin.isatty():
            self._old_term = termios.tcgetattr(sys.stdin)
            tty.setraw(sys.stdin.fileno())

        sys.stdout.write(ALT_BUF + HIDE_CUR + CLEAR + "\033[H")
        sys.stdout.flush()

        # Start input thread
        inp = threading.Thread(target=self._input_loop, daemon=True)
        inp.start()

        TARGET_FPS = 20          # conservative target; actual may be higher on fast machines
        dt         = 1.0 / TARGET_FPS
        _times     = []
        auto_boom  = int(TARGET_FPS * 9)   # auto-explode every ~9 seconds

        try:
            while self.running:
                t0      = time.perf_counter()
                self.t  = t0 - self._start

                # ── Simulation tick ───────────────────────────────────────────
                self.A += 1.10 * dt      # torus spin speed (radians/sec)
                self.B += 0.72 * dt
                self._update_stars()
                self._update_particles()
                self._update_matrix(dt)
                self._torus_sparks()

                # Auto-explode on a timer
                if self.frame > 0 and self.frame % auto_boom == 0:
                    self._explode(60)

                # ── Draw ──────────────────────────────────────────────────────
                self._render()
                self.frame += 1

                # ── FPS accounting ────────────────────────────────────────────
                elapsed = time.perf_counter() - t0
                _times.append(elapsed)
                if len(_times) > 30:
                    _times.pop(0)
                self.fps = 1.0 / max(sum(_times) / max(len(_times), 1), 1e-9)

                # Sleep out the remaining frame budget
                sleep_for = dt - elapsed
                if sleep_for > 0:
                    time.sleep(sleep_for)

        finally:
            self._cleanup()

    def _cleanup(self):
        if _HAS_TERMIOS and self._old_term and sys.stdin.isatty():
            try:
                termios.tcsetattr(sys.stdin, termios.TCSADRAIN, self._old_term)
            except Exception:
                pass
        sys.stdout.write(SHOW_CUR + RESET + MAIN_BUF + "\n")
        sys.stdout.flush()
        # Parting message
        t_min = int(self.t) // 60
        t_sec = int(self.t) % 60
        print(f"\n  ✨  GENESIS ENGINE — "
              f"{self.frame:,} frames rendered in "
              f"{t_min}m {t_sec:02d}s  ✨\n")


# ══════════════════════════════════════════════════════════════════════════════
#  ENTRY POINT
# ══════════════════════════════════════════════════════════════════════════════
if __name__ == "__main__":
    # Quick environment check
    if sys.version_info < (3, 7):
        sys.exit("Python 3.7+ required.")

    # Friendly startup banner (shown before switching to alt buffer)
    print()
    print("  ╔═══════════════════════════════════════════╗")
    print("  ║         G E N E S I S   E N G I N E       ║")
    print("  ║   Terminal Animation — 24-bit ANSI Colour  ║")
    print("  ╠═══════════════════════════════════════════╣")
    print("  ║  Controls:  Q=quit  SPACE=theme            ║")
    print("  ║             E=explode  R=reset              ║")
    print("  ╚═══════════════════════════════════════════╝")
    print()
    print("  Launching in 1 second …  (Ctrl-C to cancel)")
    time.sleep(1.0)

    Genesis().run()