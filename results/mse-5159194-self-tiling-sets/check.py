"""Independent audit check, written from the definitions (not from the author's scripts).
A) order 3: pieces built from the poster's side/angle lists as float polygons on the 30-60-90 reflection grid.
B) order n: pieces as exact cells of size 1 x 1/sqrt(n); tiling checked cell by cell; congruence checked on the real
   polygons with exact squared side lengths, so rotations by any angle and reflections are covered."""
import sys, math, itertools
from fractions import Fraction as F
from collections import deque

# ---------- B
def cells(kind, p, q, n):            # columns -> cells; p,q already multiplied by 4
    if kind == 'J': return {(0,j) for j in range(n-p)} | {(1,j) for j in range(q,q+p)}
    return {(0,j) for j in range(p)} | {(1,j) for j in range(n-p-q)} | {(2,j) for j in range(q)}
def params(n):
    a = -n % 4; b = (n-3*a)//4
    G = []
    for g in range(b):
        x, y, z = 12+2*(g//8), 1+g%8, 13+2*(g//8)
        G.append([('J',x,y),('T',x,y),('T',y,z),('J',z,y)])
    for g in range(a):
        t, s = 9+g, 12
        G.append([('J',t,0),('T',t,s),('J',s,t)])
    return a, b, G
def outline(S):
    """boundary as cyclic list of (squared length, turn); needs one simple loop"""
    nxt = {}
    for (i,j) in S:
        for e, o in ((((i,j),(i+1,j)),(i,j-1)), (((i+1,j),(i+1,j+1)),(i+1,j)),
                     (((i+1,j+1),(i,j+1)),(i,j+1)), (((i,j+1),(i,j)),(i-1,j))):
            if o not in S:
                if e[0] in nxt: return None      # pinch point
                nxt[e[0]] = e[1]
    s = min(nxt); path = [s]; v = nxt[s]
    while v != s: path.append(v); v = nxt[v]
    if len(path) != len(nxt): return None        # hole or several parts
    m = len(path); d = [(path[(k+1)%m][0]-path[k][0], path[(k+1)%m][1]-path[k][1]) for k in range(m)]
    c = [k for k in range(m) if d[k] != d[k-1]]
    out = []
    for t, k in enumerate(c):
        L = (c[(t+1)%len(c)]-k) % m
        e = d[c[(t+1)%len(c)]]
        out.append((L, d[k][0] != 0, d[k][0]*e[1]-d[k][1]*e[0]))
    return out
def canon(S, n):
    o = outline(S)
    if o is None: return None
    seq = [(F(L*L) if hor else F(L*L, n), t) for L, hor, t in o]
    m = len(seq)
    rev = [(seq[-k % m][0], seq[(-k-1) % m][1]) for k in range(m)]   # mirror image, turns keep their sign
    return min(tuple(s[k:]+s[:k]) for s in (seq, rev) for k in range(m))
def connected(S):
    s = next(iter(S)); seen = {s}; q = deque([s])
    while q:
        i, j = q.popleft()
        for c in ((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
            if c in S and c not in seen: seen.add(c); q.append(c)
    return len(seen) == len(S)
def place(S, fx, fy, dx, dy):
    return {((dx-i) if fx else i+dx, (dy-j) if fy else j+dy) for i, j in S}
def fit_group(P, w, n):
    """own search: placements of the pieces P, one each, filling w x n exactly"""
    full = {(i,j) for i in range(w) for j in range(n)}
    opts = []
    for S in P:
        W = max(i for i,_ in S); H = max(j for _,j in S); o = []
        for fx in (0,1):
            for fy in (0,1):
                for dx in range(w-W):
                    for dy in {0, n-1-H}:
                        T = place(S, fx, fy, dx+(W if fx else 0), dy+(H if fy else 0))
                        o.append(T)
        opts.append(o)
    def rec(k, used, acc):
        if k == len(P): return acc if used == full else None
        for T in opts[k]:
            if not (T & used) and T <= full:
                r = rec(k+1, used | T, acc+[T])
                if r: return r
    return rec(0, set(), [])
def bars(S, a, b):
    """cut each column run of S into vertical bars: b of length 4, a of length 3"""
    runs = []
    for i in range(3):
        js = sorted(j for ii, j in S if ii == i)
        if js:
            assert js == list(range(js[0], js[-1]+1)); runs.append((i, js[0], len(js)))
    runs.sort(key=lambda r: r[2] % 4 == 0)      # the odd run first takes the 3-bars
    out4, out3 = [], []; need = a
    for i, s, L in runs:
        k = need if (L-3*need) >= 0 and (L-3*need) % 4 == 0 else 0
        need -= k
        for _ in range(k): out3.append((i, s)); s += 3; L -= 3
        if L % 4: return None
        for _ in range(L//4): out4.append((i, s)); s += 4
    return (out4, out3) if need == 0 and len(out4) == b and len(out3) == a else None
def check(n, full=False, tamper=None):
    a, b, G = params(n)
    if tamper: tamper(G)
    lab = [l for g in G for l in g]
    if len(lab) != n: return 'count'
    for k, x, y in lab:
        if (k == 'J' and not (0 <= 4*y < n-4*x)) or (k == 'T' and not (x > 0 and y > 0 and 4*(x+y) < n)): return 'bad label'
    PS = [[cells(k, 4*x, 4*y, n) for k, x, y in g] for g in G]
    flat = [S for g in PS for S in g]
    if any(len(S) != n or not connected(S) for S in flat): return 'area/connectivity'
    C = [canon(S, n) for S in flat]
    if None in C: return 'not a simple polygon'
    if len(set(C)) != n: return 'congruent pair'
    fits = [fit_group(g, 4 if len(g) == 4 else 3, n) for g in PS]
    if None in fits: return 'group does not fill'
    for S in flat:
        B = bars(S, a, b)
        if B is None: return 'bars'
        if full:   # literal check: enlarged piece = every cell covered exactly once by the n placed pieces
            target = {(j, n*i+r) for i, j in S for r in range(n)}
            seen = set(); tot = 0
            for (i, s), pcs in zip(B[0]+B[1], fits):
                for T in pcs:
                    U = {(X+s, Y+n*i) for X, Y in T}; tot += len(U); seen |= U
            if tot != n*n or seen != target: return 'enlarged piece'
        else:
            cov = [(i, s+r) for L, bb in ((4,B[0]),(3,B[1])) for i, s in bb for r in range(L)]
            if len(cov) != n or set(cov) != S: return 'bar cover'
    return 'ok'

# ---------- A
R3 = math.sqrt(3)
def poly(spec):       # interior angle, side, angle, side ...
    p = [(0.,0.)]; th = 0.
    for k in range(0, len(spec), 2):
        x, y = p[-1]; p.append((x+spec[k+1]*math.cos(th), y+spec[k+1]*math.sin(th)))
        th += math.pi-math.radians(spec[(k+2) % len(spec)])
    assert math.dist(p[0], p[-1]) < 1e-9, ('does not close', p[-1])
    return p[:-1]
def area(p): return abs(sum(p[k-1][0]*p[k][1]-p[k][0]*p[k-1][1] for k in range(len(p))))/2
def inside(q, p):
    r = False
    for k in range(len(p)):
        (x1,y1),(x2,y2) = p[k-1], p[k]
        if (y1 > q[1]) != (y2 > q[1]) and q[0] < (x2-x1)*(q[1]-y1)/(y2-y1)+x1: r = not r
    return r
key = lambda q: (round(q[0],5)+0., round(q[1],5)+0.)
def reflect(q, a, b):
    dx, dy = b[0]-a[0], b[1]-a[1]; t = ((q[0]-a[0])*dx+(q[1]-a[1])*dy)/(dx*dx+dy*dy)
    return (2*(a[0]+t*dx)-q[0], 2*(a[1]+t*dy)-q[1])
def grid(rad):
    t0 = ((0.,0.),(R3,0.),(R3,1.)); cen = lambda t: (sum(v[0] for v in t)/3, sum(v[1] for v in t)/3)
    seen = {key(cen(t0)): t0}; q = deque([t0])
    while q:
        t = q.popleft()
        for k in range(3):
            a, b = t[k], t[(k+1)%3]; u = tuple(reflect(v, a, b) for v in t); c = cen(u)
            if math.hypot(*c) < rad and key(c) not in seen: seen[key(c)] = u; q.append(u)
    return seen
def iso(t0, t):       # the isometry taking triangle t0 to t (vertices correspond), as a function
    (ax,ay),(bx,by),(cx,cy) = t0; (px,py),(qx,qy),(rx,ry) = t
    ux, uy, vx, vy = bx-ax, by-ay, cx-ax, cy-ay; D = ux*vy-uy*vx
    def f(z):
        s = ((z[0]-ax)*vy-(z[1]-ay)*vx)/D; w = (ux*(z[1]-ay)-uy*(z[0]-ax))/D
        return (px+s*(qx-px)+w*(rx-px), py+s*(qy-py)+w*(ry-py))
    return f
def trio(specs):
    g = grid(16); t0 = ((0.,0.),(R3,0.),(R3,1.)); P = []
    for sp in specs:
        p = [(R3*x, R3*y) for x, y in poly(sp)]      # poster's units times sqrt 3, so small triangle = 1, sqrt3, 2
        assert abs(area(p)-9*R3/2) < 1e-9, 'area'
        # move the polygon onto the grid: all isometries taking its first side to a grid position
        ok = None
        for rot in range(12):
            c, s = math.cos(rot*math.pi/6), math.sin(rot*math.pi/6)
            for v in {key(v) for t in g.values() for v in t if math.hypot(*v) < 4}:
                q = [(c*x-s*y+v[0], s*x+c*y+v[1]) for x, y in p]
                ins = [t for t in g.values() if inside((sum(z[0] for z in t)/3, sum(z[1] for z in t)/3), q)]
                if len(ins) == 9 and all(all(inside((.98*z[0]+.02*sum(w[0] for w in t)/3, .98*z[1]+.02*sum(w[1] for w in t)/3), q) for z in t) for t in ins):
                    ok = [(sum(z[0] for z in t)/3, sum(z[1] for z in t)/3) for t in ins]; break
            if ok: break
        assert ok, 'not on grid'
        P.append(ok)
    maps = [iso(t0, t) for t in g.values()]
    res = []
    for S in P:
        big = lambda z: (R3*(z[0]*math.cos(math.pi/6)-z[1]*.5), R3*(z[0]*.5+z[1]*math.cos(math.pi/6)))
        T = [t for t in g.values() if any(math.dist(z, (0,0)) < 99 and abs(z[0]-c[0]) < 3 for z in t for c in [t[0]])]
        # target = grid triangles whose centre pulled back by the enlargement lies in a triangle of S
        tri = {key(c): g[key(c)] for c in S}
        inv = lambda z: ((z[0]*math.cos(math.pi/6)+z[1]*.5)/R3, (-z[0]*.5+z[1]*math.cos(math.pi/6))/R3)
        tgt = {k for k, t in g.items() if any(inside(inv((sum(z[0] for z in t)/3, sum(z[1] for z in t)/3)), u) for u in tri.values())}
        assert len(tgt) == 27, len(tgt)
        pl = []
        for Q in P:
            s = set()
            for f in maps:
                im = frozenset(key(f(c)) for c in Q)
                if im <= tgt: s.add(im)
            pl.append(s)
        res.append(sum(1 for x in pl[0] for y in pl[1] if not x & y for z in pl[2] if not z & x and not z & y))
    return res
A = [30,R3,270,1,30,2*R3,30,4]; B = [30,2*R3,60,R3,90,3]; Cq = [30,2*R3,90,1,90,R3,150,2]
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'A':
        print('order 3: number of exact tilings of enlarged A,B,C =', trio([A,B,Cq]))
        print('control (B replaced by a second C):', trio([A,Cq,Cq]))
    if mode == 'full':
        for n in map(int, sys.argv[2:]): print(n, check(n, True), flush=True)
    if mode == 'range':
        lo, hi = map(int, sys.argv[2:]); bad = [(n, r) for n in range(lo, hi) if (r := check(n)) != 'ok']
        print(lo, hi, 'failures', bad[:12], len(bad), flush=True)
    if mode == 'ctrl':
        def dup(G): G[1] = list(G[0])
        def mis(G): k, x, y = G[0][0]; G[0][0] = (k, x, y+1)
        print('duplicate group:', check(345, False, dup)); print('one label shifted:', check(345, False, mis))
        def wid(G): G[0][0] = ('J', 40, 1)
        print('one label replaced:', check(345, False, wid))
        r = {n: check(n) for n in range(82, 345)}; ok = [n for n in r if r[n] == 'ok']
        print('same recipe below 345: works for', len(ok), 'of', len(r), 'orders; largest failure', max(n for n in r if r[n] != 'ok'), r[max(n for n in r if r[n] != 'ok')])
        S = cells('J', 48, 4, 345); M = place(S, 1, 0, 1, 0)
        print('mirror image recognised as congruent:', canon(S,345) == canon(M,345))
        print('square n=361, 90-degree turn recognised:', canon({(0,j) for j in range(19*2)},361) == canon({(0,j) for j in range(19*2)},361),
              canon({(i,j) for i in range(2) for j in range(19)},361) == canon({(0,j) for j in range(38)},361))
