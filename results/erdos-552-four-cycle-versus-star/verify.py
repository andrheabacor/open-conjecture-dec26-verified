#!/usr/bin/env python3
"""Checks of the lower bounds from the definitions, standard library only.
Usage: python verify.py [path to PmE2Fix2.lean] [s ...]   (s odd primes, q = s*s)
F_q is written as F_s[r], r*r = g, with g a nonsquare. A graph on N vertices with no four-cycle and
minimum degree >= N-n shows R(C4,K_{1,n}) > N."""
import re, random, sys
from itertools import combinations

def plane(s):
    g = next(a for a in range(2, s) if all(b*b % s != a for b in range(s)))
    q = s*s
    mul = [[((a//s)*(b//s) + g*(a%s)*(b%s)) % s*s + ((a//s)*(b%s) + (a%s)*(b//s)) % s for b in range(q)] for a in range(q)]
    sub = [[(a//s - b//s) % s*s + (a%s - b%s) % s for b in range(q)] for a in range(q)]   # a = a0*s + a1 means a0 + a1*r
    one = s; inv = [0]*q
    for a in range(1, q): inv[a] = next(b for b in range(q) if mul[a][b] == one)
    pts = [(x, y, one) for x in range(q) for y in range(q)] + [(one, y, 0) for y in range(q)] + [(0, one, 0)]
    idx = {p: i for i, p in enumerate(pts)}
    def polar(p):                       # all normalised (x,y,z) with X x - Y z - Z y = 0
        X, Y, Z = p; out = []
        if Z:
            out = [idx[x, mul[sub[mul[X][x]][Y]][inv[Z]], one] for x in range(q)] + [idx[one, mul[X][inv[Z]], 0]]
        elif X:
            x = mul[Y][inv[X]]; out = [idx[x, y, one] for y in range(q)] + [idx[0, one, 0]]
        else:
            out = [idx[one, y, 0] for y in range(q)] + [idx[0, one, 0]]
        return out
    return q, g, mul, sub, inv, one, pts, idx, [polar(p) for p in pts]

def min_degree(adj, D):
    return min(sum(1 for w in adj[v] if w != v and w not in D) for v in range(len(adj)) if v not in D)

def family(s, rnd):
    q, g, mul, sub, inv, one, pts, idx, adj = plane(s)
    assert all(len(set(a)) == q+1 for a in adj) and all(v in adj[w] for v in range(len(adj)) for w in adj[v][:3])
    if q <= 49:                         # no two points have two common neighbours in the whole plane
        seen = set()
        for a in adj:
            for u, v in combinations(sorted(a), 2):
                assert (u, v) not in seen; seen.add((u, v))
    G = g*s; two = 2 % s*s; h = mul[G][inv[two]]; sq = {mul[a][a] for a in range(1, q)}
    small = [a for a in range(q) if a % s == 0]
    P = {i for i, p in enumerate(pts) if all(c in small for c in p)}
    L = [idx[x, h, one] for x in range(q)]
    W = [idx[x, h, one] for x in range(q) if sub[mul[x][x]][G] not in sq]
    pole = idx[0, sub[0][h], one]
    assert len(P) == q+s+1 and len(W) == (q+3)//2 and not P & set(W) and pole in P and set(L) < set(adj[pole])
    for v in range(len(adj)):           # the four steps of the written proof, step by step
        if v in P: continue
        assert sum(w in P for w in adj[v]) <= 1
        if v in adj[v] and v not in W: assert not any(w in W for w in adj[v])
        if v not in W: assert sum(w in W for w in adj[v]) <= 1
    inf = set(adj[idx[0, one, 0]])
    V = [idx[0, y, one] for y in range(q) if sub[0][mul[two][y]] not in sq]
    top = s + (q+1)//2; ts = range(top+1) if q <= 49 else [0, 2, (q-1)//2, s-1, (q+7)//2, top-1, top]
    for t in ts:
        if t >= s-1:
            D = P | set(rnd.sample(W, t+1-s)); assert len(pts)-len(D) == q*q-t-1 and min_degree(adj, D) >= q-1, (q, t)
        if 2*t+1 <= q:
            D = inf | set(rnd.sample(V, t+1)); assert len(pts)-len(D) == q*q-t-1 and min_degree(adj, D) >= q-1, (q, t)
    D = P | set(W); rest = [v for v in L if v not in D]
    if q > 49: rest = rnd.sample(rest, 10)
    rej = sum(min_degree(adj, D | {v}) < q-1 for v in rest)
    print(f'q={q}: passed for {len(ts)} values of t up to {top}, so R({q*q-q-top}) >= {q*q-top}. '
          f'Controls: one further point of the line rejected {rej}/{len(rest)}; claim of minimum degree q rejected {min_degree(adj, D) < q}', flush=True)

def good(rows, n):
    N = len(rows)
    return (all(not r >> N and not r >> i & 1 for i, r in enumerate(rows))
        and all((rows[i] >> j & 1) == (rows[j] >> i & 1) and bin(rows[i] & rows[j]).count('1') <= 1 for i in range(N) for j in range(i))
        and min(bin(r).count('1') for r in rows) >= N-n)

def witness(path, rnd):
    text = open(path, encoding='utf8').read(); text = text[text.index('def rows : List'):]
    rows = [int(x, 16) for x in re.findall(r'0x([0-9a-f]+)', text[:text.index(']')])]
    assert len(rows) == 213
    rej = 0
    for _ in range(100):
        i, j = rnd.sample(range(213), 2); r = list(rows); r[i] ^= 1 << j; r[j] ^= 1 << i; rej += not good(r, 199)
    print('213 vertices, edges', sum(bin(r).count('1') for r in rows)//2, '| shows R(199) >= 214:', good(rows, 199),
          '| same graph for n=198 rejected:', not good(rows, 198), '| random edge changes rejected', rej, '/ 100', flush=True)

if __name__ == '__main__':
    rnd = random.Random(29); args = sys.argv[1:]
    if args and args[0].endswith('.lean'): witness(args.pop(0), rnd)
    for s in map(int, args or ['3', '5', '7']): family(s, rnd)
