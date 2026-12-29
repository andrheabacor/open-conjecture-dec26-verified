"""Independent audit script. Pieces are typed in from the published recipe; everything else is computed from the definition.
Order n: grid cell = 1 wide, h=1/sqrt(n) high. No tiling is taken from the Lean file except the rough recipe; placements are searched."""
import sys, itertools
from fractions import Fraction as F
from collections import Counter
# ---------- order 3, exact, coordinates (x,y) meaning x + y*w, w=e^{i pi/3}
def mul(p,q): a,b=p;x,y=q; return (a*x-b*y, a*y+b*x+b*y)
def conj(p): return (p[0]+p[1], -p[1])
def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def ccw(P): return P if sum(P[i-1][0]*P[i][1]-P[i-1][1]*P[i][0] for i in range(len(P)))>0 else P[::-1]
def area2(P): return abs(sum(P[i-1][0]*P[i][1]-P[i-1][1]*P[i][0] for i in range(len(P))))
def clip(P,Q):   # convex P by convex ccw Q
    for i in range(len(Q)):
        a,b=Q[i-1],Q[i]; R=[]
        for j in range(len(P)):
            p,q=P[j-1],P[j]; s,t=cr(a,b,p),cr(a,b,q)
            if (s<0)!=(t<0): 
                k=F(s)/(s-t); R.append((p[0]+k*(q[0]-p[0]),p[1]+k*(q[1]-p[1])))
            if t>=0: R.append(q)
        P=R
        if not P: return P
    return P
def ov(S,T): # doubled overlap area of two shapes given as convex parts
    return sum(area2(c) for a in S for b in T if (c:=clip(ccw(a),ccw(b))))
A=[[(0,0),(0,4),(1,1)],[(0,4),(2,0),(1,1)]]
B=[[(0,0),(0,3),(2,2)]]
C=[[(0,0),(0,2),(1,3),(2,2)]]
tri_=[A,B,C]
def order3(tr,D=1,verbose=1):
    U=[]; u=(1,0)
    for _ in range(6): U.append(u); u=mul(u,(0,1))
    ar=lambda S:sum(map(area2,S)); out=[]
    for S in tr:
        big=[[mul((1,1),p) for p in c] for c in S]   # |1+w|^2=3: enlarged sqrt3 times
        assert ar(big)==3*ar(S)
        pts=[p for c in big for p in c]; lo=[min(p[k] for p in pts) for k in(0,1)]; hi=[max(p[k] for p in pts) for k in(0,1)]
        pl=[]
        for T in tr:
            L=[];seen=set()
            for u in U:
                for r in (0,1):
                    O=[[mul(u,conj(p) if r else p) for p in c] for c in T]; q=[p for c in O for p in c]
                    a=[min(p[k] for p in q) for k in(0,1)]; b=[max(p[k] for p in q) for k in(0,1)]
                    for i in range(D*(lo[0]-a[0]),D*(hi[0]-b[0])+1):
                        for j in range(D*(lo[1]-a[1]),D*(hi[1]-b[1])+1):
                            t=(F(i,D),F(j,D)); M=[[(p[0]+t[0],p[1]+t[1]) for p in c] for c in O]
                            key=frozenset(p for c in M for p in c)
                            if key in seen: continue
                            if ov(M,big)==ar(M): seen.add(key); L.append(M)
            pl.append(L)
        n=0
        for a in pl[0]:
            for b in pl[1]:
                if ov(a,b): continue
                n+=sum(1 for c in pl[2] if not ov(a,c) and not ov(b,c) and ar(a)+ar(b)+ar(c)==ar(big))
        out.append(n)
    return out
def poly3(P): # squared sides + turn-dot, canonical up to isometry
    m=len(P); N=lambda d:d[0]**2+d[0]*d[1]+d[1]**2
    v=[(P[i][0]-P[i-1][0],P[i][1]-P[i-1][1]) for i in range(m)]
    s=[(N(v[i]), N((v[i][0]+v[(i+1)%m][0],v[i][1]+v[(i+1)%m][1])), cr((0,0),v[i],v[(i+1)%m])) for i in range(m)]
    return s
# ---------- large orders
def J(n,t,u): return frozenset([(0,j) for j in range(n-t)]+[(1,j) for j in range(u,u+t)])
def T3(n,t,u): return frozenset([(0,j) for j in range(t)]+[(1,j) for j in range(n-t-u)]+[(2,j) for j in range(u)])
def recipe(n):
    a=-n%4; b=(n-3*a)//4; G=[]
    for g in range(b):
        x,y,z=12+2*(g//8),1+g%8,13+2*(g//8)
        G.append([J(n,4*x,4*y),T3(n,4*x,4*y),T3(n,4*y,4*z),J(n,4*z,4*y)])
    for g in range(a):
        t,s=9+g,12; G.append([J(n,4*t,0),T3(n,4*t,4*s),J(n,4*s,4*t)])
    return G
def outline(S):
    E={}
    for (i,j) in S:
        for d,(p,q) in (((0,-1),((i,j),(i+1,j))),((1,0),((i+1,j),(i+1,j+1))),((0,1),((i+1,j+1),(i,j+1))),((-1,0),((i,j+1),(i,j)))):
            if (i+d[0],j+d[1]) not in S:
                if p in E: return None      # pinch
                E[p]=q
    s=min(E); P=[s]; q=E.pop(s)
    while q!=s: P.append(q); q=E.pop(q)
    if E: return None                        # not simply connected / not connected
    m=len(P); return [P[i] for i in range(m) if (P[i][0]-P[i-1][0],P[i][1]-P[i-1][1])!=(P[(i+1)%m][0]-P[i][0],P[(i+1)%m][1]-P[i][1])]
def canon(S,n): # invariant complete up to ANY isometry: cyclic word of (squared length, turn), both directions
    P=outline(S)
    if P is None: return None
    m=len(P); v=[(P[(i+1)%m][0]-P[i][0],P[(i+1)%m][1]-P[i][1]) for i in range(m)]
    L=[x*x*n+y*y for x,y in v]; t=[1 if v[i][0]*v[(i+1)%m][1]-v[i][1]*v[(i+1)%m][0]>0 else -1 for i in range(m)]
    w=[(L[i],t[i]) for i in range(m)]; r=[(L[-i%m],t[(-i-1)%m]) for i in range(m)]
    return min(tuple(z[i:]+z[:i]) for z in (w,r) for i in range(m))
def orient(S):
    mi=max(i for i,_ in S); mj=max(j for _,j in S)
    return [frozenset((mi-i if f else i, mj-j if g else j) for i,j in S) for f in (0,1) for g in (0,1)]
def fill(Q,ps): # search exact tiling of cell set Q by all of ps, each once; returns placements
    if not ps: return [] if not Q else None
    c=min(Q)
    for k,p in enumerate(ps):
        for O in set(orient(p)):
            m=min(O); M=frozenset((i+c[0]-m[0],j+c[1]-m[1]) for i,j in O)
            if M<=Q:
                r=fill(Q-M,ps[:k]+ps[k+1:])
                if r is not None: return [(p,M)]+r
    return None
def bars(S,lens): # cut S in vertical bars, using the multiset lens exactly
    cols={}
    for i,j in S: cols.setdefault(i,[]).append(j)
    cs=[(i,min(v),len(v)) for i,v in cols.items()]
    assert all(max(v)-min(v)+1==len(v) for v in cols.values())
    k4,k3=lens
    def go(c,a4,a3):
        if c==len(cs): return [] if a4==a3==0 else None
        for x in range(a3+1):
            r=cs[c][2]-3*x
            if r>=0 and r%4==0 and r//4<=a4:
                z=go(c+1,a4-r//4,a3-x)
                if z is not None: return [(x,r//4)]+z
    z=go(0,k4,k3)
    if z is None: return None
    out=[]
    for (i,lo,_),(x,y) in zip(cs,z):
        for l in [3]*x+[4]*y: out.append((i,lo,l)); lo+=l
    return out
def check(n,G=None,literal=False):
    G=G or recipe(n); P=[p for g in G for p in g]
    if len(P)!=n: return 'count'
    if any(len(p)!=n for p in P): return 'area'
    K=[canon(p,n) for p in P]
    if None in K: return 'not a simple polygon'
    if len(set(K))!=n: return 'congruent pair'
    H=[]
    for g in G:
        w=len(g); r=fill(frozenset((i,j) for i in range(w) for j in range(n)),g)
        if r is None: return 'group does not fill'
        H.append(r)
    k=Counter(len(g) for g in G); Bs=[bars(p,(k[4],k[3])) for p in P]
    if None in Bs: return 'bars'
    if literal:
        import numpy as np
        arr=[[(np.array([c[0] for c in M]),np.array([c[1] for c in M])) for _,M in h] for h in H]
        for p,b in zip(P,Bs):
            mj=max(j for _,j in p)+1; Q=np.zeros((mj,3*n),np.int16); W=np.zeros_like(Q)
            for i,j in p: W[j,i*n:i*n+n]=1       # enlarged cell (i,j): column j, rows i*n..i*n+n-1 after the turn
            pool={3:[h for h in arr if len(h)==3],4:[h for h in arr if len(h)==4]}
            for i,j,l in b:
                for X,Y in pool[l].pop(): np.add.at(Q,(X+j,Y+i*n),1)
            if any(pool.values()) or not (Q==W).all(): return 'literal cover'
    return 'ok'
if __name__=='__main__':
    m=sys.argv[1]
    if m=='three':
        print('order3 lattice translations',order3(tri_,1)); 
        print('order3 half-lattice',order3(tri_,2)); 
        print('neg (B replaced by C)',order3([A,C,C],1)); 
        print('invariants',[sorted(poly3(p)) for p in ([(0,0),(0,4),(2,0),(1,1)],B[0],C[0])])
    if m=='ctrl':
        n=347; G=recipe(n)
        X=[list(g) for g in G]; X[0]=G[1]; print('dup group ->',check(n,X))
        X=[list(g) for g in G]; X[0][0]=J(n,48,8); print('shifted label ->',check(n,X))
        X=[list(g) for g in G]; X[0][0]=J(n,47,4); print('bad bar length ->',check(n,X))
        p=recipe(9*41)[0][0]; print('mirror same',{canon(o,369) for o in orient(p)}=={canon(p,369)})
        q=frozenset((i,j) for i in range(2) for j in range(3)); r=frozenset((i,j) for i in range(1) for j in range(6))
        print('n=36: 1x6 bar cells vs turned 6x1/6: ',canon(frozenset((0,j) for j in range(12)),36)==canon(frozenset((i,j) for i in range(2) for j in range(6)),36), canon(q,36)==canon(r,36))
        bad=[k for k in range(286,345) if check(k)!='ok']; print('fails in 286..344:',bad)
    if m=='range':
        a,b=map(int,sys.argv[2:]); bad=[(k,r) for k in range(a,b) if (r:=check(k))!='ok']; print(a,b,'failures',bad)
    if m=='lit':
        for k in map(int,sys.argv[2:]): print(k,check(k,literal=True),flush=True)
