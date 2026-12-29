# Audit check for PmD5, written from the definitions. Vertex sets are enumerated directly (all 2^n subsets), any degrees.
import random,sys,time
from itertools import combinations
from collections import Counter
import numpy as np
random.seed(20261229); T0=time.time(); LIM=float(sys.argv[1])
def scan(n,E):
    """over ALL vertex subsets: is every proper cut >=3 ; list of (mask, inner edges) with cut exactly 3 and size>=2"""
    M=np.arange(1<<n,dtype=np.int32); cut=np.zeros(1<<n,np.int16); ins=cut.copy(); sz=cut.copy()
    for v in range(n): sz+=((M>>v)&1).astype(np.int16)
    for a,b in E:
        x=(M>>a)&1; y=(M>>b)&1; cut+=(x^y).astype(np.int16); ins+=(x&y).astype(np.int16)
    ok=bool((cut[1:-1]>=3).all()); idx=np.nonzero((cut==3)&(sz>=2))[0]
    return ok,[(int(i),int(ins[i]),int(sz[i])) for i in idx]
def packing(L):
    best=0; L=sorted(L,key=lambda x:bin(x).count('1'))
    def go(i,used,k):
        nonlocal best
        best=max(best,k)
        if best>=6: return
        for j in range(i,len(L)):
            if not L[j]&used: go(j+1,used|L[j],k+1)
    go(0,0,0); return best
def isconn(S):
    S=list(S); seen=set(S[0]); rest=S[1:]
    while rest:
        k=[e for e in rest if not(e[0] in seen or e[1] in seen)]
        if len(k)==len(rest): return False
        for e in rest:
            if e not in k: seen.update(e)
        rest=k
    return True
def valid(E,P,s=5):
    flat=[tuple(e) for p in P for e in p]
    return sorted(flat)==sorted(map(tuple,E)) and len(set(flat))==len(flat) and all(isconn(p) and 1<=len(p)<=s for p in P) and all(len(p)==s for p in P[:-1])
class Out(Exception): pass
def solve(E,s=5,limit=None):
    """exact search on edge bitmasks; None = no partition; raises Out at the node limit"""
    m=len(E); r=m%s; nb=[0]*m
    for i,j in combinations(range(m),2):
        if set(E[i])&set(E[j]): nb[i]|=1<<j; nb[j]|=1<<i
    def grow(st,av,size):
        lev={1<<st}
        for _ in range(size-1):
            nx=set()
            for c in lev:
                f=0;x=c
                while x: l=x&-x; f|=nb[l.bit_length()-1]; x^=l
                f&=av&~c
                while f: l=f&-f; nx.add(c|l); f^=l
            lev=nx
        return list(lev)
    dead=set(); cnt=0
    def rec(av,sm):   # sm: the small part still has to be placed
        nonlocal cnt
        if not av: return []
        if (av,sm) in dead: return None
        cnt+=1
        if limit and cnt>limit: raise Out
        # component sizes must be 0 mod s, except one that is r mod s
        x=av; odd=0
        while x:
            c=x&-x; fr=c
            while fr:
                l=fr&-fr; fr^=l; new=nb[l.bit_length()-1]&av&~c; c|=new; fr|=new
            q=bin(c).count('1')%s
            if q:
                odd+=1
                if q!=r: dead.add((av,sm)); return None
            x&=~c
        if odd>(1 if sm else 0): dead.add((av,sm)); return None
        b=None;x=av
        while x:
            l=x&-x; i=l.bit_length()-1; d=bin(nb[i]&av).count('1')
            if b is None or d<b[0]: b=(d,i)
            x^=l
        o=[(c,sm) for c in grow(b[1],av,s)]; random.shuffle(o)
        if sm: o+=[(c,False) for c in grow(b[1],av,r)]
        for c,t in o:
            q=rec(av&~c,t)
            if q is not None: return [c]+q
        dead.add((av,sm)); return None
    p=rec((1<<m)-1,r>0)
    if p is None: return None
    p.sort(key=lambda c:-bin(c).count('1'))
    return [[E[i] for i in range(m) if c>>i&1] for c in p]
def fast(E):
    for t in range(60):
        F=E[:]; random.shuffle(F)
        try: return solve(F,limit=400 if t<59 else 200000)
        except Out: pass
    raise Out
def brute(E,s=5):
    """second solver: forward reachability over unions of parts"""
    m=len(E); r=m%s; G=[sum(1<<i for i in c) for c in combinations(range(m),s) if isconn([E[i] for i in c])]
    R={0} if r==0 else {sum(1<<i for i in c) for c in combinations(range(m),r) if isconn([E[i] for i in c])}
    S=R
    for _ in range(m//s): S={a|g for a in S for g in G if not a&g}
    return bool(S)
def norm(E): return [tuple(sorted(e)) for e in E]
def rnd(n,extra):
    while 1:
        deg=[0]*n;E=set()
        L=list(combinations(range(n),2)); random.shuffle(L)
        for a,b in L:
            if deg[a]<3 or deg[b]<3:
                if deg[a]<5 and deg[b]<5: E.add((a,b));deg[a]+=1;deg[b]+=1
        for e in L[:extra]: E.add(e)
        if min(deg)>=3: return n,sorted(E)
def glue(g,h):
    """3-sum: delete a degree-3 vertex from each and join the three neighbours by a random matching"""
    (n,E),(m,F)=g,h
    dv=[v for v in range(n) if sum(v in e for e in E)==3]; dw=[v for v in range(m) if sum(v in e for e in F)==3]
    if not dv or not dw: return None
    v,w=random.choice(dv),random.choice(dw)
    A=[a+b-v for a,b in E if v in (a,b)]; B=[a+b-w+n for a,b in F if w in (a,b)]; random.shuffle(B)
    X=[e for e in E if v not in e]+[(a+n,b+n) for a,b in F if w not in (a,b)]+list(zip(A,B))
    lab={x:i for i,x in enumerate(sorted({y for e in X for y in e}))}
    return len(lab),norm([(lab[a],lab[b]) for a,b in X])
K4=(4,list(combinations(range(4),2)))
CU=(8,[(i,i^(1<<k)) for i in range(8) for k in range(3) if i<i^(1<<k)])
W5=(6,norm([(0,i) for i in range(1,6)]+[(i,i%5+1) for i in range(1,6)]))
K33=(6,[(a,b) for a in range(3) for b in range(3,6)])
# --- controls
assert not isconn([(0,1),(2,3)]) and isconn([(0,1),(2,3),(1,2)])
assert solve([(0,1),(2,3)],2) is None
sp=[(0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(0,7),(7,8),(8,9),(9,10)]
assert solve(sp) is None and not brute(sp); assert not scan(11,sp)[0]
assert not valid(K4[1],[K4[1][:5]]) and valid(K4[1],[K4[1][:5],K4[1][5:]]) and not valid(K4[1],[K4[1][:4],K4[1][4:]])
y=no=0
for _ in range(250):
    n=random.randint(8,13); E=[(random.randrange(max(0,i-4),i),i) for i in range(1,n)]
    E=sorted(set(E+random.sample(list(combinations(range(n),2)),random.randint(0,2))))
    if len(E)>14: continue
    a=solve(E); b=brute(E); assert (a is not None)==b
    if a: assert valid(E,a); y+=1
    else: no+=1
print('controls: spider and 2 disjoint edges none; two solvers agree, with partition',y,'without',no); assert no>5
ok,S=scan(4,K4[1]); assert ok and all(s==3 for _,_,s in S) and len(S)==4   # sides "all but one vertex"
ok,S=scan(4,[(0,1),(1,2),(2,3),(0,3)]); assert not ok
# --- author's claim: cube with four vertices replaced by triangles is in the class with 4 disjoint hard sets, and has nontrivial 3-cuts
def tri(g,v):
    n,E=g; i=0; X=[]
    ids=[v,n,n+1]
    for a,b in E:
        if a==v: a=ids[i]; i+=1
        elif b==v: b=ids[i]; i+=1
        X.append((a,b))
    assert i==3
    return n+2,norm(X+[(v,n),(v,n+1),(n,n+1)])
res=set()
for vs in combinations(range(8),4):
    g=CU
    for v in vs: g=tri(g,v)
    ok,S=scan(*g); assert ok
    res.add((g[0],packing([m for m,i,s in S if i%5 in (1,2,3)]),any(2<=s<=g[0]-2 for _,_,s in S))); P=fast(g[1]); assert valid(g[1],P)
print('cube with any 4 vertices replaced by triangles (n, disjoint hard sets, has nontrivial cut):',res)
# --- main random test
C=Counter(); deg=Counter(); seen=set(); bad=[]
while time.time()-T0<LIM:
    pool=[K4,K33,W5,CU]+[rnd(random.randint(5,9),random.randint(0,3)) for _ in range(3)]
    g=random.choice(pool)
    for _ in range(random.randint(0,6)):
        h=glue(g,random.choice(pool+[K4,K4,K4]))
        if h and h[0]<=17 and len(h[1])<=34: g=h
    n,E=g
    key=(n,tuple(sorted(E)))
    if key in seen: continue
    seen.add(key)
    assert len(set(E))==len(E) and all(a!=b for a,b in E)
    ok,S=scan(n,E)
    if not ok: C['not 3-edge-connected']+=1; continue
    hard=packing([m for m,i,s in S if i%5 in (1,2,3)]); nt=[(m,i,s) for m,i,s in S if s<=n-2]
    easy=all(i%5 in (0,4) for _,i,_ in nt)
    if easy: assert hard<5      # theorem 2 is a special case of theorem 1
    D=[sum(v in e for e in E) for v in range(n)]; cubic=set(D)=={3}
    if cubic: assert easy==all(s%10 in (1,7) for _,_,s in nt)   # theorem 4 = theorem 2 for cubic graphs
    try: P=fast(E)
    except Out: C['undecided',hard]+=1; continue
    if P is None: bad.append((n,E,hard)); print('NO PARTITION',n,E,'hard',hard)
    else: assert valid(E,P)
    C['in class' if hard<5 else 'outside','disjoint hard',hard,'cubic' if cubic else 'non-cubic','found' if P else 'NONE']+=1
    if easy and nt: C['theorem 2 with nontrivial 3-cuts','cubic' if cubic else 'non-cubic']+=1
for k in sorted(C,key=str): print(k,C[k])
print('distinct labelled graphs',len(seen),'violations in class',sum(h<5 for *_,h in bad))
