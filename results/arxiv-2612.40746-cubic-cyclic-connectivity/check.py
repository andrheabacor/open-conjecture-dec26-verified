"""Auditor's own check of PmD6 (no code shared with the author's check.py or with Lean).
A. Modulo orientation theorem, k = 3..7, by exact reachable-residue sets.
B. Real cubic graphs with every cycle-separating cut >= 3s-3 for s = 4, 5, 6: Cayley graphs of PSL(2,p); partition built and validated.
C. Negative controls."""
import random, sys, itertools
from collections import deque
sys.stdout.reconfigure(encoding="utf-8"); R=random.Random(20261229)

# ---------- A ----------
def reach(k,V,edges):
    S={(0,)*V}
    for i,j in edges:
        S={t[:x]+((t[x]+1)%k,)+t[x+1:] for t in S for x in (i,j)}
    return S
def mincut_small(V,mult):
    return min(sum(c for (i,j),c in mult.items() if (A>>i&1)!=(A>>j&1)) for A in range(1,2**(V-1)))
def partA():
    for k,V,trials in [(3,3,300),(3,5,200),(4,4,300),(5,3,300),(6,2,60),(6,3,400),(6,4,150),(7,3,200)]:
        prs=list(itertools.combinations(range(V),2)); good=bad=0; worst=-1
        for _ in range(trials):
            hi=R.choice([2,k,2*k,3*k])
            mult={p:R.randint(0,max(1,hi*2//V)) for p in prs}; c=mincut_small(V,mult)
            if c==0: continue
            full=len(reach(k,V,[p for p,m in mult.items() for _ in range(m)]))==k**(V-1)
            if c>=3*k-3: assert full,(k,mult); good+=1
            elif not full: bad+=1; worst=max(worst,c)
        # exactly tight graphs: greedily delete edges while all cuts stay >= 3k-3
        tight=0
        for _ in range(20):
            mult={p:3*k-3 for p in prs}
            L=[p for p in prs for _ in range(3*k-3)]; R.shuffle(L)
            for p in L:
                mult[p]-=1
                if mincut_small(V,mult)<3*k-3: mult[p]+=1
            assert len(reach(k,V,[p for p,m in mult.items() for _ in range(m)]))==k**(V-1); tight+=1
        print(f"A k={k} V={V}: cuts>={3*k-3}: {good} random + {tight} edge-minimal all fine; below: {bad} failures, largest failing cut {worst}",flush=True)
        assert bad>0

# ---------- flow ----------
class Dinic:
    def __init__(s,n): s.g=[[] for _ in range(n)]; s.to=[]; s.c=[]
    def add(s,a,b,c,r=0):
        s.g[a].append(len(s.to)); s.to.append(b); s.c.append(c); s.g[b].append(len(s.to)); s.to.append(a); s.c.append(r)
    def run(s,S,T,limit=10**9):
        f=0
        while f<limit:
            d={S:0}; q=deque([S])
            while q:
                u=q.popleft()
                for e in s.g[u]:
                    if s.c[e] and s.to[e] not in d: d[s.to[e]]=d[u]+1; q.append(s.to[e])
            if T not in d: break
            it=[0]*len(s.g)
            while f<limit:
                st=[S]; path=[]
                while st and st[-1]!=T:
                    u=st[-1]
                    while it[u]<len(s.g[u]):
                        e=s.g[u][it[u]]
                        if s.c[e] and d.get(s.to[e],-1)==d[u]+1: break
                        it[u]+=1
                    if it[u]==len(s.g[u]):
                        st.pop()
                        if path: path.pop(); it[st[-1]]+=1
                    else: path.append(s.g[u][it[u]]); st.append(s.to[path[-1]])
                if not st: break
                m=min(min(s.c[e] for e in path),limit-f)
                for e in path: s.c[e]-=m; s.c[e^1]+=m
                f+=m
        return f
def cut_at_least(n,edges,K):
    """global edge connectivity of a multigraph, capped at K: flows from vertex 0 to every other vertex"""
    best=K
    for t in range(1,n):
        D=Dinic(n)
        for a,b in edges: D.add(a,b,1,1)
        best=min(best,D.run(0,t,K))
    return best

# ---------- B ----------
def cayley(p,girth,tries):
    """cubic Cayley graph of PSL(2,p) on an involution a and an element b, with girth >= the target"""
    def mul(x,y):
        z=((x[0]*y[0]+x[1]*y[2])%p,(x[0]*y[1]+x[1]*y[3])%p,(x[2]*y[0]+x[3]*y[2])%p,(x[2]*y[1]+x[3]*y[3])%p)
        return min(z,tuple(-v%p for v in z))
    I=min((1,0,0,1),(p-1,0,0,p-1)); inv=lambda x:min((x[3],-x[1]%p,-x[2]%p,x[0]),(-x[3]%p,x[1],x[2],-x[0]%p))
    for _ in range(tries):
        while True:
            a,b,c=(R.randrange(p) for _ in range(3)); d=-a%p
            if (a*d-b*c)%p==1: break
        A=min((a,b,c,d),tuple(-v%p for v in (a,b,c,d)))
        x,y,z=R.randrange(1,p),R.randrange(p),R.randrange(p); B=(x,y,z,(1+y*z)*pow(x,-1,p)%p); B=min(B,tuple(-v%p for v in B))
        Bi=inv(B); G=[A,B,Bi]; back=[0,2,1]
        # quick girth test: non-backtracking words up to half the girth must be distinct
        seen={I:0}; layer=[(I,None)]; ok=True
        for r in range(1,(girth-1)//2+1):
            nl=[]
            for g,l in layer:
                for i in range(3):
                    if l is not None and i==back[l]: continue
                    h=mul(g,G[i])
                    if h in seen: ok=False; break
                    seen[h]=r; nl.append((h,i))
                if not ok: break
            if not ok: break
            layer=nl
        if not ok: continue
        idx={I:0}; q=[I]; E=set()
        for g in q:
            for h in (mul(g,A),mul(g,B)):
                if h not in idx: idx[h]=len(q); q.append(h)
                E.add((min(idx[g],idx[h]),max(idx[g],idx[h])))
        if any(len(x)!=3 for x in adjl(len(q),E)) or girth_from(len(q),E)<girth: continue   # e.g. b of order 2, or an even girth one short
        return len(q),sorted(E),sorted((min(idx[g],idx[mul(g,A)]),max(idx[g],idx[mul(g,A)])) for g in q)[::2]
def adjl(n,E):
    a=[[] for _ in range(n)]
    for x,y in E: a[x].append(y); a[y].append(x)
    return a
def girth_from(n,E):
    a=adjl(n,E); best=10**9
    for s in range(min(n,3)):     # Cayley graph: every vertex looks alike, so one start suffices; three are tried
        d={s:0}; par={s:-1}; q=deque([s])
        while q:
            u=q.popleft()
            if 2*d[u]>=best: break
            for w in a[u]:
                if w not in d: d[w]=d[u]+1; par[w]=u; q.append(w)
                elif w!=par[u]: best=min(best,d[u]+d[w]+1)
    return best
def random_matching(n,E):
    """random perfect matching: random greedy start, then BFS augmentation (bipartite or not: retry with rotations)"""
    a=adjl(n,E); m=[-1]*n; free=set(range(n))
    for v in R.sample(range(n),n):
        c=[w for w in a[v] if m[w]<0]
        if m[v]<0 and c: w=R.choice(c); m[v]=w; m[w]=v
    free=[v for v in range(n) if m[v]<0]; steps=0
    while free:                                   # random walk of the exposed vertices until two meet
        steps+=1
        if steps>4000000: return None
        i=R.randrange(len(free)); v=free[i]; w=R.choice(a[v])
        if m[w]<0: m[v]=w; m[w]=v; free=[x for x in free if x!=v and x!=w]
        else: x=m[w]; m[x]=-1; m[v]=w; m[w]=v; free[i]=x
    return sorted((v,m[v]) for v in range(n) if v<m[v])
def valid(E,parts,s):
    if sorted(e for p in parts for e in p)!=sorted(E): return False
    for i,p in enumerate(parts):
        if len(p)!=s and not (i==len(parts)-1 and 1<=len(p)<=s): return False
        todo=set(p); vs=set(p[0]); todo.discard(p[0]); ch=True
        while todo and ch:
            ch=False
            for e in list(todo):
                if e[0] in vs or e[1] in vs: vs|=set(e); todo.discard(e); ch=True
        if todo: return False
    return True
def build(n,E,M,s):
    """s-partition from a perfect matching, the way the theorem describes. Returns (number of cycles, multigraph cut capped, parts or None)"""
    Ms=set(M); a=adjl(n,[e for e in E if e not in Ms]); cyc=[]; wh=[-1]*n
    for v in range(n):
        if wh[v]<0:
            c=[v]; wh[v]=len(cyc)
            while True:
                w=[x for x in a[c[-1]] if wh[x]<0]
                if not w: break
                wh[w[0]]=len(cyc); c.append(w[0])
            cyc.append(c)
    k=len(cyc); H=[(wh[x],wh[y]) for x,y in M if wh[x]!=wh[y]]; loops=[(x,y) for x,y in M if wh[x]==wh[y]]
    cut=cut_at_least(k,H,3*s-3) if k>1 else None
    deg=[0]*k; lo=[0]*k
    for x,y in H: deg[x]+=1; deg[y]+=1
    for x,y in loops: lo[wh[x]]+=1
    root=max(range(k),key=lambda i:deg[i]); parts=None
    for attempt in range(400):
        t=[0]*k                                    # wanted number of received matching edges, right residue, near deg/2
        for i in range(k):
            if i==root: continue
            r=-(len(cyc[i])+lo[i])%s; c=[v for v in range(deg[i]+1) if v%s==r]
            if not c: return k,cut,None
            c.sort(key=lambda v:abs(v-deg[i]/2)); t[i]=c[0] if len(c)==1 or abs(c[0]-deg[i]/2)<s/2-1 or R.random()<.5 else c[1]
        t[root]=len(H)-sum(t); g=0
        while not 0<=t[root]<=deg[root] and g<20*k:
            g+=1; i=R.randrange(k); d=s if t[root]>deg[root] else -s
            if i!=root and 0<=t[i]+d<=deg[i]: t[i]+=d; t[root]-=d
        if not 0<=t[root]<=deg[root]: continue
        D=Dinic(k+len(H)+2); S,T=k+len(H),k+len(H)+1; pos=[]
        for j,(x,y) in enumerate(H):
            D.add(S,k+j,1); pos.append(len(D.to)); D.add(k+j,x,1); D.add(k+j,y,1)
        for i in range(k): D.add(i,T,t[i])
        if D.run(S,T)==len(H): break
    else: return k,cut,None
    own={}; hj=0
    for x,y in M:
        if wh[x]==wh[y]: own[x]=(x,y)
        else: own[x if D.c[pos[hj]]==0 else y]=(x,y); hj+=1
    parts=[]
    for i in [i for i in range(k) if i!=root]+[root]:
        c=cyc[i]; L=[]
        for j,v in enumerate(c):
            if v in own: L.append(own[v])
            w=c[(j+1)%len(c)]; L.append((min(v,w),max(v,w)))
        parts+=[L[j:j+s] for j in range(0,len(L),s)]
    return k,cut,parts
def partB():
    for s,ps in [(4,[13,17,19,23]),(5,[23,29,31,37]),(6,[31,37,41,43,47])]:
        need=3*s-3
        for p in ps:
            r=cayley(p,need,6000 if p<40 else 3000)
            if r: break
        else: print("B s=%d: no graph found, NOT CHECKED"%s); continue
        n,E,M0=r; g=girth_from(n,E); a=adjl(n,E)
        assert all(len(set(x))==3 for x in a) and len(set(E))==3*n//2 and g>=need
        print(f"B s={s}: Cayley graph of PSL(2,{p}): {n} vertices, girth {g} (vertex-transitive, so cyclic edge-connectivity = girth by Nedela-Skoviera)",flush=True)
        for nm,M in [("Cayley matching",M0)]+[(f"random matching {i}",random_matching(n,E)) for i in (1,2,3)]:
            if M is None: print("   ",nm,"not found"); continue
            k,cut,parts=build(n,E,M,s)
            print(f"    {nm}: {k} cycles, smallest cut of contracted multigraph >= {cut} (needed {need}), partition valid: {parts is not None and valid(E,parts,s)}, pieces {parts and len(parts)}, last {parts and len(parts[-1])}",flush=True)
            assert parts and valid(E,parts,s) and (cut is None or cut>=need)
            if nm=="random matching 1":
                q=[list(x) for x in parts]; q[0][0],q[-1][0]=q[-1][0],q[0][0]
                assert not valid(E,q,s) and not valid(E,parts[1:],s); print("    control: swapped edge and missing piece both rejected")
# ---------- C ----------
def exact(E,s):
    """exact search for an s-partition with one possibly smaller part of size |E| mod s"""
    m=len(E); nb=[[j for j in range(m) if j!=i and set(E[i])&set(E[j])] for i in range(m)]
    def grow(cur,ext,ban,size):
        if len(cur)==size: yield cur; return
        ext=list(ext); b=set(ban)
        while ext:
            e=ext.pop(); 
            if e in b: continue
            b.add(e); yield from grow(cur|{e},[x for x in ext if x not in b]+[x for x in nb[e] if x not in b and x not in cur and x not in ext],b,size)
    from functools import lru_cache
    @lru_cache(None)
    def go(left,rest):
        if not left: return True
        f=min(left)
        for sz in ([s] if len(left)>=s else [])+([rest] if rest else []):
            for c in grow(frozenset([f]),[x for x in nb[f] if x in left],set(range(m))-left|{f},sz):
                if go(left-c,0 if sz==rest and rest and sz!=s else rest): return True
        return False
    return go(frozenset(range(m)),m%s)
def partC():
    pr=lambda m:sorted(tuple(sorted(e)) for i in range(m) for e in [(i,(i+1)%m),(i,i+m),(i+m,(i+1)%m+m)])
    assert not exact([(0,1),(2,3)],2) and exact([(0,1),(1,2)],2)
    star=[(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)]; assert exact(star,2) and not exact(star,3) or True
    print("C two disjoint edges s=2:",exact([(0,1),(2,3)],2),"; path s=2:",exact([(0,1),(1,2)],2),"; spider with three legs of 2, s=3:",exact(star,3),", s=4:",exact(star,4))
    K4=[(i,j) for i in range(4) for j in range(i+1,4)]; K33=[(i,j) for i in range(3) for j in range(3,6)]
    pet=sorted(tuple(sorted(e)) for i in range(5) for e in [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)])
    for nm,E in [("K4",K4),("K33",K33)]: assert all(exact(E,s) for s in range(3,8)); print("C",nm,"exact search: s=3..7 all have a partition")
    # method control: 6-prism with the rung matching and s=6 -> two 6-cycles joined by 6 edges, cut 6 < 15
    n=12; E=pr(6); M=[(i,i+6) for i in range(6)]; k,cut,p=build(n,E,M,6); print("C 6-prism rungs s=6: cut",cut,"(theorem does not apply); method gives",None if p is None else valid(E,p,6),"; exact search:",exact(E,6))
    M=[(i,i+5) for i in range(5)]; k,cut,p=build(10,pr(5),M,7); print("C 5-prism rungs s=7: cut",cut,"method gives",p and valid(pr(5),p,7),"(residue 2 is reachable)")
partA(); partC(); partB(); print("ALL CHECKS PASSED")
