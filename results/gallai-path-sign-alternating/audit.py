# Auditor's own check, written from the Lean statements only (standard library). No code from the author's check.py.
# A graph is an adjacency dict on 0..n-1. "Alternating" is tested literally on (side c, position f, symmetric sign s).
import random, itertools, sys
from functools import lru_cache
R=random.Random(20261229)
def is_alt(adj,c,f,s):
    for v,N in adj.items():
        for a in N:
            if c[a]==c[v]: return False
        for a in N:
            for b in N:
                if a!=b and f[a]==f[b]: return False
                if f[a]<f[b] and not any(f[a]<f[w]<f[b] for w in N) and s[frozenset((v,a))]==s[frozenset((v,b))]: return False
    return True
def is_oddgap(adj,c,f):
    return is_alt(adj,c,f,{frozenset((u,v)):(f[u]+f[v])%2 for u in adj for v in adj[u]})  # (checked separately below)
def oddgap_literal(adj,c,f):
    for v,N in adj.items():
        L=sorted(f[a] for a in N)
        if any(c[a]==c[v] for a in N) or len(set(L))<len(L) or any((y-x)%2==0 for x,y in zip(L,L[1:])): return False
    return True
# My own construction: at each vertex pair each in-edge with the NEXT edge (an out-edge); follow the pairing.
def decompose(adj,c,f,s):
    best=None
    for flip in (0,1):
        out=lambda u,v:(bool(c[u])==bool(s[frozenset((u,v))]))!=bool(flip)
        succ={};start=[]
        for v,N in adj.items():
            L=sorted(N,key=lambda a:f[a])
            for i,a in enumerate(L):
                if out(v,a):
                    if i==0: start.append((v,a))
                    else: succ[(L[i-1],v)]=(v,a)
        P=[]
        for e in start:
            p=list(e)
            while e in succ: e=succ[e]; p.append(e[1])
            P.append(p)
        if best is None or len(P)<len(best): best=P
    return best
def check(adj,P,k):
    E={frozenset((u,v)) for u in adj for v in adj[u]}
    seen=[frozenset(e) for p in P for e in zip(p,p[1:])]
    return len(P)<=k and all(len(p)>1 and len(set(p))==len(p) for p in P) and len(seen)==len(set(seen)) and set(seen)==E
def mk(n,E):
    a={v:set() for v in range(n)}
    for u,v in E: a[u].add(v); a[v].add(u)
    return a
# exact path number for tiny graphs, by brute force pairing of edges at vertices
def pathnum(adj):
    E=[(u,v) for u in adj for v in adj[u] if u<v]; best=[len(E)]
    def rec(i,paths):
        # paths: list of vertex tuples; add edges one at a time as new path, extension or join
        if i==len(E): best[0]=min(best[0],len(paths)); return
        u,v=E[i]
        rec(i+1,paths+[(u,v)])
        for x,y in ((u,v),(v,u)):
            for j,p in enumerate(paths):
                for q in {p,p[::-1]}:
                    if q[-1]==x and y not in q: rec(i+1,paths[:j]+paths[j+1:]+[q+(y,)])
        for j,p in enumerate(paths):
            for l,q in enumerate(paths):
                if j!=l:
                    for a in {p,p[::-1]}:
                        for b in {q,q[::-1]}:
                            if a[-1]==u and b[0]==v and not set(a)&set(b): rec(i+1,[r for m,r in enumerate(paths) if m not in(j,l)]+[a+b])
    rec(0,[]); return best[0]
def die(*a): print('FAIL',*a); sys.exit(1)
# A. random sign-alternating graphs of larger size (random cells, keep if alternation holds)
def rand_alt(a,b,p):
    rl=[0]*a; cl=[0]*b; E=[];S={}
    for i in range(a):
        for j in range(b):
            opts=[x for x in (1,-1) if x!=rl[i] and x!=cl[j]]
            if opts and R.random()<p:
                x=R.choice(opts); rl[i]=cl[j]=x; E.append((i,a+j)); S[frozenset((i,a+j))]=x>0
    return mk(a+b,E),[v<a for v in range(a+b)],[v if v<a else v-a for v in range(a+b)],S
N=0;big=0
for _ in range(6000):
    a,b=R.randint(1,14),R.randint(1,14); g=rand_alt(a,b,R.choice((.3,.6,.9,1)))
    if not is_alt(*g): die('def')
    P=decompose(*g)
    if not check(g[0],P,(a+b)//2): die('A',g)
    N+=1; big=max(big,len(g[3]))
print('A random sign-alternating graphs, up to 14+14:',N,'pass; max edges',big)
# negative control: swap one sign
bad=0
for _ in range(2000):
    g=rand_alt(6,6,.8); e=R.choice(list(g[3])); s=dict(g[3]); s[e]=not s[e]
    if is_alt(g[0],g[1],g[2],s): continue
    bad+=1
print('  control: one flipped sign rejected by the definition in',bad,'of 2000 (a flip can be harmless if the edge is alone in row and column)')
# B. abstract-class tests that do NOT use the author's labelling: search all labellings of small graphs
def cls(adj,n):  # returns (signalt, oddgap, biconvex) by exhaustive search over orders / bounded positions, connected bipartite
    col={0:0};st=[0]
    while st:
        v=st.pop()
        for w in adj[v]:
            if w not in col: col[w]=1-col[v]; st.append(w)
    A=[v for v in range(n) if col[v]==0];B=[v for v in range(n) if col[v]==1]
    sa=bc=False
    for p in itertools.permutations(A):
        for q in itertools.permutations(B):
            f={v:i for i,v in enumerate(p)}; f.update({v:i for i,v in enumerate(q)})
            # sign solvable: 2-colour the graph on edges with "consecutive" links
            con={}
            for v in range(n):
                L=sorted(adj[v],key=lambda x:f[x])
                for x,y in zip(L,L[1:]):
                    e,g=frozenset((v,x)),frozenset((v,y)); con.setdefault(e,[]).append(g); con.setdefault(g,[]).append(e)
            c={};ok=True
            for e in con:
                if e in c: continue
                c[e]=0;st=[e]
                while st and ok:
                    x=st.pop()
                    for y in con[x]:
                        if y not in c: c[y]=1-c[x]; st.append(y)
                        elif c[y]==c[x]: ok=False;break
            sa|=ok
            bc|=all(max(L)-min(L)==len(L)-1 for L in ([f[a] for a in adj[v]] for v in range(n)) if L)
        if sa and bc: break
    def side(X,Y,m):
        for t in itertools.product(range(m),repeat=len(X)):
            f=dict(zip(X,t))
            if all(len(set(L))==len(L) and all((y-x)%2 for x,y in zip(L,L[1:])) for L in (sorted(f[a] for a in adj[v]) for v in Y)): return True
        return False
    return sa, side(A,B,2*len(A)) and side(B,A,2*len(B)), bc
hexa=mk(6,[(i,(i+1)%6) for i in range(6)])
gear=mk(9,[(0,4),(4,1),(1,5),(5,2),(2,6),(6,3),(3,7),(7,0),(8,0),(8,1),(8,2),(8,3)])
spid=mk(7,[(0,1),(0,2),(0,3),(1,4),(2,5),(3,6)])
print('B (sign-alternating, odd gap, biconvex): hexagon',cls(hexa,6),'gear',cls(gear,9),'spider',cls(spid,7),'| positive control K_{3,3}',cls(mk(6,[(i,3+j) for i in range(3) for j in range(3)]),6))
if cls(hexa,6)!=(True,False,False) or cls(gear,9)!=(True,True,False) or cls(spid,7)!=(True,True,False): die('B')
# forest blow-ups and odd cycle blow-ups, membership tested by search, not by a given labelling; exact path number compared
def blow(T,m):
    off=[sum(m[:i]) for i in range(len(m))]
    return mk(sum(m),[(off[u]+i,off[v]+j) for u,v in T for i in range(m[u]) for j in range(m[v])])
cnt=0
for T,q in [([(0,1),(1,2)],3),([(0,1),(1,2),(2,3)],4),([(0,1),(0,2),(0,3)],4)]:
    for m in itertools.product((1,2,3),repeat=q):
        if sum(m)>8: continue
        g=blow(T,m); r=cls(g,sum(m))
        if not(r[0] and r[1]): die('forest',T,m,r)
        cnt+=1
print('B forest blow-ups on at most 8 vertices: odd-gap labelling found by search in all',cnt)
# C. unequal even forest blow-ups, all degrees even: my own labelling through leaves-last block tiling
def forest_label(T,m):
    q=len(m);nb={i:[] for i in range(q)}
    for u,v in T: nb[u].append(v);nb[v].append(u)
    p=[None]*q;d=[0]*q;par=[None]*q
    for r in range(q):
        if p[r] is not None: continue
        p[r]=0;st=[r]
        while st:
            w=st.pop(); ch=[x for x in nb[w] if x!=par[w]]; R.shuffle(ch)
            k=R.randint(0,len(ch)) if par[w] is not None else 0
            hi=p[par[w]]+m[par[w]] if par[w] is not None else 0; lo=p[par[w]] if par[w] is not None else 0
            for x in ch[k:]: p[x]=hi;hi+=m[x]
            for x in ch[:k]: lo-=m[x];p[x]=lo
            for x in ch: par[x]=w;d[x]=d[w]+1;st.append(x)
    f=[p[i]+t for i in range(q) for t in range(m[i])]; c=[d[i]%2 for i in range(q) for t in range(m[i])]
    return c,f
ev=0
for _ in range(4000):
    q=R.randint(2,9);T=[(R.randrange(i),i) for i in range(1,q) if R.random()<.9]; even=R.random()<.5
    m=[R.choice((2,4,6)) if even else R.randint(1,6) for _ in range(q)]
    g=blow(T,m);c,f=forest_label(T,m)
    if not oddgap_literal(g,c,f): die('oddgap',T,m)
    s={frozenset((u,v)):(f[u]+f[v])%2==0 for u in g for v in g[u]}
    if not is_alt(g,c,f,s) or not check(g,decompose(g,c,f,s),len(f)//2): die('C',T,m)
    ev+=even and all(len(N)%2==0 for N in g.values())
print('C random forest blow-ups: 4000 pass, of which',ev,'have every degree even')
# D. exact path numbers: the bound is true, and floor(n/2) fails without a hypothesis (triangle)
print('D exact path number: K3',pathnum(mk(3,[(0,1),(1,2),(0,2)])),'(floor 1, so the bound needs a hypothesis) | C6',pathnum(hexa),'| spider',pathnum(spid),'| P3[1,2,2]',pathnum(blow([(0,1),(1,2)],(1,2,2))))
g=mk(3,[(0,1),(1,2),(0,2)])
print('  control: checker rejects triangle as one closed walk',not check(g,[[0,1,2,0]],1),'| missing edge',not check(g,[[0,1,2]],1),'| repeated edge',not check(g,[[0,1,2],[2,0,1]],2))
# E. exhaustive: every labelled alternating matrix up to 4x4 up to sign pattern given by (support, order), compare exact path number when at most 8 edges
tot=ex=0
for a,b in [(2,2),(2,3),(3,3),(3,4),(4,4)]:
    for bits in range(1<<(a*b)):
        E=[(i,a+j) for i in range(a) for j in range(b) if bits>>(i*b+j)&1]
        con={e:[] for e in E}
        for v in range(a+b):
            L=[e for e in E if v in e]
            for x,y in zip(L,L[1:]): con[x].append(y);con[y].append(x)
        c={};ok=True
        for e in E:
            if e in c: continue
            c[e]=0;st=[e]
            while st and ok:
                x=st.pop()
                for y in con[x]:
                    if y not in c: c[y]=1-c[x];st.append(y)
                    elif c[y]==c[x]: ok=False;break
            if not ok: break
        if not ok: continue
        g=mk(a+b,E);s={frozenset(e):bool(c[e]) for e in E}
        P=decompose(g,[v<a for v in range(a+b)],[v if v<a else v-a for v in range(a+b)],s)
        if not check(g,P,(a+b)//2): die('E',E)
        tot+=1
        if len(E)<=7 and R.random()<.02:
            pn=pathnum(g); ex+=1
            if pn>len(P) or pn>(a+b)//2: die('exact',E)
print('E supports of alternating matrices up to 4x4:',tot,'pass;',ex,'also compared with the exact path number')
