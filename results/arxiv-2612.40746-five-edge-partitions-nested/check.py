# Independent check, written from the definitions only (no Lean code, no invariants).
import random, itertools, sys, time
sys.setrecursionlimit(10000)
def conn_sets(edges, start, avail, size):
    """all connected edge sets with `size` edges that contain edge `start`, inside `avail`"""
    inc={}
    for i in avail:
        for v in edges[i]: inc.setdefault(v,[]).append(i)
    seen=set(); out=[]
    st=[frozenset([start])]
    while st:
        s=st.pop()
        if s in seen: continue
        seen.add(s)
        if len(s)==size: out.append(s); continue
        vs={v for i in s for v in edges[i]}
        for v in vs:
            for j in inc[v]:
                if j not in s: st.append(s|{j})
    return out
def connected(edges, s):
    s=set(s); f=[s.pop()]; vs=set(edges[f[0]])
    while f:
        f.pop()
        for j in list(s):
            if edges[j][0] in vs or edges[j][1] in vs: vs|=set(edges[j]); s.discard(j); f.append(j)
    return not s
def comps(edges, avail):
    av=set(avail); res=[]
    while av:
        a=av.pop(); c={a}; vs=set(edges[a]); ch=True
        while ch:
            ch=False
            for j in list(av):
                if edges[j][0] in vs or edges[j][1] in vs: vs|=set(edges[j]); c.add(j); av.discard(j); ch=True
        res.append(c)
    return res
def partition(edges, s=5, limit=200000):
    m=len(edges); bad=set(); cnt=[0]
    r=m%s
    def go(av):
        # av: frozenset of unused edges. all parts have s edges except one with r edges if r>0
        if not av: return []
        cs=comps(edges,av)
        if sum(1 for c in cs if len(c)%s)>(1 if r else 0): return None
        for c in cs:
            if len(c)%s not in (0,r): return None
        if len(av)==r: return [av] if connected(edges,av) else None
        if av in bad: return None
        cnt[0]+=1
        if cnt[0]>limit: raise TimeoutError
        deg={}
        for i in av:
            for v in edges[i]: deg[v]=deg.get(v,0)+1
        e=min(av,key=lambda i:(min(deg[edges[i][0]],deg[edges[i][1]]),deg[edges[i][0]]+deg[edges[i][1]],i))
        opts=conn_sets(edges,e,av,s)
        if r and r<len(av): opts=opts+conn_sets(edges,e,av,r) if len(av)%s==r else opts
        random.shuffle(opts)
        for p in opts:
            q=go(av-p)
            if q is not None: return [p]+q
        bad.add(av); return None
    return go(frozenset(range(m)))
def brute(edges,s=5):
    m=len(edges); r=m%s
    full=(1<<m)-1
    good=[sum(1<<i for i in c) for c in itertools.combinations(range(m),s) if connected(edges,c)]
    rem=[0] if r==0 else [sum(1<<i for i in c) for c in itertools.combinations(range(m),r) if connected(edges,c)]
    reach={0}; fr={0}
    for _ in range(m//s): fr={a|g for a in fr for g in good if not a&g}
    return any((full^a) in set(rem) for a in fr)
def valid(edges,parts,s=5):
    if sorted(i for p in parts for i in p)!=list(range(len(edges))): return False
    if not all(connected(edges,p) for p in parts): return False
    sz=sorted((len(p) for p in parts),reverse=True)
    return all(x==s for x in sz[:-1]) and 1<=sz[-1]<=s
def cuts3(n,edges):
    """all vertex sets with exactly 3 leaving edges and at least 2 vertices on both sides, found from edge triples; also tests 3-edge-connectivity"""
    def cc(rem):
        adj=[[] for _ in range(n)]
        for i,(a,b) in enumerate(edges):
            if i not in rem: adj[a].append(b); adj[b].append(a)
        c=[-1]*n;k=0
        for v in range(n):
            if c[v]<0:
                c[v]=k;st=[v]
                while st:
                    x=st.pop()
                    for y in adj[x]:
                        if c[y]<0:c[y]=k;st.append(y)
                k+=1
        return c,k
    m=len(edges)
    for p in itertools.combinations(range(m),2):
        if cc(p)[1]>1: return None
    S=set()
    for p in itertools.combinations(range(m),3):
        c,k=cc(p)
        if k>1:
            assert k==2
            for t in (0,1):
                s=frozenset(v for v in range(n) if c[v]==t)
                if 1<len(s)<n-1: S.add(s)
    return S
def hard(K,edges): return sum(1 for a,b in edges if a in K and b in K)%5 in (1,2,3)
def maxdisj(H):
    H=list(H); best=0
    def go(i,used,k):
        nonlocal best
        best=max(best,k)
        for j in range(i,len(H)):
            if not H[j]&used: go(j+1,used|H[j],k+1)
    go(0,frozenset(),0); return best
# blocks: (number of vertices, inner edges, three port vertices)
B3=(3,[(0,1),(1,2),(0,2)],[0,1,2])
B5=(5,[(a,b) for a in (0,1) for b in (2,3,4)],[2,3,4])
def subst(n,edges,ch):
    """replace vertex v by block ch[v]"""
    off={};N=0;E=[]
    for v in range(n):
        off[v]=N
        if ch.get(v): E+=[(a+N,b+N) for a,b in ch[v][1]]; N+=ch[v][0]
        else: N+=1
    ports={v:list(ch[v][2]) if ch.get(v) else [0,0,0] for v in range(n)}
    for v in ports: random.shuffle(ports[v])
    for a,b in edges: E.append((off[a]+ports[a].pop(),off[b]+ports[b].pop()))
    return N,E
K4=(4,list(itertools.combinations(range(4),2)))
K33=(6,[(a,b) for a in (0,1,2) for b in (3,4,5)])
PR=(6,[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)])
def minus(n,E): # block from a cubic graph by deleting the last vertex
    return (n-1,[e for e in E if n-1 not in e],[a if b==n-1 else b for a,b in E if n-1 in (a,b)])
CU=(8,[(i,i^(1<<k)) for i in range(8) for k in range(3) if i<i^(1<<k)])
B7=minus(*CU)
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1); T=float(sys.argv[2]) if len(sys.argv)>2 else 60
    # controls: two solvers agree on small random connected graphs, some without a 5-partition
    neg=0
    for _ in range(300):
        n=random.randint(7,13); tr=[(random.randrange(i),i) for i in range(1,n)]
        ex=[e for e in itertools.combinations(range(n),2) if e not in tr]; random.shuffle(ex)
        E=tr+ex[:random.randint(0,1)]
        a=partition(E); b=brute(E); assert (a is not None)==b,(E,a,b)
        if a is not None: assert valid(E,a)
        neg+=not b
    print('solver control: 300 graphs agree, without 5-partition:',neg)
    assert cuts3(*PR)=={frozenset({0,1,2}),frozenset({3,4,5})} and cuts3(*K4)==set()
    assert cuts3(4,[(0,1),(1,2),(2,3),(3,0)]) is None
    # special: every vertex of K33 or the cube replaced by the easy 7-vertex block (some left alone): >= 5 disjoint nontrivial easy sides
    for base in (K33,PR,CU):
        for k in (5,6):
            vs=random.sample(range(base[0]),k); n,E=subst(*base,{v:B7 for v in vs}); S=cuts3(n,E)
            H=[K for K in S if hard(K,E)]
            try: p=partition(E,limit=20000); r='found' if p else 'NONE'
            except TimeoutError: p=None; r='undecided'
            if p: assert valid(E,p)
            print('nested-easy example: vertices',n,'edges',len(E),'nontrivial sides',len(S),'disjoint',maxdisj(S),'hard',len(H),'5-partition',r,flush=True)
    st={};t0=time.time()
    while time.time()-t0<T:
        base=random.choice([K4,K33,PR,CU]); g=base
        for _ in range(random.randint(1,2)):
            ch={v:random.choice([B3,B5,B7]) for v in range(g[0]) if random.random()<random.choice([.3,.6,1])}
            h=subst(*g,ch)
            if h[0]<=30: g=h
        n,E=g
        S=cuts3(n,E)
        if S is None: continue
        H=[K for K in S if hard(K,E)]; k=maxdisj(H); kt=maxdisj(S)
        cls='in class' if k<5 else 'outside'
        try: p=partition(E)
        except TimeoutError: st[(cls,'undecided')]=st.get((cls,'undecided'),0)+1; continue
        if p is None: print('NO PARTITION',n,E,k)
        else: assert valid(E,p)
        q=(cls,'hard disjoint %d'%k, 'more than 2 disjoint nontrivial' if kt>2 else 'at most 2 nontrivial','found' if p else 'NONE'); st[q]=st.get(q,0)+1
    for q in sorted(st): print(q,st[q])
