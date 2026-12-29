"""D: exact decision (edge-by-edge state search) whether a graph has a partition into connected s-edge parts.
Small analogues of the new d = 2 construction (skeletons with bridges, so not 3-edge-connected), with controls.
Usage: python check_small.py a   (predicted cases, s = 7 and 8)
       python check_small.py e   (control: a hub large enough for a whole part)
       python check_small.py f   (control: one part fewer)
Modes a9, b and c (s = 9 and 10, and lobes made of K23) did not finish within 0.8 GB of memory."""
import sys,random,itertools,time
def solve(E,s,cap=3000000):
    """E in processing order. State: for each open part (part touching a live vertex) its size and live vertices."""
    if len(E)%s: return False
    ids={};E=[(ids.setdefault(a,len(ids)),ids.setdefault(b,len(ids))) for a,b in E]
    last={}
    for i,(a,b) in enumerate(E): last[a]=i;last[b]=i
    S={()};mx=1
    for i,(a,b) in enumerate(E):
        N=set()
        for st in S:
            A=[None]+[j for j,(z,V) in enumerate(st) if a in V]
            B=[None]+[j for j,(z,V) in enumerate(st) if b in V]
            for x in A:
                for y in B:
                    m={x,y}-{None};z=1+sum(st[j][0] for j in m)
                    if z>s: continue
                    V={a,b}
                    for j in m:V|=st[j][1]
                    out=[(z,V)]+[st[j] for j in range(len(st)) if j not in m]
                    ok=True;o=[]
                    for z,V in out:
                        V=frozenset(v for v in V if last[v]>i)
                        if z==s: continue        # full part: closed
                        if not V: ok=False;break
                        o.append((z,V))
                    if ok:N.add(tuple(sorted(o,key=lambda t:(t[0],sorted(t[1])))))
        S=N;mx=max(mx,len(S))
        if len(S)>cap: raise MemoryError(len(S))
        if not S: return False
    return () in S
def brute(E,s):
    n=len(E)
    if n%s: return False
    def con(P):
        P=list(P);seen=set(E[P[0]]);rest=set(P[1:]);ch=True
        while ch:
            ch=False
            for e in list(rest):
                if seen&set(E[e]):seen|=set(E[e]);rest.discard(e);ch=True
        return not rest
    def rec(R):
        if not R:return True
        f=min(R)
        return any(con((f,)+c) and rec(R-{f}-set(c)) for c in itertools.combinations(sorted(R-{f}),s-1))
    return rec(frozenset(range(n)))
random.seed(3);y=n=0
for _ in range(400):
    v=random.randint(4,8);all_=[(a,b) for a in range(v) for b in range(a)]
    s=random.choice((2,3,4));m=s*random.randint(2,3)
    if m>len(all_):continue
    E=random.sample(all_,m);r=solve(E,s);assert r==brute(E,s),(E,s);y+=r;n+=not r
# sparse, disconnected and tree-like cases
for _ in range(300):
    v=random.randint(8,11);E=[(i,random.randrange(max(0,i-3),i)) for i in range(1,v)]
    for s in(2,3,4,5):
        if len(E)%s==0:
            r=solve(E,s);assert r==brute(E,s);y+=r;n+=not r
print('exact search = enumeration:',y,'yes',n,'no',flush=True)
def hub(tag,h):
    """connected simple graph with h edges, 3 attachments: ladder if 3|h, else a path"""
    if h%3==0:
        r=h//3;L=[]
        for j in range(r):
            for b in(0,1):L.append(((tag,j-1,b) if j else (tag,'o'),(tag,j,b)))
            L.append(((tag,j,0),(tag,j,1)))
        return L,[(tag,'o'),(tag,r-1,0),(tag,r-1,1)]
    return [((tag,j),(tag,j+1)) for j in range(h)],[(tag,0),(tag,h//2),(tag,h)]
BIG=0
def graph(sk,order,s,x,d=2):
    """sk: list of skeleton edges between vertices; each vertex gets hubs of total 2s-d-x[c] edges (with the six port edges)"""
    use={};pe={}
    for a,b in sk:
        i=use.get(a,0);use[a]=i+1;j=use.get(b,0);use[b]=j+1
        pe.setdefault(a,[]).append((('p',a,i),('p',b,j)));pe.setdefault(b,[]).append((('p',a,i),('p',b,j)))
    assert all(k==3 for k in use.values())
    E=[];done=set()
    for c in order:
        t=2*s-d-6-x.get(c,0);h1=min(s-4+BIG,t-1);h2=t-h1
        for b,h in((0,h1),(1,h2)):
            assert h>=1;L,at=hub((c,b),h)
            E+=L+[(('p',c,q),at[q]) for q in range(3)]
        for e in pe[c]:
            if e not in done:done.add(e);E.append(e)
    n=len({frozenset(e) for e in E});assert n==len(E)
    # order edges to keep the boundary small: greedy
    inc={}
    for i,(a,b) in enumerate(E):inc.setdefault(a,[]).append(i);inc.setdefault(b,[]).append(i)
    return E,inc
def reorder(E):
    deg={}
    for a,b in E:deg[a]=deg.get(a,0)+1;deg[b]=deg.get(b,0)+1
    left=set(range(len(E)));live=set();out=[]
    while left:
        def cost(i):
            a,b=E[i];return ((a not in live)+(b not in live)-(deg[a]==1)-(deg[b]==1),i)
        i=min(left,key=cost);left.discard(i);out.append(E[i])
        for v in E[i]:
            deg[v]-=1
            if deg[v]:live.add(v)
            else:live.discard(v)
    return out
def three(lobe,dang,m):
    sk=[];
    for l in range(3):
        sk+=[((l,a),(l,b)) for a,b in lobe];sk.append(('z',(l,dang)))
    return sk,[(0,v) for v in range(m)]+['z']+[(l,v) for l in(1,2) for v in range(m)]
def run(name,sk,order,s,x,d,expect):
    E,_=graph(sk,order,s,x,d);n=len(order);p=len(E)//s;assert len(E)%s==0,(len(E),s)
    t=time.time()
    try:r=solve(reorder(E) if REO else E,s)
    except MemoryError as e:r='too big '+str(e)
    print(f'{name}: s={s} edges={len(E)} parts={p} (4n-2p={4*n-2*p}) d={d} x={sum(x.values())} partition={r} expected={expect} {time.time()-t:.1f}s',flush=True)
    if r in(True,False) and expect is not None:assert r==expect
REO=False
if __name__=='__main__':
    L3=[(0,1),(0,2),(1,2),(1,2)];sk,o=three(L3,0,3)
    # K23 with its vertices 1 and 2 joined, vertex 0 dangling: one blown-up vertex as a lobe
    K=[(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(1,2)];sk5,o5=three(K,0,5)
    which=sys.argv[1]
    if which in('a','a9'):
        for s,xs in(((7,2),(8,3)) if which=='a' else ((9,4),(10,5))):      # n=10: parts 19 -> at most 2 odd vertices; 3 lobes need one each
            for pl in ({(0,0):xs},{'z':xs},{(1,2):xs}):
                try: run('L3',sk,o,s,pl,2,False)
                except AssertionError as e: print('FAILED',s,pl,e);raise
    if which=='b':
        for s in(8,9,10): run('K23 lobes',sk5,o5,s,{(0,0):s-8} if s>8 else {},2,False)
    if which=='f': run('L3 control, one part fewer',sk,o,7,{(0,0):2,(0,1):1,(1,0):2,(1,1):1,(2,0):2,(2,1):1},2,None)
    if which=='e':
        BIG=1      # control: one hub side has s edges, so the hypothesis 'every hub side < s' fails
        for s in(7,8): run('L3 control, big hub',sk,o,s,dict(list({(0,0):1,(1,0):1,(2,0):1}.items())[:s-5]),2,None)
    if which=='c':
        run('K23 control, one part fewer',sk5,o5,8,{(0,0):3,(1,0):3,(2,0):2},2,None)
        run('K23 control, one part fewer',sk5,o5,9,{(0,0):3,(1,0):3,(2,0):4},2,None)
