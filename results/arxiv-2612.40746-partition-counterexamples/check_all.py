"""Independent checks written from the definitions (no code shared with the Lean file or the author's script).
A  real graphs: simple, edge count, degrees, 3-edge-connected (cycle-space labels; an acceptance is exact)
B  arithmetic for all s in a range, and the 9-vertex case analysis from networkx cycles of the Petersen graph
C  an exact s-partition solver from the definition (last part 1..s), with known positive and negative cases
D  a small end-to-end analogue: the same double-hub gadget on a 10-vertex skeleton, decided exactly by transfer"""
import sys, itertools, random
from collections import Counter
import networkx as nx
sys.setrecursionlimit(10**6)
P=nx.petersen_graph()                       # outer 0-4, spokes i-(i+5), inner 5-9 step 2
w=9; Q=P.subgraph([v for v in P if v!=w]).copy(); D=sorted(P[w])   # the three dangling vertices
def params(s,cubic):
    """hub sizes (edges inside the hub) and extra deficits, from the outline: d0, N, h, h', ex"""
    if not cubic: return 4,45,s-5,s-5,[s-46]*45+[0]*47
    r=s%3
    if r==0: return 6,81,s-6,s-6,[s-84,s-81,s-81]*27+[0]*83
    if r==1: return 5,63,s-4,s-7,[s-64]*63+[0]*65
    return 4,45,s-5,s-5,[s-44,s-47,s-47]*15+[0]*47
def hub(h,cubic):
    """edge list and three attachment vertices"""
    if cubic:
        r=h//3; assert h==3*r and r>=1
        E=[((0,'t'),(1,0)),((0,'t'),(1,1))]+[((i,b),(i+1,b)) for i in range(1,r) for b in (0,1)]+[((i,0),(i,1)) for i in range(1,r+1)]
        return E,[(0,'t'),(r,0),(r,1)]
    a,b=divmod(h,3); assert h>=9
    return [(('L',i),('R',j)) for i in range(3) for j in range(a)]+[(('L',0),('L',i+1)) for i in range(b)],[('L',0)]*3
def big(s,cubic):
    d,N,h,h2,ex=params(s,cubic); k=N+1; E=[]
    for i in range(2*k):
        port={v:[] for v in Q}
        for a,b in Q.edges:
            pa,pb=(i,a,len(port[a])),(i,b,len(port[b])); port[a].append(pa); port[b].append(pb); E.append((pa,pb))
        for v in Q:
            for q in range(3): port[v]=port[v] if q<len(port[v]) else port[v]+[(i,v,q)]
            for c,size in ((0,h),(1,h2-(ex[i] if v==0 else 0))):
                H,at=hub(size,cubic); f=lambda x:('H',i,v,c)+x
                E+=[(f(a),f(b)) for a,b in H]+[(port[v][q],f(at[q])) for q in range(3)]
        j=(i+1)%(2*k); E.append(((i,D[0],2),(j,D[1],2)))
        if i<k: E.append(((i,D[2],2),(i+k,D[2],2)))
    return E,k
def three_ec(E):
    G=nx.MultiGraph(); G.add_edges_from(E)
    if min(d for _,d in G.degree)<3 or not nx.is_connected(G): return False
    par={}; order=[]; root=next(iter(G)); par[root]=None; st=[root]
    while st:
        u=st.pop(); order.append(u)
        for v in G[u]:
            if v not in par: par[v]=u; st.append(v)
    lab=dict.fromkeys(G,0); used=set(); nt=[]; rnd=random.Random(1)
    for a,b in E:
        e=frozenset((a,b))
        if (par[a]==b or par[b]==a) and e not in used: used.add(e); continue
        z=rnd.getrandbits(128); lab[a]^=z; lab[b]^=z; nt.append(z)
    seen=set(nt); assert len(seen)==len(nt)    # tree edge v-par[v] is covered by exactly these non-tree edges
    for u in reversed(order[1:]):
        x=lab[u]
        if x==0 or x in seen: return False   # equal covers give equal labels, so True is exact; a collision could only reject
        seen.add(x); lab[par[u]]^=x; lab[u]=0
    return lab[root]==0
def A(L):
    for G in (nx.complete_graph(4),nx.petersen_graph(),nx.cubical_graph()): assert three_ec(list(G.edges))
    K=list(nx.complete_graph(5).edges); K2=[(a+5,b+5) for a,b in K]
    assert not three_ec(K+K2+[(0,5)]) and not three_ec(K+K2+[(0,5),(1,6)]) and three_ec(K+K2+[(0,5),(1,6),(2,7)]) and not three_ec(K+K2)
    # agreement with networkx max-flow edge connectivity on random graphs, both answers present
    random.seed(5); c=Counter()
    for _ in range(400):
        G=nx.gnp_random_graph(9,random.uniform(.35,.7),seed=random.randrange(10**9))
        if nx.is_connected(G): t=nx.edge_connectivity(G)>=3; assert t==three_ec(list(G.edges)); c[t]+=1
    print('A controls ok',dict(c))
    for s,cubic in L:
        E,k=big(s,cubic); deg=Counter(x for e in E for x in e); m=len(E)
        assert all(a!=b for a,b in E) and len({frozenset(e) for e in E})==m and m==(35*k+1)*s and three_ec(E)
        if cubic: assert set(deg.values())=={3}
        else: assert m==1611*s
        print('A',s,'cubic' if cubic else 'general','V',len(deg),'E',m,'=',m//s,'* s ok',flush=True)
        F=[e for e in E if not(len(e[0])==3 and len(e[1])==3 and e[0][0]!=e[1][0] and 0 in (e[0][0],e[1][0]) and e[0][1]!=D[2])]
        assert len(F)==m-2 and not three_ec(F)
def B(M):
    # used edges = all but one port at each vertex, consistent on inner edges <=> spanning subgraph of Q plus dangling ends, all degrees two
    cnt=Counter(); ed=list(Q.edges)
    for r in range(len(ed)+1):
        for X in itertools.combinations(ed,r):
            H=nx.Graph(); H.add_nodes_from(Q); H.add_edges_from(X)
            if any(d>2 or d<(1 if v in D else 2) for v,d in H.degree): continue
            comps=[sorted(c) for c in nx.connected_components(H)]
            closed=[c for c in comps if all(H.degree[v]==2 for v in c)]
            assert closed and all(len(c) in (5,9) for c in closed); cnt[tuple(len(c) for c in closed)]+=1
    # control: the same test on K33 minus a vertex (Hamiltonian) must find a case with no closed piece
    K=nx.complete_bipartite_graph(3,3); DD=set(K[5]); K.remove_node(5); bad=0
    for r in range(7):
        for X in itertools.combinations(K.edges,r):
            H=nx.Graph(); H.add_nodes_from(K); H.add_edges_from(X)
            if any(d>2 or d<(1 if v in DD else 2) for v,d in H.degree): continue
            bad+=all(any(H.degree[v]!=2 for v in c) for c in nx.connected_components(H))
    assert bad>0; print('B case analysis',dict(cnt),'; Hamiltonian control finds',bad,'open cases')
    def ok(s,cubic):
        d,N,h,h2,ex=params(s,cubic); k=N+1; n=18*k; p=35*k+1
        lo=(lambda x:x>=9) if not cubic else (lambda x:x>=3 and x%3==0)
        if min(ex)<0 or not all(lo(h) and lo(h2-x) for x in ex) or max(h,h2)+3>=s: return False
        if h+h2+6+3>=2*s or n*(h+h2+6)-sum(ex)+3*n//2!=p*s or 4*n-2*p>=2*k: return False
        return all((m*(h+h2+6)-z*x+t)%s for x in set(ex) for m in (5,9) for z in (0,1) for t in range(3*m+1))
    cl=lambda s:s>=82 or s%3==1 and s>=64 or s%3==2 and s>=47
    assert all(ok(s,False) for s in range(46,M)) and all(ok(s,True) for s in range(47,M) if cl(s))
    print('B arithmetic ok for every claimed s <',M,'; unclaimed s that pass: general',[s for s in range(14,46) if ok(s,False)],'cubic',[s for s in range(14,82) if not cl(s) and ok(s,True)])
def spart(G,s):
    """is there an s-partition?  Exact, from the definition; the last part has 1..s edges"""
    E=[tuple(e) for e in G.edges]; m=len(E); nb=[sum(1<<j for j in range(m) if j!=i and set(E[i])&set(E[j])) for i in range(m)]
    rem=m%s; dead=set()
    def conn(e0,free,size):
        def go(S,ext,ban,c):
            if c==size: yield S; return
            while ext:
                x=ext&-ext; ext^=x; i=x.bit_length()-1; ban|=x
                yield from go(S|x,(ext|(nb[i]&free))&~(S|x)&~ban,ban,c+1)
        yield from go(1<<e0,nb[e0]&free,1<<e0,1)
    def comps_ok(free,r):
        bad=0
        while free:
            S=fr=free&-free
            while fr:
                x=fr&-fr; fr^=x; y=nb[x.bit_length()-1]&free&~S; S|=y; fr|=y
            free&=~S; bad+=bin(S).count('1')%s!=0
        return bad<=(1 if r else 0)
    def rec(free,r):
        if not free: return True
        if (free,r) in dead: return False
        e0=(free&-free).bit_length()-1
        for size in ([s] if bin(free).count('1')>=s else [])+([rem] if r else []):
            for S in conn(e0,free,size):
                f=free&~S
                if comps_ok(f,r and size==s) and rec(f,r and size==s): return True
        dead.add((free,r)); return False
    return rec((1<<m)-1,rem>0)
def brute(G,s):
    E=list(G.edges); m=len(E); k=-(-m//s)
    def c(X): H=nx.Graph(X); return nx.is_connected(H)
    def rec(E,l):
        if not E: return True
        for z in {s,l}-{0}:
            if z<=len(E) and (z==s or l):
                for T in itertools.combinations(E[1:],z-1):
                    X=(E[0],)+T
                    if c(X) and rec([e for e in E if e not in X],0 if z!=s else l): return True
        return False
    return rec(E,m%s)
def Cpart():
    c=Counter()
    for G in nx.graph_atlas_g():
        if 1<=G.number_of_edges()<=9 and G.number_of_nodes()<=6:
            for s in range(1,G.number_of_edges()+1): a=spart(G,s); assert a==brute(G,s),(G.edges,s); c[a]+=1
    print('C solver = plain enumeration on small graphs, yes/no counts',dict(c))
    c=0
    for G in nx.graph_atlas_g():
        if G.number_of_nodes()>=4 and nx.is_connected(G) and min(dict(G.degree).values())>=3 and nx.edge_connectivity(G)>=3:
            for s in range(1,G.number_of_edges()+1): assert spart(G,s); c+=1
    print('C every 3-edge-connected graph with at most 7 vertices has all s-partitions (cases:',c,')')
    def ring(r):
        G=nx.Graph()
        for i in range(r):
            for o in (0,4): G.add_edges_from([((i,o+a),(i,o+b)) for a,b in ((0,2),(0,3),(1,2),(1,3),(2,3))]+[((i,'u'),(i,o)),((i,'v'),(i,o+1))])
            G.add_edge((i,'v'),((i+1)%r,'u'))
        return G
    G4=ring(4); assert G4.number_of_edges()==60 and nx.edge_connectivity(G4)==2
    r=(spart(G4,4),spart(G4,3),spart(ring(3),9),spart(ring(3),5)); assert r==(False,True,False,True)
    print('C published 2-edge-connected cases: G_4 has no 4-partition, has a 3-partition; 30-vertex ring has no 9-partition, has a 5-partition')
PARTS=[[[0,1,2]],[[0,1],[2]],[[0,2],[1]],[[1,2],[0]],[[0],[1],[2]]]
def block(s,L):
    """A gadget: ports 0,1,2, hubs that are single vertices with L[0], L[1] pendant edges.  Returns all outcomes:
    (which outer edges share a part inside the gadget, number of gadget edges in each such part)."""
    shapes=set()
    for hs in itertools.product(PARTS,repeat=2):
        for ps in itertools.product(PARTS,repeat=3):         # port i: items 0,1 = edges to hub 0,1; 2 = outer edge
            U={x:x for x in [('h',i,b) for i in range(3) for b in (0,1)]+[('x',i) for i in range(3)]}
            def f(x):
                while U[x]!=x: x=U[x]
                return x
            for b in (0,1):
                for g in hs[b]:
                    for i in g[1:]: U[f(('h',i,b))]=f(('h',g[0],b))
            for i in range(3):
                it=[('h',i,0),('h',i,1),('x',i)]
                for g in ps[i]:
                    for j in g[1:]: U[f(it[j])]=f(it[g[0]])
            shapes.add(tuple(sorted((tuple(i for i in range(3) if f(('x',i))==r),sum(f(x)==r for x in U if x[0]=='h'),
                any(f(('h',i,0))==r for i in range(3)),any(f(('h',i,1))==r for i in range(3))) for r in {f(x) for x in U})))
    out=set()
    for sh in shapes:                                       # each part: outer edges, inner edges, meets hub 0, meets hub 1
        n=len(sh); cap=[s-len(p[0]) for p in sh]
        lefts=[range(L[b]%s if L[b]>=s else L[b],L[b]+1,s) for b in (0,1)]   # all-pendant parts take a multiple of s
        for l0,l1 in itertools.product(*lefts):
            def rec(j,l0,l1,acc):
                if j==n:
                    if l0==l1==0: out.add(tuple(sorted(acc)))
                    return
                o,b0,h0,h1=sh[j]
                if o:                                       # any total between the least and the largest
                    for z in range(b0,cap[j]+1):
                        x=z-b0
                        for u in (range(max(0,x-l1),min(l0,x)+1) if h0 and h1 else [x] if h0 and x<=l0 else [0] if h1 and x<=l1 or x==0 else []):
                            rec(j+1,l0-u,l1-(x-u),acc+[(o,z)])
                else:
                    x=s-b0
                    if x>=0:
                        for u in (range(max(0,x-l1),min(l0,x)+1) if h0 and h1 else [x] if h0 and x<=l0 else [0] if h1 and x<=l1 or x==0 else []):
                            rec(j+1,l0-u,l1-(x-u),acc)
            rec(0,l0,l1,[])
    return out
def join(s,skel,blocks):
    """Exact answer for a skeleton whose edges are (block,port)-(block,port); adds blocks one by one."""
    mate={}
    for a,b in skel: mate[a]=b; mate[b]=a
    states={frozenset()}                                    # open parts: (set of outer edges still to be continued, size)
    done=set()
    for c,B in enumerate(blocks):
        new=set()
        for st in states:
            for o in B:
                parts=[(frozenset(p),z) for p,z in st]; clash=False
                for ports,z in o:
                    S=set(); z2=z
                    for i in ports:
                        e=(c,i); m=mate[e]
                        S.add(m if m[0]>c else e)
                        if m[0]>c: z2+=1                    # the outer edge is counted when first met
                    # outer edges first met here are stored under the later end; earlier ones are stored under this end
                    merged=[p for p in parts if p[0]&S]; rest=[p for p in parts if not p[0]&S]
                    opened={x for x in S if x[0]>c}; closed={x for x in S if x[0]==c}
                    U=set(opened); tot=z2
                    for p in merged: U|=p[0]; tot+=p[1]
                    U-=closed
                    parts=rest+[(frozenset(U),tot)]
                    if tot>s: clash=True; break
                if clash: continue
                keep=[]
                for U,tot in parts:
                    if U: keep.append((U,tot))
                    elif tot!=s: clash=True
                if not clash: new.add(frozenset(keep))
        states=new
    return frozenset() in states
def gadget_graph(skel,Ls):
    G=nx.Graph()
    for (a,i),(b,j) in skel: G.add_edge(('p',a,i),('p',b,j))
    for c,L in enumerate(Ls):
        for b in (0,1):
            for i in range(3): G.add_edge(('p',c,i),('h',c,b))
            for l in range(L[b]): G.add_edge(('h',c,b),('l',c,b,l))
    return G
TH=[((0,i),(1,i)) for i in range(3)]
K4s=[((0,0),(1,0)),((0,1),(2,0)),((0,2),(3,0)),((1,1),(2,1)),((1,2),(3,1)),((2,2),(3,2))]
def star():
    """centre 9 joined by bridges to three 3-vertex pieces u,x,y with x=y doubled"""
    S=[]
    for r in range(3):
        u,x,y=3*r,3*r+1,3*r+2
        S+=[((u,1),(x,0)),((u,2),(y,0)),((x,1),(y,1)),((x,2),(y,2)),((u,0),(9,r))]
    return S
def Dpart():
    random.seed(11); c=Counter()                            # transfer method against the exact solver
    tail=lambda s,r:{(((0,),(r-1)%s),)}                     # a pendant path with r edges, its first edge being the outer edge
    T1=lambda n,inner:inner+[((c0,i),(n+j,0)) for j,(c0,i) in enumerate((c0,i) for c0 in range(n) for i in range(3) if all((c0,i) not in e for e in inner))]
    for name,n,sk in (('one gadget',1,T1(1,[])),('two, one edge',2,T1(2,[((0,0),(1,0))])),('two, two edges',2,T1(2,[((0,0),(1,0)),((0,1),(1,1))])),('two, three edges',2,TH),('K4',4,K4s)):
        ends=sum(1 for e in sk if e[1][0]>=n)
        print('  ..',name,dict(c),flush=True)
        for _ in range({1:300,2:60,4:3}[n]):
            Ls=[(random.randrange(5),random.randrange(5)) for _ in range(n)]; rs=[random.randint(1,7) for _ in range(ends)]
            G=gadget_graph([e for e in sk if e[1][0]<n],Ls)
            for a,b in sk:
                if b[0]>=n:
                    prev=('p',)+a
                    for x in range(rs[b[0]-n]): G.add_edge(prev,('t',b[0],x)); prev=('t',b[0],x)
            m=G.number_of_edges()
            if m>34: continue
            for s in [s for s in range(3,16) if m%s==0 and s<m]:
                t=join(s,sk,[block(s,L) for L in Ls]+[tail(s,r) for r in rs]); assert t==spart(G,s),(name,Ls,rs,s,t); c[name,t]+=1
    print('D transfer = exact solver on small gadget graphs',dict(c),flush=True); assert {t for _,t in c}=={True,False}
    # 10 skeleton vertices, 19 parts: 2*19 + defects <= 40, but each piece needs a defect -> none exists
    memo={}
    def B(s,L):
        L=tuple(sorted(L)); 
        if (s,L) not in memo: memo[s,L]=block(s,L)
        return memo[s,L]
    def run(s,ds,split):
        Ls=[(a,2*s-d-6-a) for d,a in zip(ds,split)]
        tot=sum(map(sum,Ls))+60+15; assert tot%s==0
        return tot//s,join(s,star(),[B(s,L) for L in Ls]),Ls
    seen=Counter()
    for s in (25,26,27):
        for _ in range(4):
            ds=[4]*10
            for _ in range(s+15-40): ds[random.randrange(10)]+=1
            if any(sum(ds[3*r:3*r+3])>=s for r in range(3)): continue
            of={d:random.choice((s-d-2,s-4,(2*s-d-6)//2)) for d in set(ds)}; sp=[of[d] for d in ds]      # both hubs have at most s-1 edges in all
            p,t,Ls=run(s,ds,sp); assert all(0<=x and x+3<s for L in Ls for x in L) and p==19
            assert not t,(s,ds,sp); seen[s]+=1; print('  .. none:',s,ds,sp,flush=True)
    print('D predicted non-existence confirmed exactly, instances per s:',dict(seen))
    # controls: same skeleton and nearly the same graphs, one hypothesis dropped
    yes=Counter()
    for s in (25,26):
        for _ in range(3):                                  # one part fewer: 18 parts, 2*18+defects<=40 leaves room
            ds=[4]*10
            for _ in range(2*s+15-40): ds[random.randrange(10)]+=1
            sp=[(2*s-d-6)//2 for d in ds]; p,t,_1=run(s,ds,sp); assert p==18; yes['18 parts',t]+=1
        for _ in range(3):                                  # 19 parts, but some hubs are large enough for a whole part
            ds=[4]*10
            for _ in range(s+15-40): ds[random.randrange(10)]+=1
            sp=[s+2]*10; p,t,_1=run(s,ds,sp); yes['large hubs',t]+=1
    print('D controls',dict(yes)); assert yes['18 parts',True]+yes['large hubs',True]>0
if __name__=='__main__':
    a=sys.argv[1]
    if a=='A': A([(int(x.rstrip('c')),x[-1]=='c') for x in sys.argv[2:]])
    if a=='B': B(2000)
    if a=='C': Cpart()
    if a=='D': Dpart()
