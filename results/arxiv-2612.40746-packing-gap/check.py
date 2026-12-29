"""Independent finite checks. Run with Python and NetworkX."""
import networkx as nx
from itertools import combinations,product
if not __debug__: raise SystemExit('assertions must be enabled')

# A binary basis of the cycle space. A set of edges is a cut iff it
# has even intersection with every basis vector. Test cuts of size 1 or 2.
def three(G):
    root=next(iter(G))
    pred=dict(nx.bfs_predecessors(G,root))
    if len(pred)!=len(G)-1: return False
    tot=dict.fromkeys(G,0)
    seen=set()
    for u,v in G.edges:
        if pred.get(u)!=v and pred.get(v)!=u:
            b=1<<len(seen)
            seen.add(b)
            tot[u]^=b
            tot[v]^=b
    for v in reversed(pred):
        b=tot[v]
        if b==0 or b in seen: return False
        seen.add(b)
        tot[pred[v]]^=b
    return True

def manual(G):
    V=list(G)
    for i in range(1,len(V)//2+1):
        for W in combinations(V,i):
            if nx.cut_size(G,W)<3: return False
    return True

def fragment(F):
    H=F.copy()
    H.remove_node(9)
    # Choose active internal edges. Boundary stubs then have forced status.
    ok=bad=0
    for mask in range(1<<H.size()):
        A=nx.Graph()
        A.add_nodes_from(H)
        A.add_edges_from(e for i,e in enumerate(H.edges) if mask>>i&1)
        if not all(A.degree(v)==2 or (A.degree(v)==1 and H.degree(v)==2) for v in H): continue
        ok+=1
        if not any(len(S) in (5,9) and all(A.degree(v)==2 for v in S) for S in nx.connected_components(A)):
            bad+=1
    return ok,bad

P=nx.petersen_graph()
ports={v:sorted(P[v]) for v in range(9)}
ports[4]=[3,0,9]
def graph(s,k=3,r=0,junction=False):
    G=nx.Graph()
    def add(x,y):
        assert x!=y and not G.has_edge(x,y)
        G.add_edge(x,y)
    n=27 if junction else 2*k
    for i,v in product(range(n),range(9)):
        c=i,v
        for a in range(2):
            H=lambda j:(c,a,j)
            if junction:
                for j in range(1,51,2):
                    add(H(j),H(j+1))
                    add(H(max(0,j-2)),H(j))
                    add(H(j-1),H(j+1))
                attach=[0,49,50]
            else:
                h=s-5-int(a==0 and v==0 and i<r)
                for x,y in product(range(3),range(3,3+h//3)): add(H(x),H(y))
                for x in range(1,1+h%3): add(H(0),H(x))
                attach=[0]*3
            for q,w in enumerate(attach): add((c,q),H(w))
        for q,w in enumerate(ports[v]):
            if w!=9:
                if w>v: add((c,q),((i,w),ports[w].index(v)))
            elif junction: add((c,q),('J',(i+{4:1,6:-1,7:0}[v])%27))
            elif v==4: add((c,q),(((i+1)%n,6),2))
            elif v==7 and i<k: add((c,q),((i+k,7),2))
    return G

def packing(G,parts,s):
    used=set()
    for part in parts:
        E={frozenset(e) for e in part}
        if len(E)!=s or not used.isdisjoint(E) or not all(G.has_edge(*e) for e in E): return False
        if not nx.is_connected(G.edge_subgraph(part)): return False
        used.update(E)
    return True

def gap(s,m):
    d=36*s-45
    k=m//d+1
    r=d*k-m
    return k>=3 and 0<=r<=2*k and 3312*(m-35*k*s)>=m

if __name__=='__main__':
    atlas=[G for G in nx.graph_atlas_g() if 2<=len(G)<=6]
    assert all(three(G)==manual(G) for G in atlas)
    print('Cut comparison',len(atlas),'pass instances',sum(three(G) for G in atlas))
    assert three(nx.complete_graph(4)) and not three(nx.cycle_graph(5))
    a,b=fragment(P),fragment(nx.circular_ladder_graph(5))
    print('Saturated fragment masks (admissible, escaping)',a,'prism control',b)
    assert a[0]>0 and not a[1] and b[1]>0
    for s,k,r in [(45,3,0),(46,3,0),(46,3,6),(47,4,3),(48,4,8),(81,5,5),(111,3,4)]:
        G=graph(s,k,r)
        assert G.size()==(36*s-45)*k-r and three(G)
        assert G.size()-35*k*s==k*(s-45)-r
        print('sample',s,k,r,'vertices/edges',len(G),G.size(),'guaranteed lower bound',max(0,G.size()-35*k*s))
        x=next(v for v,d in G.degree if d==3)
        G.remove_edge(x,next(iter(G[x])))
        assert not three(G)
    for s in [*range(46,301),999,1000000]:
        m=2*(36*s)**2
        d=36*s-45
        for t in [m,m+1,m+m//2,m-m%d+d-1,m-m%d+d,m-m%d+d+1,10**8*m]:
            assert gap(s,t)
    assert not gap(45,2*(36*45)**2)
    assert not gap(46,1611*3)
    assert 3312*(3312-3311)>=3312 and 3312*(3312-3312)<3312
    print('Gap checks passed, including exact multiples and negative controls')
    G=graph(81,junction=True)
    assert len(G)==25542 and G.size()==38313==81*473 and all(d==3 for _,d in G.degree) and three(G)
    G.remove_edge(*next(iter(G.edges)))
    assert not three(G)
    def criterion(s):
        inner=2*(s-3)
        return (inner+5<2*s and 2*(9*inner+15)>35*s
                and all((n*inner+t)%s for n in (5,9) for t in range(5*n+1)))
    assert criterion(81) and not criterion(78)
    assert 4*243-2*473==26<27
    assert 2*(9*156+13.5)==35*81
    print('Junction cubic and controls passed, 25542 vertices, 38313 edges')
    K=nx.complete_graph(4)
    assert packing(K,[[(0,1),(1,2)],[(1,3),(0,3)]],2)
    assert not packing(K,[[(0,1),(2,3)]],2)
    assert not packing(K,[[(0,1),(1,2)],[(1,0),(0,3)]],2)
    print('Packing controls passed')
