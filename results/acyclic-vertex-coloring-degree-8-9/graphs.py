"""Independent s2 tests. Run with assertions enabled, Python 3 and networkx."""
from itertools import product, combinations
from collections import Counter
from math import comb
import networkx as nx
assert __debug__

def subsets(xs):
    for n in range(1,len(xs)+1):
        yield from map(frozenset,combinations(xs,n))

def exhaustive():
    # Compute forbidden sets by the two definitions independently of colouring.
    tested,ok=Counter(),Counter()
    for n in range(6):
        V=range(n)
        edges=list(combinations(V,2))
        for bits in range(1<<len(edges)):
            E=[e for i,e in enumerate(edges) if bits>>i&1]
            G=nx.Graph()
            G.add_nodes_from(V)
            G.add_edges_from(E)
            core=[S for S in subsets(V) if all(len(S.intersection(G[x]))>=2 for x in S)]
            cycles=[set(s) for s in nx.simple_cycles(G)]
            # Minimal forbidden sets suffice to check all palettes.
            assert all(any(T<=S for T in cycles) for S in core)
            assert all(frozenset(T) in core for T in cycles)
            for c in product(range(3),repeat=n):
                p=all(c[x]!=c[y] for x,y in E)
                lean=p and not any(len({c[v] for v in S})<=2 for S in core)
                ordinary=p and all(len({c[v] for v in T})>=3 for T in cycles)
                assert lean==ordinary
                tested[n]+=1
                ok[n]+=lean
        assert tested[n]==2**comb(n,2)*3**n
    assert ok[2]==9+6 and 0<ok[5]<tested[5]
    print('All labelled simple graphs on 0..5 vertices with 3 named colours',sum(tested.values()),'accepted',sum(ok.values()),'by order',sorted(ok.items()))

def audit(G,c,L,d,partial=False):
    # Direct edge test, list test, and a separate forest check for each colour pair.
    if max((k for _,k in G.degree),default=0)>d:return 'degree'
    if set(L)!=set(G) or any(len(set(s))!=(d+1)**2//4 for s in L.values()):return 'size'
    if not set(c)<=set(G) or (not partial and set(c)!=set(G)):return 'domain'
    if any(a not in L[x] for x,a in c.items()):return 'membership'
    if any(c[x]==c[y] for x,y in G.edges if x in c and y in c):return 'proper'
    pairs={}
    for x,y in G.edges:
        if x in c and y in c:
            pairs.setdefault(tuple(sorted((c[x],c[y]))),nx.Graph()).add_edge(x,y)
    if not all(nx.is_forest(H) for H in pairs.values()):return 'cycle'
    if partial:
        for x in set(G)-set(c):
            seen=[c[y] for y in G[x] if y in c]
            if len(seen)!=len(set(seen)):return 'rainbow'
    return 'ok'

def controls(d):
    k=(d+1)**2//4
    G=nx.complete_bipartite_graph(d,d)
    L={v:set(range(k-1))|{k+v} for v in G}
    c={v:v if v<d else d for v in G}
    assert audit(G,c,L,d)=='ok'
    assert audit(G,dict(c,**{}) | {0:1},L,d)=='cycle'
    assert audit(G,c | {0:d},L,d)=='proper'
    assert audit(G,c | {0:k+1},L,d)=='membership'
    assert audit(G,c,L | {0:L[0]-{0}},d)=='size'
    assert audit(G,{0:0},L,d)=='domain'
    assert audit(G,{d:1,d+1:1},L,d,True)=='rainbow'
    G.add_edge(0,1)
    assert audit(G,c,L,d)=='degree'
    H=nx.cycle_graph(4)
    S={v:set(range(k)) for v in H}
    assert audit(H,dict(enumerate([0,1,0,2])),S,d)=='ok'
    assert audit(H,dict(enumerate([0,1,0,1])),S,d)=='cycle'
    assert audit(nx.path_graph(2),{0:0,1:0},{v:S[v] for v in range(2)},d)=='proper'
    assert audit(nx.empty_graph(),{},{},d)=='ok'

def tight(d,b):
    # Every old leaf has a distinct colour. Use a matching edge across one core edge
    # to ensure reversing two arrows can really produce a two-coloured square.
    k=(d+1)**2//4
    r=d-b
    H=nx.cycle_graph(6) if r==2 else nx.complete_bipartite_graph(r,r)
    ring=min(nx.simple_cycles(H,length_bound=6 if r==2 else 4),key=len)
    u,v=ring[:2]
    n=len(H)
    G=H.copy()
    old={}
    leaf={x:[n+x*b+i for i in range(b)] for x in H}
    for x in H:
        G.add_edges_from((x,y) for y in leaf[x])
        old.update({y:y for y in leaf[x]})
    G.add_edge(leaf[u][0],leaf[v][0])
    L={y:{y}|set(range(-k+1,0)) for y in old}
    for x in H:
        visible=[a for y in [x,*H[x]] for a in leaf[y]]
        L[x]=set(visible)
        assert len(visible)==len(L[x])==k
        assert all(any(z in old and old[z]==a for y in [x,*H[x]] for z in G[y]) for a in L[x])
    assert audit(G,old,L,d,True)=='ok'
    assert audit(G,old|{u:leaf[v][0],v:leaf[u][0]},L,d,True)=='cycle'
    count=0
    for order in (ring,ring[::-1]):
        for choices in product(*(leaf[x] for x in order[1:]+order[:1])):
            ext=old|dict(zip(order,choices))
            assert audit(G,ext,L,d,True)=='ok'
            count+=1
    assert count==2*b**len(ring)
    print('tight extension D, b, cycle, choices',d,b,len(ring),count)
    return count

if __name__=='__main__':
    exhaustive()
    for d in range(5,11): controls(d)
    print('controls OK D=5..10')
    for d in range(5,101):
        k=(d+1)**2//4
        m=(d+1)//2
        assert k==m*(m+(d%2==0))
        assert [b for b in range(d+1) if b*(d+1-b)>=k]==([m] if d%2 else [m,m+1])
        assert (m-1)*(d+2-m)<k
    print('total tight extensions',sum(tight(d,b) for d,b in [(5,3),(6,3),(6,4),(8,4),(8,5),(9,5)]))
