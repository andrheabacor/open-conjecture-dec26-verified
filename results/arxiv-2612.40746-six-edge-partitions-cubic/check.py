"""Direct search on edge sets. Run with Python and NetworkX, without -O."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import networkx as nx

if not __debug__: raise RuntimeError('Assertions must be enabled')

def normal(es):
    return tuple(sorted(tuple(sorted(e)) for e in es))

def cubic(n):
    # Keep a fixed neighbourhood at 0. Any cubic graph on n vertices can be relabelled this way.
    def step(i,d,es):
        if i==n:
            yield es
            return
        for chosen in combinations([j for j in range(i+1,n) if d[j]],d[i]):
            t=list(d)
            for j in chosen: t[j]-=1
            if all(t[j] <= n-i-2 for j in range(i+1,n)):
                yield from step(i+1,t,es+tuple((i,j) for j in chosen))
    yield from step(1,[0]+[2]*3+[3]*(n-4),((0,1),(0,2),(0,3)))

@cache
def labelled_count(ds):
    # Independent recurrence, grouping equal residual degrees and allowing every neighbourhood.
    if not ds: return 1
    d,other=ds[0],ds[1:]
    return sum(labelled_count(tuple(sorted((x-(i in nbr) for i,x in enumerate(other)
                                           if x>(i in nbr)),reverse=True)))
               for nbr in combinations(range(len(other)),d))

def cuts(n,E):
    return min(sum(((S>>x)^(S>>y))&1 for x,y in E)
               for S in range(1,1<<(n-1)))

def eligible(n,E):
    return (all(0<=u<v<n for u,v in E) and len(set(E))==len(E)
            and Counter(x for e in E for x in e)==Counter({x:3 for x in range(n)})
            and (n==0 or cuts(n,E)>=3))

def search(E):
    # No use of matchings or factors. Grow connected sets from a prescribed edge.
    near=[sum(1<<j for j,f in enumerate(E) if set(e)&set(f)) for e in E]
    def bits(mask):
        while mask:
            b=mask&-mask
            yield b
            mask^=b
    def grow(U,k):
        seen=set()
        def step(B,fr):
            if B in seen: return
            seen.add(B)
            if B.bit_count()==k:
                yield B
                return
            for b in bits(fr&U&~B):
                yield from step(B|b,fr|near[b.bit_length()-1])
        root=U&-U
        yield from step(root,near[root.bit_length()-1])
    @cache
    def solve(U):
        if U==0: return ()
        rem=U.bit_count()%6
        for k in (6,rem):
            if k==0 or U.bit_count()<k: continue
            for B in grow(U,k):
                S=solve(U^B)
                if S is not None:
                    part=tuple(E[b.bit_length()-1] for b in bits(B))
                    return ((part,)+S if k==6 else S+(part,))
        return None
    return solve((1<<len(E))-1)

def valid(E,P):
    if P is None: return False
    if Counter(e for B in P for e in B)!=Counter(E): return False
    for i,B in enumerate(P):
        g=nx.Graph()
        g.add_edges_from(B)
        if not 1<=len(B)<=6 or (i<len(P)-1 and len(B)!=6): return False
        if not nx.is_connected(g): return False
    return True

def check(G):
    G=nx.convert_node_labels_to_integers(G)
    n=len(G)
    E=normal(G.edges)
    assert nx.is_k_regular(G,3) and nx.edge_connectivity(G)==3
    assert all(nx.is_connected(nx.restricted_view(G,[],S)) for S in combinations(E,2))
    P=search(E)
    assert valid(E,P) and [len(b) for b in P]==[6]*(n//4)+[3]*(n%4//2)
    return P

def controls():
    assert search(())==() and valid((),()) and eligible(0,())
    A=normal(nx.complete_graph(4).edges)
    assert eligible(4,A) and valid(A,(A,)) and not valid(A,())
    assert not valid(A,(A,A)) and not valid(A,(A,())) and not valid(A,(A[:3],A[3:]))
    B=normal(nx.complete_bipartite_graph(3,3).edges)
    P=check(nx.complete_bipartite_graph(3,3))
    assert valid(B,P) and not valid(B,P[::-1]) and not valid(B,(P[0],P[1][:-1]))
    D=nx.disjoint_union(nx.complete_bipartite_graph(3,3),nx.complete_bipartite_graph(3,3))
    assert not eligible(12,normal(D.edges)) and search(normal(D.edges)) is None
    # All three pieces would have to lie in components of size nine, impossible.
    C=nx.disjoint_union(nx.complete_graph(4),nx.complete_graph(4))
    E=normal(C.edges)
    assert not eligible(8,E) and valid(E,search(E))
    assert not valid(E,(E[:3]+E[6:9],E[3:6]+E[9:]))
    C.remove_edges_from([(0,1),(4,5)])
    C.add_edges_from([(0,4),(1,5)])
    assert cuts(8,normal(C.edges))==nx.edge_connectivity(C)==2
    assert not eligible(8,normal(C.edges))
    # A connected tree with arms of 5,5,2. No arm can be split off from the centre.
    T=nx.Graph()
    for arm in [[0,1,2,3,4,5],[0,6,7,8,9,10],[0,11,12]]: nx.add_path(T,arm)
    assert nx.is_tree(T) and search(normal(T.edges)) is None
    assert not any(sum(p)==6 for r in range(4) for p in combinations([5,5,2],r))
    assert valid(normal(nx.path_graph(13).edges),search(normal(nx.path_graph(13).edges)))
    print('Controls passed: empty, K4, K3,3, path, arms, 2-cut, disconnected, corrupt partitions.')

controls()
for n in (4,6,8):
    graphs=list(cubic(n))
    assert len(set(graphs))==len(graphs) and len(graphs)*comb(n-1,3)==labelled_count((3,)*n)
    counts=Counter()
    for E in graphs:
        G=nx.Graph()
        G.add_edges_from(E)
        assert len(G)==n and nx.is_k_regular(G,3)
        ec=nx.edge_connectivity(G)
        assert ec==cuts(n,E)
        if eligible(n,E):
            assert ec==3
            P=check(G)
            counts[len(P[-1])]+=1
        else: assert ec<3
    print(n,'fixed-neighbourhood inputs',len(graphs),'eligible by final size',dict(counts))
for G in [nx.petersen_graph(),nx.frucht_graph(),nx.heawood_graph(),nx.dodecahedral_graph(),
          nx.circular_ladder_graph(9),nx.desargues_graph()]:
    print(G.name,len(G),list(map(len,check(G))))
print('PASS')
