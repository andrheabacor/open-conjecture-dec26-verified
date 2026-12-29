"""Independent test of the literature reduction, separate from the direct solver."""
import networkx as nx
from functools import cache

from collections import Counter
if not __debug__: raise RuntimeError('Assertions must be enabled')
edge=lambda a,b: tuple(sorted((a,b)))

def factor(H,forced=()):
    # Find spanning vertex-disjoint paths of order four. End vertices may have chords.
    must=set(forced)
    options={v:[] for v in H}
    for a in H:
        for b in H[a]:
            for c in H[b]:
                for d in H[c]:
                    nodes=(a,b,c,d)
                    if len(set(nodes))<4 or a>d: continue
                    es={edge(a,b),edge(b,c),edge(c,d)}
                    if any(set(e).intersection(nodes) and e not in es for e in must): continue
                    for x in nodes: options[x].append(nodes)
    @cache
    def cover(S):
        if not S: return ()
        for p in options[min(S,key=lambda x:len(options[x]))]:
            if S.issuperset(p):
                rest=cover(S.difference(p))
                if rest is not None: return (p,)+rest
        return None
    return cover(frozenset(H))

def via_paths(G,v=0):
    n=len(G)
    assert nx.node_connectivity(G)==3 and nx.is_k_regular(G,3)
    if n%4:
        adj=list(G[v])
        H=G.copy()
        H.remove_node(v)
        tri=(n,n+1,n+2)
        H.add_edges_from(zip(tri,adj))
        nx.add_cycle(H,tri)
        assert nx.is_k_regular(H,3) and nx.node_connectivity(H)==3 and len(H)%4==0
        P=factor(H,[(n,n+1),(n+1,n+2)])
        assert P is not None
        paths=[tuple(dict.fromkeys(v if x in tri else x for x in p)) for p in P]
    else: paths=factor(G)
    assert paths is not None
    assert Counter(x for p in paths for x in p)==Counter(list(G))
    assert sorted(map(len,paths))==[2]*(n%4//2)+[4]*(n//4)
    assert all(nx.is_path(G,p) for p in paths)
    F=G.copy()
    for p in paths: F.remove_edges_from(zip(p[::2],p[1::2]))
    assert nx.is_k_regular(F,2)
    outgoing={}
    for cycle in nx.cycle_basis(F):
        outgoing.update(zip(cycle,cycle[1:]+cycle[:1]))
    parts=[]
    for p in sorted(paths,key=len,reverse=True):
        B=[edge(x,y) for x,y in zip(p[::2],p[1::2])]+[edge(x,outgoing[x]) for x in p]
        assert nx.is_connected(G.edge_subgraph(B))
        parts.append(B)
    assert [len(B) for B in parts]==[6]*(n//4)+[3]*(n%4//2)
    assert Counter(e for B in parts for e in B)==Counter(edge(x,y) for x,y in G.edges)

K=nx.complete_graph(4)
assert factor(K,[(0,1),(1,2)]) and factor(K,[(0,1),(1,2),(0,2)]) is None
assert factor(nx.complete_bipartite_graph(3,3)) is None
for G in (K,nx.cubical_graph(),nx.frucht_graph(),nx.dodecahedral_graph(),
          nx.complete_bipartite_graph(3,3),nx.circular_ladder_graph(3),nx.petersen_graph(),
          nx.heawood_graph(),nx.circular_ladder_graph(9)):
    G=nx.convert_node_labels_to_integers(G)
    for v in (list(G) if len(G)%4 else [0]): via_paths(G,v)
    print('PASS',G.name or ('K4' if len(G)==4 else 'prism'),len(G),'vertices', 'all expansion sites' if len(G)%4 else 'exact')


