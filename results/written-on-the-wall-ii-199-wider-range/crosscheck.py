"""Recheck the finite results independently with different algorithms."""
from itertools import combinations, permutations
from collections import Counter
import networkx as nx

def grow(g):
    # Every tree with >=2 vertices has a leaf. Start with singletons and
    # add a vertex with exactly one neighbour in the current tree.
    current={frozenset([v]) for v in g}
    size=0
    while current:
        size+=1
        current={t | {v} for t in current for v in set(g)-t if len(set(g[v])&t)==1}
    return size

def check():
    results=Counter()
    for g in nx.graph_atlas_g():
        if len(g)<2 or not nx.is_connected(g): continue
        n=len(g)
        k=nx.node_connectivity(g)
        t=grow(g)
        alpha=max(len(c) for c in nx.find_cliques(nx.complement(g)))
        s=max(len(c) for v in g for c in nx.find_cliques(nx.complement(g.subgraph(g[v]))))
        good=any(all(y in g[x] for x,y in zip(p,p[1:])) for p in permutations(g))
        results['connected']+=1
        results['no_path']+=int(not good)
        if n<=2*k+2+(3*k)//8:
            if t-2<=k:
                results['headline']+=1
                assert good
            if s<k+2:
                results['star']+=1
                assert good
        assert alpha>k+1 or good
    print(results,flush=True)
    assert results==dict(connected=995,no_path=144,headline=197,star=208)
    # Construct the 21-vertex example by deleting cross edges.
    g=nx.complete_bipartite_graph(10,8)
    g.remove_edges_from((i,10+j) for i in range(3) for j in range(i,8,3))
    g.add_edges_from((x,y) for x in (18,19,20) for y in range(x) if y<4 or y>=10)
    assert grow(g)==10 and nx.node_connectivity(g)==8
    assert max(map(len,nx.find_cliques(nx.complement(g))))==10
    assert max(len(c) for v in g for c in nx.find_cliques(nx.complement(g.subgraph(g[v]))))==9
    assert grow(nx.complete_bipartite_graph(3,4))==5 and grow(nx.complete_bipartite_graph(3,5))==6
    for k in range(1,201):
        for n in range(k+1,3*k+10):
            e=max(n-2*k-2,0)
            assert (8*e<=3*k)==(8*n<=19*k+16)==(8*n<19*k+17)
            assert (4*e<=k)==(4*n<=9*k+8)
            assert 4*e>k or 8*e<=3*k
    for k in [8,16,24]:
        n=19*k//8+2
        assert 8*n==19*k+16 and 4*n>9*k+8
        assert 8*(n+1)>19*k+16 and 4*(n-k//8)==9*k+8
    # On the 40-vertex example after adjoining a universal vertex
    # the degree-sum test misses by 3+2j for every admissible j.
    for j in range(1,18):
        assert 41+17+(j-2)*(20-1) - 17*(j+1)==3+2*j>0
    print('PASS')
if __name__=='__main__': check()