"""Check orbit counts by automorphisms as a safeguard against enumeration errors."""
import networkx as nx
from math import comb, factorial
from check import cubic, eligible, normal
for n in (4,6,8):
    reps=[]
    for edges in cubic(n):
        G=nx.Graph()
        G.add_edges_from(edges)
        if not any(nx.is_isomorphic(G,R) for R in reps): reps.append(G)
    total=good=0
    for G in reps:
        size=sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        assert factorial(n)%size==0
        total+=factorial(n)//size
        ok=nx.node_connectivity(G)>=3
        assert ok==eligible(n,normal(G.edges))
        if ok:good+=factorial(n)//size
    c=comb(n-1,3)
    assert total==c*sum(1 for _ in cubic(n))
    assert good==c*sum(eligible(n,E) for E in cubic(n))
    print('orbit check',n,'all',total//c,'eligible',good//c)
