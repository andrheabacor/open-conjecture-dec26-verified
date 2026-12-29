"""Finite controls for comparisons in the independent review. Same argument as check.py."""
from check import P,F,build,nx,product
def defect(J):
    return min(sum(c[i]==c[j] for i,j in J.edges) for vals in product([0,1],repeat=len(J)) for c in [dict(zip(J,vals))])
assert defect(nx.cycle_graph(4))==0 and defect(nx.cycle_graph(5))==1
assert defect(F)==2
def all5(J):
    C=[set(c) for c in nx.simple_cycles(J,length_bound=5) if len(c)==5]
    return set(J)==set().union(*C)
assert all5(nx.cycle_graph(5)) and not all5(nx.cycle_graph(6))
for v,e in [([0,7],[]),([] ,[(0,7),(1,5)]),([] ,[(0,7),(1,6)])]:
    J=P.copy(); J.remove_nodes_from(v); J.remove_edges_from(e)
    assert all5(J)
print('Five-cycle coverage for A, B, C verified')
def old_order(n):
    return any(n in (4*k,8*k,7*k+1,8*k+10) for k in range(1,n+1))
def oneside_orders(G,lo):
    n=len(G)
    return [(a,m) for a in range(n+1) for m in range(lo,n//2+1)
            if 3*a==3*(n-a)+2*m and n-2*m>=1 and G.size()-5*m>=n-2*m-1]
for n in (1,2):
    p=list(range(1,n+2))+[0]
    G=build(nx.path_graph(n),p,p,0)
    assert not all5(G)
    print(len(G),'vertices,',G.size(),'edges, one-sided necessary counts',oneside_orders(G,(n+2)*defect(F)))
    if n==1:
        assert len(G)==34 and old_order(len(G)) and oneside_orders(G,6)==[(19,6)]
    else:
        assert len(G)==46 and G.size()==69 and not old_order(len(G)) and not oneside_orders(G,8)
print('Comparison controls passed')
