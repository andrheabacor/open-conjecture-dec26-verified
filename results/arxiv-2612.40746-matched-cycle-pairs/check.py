"""Independent tests. Python 3 and NetworkX. Run with assertions enabled."""
from itertools import combinations,product
from collections import defaultdict,Counter
from functools import lru_cache
import networkx as nx
assert __debug__
def e(u,v):return tuple(sorted((u,v)))
def edges(G):return {e(*x) for x in G.edges()}
def valid(G,s,P):
    return (Counter(x for b in P for x in b)==Counter(edges(G))
            and all(1<=len(b)<=s and (i==len(P)-1 or len(b)==s)
                    and nx.is_connected(nx.Graph(b)) for i,b in enumerate(P)))
def exact(G,s):
    L=nx.line_graph(G)
    @lru_cache(None)
    def solve(X):
        if len(X)<=s:return not X or nx.is_connected(L.subgraph(X))
        # Enumerate every possible full part, leaving the optional remainder to the end.
        for b in combinations(X,s):
            if nx.is_connected(L.subgraph(b)) and solve(X.difference(b)):return True
        return False
    return solve(frozenset(L))
def test(G,M,k,s):
    if not nx.is_perfect_matching(G,M) or any(d!=3 for v,d in G.degree):return None
    F=G.copy();F.remove_edges_from(M)
    n=len(set(k.values()))
    if set(k)!=set(G) or set(k.values())!=set(range(n)):return None
    if any(k[x]!=k[y] for x,y in F.edges):return None
    X=[{v for v in G if k[v]==i} for i in range(n)]
    if any(nx.number_connected_components(F.subgraph(x)) not in (1,2) or not nx.is_connected(G.subgraph(x)) for x in X):return None
    cuts=[]
    for i in range(1,2**(n-1)):
        A=set().union(*(X[j] for j in range(n) if i>>j&1))
        d=Counter((k[u],k[v]) for u,v in nx.edge_boundary(G,A))
        cuts.append((sum(d.values()),max(d.values(),default=0)))
    Q=nx.Graph(); Q.add_nodes_from(range(n))
    for (a,b),m in Counter(e(k[u],k[v]) for u,v in M if k[u]!=k[v]).items():Q.add_edge(a,b,weight=m)
    # Check equivalence to contracting all links with multiplicity at least s-1.
    H=nx.Graph(); H.add_nodes_from(Q);H.add_edges_from((u,v) for u,v,d in Q.edges(data=True) if d['weight']>=s-1)
    t={u:i for i,C in enumerate(nx.connected_components(H)) for u in C}
    R=nx.Graph();R.add_nodes_from(t.values())
    for u,v,d in Q.edges(data=True):
        a,b=t[u],t[v]
        if a!=b:R.add_edge(a,b,weight=R.get_edge_data(a,b,{}).get('weight',0)+d['weight'])
    good=all(m>=3*s-3 or b>=s-1 for m,b in cuts)
    assert good==(len(R)<2 or (nx.is_connected(R) and nx.stoer_wagner(R)[0]>=3*s-3))
    return good,all(m>=3*s-3 for m,b in cuts),cuts
def construct(G,M,k,s):
    # Solve the actual residue assignment by dynamic programming, with no inflation.
    X=[{v for v in G if k[v]==i} for i in range(len(set(k.values())))]
    base=[G.subgraph(x).number_of_edges() for x in X]
    cross=defaultdict(list)
    for u,v in M:
        if k[u]!=k[v]:
            if k[u]>k[v]:u,v=v,u
            cross[k[u],k[v]].append((u,v))
    D={tuple(a%s for a in base):()}
    for (a,b),L in cross.items():
        T={}
        for x,y in D.items():
            for j in range(len(L)+1):
                z=list(x);z[a]=(z[a]+j)%s;z[b]=(z[b]+len(L)-j)%s
                T.setdefault(tuple(z),y+(j,))
        D=T
    z=(0,)*(len(X)-1)+(len(G.edges)%s,)
    owned=[set() for _ in X]
    for ((a,b),L),j in zip(cross.items(),D[z]):
        owned[a].update(e(*l) for l in L[:j]);owned[b].update(e(*l) for l in L[j:])
    P=[]
    for i,x in enumerate(X):
        F=G.subgraph(x).copy();F.remove_edges_from(M)
        if not nx.is_connected(F):
            A=next(iter(nx.connected_components(F)))
            F.add_edge(*next(iter(nx.edge_boundary(G,A,x-A))))
        # Euler trail spans the group. Put every extra edge at its first incident vertex.
        extra=(edges(G.subgraph(x))-edges(F))|owned[i]
        l=[]
        for u,v in nx.eulerian_path(F):
            take={f for f in extra if u in f};extra-=take
            l.extend(take);l.append(e(u,v))
        l.extend(extra)
        assert len(l)==base[i]+len(owned[i]) and all(set(f)&set(g) for f,g in zip(l,l[1:]))
        P.extend(l[j:j+s] for j in range(0,len(l),s))
    assert valid(G,s,P)
    return P
def build(Q,expand):
    G=nx.Graph();M=set();k={};ports=[];frags=[]
    for i in range(1+max(max(t) for t in Q)):
        r=sum(m for p,m in Q.items() if i in p)
        L=[(i,j+10) for j in range(r)]
        if i in expand:
            H=nx.petersen_graph();H.remove_node(0)
            f={(i,j) for j in H};frags.append(f)
            G.add_edges_from(((i,u),(i,v)) for u,v in H.edges)
            M.update(e((i,j),(i,j+5)) for j in range(1,5))
            nx.add_cycle(G,[(i,j) for j in range(1,5)]+L[1:])
            L[0]=(i,5)
        else:nx.add_cycle(G,L)
        ports.append(L)
    for (a,b),m in Q.items():
        for _ in range(m):M.add(e(ports[a].pop(),ports[b].pop()))
    G.add_edges_from(M);k={v:v[0] for v in G}
    return G,M,k,frags
def away(G,w,s):
    for i in range(1,2**(len(G)-1)):
        A={v for v in G if i>>v&1};L=list(nx.edge_boundary(G,A))
        V={v for f in L for v in f}
        if len(V)==2*len(L) and w not in V and len(L)<3*s-3:return False
    return True
K=nx.complete_graph(4);M={(0,1),(2,3)};k=dict.fromkeys(K,0)
assert exact(K,5) and not exact(nx.disjoint_union(K,K),5)
assert valid(K,5,construct(K,M,k,5))
assert not valid(K,5,[list(edges(K))]) and not valid(K,5,[[e(0,1)]*5,[e(1,2)]])
assert not valid(K,2,[[(0,1),(2,3)],[(0,2),(0,3)],[(1,2),(1,3)]])
assert test(K,M,k,5)[:2]==(True,True) and test(K,set(),k,5)==None
assert test(K,M,{i:i%2 for i in K},5)==None
assert away(K,0,5) and not away(nx.circular_ladder_graph(5),0,5)
for m in [3,4,5,11,12]:
    G,M,k,_=build({(0,1):m},set())
    assert test(G,M,k,5)[:2]==(m>=4,m>=12)
    if m>=4:construct(G,M,k,5)
    if m==3:assert exact(G,5)
    z=dict.fromkeys(G,0);assert test(G,M,z,5)[0];construct(G,M,z,5)
print("Small graph, matching, cut, partition and threshold controls passed.")
H=nx.petersen_graph()
def matchings(A):
    if not A:yield set();return
    x=min(A)
    for y in set(H[x])&A:
        for T in matchings(A-{x,y}):yield T|{e(x,y)}
for N in matchings(set(H)):
    J=H.copy();J.remove_edges_from(N)
    assert sorted(map(len,nx.connected_components(J)))==[5,5]
assert any(True for _ in matchings(set(H))) and not any(True for _ in matchings(set(H)-{0}))
for s in [5,7,8,9,11,16]:
    r=s-1;Q={e(i,(i+1)%5):r for i in range(5)}
    G,M,k,frags=build(Q,set(range(5)))
    ok,hi,c=test(G,M,k,s)
    assert ok and not hi and min(c)==(2*r,r)
    assert nx.edge_connectivity(G)==3 and len(frags)==5
    for X in frags:
        assert nx.cut_size(G,X)==3 and len(G.subgraph(X).edges)==12
        assert nx.cycle_basis(G.subgraph(X)) and nx.cycle_basis(G.subgraph(set(G)-X))
    F=G.copy();F.remove_edges_from(M)
    assert not test(G,M,dict.fromkeys(G,0),s)
    if s>=7:assert not test(G,M,{v:i for i,A in enumerate(nx.connected_components(F)) for v in A},s)[0]
    P=construct(G,M,k,s)
    assert len(G)==5*(2*r+8) and len(G.edges)==15*(r+4)
    print('Petersen ring',s,len(G),len(G.edges),min(c),len(P),len(P[-1]))
Q={p:3 for p in combinations(range(5),2)};Q[0,5]=4
G,M,k,_=build(Q,{1,3})
ok,hi,c=test(G,M,k,5)
assert ok and not hi and (12,3) in c and (4,4) in c
construct(G,M,k,5)
print("Mixed test passed. Both cut alternatives needed for these labels.")

# Every possible trace of a complementary 2-factor through a three-port fragment.
# Give ports one possible external incidence each and test all edge subsets.
def states(H):
    Y=H.copy();Y.remove_node(0)
    ports=set(H[0]); L=list(Y.edges)
    outcomes=set()
    for bit in product([0,1],repeat=len(L)):
        D=nx.Graph();D.add_nodes_from(Y);D.add_edges_from(f for f,b in zip(L,bit) if b)
        if any(d!=2 and not (d==1 and v in ports) for v,d in D.degree):continue
        cycles=[X for X in nx.connected_components(D) if all(D.degree[x]==2 for x in X)]
        outcomes.add((sum(2-d for v,d in D.degree),tuple(sorted((len(X),nx.cut_size(H,X)) for X in cycles))))
    return outcomes
assert states(nx.petersen_graph())=={(0,((9,3),)),(2,((5,5),))}
assert (2,()) in states(nx.complete_graph(4))
for s in range(3,22):
    # The minimal group size after requiring one joining edge.
    assert ((2*(s-1)+8)<(3*s-3+2))==(s>=8)
    for m in range(0,3*s+2):
        achievable={(a%s,(m-a)%s) for a in range(m+1)}
        inflated={(a%s,(m+3*s-a)%s) for a in range(m+3*s+1)}
        assert (achievable==inflated)==(m>=s-1)
# Negative connectivity and near-miss groupings.
G,M,k,_=build({(0,1):4,(2,3):4},set())
assert nx.edge_connectivity(G)==0 and not test(G,M,k,5)[0]
assert test(G,M,{v: k[v]%2 for v in G},5)==None
# One cyclic ring of three separate cycles cannot be one allowed group.
G,M,k,_=build({(0,1):2,(1,2):2,(0,2):2},set())
assert test(G,M,dict.fromkeys(G,0),5)==None
print("Exhaustive local fragment, threshold and negative controls passed.")