"""Independent check of the two example graphs, read from the Lean source. Usage: check.py LEANFILE
Standard library plus networkx (blocks, isomorphism). The linear programme is exact and its answer is certified."""
import sys,re,itertools,functools
import networkx as nx
from fractions import Fraction as Q_
src=open(sys.argv[1],encoding='utf-8').read()
def grab(sec):
    E=[tuple(map(int,p)) for p in re.findall(r'\((\d+), (\d+)\)',re.search(r'def wEdges.*?:=\s*\[(.*?)\]',sec,re.S)[1])]
    P=[list(map(int,r.split(','))) for r in re.findall(r'\[([\d, ]+)\]',re.search(r'def wPath.*?!\[(.*?)\]\n\n',sec,re.S)[1]+']')]
    return E,P
def ham(H):
    s=next(iter(H)); n=len(H)
    def go(v,vis): return (n>2 and len(vis)==n and s in H[v]) or any(go(u,vis|{u}) for u in H[v] if u not in vis)
    return go(s,{s})
def inclass(G): return nx.is_connected(G) and all(len(B)<3 or ham(G.subgraph(B)) for B in nx.biconnected_components(G))
def longest(G):
    best=0; out=set()
    def go(p):
        nonlocal best,out
        if len(p)>best: best=len(p); out=set()
        if len(p)==best: out.add(min(tuple(p),tuple(p[::-1])))
        for u in G[p[-1]]:
            if u not in p: go(p+[u])
    for v in G: go([v])
    return best,out
def cover(sets,V):
    """Least possible value, over weightings of the paths, of the heaviest vertex's share. Exact simplex (Bland) for
    max sum x, sum_{v in s} x_s <= 1; the primal and dual solutions are then checked directly, so a wrong pivot cannot pass."""
    k,m=len(sets),len(V)
    T=[[Q_(v in s) for s in sets]+[Q_(i==j) for j in range(m)]+[Q_(1)] for i,v in enumerate(V)]+[[Q_(-1)]*k+[Q_(0)]*(m+1)]
    B=list(range(k,k+m))
    while any(t<0 for t in T[m][:-1]):
        j=next(j for j in range(k+m) if T[m][j]<0)
        r=min((T[i][-1]/T[i][j],B[i],i) for i in range(m) if T[i][j]>0)[2]
        T[r]=[t/T[r][j] for t in T[r]]; B[r]=j
        for i in range(m+1):
            if i!=r and T[i][j]: c=T[i][j]; T[i]=[t-c*u for t,u in zip(T[i],T[r])]
    x=[Q_(0)]*k
    for i,j in enumerate(B):
        if j<k: x[j]=T[i][-1]
    y=T[m][k:k+m]
    assert min(x)>=0 and min(y)>=0 and sum(x)==sum(y)
    assert all(sum(x[i] for i,s in enumerate(sets) if v in s)<=1 for v in V)
    assert all(sum(y[i] for i,v in enumerate(V) if v in s)>=1 for s in sets)
    return 1/sum(x)
def least_empty(sets):
    return next((k for k in range(1,len(sets)+1) if any(not frozenset.intersection(*c) for c in itertools.combinations(sets,k))),None)
def report(name,G,P):
    b,L=longest(G); S=sorted({frozenset(p) for p in L},key=sorted)
    ok=all(len(p)==b==len(set(p)) and all(G.has_edge(*e) for e in zip(p,p[1:])) for p in P)
    print(name,'| n',len(G),'m',G.number_of_edges(),'| in class',inclass(G),'| longest path',b-1,'edges |',len(L),'longest paths,',len(S),'vertex sets | listed',len(P),'all longest',ok,
      '| most listed paths through a vertex',max(sum(v in p for p in P) for v in G),'| fewest longest paths with no common vertex',least_empty(S),'| least coverage %s'%cover(S,list(G)))
A,B=src.split('namespace Schmitz\n'); g=[]
for nm,s in(('Petersen split',A),('Schmitz',B)):
    E,P=grab(s); G=nx.Graph(E); g.append(G); report(nm,G,P)
L7="abcdehgfijklm abcdehgfinopq mlkhgfcdenopq mlkjifcdenopq mlkjifghenopq abcfghkjinopq abcdehkjinopq".split()
F=nx.Graph(e for p in L7 for e in zip(p,p[1:]))
print('Schmitz graph isomorphic to the published figure (rebuilt from its seven printed paths):',nx.is_isomorphic(F,g[1]))
Q=nx.petersen_graph(); nb=list(Q[0]); Q.remove_node(0); [Q.add_edge(v,f'l{v}') for v in nb]
print('12-vertex graph isomorphic to the split Petersen graph:',nx.is_isomorphic(Q,g[0]))
print('negative controls: K(2,3) in class',inclass(nx.complete_bipartite_graph(2,3)),'| Petersen in class',inclass(nx.petersen_graph()),'| isomorphic to each other',nx.is_isomorphic(*g))
T=[frozenset(x) for x in((0,1),(0,2),(1,2))]; print('control family {01,02,12}: least coverage %s (must be 2/3), smallest empty subfamily %s (must be 3)'%(cover(T,[0,1,2]),least_empty(T)))
S=nx.star_graph(3); print('positive control star K(1,3): in class',inclass(S),'coverage %s (must be 1)'%cover([frozenset(p) for p in longest(S)[1]],list(S)))
