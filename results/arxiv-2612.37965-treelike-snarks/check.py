"""Independent finite tests. Pass the audited D30SN.lean as the sole argument."""
from itertools import combinations,product,permutations
from collections import Counter
from pathlib import Path
import ast,hashlib,random,re,sys
import networkx as nx
assert __debug__
src=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(src).hexdigest()=='c57d22952ec1a2b545a991c09f4c2745436155ef07de22baf8b670526ee34775'
s=src.decode('utf-8-sig')
def edges(G): return {frozenset(e) for e in G.edges}
def li(G,R):
    if not R<=edges(G):return False
    for col in [R,edges(G)-R]:
        d=Counter(x for e in col for x in e)
        if any(d[u]==d[v] for u,v in col):return False
    return True
def bits(G):
    E=list(edges(G))
    for b in product([0,1],repeat=len(E)):
        yield {e for e,x in zip(E,b) if x}
def split(G,R):
    d=Counter(x for e in R for x in e)
    return all(d[u]!=d[v] for u,v in G.edges)
for G,expect in [(nx.complete_graph(4),False),(nx.complete_bipartite_graph(3,3),True)]:
    tests=[(li(G,R),split(G,R)) for R in bits(G)]
    assert all(a==b for a,b in tests) and any(a for a,b in tests)==expect
    print('cubic control',len(G),expect)
# Build KG(5,2) without borrowing an edge list. x=01, y=23, z=24, t=34.
pairs=list(combinations(range(5),2))
P=nx.Graph((i,j) for i,j in combinations(range(10),2) if set(pairs[i]).isdisjoint(pairs[j]))
assert nx.is_isomorphic(P,nx.petersen_graph())
x,y,z,t=[pairs.index(v) for v in [(0,1),(2,3),(2,4),(3,4)]]
F=P.copy(); F.remove_node(x)
for w,k in zip(sorted(F[y]),[10,11]):
    F.remove_edge(y,w); F.add_edges_from([(y,k),(k,w)])
a1,a2,a3,a4,a5=ports=(10,11,y,z,t)
assert set(v for v in F if F.degree(v)==2)==set(ports)
def resilient(G):
    for e in G.edges:
        H=G.copy();H.remove_edge(*e)
        if nx.is_bipartite(H):return False
    return True
assert resilient(F) and resilient(nx.disjoint_union(nx.cycle_graph(5),nx.cycle_graph(5))) and not resilient(nx.cycle_graph(5))
# Independently enumerate red subsets, with a2,a4 external red, a1,a5 blue.
witness={}
for B in bits(F):
    deg=Counter(v for e in B for v in e)
    deg.update([a2,a4])
    if deg[a5]!=0 or deg[a4]!=3 or any(deg[u] not in (1,2) for u in [a1,a2]): continue
    for c in (0,1):
        d=deg.copy();d[a3]+=c
        if all(d[i]!=d[j] for i,j in F.edges):
            witness.setdefault((c,d[a3]),[]).append(B)
need={(0,0),(0,1),(1,2),(1,3)}
assert need<=witness.keys()
print('independent feasible (spoke colour, tip degree)',{k:len(v) for k,v in witness.items()})
L=nx.Graph(ast.literal_eval(re.search(r'def edges .*?:=\s*(\[.*?\])',s,re.S)[1]))
def matches(L):
    for m in nx.isomorphism.GraphMatcher(F,L).isomorphisms_iter():
        if tuple(m[v] for v in ports)==(8,9,10,6,2):yield m
m,=matches(L);print('Kneser to formal labels',m)
assert nx.relabel_nodes(F,m).edges==L.edges
bad=L.copy();bad.remove_edge(1,5);assert not list(matches(bad))
def rows(name):
    return {(int(i=='true'),int(j=='true')):ast.literal_eval(a) for i,j,a in re.findall(
        r'\|\s*(false|true),\s*(false|true)\s*=>\s*!?(\[.*?\])',s.split('def '+name+' :')[1].split('/--')[0])}
paint=rows('paint');D=rows('D')
assert set(paint)==set(D)==set(product((0,1),repeat=2))
def verify_rows(A):
    keys=set()
    for (c,b),es in A.items():
        R={frozenset(e) for e in es}
        d=Counter(v for e in R for v in e); d.update([9,6]);d[10]+=c
        if [d[i] for i in range(11)]!=D[c,b]:return False
        k=c,d[10];keys.add(k)
        if not any({frozenset(m[v] for v in e) for e in b0}==R for b0 in witness.get(k,[])):return False
    return keys==need
assert verify_rows(paint) and not verify_rows({**paint,(0,0):paint[0,0][:-1]})
print('formal edges, ports, all paint and degree rows passed, damaged specimens rejected')
# Choose red core edges and spokes by routing unit requests along a BFS tree to
# a virtual root incident to a distinct pendant vertex for each spoke.
def build(H,p,q,flip):
    A=[u for u in H for _ in range(3-H.degree(u))]
    r=range(len(A))
    assert A and sorted(p)==sorted(q)==list(r) and max(dict(H.degree).values())<=3
    G=H.copy(); T=H.copy(); root='root'
    for i,u in enumerate(A):
        G.add_edges_from([((i,j),(i,k)) for j,k in F.edges])
        G.add_edges_from([(u,(i,a3)),((i,a5),(p[i],a1)),((i,a4),(q[i],a2))])
        T.add_edges_from([(root,(i,a3)),((i,a3),u)])
    assert nx.is_connected(G) and len(G)==len(H)+11*len(A) and all(d==3 for _,d in G.degree)
    side=nx.bipartite.color(H)
    R=set()
    paths=nx.single_source_shortest_path(T,root)
    for u in H:
        if side[u]^flip:
            R.symmetric_difference_update(frozenset(e) for e in nx.utils.pairwise(paths[u][1:]))
    deg=Counter(v for e in R for v in e)
    assert all(deg[u]%2==side[u]^flip for u in H)
    for i,u in enumerate(A):
        c=int(frozenset((u,(i,a3))) in R)
        k=next(k for k in sorted(need) if k[0]==c and k[1]!=deg[u])
        R.add(frozenset(((i,a4),(q[i],a2))))
        R.update(frozenset((i,v) for v in e) for e in witness[k][-1])
    assert li(G,R) and split(G,R) and not li(G,set()) and not li(G,edges(G))
    return G
if __name__=='__main__':
    rng=random.Random(377)
    for n in [1,2]:
        H=nx.path_graph(n)
        for p,q in product(permutations(range(n+2)),repeat=2):
            for f in (0,1):build(H,p,q,f)
        print('all ordered permutation pairs and both core flips passed, core order',n)
    for H in nx.graph_atlas_g():
        if not H or not nx.is_connected(H) or not nx.is_bipartite(H) or max(dict(H.degree).values())>3:continue
        k=3*len(H)-2*H.size()
        if not k:continue
        p=list(range(k));q=p.copy();rng.shuffle(p);rng.shuffle(q)
        for f in (0,1):build(H,p,q,f)
    print('all eligible connected atlas cores, independently shuffled permutations passed')
    for n in range(1,14):
        H=nx.path_graph(n); p=list(range(1,n+2))+[0]
        G=build(H,p,p,0)
        assert nx.girth(G)==5 and not nx.has_bridges(G)
    print('plane path cores with successors in leaf order passed')
    H=nx.empty_graph(2);p=[1,2,3,4,5,0];build(H,p,p,1)
    print('connected assembly over disconnected bipartite core passed')
    print('PASS')
