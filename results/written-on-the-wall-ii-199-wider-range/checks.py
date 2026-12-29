"""Direct checks for the bounded form of WOWII 199. Requires NetworkX."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx

def masks(g):
    assert not g.is_directed() and not nx.number_of_selfloops(g)
    assert set(g)==set(range(len(g)))
    return [sum(1<<j for j in g[i]) for i in range(len(g))]

def bits(s):
    while s:
        t=s&-s
        yield t.bit_length()-1
        s-=t

def connected(a,s):
    seen=0
    work=s&-s
    while work:
        one=work&-work
        seen |= one
        work = (work | (a[one.bit_length()-1]&s)) & ~seen
    return seen==s and s!=0

def invariants(g):
    # Inspect every nonempty induced subgraph. A connected p-vertex
    # simple graph is a tree iff it has p-1 edges.
    n=len(g)
    a=masks(g)
    cut=max(0,n-1)
    tree=alpha=star=0
    edges=bytearray(1<<n)
    for s in range(1,1<<n):
        first=s&-s
        rem=s^first
        p=s.bit_count()
        e=edges[s]=edges[rem]+(a[first.bit_length()-1]&rem).bit_count()
        if e==0:
            alpha=max(alpha,p)
            if p>star and any((u&s)==s for u in a): star=p
        if n-p<cut or (p>tree and e==p-1):
            if connected(a,s):
                if e==p-1: tree=max(tree,p)
            else: cut=min(cut,n-p)
    return cut,tree,alpha,star

def path(g):
    a=masks(g)
    @lru_cache(None)
    def go(v,s):
        if not s: return (v,)
        for w in sorted(bits(s&a[v]),key=lambda w:(s&a[w]).bit_count()):
            t=go(w,s^(1<<w))
            if t is not None: return (v,)+t
        return None
    for v in sorted(g,key=g.degree.__getitem__):
        p=go(v,((1<<len(a))-1)^(1<<v))
        if p is not None: return p

def valid(g,p):
    return p is not None and len(p)==len(g) and set(p)==set(g) and all(g.has_edge(x,y) for x,y in zip(p,p[1:]))

def old(n,k): return 4*n<=9*k+8
def new(n,k): return 8*n<=19*k+16

def test_small():
    assert invariants(nx.empty_graph(0))==(0,0,0,0)
    assert invariants(nx.empty_graph(1))==(0,1,1,0)
    assert invariants(nx.empty_graph(4))==(0,1,4,0)
    for k in range(1,7):
        assert invariants(nx.complete_graph(k+1))==(k,2,1,1)
        for d in (1,2):
            g=nx.complete_bipartite_graph(k,k+d)
            assert invariants(g)==(k,k+d+1,k+d,k+d)
            assert valid(g,path(g))==(d==1)
            assert new(len(g),k)
    tally=Counter()
    for g in nx.graph_atlas_g():
        n=len(g)
        if n<2 or not nx.is_connected(g): continue
        k,t,alpha,star=invariants(g)
        assert k==nx.node_connectivity(g)
        assert t>=star+1
        p=path(g)
        if p is not None: assert valid(g,p)
        tally['connected']+=1
        if p is None: tally['no_path']+=1
        if t<=k+2 and new(n,k):
            tally['headline']+=1
            assert p is not None
        if star<=k+1 and new(n,k):
            tally['star']+=1
            assert p is not None
        if alpha<=k+1: assert p is not None
    assert tally['no_path'] and tally['headline']
    print('atlas',tally,flush=True)

def boundary():
    # First 10 vertices independent, then a 3-clique and 8 independent vertices.
    g=nx.Graph()
    I=range(10); L=range(10,13); H=range(13,21)
    g.add_edges_from(combinations(L,2))
    g.add_edges_from((l,i) for l in L for i in range(4))
    g.add_edges_from((h,i) for h in H for i in I if i!=(h-13)%3)
    g.add_edges_from((l,h) for l in L for h in H)
    p=path(g)
    v=invariants(g)
    print('boundary invariants',v,'path',p,flush=True)
    assert v==(8,10,10,9) and nx.node_connectivity(g)==8
    assert len(max(nx.find_cliques(nx.complement(g)),key=len))==10
    assert nx.is_isomorphic(g.subgraph([0,1,13,14]),nx.disjoint_union(nx.path_graph(2),nx.path_graph(2)))
    assert nx.is_tree(g.subgraph(set(g[13])&set(I)|{13}))
    assert valid(g,p) and not valid(g,p[1:]) and not valid(g,p[:-1]+(p[0],))
    assert new(21,8) and not old(21,8) and not new(22,8) and old(20,8)
    assert 8*len(g)==19*v[0]+16
    mu=len(g)-len(I)-v[0]
    assert {q for q in (*L,*H) if len(set(g[q])&set(I))<=mu+1}==set(L)
    assert len(I)-len(H)-1==1
    assert 2*len(L)<=v[0]

def split():
    I=range(26); L=range(26,39); H=range(39,59); Q=range(26,59)
    g=nx.Graph()
    g.add_edges_from(combinations(Q,2))
    g.add_edges_from((l,(2*(l-26)+j)%26) for l in L for j in range(10))
    g.add_edges_from((h,i) for h in H for i in I if i!=h-39)
    N={v:set(g[v])&set(I) for v in Q}
    # An induced tree uses at most 2 clique vertices, with exclusive leaves if 2.
    t=max(max(len(s)+1 for s in N.values()),max(2+len(N[u]^N[v]) for u,v in combinations(Q,2)))
    k=nx.node_connectivity(g)
    assert k==min(g.degree[i] for i in I)==24
    assert t==26 and 8*len(g)==19*k+16 and not old(len(g),k)
    assert all(N.values()) # any independent set using a clique vertex has size <= 26
    assert {q for q in Q if len(N[q])<=len(Q)-k+1}==set(L)
    assert 2*len(L)>k and len(I)-len(H)-1==5
    # Find alternating gaps in the fixed ordering of I, then append the unused clique.
    b=nx.Graph()
    b.add_edges_from((i,q) for i in range(25) for q in Q if {i,i+1}<=N[q])
    match=nx.bipartite.maximum_matching(b,top_nodes=set(range(25)))
    p=[z for i in range(25) for z in (i,match[i])]+[25]
    rest=set(Q)-set(p)
    v=next(q for q in rest if 25 in N[q])
    p+=[v]+sorted(rest-{v})
    assert valid(g,p) and not valid(g,p[::-1][1:])
    print('split',k,t,'path',p,flush=True)

def blocks():
    # Five missing 4-by-4 blocks and one internal edge on the right.
    g=nx.Graph()
    I=range(20); Q=range(20,40)
    g.add_edges_from((i,q) for i in I for q in Q if i//4!=(q-20)//4)
    g.add_edge(20,24)
    assert nx.node_connectivity(g)==16 and min(dict(g.degree()).values())==16
    assert all(len(set(g[x])&set(O))==16 for S,O in [(I,Q),(Q,I)] for x in S)
    assert all(len(set(O)-(set(g[x])&set(g[y])))<=8 for S,O in [(I,Q),(Q,I)] for x,y in combinations(S,2))
    assert nx.is_tree(g.subgraph({0,*g[0],20})) and len({0,*g[0],20})==18
    assert max(g.degree[x]+g.degree[y] for x,y in nx.non_edges(g))<39
    assert nx.is_isomorphic(g.subgraph([1,5,21,25]),nx.disjoint_union(nx.path_graph(2),nx.path_graph(2)))
    assert nx.is_isomorphic(g.subgraph([9,20,24]),nx.complete_graph(3))
    p=[x for i in I for x in (i,20+(i+5)%20)]
    assert valid(g,p)
    bad=p.copy()
    bad[1],bad[-9]=bad[-9],bad[1]
    assert set(bad)==set(g) and not valid(g,bad)
    assert 8*len(g)==19*16+16 and not old(len(g),16)
    print('blocks n=40 verified',flush=True)

if __name__=='__main__':
    test_small()
    boundary()
    split()
    blocks()
    print('PASS')