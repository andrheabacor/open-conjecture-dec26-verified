"""Independent audit check, written from the definitions (own code; not the author's check.py).
Part A: all graphs with <= 7 vertices (networkx atlas): literal K4-minor test (4 disjoint connected
sets, pairwise joined) against series-parallel reduction, and spectrum from literal components.
Part B: every subcubic K4-minor-free graph up to isomorphism with <= N vertices, grown by adding a
vertex of degree <= 2 (each non-empty such graph has one). Part C: larger random ones."""
import sys, random, itertools, collections, time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
def valid(G, black):                       # literal: monochromatic components have <= 2 vertices
    H = nx.Graph(); H.add_nodes_from(G); H.add_edges_from((u,v) for u,v in G.edges if (u in black)==(v in black))
    return all(len(c) <= 2 for c in nx.connected_components(H))
def spec_literal(G):
    V = list(G); return {k for k in range(len(V)+1) if any(valid(G,set(B)) for B in itertools.combinations(V,k))}
def spec(G):                               # backtracking on "at most one like neighbour"
    order = [v for c in nx.connected_components(G) for v in nx.bfs_tree(G, next(iter(c)))]
    back = {v:[u for u in G[v] if order.index(u) < order.index(v)] for v in order}
    out=set(); col={}; like=dict.fromkeys(order,0); n=len(order)
    def go(i,b):
        if i==n: out.add(b); return
        v=order[i]
        for c in (0,1):
            s=[u for u in back[v] if col[u]==c]
            if len(s)>1 or any(like[u] for u in s): continue
            for u in s: like[u]+=1
            like[v]=len(s); col[v]=c; go(i+1,b+c)
            for u in s: like[u]-=1
            like[v]=0; del col[v]
    go(0,0); return out
def k4_literal(G):
    V=list(G); n=len(V); A=[sum(1<<V.index(w) for w in G[v]) for v in V]
    def conn(m):
        r=m&-m
        while True:
            t=r
            for i in range(n):
                if r>>i&1: t|=A[i]&m
            if t==r: return r==m
            r=t
    C=[m for m in range(1,1<<n) if conn(m)]
    nb={m:__import__('functools').reduce(lambda x,i:x|(A[i] if m>>i&1 else 0),range(n),0) for m in C}
    def ext(ch,k,start):
        if k==4: return True
        for i in range(start,len(C)):
            m=C[i]
            if all(not m&x and nb[x]&m for x in ch) and ext(ch+[m],k+1,i+1): return True
        return False
    return ext([],0,0)
def k4free(G):
    H=nx.Graph(G); st=list(H)
    while st:
        v=st.pop()
        if v in H and H.degree(v)<=2:
            nb=list(H[v]); H.remove_node(v)
            if len(nb)==2: H.add_edge(*nb)
            st+=nb
    return len(H)==0
gap=lambda S: max(S)-min(S)+1!=len(S)
def ctrl():
    P=nx.petersen_graph(); assert spec(P)=={4,6} and spec_literal(P)=={4,6} and gap({4,6}) and not k4free(P)
    K=nx.star_graph(5); assert spec_literal(K)==spec(K)=={1,2,4,5} and k4free(K)
    for G,w in [(nx.complete_graph(4),True),(nx.wheel_graph(6),True),(nx.complete_bipartite_graph(3,3),True),(nx.circular_ladder_graph(3),True),(nx.complete_bipartite_graph(2,4),False),(nx.ladder_graph(3),False),(nx.path_graph(6),False)]:
        assert k4_literal(G)==w and k4free(G)==(not w)
    print('controls ok: Petersen {4,6} is a gap and has the minor; K_{1,5} is K4-minor-free of degree 5 with a gap {1,2,4,5}; 7 minor tests')
def partA():
    c=collections.Counter()
    for G in graph_atlas_g():
        if len(G)==0: continue
        f=k4free(G); assert f==(not k4_literal(G)); c['atlas']+=1
        sub=max(dict(G.degree).values())<=3
        if len(G)<=6 or sub:
            S=spec(G); assert S==spec_literal(G); c['spec']+=1
        if sub and f: assert S and not gap(S) and len(G)//2 in S; c['class n=%d'%len(G)]+=1
        if sub and not f: c['subcubic with minor']+=1; c['..with gap']+=gap(S)
    print(dict(c))
def partB(N):
    lev=[nx.empty_graph(1)]; print('n=1: 1')
    for n in range(2,N+1):
        b=collections.defaultdict(list); t=0
        for G in lev:
            low=[v for v in G if G.degree(v)<=2]
            for k in (0,1,2):
                for s in itertools.combinations(low,k):
                    H=G.copy(); H.add_node(n-1); H.add_edges_from((n-1,v) for v in s)
                    if not k4free(H): continue
                    d=dict(H.degree); key=nx.weisfeiler_lehman_graph_hash(H,iterations=3)+str(sorted((d[v],nx.triangles(H,v)) for v in H))
                    if any(nx.faster_could_be_isomorphic(H,X) and nx.is_isomorphic(H,X) for X in b[key]): continue
                    b[key].append(H)
        lev=[H for l in b.values() for H in l]; bad=0;conn=0
        for H in lev:
            S=spec(H); bad+=(not S) or gap(S) or (n//2 not in S); conn+=nx.is_connected(H)
        print(f'n={n}: {len(lev)} graphs ({conn} connected), failures {bad}',flush=True)
def partC(T,seed):
    r=random.Random(seed); t=time.time(); c=0; bad=0; m2=0
    while time.time()-t<T:
        n=r.randint(13,20); G=nx.Graph(); G.add_nodes_from(range(n)); E=list(itertools.combinations(range(n),2)); r.shuffle(E)
        for u,v in E:
            if G.degree(u)<3 and G.degree(v)<3:
                G.add_edge(u,v)
                if not k4free(G): G.remove_edge(u,v)
        S=spec(G); c+=1; bad+=(not S) or gap(S) or n//2 not in S; m2+=G.number_of_edges()>n
    print(f'random edge-maximal n=13..20: {c} graphs, {m2} with m>n, failures {bad}')
if __name__=="__main__": ctrl(); partA(); partB(int(sys.argv[1])); partC(int(sys.argv[2]),12345); print('ALL DONE')
