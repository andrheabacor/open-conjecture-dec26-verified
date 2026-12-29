import sys,networkx as nx
E=[tuple(l.split()) for l in open(sys.argv[1]) if len(l.split())==2]
G=nx.Graph(e for e in E if e[0]!=e[1]); print('vertices',len(G),'edges',G.number_of_edges())
B=[G.subgraph(b) for b in nx.biconnected_components(G) if len(b)>2]; print('nontrivial block sizes',[len(b) for b in B])
for b in B: print('block vertices with 3 or more degree-2 neighbours (each forces an edge of a Hamilton cycle):',[(v,b.degree(v),sum(b.degree(u)==2 for u in b[v])) for v in b if sum(b.degree(u)==2 for u in b[v])>2])
C=nx.cycle_graph(6); print('control C6 forced vertices:',[v for v in C if sum(C.degree(u)==2 for u in C[v])>2])
