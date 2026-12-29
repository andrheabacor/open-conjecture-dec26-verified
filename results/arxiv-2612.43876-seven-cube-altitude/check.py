"""Independent edge sweep. Run with Python 3.10 or later, assertions enabled."""
from itertools import combinations
V=range(128)
edges=[(a,b) for a,b in combinations(V,2) if (a^b).bit_count()==1]
assert len(edges)==448
classes=[(3,0),(1,1),(2,1),(4,0),(1,0),(3,1),(2,0),(4,1)]
def label(a,b):
    d=(a^b).bit_length()
    other=10 if d in (1,3) else 5
    tier=classes.index((d,(a&other).bit_count()%2)) if d<=4 else d+3
    return 896*tier+128*(d-1)+min(a,b)
pairs=edges+[(b,a) for a,b in edges]
W={e:label(*e) for e in pairs}
def total(L):
    return L.keys()==set(pairs) and all(L[a,b]==L[b,a] for a,b in edges) and len(set(L.values()))==448
def sweep(L,simple=True):
    assert total(L)
    paths={a:[(a,)] for a in V}
    for a,b in sorted(edges,key=L.get):
        olda,oldb=paths[a][:],paths[b][:]
        for source,end in ((olda,b),(oldb,a)):
            for p in source:
                if len(p)<8 and (not simple or end not in p): paths[end].append(p+(end,))
    return [p for ps in paths.values() for p in ps]
def valid(p,L):
    es=list(zip(p,p[1:]))
    return len(p)==len(set(p)) and all(e in L for e in es) and all(L[x]<L[y] for x,y in zip(es,es[1:]))
assert total(W)
for invalid in (W|{(0,1):-1}, W|{(0,1):W[2,3],(1,0):W[2,3]}, {e:w for e,w in W.items() if set(e)!={0,1}}):
    assert not total(invalid)
ps=sweep(W)
assert all(valid(p,W) for p in ps)
six=[p for p in ps if len(p)==7]
assert six and not any(len(p)>=8 for p in ps)
p=six[0]
assert not valid(p[::-1],W)
print('448 edges, 6-edge paths',len(six),'7-edge paths 0, example',p,[W[e] for e in zip(p,p[1:])])
dirorder={(a,b):128*(a^b).bit_length()+min(a,b) for a,b in pairs}
q=next(p for p in sweep(dirorder) if len(p)==8)
assert valid(q,dirorder)
walk=next(p for p in sweep(W,False) if len(p)==8)
assert not valid(walk,W) and len(set(walk))<8
print('Direction order admits',q,'witness admits non-simple walk',walk)
print('PASS. Reversal, duplicate label, missing edge, decreasing and repeated-vertex controls.')
