"""Independent graph check from the paper, with no third-party imports."""
from collections import Counter
from itertools import combinations, permutations, product, pairwise
from math import factorial

def key(a,b):
    return tuple(sorted((a,b)))

def edges(vertices,adjacent):
    return tuple(key(a,b) for a,b in combinations(vertices,2) if adjacent(a,b))

def cycle(n):
    return edges(range(n),lambda a,b:(a-b)%n in (1,n-1))

def paths(E,k):
    """List oriented simple vertex paths before looking at any order."""
    near={}
    for a,b in E:
        near.setdefault(a,[]).append(b)
        near.setdefault(b,[]).append(a)
    def grow(p):
        if len(p)==k+1:
            yield p
        else:
            for v in near[p[-1]]:
                if v not in p:
                    yield from grow(p+(v,))
    for v in near:
        yield from grow((v,))

def walk(p):
    return tuple(key(a,b) for a,b in pairwise(p))

def rank(order):
    return {e:i for i,e in enumerate(order,1)}

def rises(p,weights):
    return all(a<b for a,b in pairwise(map(weights.get,walk(p))))

def counts(E,order,limit):
    assert Counter(E)==Counter(order)
    w=rank(order)
    return [sum(rises(p,w) for p in paths(E,k)) for k in range(1,limit+1)]

def test_length(E,order,k):
    c=counts(E,order,k+1)
    assert c[k-1]>0 and c[k]==0, c
    p=next(p for p in paths(E,k) if rises(p,rank(order)))
    print('counts',c,'witness',p,'labels',list(map(rank(order).get,walk(p))))

def optimum(E,order,k):
    hist=Counter()
    catalogue=[list(map(walk,paths(E,i))) for i in range(1,len(E))]
    for s in permutations(E):
        w=rank(s)
        longest=max(i for i,P in enumerate(catalogue,1)
                    if any(list(map(w.get,p))==sorted(map(w.get,p)) for p in P))
        hist[longest]+=1
    assert sum(hist.values())==factorial(len(E)) and min(hist)==k
    print('factor length histogram',dict(hist))
    test_length(E,order,k)

G,H=cycle(3),cycle(5)
V=tuple(product(range(3),range(5)))
E=edges(V,lambda a,b: (a[0]==b[0] and key(a[1],b[1]) in H) or
                       (a[1]==b[1] and key(a[0],b[0]) in G))
# Input ranks on edges 01,12,...,(n-1)0 around the cycles.
def factor(r):
    n=len(r)
    return tuple(key(i,(i+1)%n) for i in sorted(range(n),key=r.__getitem__))
g,h=factor([1,2,3]),factor([1,3,2,5,4])
# Definition 17, with descending vertex enumerations, all ranks one-based.
def original(e):
    (x,y),(u,v)=e
    if y==v: return (4-y)*3+rank(g)[key(x,u)]
    return 15+3*(rank(h)[key(y,v)]-1)+(3-x)
AB=tuple(sorted(E,key=original))
A,B=AB[:15],AB[15:]
# New positions indexed by the original ranks, not a concatenation algorithm.
slots=(10,11,15,16,17,18,22,23,24,25,26,27,28,29,30,
       1,2,3,4,5,6,7,8,9,12,13,14,19,20,21)
mixed=tuple(sorted(E,key=lambda e:slots[original(e)-1]))
def valid(order):
    return Counter(order)==Counter(E) and all(tuple(e for e in order if e in block)==block for block in (A,B))

if __name__=='__main__':
    assert len(V)==15 and len(E)==len(set(E))==30 and set(Counter(v for e in E for v in e).values())=={4}
    assert tuple(map(original,AB))==tuple(range(1,31))==tuple(sorted(slots))
    assert all(key(*e) in G for e in [(0,1),(1,2),(2,0)])
    assert valid(AB) and valid(mixed)
    assert not valid(mixed[:-1]) and not valid(mixed[:1]*2+mixed[2:])
    assert not valid(mixed[1::-1]+mixed[2:])
    # Traversing a stored edge backwards is essential. Repeated vertices are illegal.
    assert rises((1,2,0),rank(g)) and not rises((0,2,1),rank(g))
    assert rises((0,1,2,0),rank(g)) and not list(paths(G,3))
    assert not rises((0,1,2,3),rank(h))
    optimum(G,g,2)
    optimum(H,h,3)
    print('concatenated');test_length(E,AB,5)
    print('shuffled');test_length(E,mixed,4)
    # Valid but ineffective shuffle, despite both projections being intact.
    bad=B[:1]+A+B[1:]
    assert valid(bad) and any(rises(p,rank(bad)) for p in paths(E,5))
    print('All controls passed')
