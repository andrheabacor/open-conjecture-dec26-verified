"""Independent checks using the one-based parity classes of Theorem 15."""
from itertools import product, combinations
from random import Random
from collections import Counter
from math import ceil,log2
def cube(n):
    bits={sum(b*(2**i) for i,b in enumerate(x)):x for x in product(range(2),repeat=n)}
    edges={}
    adj={v:set() for v in bits}
    for u,v in combinations(sorted(bits),2):
        diff=[i+1 for i,(x,y) in enumerate(zip(bits[u],bits[v])) if x!=y]
        if len(diff)==1:
            edges[u,v]=diff[0]
            adj[u].add(v)
            adj[v].add(u)
    return bits,edges,adj
def order(bits,edges):
    sequence=[(3,0),(1,1),(2,1),(4,0),(1,0),(3,1),(2,0),(4,1),(5,0),(6,0)]
    def tier(v,d):
        group=[2,4] if d in (1,3) else [1,3] if d in (2,4) else []
        return sequence.index((d,sum(bits[v][i-1] for i in group)%2))
    labels={}
    for (v,w),d in edges.items():
        assert tier(v,d)==tier(w,d)
        labels[v,w]=384*tier(v,d)+64*(d-1)+v
    return labels
def valid(edges,L):
    return L.keys()==edges.keys() and len(set(L.values()))==len(edges)
def increasing(path,L):
    ranks=[L[tuple(sorted(e))] for e in zip(path,path[1:])]
    return len(set(path))==len(path) and all(a<b for a,b in zip(ranks,ranks[1:]))
def scan(adj,L):
    counts=Counter()
    longest=[]
    def grow(path,prev):
        nonlocal longest
        counts[len(path)-1]+=1
        if len(path)>len(longest): longest=path
        u=path[-1]
        for w in adj[u]:
            if w not in path:
                rank=L[min(u,w),max(u,w)]
                if rank>prev:grow(path+[w],rank)
    for start in adj:grow([start],-1)
    assert increasing(longest,L) and not increasing(longest[::-1],L)
    return counts,longest
for n in [4,5,6]:
    bits,E,A=cube(n)
    L=order(bits,E)
    assert valid(E,L)
    counts,p=scan(A,L)
    assert max(counts)==n-1 and counts[n]==0
    control={e:t for t,e in enumerate(sorted(E,key=E.get))}
    assert max(scan(A,control)[0])==n
    print('dimension',n,'counts',counts,'longest',p,'direction control',n)
assert len(bits)==64 and len(E)==192 and all(len(x)==6 for x in A.values())
bad=L.copy()
bad[0,1]=L[0,2]
assert not valid(E,bad)
del bad[0,1]
assert not valid(E,bad)
trail=[0,4,5,7,6,4,12]
front=[tuple(sorted(e)) for e in zip(trail,trail[1:])]
T={e:i for i,e in enumerate(front+sorted(E.keys()-set(front)))}
assert valid(E,T) and [T[e] for e in front]==list(range(6))
assert not increasing(trail[:6],T) and not increasing(trail[1:],T)
rng=Random(261243876)
for _ in range(32):
    R=dict(zip(E,rng.sample(range(len(E)),len(E))))
    assert max(scan(A,R)[0])>=5
print('32 seeded permutations, reversed paths, missing and duplicate ranks, square trail controls passed')
# Translation by a cube vertex is an automorphism, so fix one vertex at zero.
def zeta(k):
    return max(sum(e in E for e in combinations((0,)+s,2)) for s in combinations(range(1,64),k-1))
z4,z5=zeta(4),zeta(5)
assert (z4,z5)==(4,5)
assert 2*z4-4+1<6 and not 2*z5-5+1<6
assert ceil(6/log2(6))==3 and ceil(3*6/4)==5
print('induced maxima',z4,z5,'strict criterion passes k=4, fails k=5')
# Test the no-backtrack and distinct-middle-direction condition on all direction words.
def check_word(ds):
    path=[0]
    for d in ds:
        path.append(next(w for w in A[path[-1]] if E[tuple(sorted((path[-1],w)))]==d))
    return len(set(path))==6
assert all(check_word(ds) for ds in product(range(1,7),repeat=5)
           if all(x!=y for x,y in zip(ds,ds[1:])) and ds[1]!=ds[3])
assert not check_word((1,2,3,2,3)) and check_word((1,2,3,4,5))
print('all middle-direction checks passed')
