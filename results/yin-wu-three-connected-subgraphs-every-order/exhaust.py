"""Enumerate the complements at the stronger bound through n = 10."""
from itertools import combinations
from pathlib import Path
exec((Path(__file__).with_name('controls.py')).read_text().split('\ncontrol()\n')[0])
def components(n,maxdeg,prev=(0,0)):
    # Graphs of maximum degree <= 2 are disjoint paths, cycles and isolated vertices.
    if n==0:
        yield []
    else:
        for k in range(1,n+1):
            for cycle in (0,1):
                if cycle and k<3:continue
                if (k,cycle)<prev or min(2,k-1)>maxdeg:continue
                for rest in components(n-k,maxdeg,(k,cycle)):
                    yield [(k,cycle)]+rest
def test(n):
    full=bit(n)-1
    E=set(combinations(range(n),2))
    d=(n+4)//2
    assert n-1-d in range(3)
    total=0
    for parts in components(n,n-1-d):
        idx=0
        edges=E.copy()
        for k,cycle in parts:
            for i in range(idx,idx+k-1):edges.remove((i,i+1))
            if cycle:edges.remove((idx,idx+k-1))
            idx+=k
        a=graph(n,edges)
        assert delta(a)>=d
        covered=set()
        # Downward dynamic programming. A subset qualifies only if it is robust
        # and contains a one-step path of robust supersets up to the whole graph.
        longer=set()
        for k in reversed(range(5,n+1)):
            here=set()
            for z in combinations(range(n),k):
                s=mask(z)
                if not three(a,s):continue
                assert s==full or any(s|bit(x) in longer for x in bits(full^s))
                here.add(s)
                if k==5:covered.update(set(combinations(z,2))&edges)
            assert here
            longer=here
        assert covered==edges
        total+=1
    assert total
    print('order',n,'component multisets',total,'all edges and every robust start passed')
for n in range(5,11):test(n)
# A wheel subgraph can include any prescribed existing edge in a robust five-set.
pairs=set(combinations(range(5),2))
for n in range(1024):
    edges={e for i,e in enumerate(sorted(pairs)) if n&bit(i)}
    a=graph(5,edges)
    wheels=[pairs-{e,f} for e,f in combinations(sorted(pairs),2) if set(e).isdisjoint(f) and pairs-{e,f}<=edges]
    assert three(a,31)==bool(wheels)
    if wheels: assert set.union(*wheels)==edges
print('all five-vertex graphs checked for wheel equivalence including each edge')
for n in range(7,2000):
    m=(n+3)//4
    r=4*m-n
    d=threshold(n)
    assert d==2*m+2-r
    def ramsey(t):
        return 2*t+(-1 if t%2 else 1)
    assert ramsey(n-d+1)<=n<ramsey(n-(d-1)+1)
print('star-wheel Ramsey translation passed on both sides of each tested threshold')
