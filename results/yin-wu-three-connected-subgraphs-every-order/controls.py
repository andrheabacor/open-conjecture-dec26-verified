"""Independent finite checks. Edges are unordered pairs, connectivity by graph search."""
from itertools import combinations
from math import comb
from random import Random
from functools import lru_cache
def bit(i): return 1<<i
def mask(v): return sum(map(bit,v))
def bits(s):
    while s:
        u=s&-s
        yield u.bit_length()-1
        s-=u
def graph(n,edges):
    adj=[0]*n
    for u,v in edges:
        assert u!=v
        adj[u]|=bit(v)
        adj[v]|=bit(u)
    return adj
def connected(a,s):
    assert s
    seen=front=s&-s
    while front:
        z=front&-front
        front^=z
        new=a[z.bit_length()-1]&s&~seen
        seen|=new
        front|=new
    return seen==s
def three(a,s):
    if s.bit_count()<4: return False
    return all(connected(a,s^mask(D)) for r in range(3) for D in combinations(bits(s),r))
def delta(a): return min(x.bit_count() for x in a)
def threshold(n):return n//2+(2 if n%4 in (0,3) else 1)
def control():
    assert three(graph(4,combinations(range(4),2)),15)
    assert not three(graph(3,combinations(range(3),2)),7)
    assert not three(graph(5,[(x,(x+1)%5) for x in range(5)]),31)
    h=graph(6,[(i,j) for i,j in combinations(range(6),2) if not (i<2 and j>=4)])
    assert delta(h)==3 and not three(h,63)
    pairs=list(combinations(range(5),2))
    for i in range(1<<len(pairs)):
        a=graph(5,[pairs[j] for j in bits(i)])
        assert (delta(a)>=3)==three(a,31)
    print('controls OK, including every labelled five-vertex graph and a two-cut of minimum degree three')
def lower(n):
    p=2*((n+3)//4)
    edges=[(u,v) for u,v in combinations(range(n),2) if u<p<=v or (u%2==0 and v==u+1)]
    a=graph(n,edges)
    assert delta(a)==threshold(n)-1 and three(a,bit(n)-1)
    tested=0
    for five in combinations(range(n),5):
        # To disprove connectivity directly, try deleting the minority shore.
        keep=[v for v in five if v<p]
        if len(keep)<3: keep=[v for v in five if v>=p]
        assert len(keep)>=3 and not connected(a,mask(keep))
        if n<16: assert not three(a,mask(five))
        tested+=1
    assert tested==comb(n,5)
    b=graph(n,edges+[(0,2)])
    assert three(b,mask([0,1,2,p,p+1]))
    print('lower',n,'delta',delta(a),'five-subsets refuted',tested,'one-edge positive control OK',flush=True)
def upper(n,d):
    # Remove edges in shuffled order while respecting the minimum degree.
    pairs=list(combinations(range(n),2))
    Random(573+n*31+d).shuffle(pairs)
    a=graph(n,pairs)
    for x,y in pairs:
        if min(a[x].bit_count(),a[y].bit_count())>d:
            a[x]^=bit(y)
            a[y]^=bit(x)
    assert delta(a)==d and three(a,bit(n)-1)
    @lru_cache(None)
    def isgood(s): return three(a,s)
    def chain(s):
        assert isgood(s)
        while s.bit_count()<n:
            x=next(i for i in bits((bit(n)-1)^s) if (a[i]&s).bit_count()>=3)
            s|=bit(x)
            assert isgood(s)
        assert s==bit(n)-1
    hits=0
    for x,y in pairs:
        if not a[x]&bit(y):continue
        other=[i for i in range(n) if i not in (x,y)]
        seed=next((s for z in combinations(other,3) if all((a[v]&(s:=mask([x,y,*z]))).bit_count()>=3 for v in [x,y,*z])),None)
        if 2*d>=n+3:
            assert seed and isgood(seed)
        if seed:
            hits+=1
            if hits==1:chain(seed)
        if 2*d<n+3 and hits:break
    assert hits and (2*d<n+3 or hits==sum(x.bit_count() for x in a)//2)
    print('upper',n,'delta',d,'edge witnesses checked',hits,'one full chain OK',flush=True)
def stall(n):
    p=(n+1)//2
    q=n-p
    edges=list(combinations(range(p),2))+list(combinations(range(p,n),2))
    for i in range(q):
        edges.extend([(i,p+i),((i+1)%p,p+i)])
    a=graph(n,edges)
    assert delta(a)==threshold(n) and three(a,bit(n)-1)
    s=bit(p)-1
    assert three(a,s) and all(not three(a,s|bit(x)) for x in range(p,n))
    for size in range(5,n+1):
        if size<=p:v=range(size)
        else:
            k=max(5,size-q)
            v=list(range(k))+list(range(p,p+size-k))
        assert len(v)==size and three(a,mask(v))
    print('stall',n,'delta',delta(a),'failed on every extension of first clique but found all orders')
control()
for n in [7,8,11,12,15,16,*range(31,39)]:lower(n)
for n in [5,6,7,8,9,10,11,12,31,32,33,34,35,36]:
    for d in sorted({threshold(n),(n+4)//2}):
        if d>=threshold(n) and (d*2>=n+3 or n>=31):upper(n,d)
for n in [33,34,37,38]:stall(n)
print('PASS')
