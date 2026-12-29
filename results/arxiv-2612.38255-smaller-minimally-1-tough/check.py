"""Python 3, standard library only. Direct finite cut checks and incidence checks."""
from itertools import product, combinations
from fractions import Fraction
from math import inf
from collections import defaultdict, Counter

def connect(a,u,v):
    a[u] |= 1 << v
    a[v] |= 1 << u

def graph(n,edges):
    a=[0]*n
    for i,j in edges:
        assert i!=j
        connect(a,i,j)
    return a

def components(a,D):
    left=((1<<len(a))-1)^D
    c=0
    while left:
        c+=1
        front=left&-left
        while front:
            left ^= front
            adj=0
            while front:
                v=front & -front
                adj |= a[v.bit_length()-1]
                front -= v
            front=adj & left
    return c

def cuts(a):
    for d in range(1<<len(a)):
        c=components(a,d)
        if c>=2:yield d.bit_count(),c

def tau(a):
    return min((Fraction(s,c) for s,c in cuts(a)),default=inf)

def report(a):
    k=min((s for s,c in cuts(a)),default=len(a)-1)
    delta=min(x.bit_count() for x in a)
    critical=True
    for i,j in combinations(range(len(a)),2):
        if a[i]>>j&1:
            t=a.copy()
            t[i] ^= 1<<j
            t[j] ^= 1<<i
            critical &= tau(t)<1
    return tau(a),delta,k,critical

def cycle(n):return graph(n,((i,(i+1)%n) for i in range(n)))
assert report(cycle(6))==(1,2,2,True)
assert report(graph(6,product(range(3),range(3,6))))==(1,3,3,False)
assert tau(graph(4,combinations(range(4),2)))==inf
assert tau(graph(4,[(0,1),(0,2),(0,3)]))==Fraction(1,3)
assert tau(graph(4,[(0,1),(2,3)]))==0
assert components(cycle(6),63)==0
print('Cuts: C6, K3,3, K4, K1,3, 2K2 and empty remainder all pass.')

def decode(s):
    chars=[ord(ch)-63 for ch in s]
    n=chars.pop(0)
    assert n==9
    bits=''.join(format(x,'06b') for x in chars)
    edges=[(i,j) for j in range(n) for i in range(j)]
    assert len(edges)==len(bits)
    return graph(n,[e for bit,e in zip(bits,edges) if bit=='1'])

# The five graph6 examples at n=9 in OEIS A366756.
for s in ('H?CidB?','H?Cicr_','H?Ci[b_','H?Ci[^o','H?KqKVO'):
    t,d,k,m=report(decode(s))
    print(s,t,d,k,m)
    assert t==1 and m and d==2

# Two hubs joined by an edge, two four-vertex paths. A nonempty
# subset of the two hubs is attached to EACH position independently.
def expansion(rows):
    def active(row,h):
        seen=[bool(x&h) for x in row]
        return seen[0] or seen[-1] or any(x and y for x,y in zip(seen,seen[1:]))
    return all(sum(active(r,h) for r in rows)>h.bit_count() for h in (1,2))

def small(rows):
    a=graph(10,[(0,1)]+[(u,u+1) for u in (2,3,4,6,7,8)])
    for j,row in enumerate(rows):
        for k,mask in enumerate(row):
            for i in range(2):
                if mask & (1<<i): connect(a,i,2+j*4+k)
    return a

def tough(a):return all(s>=c for s,c in cuts(a))
hist=Counter()
for raw in product((1,2,3),repeat=8):
    rows=(raw[:4],raw[4:])
    a=small(rows)
    assert components(a,3)==2
    ok=tough(a)
    assert ok==expansion(rows)
    hist[ok]+=1
assert min(hist[True],hist[False])>0 and sum(hist.values())==3**8
assert tough(small([(1,2,2,1)]*2)) and not tough(small([(1,1,2,1)]*2))
print('Covered two-hub frames, exact agreement with unit toughness:',hist)

# Independently count the vertex types by disjoint sum, then by balanced blocks.
X=8**7*4*4
Y=8*8**7 + 1024*2*8192 + 2
rows=2*X+2
K=281
def order(k):return X+Y+rows*(2*k+2)
n=37916509290
assert X+Y==rows and order(K)==(2**26+2)*565==n
assert order(280)!=n and n+1!=order(K) and n<152672670150
assert n<10**36+1+2 and not n<(n-2)+2
assert 2*(K+2)<=Y
print('Hubs, paths, vertices per path, order:',X+Y,rows,2*K+2,n)

# One independent 4-by-4 endpoint array. In each direction four
# copies of a line are available. Arrays are disjoint.
def endpointmask(u,v):
    return sum(1<<(4*u+j) for j in range(4)) | sum(1<<(16+4*v+j) for j in range(4))
inc=[endpointmask(u,v) for u,v in product(range(4),repeat=2)]
assert all(x.bit_count()==8 for x in inc)
assert all(sum(m>>p&1 for m in inc)==4 for p in range(32))
unions=[0]*65536
for mask in range(1,len(unions)):
    b=mask & -mask
    unions[mask]=unions[mask-b]|inc[b.bit_length()-1]
assert min(u.bit_count()-i.bit_count() for i,u in enumerate(unions) if i)==7
assert (inc[0]&~1).bit_count()<8
print('Every nonempty endpoint subset in a 4x4 array expands by at least seven.')

# Compatibility and separation are coordinatewise. For each pair of
# layers and coordinate values count the lines through both by enumeration.
codes=list(combinations(range(5),2))[:8]
def marks(a,x):
    return [{(i,j) for i in range(3) for j in range(5)
             if ((x>>i)&1)==b and (j in codes[(x-a)%8])==b} for b in (0,1)]
def all_separate():
    for (a,x),(b,y) in product(product(range(8),repeat=2),repeat=2):
        nr=sum((v+d*a)%8==x and (v+d*b)%8==y for v,d in product(range(8),range(2)))
        left,right=marks(a,x)
        l2,r2=marks(b,y)
        if bool(nr)==bool((left&r2)|(right&l2)):return False
        if a!=b and nr>1:return False
    return True
assert all_separate()
codes[7]=codes[6]
assert not all_separate()
print('4096 layer/coordinate pairs: adjacency vs separation exact, repeated code detected.')

# Each larger layer paired with a given smaller one must use the same
# source and left layer. Compare all 4*8 possibilities of side/index.
def layout(corrupt=False):
    for ix in range(8):
        bins=defaultdict(set)
        for side in range(4):
            for a,b in combinations(range(8),2):
                pos=2*(7*side+a)
                if corrupt and (side,a,b)==(0,1,2):pos=0
                src=(side,(ix-a-1)%8)
                bins[pos].add(((src,a),(src,b)))
        if len(bins)!=28 or sum(map(len,bins.values()))!=112:return False
        for p,pairs in bins.items():
            L,R=map(set,zip(*pairs))
            if len(L)!=1 or set(product(L,R))!=pairs:return False
            if p+1 in bins or p>54:return False
    return True
assert layout() and not layout(True)
assert 8**7*2**7==8*X and 8192**2==rows-2
assert all({(i+a+1)%8 for a in range(7)}==set(range(8))-{i} for i in range(8))
print('All grid placements and source offsets pass. Misplaced pair detected.')

# Analyse all reserved cells, all copies, and every pair of stations.
# A letter that would be adjacent to its own reserved group must be blocked.
locations={g%K for g in range(2**10)}
assert locations==set(range(K))
centers={('grid',j):[57+2*j] for j in range(7*3*5)}
centers.update({('res',j):[2*j+72*c for c in range(3)] for j in range(10+2*13)})
centers.update({('mixed',j):[268+2*j+4*c for c in range(3)] for j in range(2)})
def good(C):
    station=[(x,t[0]) for t,S in C.items() for x in S]
    for (x,a),(y,b) in combinations(station,2):
        if abs(x-y)<=1 and {a,b}!={'grid','res'}:return False
    for x,a in station:
        if not 0<=x<K or abs(x-280)<=1:return False
        if a!='res' and x<=55:return False
    for (kind,j),S in C.items():
        if kind!='grid':
            if len(S)!=3:return False
            blocked={tuple(y for y in S if abs(y-p)<=1) for p in locations}
            if any(not (set(S)-set(a)-set(b)) for a,b in product(blocked,repeat=2)):return False
    return True
assert good(centers)
assert not good(dict(centers,**{})|{('mixed',1):[270,274,279]})
assert not good(centers|{('res',0):[0,72]})
assert not good(centers|{('grid',0):[55]})
print('Physical layout and guard coverage pass. Lost copy, grid and mixed collisions rejected.')
print('PASS')
