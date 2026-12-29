"""Python 3, no external dependencies. d = D-1, D >= 2."""
from itertools import combinations, product
from fractions import Fraction as Q
from math import ceil
def K(D):
    return D+(D-1)*(2*D-2+D//2)//D
def sign(x):return (x>0)-(x<0)
assert [K(i) for i in range(2,12)]==[3,6,10,13,16,19,23,26,30,33]
for D in range(2,10001):
    d=D-1
    k=K(D)
    b=2*d+D//2
    assert D*(k-1-d)<=d*b<D*(k-d)
    assert k<=7*d//2<4*d<16*D<64*D
    assert k<ceil(Q(481,50)*d)
    assert k==([0,0,3,6,10,13][D] if D<6 else ceil(Q(7,2)*d)-2)
    for rate in (Q('3.74'),Q('3.569'),Q('3.568161')):
        assert k<ceil(rate*d)
    assert sign(3569*d//1000-k)==(0 if D in [2,4] else 1)
    assert sign(ceil(Q('3.142')*d)+1-k)==(1 if D<=7 or D==9 else 0 if D in (8,10,11) else -1)
    for c in ('3.048','3.047766084','3.0477660838335740'):
        assert sign(ceil(Q(c)*d)+1-k)==(1 if D<=7 else 0 if D<=9 else -1)
    assert sign(2*D-1-k)==(0 if D==2 else -1)
    assert sign(2*D-k)==(1 if D==2 else 0 if D==3 else -1)
for d in range(1,201):
    for z in range(1,d+2):
        u=d+1-z
        c=min(d,u*d//z)
        assert z+c<=d+(d+1)//2
        assert c==d or z*(c+1)>u*d
assert 4+4>4+5//2 and 4*4>1*4 # dropping capacity would fail
print('degree and capacity checks passed')
def valid(edges,C,L):
    if set(C)!=set(edges) or any(x not in L[e] for e,x in C.items()):return False
    for e,f in combinations(edges,2):
        if C[e]==C[f] and set(e)&set(f):return False
    for a,b in combinations(set(C.values()),2):
        adj={}
        for (x,y),i in C.items():
            if i in (a,b):
                adj.setdefault(x,set()).add(y)
                adj.setdefault(y,set()).add(x)
        # Peel leaves. A nonempty 2-core in a finite graph contains a cycle.
        while adj:
            v=next((v for v in adj if len(adj[v])<2),None)
            if v is None:return False
            for t in adj.pop(v):adj[t].remove(v)
    return True
def extend(C,new,L):
    assert valid(C,C,L)
    if not new:return C
    e,*rest=new
    for i in sorted(L[e]):
        cc={**C,e:i}
        if valid(cc,cc,L):
            ans=extend(cc,rest,L)
            if ans is not None:return ans
    return None
cycle=[(0,1),(1,2),(2,3),(0,3)]
L={e:set(range(3)) for e in cycle}
assert not valid(cycle,dict(zip(cycle,[0,1,0,1])),L)
assert not valid(cycle,dict(zip(cycle,[0,0,1,2])),L)
good=dict(zip(cycle,[0,1,0,2]))
assert valid(cycle,good,L)
assert not valid(cycle,{cycle[0]:0},L)
assert not valid(cycle,good,{**L,cycle[0]:{1,2}})
assert valid([],{},{});assert not valid([],good,L)
old={(1,2):1,(2,3):0}
assert extend(old,[(0,1),(0,3)],{e:{0,1} for e in cycle}) is None
assert extend(old,[(0,1),(0,3)],L) is not None
counts=[0,0]
for mask in range(64):
    E=[e for i,e in enumerate(combinations(range(4),2)) if mask>>i&1]
    D=max(2,max(sum(v in e for e in E) for v in range(4)))
    new=[e for e in E if 0 in e]
    base=[e for e in E if e not in new]
    for cols in product(range(3),repeat=len(base)):
        C=dict(zip(base,cols))
        oldlists={e:{x} for e,x in C.items()}
        if not valid(base,C,oldlists):continue
        for t in range(2):
            lists={**oldlists,**{e:set(range(K(D)+t))-{e[1]%(K(D)+1)} if t else set(range(K(D))) for e in new}}
            out=extend(C,new,lists)
            assert out is not None and C.items()<=out.items() and valid(E,out,lists)
            counts[t]+=1
print('4-vertex extension tests by palette type',counts)
for D in (5,7,9,12):
    C={}; L={}
    for u in range(1,D+1):
        new=[(i,u) for i in range(u)]
        for i,e in enumerate(new):
            L[e]=set(range(K(D)+1))-{(u+3*i)%(K(D)+1)}
        old=C
        C=extend(C,new,L)
        assert old.items()<=C.items() and valid(list(combinations(range(u+1),2)),C,L)
print('complete graph and rejection controls passed')
# Further comparisons with the quadratic bound and a preceding star criterion.
for D in range(2,10001):
    d=D-1
    k=K(D)
    assert sign(D*d+1-k)==(0 if D==2 else 1)
    assert sign(3142*d//1000+1-k)==(1 if D<=3 else 0 if D in (4,5,6,7,9) else -1)
    assert (2*k*d*d<D*(k-d)**2)==(D in [2,4])
    assert not 2*(k-1)*d*d<D*(k-1-d)**2
    for eps in [Q(k+1,D)-1,Q(k,D)-1,Q(1)]:
        assert (k<(1+eps)*D//1)==(eps>=Q(k+1,D)-1)
print('additional formula checks passed')
