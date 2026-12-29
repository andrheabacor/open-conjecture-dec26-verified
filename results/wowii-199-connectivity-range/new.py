"""New range (4e<=k, alpha>=k+2), including graphs in which the two-leaf-star step is unavoidable."""
import random,sys
from core import *
rng=random.Random(20261229)
def tight(k,mu,rng):
    """I: k+2 vertices; Q=M+L, |M|=k, |L|=mu; each M vertex sees k+1 of I; I-degrees >=k.
    alpha=k+2>|M|+1, so a spanning path must join two I vertices through low vertices only."""
    a=k+2;I=range(a);M=range(a,a+k);L=range(a+k,a+k+mu);E=set();miss=[0]*a
    for m in M:
        z=rng.randrange(a);miss[z]+=1
        E|={(i,m) for i in I if i!=z}
    need=[min(miss[i],mu) for i in I]
    if max(miss)>mu: return None
    load={l:0 for l in L}
    for i in I:
        for l in sorted(L,key=lambda l:(load[l],rng.random()))[:need[i]]: E.add((i,l));load[l]+=1
    if max(load.values())>mu+1: return None
    for l in L:
        for l2 in L:
            if l<l2 and rng.random()<rng.choice([0,.5,1]): E.add((l,l2))
    for l in L:
        d=sum(l in e for e in E)
        for m in rng.sample(list(M),min(k,max(0,k-d)+rng.randrange(0,3))): E.add((m,l))
    pm=rng.choice([0,0,.1,.3])
    for x in M:
        for y in M:
            if x<y and rng.random()<pm: E.add((x,y))
    return mk(a+k+mu,E),a,set(L),set(M)
for k,e,mu,N in ((12,3,3,60),(16,4,4,40),(20,5,5,25)):
    good=nop=att=0;rej={'kconn':0,'star':0}
    while good<N and att<4000:
        att+=1;r=tight(k,mu,rng)
        if r is None: continue
        A,a,L,M=r;n=len(A); assert n<=2*k+2+e and 4*e<=k
        if star(A)>k+1: rej['star']+=1;continue
        if not kconn(A,k): rej['kconn']+=1;continue
        good+=1; assert mis(A,(1<<n)-1)>=k+2
        low=[v for v in range(a,n) if bin(A[v]&((1<<a)-1)).count('1')<=mu+1]; assert set(low)==L
        p=hampath_find(A,rng)
        if p is None: nop+=1;print('NOT FOUND',A);continue
        assert okpath(A,p)
        # k+2 vertices of I leave k+1 gaps and |M|=k, so some gap holds only low vertices
        pos=[i for i,v in enumerate(p) if v<a]
        assert any(set(p[i+1:j])<=L for i,j in zip(pos,pos[1:]))
    print(f'k={k} e={e} n={n} attempts={att} hypotheses hold={good} all in the case where the proof uses a two-leaf star, path not found={nop}, rejected={rej}',flush=True)
# negative controls: no path, by the counting argument, confirmed by DP where small
def bip(k):  # K_{k,k+2}: star bound broken by one leaf
    return mk(2*k+2,[(i,k+j) for i in range(k) for j in range(k+2)])
for k in (2,4,8):
    A=bip(k); print('control K_{k,k+2} k',k,'k-conn',kconn(A,k),'star',star(A),'(allowed',k+1,') path', hampath_dp(A) if len(A)<=18 else hampath_find(A,rng,50))
for k in (2,3,4):  # star bound holds, 4e<=k fails: 2k+2 vertices of degree k against 2k of degree k+1
    a=2*k+2;q=2*k
    for _ in range(100000):
        slots=[i for i in range(a) for _ in range(k)];rng.shuffle(slots)
        E={(slots[j],a+j//(k+1)) for j in range(len(slots))}
        if len(E)<a*k: continue
        A=mk(a+q,E)
        if kconn(A,k): break
    else: print('none',k);continue
    print('control n=4k+2 k',k,'n',len(A),'k-conn True star',star(A),'path',hampath_dp(A))
# self test of kconn against the definition
ok=0
for _ in range(400):
    n=rng.randrange(3,9);p=rng.random();A=mk(n,[(i,j) for i in range(n) for j in range(i) if rng.random()<p])
    kk=kappa_def(A)
    for k in range(1,n): assert kconn(A,k)==(k<=kk),(A,k,kk)
    assert star(A)==max(max((bin(S).count('1') for S in range(1<<n) if S&~A[v]==0 and all(A[u]&S==0 for u in bits(S))),default=0) for v in range(n))
    ok+=1
print('self test of kconn and star vs definition:',ok,'graphs')
