"""Independent check of the common-addend system, written from the definition only (bitmask search).
Bit x of a mask = point x. z serves shift c iff some x has x, x+z+c in [1,N], both of the colour of z."""
import sys, random, time
from itertools import combinations, product
def serves(S,z,C):
    for c in C:
        d=z+c
        if not (S&(S>>d) if d>=0 else S&(S>>-d)): return False
    return True
def has_z(S,C,N): return any(S>>z&1 and serves(S,z,C) for z in range(1,N+1))
def literal(col,C,N):
    """word-for-word definition, no masks"""
    for z in range(1,N+1):
        if all(any(1<=x+z+c<=N and col[x]==col[z]==col[x+z+c] for x in range(1,N+1)) for c in C): return z
    return None
def avoid(C,N):
    """an avoiding colouring (mask of class A) or None. Solutions inside a prefix persist, so prune on them."""
    st=[(1,2,0)]                       # point 1 in class A by symmetry
    while st:
        n,A,B=st.pop()
        S=A if A>>n&1 else B           # only the class that just grew can have gained a solution
        if has_z(S,C,n): continue
        if n==N: return A
        st.append((n+1,A|1<<n+1,B)); st.append((n+1,A,B|1<<n+1))
    return None
def rado(C,cap):
    for N in range(1,cap+1):
        A=avoid(C,N)
        if A is None: return N
        assert literal([None]+[A>>i&1 for i in range(1,N+1)],C,N) is None
    return None
def pv(c,k):
    if c>=-k-2: return 4*k+5
    if c>=-3*k-4: return 4*k+5+3*((-k-2-c)//2)
    return 2*k+2-c
t=time.time(); mode=sys.argv[1]
if mode=='self':     # masks and pruning against the literal definition on every colouring, small N
    n=0
    for C in ([0],[1,-1],[1,-3],[1,-5],[2,0],[2,-4],[2,0,-2,-4],[0,1],[-1],[-2,0],[1,-1,-3]):
        for N in range(1,12):
            ex=any(literal((None,)+w,C,N) is None for w in product((0,1),repeat=N)); n+=1
            assert ex==(avoid(C,N) is not None),(C,N)
    print('search = literal definition on',n,'(C,N) cases')
if mode=='A':        # Theorem A: EVERY subset of the range that contains k
    for k in range(-1,int(sys.argv[2])+1):
        R=list(range(k-2,-k-3,-2)); vals={}
        for r in range(len(R)+1):
            for sub in combinations(R,r):
                v=rado([k,*sub],4*k+9); vals[v]=vals.get(v,0)+1
        print('k',k,'formula',4*k+5,'values over all subsets',vals,round(time.time()-t,1),flush=True)
if mode=='B':
    bad=n=0
    for k in range(-1,int(sys.argv[2])+1):
        L=[]
        for c in range(k,-5*k-14,-2):
            v=rado([c,k],60); n+=1; bad+=v!=pv(c,k); L.append((c,v))
        print('k',k,L,round(time.time()-t,1),flush=True)
    print('pairs',n,'mismatches',bad)
if mode=='C':        # controls: sets with a shift below the range; opposite parity; wrong formulas
    random.seed(5); n=0
    for k in range(-1,4):
        for _ in range(12):
            low=-k-2-2*random.randint(1,5); mid=[c for c in range(k-2,low,-2) if random.random()<.5]
            assert avoid([k,low,*mid],4*k+5) is not None; n+=1
    print('sets with a shift below -k-2, not forced at 4k+5:',n)
    print('opposite parity avoidable at N=40:',[avoid(C,40) is not None for C in ([1,0],[2,-1],[3,-6,1],[0,-1])])
    print('published S2:',{(c,k):rado([c,k],30) for c,k in((0,2),(1,3),(-1,1),(0,0),(-1,3))})
if mode=='T':        # triviality probe: does serving the two extreme shifts imply serving the whole range?
    for k in range(1,5):
        N=4*k+5; full=list(range(-k-2,k+1,2)); a=b=0; ex=None; onlyz=0
        for _ in range(60000):
            m=random.getrandbits(N)<<1; Fm=(2<<N)-2; good=False; e2=False
            for z in range(1,N+1):
                S=m if m>>z&1 else Fm^m
                if serves(S,z,[-k-2,k]):
                    a+=1
                    if serves(S,z,full): good=True
                    else: b+=1; ex=ex or (bin(m),z)
            assert good
        print('k',k,'z serving both extremes',a,'of which failing a middle shift',b,ex)
if mode=='F':        # full range only, larger k
    for k in range(7,int(sys.argv[2])+1):
        C=list(range(k,-k-3,-2)); a=avoid(C,4*k+4) is not None; b=avoid(C,4*k+5) is None
        e=avoid(C+[-k-4],4*k+5) is not None
        print('k',k,'avoidable at 4k+4:',a,' forced at 4k+5:',b,' with -k-4 added avoidable at 4k+5:',e,round(time.time()-t,1),flush=True)
