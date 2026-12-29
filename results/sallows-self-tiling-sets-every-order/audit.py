"""Independent audit of the piece sets in PmP08.lean, from the definition only.
The PIECES are rebuilt from the numbers in the file (orders 4..128) or from the formula (n>=129). The file's placements are
NOT used: placements are searched for here, then every enlarged piece is painted cell by cell.
Coordinates: a cell is [i,i+1] x [j,j+1]/sqrt n.  Enlarged by sqrt n and with the axes swapped, cell (i,j) becomes column j,
rows n*i..n*i+n-1.
Non-congruence: trace and determinant of the exact second central moments, which every isometry (any angle, any
flip) preserves; equal values go to a direct comparison."""
import re,sys,time
from fractions import Fraction as F
from collections import Counter
import numpy as np
T=open(sys.argv[1],encoding='utf8').read()
nums=lambda s:[int(x,0) for x in re.findall(r'0x[0-9a-f]+|\d+',s)]
JS=lambda n,t,u:{(0,j) for j in range(n-t)}|{(1,j) for j in range(u,u+t)}
TS=lambda n,t,u:{(0,j) for j in range(t)}|{(1,j) for j in range(n-t-u)}|{(2,j) for j in range(u)}
def pieces(n):
    """-> list of cell sets, list of groups (lists of piece numbers) or None"""
    if n<10:
        m=re.search(rf'packCheck {n} (\d+) \[([^\]]*)\]',T); k=int(m[1])
        return [{(N>>12*i&63,N>>12*i+6&63) for i in range(k)} for N in nums(m[2])],None
    m=re.search(rf': cert {n} ([^=]*)=',T)
    if m:
        k,p,M,G,D,O=nums(m[1]); sz=[M>>4*g&15 for g in range(k)]; gr=[G>>3*q&7 for q in range(n)]; P=[]
        for q in range(n):
            s=set()
            for g in range(k):
                w=D>>10*(k*q+g)&1023
                b={(w&15,(w>>4)+t) for t in range(sz[g])}; assert not b&s; s|=b
            P.append(s)
        return P,[[q for q in range(n) if gr[q]==g] for g in range(k)]
    a=-n%4;b=(n-3*a)//4
    if n<129:
        N,M=nums(re.search(rf'tabRun {n} \[([^\]]*)\]',T)[1])
        X=[(N>>21*g&127,N>>21*g+7&127,N>>21*g+14&127) for g in range(b)];Y=[(M>>14*g&127,M>>14*g+7&127) for g in range(a)]
    else:
        X=[(1+2*(g%4),b//2+1+g//4,2+2*(g%4)) for g in range(b)];Y=[(9+g,12) for g in range(a)]
    P=[];gs=[]
    for x,y,z in X: gs.append(list(range(len(P),len(P)+4)));P+=[JS(n,4*x,4*y),TS(n,4*x,4*y),TS(n,4*y,4*z),JS(n,4*z,4*y)]
    for t,s in Y: gs.append(list(range(len(P),len(P)+3)));P+=[JS(n,4*t,0),TS(n,4*t,4*s),JS(n,4*s,4*t)]
    return P,gs
def connected(S):
    S=set(S);st=[S.pop()]
    while st:
        x,y=st.pop()
        for c in((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if c in S:S.remove(c);st.append(c)
    return not S
def inv(n,S):
    """integers preserved by every isometry of the plane, for the real region"""
    N=len(S);sx=sum(2*x+1 for x,_ in S);sy=sum(2*y+1 for _,y in S)
    # u=2N*x_centred, v=2N*sqrt(n)*y_centred ; a cell adds its own spread (1/12, 1/(12 n))
    A=B=C=0
    for x,y in S:
        u=N*(2*x+1)-sx;v=N*(2*y+1)-sy;A+=u*u;B+=v*v;C+=u*v
    c=N**3; A3=3*A+c; B3=3*B+c      # Mxx = A3/(12 N^2), Myy = B3/(12 N^2 n), Mxy^2 = C^2/(16 N^4 n)
    return (n*A3+B3, A3*B3-9*C*C)
def canon(S): 
    o=[]
    for sx in(1,-1):
        for sy in(1,-1):
            t=[(sx*x,sy*y) for x,y in S];a=min(t)[0];b=min(y for _,y in t);o.append(tuple(sorted((x-a,y-b) for x,y in t)))
    return min(o)
def span(S): X=[x for x,_ in S];Y=[y for _,y in S];return max(X)+1-min(X),max(Y)+1-min(Y)
def distinct(n,P):
    """returns None if no two congruent. Pairs with equal invariants are decided by comparison under flips; a quarter turn is
    ruled out by the bounding box (h'^2=n w^2 and h^2=n w'^2 is necessary), else by drawing on a common square grid"""
    d={}
    for i,S in enumerate(P): d.setdefault(inv(n,S),[]).append(i)
    amb=0
    for v in d.values():
        for a in range(len(v)):
            for b in range(a):
                i,j=v[a],v[b];amb+=1
                if canon(P[i])==canon(P[j]): return 'congruent',i,j
                (w,h),(w2,h2)=span(P[i]),span(P[j])
                if h2*h2==n*w*w and h*h==n*w2*w2:
                    r=int(n**.5+.5);assert r*r==n
                    fi=lambda S:{(x*r+t,y) for x,y in S for t in range(r)}
                    if canon(fi(P[i]))==canon({(y,x) for x,y in fi(P[j])}): return 'quarter turn',i,j
    distinct.amb=amb
def exact(Q,P,idx,limit=3*10**6):
    """search: cover the cell set Q by one flipped/shifted copy of each P[i], i in idx"""
    Q=sorted(Q);num={c:k for k,c in enumerate(Q)};full=(1<<len(Q))-1
    # shapes[i]: the (up to four) flips of P[i], as offsets from the least cell
    shapes={}
    for i in idx:
        f=set()
        for sx in(1,-1):
            for sy in(1,-1):
                t=sorted((sx*x,sy*y) for x,y in P[i]);f.add(tuple((x-t[0][0],y-t[0][1]) for x,y in t))
        shapes[i]=f
    def at(k,used):          # copies whose least cell is Q[k]
        a,b=Q[k]
        for i in idx:
            if i in used: continue
            for t in shapes[i]:
                m=0
                for x,y in t:
                    c=num.get((a+x,b+y))
                    if c is None: break
                    m|=1<<c
                else: yield m,i
    cnt=[0]
    def go(cov,used,out):
        if cov==full: return out if len(out)==len(idx) else None
        cnt[0]+=1
        if cnt[0]>limit: raise TimeoutError
        k=(~cov&(cov+1)).bit_length()-1
        for m,i in at(k,used):
            if not m&cov:
                r=go(cov|m,used|{i},out+[(i,m)])
                if r: return r
    r=go(0,frozenset(),[])
    return r and [(i,[Q[k] for k in range(len(Q)) if m>>k&1]) for i,m in r]
def bars(S,sizes):
    """cut the vertical runs of S into bars, one of each size in the list"""
    runs=[];C={}
    for x,y in S: C.setdefault(x,[]).append(y)
    for x,v in C.items():
        v.sort();s=v[0];p=s
        for y in v[1:]+[None]:
            if y!=p+1 if y is not None else True: runs.append((x,s,p+1-s));s=y
            p=y
    runs.sort(key=lambda r:r[2]);D=Counter(sizes);ks=sorted(D,reverse=True);out=[]
    dead=set()
    def go(r,y,l):
        if l==0:
            if r==len(runs)-1: return True
            return go(r+1,runs[r+1][1],runs[r+1][2])
        st=(r,l,tuple(D[k] for k in ks))
        if st in dead: return False
        for k in ks:
            if D[k] and k<=l:
                D[k]-=1;out.append((k,runs[r][0],y))
                if go(r,y+k,l-k): return True
                D[k]+=1;out.pop()
        dead.add(st);return False
    return out if go(0,runs[0][1],runs[0][2]) else None
def full_check(n,P,gs,literal=True):
    if len(P)!=n: return 'count'
    if len({len(S) for S in P})!=1: return 'area'
    if not all(map(connected,P)): return 'not connected'
    d=distinct(n,P)
    if d: return d
    if gs is None:
        for q in range(n):
            if not exact({(j,n*i+t) for i,j in P[q] for t in range(n)},P,range(n)): return f'no tiling of piece {q}'
        return 'ok'
    assert sorted(sum(gs,[]))==list(range(n))
    R=[exact({(x,y) for x in range(len(g)) for y in range(n)},P,g) for g in gs]
    if not all(R): return 'group rectangle',[len(g) for g,r in zip(gs,R) if not r]
    arr={i:np.array(cs) for r in R for i,cs in r}
    assert all(len(set(map(tuple,a)))==len(a) for a in arr.values())
    ok={i for r in R for i,cs in r if canon(cs)==canon(P[i])}; assert len(ok)==n
    for q in range(n):
        b=bars(P[q],[len(g) for g in gs])
        if not b: return f'bars of piece {q}'
        if literal:
            pool={}
            for g,r in zip(gs,R): pool.setdefault(len(g),[]).append(r)
            H=max(x for x,_ in P[q])+1;W=max(y for _,y in P[q])+1
            pic=np.zeros((W,n*H),int);use=[]
            for k,x,y in b:
                for i,cs in pool[k].pop():
                    use.append(i)
                    a=arr[i];pic[a[:,0]+y,a[:,1]+n*x]+=1   # cells of one copy are distinct
            want=np.zeros_like(pic)
            for i,j in P[q]: want[j,n*i:n*i+n]=1
            if sorted(use)!=list(range(n)) or (pic!=want).any(): return f'paint {q}'
    return 'ok'
if __name__=='__main__':
    if sys.argv[2]=='ctrl':
        for n in(5,7,8,11,16,25,43,49,64,100,144,161):
            P,g=pieces(n);r=[]
            Q=[set(s) for s in P];Q[1]={(9-x,300-y) for x,y in P[0]};r.append(('mirrored duplicate',full_check(n,Q,g)))
            Q=[set(s) for s in P];z=max(Q[2]);Q[2]-={z};Q[2]|={(z[0]+3,z[1])};r.append(('split piece',full_check(n,Q,g)))
            # connected, equal area, but wrong shape: move one end cell elsewhere
            for z in sorted(P[0]):
                for w in sorted({(x+a,y+b) for x,y in P[0] for a,b in((1,0),(-1,0),(0,1),(0,-1))}-P[0]):
                    S=(P[0]-{z})|{w}
                    if connected(S) and canon(S)!=canon(P[0]): break
                else: continue
                break
            Q=[S]+P[1:];r.append(('one cell moved',full_check(n,Q,g)))
            r.append(('all pieces flipped and shifted (must be ok)',full_check(n,[{(20-x,y+3) for x,y in s} for s in P],g)));print(n,r,flush=True)
        # two rectangles that are congruent only by a quarter turn, n=4
        print('quarter turn pair',distinct(4,[{(0,j) for j in range(4)},{(0,0),(0,1),(1,0),(1,1)}]))
        sys.exit()
    lo,hi=int(sys.argv[2]),int(sys.argv[3]);lit=len(sys.argv)<5;bad=0;amb=0;t0=time.time()
    for n in range(lo,hi+1):
        try:r=full_check(n,*pieces(n),lit)
        except TimeoutError:r='SEARCH LIMIT'
        amb+=getattr(distinct,'amb',0)
        if r!='ok':bad+=1;print(n,r,flush=True)
    print(f'orders {lo}..{hi}: {hi-lo+1} checked, {bad} not ok, literal={lit}, pairs needing the second test {amb}, {time.time()-t0:.0f}s')
