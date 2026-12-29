"""Independent gate-3 audit, written from the definitions. python audit2.py SECONDS SEED"""
import sys,time,random,itertools
from fractions import Fraction as Fr
T=float(sys.argv[1]); rnd=random.Random(int(sys.argv[2]))
def adj(n,E):
    a=[0]*n
    for u,v in E: a[u]|=1<<v; a[v]|=1<<u
    return a
def conn(a,S):
    if not S: return True
    s=S&-S; new=s
    while new:
        b=new&-new; new^=b; x=a[b.bit_length()-1]&S&~s; s|=x; new|=x
    return s==S
def nocut(a,S): return S!=0 and conn(a,S) and all(conn(a,S&~(1<<v)) for v in range(len(a)) if S>>v&1)
def blocks(a):
    ok=[S for S in range(1,1<<len(a)) if nocut(a,S)]; ok.sort(key=lambda S:-bin(S).count('1')); mx=[]
    for S in ok:
        if not any(S&M==S for M in mx): mx.append(S)
    return mx
def ham(a,S):
    s=S&-S; i=s.bit_length()-1; n=bin(S).count('1')
    def go(v,vis): return bool(a[v]&s) if vis==S else any(go(u,vis|1<<u) for u in range(len(a)) if a[v]&S&~vis&(1<<u))
    return n>2 and go(i,s)
def inclass(a): return conn(a,(1<<len(a))-1) and all(bin(B).count('1')<3 or ham(a,B) for B in blocks(a))
def longest(a):
    best=0; out=set()
    def go(v,vis,l):
        nonlocal best
        if l>best: best=l; out.clear()
        if l==best: out.add(vis)
        m=a[v]&~vis
        while m: b=m&-m; m^=b; go(b.bit_length()-1,vis|b,l+1)
    for v in range(len(a)): go(v,1<<v,0)
    return best,sorted(out)
def cover(sets,n,exact=False):
    """min over weightings of max vertex share = 1/max{sum x: every vertex load <=1}. Integer fraction-free simplex, Bland rule.
    The answer is accepted only if an explicit primal and dual solution agree."""
    k=len(sets); rows=sorted({tuple(s>>v&1 for s in sets) for v in range(n)}-{(0,)*k}); r=len(rows)
    M=[list(q)+[int(i==t) for t in range(r)]+[1] for i,q in enumerate(rows)]; z=[-1]*k+[0]*(r+1); B=[k+i for i in range(r)]; D=1
    while True:
        c=next((c for c in range(k+r) if z[c]<0),None)
        if c is None: break
        p=min((i for i in range(r) if M[i][c]>0),key=lambda i:(Fr(M[i][-1],M[i][c]),B[i])); pv=M[p][c]
        for i in range(r):
            if i!=p: f=M[i][c]; M[i]=[(pv*x-f*y)//D for x,y in zip(M[i],M[p])]
        f=z[c]; z=[(pv*x-f*y)//D for x,y in zip(z,M[p])]; B[p]=c; D=pv
    x=[Fr(0)]*k
    for i,b in enumerate(B):
        if b<k: x[b]=Fr(M[i][-1],D)
    y=[Fr(t,D) for t in z[k:k+r]]; tot=sum(x)
    assert min(x)>=0 and min(y)>=0 and tot==sum(y)
    assert all(sum(a for a,b in zip(x,q) if b)<=1 for q in rows) and all(sum(y[i] for i in range(r) if rows[i][t])>=1 for t in range(k))
    return 1/tot
def minempty(sets):
    "size of a smallest subfamily with empty intersection (all intersections, level by level)"
    if not sets or common(sets): return None
    lev=set(sets); k=1
    while 0 not in lev: lev={x&s for x in lev for s in sets}; k+=1
    return k
def common(sets):
    z=-1
    for s in sets: z&=s
    return z
def cov(sets,n): return Fr(1) if common(sets) else cover(sets,n)   # a common vertex means coverage exactly 1
cyc=lambda m:[(i,(i+1)%m) for i in range(m)]
# Schmitz graph from the seven printed paths of the monograph (typed from the source text, not from Lean)
P="abcdehgfijklm abcdehgfinopq mlkhgfcdenopq mlkjifcdenopq mlkjifghenopq abcfghkjinopq abcdehkjinopq".split()
E={tuple(sorted((ord(x)-97,ord(y)-97))) for p in P for x,y in zip(p,p[1:])}
print('Schmitz: vertices',len({v for e in E for v in e}),'edges',len(E))
a=adj(17,E); L,S=longest(a); mask=[sum(1<<ord(c)-97 for c in p) for p in P]
print(' in class',inclass(a),'| longest',L,'| printed 7 all longest',all(m in S and len(p)==L+1 for m,p in zip(mask,P)),'| common to 7:',bin(mask[0]&mask[1]&mask[2]&mask[3]&mask[4]&mask[5]&mask[6]),
 '| max count',max(sum(m>>v&1 for m in mask) for v in range(17)),'| min empty family',minempty(S),'| least coverage',cover(S,17,True))
# split Petersen from Kneser graph K(5,2)
V=list(itertools.combinations(range(5),2)); pet=[(i,j) for i in range(10) for j in range(i) if not set(V[i])&set(V[j])]
nb=[(set(e)-{0}).pop() for e in pet if 0 in e]; SP=[e for e in pet if 0 not in e]+[(nb[0],0),(nb[1],10),(nb[2],11)]
a=adj(12,SP); L,S=longest(a); print('Split Petersen: in class',inclass(a),'longest',L,'min empty',minempty(S),'least coverage',cover(S,12,True))
print('NEG: Petersen in class',inclass(adj(10,pet)),'| K23',inclass(adj(5,[(i,j) for i in(0,1) for j in(2,3,4)])),'| {01,02,12} coverage',cover([3,5,6],3,True),'(theorem would reject 2/3)')
print('POS: star',inclass(adj(4,[(0,1),(0,2),(0,3)])),cover(longest(adj(4,[(0,1),(0,2),(0,3)]))[1],4,True))
# Out-of-class control: a family below 2/3 would be detected. Fano plane lines: pairwise meeting, coverage 3/7
print('NEG: Fano coverage',cover([sum(1<<x for x in l) for l in((0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5))],7,True))
t0=time.time()
# Weighted cores: Hamiltonian core on m positions, tail of length h[v] at v
def core(m,E,h):
    a=adj(m,E); best=-1; out=set()
    def go(s,v,vis,l):
        nonlocal best
        if v!=s:
            w=l+h[s]+h[v]
            if w>best: best=w; out.clear()
            if w==best: out.add((vis,min(s,v),max(s,v)))
        x=a[v]&~vis
        while x: b=x&-x; x^=b; go(s,b.bit_length()-1,vis|b,l+1)
    for s in range(m): go(s,s,1<<s,0)
    return best,out

from collections import Counter
starts=[(10,cyc(10)+[(2,7),(4,9)],[2,0,0,3,0,0,2,0,0,0]),(9,cyc(9)+[(1,5),(2,7),(4,8)],[1,0,0,1,0,0,1,0,0])]
starts=[(m,{(min(e),max(e)) for e in E},h) for m,E,h in starts]
def score(m,E,h):
    b,S=core(m,E,h); sets=list({q for q,_,_ in S}); return cov(sets,m),list(S)
for q in starts: print('start core coverage',score(*q)[0])
hist=Counter(); bad=None; low=Fr(1); tri=0; worst=99; four={k:0 for k in(4,5,6)}
while time.time()-t0<T:
    m,E,h=rnd.choice(starts); E=set(E); h=h[:]; cur=score(m,E,h)[0]
    for step in range(60):
        E2=set(E); h2=h[:]; m2=m
        for _ in range(rnd.randint(1,3)):
            r=rnd.random()
            if r<.45: v=rnd.randrange(m2); h2[v]=max(0,h2[v]+rnd.choice((-1,1)))
            elif r<.75:
                u,v=rnd.sample(range(m2),2)
                if (u-v)%m2 not in(1,m2-1): E2^={(min(u,v),max(u,v))}
            elif m2<14: # subdivide the cycle edge (p-1,p)
                p=rnd.randint(1,m2); f=lambda x:x+(x>=p)
                E2={(min(u,v),max(u,v)) for u,v in cyc(m2+1)}|{(f(u),f(v)) for u,v in E2 if (u-v)%m2 not in(1,m2-1)}; h2=h2[:p]+[0]+h2[p:]; m2+=1
        c,S=score(m2,E2,h2); hist[c]+=1
        if c<=Fr(2,3): bad=(m2,E2,h2)
        if c<low: low=c; print('new low',c,m2,sorted(E2),h2)
        if c<=cur or rnd.random()<.05: cur,m,E,h=c,m2,E2,h2
        if c<1:
            u=minempty(list({q for q,_,_ in S})) 
            if u in four: four[u]+=1; print('SMALL EMPTY FAMILY',u,m2,sorted(E2),h2)
        for _ in range(6):
            t=[rnd.choice(S) for _ in range(3)]
            if set(t[0][1:])&set(t[1][1:])&set(t[2][1:]): continue
            tri+=1; worst=min(worst,sum(bin(x[0]).count('1')-1 for x in t)-2*m2)
print('cores',sum(hist.values()),'with coverage below 1:',sum(v for q,v in hist.items() if q<1),'| lowest',low,'| violations',bad,'| empty families of size 4,5,6 seen',four)
print('smallest coverages',sorted(hist.items())[:8]); print('triples without common entry',tri,'min(edges in block - 2m)',worst)
