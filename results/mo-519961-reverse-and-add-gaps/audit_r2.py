"""Round 2 audit. Digit-list arithmetic, written from the question's definitions; no author or earlier reviewer code."""
import random, itertools, time, re
from collections import Counter
random.seed(20261230); t0=time.time()
def step(d):                       # d: digits, units first
    out=[];c=0
    for a,b in zip(d,reversed(d)):
        c+=a+b; out.append(c%10); c//=10
    if c: out.append(c)
    return out
dig=lambda n:[int(c) for c in reversed(str(n))]
num=lambda d:int(''.join(map(str,reversed(d))))
def tz(d):
    i=0
    while d[i]==0: i+=1
    return i
def first(d,cap):
    for j in range(1,cap+1):
        d=step(d)
        if d[0]==0: return j
S=lambda k:[3,8,13,21,26][min(k,5)-1]
# definition controls
assert num(step(dig(1009)))==10010 and num(step(dig(10)))==11 and num(step(dig(196)))==887
assert first(dig(499990000),9)==3
# 1 gap, all m<3*10^5 and random long m built to end in zeros
seen=0
for m in range(1,300000):
    t=step(dig(m))
    if t[0]==0: seen+=1; k=tz(t); assert first(t,S(k)) is None,m
def randm(k,r):
    """random m with T(m) ending in exactly k zeros: pairs summing to 10,9,...,9 then not 9; r middle digits"""
    L=2*k+r; d=[None]*L
    for i in range(k):
        s=10 if i==0 else 9; a=random.randint(1,9) if i==0 else random.randint(0,9); d[i]=a; d[L-1-i]=s-a
    while 1:
        for i in range(k,L-k): d[i]=random.choice([random.randint(0,9)]*2+[4,5,9,0])
        if d[k]+d[L-1-k]!=9: return d
for _ in range(20000):
    k=random.randint(1,30); t=step(randm(k,random.randint(1,40))); assert tz(t)==k and first(t,S(k)) is None
print('1 gap ok; m<3e5 ending in 0:',seen,'+20000 long')
# 2 family, with the header claim about step 10
n=0
for k in list(range(5,45))+[120,333]:
    for a in list(range(1,11))+[37,150]:
        t=step(dig(10**(2*k+a)+8*10**k-1)); assert tz(t)==k and len(t)==2*k+a+2 and first(t,40)==27; n+=1
        x=t
        for _ in range(10): x=step(x)
        s=str(num(x)); assert s[:4]=='4677' and s[-4:]=='6764'
bad=0
for _ in range(2000):
    mid=[random.randint(0,9) for _ in range(random.randint(0,40))]
    assert first([4,6,7,6]+mid+[7,7,6,4],30)==17
    bad+= first([5,6,7,6]+mid+[7,7,6,4],17)!=17
print('2 family',n,'ok; 4677..6764 first zero always 17; control ..6765 fails',bad,'/2000'); assert bad>1900
print('  control 9*10^k instead of 8:',Counter(first(step(dig(10**(2*k+4)+9*10**k-1)),200) for k in range(5,30)))
# 3 attained digit counts by all pair sums
def tval(k,r,mids):
    s=[10]+[9]*(k-1)+list(mids); full=s+(s[:-1] if r%2 else s)[::-1]; o=[];c=0
    for x in full: c+=x; o.append(c%10); c//=10
    return o+([c] if c else [])
D0=lambda k:{1:4,2:8,3:8,4:12}.get(k,2*k+3)
def pairs(r):
    h=(r+1)//2
    for m in itertools.product(range(19),repeat=h):
        if m[0]!=9 and not(r%2 and m[-1]%2): yield m
for k in range(1,41):
    for r in range(1,7 if k<13 else 3):
        hit=any(first(tval(k,r,m),S(k)+1) for m in pairs(r)); assert hit==(2*k+r+1>=D0(k)),(k,r)
print('3 attaining lengths ok k=1..40')
# short m (at most 2k digits): T(m) is 10 or 11*10^k
for m in range(1,100000):
    d=dig(m);t=step(d)
    if t[0]==0 and len(d)<=2*tz(t): assert num(t) in(10,11*10**tz(t))
# 4 waits for k>=28: random, all of r<=4
E={27,36,39,45,47,61,85,144}; C=Counter()
for k in (28,32,41):
    for r in range(1,5):
        for m in pairs(r): C[first(tval(k,r,m),400)]+=1
for _ in range(12000):
    k=random.randint(28,70); C[first(step(randm(k,random.randint(1,60))),400)]+=1
print('4 waits',dict(sorted(C.items()))); assert set(C)==E
x=step(dig((10**46+6000710907989989998)*10**27+10**27-1)); assert tz(x)==27 and first(x,200)==140
print('  k=27 has wait 140; waits outside list, k=5..27:',{k:sorted({w for _ in range(1500) for w in [first(step(randm(k,random.randint(1,30))),400)] if w not in E},key=lambda z:z or 999)[:6] for k in (5,10,15,20,24,26,27)})
# 5 independent interval proof of the carry tree: exact window sets, both carries where unknown
def rv(w,x): return int(str(x).zfill(w)[::-1])
def nx(w,c,s):
    t=s[0]+rv(w,s[1])+c; return (t//10 if t>=10**w else t,(s[1]+rv(w,s[0]))%10**w)
def explore(s,w,j,cap):
    """set of possible steps of first zero from window s at step j, middle carries arbitrary; shrink slowly"""
    res=set(); cur={s} 
    if s[1]%10==0: return {j}
    for n in range(1,cap):
        cur={nx(w,c,y) for y in cur for c in (0,1)}; j+=1
        if any(y[1]%10==0 for y in cur): res.add(j); cur={y for y in cur if y[1]%10}
        if not cur: return res
        if n%4==0 and w>1: cur={(p//10,q%10**(w-1)) for p,q in cur}; w-=1
        if len(cur)>200000: return res|{'big'}
    return res|{'cap'}
s1=(11*10**26,10**28-99); b=(11*10**25,11)
def path(cs):
    s=s1
    for c in cs: s=nx(28,int(c),s)
    return s
print('5 start 11:',explore(b,27,1,70))
for cs in ('0','10','110','1111','111011','11101010','111010110'): print('  carries',cs,explore(path(cs),28,1+len(cs),150))
# 6 forced carries, exhaustive for short middles
rev=lambda r,x:int(str(x).zfill(r)[::-1]) if r else 0
for r in range(0,6):
    for M in range(10**r):
        y=M+rev(r,M)+1
        if y<10**r: assert y+10*rev(r,y)+9>=10**r
        z=M+rev(r,M)
        if z>=10**r: z-=10**r; assert z+10*rev(r,z)+1<10**(r+1)
print('6 carry facts ok r<=5')
# 7 comment table w5: window of width 5 after 18 steps from 1 0..0 M 9..9
import sys; L=open(sys.argv[1],encoding='utf8').read()
seg=L[L.index('def w5 '):][:700]; tab=[(int(a),int(b)) for a,b in re.findall(r'=> \((\d+), (\d+)\)',seg)][:10]; got=[]
for M in range(10):
    x=dig((10**(13)*10+M)*10**14+10**14-1)
    for _ in range(18): x=step(x)
    s=str(num(x)); got.append((int(s[:5]),int(s[-5:])))
print('7 w5 table matches:',got[:len(tab)]==tab,len(tab))
print('sec',round(time.time()-t0,1))
