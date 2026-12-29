from math import isqrt
from pathlib import Path
import re, json, html
def s(a,b,printed=False):
    v=[a,b]
    while v[-1]:
        x,y=v[-2:]
        if printed: x,y=y,x
        v.append(x-(x//y)*y)
    return sum(v[2:])
def terms(num):
    lines=re.findall(r'%[STU] ([\d,]+)',Path(num+'.txt').read_text(encoding='utf8'))
    return list(map(int,''.join(lines).strip(',').split(',')))
def phi_floor(n):return (isqrt(5*n*n)-n)//2
def ok(n,k):return (2*k+n-38<=0 or (2*k+n-38)**2<5*n*n) and 5*n*n<(2*k+n+38)**2
def band(a,t):
    # Solve the integer quadratic inequalities directly by completing the square
    hi=isqrt(5*a*a+320*t*t)
    lo=1+isqrt(5*a*a-320*t*t-1) if 5*a*a>320*t*t else 0
    return range(max(0,(lo-a+1)//2), min(a,(hi-a)//2)+1)
assert s(9,7)==3 and s(9,7,True)==7 and s(0,0,True)==s(0,0)==0
assert s(97,60)==93 and s(10,6)==6 and s(8,5)==6 and s(9,7)<6
assert ok(100,60) and not ok(100,42) and ok(100,43) and not ok(100,81)
assert 60 in band(97,10) and 1 not in band(100,10)
assert s(2,2)==s(2,1)==0
raw=terms('A049828'); mv=terms('A049831'); ix=terms('A261133')
tri=[]; m=[]; pos=[]
best=-1; allpairs=set(); rows=[]
for a in range(1001):
    vals=[]
    for b in range(a+1):
        v=s(a,b)
        assert 0<=v<=a
        q=abs(a*a-a*b-b*b)
        assert q<=5*(a-v)**2<=20*q
        assert s(a,b,True)==(b if b<a else 0)
        vals.append(v)
        if v>best: best=v; allpairs=set()
        if v==best: allpairs.add((a,b))
    rows.append(vals)
    if a:
        if len(tri)<len(raw):tri.extend(vals[1:])
        mx=max(vals[1:])
        winners={b for b in range(1,a+1) if vals[b]==mx}
        m.append(mx);pos.append(max(winners))
        pivot=phi_floor(a)
        assert (a-mx)**2<=6*a and all(abs(a*a-a*b-b*b)<=30*a and ok(a,b) for b in winners)
        slim=range(max(1,pivot-18),min(a,pivot+19)+1)
        assert len(slim)<=38 and {b for b in slim if vals[b]==max(vals[j] for j in slim)}==winners
    c=a;t=1+isqrt(max(c-1,0))
    assert c<=t*t<=c+2*t and c-best<=4*t
    cand=set(); highest=-1
    for x in range(max(0,c-4*t),c+1):
        interval=band(x,t)
        assert len(interval)<=481
        for y in interval:
            assert abs(x*x-x*y-y*y)<=80*t*t
            v=rows[x][y]
            if v>highest:highest=v;cand=set()
            if v==highest:cand.add((x,y))
    assert cand==allpairs
    if c==10:assert cand=={(8,5),(10,6)}
    if c==100:assert cand=={(97,60)}
assert raw and mv and ix and tri[:len(raw)]==raw and m[:len(mv)]==mv and pos[:len(ix)]==ix
print('PASS: 0..1000 all caps, all rows and ties, both recurrences, positive/negative controls, deficit and width bounds, OEIS lengths',len(raw),len(mv),len(ix))
