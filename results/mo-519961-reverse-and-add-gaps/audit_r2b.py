"""Branch 11101010 with a slower window schedule, plus true negative controls and the asker's witnesses."""
import re
from audit_core import *
s1=(11*10**26,10**28-99); s=s1
for c in '11101010': s=nx(28,int(c),s)
for every in (5,7,8,9):
    cur={s}; w=28; j=9; res=[]; big=1
    for n in range(1,170):
        cur={nx(w,c,y) for y in cur for c in (0,1)}; j+=1; big=max(big,len(cur))
        if any(y[1]%10==0 for y in cur): res.append(j); cur={y for y in cur if y[1]%10}
        if not cur or big>300000: break
        if n%every==0 and w>1: cur={(p//10,q%10**(w-1)) for p,q in cur}; w-=1
    print('one digit lost every',every,'steps: possible first-zero steps',res,'left over',len(cur),'largest set',big)
# the same machinery must not accept the old wording: branch 111010110 never gives 28
for v in (7,6,5): print('control: family with',v,'for 8, waits',sorted({first(step(dig(10**(2*k+4)+v*10**k-1)),300) for k in range(5,30)}))
for l in open(__import__('sys').argv[1]):
    m=re.match(r'k=(\d+) m=(\d+)',l)
    if m:
        k=int(m[1]); t=step(dig(int(m[2]))); assert tz(t)==k and first(t,60)==S(k)+1
print("asker's 13 witnesses reproduce S(k)+1")
