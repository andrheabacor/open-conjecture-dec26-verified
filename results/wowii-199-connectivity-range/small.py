"""All connected graphs, n<=9, straight from the definitions."""
import sys,collections
from core import *
D=sys.argv[1]
exp={2:1,3:2,4:6,5:21,6:112,7:853,8:11117,9:261080}
for n in range(2,10):
    tot=0;c=collections.Counter()
    for line in open(f'{D}/graph{n}c.g6'):
        s=line.strip()
        if not s: continue
        tot+=1; b=''.join(f'{ord(x)-63:06b}' for x in s[1:]); A=[0]*n;i=0
        assert ord(s[0])-63==n
        for v in range(n):
            for u in range(v):
                if b[i]=='1': A[u]|=1<<v;A[v]|=1<<u
                i+=1
        md=min(bin(a).count('1') for a in A)
        if 4*n>9*md+8:           # kappa<=min degree, so out of range
            c['out of range']+=1; continue
        k=kappa_def(A)
        if 4*n>9*k+8: c['out of range']+=1; continue
        st=star(A); t=tree_def(A); hp=hampath_dp(A)
        assert t>=st+1
        c[f'range, tree<=k+2:{t-2<=k}, star<=k+1:{st<=k+1}, path:{hp}']+=1
    assert tot==exp[n]
    print(n,tot,dict(c),flush=True)
