"""Reviewer's own check. Different method from the author's: grow the FULL set of surviving colourings (bitmasks)
level by level, both colours at 1 (no symmetry shortcut), and test solutions by explicit triple sets built from the
definition. Rado number = first n where the surviving set is empty."""
import sys,time
def sols(shifts,n):
    # minimal bitmasks S such that S monochromatic gives a solution whose z<=n, all variables in [1,n]
    out=[]
    for z in range(1,n+1):
        per=[]
        for c in shifts:
            s=z-c
            per.append({(1<<x)|(1<<(s-x)) for x in range(1,n+1) if 1<=s-x<=n})
        cur={1<<z}
        for p in per: cur={a|b for a in cur for b in p}
        out+=cur
    out=sorted(set(out),key=lambda m:bin(m).count('1')); keep=[]
    for m in out:
        if not any(k&m==k for k in keep): keep.append(m)
    return keep
def rado(shifts,cap,limit=400000):
    live=[0]; prev=set()
    for n in range(1,cap+1):
        S=sols(shifts,n); new=[m for m in S if m not in prev]; prev=set(S)
        full=(1<<(n+1))-2; nxt=[]
        for r in live:
            for q in (r,r|(1<<n)):
                b=full&~q
                if not any(m&q==m or m&b==m for m in new): nxt.append(q)
        live=nxt
        if not live: return n
        if len(live)>limit: return 'too big'
    return None
def brute(shifts,cap):
    # absolutely literal: all 2^n colourings, all variable tuples
    for n in range(1,cap+1):
        ok=True
        for col in range(1<<n):
            C=lambda v:(col>>(v-1))&1
            if not any(all(any(C(x)==C(z) and 1<=z-c-x<=n and C(z-c-x)==C(z) for x in range(1,n+1)) for c in shifts) for z in range(1,n+1)): ok=False;break
        if ok: return n
    return None
if __name__=='__main__':
    T=time.time(); bad=0
    def show(name,got,want):
        global bad
        f=got==want; bad+=not f; print(('OK  ' if f else 'BAD ')+name,'got',got,'expected',want,'%.0fs'%(time.time()-T),flush=True)
    print('-- literal brute force'); 
    for k in range(0,3):
        for c in range(-k-2,k+1,2): show(f'brute k={k} c={c}',brute((c,k),4*k+7),4*k+5+(c==-k-2))
    print('-- positive controls'); show('Schur x+y=z',rado((0,),20),5)
    for c in range(1,4): show(f'single shift {c}',rado((c,),30),4*c+5)
    print('-- negative controls'); show('odd parity (0,1)',rado((0,1),16),None); show('odd parity (-3,2)',rado((-3,2),16),None)
    for k in range(4): r=rado((-k-4,k),4*k+12); print('   c=-k-4, k=%d: %s (must differ from 4k+5=%d)'%(k,r,4*k+5)); bad+= r==4*k+5
    r=rado((-4,-2,0,2,4),30); print('   five shifts -4..4:',r,'(must exceed 21)'); bad+= r==21
    print('-- P and Q')
    for k in range(0,8):
        for c in range(-k-2,k+1,2): show(f'two k={k} c={c}',rado((c,k),4*k+9),4*k+5+(c==-k-2))
    print('-- three equations')
    for k in range(-1,7):
        cs=list(range(k,-2,-2))[::-1]
        for i,a in enumerate(cs):
            for b in cs[i:]: show(f'three {a,b,k}',rado((a,b,k),4*k+9),4*k+5)
    print('FAILURES',bad)
