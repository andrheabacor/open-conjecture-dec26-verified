"""Depth-first search with bitmasks: z is good for its class when, for every shift, class & reversed(class) meets."""
import itertools,time,sys
sys.setrecursionlimit(10000)
def rado(shifts,cap):
    best=0
    def bad(A,R,n):       # A bit x <-> x in class; R bit (cap-x) reversed copy
        for z in range(1,n+1):
            if A>>z&1:
                for c in shifts:
                    s=z-c              # need x and s-x in A
                    t=cap-s            # reversed bit of s-x is cap-s+x
                    if s<2: break
                    if not (A & (R>>t if t>=0 else R<<-t)): break
                else: return True
        return False
    def go(n,A,B,RA,RB):
        nonlocal best
        best=max(best,n)
        if n==cap: return True
        b=1<<(n+1); r=1<<(cap-n-1)
        if not bad(A|b,RA|r,n+1) and go(n+1,A|b,B,RA|r,RB): return True
        if n and not bad(B|b,RB|r,n+1) and go(n+1,A,B|b,RA,RB|r): return True
        return False
    return None if go(0,0,0,0,0) else best+1
if __name__=='__main__':
    T=time.time(); f=0
    print('controls',rado((0,2),30),rado((0,),20),rado((-4,4),30),rado((-6,4),30),rado((0,1),22),rado((-4,-2,0,2,4),30),'want 13 5 21 22 None 22',flush=True)
    for k in range(-1,12):
        if time.time()-T>60: break
        r=rado(tuple(range(k,-2,-2)),4*k+9); f+=r!=4*k+5; print('R',k,r,4*k+5,round(time.time()-T),flush=True)
    for size in (3,4):
        for k in range(size-1,9):
            if time.time()-T>60*size-60: break
            v={}
            for s in itertools.combinations(range(-k,k,2),size-1):
                r=rado(s+(k,),4*k+9); v[r]=v.get(r,0)+1
            f+=set(v)!={4*k+5}; print(size,'shifts k',k,v,round(time.time()-T),flush=True)
    print('FAILURES',f)
