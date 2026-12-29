from indep import rado,sols
import itertools,sys
bad=0
print('R check: all shifts c=k mod 2 with -1<=c<=k together')
for k in range(-1,10):
    cs=tuple(range(k,-2,-2)); r=rado(cs,4*k+9); bad+=r!=4*k+5; print(k,cs,r,4*k+5,flush=True)
print('any 3 / 4 shifts in [-k,k], largest k')
for size,ks in ((3,range(2,7)),(4,range(3,7))):
    for k in ks:
        low=list(range(-k,k,2)); vals={}
        for s in itertools.combinations(low,size-1):
            r=rado(s+(k,),4*k+9); vals[r]=vals.get(r,0)+1
        bad+=set(vals)-{4*k+5}!=set(); print(size,k,vals,flush=True)
print('FAILURES',bad)
