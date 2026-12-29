"""Positive controls for part D: same 10-vertex skeleton, one hypothesis dropped at a time; few distinct gadgets, so quick."""
from check_all import *
s=25; M={}
def go(name,ds,a):
    Ls=[(a(d),2*s-d-6-a(d)) for d in ds]; tot=sum(map(sum,Ls))+75; assert tot%s==0
    for L in Ls: M.setdefault(L,None) or M.__setitem__(L,block(s,L))
    print(name,'parts',tot//s,'deficits',ds,'hub sizes',sorted(set(Ls)),'-> partition exists:',join(s,star(),[M[L] for L in Ls]),flush=True)
go('hypotheses hold     ',[4]*10,lambda d:20)
go('18 parts            ',[6,6,7,6,6,7,7,7,6,7],lambda d:(2*s-d-6)//2)
go('18 parts, other     ',[6]*5+[7]*5,lambda d:(2*s-d-6)//2)
go('one hub holds a part',[4]*10,lambda d:s+2)
go('one hub holds a part',[4]*10,lambda d:s-1)
go('20 parts, no deficit',[0,3,3]+[0]*6+[9],lambda d:(2*s-d-6)//2)
