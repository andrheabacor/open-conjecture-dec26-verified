"""Independent checks for the degree comparison. 'witness' is an evaluation of
the record bound in section 3.1, not a verbatim result of the paper."""
from math import ceil, sqrt, isclose, comb
from fractions import Fraction as F
from decimal import Decimal as Q, getcontext
getcontext().prec=60

def lower(d):
    # Minimize over every s>0 by AM-GM, then x=1/(2t^2). f''>=4.
    P=d*(d-1)**4
    def df(t):return 4*t-F(d*d,2)/t**2-F(3*P,8)/t**7
    def f(t):return d+2*t*t+F(d*d,2)/t+F(P,16)/t**6
    a,b=F(1),F(d)
    assert df(a)<0<df(b)
    for _ in range(25):
        t=(a+b)/2
        if df(t)<0:a=t
        else:b=t
    return f(t)-df(t)**2/8
def witness(d,s,y):
    # Round the number of possible cycle records UP. y=1/x.
    C=ceil(F(d**4,8*s))
    P=d*(d-1)**4//2
    assert P==comb(d,2)*(d-1)**3
    x=F(1,y)
    q=1+(d+s)*x+C*x**2+P*x**4
    assert 0<x<1 and q/x==d+s+y+F(C,y)+F(P,y**3)
    return q/x
def gmp(d):
    # Section 3.2 works from 9. Section 3.1's simplified bound starts at 24.
    if d<9:return None
    u=Q(d)**(Q(1)/3)
    if round(u)**3==d:u=Q(round(u))
    A=d*u
    v=Q('1.5')*A+d+8*A/(u*u-4)+1
    if d>=24:v=min(v,Q('1.5')*A+5*d-14)
    return ceil(v)-1
def bound(d):return ((d+1)**2)//4
def test():
    print('D B KS GMP-simplified lower-for-3.1 s y witness-cost witness-ceiling')
    for d in range(8,38):
        B=bound(d)
        assert B==max(j*(d+1-j) for j in range(d+1))
        val=lower(d)
        assert (val>B)==(d<=22)
        _,s,y=min((d+s+y+ceil(d**4/(8*s))/y+d*(d-1)**4/(2*y**3),s,y)
                  for s in range(1,61) for y in range(2,150))
        w=witness(d,s,y)
        assert w>=val and isclose(float(w),_,rel_tol=1e-12)
        assert (w<=B)==(d>=23) and (ceil(w)<B)==(d>=24)
        if d>=9:assert (gmp(d)>B)==(d<37)
        print(d,B,B+1,gmp(d),round(float(val),5),s,y,round(float(w),5),ceil(w))
    assert [bound(d) for d in (8,9,22,23,24,27,36,37)]==[20,25,132,144,156,196,342,361]
    assert gmp(36)==344 and gmp(37)==355
    assert witness(23,24,61)<144<witness(23,24,40)
    assert witness(24,25,64)<152<witness(24,25,40)
    assert witness(27,30,74)<177<194<196
    # Cross-check the published example's rounding and a safely sufficient count.
    a=F(225,1000)
    x=2*sqrt(2*a)/81
    v=27+81*a+1/x+27**4*x/(8*81*a)+27*26**4*x**3/2
    print('Remark 13 value at stated alpha and X',v)
    assert 194<v<195
    assert 194<27+(1/sqrt(2*a)+a)*81+8*sqrt(2)*float(a)**1.5*(26**4/27**3)<195
    for d in (8,9):
        assert bound(d)<4*d and bound(d)<d+1.5*d**(4/3)
        assert bound(d)<ceil(d*(1+sqrt(2*d+4)))
        for z in [F(3,2),F(2),F(5,2)]:
            assert d*z*z/(z-1)>=4*d
            assert (d*z*z/(4*d)<=z-1)==(z==2)
    print('PASS')
if __name__=='__main__':test()