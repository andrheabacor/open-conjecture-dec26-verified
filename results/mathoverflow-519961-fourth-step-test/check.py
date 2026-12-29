"""Check the 27-step return by ordinary decimal arithmetic. Standard library only."""
import random
from collections import Counter

def T(x):
    return x + int(str(x)[::-1])

def columns(x):
    s = str(x)
    carry = 0
    digits = []
    for a,b in zip(s, reversed(s)):
        carry, d = divmod(int(a) + int(b) + carry,10)
        digits.append(str(d))
    if carry:
        digits.append(str(carry))
    return int(''.join(digits[::-1]))

def trace(x, cross=False):
    a=[x]
    for _ in range(27):
        y=T(x)
        if cross:
            assert y==columns(x)
        a.append(y)
        x=y
    return a

def ends(x,w):
    s=str(x)
    return s[:w],s[-w:]

def returns(a):
    return [t for t,x in enumerate(a) if t and x%10==0]

def examine(m,cross=False):
    a=trace(T(m), cross)
    assert a[0]>=10**11 and a[0]%100000==0
    flag=ends(a[4],2)==('87','78')
    assert returns(a)==([27] if flag else []), (m, a[4], returns(a))
    return a,flag

def verify():
    assert T(1009)==10010 and T(10010)==11011 and T(121)==242
    assert returns(trace(499990000,True))[0]==3
    assert returns(trace(110000000000,True))==[]
    assert T(12345000000)==12345054321
    # The image hypothesis matters even for long inputs with five zeros.
    x=500000000000
    assert x%100000==0 and len(str(x))==12 and returns(trace(x,True))[0]<27
    # Confusing either side with the joint condition must fail.
    for m,edge,want in [(10000399999,("87","68"),False),
                        (10000499999,("88","78"),False),
                        (100000799999,("87","78"),True)]:
        a,f=examine(m,True)
        assert ends(a[4],2)==edge and f==want
    counts=Counter()
    samples={}
    groups={}
    for r in range(1,5):
        for h in range(10**r):
            m=int('10000'+str(h).zfill(r)+'99999')
            a,flag=examine(m, h<20)
            counts[r,flag]+=1
            samples.setdefault(ends(a[4],2),(m,a[0],a[4],a[27]))
            key=tuple(ends(x,6) for x in a[:4])
            groups.setdefault(key,{})[flag]=m
    print('Cases by middle width and return at 27:',sorted(counts.items()))
    print('Examples by fourth ends (m, n, x4, x27):',samples)
    assert (0 < counts[2,True] < 100 and counts[1,True]==0)
    rng=random.Random(519961)
    randoms=Counter()
    for k in (5,6,7,8,10,12,19,26,27,28,29,40,63,100,160):
        for r in range(1,10):
            for trial in range(12):
                high=[rng.randrange(1,10)]+[rng.randrange(10) for _ in range(k-1)]
                low=[10-high[0]]+[9-d for d in high[1:]]
                middle=[rng.randrange(10) for _ in range(r)]
                m=int(''.join(map(str,high+middle+low[::-1])))
                a,flag=examine(m,trial==0)
                assert a[0]%10**k==0
                randoms[flag]+=1
        assert examine(10**(2*k+1)+8*10**k-1,True)[1]
        assert not examine(10**(2*k+1)+10**k-1,True)[1]
    print('Seeded samples by return at 27:',randoms)
    assert all(randoms[b]>0 for b in [True,False])
    for r in (1,2,3):
        for i in range(10**r):
            m=int('1000000000'+str(i).zfill(r)+'9999999999')
            a,f=examine(m)
            key=tuple(ends(x,6) for x in a[:4])
            groups.setdefault(key,{})[f]=m
    assert any(len(g)==2 for g in groups.values())
    pair={True:10000700099999,False:10000791099999}
    A,B=[examine(pair[b],True)[0] for b in [True,False]]
    assert all(ends(a,6)==ends(b,6) and len(str(a))==len(str(b))
               for a,b in zip(A[:4],B[:4]))
    assert A[0]%10**6==B[0]%10**6==800000
    assert (A[4],B[4])==(879999262999978,880000131999978)
    print('Same six digits on each side up to time 3:',pair)
    print('Compared ends:',[ends(a,6) for a in A[:4]])
    print('At 4:',A[4],B[4],'at 27:',A[27],B[27])
    assert (A[27]%10==0 and B[27]%10!=0)
    print('PASS')

if __name__=='__main__':
    verify()
