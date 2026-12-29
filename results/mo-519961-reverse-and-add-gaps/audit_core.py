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
def rv(w,x): return int(str(x).zfill(w)[::-1])
def nx(w,c,s):
    t=s[0]+rv(w,s[1])+c; return (t//10 if t>=10**w else t,(s[1]+rv(w,s[0]))%10**w)
