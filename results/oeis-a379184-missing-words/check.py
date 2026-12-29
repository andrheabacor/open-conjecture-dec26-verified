"""Check from OEIS definitions and the bit ordering of Klee's certificate. Run with Python 3."""
from pathlib import Path
from itertools import product
from collections import Counter
def source(num,offset):
    rows=Path('b'+num+'.txt').read_text().splitlines()
    pairs=[tuple(map(int,r.split())) for r in rows if r.strip() and not r.startswith('#')]
    assert [i for i,v in pairs]==list(range(1,len(pairs)+1))
    seq=Path(num+'-0.seq').read_text(encoding='utf8').splitlines()
    assert '%O A'+num+' '+offset in seq
    terms=[int(s) for r in seq if r[:2] in ('%S','%T','%U') for s in r.split()[2].split(',') if s]
    assert terms==[v for _,v in pairs]
    return terms
A=source('379183','1,4')
P=source('379184','1')
assert (len(A),len(P))==(76,105)
# Keep the first term in array position 0, with no padding.
b=[0,1,1]
for n in range(4,100001):
    j=b[-2]
    assert 1<=j<=n-2
    b.append(n-b[j-1])
s=''.join(str(x&1) for x in b)
assert A==b[:len(A)] and P==list(map(int,s[:len(P)]))
assert P!=list(map(int,s[1:1+len(P)]))
assert {y-x for x,y in zip(b,b[7:])}=={0,7}
assert {y-x for x,y in zip(b,b[6:])}!={0,6}
print('OEIS terms, offsets, shift-7 and wrong shifts checked',len(A),len(P))
first={}
for i in range(len(s)-9):
    first.setdefault(s[i:i+10],i+1)
U={''.join(t) for t in product('01',repeat=10)}
F={w for w in U if w[0]==w[7] and w[2]==w[9]}
assert U-first.keys()==F and len(F)==256 and len(first)==768
assert len({s[i:i+9] for i in range(len(s)-8)})==512
assert first['0110100100']==1 and '0000000000' in F
assert any(w[0]==w[7] for w in first) and any(w[2]==w[9] for w in first)
assert {w for w in U if w[0]==w[7] and w[1]==w[8]}!=F
# Reproduce certificate bit packing, including its last possible ten-bit window.
rows=[set() for _ in range(16)]
for k in range(-1,len(s)-10):
    x,y=[sum(int(s[k+a])<<i for i,a in enumerate(idx)) for idx in ((10,8,3,1),(9,7,6,5,4,2))]
    rows[x].add(y)
assert [len(r) for r in rows]==[0 if i%5==0 else 64 for i in range(16)]
assert [int(s[i:i+10],2) for i in range(3)]==[420,840,657]
assert [int(s[i]+s[i+2]+s[i+7]+s[i+9],2) for i in range(3)]==[6,8,13]
last=max(first,key=first.get)
end=first[last]+9
assert len({s[i:i+10] for i in range(end-10)})==767
assert len({s[i:i+10] for i in range(end-9)})==768
print('last new word',last,'starts',first[last],'ends',end)
print('seen',len(first),'absent',len(F),'certificate',[len(r) for r in rows])
Path('witnesses.tsv').write_text('word\tfirst_start_1based\n'+''.join(f'{w}\t{first[w]}\n' for w in sorted(first)),encoding='ascii')
