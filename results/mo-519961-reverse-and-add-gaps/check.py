"""Independent check of the statements in PmN03Fix.lean, from the definitions only (plain string reversal)."""
import random, itertools
from collections import Counter, defaultdict
random.seed(519961)
def T(n): return n + int(str(n)[::-1])
def zeros(n): s = str(n); return len(s) - len(s.rstrip('0'))
def wait(n, cap):
    for j in range(1, cap + 1):
        n = T(n)
        if n % 10 == 0: return j
E8 = {27, 36, 39, 45, 47, 61, 85, 144}
# 1. explicit family
cases = [(k, a) for k in list(range(5, 75)) + [150, 400] for a in (1, 2, 3, 6, 7, 8, 20, 41)]
for k, a in cases:
    n = T(10**(2*k+a) + 8*10**k - 1)
    assert zeros(n) == k and len(str(n)) == 2*k+a+2 and wait(n, 27) == 27, (k, a)
print('1 family:', len(cases), 'cases, 0 failures')
# 2. returns for k >= 28, and 3. the carry tree of the comment
def value(k, mids, odd):
    """A value T(m): digit-pair sums 10, then k-1 nines, then mids, mirrored."""
    s = [10] + [9]*(k-1) + mids
    return sum(c * 10**i for i, c in enumerate(s + (s[:-1] if odd else s)[::-1]))
def carries(n, cnt):
    """Carries out of the unseen middle, read from the leading 28 digits, from T(n) on."""
    out, x = '', T(n)
    for _ in range(cnt):
        s, y = str(x), T(x)
        out += str(y // 10**(len(s)-28) - int(s[:28]) - int(s[-28:][::-1])); x = y
    return out
text = {'0': {85}, '10': {47}, '110': {27}, '1111': {45}, '111011': {36}, '11101010': {144}, '11101011': {36, 39}}
C, tree, lead11, force = Counter(), defaultdict(Counter), Counter(), Counter()
for _ in range(60000):
    k, h, odd = random.choice([28, 29, 30, 35, 50]), random.randint(1, 20), random.random() < .5
    mids = [random.choice([random.randrange(19), 9, 8, 10]) for _ in range(h)]
    if mids[0] == 9: continue
    if odd: mids[-1] = 2 * random.randrange(10)
    if mids[0] == 9: continue
    n = value(k, mids, odd); assert zeros(n) == k
    w = wait(n, 144); C[w] += 1
    if str(n).startswith('11'): lead11[w] += 1; continue
    c = carries(n, 10)
    for p in text:
        if c.startswith(p): tree[p][w] += 1
    for p in ('1110', '111010', '11101011'):
        if c.startswith(p): force[p + ' then ' + c[len(p)]] += 1
print('2 returns:', sum(C.values()), 'values with k >= 28:', dict(sorted(C.items()))); assert set(C) == E8
print('3 leading 11:', dict(lead11)); assert set(lead11) == {61}
for p in text: print('  carries', p, dict(tree[p])); assert set(tree[p]) == text[p]
print('  forced carries', dict(force)); assert set(force) == {'1110 then 1', '111010 then 1', '11101011 then 0'}
# negative controls: the old wording and three near misses must fail
assert 28 not in tree['11101011'] and set(tree['11101011']) != {36, 28}
assert wait(499990000, 10) == 3
n27 = T((10**46 + 6000710907989989998) * 10**27 + 10**27 - 1); assert zeros(n27) == 27 and wait(n27, 200) == 140
sev = [wait(T(10**(2*k+3) + 7*10**k - 1), 400) for k in range(5, 20)]; assert 27 not in sev
out = sum(wait(10**40 * random.randrange(1, 10**60), 144) not in E8 for _ in range(500)); assert out
print('4 controls: old wording {36, 28} rejected; 499990000 returns after 3; k = 27 gives 140; 7 for 8 never gives 27;',
      out, 'of 500 numbers with 40+ zeros that were not built as T-values leave the list')
