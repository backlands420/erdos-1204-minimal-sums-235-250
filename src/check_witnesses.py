import sys,re
from sympy import primerange
for line in open(sys.argv[1]):
    m=re.match(r'k=(\d+) S=(\d+) G=(\d+) nodes=\d+ set=([\d,]+)',line)
    if not m: continue
    k,S=int(m.group(1)),int(m.group(2)); A=[int(x) for x in m.group(4).split(',')]
    assert len(A)==k==len(set(A)) and sum(A)==S and min(A)>=0
    for p in primerange(2,max(A)+2):
        assert len({a%p for a in A})<p, (k,p)
    print(k,S,'witness ok')
