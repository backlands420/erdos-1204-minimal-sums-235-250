#!/usr/bin/env python3
# Plain brute force for small k: enumerate increasing sets 0=a0<a1<...<a_{k-1} with sum < bound,
# check admissibility directly; returns minimum sum. Independent of the C++ reformulation.
import sys
def primes_upto(n): return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**.5)+1))]
def adm(S):
    return all(len({x%p for x in S})<p for p in primes_upto(len(S)))
def S_of(k):
    best=[10**9]
    P=primes_upto(k)
    def rec(S,s):
        m=len(S)
        if m==k:
            if s<best[0]: best[0]=s
            return
        # prefix must be admissible (subsets of admissible sets are admissible)
        rem=k-m; x=S[-1]+1
        while True:
            # minimal completion: x, x+1, ..., x+rem-1
            if s+rem*x+rem*(rem-1)//2>=best[0]: return
            T=S+[x]
            if adm(T): rec(T,s+x)
            x+=1
    rec([0],0)
    return best[0]
for k in range(1,int(sys.argv[1])+1): print(k,S_of(k),flush=True)
