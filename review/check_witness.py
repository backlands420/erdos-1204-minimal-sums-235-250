#!/usr/bin/env python3
"""Independent witness checker: reads lines 'k=.. S=..' and 'witness: ...' from a solver output
file (or stdin) and checks size, distinctness, non-negativity, sum and admissibility for
every prime p <= max(S)+1 (and, for safety, every prime <= max(k, max(S)+1))."""
import sys, re

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def check(k, claimed, W):
    ok = True
    if len(W) != k: print(f"  size {len(W)} != k {k}"); ok = False
    if len(set(W)) != len(W): print("  not distinct"); ok = False
    if min(W) < 0: print("  negative element"); ok = False
    if sum(W) != claimed: print(f"  sum {sum(W)} != claimed {claimed}"); ok = False
    for p in primes_upto(max(max(W) + 1, k)):
        if len({w % p for w in W}) == p:
            print(f"  NOT admissible: all classes mod {p} hit"); ok = False; break
    return ok

def main():
    text = open(sys.argv[1]).read() if len(sys.argv) > 1 else sys.stdin.read()
    k = S = None; allok = True; n = 0
    for line in text.splitlines():
        m = re.match(r'k=(\d+) S=(\d+)', line)
        if m: k, S = int(m.group(1)), int(m.group(2)); continue
        if line.startswith('witness:'):
            W = [int(t) for t in line.split()[1:]]
            r = check(k, S, W); n += 1; allok &= r
            print(f"k={k} S={S}: {'OK' if r else 'FAIL'} (max={max(W)})")
    sys.exit(0 if (allok and n > 0) else 1)

if __name__ == '__main__':
    main()
