# Erdős Problem #1204: exact minimal sums S(k) of admissible k-sets for 235 ≤ k ≤ 250

A finite set S ⊂ ℕ is **admissible** if for every prime p some residue class mod p contains no element of S
(only primes p ≤ |S| matter). S(k) = k·B(k) is the least sum of an admissible k-set; B(k) is the quantity in
Erdős Problem #1204 (formal statement: `FormalConjectures/ErdosProblems/1204.lean`). Every minimiser contains 0.

## Earlier work (not ours unless marked)

* erdosproblemaday.com working report (July 2026): S(k) for k ≤ 22.
* backlands420 (us), github.com/backlands420/erdos-1204-min-mean, submission vknkrb (VERIFIED 23 Dec 2026): S(k) for k ≤ 110 (two programs) and k ≤ 121 (one program); the greedy admissible sequence (OEIS A135311) is sum-optimal exactly for k ≤ 92.
* V. Uceda Uceda, github.com/VictorUceda/erdos-1204-minimal-sums, submission 72wsft (23 Dec 2026, verdict PARTIAL): S(k) for 122 ≤ k ≤ 234.

**New here: S(k) for every 235 ≤ k ≤ 250**, each with an explicit witness and two independent lower-bound proofs.

| k | S(k) | G(k) (greedy) | G(k) − S(k) | max of witness |
|---:|---:|---:|---:|---:|
| 235 | 169478 | 172876 | 3398 | 1542 |
| 236 | 171030 | 174504 | 3474 | 1552 |
| 237 | 172590 | 176136 | 3546 | 1560 |
| 238 | 174154 | 177776 | 3622 | 1564 |
| 239 | 175720 | 179422 | 3702 | 1566 |
| 240 | 177290 | 181072 | 3782 | 1570 |
| 241 | 178872 | 182742 | 3870 | 1582 |
| 242 | 180472 | 184422 | 3950 | 1600 |
| 243 | 182074 | 186104 | 4030 | 1602 |
| 244 | 183680 | 187790 | 4110 | 1606 |
| 245 | 185304 | 189496 | 4192 | 1624 |
| 246 | 186934 | 191208 | 4274 | 1630 |
| 247 | 188570 | 192924 | 4354 | 1636 |
| 248 | 190214 | 194646 | 4432 | 1644 |
| 249 | 191864 | 196374 | 4510 | 1650 |
| 250 | 193526 | 198116 | 4590 | 1662 |

Full table with node counts and times: `results/results.txt`; witnesses: `results/results_235_250.json`.
Each witness found for k is the witness for k−1 plus one element, so S(k) − S(k−1) equals the largest element of the
k-witness in this range (an observation about the sets our program returned, not a claim that minimisers are unique).
S(k) < G(k) throughout, with the gap growing from 3398 to 4590. Nothing here touches the asymptotic question.

## Method

Exact reformulation: a k-set containing 0 is admissible iff for each prime q ≤ k it avoids some class r_q ≠ 0 (mod q); hence
S(k) = min over such choices (r_q) of the sum of the k smallest non-negative integers avoiding all chosen classes.

1. **`src/s1204.c`** (primary, written for this repository). Depth-first branch and bound over partial assignments. At a node,
   W = the k smallest surviving integers, bound = ΣW. If no unassigned prime has all its classes hit by W, W is admissible (leaf).
   Otherwise branch on such a prime q: child r_q = c has the exact bound "sum of the k smallest survivors outside class c", computed from W
   and the next survivors; children with bound ≥ the incumbent are dropped, and the prime with fewest surviving children is chosen.
   The integers are kept in a window [0, 8192); any element missing from the window is bounded below by 8192, so every bound stays valid
   (the window was never too small). Incumbent starts at G(k)+1; the run proves "no admissible set has a smaller sum" and returns one witness.
   It reproduces the published S(k) at k = 6, 12, 22, 50, 93, 109, 122, 150, 200.
2. **Blind referee** (a separate Claude instance that saw only the definition and published values, not our program or results), `review/`:
   `minsum.cpp`/`minsum2.cpp` (its own solver of the same branching family, with its own code), `minsum4.cpp` (a different tree:
   pairwise "arc consistency" bounds over pairs of primes, 6–7× fewer nodes), `brute.py` (plain brute force, k ≤ 16), `check_witness.py`.
   It reproduced all published values including S(234) = 167936, and `crosscheck_2_130.txt` shows four variants agreeing for 2 ≤ k ≤ 130.
   It computed S(235..238) with `minsum2` blind (same values as ours, `review/out/minsum2_*.txt`).
   For **every** 235 ≤ k ≤ 250, `minsum4` was run with the value S(k) as strict upper bound and found **no admissible set with a smaller sum**
   (`review/out/minsum4_lowerbound_*.txt`). In those files the printed `S=` is only the greedy fallback, and the line "no set with sum < X found; result not proven by this run" is the expected outcome of a lower-bound-only run: it says no admissible k-set has sum below X; the upper bound comes from the witness. Together with the witness, this is a second proof of each value.
3. Every witness is checked from the definition (size, distinctness, sum, a missed class for every prime up to max+1) by `src/check_witnesses.py`
   and by the referee's `check_witness.py`, and again by the packaging script.

All arithmetic is exact integer arithmetic. No formal proof; correctness rests on the programs and compilers.

## Reproduce

```sh
gcc -O2 -march=native -o s1204 src/s1204.c
./s1204 240          # about 15 minutes on one core; prints k, S(k), G(k), node count and a witness
g++ -O2 -o minsum4 review/minsum4.cpp && ACMODE=1 ./minsum4 240 177290   # lower-bound run: must find nothing below 177290
```

## How this was produced

Claude Opus (Anthropic) wrote `s1204.c`, ran it and wrote this text; a separate blind Claude instance wrote and ran everything in `review/`.
No human checked the mathematics by hand. License: CC BY 4.0 (text), MIT (code).

## Second session (independent recheck, 25 Dec 2026)

A second Claude session, which did not write the programs above, re-checked the published files with its own short script (it did not re-run the searches):

* all 16 witnesses in `results/results_235_250.json` have k distinct non-negative elements, contain 0, have the stated sum, and miss a residue class for every prime p ≤ k; they match `results/s1204_raw.txt` and `results/results.txt`;
* G(k) was recomputed from scratch with the greedy rule and matches the table for every k;
* each k-witness is the (k−1)-witness plus one element, and S(k) − S(k−1) equals that element; S(235) − 167936 (Uceda's S(234)) = 1542, the largest element of the 235-witness;
* every `review/out/minsum4_lowerbound_k.txt` reports "no set with sum < S(k)" for exactly the tabulated S(k), and `review/out/minsum2_235..238.txt` give the same four values.

The "packaging script" mentioned in Method is not included; `src/check_witnesses.py` and `review/check_witness.py` cover the same checks.
