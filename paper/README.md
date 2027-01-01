# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact finite checks for the factor-width paper. | Sections 7, 9 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Given a rational positive semidefinite matrix X and an integer k, it is NP-hard to distinguish fw(X) <= k from fw(X) > (1 + 1/256)k. | Lean proof assuming Håstad's theorem on E3-SAT Håstad's theorem on E3-SAT (J. Håstad, J. ACM 48 (2001), Theorem 6.5) is a hypothesis of the Lean statement. The inputs are a rational matrix X that is positive semidefinite and a natural number k. The witness gives a language in NP and does not cover Håstad's theorem. | none named |
| The gap problem for factor width stays NP-hard for inputs with k >= k_0, for every fixed integer k_0. | Lean proof assuming Håstad's theorem on E3-SAT Håstad's theorem on E3-SAT (J. Håstad, J. ACM 48 (2001), Theorem 6.5) is a hypothesis of the Lean statement. A natural number kmin is given. The inputs are a rational matrix X that is positive semidefinite and a natural number k >= kmin. The witness gives a number kmin and a language in NP and does not cover Håstad's theorem. | none named |
| There is an integer m >= 3 that has the property of the encoding theorem and for which the following is NP-hard. Given an integer k >= m and the rational triples of two strictly PPT DOC channels of the same order whose composition is entanglement breaking with coherence matrices of factor width at most m, distinguish TCP width at most k from TCP width greater than (1 + 1/256)k for the composition. | Lean proof assuming Håstad's theorem on E3-SAT Håstad's theorem on E3-SAT (J. Håstad, J. ACM 48 (2001), Theorem 6.5) is a hypothesis of the Lean statement. In the second part the inputs satisfy the promise that X is positive semidefinite. In the third part they satisfy the promise that both rational triples are real DOC triples of strictly PPT channels, the composition is entanglement breaking, both its coherence matrices have factor width at most m, and k >= m. The witness gives inputs that satisfy these promises and does not cover Håstad's theorem. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-31-v1 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v3 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `65842711b42b36caadc92160d596f40f413f3844defd7970aa17316020458d49`; of this copy: `7eaffbc2bdabfc10fa258806a4a8d257f2223e18bd3d0fd6441039ebe7f83dba`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `91b408f812d9686ef563f9758594273000dcaa83a27b6e42096bd04bb3b3aaab`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
