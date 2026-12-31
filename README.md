# A Lean 4 proof that r(7) = 24 (OEIS A373728)

Write a word around a circle. It is *good* for n letters if every ordering of the n letters can be read from it as a subsequence:
start anywhere, go around at most once in one fixed direction, and skip letters as needed. r(n) is the least length of a good word.
[A373728](https://oeis.org/A373728) lists r(2..6) = 2, 4, 8, 12, 17.

**This repository contains a Lean 4 proof that r(7) = 24, both that 24 letters are enough and that 23 are not. The value itself is not new
here:** see [Earlier work](#earlier-work).

Status: **not peer reviewed.** Produced with an AI assistant (Claude) under the direction of the
depositor; see [AI_DISCLOSURE.md](AI_DISCLOSURE.md).

| claim | evidence |
|---|---|
| r(7) ≤ 24 | the word `123145267314267541327654`: all 5,040 orderings found, by `code/check_words.py` and in Lean (`lean/Good24.lean`, checked by the kernel) |
| r(7) ≥ 24 | no good word of length 23: two separately written exhaustive searches (`code/search.cpp`, `code/setcover.cpp`), and a Lean proof whose search is run by compiled code (`lean/None23.lean`, `native_decide`) |
| both | Lean theorem `r7 : IsR 7 24` in `lean/Seven.lean` |

## Earlier work

- H. Gupta (1981) [1] conjectured that r(n) is about n²/2; the form r(n) ≤ n²/2 is problem E22 in Guy's *Unsolved Problems in Number Theory*.
  E. Lecouturier and D. Zmiaikou (2012) [2] proved r(n) ≤ n²/2 for even n and gave r(7) ≤ 25.
- r(7) ≤ 24: posted by A. Ever-Hadani in a [log dated 29 August 2026](https://github.com/adamhadani/superpatterns/blob/main/experiments/w4-alphabet-rosary/log.md).
- **r(7) = 24: DannyExperiments, [The shortest rosary on seven symbols](https://github.com/DannyExperiments/seven-symbol-rosary)**, 24–25 November
  2026, [doi:10.5281/zenodo.24518488](https://doi.org/10.5281/zenodo.24518488). It excludes length 23 by exhaustive search with four programs and
  checks the upper bound in Lean. Its README states that the lower bound is not formalized (read on 31 December 2026).
- r(n) ≤ (n² − 1)/2 for every odd n ≥ 3, with a Lean proof: [osick/gupta-cyclic-covers](https://github.com/osick/gupta-cyclic-covers), December
  2026, [doi:10.5281/zenodo.25007485](https://doi.org/10.5281/zenodo.25007485).

The work here was done on 30 and 31 December 2026 without knowledge of the last three items, which were found in a literature search
afterwards. It therefore confirms the value independently. The new part, as far as we could find, is the Lean proof of the lower bound
r(7) ≥ 24, together with the same for the known values r(2..6). The deletion step used below is also used in the November work.

## Why the search is complete

1. *Shorter words.* Repeating a letter in a good word gives a longer good word. So if length 23 is impossible, every shorter length is too.
2. *Deleting a letter.* Let w be good for n letters and let x be a letter that occurs most often, c times, so c ≥ L/n for length L. Delete all
   copies of x. Every ordering of the other letters extends to an ordering of all n letters, which can be read from w; so what is left is
   good for n − 1 letters, has length L − c, and contains no letter more than c times.
3. *Putting it back.* So every good word of length L arises from a shorter good word by inserting c copies of one letter. It is enough to do
   this for one word of each class under rotation, reversal and renaming of the letters.

For 7 letters and length 23 the last step starts from 142,728 classes with c = 4 (6 letters, length 19), 2,720 with c = 5 (length 18) and 24
with c = 6 (length 17). For larger c nothing is left, because r(6) = 17. About 1.1 billion insertions remain, and none gives a good word.

In Lean, steps 1 to 3 are the theorems `lower`, `good_del` and `gen_complete` in `lean/Rosary.lean`. They hold for every n and use only
Lean's standard axioms.

## The Lean statement

```lean
def Good (n : Nat) (w : List Nat) : Prop :=
  ∀ p : List Nat, p.Perm (List.range n) → ∃ u v, w = u ++ v ∧ p.Sublist (v ++ u)
def IsR (n r : Nat) : Prop := (∃ w, Good n w ∧ w.length = r) ∧ ∀ w, Good n w → r ≤ w.length

theorem r7 : IsR 7 24
```
`List.range n` is 0, 1, …, n − 1, `Perm` means "is a reordering of", and `Sublist` means "is a subsequence of" (gaps allowed). The word may
contain other numbers as well; that does not help. `lean/Small.lean` proves the known values r(2..6) from the same theorem.

`r7` depends on the axioms `propext`, `Classical.choice`, `Quot.sound` and one more, which says that the compiled search for length 23
returned the empty list. For that step the Lean compiler and runtime are trusted as well as the kernel.

## Reproduce

```sh
python3 code/check_words.py 123145267314267541327654   # the upper bound, under a second
sh reproduce.sh                                        # everything outside Lean (about 5 minutes; Python 3 and a C++17 compiler)
sh lean/build.sh                                       # the Lean proof (about 40 minutes; needs only Lean 4.34.1 on PATH)
```
The scripts write to `runs/` and `lean/build/` (or to a directory given as argument) and stop if it is not empty. They end with `REPRODUCED`
and `BUILD OK`. `logs/` holds their output from the run described in [CHECKS.txt](CHECKS.txt). `SHA256SUMS` lists the sha256 of every other
file (`shasum -a 256 -c SHA256SUMS`).

## Cite

Version 1.0.0 is archived at Zenodo: [doi:10.5281/zenodo.25840753](https://doi.org/10.5281/zenodo.25840753). The DOI for all versions is
[10.5281/zenodo.25840752](https://doi.org/10.5281/zenodo.25840752). For the value r(7) = 24, please cite the earlier work listed above.

## Limits

- The two C++ programs are separate, but both use the deletion step above. The Lean proof covers that step.
- The lower bound in Lean uses `native_decide`, as described above. A proof checked by the kernel alone was not attempted.
- The literature search did not cover Google Scholar, MathSciNet or zbMATH, and Gupta's paper itself was not seen.
- The number of good words of length 24 is not known. The search for length 23 is complete; no complete search for length 24 was made.
- The Lean toolchain was a local copy of the 4.34.1 release; its files were not compared with the hashes of the official release.
- No human has reviewed the proof or the programs line by line. The reviews were made by AI agents.

## References

1. H. Gupta. On permutation-generating strings and rosaries. *Combinatorics and Graph Theory*, Lecture Notes in Mathematics 885, 272–275,
   Springer, 1981. [doi:10.1007/BFb0092270](https://doi.org/10.1007/BFb0092270)
2. E. Lecouturier, D. Zmiaikou. On a conjecture of H. Gupta. *Discrete Mathematics* 312(8), 1444–1452, 2012.
   [doi:10.1016/j.disc.2011.12.027](https://doi.org/10.1016/j.disc.2011.12.027), [arXiv:1009.5106](https://arxiv.org/abs/1009.5106)
