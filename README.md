# When relabeling changes additive extendability

[Alderson, Problem 9.4](https://arxiv.org/pdf/2607.22297) asks whether equivalent additive codes must have projectively equivalent dual systems. The motivation is whether an additive extension of one code guarantees one for the other. Alderson had already separated unrestricted and additive extension, and showed that changing the declared field can change the answer.

**Even with the field fixed, relabeling can destroy additive extendability.** In [the paper](paper.pdf), Theorem 2 gives a pair for every nonprime prime power q. One permutation applied to every symbol preserves all Hamming distances. Both codes admit unrestricted extensions. Only the first admits an additive one.

## What is fixed

The base field F has order q. A symbol is a pair in F². An additive code is an F-linear space of words. Its dual system is the multiset of projectivized coordinate kernels in the message space. Broad equivalence permits a permutation of positions and independent symbol permutations.

An extension appends one symbol and raises the minimum distance by one. Deleting the new symbol must recover the specified code. For an additive extension the new symbol must be F-linear on that code. In these examples the permutation fixes the first entry of every symbol and applies a nonidentity field automorphism to the second. This is linear over the prime field, consistent with [Ball and Dixon, Theorem 4](https://arxiv.org/pdf/2107.07912).

## What changes

* **Extension in a fixed representation.** The longer codes in Sections 3–4 have dimension 4q over F. Composing the appended symbol with an invertible F-linear output map makes its restriction to the first anchor the identity. With this normalization there are exactly 2(q−1) choices before relabeling and zero afterward. The count keeps the old positions fixed.
* **The shorter geometric example.** [Ball, Gamboa and Lavrauw](https://arxiv.org/pdf/2012.06183) asked the corresponding question for generator spaces after Theorem 5. Theorem 1 applies [Johnson’s twisted partial spread](https://msp.org/iig/2006/3-1/iig-v3-n1-p07-p.pdf#page=2) and the [classical regulus test](https://www.math.uwaterloo.ca/~cgodsil/pdfs/bigGeom.pdf#page=245). Four positions give equivalent faithful additive MDS codes of size q⁴ whose dual systems have q+1 and two common transversal lines. This rules out a collineation. Four is the least possible length in that MDS class. Both short codes extend additively. This geometry is largely known: Johnson’s 2006 paper already gives the diagonal family and states when it is a regulus. The new part of Theorem 1 is only the translation into codes, the count for four components and the length bound.

## Reproduce

Run from this directory with Python 3.10 or newer and the standard library.

```sh
python3 check.py
```

The [expected output](expected.txt) takes seconds to reproduce. The program enumerates the short codebooks and projective lines. For the longer codes it computes actual generator rows and compares exact support masks. Scalar multiples have the same support, so one input per projective point suffices on each side. The last step uses the paper's normalization and forced block maps and tests all relative scalars.

| Instance at q=4 | Length | Minimum distance | Before and after |
|---|---:|---:|---|
| MDS | 4 | 3 | 5 and 2 common transversals |
| Extension | 106480 | 78848 | 6 and 0 normalized extensions |

## Formal scope

[STATUS.md](STATUS.md) gives the Lean 4.19.0 commands, the axioms reported and the review status. The sources address a conditional incidence obstruction, the cycle argument, and two specializations at q=4. These are the short encodings with a local incidence obstruction and the extension decision **given the reduced tests**.

Run `sh check.sh` for all modules. Given the field and a projective cycle, Lean now proves three further steps for every q. The reduced tests of Section 4 are solvable exactly when the companion automorphism is the identity. The normalized solutions correspond one to one to a choice of two cases and a nonzero scalar, which gives 2(q−1). If the two halves of a mixed message agree on all coordinates of Part I of the table in Section 3, they are proportional and vanish on the anchor block. [Module notes](lean/README.md) describe the four-element examples. The independent reviews described below concerned the earlier sources, except for the comparison of the added statements.

The general finite-field constructions, the interpretation of projective collineations on representatives, transversal counts, shortest MDS length, long-code parameters and minimum supports, full reduction to the tests and exact counts for actual code extensions are paper proofs. The [TeX source](paper.tex) uses Latin Modern.

## Limits and review

If an encoder must remain linear over F, check the appended symbol in the representation that will actually be used. The longer example permits repeated positions and makes no claim to efficiency or shortest length. The construction requires a nonprime base field and leaves the prime-base question open.

AI systems did much of the work on the proofs, programs and text. Independent AI reviews re-derived the proofs, checked the formal statements, tested the constructions with separately written programs and built the Lean files from a fresh copy with Lean 4.19.0. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.

GitHub user dIHlHIb. The code is licensed under MIT and the text under CC BY 4.0. See [LICENSE](LICENSE).
