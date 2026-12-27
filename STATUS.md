# Verification status

**Original four modules and paper.** Independent paper and source review and independent Lean build complete. Independent AI reviews re-derived the argument, checked the Lean statements, built the four files from a fresh copy and tested altered statements. No human expert has reviewed the work.

## Lean 4.19.0

The modules use only core, Std and the included sources. Run `sh check.sh` for the full current build. LEAN may name the executable. The original four-module check was as follows.

```sh
export LEAN_PATH=.
lean -j1 -o Rigidity.olean Rigidity.lean
lean -j1 General.lean
lean -j1 Extension.lean
lean -j1 Cycle.lean
```

An independent build from a fresh copy with Lean 4.19.0 succeeded for all four files. The `#print axioms` output lists only `propext`, `Classical.choice` and `Quot.sound`. Some theorems use none of them, including `no_collineation` and `success`. The sources use `decide` and `decide +kernel`, with no `native_decide`, `sorry` or new axioms. Four altered versions were rejected by Lean, each changing one line so that the statement becomes false: dropping `s ≠ t` from `Four` in General.lean, removing the twist from `Linear` in Extension.lean, allowing step 1 in `avoid` in Cycle.lean, and replacing the twisted coefficient by the untwisted one in Rigidity.lean. As a non-vacuity check, the identity map satisfies the conditions of `Carries` when the twisted target is replaced by the original code. The statements below describe the source.

### Correspondence to the paper

* **Rigidity.lean, Section 2.** F has elements z, e, w, b for zero, one, w and w+1. The coordinate indices z, e, w, b order the kernels as B=0, B=A, B=wA (or its twist), A=0. The encoding uses addition in characteristic two. field_checks verifies the scalar table. linear, faithful, recover and exact_three concern the two explicit encodings on four field entries. flip_twice, tau_twice and equivalent give alphabet and message involutions and compatibility. no_collineation rules out even the weaker conditions Carries. A collineation would give these by choosing nonzero point representatives, preserving spans, permuting the four kernels and hitting the point represented by (0,(1,1)). Here the first zero is a row. The proof uses this local obstruction in place of counting all transversals.
* **General.lean, Section 2.** no_carry proves the incidence obstruction for any scalar operations satisfying Laws. Directions requires nonzero coefficient pairs with any two differently indexed pairs spanning all the others. Four specifies the two axes, diagonal and graph with two distinct diagonal entries. Carry states necessary incidence properties. sample instantiates the structural hypotheses at q=4. The field and projective interpretation and the existence of suitable directions for every nonprime q are in the paper.
* **Extension.lean, Section 4.** In characteristic two the pure tests reduce to unequal images on any unequal anchor and block values. Mixed tests forbid equality between the images of a nonzero multiple of S^i v and of v. Pass includes linearity and, on the relabeled side, semilinearity with squaring. The index none means the anchor and the other indices are 1, 2, 3. success and failure prove dichotomy for these explicit tests over the field of order four. dichotomy combines both cases. The derivation of Pass from the actual long codes is outside Lean.
* **Cycle.lean, Section 4.** alternatives assumes every point reaches every other in at most q steps and q+1 steps return each point. For an injection avoiding steps 1 through q−1 everywhere it gives the identity or a backward shift. This applies to a cycle of length q+1 without requiring minimal period in the definition. sample checks orbit hypotheses and an admissible map on five points.

### Additional Lean proofs

The abstract and Section 5 of the unchanged paper describe the earlier scope. Lean now proves the general semilinear argument and the exact parameterization for the Section 4 tests. Given the field operations and chosen cycle, `Planes.extensionTests` proves solvability exactly for identity companion, and `Planes.counted` gives one normalized map per Boolean and nonzero scalar and conversely, hence 2(q−1) for a field of size q. The bijection is proved directly. No cardinal library is used. `Planes.mixedSupport` also proves that Part I agreement on all included forms forces proportionality and zero anchors. See [module notes](lean/README.md) for the hypotheses and examples. The new printed theorems use only propext, Classical.choice and Quot.sound. The earlier independent reviews do not cover these additions. An independent AI reader compared the added Lean statements with the text.

### Outside the formal proofs

Lean does not construct all finite fields or count the transversals, prove the short length minimality, or derive the long code parameters, minimum supports and reduction to Pass. For the reduced tests the universal semilinear argument and exact normalized count are now checked as described above. The count for actual code extensions still needs the correspondence. The Python check is independent of Lean. It checks the actual coordinate lists for q=4 and uses the paper's dimension reduction to test normalized extensions.
