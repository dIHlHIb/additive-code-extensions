# Lean verification

Run `sh check.sh` from the package root with Lean 4.19.0 or set LEAN to its executable. Sources live one level above this directory. Only Lean, Std and these modules are used. The script builds serially into a temporary directory and prints the proof dependencies.

[STATUS](../STATUS.md) maps the original four modules to the paper. The new modules cover these steps.

* Planes gives the field identities actually used, enumerates the plane, defines semilinearity, rays and the chosen projective cycle and proves scalar rigidity using two basis vectors and (1,a).
* Reduced indexes blocks by natural numbers below q, with anchor zero. Pure compares two images for unequal inputs. This writes a cancellation with opposite signs, also in odd characteristic. Mixed compares the image of a nonzero multiple of S^i v with the image of v. The proof constructs the inverse needed in normalization, then propagates a fixed ray around the cycle. The companion map need only be injective and preserve zero.
* Count gives the bijection as existence and uniqueness both ways between normalized passing maps and pairs consisting of a Boolean and a nonzero scalar. The two cases say R or SR is scalar.
* Support uses coordinates indexed by a block and a Boolean. It compares vanishing of all included linear forms on two sides of Part I. A pivot coordinate and two-term functionals suffice. Two shifts force zero anchors.
* Four checks the field and cycle from Section 5, applies the decision and count, and checks the support hypotheses on a nonzero single-block pair.

Field data and a Singer cycle are inputs. The projective row count, pure-weight proof and correspondence between passing maps and extensions of the two full codes remain outside Lean.

Author dIHlHIb. AI systems contributed to the proofs and text. No human expert or journal has reviewed the work.
