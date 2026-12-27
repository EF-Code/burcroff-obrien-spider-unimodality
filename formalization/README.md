# Short-arm spider formalization — verified milestone 1

**Status:** Partial formalization, not a Lean proof of Conjecture 3.7 yet.

Lean 4.19.0, Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The definitions `ShortSpider_arc`, `ShortSpider_adj`, `ShortSpider_coeff`,
`ShortSpider_hasMode` and `ShortSpider_modeStep` match the compiled
Prove2Me mission graph encoding (actual dominating subsets).

The fully verified theorem `ShortSpider.coeff_formula` connects the actual
coefficient to the closed expression in the manuscript:
```
F = (1+X)^(a+c)*(1+2*X)^(b+c)
    + X*((1+2*X)^b*(1+3*X+X^2)^c
         - (if a=0 then X^(b+c)*(1+X)^c else 0))
```
It holds for arbitrary a,b,c and every omission rank k <= graph order,
and its coefficients equal the selected-set count at reversed rank.

Modules:
- Graph: exact six arm position neighborhoods, symmetry, irreflexivity,
  exhaustive vertex cases.
- Local: global domination iff local arm and hub clauses, exact coefficient
  re-expression.
- Vertices: bijective label map between finite graph vertices and tagged arms.
- Config: exact finite subsets ↔ Boolean hub/arm assignments, local validity.
- Weight: weighted generating sum and coefficient identity.
- Formula: product-sum factorization, eight explicit local polynomial sums,
  correction of center-undominated configurations, final graph formula.

Run:
```sh
lake update
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```
All six modules were compiled with the pinned Lean/mathlib environment.
`AXIOM_AUDIT.txt` records 23 declaration axiom checks; only standard
`propext`, `Classical.choice`, and `Quot.sound` appear. No placeholders,
custom axioms, external certificates, or native computation axioms are
used in these verified modules.

**Remaining work:** Formalize weighted rank coupling, uniform analytic bounds,
log-concavity/likelihood-ratio preservation, exact finite bridge as theorem
(not a GMP receipt), exceptional mode computations, then assemble
`ShortSpider.conjecture37` on the actual graph count.
