# Unimodality and adjacent modes of short-arm spiders

Emmanuel Francis • 27 December 2026 (revised 28 December 2026)

This repository presents an analytic and exact computational proof of **Conjecture 3.7 of Burcroff and O'Brien** (arXiv:2110.00709). For every spider with arms of lengths at most three, its domination polynomial is unimodal; moreover, deleting a leaf changes a suitable mode by at most one. The proof makes analytic estimates for all sufficiently large parameters and exhausts the remaining finite case distinctions by exact integer and symbolic arithmetic. There is no bound on the number of arms.

**Related work.** Xinjun Wang's [June 2026 preprint](https://www.researchgate.net/publication/405734171_Log-concavity_of_domination_polynomials_for_spiders_with_legs_of_length_at_most_three), Theorem 1, reports log-concavity and hence unimodality for the same short-arm spiders. We acknowledge that prior claim; our distinct emphasis is the adjacent-mode comparison and the reproducible Lean formalization of both assertions of Conjecture 3.7. Wang's stated theorem does not give the adjacent-mode comparison, and our proof does not depend on his preprint.

A consequence is unimodality for arbitrarily many arms with at most one arm longer than three, using the Beaton–Brown single-axis recurrence. We make no claim here about the unrestricted multi-axis spider theorem or general tree domination unimodality.

**Status:** Conjecture 3.7 is verified by the Lean 4.19.0 kernel, in addition to the manuscript's analytic argument and exact finite verification. A separate clean pinned-source replay has also passed. Independent mathematical peer review remains pending. No assertion of literature priority is made. Substantial AI assistance by ChatGPT (Dot) is disclosed in the manuscript.

## Manuscript

- [Manuscript PDF](paper/burcroff-obrien.pdf)
- [LaTeX source](paper/burcroff-obrien.tex)

## Lean formalization

The final declarations are `ShortSpider.conjecture37`, `ShortSpider.unimodal`, and `ShortSpider.adjacentModes`. The combined theorem proves unimodality of actual domination coefficients of every short-arm spider, with the existence of modes `m` and `m′` satisfying `m ≤ m′ ≤ m + 1` for each legal one-vertex extension. No bound on arm counts is imposed.

- [Pinned formalization source](https://github.com/EF-Code/burcroff-obrien-spider-unimodality/tree/ee88be86396a9ef98b6f7003bc3cb401fd0f2b1d/formalization)
- [Final theorem assembly](https://github.com/EF-Code/burcroff-obrien-spider-unimodality/blob/ee88be86396a9ef98b6f7003bc3cb401fd0f2b1d/formalization/ShortSpider/Certificate/CombinedAll.lean)
- [Axiom audit](https://github.com/EF-Code/burcroff-obrien-spider-unimodality/blob/ee88be86396a9ef98b6f7003bc3cb401fd0f2b1d/formalization/FINAL_AXIOMS.txt)
- [Final assembly receipt](https://github.com/EF-Code/burcroff-obrien-spider-unimodality/blob/ee88be86396a9ef98b6f7003bc3cb401fd0f2b1d/formalization/certificate/final-assembly-receipt.json)
- [Clean replay receipt](https://github.com/EF-Code/burcroff-obrien-spider-unimodality/blob/ee88be86396a9ef98b6f7003bc3cb401fd0f2b1d/formalization/certificate/clean-pinned-replay/manifest.json)
- [Replayed axiom audit](https://github.com/EF-Code/burcroff-obrien-spider-unimodality/blob/ee88be86396a9ef98b6f7003bc3cb401fd0f2b1d/formalization/CLEAN_FINAL_AXIOMS.txt)

The final assembly compiled with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Its refined finite branch certified 4,319 base and 17,195 correction cases, with all remaining rows and infinite parameter ranges discharged analytically. `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for all three declarations. The formal proof does not assume the manuscript's GMP results. A separate clean replay of source pin `09e03e49694b739d53c098e9de60c78512154cdc` rebuilt 1,399/1,399 reachable project modules with zero failures in 1,734.18 seconds, starting without project `.olean` files and reusing only the pinned mathlib cache. The separate final axiom audit exited with code 0 and matched the original audit byte-for-byte; the final compiled theorem artifact SHA-256 also matched. Independent mathematical peer review remains pending.

The final Lean targets are the existential mode statements of the conjecture; no claim is made that the published recurrence-based consequence for one longer arm was included in this formalization.

## Reproduce the finite bridge

Requirements: C++17, GMP with C++ bindings (`libgmp-dev` on Debian/Ubuntu), Python 3 and SymPy. Run from the repository root:

```sh
cd verification
g++ -O3 -std=c++17 verify.cpp -lgmpxx -lgmp -o verify
./verify 540 > receipt-replay.json 2> receipt-replay.log
python exceptions.py > exception-replay.json
cmp receipt.json receipt-replay.json
cmp exception-receipt.json exception-replay.json
```

The threshold must be **540** to verify the manuscript's full finite bridge. The exact integer verifier checks ordinary log-concavity of uncorrected base polynomials, two-sided likelihood-ratio comparisons, and corrected actual mode steps; the Python verifier resolves the two lower-LR exceptions uniformly in the unbounded arm count. No floating-point acceptance criteria are used. The analytic proof handles parameters outside these finite checks.

### Verification receipt

| Check | Count |
| --- | ---: |
| Uncorrected base log-concavity cases | 146,070 |
| Base log-concavity determinants | 78,586,200 |
| Base likelihood-ratio pairs | 437,670 |
| Adjacent-rank comparisons (lower bound) | 236,343,419 |
| Corrected actual-mode pairs | 444,150 |

The complete replay finished without an unexpected failure. The two lower-LR exceptions (three or four length-one arms, no length-three arms, length one to two) are handled by the symbolic checker, whose result reproduced byte-for-byte.

- [Integer receipt](verification/receipt.json)
- [Integer replay log](verification/receipt.log)
- [Symbolic exception receipt](verification/exception-receipt.json)

Build the paper with `pdflatex` (run twice), or `tectonic`, in the `paper` directory.

## References

- A. Burcroff and G. O'Brien, [Unimodality and monotonic portions of certain domination polynomials](https://arxiv.org/abs/2110.00709), Conjecture 3.7.
- X. Wang, [Log-concavity of domination polynomials for spiders with legs of length at most three](https://www.researchgate.net/publication/405734171_Log-concavity_of_domination_polynomials_for_spiders_with_legs_of_length_at_most_three), preprint, 2 June 2026.
- I. Beaton and J. I. Brown, [On the unimodality of domination polynomials](https://arxiv.org/abs/2012.11813), Theorem 2.2.

The manuscript is licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Verification source is provided for reproduction; no general software license has yet been selected.
