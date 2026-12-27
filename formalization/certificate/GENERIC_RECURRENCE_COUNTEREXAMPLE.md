# Generic two-axis recurrence counterexample

This is **not** a counterexample to any spider or tree-domination
conjecture. It concerns only an abstract inference from one-variable
recurrence propagation to simultaneous propagation in two independent
indices of an array of nonnegative polynomials.

Consider the array (F_{i,j}(x)) defined by the nine seeds in
`ShortSpider/GenericRecurrenceCounterexample.lean`. The file defines
the recurrence in one dimension then tensors it across two indices and
proves both identities for every (i,jge0):
```
F[i+3,j] = x*(F[i,j]+F[i+1,j]+F[i+2,j])
F[i,j+3] = x*(F[i,j]+F[i,j+1]+F[i,j+2])
```
All coefficients are nonnegative at every index. All 16 initial 4×4
polynomials admit the following coherent mode assignment:
```
1 1 2 2
1 2 2 3
2 2 3 3
3 3 4 4
```
Every directed adjacent step in that square is either 0 or 1. However,
the adjacent extended cells have coefficients
```
F[2,9]: 0 0 0 4999 29654 70215 100917 99465 70297 36589 13351 3034 323
F[3,9]: 0 0 0 0 6806 41299 103649 156264 157157 108513 53603 19540 5227 918 80
```
Their unique modes are 6 and 8, so no pair differs by at most one. Each
individual polynomial is unimodal. The file verifies recurrence
identities, nonnegativity, initial coherence, the two later modes, and
the impossibility of a later mode-step pair in Lean 4.19.0 using only
standard axioms. It is separate from the short-arm spider proof and does
not change its theorem or dependency closure.

See `generic-recurrence-counterexample-audit.txt` for the exact axiom
report.
