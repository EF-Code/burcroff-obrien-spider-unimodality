# Short-arm spider formalization

**Current status:** The unconditional Lean proof of Burcroff–O'Brien
Conjecture 3.7 has compiled and passed the kernel in the pinned Lean 4.19.0 /
Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` environment. Independent
mathematical review is pending. A separate clean-checkout replay of all 1,399 reachable source modules
completed with exit 0, and the final axiom audit matched byte-for-byte.

The final theorem is [`ShortSpider.conjecture37`](ShortSpider/Certificate/CombinedAll.lean).
It proves unimodality and all three adjacent leaf-extension mode steps for
the actual dominating-set coefficients of every canonical short-arm
spider, with no bound on the number of arms. The separate theorems
`ShortSpider.unimodal` and `ShortSpider.adjacentModes` are projections of
the same proof. This is the short-arm result, not the unrestricted
tree-domination conjecture.

- [Exact statement and axiom audit](FINAL_AXIOMS.txt): only `propext`,
  `Classical.choice` and `Quot.sound` are used by the final theorem.
- [Final assembly receipt](certificate/final-assembly-receipt.json): exit
  0 on the unconditional theorem, with source and output SHA-256.
- [Base certificates](certificate/packed-base-receipt.json): 4,319 retained
  cases, 183 finite rows.
- [Correction certificates](certificate/packed-correction-receipt.json):
  17,195 retained cases, 181 finite rows.
- Every retained finite case was accepted using Lean's kernel, with
  `decide +kernel` and proved soundness/equivalence; external native
  diagnostic receipts are historical corroboration, not theorem axioms.
- The clean pinned checkout at commit
  `09e03e49694b739d53c098e9de60c78512154cdc` matched all 1,399 reachable
  source modules byte-for-byte. The replay started with no local project
  `.olean` files and reused only the pinned Mathlib build cache. All 1,399
  modules passed in 1,734.18 seconds with four workers. The reconstructed
  [complete replay receipt](certificate/clean-pinned-replay/manifest.json)
  contains each source and olean hash, and the separate
  [clean final audit](CLEAN_FINAL_AXIOMS.txt) matches the original exactly.

To rebuild in a clean checkout, install the pinned Lean version, obtain
the matching Mathlib cache, then run the bounded-concurrency complete
closure rebuild:

```sh
lake update
lake exe cache get
lake env python certificate/rebuild_pinned.py --root . --module ShortSpider --workers 4 --receipt clean-replay.json
lake env lean FinalAudit.lean
```

The archived milestones below record the historical development path.
Any older statements of incomplete finite certificates describe the
status **at that milestone**, not the current final proof.

## Historical milestone 1: graph encoding and coefficient formula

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

**Remaining work at this historical checkpoint:** Formalize weighted rank coupling, uniform analytic bounds,
log-concavity/likelihood-ratio preservation, exact finite bridge as theorem
(not a GMP receipt), exceptional mode computations, then assemble
`ShortSpider.conjecture37` on the actual graph count.

## Milestone 2: exact computational and analytic foundations

Additional verified modules:
- `Modes`: mode transport and reflection, global LR mode sandwich, and
  adjacent-to-global LR on positive support.
- `ExactCoeffs`: executable exact integer-list arithmetic, with all
  multiplications, shifts, additions and subtractions proved equivalent
  to polynomial coefficients. The main executable theorem
  `ShortSpider.Exact.at_spider_eq_actual` certifies every coefficient
  against the actual dominating-set count, for all parameters.
- `FiniteChecks`: exact LC/LR/mode test programs and soundness theorems,
  including precise finite bridge interpretation.
- `FastChecks`: streaming LC and LR comparisons, mode checks and first-mode
  certificates, all proved sound.
- `FinitePilot`, `FastPilot10`: **kernel-certified bridge bound 10**.
  Complete exact evaluation covers 55 base LC cases, 155 base LR pairs,
  and 275 corrected mode pairs (with the designated lower-LR exceptions
  explicitly flagged). This is a partial finite bridge, not bound 540.
- `AnalyticScalars`: explicit exponential threshold starting at 539,
  perturbation vs reference margin, central bounds, distinguished bit
  and pair scalar inequalities, inverse-ratio gap, log Lipschitz,
  slope estimate, adding-bit lower and upper LR margins, replacement
  lower LR margin, scalar Newton log reserve.
- `Coupling`: generic global LR implies cumulative stochastic order
  (prefix–tail double sum), cumulative mass formula and feasibility of
  downward high-bit transport, mass order comparison, normalized
  probability and per-bit bounds.
- `WeightedBounds`: all weighted reference polynomial coefficients satisfy the exact adjacent rank bounds (weights in [1,2]), proven by induction through multiplication by each bit factor. Positivity through the degree, zero beyond the degree, strict corrected prefix and reference nonincreasing suffix follow.
- `Convolution`: global LR and global LC (expressed as LR relative to the shift) are preserved by multiplication by an arbitrary power of every nonnegative linear factor, including the common (1+2z)^b factors in the manuscript. The determinant proof handles zero-support endpoints.
- `Newton`: genuine Newton inequalities for all weighted reference products, by direct induction on linear factors. The four-coefficient determinant proof reduces its residual to an exact square; it requires neither real-rootedness machinery nor a custom axiom. Gives the actual needed Newton reserve and ordinary log-concavity.
- `QuadraticConv`: quadratic TP2 convolution preserves global LR and LC; support-sensitive LR transitivity and no-hole proofs.
- `RankOrder`: actual switched polynomial is LR-below the reference and reference is LR-below the correction (when applicable). These are direct determinant/factor proofs, not conditional probabilistic claims. The nonnegative successful factor lies below the reference and has decreasing relative rank coefficients. Actual strict prefix and nonincreasing suffix are kernel verified.
- `LCAssembly`: ordinary LC of the switched factor and mixed-determinant reserve inequality.
- `Suppression`: central suppression of the actual switched and successful coefficients by exp(-(a+c)/36) relative to the reference. A new discrete proof successively replaces pair or low factors, each losing at least a 1/36 fraction; avoids formalizing a real integral. Upper coefficient-ratio bounds include zero-support endpoints.
- `CorrectionLC`: the exact high-rank deletion inequality, binomial correction and triple-ratio growth/convexity; proves ordinary LC of the actual successful factor for all parameters.
- `CentralLC`: actual central determinant and analytic unimodality theorem when s=a+c >=539 and m <=3s+2.
- `AllDegreeLC`: **the full infinite large-s unimodality theorem** for all a+c >=539, independently of b. Uses unimodality preservation under linear convolution and agreement through the mode interval when correction starts later. This is not yet the unrestricted conjecture, as the finite small-s cases and adjacent mode theorem remain.
- `ReferenceCurvature`: exact weighted reference inverse-rank curvature, via polynomial derivatives and monotonic expected counts deduced from LR order. In particular vacancy mass drops by between one and two, inverse-rank increments lie between 1/(2m) and 17/m on the central interval. No conditional probability coupling assumption.
- `PerturbationSlope`: replaces nested stochastic subset coupling with coefficient inequalities from the common high-bit factors. Proves the actual central decrement 0 <= H_i-H_(i+1) <= 17s exp(-s/36)/m, including correction. A slightly larger constant than the manuscript; the large-s margin needs the corresponding strengthened numerical threshold.
- `LogPerturbation`: actual logarithmic correction variation <= (38s+17) exp(-s/36)/m on central ranks, and explicit strengthened numerical threshold still starts at s=539. The graph-level factorization of log actual coefficients is exact.
- `ReferenceMargins`: exact logarithmic central reference LR margins for all three extensions, including a direct factorization for the upper replacement margin.
- `LargeModeStep`: **the full infinite large-s adjacent-mode theorem** (s >=540) for all three extensions and arbitrary b, for actual first omission modes. All analytic work of the large-s case is now assembled in Lean, with no probabilistic coupling assumptions.
- `GraphAssembly`: exact reversal into the public graph-level selected-variable coefficient definitions. `unimodal_large` and `adjacentModes_large` are genuine restricted versions of the Prove2Me targets, with only the threshold hypothesis.
- `SmallBridge`: small-s unimodality lifted from the finite bridge using verified LC and unbounded high-factor convolution, including center correction. `unimodal_of_bridge` proves the exact full graph-level unimodality statement conditional only on the boolean kernel certificate through 540. That certificate remained open at the time.
- `SmallModeStep`: all unbounded-b small-s LR lifting and correction cutoff formally assembled.
- `Exceptions`, `ExceptionSigns`, `ExceptionSmall`, `ExceptionAssembly`: two exceptional replacement families fully handled, every b. 24 strict symbolic adjacent signs for b >=30, plus 60 exact small-b pairs verified by six separate decide +kernel proofs.
- `ConditionalTheorem`: **the entire precise public combined conjecture follows from the single executable finite bridge premise** Exact.bridgeFast 540=true. All mathematical branches are proved; the only unclosed obligation is actual kernel certification of that finite equality.
- SharedBridge, LinearRecurrence, ChunkCertificate: exact equivalence of row-shared and O(degree) linear-recurrence executable checkers to the original finite bridge; chunk coverage and final assembly are proved. Resumable five-case chunks run with decide +kernel only; source and build receipts are retained.
- `Closure`: central LC plus monotone prefix/suffix implies unimodality;
  strict adjacent inequalities bound a mode to the two required ranks.

**Exact computation policy.** Both pilot theorems use `decide +kernel`;
no compiler-trusted native_decide axiom is used. The ordinary checker's
bound-10 verification took 58.5 seconds with kernel evaluation; the
streaming check took 21.1 seconds. A monolithic bound-20 streaming proof
was killed by the resource limit (exit 137); a 20-row compilation was
interrupted when system memory approached exhaustion. Further chunking,
sharing of coefficient recurrence states, and/or sharper mathematical
finite reductions are necessary to close the full 540 bridge. Failed
experiments are not presented as certificates.

**Still open in Lean:** exactly one concrete executable finite bridge
certificate, `Exact.bridgeFast 540 = true`. The final theorem
`ShortSpider.conjecture37_of_bridge` has this equality as its only
explicit premise and states the full Prove2Me combined graph-level
assertion. This premise has not yet been proved in Lean. The external
GMP receipt is not substituted for kernel evaluation.

### Finite certificate campaign

The only remaining premise is purely executable, but the kernel
evaluation workload is substantial. LinearRecurrence replaces repeated
coefficient polynomial multiplication with an exact recurrence derived
from the weighted and switched polynomial derivative identities.
ChunkCertificate proves the partition into independent chunks of five
cases, and also proves that all successful rows imply the original
bridgeFast equality. Run certificate/generate_chunks.py in a
Mathlib-configured Lean environment. It records actual exit status,
elapsed times and source/output SHA-256, and resumes completed chunks.
No native compiler evaluation is accepted as a formal certificate.

Benchmarks on the development environment: the streaming bound-10
pilot took 21.1s; shared-row bound-10 took 21.3s; linear-recurrence
bound-10 took 35.0s (slower at very small sizes). At a=0,c=50 a single
shared-base case took 6.80s versus 3.49s using the linear recurrence.
All four initial actual-540 row-zero base chunks (a=0..19) passed;
first two use the previously verified pilot, next two are fresh kernel
computations. An independent interpreter run of the entire 540-row
checker was interrupted before the first row completed, so no full
executable or kernel success is claimed.

The 540-row domain requires over 58,000 five-case chunks; a full run
has not been completed. The paper's external GMP receipt remains
evidence separate from the Lean kernel.

### Compiled diagnostic and tighter analytic mask

A standalone Lean core executable implements the same optimized exact
checker, with the kernel-checked theorem NativeCore.linearBridge_eq
proving its mathematical equivalence to the original bridgeFast
function. Build in formalization using standard Lean 4.19.0 tools:

    export LEAN_PATH="$PWD"
    lean -o ShortSpider/NativeCore.olean -c /tmp/NativeCore.c ShortSpider/NativeCore.lean
    lean -c /tmp/NativeRun.c NativeRun.lean
    leanc -O3 -o /tmp/spider-native /tmp/NativeCore.c /tmp/NativeRun.c
    /tmp/spider-native 0 540

Six independent compiled shards covering every row 0 through 539
completed successfully in 352 seconds wall time. The receipt includes
exact row IDs, compiler version and hashes. **This is a trusted-compiler
runtime diagnostic, not a kernel proof of the boolean equality.** No
native_decide theorem or compiler axiom was introduced.

TightSuppression and TightMask improve the central bound to the exact
rational amplitude (9/11)^a (139/143)^c with all extension margins proved.
The central band is narrowed to p±2, allowing the analytic mask at base
degree 300 instead of 540. MaskedBridge proves the full combined goal
conditional on Exact.maskedBridge 540=true. Exact integer recount:
31,829 retained base cases vs 146,070, and 132,345 retained correction
cases vs 148,230. 33,244 expensive five-case chunks vs 59,292. The
mask is proved monotone separately in a and c, and MaskedChunkCertificate
checks one cutoff per row to cover its skipped suffix. The full pure
kernel certificate remains incomplete.

### Stronger half-rank correction reduction

HalfRank proves that for a<=2 the actual first mode is at least the
half-degree floor, using symmetric LC polynomial comparison and the
exact vanishing of the center correction on the prefix. HalfSuppression
then proves central suppression (9/13)^a (205/221)^c, including the
full logarithmic perturbation bound. HalfMask assembles all three
adjacent steps for source a<=1. CheckerComplete proves the converse
direction of the exact mode-checker soundness theorem, so StrongMask
formally certifies all omitted corrected-mode checks analytically.

The exact retained bridge now has 31,829 base cases and 17,195 corrected
cases, only 10,082 expensive five-case chunks (83% fewer than the
original 59,292). All correction cases for c>=181 and all entire rows
for c>=510 are proved with two small kernel cutoff certificates and
monotonicity, without evaluating their polynomial determinants.
The newest full conditional target is conjecture37_of_strongMasked.

The compiled native masked checker passed all 540 rows in 283 seconds;
the strongest masked checker passed all 540 rows in 21 seconds (six
parallel shards). Their mathematical equivalence to the corresponding
formal checkers is proved in NativeMaskedEquivalence and
NativeStrongEquivalence. The native receipts and row logs are separate
from pure-kernel proof results.

For the strongest pure-kernel campaign run
certificate/generate_strong_chunks.py. It reuses existing base chunk
certificates from the earlier mask, only runs the retained correction
rows, and assembles individual StrongRow declarations. The final
assembly (--final) refuses to run while any required row is missing.
The full kernel-only certificate remained incomplete at that checkpoint.

### General half-prefix

`GeneralHalfPrefix.lean` proves, for every triple of arm counts, strict
increase of the omission coefficients until the middle reference rank. The
proof uses a centered-interval decomposition of symmetric unimodal kernels
and a reflection comparison for the binomial factor with its additional
rank-one term. It supplies an improved, unconditional lower bound on the
first mode. `WideHalfBounds.lean` and `WideReferenceMargins.lean` establish
the accompanying 48–70% central perturbation and extension margins.
These analytic refinements do not yet discharge the exact finite premise
of the full graph theorem.

The widened all-triple mask is now connected to the exact graph theorem:
`conjecture37_of_masked_wide` requires only
`Exact.maskedBridge_wide 540 = true`. The remaining exact domain contains
9,230 base cases (1,920 five-case chunks) and 17,195 correction cases
(3,511 five-case chunks), a total of 26,425 cases and 5,431 chunks.
All rows c ≥ 183 are discharged by `Exact.wideMaskedRow_high`, with
no polynomial determinant enumeration. The pure-kernel finite evaluation
remained incomplete at that checkpoint; earlier native receipts are not substitutes.

### Packed pure-kernel correction certificates and combined mask

The finite corrected mode-step branch is now fully certified, not merely
native-tested. A polynomial is evaluated as a carry-free large integer
in base 2^w, with a rigorously proved bound on each coefficient digit.
Per-rank guard bits certify both monotonicity directions using two
bitwise comparisons, and a candidate first-mode index is checked for
positivity and strict entrance. The candidate generator is untrusted;
all candidate checks use `decide +kernel`. Generic soundness is in
`PackedDigits`, `PackedModeCheck`, `PackedSpider`, `PackedFast`, and
`PackedCorrection`. The 181 finite correction rows (17,195 cases) are
assembled in `ShortSpider/Certificate/PackedAllCorrections.lean`, giving
`Packed.allCorrectionCases` for every c and b<c+5, including the analytic
high-c branch. Its only axioms are propext, Classical.choice, Quot.sound.

The low-degree analytic mask introduces an alternative 45–75% central
interval and suppression factor (3/4)^a(19/20)^c. Combined with the
previous wide mask it leaves exactly 4,319 base cases (940 old-style
five-case chunks). All other base rows follow from verified analytic
theorems. Packed decoding is proved equal to the original exact
coefficient generator, so it can accelerate the remaining pure-kernel
LC/LR checks. The final combined theorem was conditional on
`Exact.maskedBridge_combined 540 = true` at that checkpoint.
The unconditional equality and final graph theorem are now assembled in
`ShortSpider/Certificate/CombinedAll.lean`.
