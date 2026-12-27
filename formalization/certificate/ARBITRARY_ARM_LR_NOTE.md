# Research note: LR order on arbitrary-length path-arm factors

This note is separate from the complete Lean proof of the short-arm
conjecture. It records a graph-specific structural route to the
arbitrary-length spider problem. The all-length factor argument below
is mathematical; an additional Lean formalization is planned. It does
**not** assert unimodality of arbitrary spiders or general trees.

## Factor definitions and recurrence

For a path of L vertices attached to a shared hub, use the selected
rank generating variable x. Define:

- A_L: arm subsets dominating all arm vertices when the hub is selected.
- B_L: arm subsets dominating all arm vertices when the hub is omitted.
- C_L: the subsets counted by B_L in which the first arm vertex is omitted.

For an empty arm, A_0=B_0=C_0=1; A_1=1+x, B_1=x, C_1=0;
A_2=B_2=2x+x² and C_2=x.

For L≥2, inspect whether the first vertex is selected. If the hub is
omitted and the first vertex is selected, the remaining L−1 vertices
are counted by A_(L−1). If it is omitted, the second vertex must be
selected, and the remaining L−2 vertices are counted by A_(L−2).
Therefore
```
B_L = x*(A_(L−1)+A_(L−2))
C_L = x*A_(L−2).
```
If the hub is selected, the first vertex may itself be omitted without
forcing the second vertex selected. Its remaining tail must be
dominated without the first vertex, giving A_L=x A_(L−1)+B_(L−1).
Combining the identities for L≥3 gives
```
A_L=x*(A_(L−1)+A_(L−2)+A_(L−3)).
```

## A likelihood-ratio sandwich closes under this recurrence

For nonnegative finite sequences p and q, write p ≼ q if
p_j q_i ≤ p_i q_j for all i≤j. This includes endpoints with zero
coefficients. Three elementary rules are enough:

1. Multiplication of both polynomials by x preserves ≼ (simultaneous
   shift by one).
2. If every summand in a family is ≼ every summand of another family,
   their sums are ordered. This follows on expanding every two-by-two
   determinant bilinearly. The same rule permits fixed one-sided
   addition of summands.
3. This LR relation is transitive through a **nonzero middle sequence**,
   without full-support assumptions. If p≼q≼r and q_i>0, multiply
   p_j q_i≤p_i q_j by r_i and q_j r_i≤q_i r_j by p_i and cancel q_i.
   If q_i=0 and q_j>0, the second inequality forces r_i=0. If both
   q_i=q_j=0, choose k with q_k>0; k≤j forces p_j=0 by p≼q, while k>j
   forces r_i=0 by q≼r. Thus every case yields p_j r_i≤p_i r_j.

The first four A-polynomials are 1, 1+x, 2x+x², and
2x+3x²+x³. Direct finite determinants verify
```
A_n ≼ A_(n+1) ≼ x*A_n,       n=0,1,2.
```

Induct for n≥3, denoting P=A_(n−3), Q=A_(n−2), R=A_(n−1),
S=A_n, M=Q+R. The previously proved LR steps imply
P≼Q≼R≼S. Hence P≼M, P≼S, M≼S and M≼M. By determinant
linearity, P+M≼M+S. Multiply both sides by x; the recurrence
gives A_n≼A_(n+1). For the upper bound, Q,R,S are each ≼S,
so M+S≼S. Multiply by x to obtain A_(n+1)≼x A_n.

Consequently this sandwich holds for every n≥0. Transitivity through
A_(n+1) gives A_n≼x A_n. Take adjacent determinant positions k+1,
k+2: A_n[k] A_n[k+2]≤A_n[k+1]². Thus every A_n is ordinarily
log-concave, without real-rootedness.

## Consequences for B and C

For L≥3, A_L=x(A_(L−3)+A_(L−2)+A_(L−1)) while
B_L=x(A_(L−2)+A_(L−1)). The dropped summand is LR-below both
remaining summands, so A_L≼B_L. The equality at L=2 and direct L=0,1
checks cover the remaining cases. Likewise C_L=x A_(L−2)≼B_L
for L≥2.

For L≥2, B_L≼B_(L+1) follows by comparing each of A_(L−2),A_(L−1)
with each of A_(L−1),A_L and taking shifted sums. To bound the upper
step, A_L≼B_L and A_(L−1)≼x A_(L−2)≼B_L, the second comparison
following by LR order of the two summands of B_L. Therefore
A_(L−1)+A_L≼B_L, hence B_(L+1)≼x B_L. Direct L=0,1 checks start
the chain. The same transitivity as for A gives ordinary LC of B.
For C_L with L≥2 it follows immediately from the shifted A sequence,
and the zero/constant cases are trivial.

The support of each of these factors has no internal holes: for any
valid selected subset of an arm, supersets within the allowed arm
vertices remain valid. In C, the first vertex is held omitted. This
allows the ordinary convolution LC results to be applied to products
of these arm factors.

## Remaining obstacle: the shared hub

For arbitrary arm lengths the selected-rank domination polynomial is
```
D(S,x)=x*product(A_L)+product(B_L)-product(C_L).
```
The above settles LR sandwiches and LC of the individual factors,
not LC/unimodality and mode-step behavior of this mixed polynomial.
LR and LC of nonnegative products alone do not settle the subtraction
or the mixture of the two hub states. This is the actual outstanding
global-spider problem. It is also not resolved by the generic
single-axis recurrence, as the companion verified generic two-axis
recurrence counterexample illustrates.

The separate exact DP test `arbitrary_arm_lr_checks.py` independently
enumerates arm domination states and tests recurrence identities,
support, global (not merely adjacent) LR determinants, LC, plus
sampled arbitrary-length spider mode steps. The JSON receipt records
the finite scope; it is corroboration, not an all-length proof.

To replay:
```
python arbitrary_arm_lr_checks.py --max-length 100 --spider-samples 1000
```
