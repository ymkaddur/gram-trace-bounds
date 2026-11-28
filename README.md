# gram-trace-bounds

Lean 4 + Mathlib proofs of **trace bounds for Gram matrices** and of the one-dimensional step of
the **ellipsoidal metric optimum**, including the singular and product-of-balls cases.

Every statement is proved by the Lean kernel with no `sorry`, no warnings, and
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The trace statements are in
[`GramTrace.lean`](GramTrace.lean). Eigenvalues $\lambda_i\ge0$ of a PSD Gram matrix $G$ satisfy
$\operatorname{tr}G=\sum\lambda_i$, $\operatorname{tr}\sqrt G=\sum\sqrt{\lambda_i}$ and
$\operatorname{rank}G=\#\{\lambda_i\neq0\}$.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | $\sqrt{\operatorname{tr}G}\le\operatorname{tr}\sqrt G$ | `sqrt_sum_le_sum_sqrt` |
| `[L-known]` | $\operatorname{tr}\sqrt G\le\sqrt{\operatorname{rank}G}\,\sqrt{\operatorname{tr}G}$ | `sum_sqrt_le_sqrt_rank_mul` |
| `[L-known]` | Scalar metric step: $\sqrt T\le a/2+T/(2a)$ for $a>0$, with equality at $a=\sqrt T$ | `sqrt_le_metric`, `metric_eq_at_opt` |
| `[L-known]` | **Singular case**: for $T=0$ the infimum $0$ over $a>0$ is not attained | `metric_not_attained_of_zero` |
| `[L-known]` | Product of balls: $\tfrac12\sum_j(D_j^2a_j+T_j/a_j)\ge\sum_jD_j\sqrt{T_j}$, with equality at $a_j=\sqrt{T_j}/D_j$ | `block_metric_ge`, `block_metric_eq_at_opt` |
| `[L-known]` | Block optimum versus a single ball: $\sum_jD_j\sqrt{T_j}\le\sqrt{\sum D_j^2}\,\sqrt{\sum T_j}$ | `block_le_global` |
| `[L-known]` | Gram of outer-product gradients: $\langle\mathrm{vec}(r_tx_t^\top),\mathrm{vec}(r_sx_s^\top)\rangle=(r_t^\top r_s)(x_t^\top x_s)$ | `gram_outer` |

## The matrix optimum ([`EllipsoidMetric.lean`](EllipsoidMetric.lean))

With $R=S^2$ ($S$ symmetric, invertible), $M=SAS$, $K=SGS$ and spectral data $M=U\operatorname{diag}(\mu)U^\top$
($U^\top U=I$, $\mu>0$), which the spectral theorem provides for every positive definite $M$:

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | Change of variables $e=Sv$: $\sup_{e\in S B_2}e^\top Ae=\sup_{\lVert v\rVert\le1}v^\top Mv$; $A^{-1}=SM^{-1}S$; $\operatorname{tr}(A^{-1}G)=\operatorname{tr}(M^{-1}K)$; $\operatorname{tr}(RG)=\operatorname{tr}K$ | `reduce_quadratic`, `reduce_inverse`, `reduce_trace_inv`, `reduce_trace` |
| `[L-known]` | Rayleigh: $v^\top Mv\le\lambda_{\max}$ on the unit ball, attained at a unit eigenvector | `quad_le_lmax`, `quad_attained` |
| `[L-known]` | $\operatorname{tr}K\le\lambda_{\max}\operatorname{tr}(M^{-1}K)$ for every PSD $K$ | `trace_le_lmax_mul` |
| `[L-known]` | **Lower bound** $\sqrt{\operatorname{tr}(RG)}\le\tfrac12\lambda_{\max}(M)+\tfrac12\operatorname{tr}(M^{-1}K)=J(A)$ | `metric_ge` |
| `[L-known]` | **Equality** at $M=\sqrt{\operatorname{tr}K}\,I$, i.e. $A^*=\sqrt{\operatorname{tr}(RG)}\,R^{-1}$ | `metric_attained` |

Together with the singular case above, where for $G=0$ the infimum is $0$ and is not attained, this
gives $\inf_{A\succ0}J(A)=\sqrt{\operatorname{tr}(RG)}$ in full matrix form. It was the open item of the
previous version.

## Weighted reader energy ([`ObligationEnergy.lean`](ObligationEnergy.lean))

For a finite family of real matrices $A_i$ and weights $w_i>0$, the energy
$E(e)=\sum_i w_i\|A_i e\|_2^2$ measures simultaneous deviations. Each summand is
nonnegative, so a single reader is controlled by its own weight. A supplied
diagonal factor $P^\top\operatorname{diag}(v)P$ evaluates the energy by first
computing $Pe$ and then accumulating the weighted squares.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | $e^\top(\sum_i w_i A_i^\top A_i)e=E(e)$ | `gram_energy` |
| `[L-known]` | $\ker(\sum_i w_i A_i^\top A_i)=\bigcap_i\ker A_i$ for positive weights | `kernel_eq_intersection` |
| `[L-known]` | $E(e)\le \epsilon^2$ implies $\|A_i e\|_2\le\epsilon/\sqrt{w_i}$ for $\epsilon\ge 0$ | `square_root_reader_bound` |
| `[L]` | A matching positive diagonal factor shares the simultaneous zero directions of the original readers | `factor_energy`, `pooled_zero_iff` |
| Refuted | Unit energy bounds every reader's length by one. Weight $1/4$ can permit length two | `rare_reader_example` |
| Refuted | A direction hidden from a present reader stays hidden under arbitrary transitions | `future_visible_direction` |

The normalization and kernel claims include finite families with empty index types.
The positive factor is an explicit hypothesis. Its discovery cost and the cost of
applying $P$ depend on the reader family. For prefix-sum readers, the same energy
can be evaluated with one running sum even though the reader matrix has full
rank. Verify the arithmetic and operation counts with `python scripts/check_prefix_energy.py`.

## Verify

```bash
lake exe cache get
lake --wfail build
scripts/audit.sh            # compiles each file and checks sorry, warnings and axioms
```

Pin: `leanprover/lean4:v4.33.1`, Mathlib `0df444a` (v4.33.1).
