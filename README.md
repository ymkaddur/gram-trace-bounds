# gram-trace-bounds

Lean 4 + Mathlib proofs of **trace bounds for Gram matrices** and of the one-dimensional step of
the **ellipsoidal metric optimum**, including the singular and product-of-balls cases.

Every statement is proved by the Lean kernel with no `sorry`, no warnings, and
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All of them are in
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

## Verify

```bash
lake exe cache get
scripts/audit.sh            # compiles each file and checks sorry, warnings and axioms
```

Pin: `leanprover/lean4:v4.33.1`, Mathlib `0df444a` (v4.33.1).
