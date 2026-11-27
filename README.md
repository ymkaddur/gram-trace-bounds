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

## Scope

The full matrix statement
$\inf_{A\succ0}\tfrac12\sup_{e\in R^{1/2}B_2}e^\top Ae+\tfrac12\operatorname{tr}(A^{-1}G)=\sqrt{\operatorname{tr}(RG)}$
reduces, through $M=R^{1/2}AR^{1/2}$ and its largest eigenvalue, to the scalar step proved here.
That reduction is **open** in this repository: it is not formalized yet. When $G=0$ the
infimum is approached and never attained, which is the singular case above.

## Verify

```bash
lake exe cache get
scripts/audit.sh            # compiles each file and checks sorry, warnings and axioms
```

Pin: `leanprover/lean4:v4.33.1`, Mathlib `0df444a` (v4.33.1).
