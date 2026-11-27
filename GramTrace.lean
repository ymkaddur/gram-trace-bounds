import Mathlib

/-!
# Trace bounds for Gram matrices and the ellipsoidal metric step

For a positive semidefinite Gram matrix with eigenvalues `λᵢ ≥ 0`: `tr G = Σ λᵢ`,
`tr √G = Σ √λᵢ`, `rank G = #{i | λᵢ ≠ 0}`. Every claim is labelled:

* **[L] spectral chain**: `√(Σ λᵢ) ≤ Σ √λᵢ ≤ √#{λᵢ ≠ 0} · √(Σ λᵢ)` (`sqrt_sum_le_sum_sqrt`,
  `sum_sqrt_le_sqrt_rank_mul`);
* **[L] scalar metric step**: for `a > 0`, `√T ≤ a/2 + T/(2a)`, with equality at `a = √T`
  (`sqrt_le_metric`, `metric_eq_at_opt`). This is the one-dimensional step behind
  `inf_A ½ sup_{e ∈ R^{1/2}B₂} eᵀAe + ½ tr(A⁻¹G) = √tr(RG)`;
* **[L] singular case**: when `T = 0` the infimum `0` is **not attained** by any `a > 0`
  (`metric_not_attained_of_zero`);
* **[L] product of balls**: block scales give `½ Σ_j (D_j² a_j + T_j/a_j) ≥ Σ_j D_j √T_j` (any real `D_j`), with
  equality at `a_j = √T_j / D_j`, and `Σ_j D_j √T_j ≤ √(Σ D_j²) · √(Σ T_j)`
  (`block_metric_ge`, `block_metric_eq_at_opt`, `block_le_global`);
* **[L] temporal Gram of outer-product gradients**:
  `⟨vec(r_t x_tᵀ), vec(r_s x_sᵀ)⟩ = (r_tᵀ r_s)(x_tᵀ x_s)` (`gram_outer`).
-/

namespace GramTrace

open Finset

variable {n : ℕ}

theorem sum_sq_le_sq_sum (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => a i * a j) (fun j _ => mul_nonneg (ha i) (ha j))
    (Finset.mem_univ i)

/-- **[L]** `√(tr G) ≤ tr √G`. -/
theorem sqrt_sum_le_sum_sqrt (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) :
    Real.sqrt (∑ i, l i) ≤ ∑ i, Real.sqrt (l i) := by
  have hs : 0 ≤ ∑ i, Real.sqrt (l i) := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [Real.sqrt_le_left hs]
  have h := sum_sq_le_sq_sum (fun i => Real.sqrt (l i)) (fun i => Real.sqrt_nonneg _)
  simpa [Real.sq_sqrt (hl _)] using h

/-- **[L]** `tr √G ≤ √(rank G) · √(tr G)`. -/
theorem sum_sqrt_le_sqrt_rank_mul (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) :
    ∑ i, Real.sqrt (l i) ≤
      Real.sqrt ((univ.filter fun i => l i ≠ 0).card) * Real.sqrt (∑ i, l i) := by
  set S := univ.filter fun i => l i ≠ 0
  have hind : ∀ i, Real.sqrt (l i) = (if l i ≠ 0 then (1 : ℝ) else 0) * Real.sqrt (l i) := by
    intro i
    by_cases h : l i = 0
    · simp [h]
    · simp [h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => if l i ≠ 0 then (1 : ℝ) else 0)
    (fun i => Real.sqrt (l i))
  have hcard : ∑ i, (if l i ≠ 0 then (1 : ℝ) else 0) ^ 2 = S.card := by
    simp [S, Finset.sum_ite, ite_pow]
  have hsq : ∑ i, Real.sqrt (l i) ^ 2 = ∑ i, l i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hl i)
  rw [← Finset.sum_congr rfl fun i _ => hind i, hcard, hsq] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

/-- **[L] Scalar metric step**: `√T ≤ a/2 + T/(2a)` for `a > 0`. -/
theorem sqrt_le_metric {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) : Real.sqrt T ≤ a / 2 + T / (2 * a) := by
  have hs := Real.sq_sqrt hT
  have key : 0 ≤ (a - Real.sqrt T) ^ 2 := sq_nonneg _
  rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg T]

/-- **[L] … attained at `a = √T`** when `T > 0`. -/
theorem metric_eq_at_opt {T : ℝ} (hT : 0 < T) :
    Real.sqrt T / 2 + T / (2 * Real.sqrt T) = Real.sqrt T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  field_simp
  rw [Real.sq_sqrt hT.le]
  ring

/-- **[L] Singular case**: for `T = 0` the infimum over `a > 0` is `0` and it is not attained. -/
theorem metric_not_attained_of_zero {a : ℝ} (ha : 0 < a) :
    Real.sqrt 0 < a / 2 + 0 / (2 * a) := by
  simp; positivity

/-- **[L] Product of balls**: `½ (D² a + T/a) ≥ D √T` for `a > 0` and `T ≥ 0`. -/
theorem block_term_ge {a D T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    D * Real.sqrt T ≤ (D ^ 2 * a + T / a) / 2 := by
  have hs := Real.sq_sqrt hT
  have key : 0 ≤ (D * a - Real.sqrt T) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have : D ^ 2 * a + T / a = (D ^ 2 * a ^ 2 + T) / a := by field_simp
  rw [this, le_div_iff₀ ha] at *
  nlinarith [Real.sqrt_nonneg T]

theorem block_metric_ge (D T a : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hT : ∀ j, 0 ≤ T j) :
    ∑ j, D j * Real.sqrt (T j) ≤ ∑ j, (D j ^ 2 * a j + T j / a j) / 2 :=
  Finset.sum_le_sum fun j _ => block_term_ge (ha j) (hT j)

/-- **[L]** Equality at `a_j = √T_j / D_j` when `D_j, T_j > 0`. -/
theorem block_metric_eq_at_opt {D T : ℝ} (hD : 0 < D) (hT : 0 < T) :
    (D ^ 2 * (Real.sqrt T / D) + T / (Real.sqrt T / D)) / 2 = D * Real.sqrt T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  field_simp
  rw [Real.sq_sqrt hT.le]
  ring

/-- **[L]** The block optimum is at most the single-ball value: `Σ D_j √T_j ≤ √ΣD_j² · √ΣT_j`. -/
theorem block_le_global (D T : Fin n → ℝ) (hT : ∀ j, 0 ≤ T j) :
    ∑ j, D j * Real.sqrt (T j) ≤
      Real.sqrt (∑ j, D j ^ 2) * Real.sqrt (∑ j, T j) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ D (fun j => Real.sqrt (T j))
  have hsq : ∑ j, Real.sqrt (T j) ^ 2 = ∑ j, T j :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hT j)
  rw [hsq] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg (D j))]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)

/-- **[L] Temporal Gram of outer products**:
`Σ_{i,j} (r_t i · x_t j)(r_s i · x_s j) = (Σ_i r_t i r_s i)(Σ_j x_t j x_s j)`. -/
theorem gram_outer {p q : ℕ} (rt rs : Fin p → ℝ) (xt xs : Fin q → ℝ) :
    ∑ i, ∑ j, (rt i * xt j) * (rs i * xs j) = (∑ i, rt i * rs i) * (∑ j, xt j * xs j) := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end GramTrace
