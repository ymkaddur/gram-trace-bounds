import Mathlib

/-!
# The ellipsoidal metric optimum, in matrix form

Let `R = S S` with `S` symmetric and invertible, `A` positive definite, `G` positive semidefinite,
and `J(A) = ½ sup_{e ∈ S·B₂} eᵀ A e + ½ tr(A⁻¹ G)`. With `M = S A S` and `K = S G S`:

* `sup_{e ∈ S·B₂} eᵀ A e = sup_{‖v‖ ≤ 1} vᵀ M v`, `tr(A⁻¹ G) = tr(M⁻¹ K)`, `tr(R G) = tr K`
  (`reduce_quadratic`, `reduce_inverse`, `reduce_trace_inv`, `reduce_trace`);
* for spectral data `M = U diag(μ) Uᵀ` (`Uᵀ U = 1`, `μ > 0`): the Rayleigh supremum over the unit
  ball is `λ_max = max μ` and it is attained (`quad_le_lmax`, `quad_attained`);
* `tr K ≤ λ_max · tr(M⁻¹ K)` for every PSD `K` (`trace_le_lmax_mul`);
* hence `√tr(RG) ≤ J(A)` (`metric_ge`), with equality at `M = √tr(K) · I`, i.e.
  `A* = √tr(RG) · R⁻¹` (`metric_attained`).

Class: `[L-known]` (classical); it completes the scalar step of `GramTrace.lean`.
-/

namespace EllipsoidMetric

open Matrix Finset

variable {n : ℕ}

/-- Spectral data `U`, `μ` with `Uᵀ U = 1` and `μ > 0`; the matrix is `U diag(μ) Uᵀ`. -/
structure Spectral (n : ℕ) where
  U : Matrix (Fin n) (Fin n) ℝ
  μ : Fin n → ℝ
  orth : Uᵀ * U = 1
  pos : ∀ i, 0 < μ i

/-- The positive definite matrix `M = U diag(μ) Uᵀ`. -/
def Spectral.mat (sp : Spectral n) : Matrix (Fin n) (Fin n) ℝ := sp.U * diagonal sp.μ * sp.Uᵀ

theorem Spectral.orth' (sp : Spectral n) : sp.U * sp.Uᵀ = 1 :=
  mul_eq_one_comm.1 sp.orth

/-- Largest eigenvalue. -/
noncomputable def Spectral.lmax [NeZero n] (sp : Spectral n) : ℝ := univ.sup' univ_nonempty sp.μ

/-- The inverse `U diag(μ⁻¹) Uᵀ`. -/
noncomputable def Spectral.inv (sp : Spectral n) : Matrix (Fin n) (Fin n) ℝ :=
  sp.U * diagonal (fun i => (sp.μ i)⁻¹) * sp.Uᵀ

theorem Spectral.mul_inv (sp : Spectral n) : sp.mat * sp.inv = 1 := by
  have h : diagonal sp.μ * diagonal (fun i => (sp.μ i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one with i
    exact mul_inv_cancel₀ (sp.pos i).ne'
  calc sp.mat * sp.inv
      = sp.U * (diagonal sp.μ * (sp.Uᵀ * sp.U) * diagonal (fun i => (sp.μ i)⁻¹)) * sp.Uᵀ := by
        simp only [Spectral.mat, Spectral.inv, Matrix.mul_assoc]
    _ = 1 := by rw [sp.orth, Matrix.mul_one, h, Matrix.mul_one, sp.orth']

theorem lmax_pos [NeZero n] (sp : Spectral n) : 0 < sp.lmax :=
  lt_of_lt_of_le (sp.pos ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) (Finset.le_sup' _ (mem_univ _))

/-- `vᵀ M v = Σ μᵢ yᵢ²` with `y = Uᵀ v`, and `Σ yᵢ² = vᵀ v`. -/
theorem Spectral.quad_eq (sp : Spectral n) (v : Fin n → ℝ) :
    v ⬝ᵥ (sp.mat *ᵥ v) = ∑ i, sp.μ i * (sp.Uᵀ *ᵥ v) i ^ 2 ∧
      ∑ i, (sp.Uᵀ *ᵥ v) i ^ 2 = v ⬝ᵥ v := by
  constructor
  · rw [Spectral.mat, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h : (sp.Uᵀ *ᵥ v) ⬝ᵥ (sp.Uᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, sp.orth',
        one_mulVec]
    simpa [dotProduct, sq] using h

/-- **Rayleigh bound**: `vᵀ M v ≤ λ_max` on the unit ball. -/
theorem quad_le_lmax [NeZero n] (sp : Spectral n) {v : Fin n → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    v ⬝ᵥ (sp.mat *ᵥ v) ≤ sp.lmax := by
  obtain ⟨h1, h2⟩ := sp.quad_eq v
  rw [h1]
  calc ∑ i, sp.μ i * (sp.Uᵀ *ᵥ v) i ^ 2 ≤ ∑ i, sp.lmax * (sp.Uᵀ *ᵥ v) i ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (Finset.le_sup' sp.μ (mem_univ i)) (sq_nonneg _)
    _ = sp.lmax * (v ⬝ᵥ v) := by rw [← Finset.mul_sum, h2]
    _ ≤ sp.lmax * 1 := mul_le_mul_of_nonneg_left hv (lmax_pos sp).le
    _ = sp.lmax := mul_one _

/-- **… attained** at a unit eigenvector of the largest eigenvalue. -/
theorem quad_attained [NeZero n] (sp : Spectral n) :
    ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (sp.mat *ᵥ v) = sp.lmax := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' univ_nonempty sp.μ
  refine ⟨sp.U *ᵥ Pi.single k 1, ?_, ?_⟩
  · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, sp.orth, one_mulVec]
    simp
  · obtain ⟨h1, -⟩ := sp.quad_eq (sp.U *ᵥ Pi.single k 1)
    rw [h1, mulVec_mulVec, sp.orth, one_mulVec, Spectral.lmax, hk]
    simp [Pi.single_apply]

theorem diag_conj (U K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Uᵀ * K * U) i i = (fun a => U a i) ⬝ᵥ (K *ᵥ (fun a => U a i)) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem trace_diagonal_mul (d : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    trace (diagonal d * X) = ∑ i, d i * X i i := by
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- `tr K ≤ λ_max · tr(M⁻¹ K)` for every positive semidefinite `K`. -/
theorem trace_le_lmax_mul [NeZero n] (sp : Spectral n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ v, 0 ≤ v ⬝ᵥ (K *ᵥ v)) : trace K ≤ sp.lmax * trace (sp.inv * K) := by
  have hk : ∀ i, 0 ≤ (sp.Uᵀ * K * sp.U) i i := fun i => by rw [diag_conj]; exact hK _
  have htrK : trace K = ∑ i, (sp.Uᵀ * K * sp.U) i i := by
    have h : trace (sp.Uᵀ * K * sp.U) = trace K := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sp.orth', Matrix.one_mul]
    rw [← h]
    rfl
  have htrInv : trace (sp.inv * K) = ∑ i, (sp.μ i)⁻¹ * (sp.Uᵀ * K * sp.U) i i := by
    have h : trace (sp.inv * K) =
        trace (diagonal (fun i => (sp.μ i)⁻¹) * (sp.Uᵀ * K * sp.U)) := by
      rw [show sp.inv * K = sp.U * (diagonal (fun i => (sp.μ i)⁻¹) * (sp.Uᵀ * K)) by
          simp only [Spectral.inv, Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h, trace_diagonal_mul]
  rw [htrK, htrInv, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hμ := sp.pos i
  have hle : sp.μ i ≤ sp.lmax := Finset.le_sup' sp.μ (mem_univ i)
  have h1 : 1 ≤ sp.lmax * (sp.μ i)⁻¹ := by
    rw [le_mul_inv_iff₀ hμ, one_mul]
    exact hle
  calc (sp.Uᵀ * K * sp.U) i i = 1 * (sp.Uᵀ * K * sp.U) i i := (one_mul _).symm
    _ ≤ sp.lmax * (sp.μ i)⁻¹ * (sp.Uᵀ * K * sp.U) i i := mul_le_mul_of_nonneg_right h1 (hk i)
    _ = sp.lmax * ((sp.μ i)⁻¹ * (sp.Uᵀ * K * sp.U) i i) := by ring

theorem trace_nonneg (K : Matrix (Fin n) (Fin n) ℝ) (hK : ∀ v, 0 ≤ v ⬝ᵥ (K *ᵥ v)) :
    0 ≤ trace K := by
  refine Finset.sum_nonneg fun i _ => ?_
  have h := hK (Pi.single i 1)
  simpa [mulVec, dotProduct, Pi.single_apply] using h

/-- **Lower bound**: `√tr K ≤ ½ λ_max + ½ tr(M⁻¹ K)`. -/
theorem metric_ge [NeZero n] (sp : Spectral n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ v, 0 ≤ v ⬝ᵥ (K *ᵥ v)) :
    Real.sqrt (trace K) ≤ sp.lmax / 2 + trace (sp.inv * K) / 2 := by
  have hl := lmax_pos sp
  have hT := trace_nonneg K hK
  have htr := trace_le_lmax_mul sp K hK
  have hsq := Real.sq_sqrt hT
  have hs0 := Real.sqrt_nonneg (trace K)
  have hstep : trace K / (2 * sp.lmax) ≤ trace (sp.inv * K) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hamgm : Real.sqrt (trace K) ≤ sp.lmax / 2 + trace K / (2 * sp.lmax) := by
    have key : 0 ≤ (sp.lmax - Real.sqrt (trace K)) ^ 2 := sq_nonneg _
    rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Equality** at `M = √tr(K) · I`. -/
theorem metric_attained [NeZero n] (K : Matrix (Fin n) (Fin n) ℝ) (hT : 0 < trace K) :
    ∃ sp : Spectral n, sp.mat = Real.sqrt (trace K) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      sp.lmax / 2 + trace (sp.inv * K) / 2 = Real.sqrt (trace K) := by
  have hc : 0 < Real.sqrt (trace K) := Real.sqrt_pos.2 hT
  let sp : Spectral n := ⟨1, fun _ => Real.sqrt (trace K), by simp, fun _ => hc⟩
  have hdiag : ∀ c : ℝ, diagonal (fun _ : Fin n => c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro c
    ext i j
    simp [diagonal_apply, Matrix.one_apply]
  refine ⟨sp, ?_, ?_⟩
  · simp only [Spectral.mat, sp, Matrix.one_mul, transpose_one, Matrix.mul_one, hdiag]
  · have hl : sp.lmax = Real.sqrt (trace K) := by simp [Spectral.lmax, sp]
    rw [hl]
    simp only [Spectral.inv, sp, Matrix.one_mul, transpose_one, Matrix.mul_one, hdiag,
      Matrix.smul_mul, trace_smul, smul_eq_mul]
    have h2 : trace K = Real.sqrt (trace K) ^ 2 := (Real.sq_sqrt hT.le).symm
    field_simp
    nlinarith [h2]

/-! ## Reduction from `(A, R, G)` to `(M, K)` -/

/-- `e = S v` turns the ellipsoid into the unit ball: `eᵀ A e = vᵀ (S A S) v` for symmetric `S`. -/
theorem reduce_quadratic (S A : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (v : Fin n → ℝ) :
    (S *ᵥ v) ⬝ᵥ (A *ᵥ (S *ᵥ v)) = v ⬝ᵥ ((S * A * S) *ᵥ v) := by
  symm
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS]

/-- If `M = S A S` has inverse `M⁻¹`, then `A⁻¹ = S M⁻¹ S`. -/
theorem reduce_inverse (S Sinv A Minv : Matrix (Fin n) (Fin n) ℝ) (h1 : S * Sinv = 1)
    (h2 : Sinv * S = 1) (hM : (S * A * S) * Minv = 1) : A * (S * Minv * S) = 1 := by
  have hA : A = Sinv * (S * A * S) * Sinv := by
    simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  calc A * (S * Minv * S) = Sinv * (S * A * S) * Sinv * (S * Minv * S) := by rw [← hA]
    _ = Sinv * ((S * A * S) * Minv) * S := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Sinv S (Minv * S), h2, Matrix.one_mul]
    _ = 1 := by rw [hM, Matrix.mul_one, h2]

/-- `tr(A⁻¹ G) = tr(M⁻¹ (S G S))` for `A⁻¹ = S M⁻¹ S`. -/
theorem reduce_trace_inv (S Minv G : Matrix (Fin n) (Fin n) ℝ) :
    trace ((S * Minv * S) * G) = trace (Minv * (S * G * S)) := by
  rw [show S * Minv * S * G = S * (Minv * (S * G)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `tr(R G) = tr(S G S)` for `R = S S`. -/
theorem reduce_trace (S G : Matrix (Fin n) (Fin n) ℝ) :
    trace ((S * S) * G) = trace (S * G * S) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

end EllipsoidMetric
