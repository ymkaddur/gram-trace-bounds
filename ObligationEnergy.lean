import Mathlib

/-!
# Weighted energies of linear readers

The weighted Gram and the reader family have the same zero directions when each
weight is positive. A supplied factor permits evaluating the quadratic objective
through pooled readings.
-/

namespace ObligationEnergy

open Matrix

variable {I N R : Type*} [Fintype I] [Fintype N] [Fintype R]

def squaredLength (v : R → ℝ) : ℝ := v ⬝ᵥ v

theorem squaredLength_nonneg (v : R → ℝ) : 0 ≤ squaredLength v := by
  unfold squaredLength dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

theorem squaredLength_eq_zero (v : R → ℝ) : squaredLength v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    funext j
    change v j = 0
    have hj : v j * v j ≤ squaredLength v := by
      unfold squaredLength dotProduct
      exact Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ j)
    have hzero : v j * v j = 0 :=
      le_antisymm (hj.trans_eq hv) (mul_self_nonneg (v j))
    exact (mul_eq_zero.mp hzero).elim id id
  · rintro rfl
    simp [squaredLength]

def weightedGram (weight : I → ℝ) (reader : I → Matrix R N ℝ) : Matrix N N ℝ :=
  ∑ i, weight i • ((reader i)ᵀ * reader i)

def energy (weight : I → ℝ) (reader : I → Matrix R N ℝ) (e : N → ℝ) : ℝ :=
  ∑ i, weight i * squaredLength (reader i *ᵥ e)

theorem one_gram_energy (A : Matrix R N ℝ) (e : N → ℝ) :
    e ⬝ᵥ ((Aᵀ * A) *ᵥ e) = squaredLength (A *ᵥ e) := by
  rw [squaredLength, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]

theorem gram_energy (weight : I → ℝ) (reader : I → Matrix R N ℝ) (e : N → ℝ) :
    e ⬝ᵥ (weightedGram weight reader *ᵥ e) = energy weight reader e := by
  simp only [weightedGram, energy, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, one_gram_energy, smul_eq_mul]

theorem reader_le_energy (weight : I → ℝ) (reader : I → Matrix R N ℝ)
    (nonneg : ∀ i, 0 ≤ weight i) (e : N → ℝ) (i : I) :
    weight i * squaredLength (reader i *ᵥ e) ≤ energy weight reader e := by
  unfold energy
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (nonneg j) (squaredLength_nonneg (reader j *ᵥ e))) (Finset.mem_univ i)

/-- Gram zero directions are precisely the simultaneous zero directions of all readers. -/
theorem gram_zero_iff (weight : I → ℝ) (reader : I → Matrix R N ℝ)
    (positive : ∀ i, 0 < weight i) (e : N → ℝ) :
    weightedGram weight reader *ᵥ e = 0 ↔ ∀ i, reader i *ᵥ e = 0 := by
  constructor
  · intro he i
    have hz : energy weight reader e = 0 := by rw [← gram_energy, he, dotProduct_zero]
    have hi := reader_le_energy weight reader (fun j => (positive j).le) e i
    have hprod : weight i * squaredLength (reader i *ᵥ e) = 0 :=
      le_antisymm (hi.trans_eq hz) (mul_nonneg (positive i).le (squaredLength_nonneg _))
    exact (squaredLength_eq_zero _).mp ((mul_eq_zero.mp hprod).resolve_left (positive i).ne')
  · intro h
    simp only [weightedGram, Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      h, Matrix.mulVec_zero, smul_zero, Finset.sum_const_zero]

theorem kernel_eq_intersection (weight : I → ℝ) (reader : I → Matrix R N ℝ)
    (positive : ∀ i, 0 < weight i) :
    LinearMap.ker (weightedGram weight reader).mulVecLin =
      ⨅ i, LinearMap.ker (reader i).mulVecLin := by
  ext e
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_iInf]
  exact gram_zero_iff weight reader positive e

theorem square_root_reader_bound (weight : I → ℝ) (reader : I → Matrix R N ℝ)
    (positive : ∀ i, 0 < weight i) (e : N → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (bound : energy weight reader e ≤ ε ^ 2) (i : I) :
    Real.sqrt (squaredLength (reader i *ᵥ e)) ≤ ε / Real.sqrt (weight i) := by
  have hl := (reader_le_energy weight reader (fun j => (positive j).le) e i).trans bound
  have hd : squaredLength (reader i *ᵥ e) ≤ ε ^ 2 / weight i :=
    (le_div_iff₀ (positive i)).mpr (by simpa only [mul_comm] using hl)
  calc
    _ ≤ Real.sqrt (ε ^ 2 / weight i) := Real.sqrt_le_sqrt hd
    _ = _ := by rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε]

/-- Direct energy evaluation for a supplied matrix of pooled readings. -/
theorem factor_energy [DecidableEq R] (pool : Matrix R N ℝ) (weight : R → ℝ) (e : N → ℝ) :
    e ⬝ᵥ ((poolᵀ * diagonal weight * pool) *ᵥ e) =
      ∑ r, weight r * ((pool *ᵥ e) r) ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- A positive diagonal factor has precisely the same zero directions as the original readers. -/
theorem pooled_zero_iff {P : Type*} [Fintype P] [DecidableEq P]
    (weight : I → ℝ) (reader : I → Matrix R N ℝ) (positive : ∀ i, 0 < weight i)
    (pool : Matrix P N ℝ) (pooledWeight : P → ℝ) (pooledPositive : ∀ p, 0 < pooledWeight p)
    (factor : weightedGram weight reader = poolᵀ * diagonal pooledWeight * pool) (e : N → ℝ) :
    pool *ᵥ e = 0 ↔ ∀ i, reader i *ᵥ e = 0 := by
  have henergy : energy weight reader e = ∑ p, pooledWeight p * ((pool *ᵥ e) p) ^ 2 := by
    rw [← gram_energy, factor, factor_energy]
  constructor
  · intro he
    apply (gram_zero_iff weight reader positive e).mp
    simp only [factor, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
  · intro he
    have hzero : energy weight reader e = 0 := by simp [energy, he, squaredLength]
    funext p
    change (pool *ᵥ e) p = 0
    have hp : pooledWeight p * ((pool *ᵥ e) p) ^ 2 ≤ energy weight reader e := by
      rw [henergy]
      exact Finset.single_le_sum
        (fun j _ => mul_nonneg (pooledPositive j).le (sq_nonneg _)) (Finset.mem_univ p)
    by_contra hn
    exact (not_lt_of_ge (hp.trans_eq hzero)) (mul_pos (pooledPositive p) (sq_pos_of_ne_zero hn))

/-- An energy budget of one permits a reader of squared length four with weight one quarter. -/
theorem rare_reader_example :
    let weight : Fin 2 → ℝ := ![1, 1 / 4]
    let reader : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, 1]]
    let e : Fin 2 → ℝ := ![0, 2]
    energy weight reader e = 1 ∧ squaredLength (reader 1 *ᵥ e) = 4 := by
  norm_num [energy, squaredLength, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A direction hidden from the current reader can become visible after a legal action. -/
theorem future_visible_direction :
    let readout : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let transition : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let e : Fin 2 → ℝ := ![0, 1]
    readout *ᵥ e = 0 ∧ (readout *ᵥ (transition *ᵥ e)) 0 = 1 := by
  constructor
  · funext i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end ObligationEnergy
