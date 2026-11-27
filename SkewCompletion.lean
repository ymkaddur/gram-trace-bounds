import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Notation

/-! A rank obstruction for a prescribed skew difference. -/
namespace SkewCompletion
open Matrix

theorem difference_bound {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) : (A-Aᵀ).rank ≤ 2*A.rank := by
  have inc : LinearMap.range (A-Aᵀ).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range Aᵀ.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    change (A-Aᵀ) *ᵥ x ∈ _
    rw [Matrix.sub_mulVec]
    apply Submodule.sub_mem
    · exact Submodule.mem_sup_left ⟨x,rfl⟩
    · exact Submodule.mem_sup_right ⟨x,rfl⟩
  calc
    _ ≤ _ := Submodule.finrank_mono inc
    _ ≤ A.rank + Aᵀ.rank := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ = _ := by rw [rank_transpose,two_mul]

theorem full_skew {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (h : IsUnit (A-Aᵀ)) : Fintype.card n ≤ 2*A.rank := by
  rw [← Matrix.rank_of_isUnit _ h]
  exact difference_bound A

end SkewCompletion
