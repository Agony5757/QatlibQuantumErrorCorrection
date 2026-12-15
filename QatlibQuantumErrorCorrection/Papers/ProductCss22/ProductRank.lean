module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear algebra for product checks over a field

Supporting results for ProductCss22, §3.1. These also apply to rectangular
matrices over other fields.

A rank factorization with one-sided inverses proves both rank inequalities
for a Kronecker product. The same factors give a projection onto a check kernel.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.ProductCss22

open scoped Matrix Kronecker

variable {F I J X Y : Type*} [Field F] [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

private theorem split_rank (A : Matrix X I F) :
    ∃ (L : Matrix X (Fin A.rank) F) (R : Matrix (Fin A.rank) I F)
      (P : Matrix (Fin A.rank) X F) (U : Matrix I (Fin A.rank) F),
      L * R = A ∧ P * L = 1 ∧ R * U = 1 := by
  classical
  let E : LinearMap.range A.mulVecLin ≃ₗ[F] (Fin A.rank → F) :=
    (Module.finBasis F (LinearMap.range A.mulVecLin)).equivFun
  let L := (LinearMap.range A.mulVecLin).subtype.comp E.symm.toLinearMap
  let R := E.toLinearMap.comp A.mulVecLin.rangeRestrict
  have hL : Function.Injective L := Subtype.val_injective.comp E.symm.injective
  have hR : Function.Surjective R := E.surjective.comp
    (LinearMap.range_eq_top.mp A.mulVecLin.range_rangeRestrict)
  obtain ⟨P, hp⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  obtain ⟨U, hu⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hR)
  have factor : L.comp R = Matrix.toLin' A := by
    apply LinearMap.ext
    intro v
    change (E.symm (E (A.mulVecLin.rangeRestrict v))).val = A.mulVecLin v
    rw [E.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' R, LinearMap.toMatrix' P,
    LinearMap.toMatrix' U, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, factor, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hp, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hu, LinearMap.toMatrix'_id]

/-- Rectangular matrices may have redundant rows or columns. -/
theorem rank_kronecker (A : Matrix X I F) (B : Matrix Y J F) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨L, R, P, U, h, hP, hU⟩ := split_rank A
  obtain ⟨K, T, Q, V, k, hQ, hV⟩ := split_rank B
  have factor : (L ⊗ₖ K) * (R ⊗ₖ T) = A ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, h, k]
  apply le_antisymm
  · calc
      (A ⊗ₖ B).rank = ((L ⊗ₖ K) * (R ⊗ₖ T)).rank := congrArg Matrix.rank factor.symm
      _ ≤ (L ⊗ₖ K).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := Matrix.rank_le_card_width _
      _ = _ := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · have reduction : (P ⊗ₖ Q) * (A ⊗ₖ B) * (U ⊗ₖ V) = 1 := by
      rw [← factor, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hP, hQ,
        Matrix.one_kronecker_one, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hU, hV,
        Matrix.one_kronecker_one]
    calc
      A.rank * B.rank = ((P ⊗ₖ Q) * (A ⊗ₖ B) * (U ⊗ₖ V)).rank := by
        rw [reduction, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      _ ≤ ((P ⊗ₖ Q) * (A ⊗ₖ B)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (A ⊗ₖ B).rank := Matrix.rank_mul_le_right _ _

/-- An inner inverse exists even for a rank-deficient check matrix. -/
theorem inner_inverse (A : Matrix X I F) :
    ∃ S : Matrix I X F, A * S * A = A := by
  obtain ⟨L, R, P, U, h, hP, hU⟩ := split_rank A
  refine ⟨U * P, ?_⟩
  calc
    A * (U * P) * A = ((L * R) * (U * P)) * (L * R) := by rw [h]
    _ = A := by
      rw [← Matrix.mul_assoc (L * R) U P, Matrix.mul_assoc L R U, hU, Matrix.mul_one,
        Matrix.mul_assoc L P, ← Matrix.mul_assoc P L R, hP, Matrix.one_mul, h]

omit [Fintype X] in
/-- If a matrix maps into the check kernel and fixes it, its image is exactly that kernel. -/
theorem check_kernel_eq_range (A : Matrix X I F) (P : Matrix I I F)
    (zero : A * P = 0) (fix : ∀ v, A *ᵥ v = 0 → P *ᵥ v = v) :
    LinearMap.ker A.mulVecLin = LinearMap.range P.mulVecLin := by
  ext v
  constructor
  · intro h
    exact ⟨v, fix v h⟩
  · rintro ⟨w, rfl⟩
    change A *ᵥ (P *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, zero, Matrix.zero_mulVec]

/-- Split off the kernel, retaining a matrix identity that tensors with other checks. -/
theorem kernel_projection [DecidableEq I] (A : Matrix X I F) :
    ∃ (P : Matrix I I F) (S : Matrix I X F),
      A * P = 0 ∧ P + S * A = 1 ∧ LinearMap.ker A.mulVecLin = LinearMap.range P.mulVecLin := by
  obtain ⟨S, hS⟩ := inner_inverse A
  let P : Matrix I I F := 1 - S * A
  have zero : A * P = 0 := by
    rw [show P = 1 - S * A from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hS, sub_self]
  have split : P + S * A = 1 := sub_add_cancel _ _
  refine ⟨P, S, zero, split, check_kernel_eq_range A P zero ?_⟩
  intro v hv
  have eq := congrArg (fun K : Matrix I I F => K *ᵥ v) split
  rwa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, add_zero,
    Matrix.one_mulVec] at eq

end QatlibQuantumErrorCorrection.Papers.ProductCss22
