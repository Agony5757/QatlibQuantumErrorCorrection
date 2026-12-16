module

public import QatlibQuantumErrorCorrection.Papers.ProductCss22.Readout
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Complete parity checks on the space of syndromes

ProductCss22, arXiv:2209.13474v2, §5.1, pages 14–15.
Coordinates on the quotient by the space of valid syndromes produce
exactly the required number of independent relations, including rank zero.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.ProductCss22

open scoped Matrix
open Submodule

/-- A binary check matrix with m rows and rank r admits m − r meta-checks.
Their kernel consists precisely of realizable syndromes. -/
theorem complete_meta_checks {I X : Type*} [Fintype I] [Fintype X]
    (H : Matrix X I (ZMod 2)) :
    ∃ M : Matrix (Fin (Fintype.card X - H.rank)) X (ZMod 2),
      LinearMap.ker M.mulVecLin = LinearMap.range H.mulVecLin ∧ M * H = 0 := by
  classical
  let C := LinearMap.range H.mulVecLin
  have dim : Module.finrank (ZMod 2) ((X → ZMod 2) ⧸ C) = Fintype.card X - H.rank := by
    have h := C.finrank_quotient_add_finrank
    rw [Module.finrank_pi] at h
    change _ = _ - Module.finrank (ZMod 2) C
    exact Nat.eq_sub_of_add_eq h
  rw [← dim]
  let E := (Module.finBasis (ZMod 2) ((X → ZMod 2) ⧸ C)).equivFun
  let M := LinearMap.toMatrix' (E.toLinearMap.comp C.mkQ)
  have map : M.mulVecLin = E.toLinearMap.comp C.mkQ := Matrix.toLin'_toMatrix' _
  have kernel : LinearMap.ker M.mulVecLin = LinearMap.range H.mulVecLin := by
    rw [map, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr E.injective),
      Submodule.ker_mkQ]
  refine ⟨M, kernel, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.toLin'_apply', Matrix.mulVecLin_zero]
  exact LinearMap.range_le_ker_iff.mp kernel.ge

/-- A faulty readout passes all complete checks exactly when the added error
could itself be a noiseless syndrome. -/
theorem undetected_iff_realizable {I X R : Type*} [Fintype I] [Fintype X]
    (H : Matrix X I (ZMod 2)) (M : Matrix R X (ZMod 2))
    (complete : LinearMap.ker M.mulVecLin = LinearMap.range H.mulVecLin)
    (e : I → ZMod 2) (f : X → ZMod 2) :
    M *ᵥ (H *ᵥ e + f) = 0 ↔ ∃ u, H *ᵥ u = f := by
  have h : M *ᵥ (H *ᵥ e) = 0 := by
    change H *ᵥ e ∈ LinearMap.ker M.mulVecLin
    rw [complete]
    exact ⟨e, rfl⟩
  rw [Matrix.mulVec_add, h, zero_add]
  change f ∈ LinearMap.ker M.mulVecLin ↔ f ∈ LinearMap.range H.mulVecLin
  rw [complete]

end QatlibQuantumErrorCorrection.Papers.ProductCss22
