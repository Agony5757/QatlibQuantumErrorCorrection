module

public import QatlibQuantumErrorCorrection.Papers.ProductCss22.Asymmetric
public import QatlibQuantumErrorCorrection.Papers.ProductCss22.ProductRank

/-!
# Encoded qubits of the asymmetric product

ProductCss22, arXiv:2209.13474v2, §3.1, table on page 7.
The nullity of the stacked X checks follows from the tensor product of
the two kernel projections. No row-independence hypothesis is needed.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.ProductCss22

open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open scoped Matrix Kronecker

variable {I J X Y Z W : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J]
  (c : CssData I X Z) (d : CssData J Y W)

/-- The product X kernel has dimension equal to the product of the X nullities. -/
theorem x_nullity :
    Module.finrank (ZMod 2) (LinearMap.ker (xChecks c d).mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker c.hX.mulVecLin) *
      Module.finrank (ZMod 2) (LinearMap.ker d.hX.mulVecLin) := by
  obtain ⟨P, S, hP, sP, kP⟩ := kernel_projection c.hX
  obtain ⟨Q, T, hQ, sQ, kQ⟩ := kernel_projection d.hX
  let A : Matrix I I (ZMod 2) := 1
  let B : Matrix J J (ZMod 2) := 1
  have annihilates : xChecks c d * (P ⊗ₖ Q) = 0 := by
    rw [xChecks, Matrix.fromRows_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.zero_kronecker, Matrix.kronecker_zero,
      Matrix.fromRows_zero]
  have fixes : ∀ v, xChecks c d *ᵥ v = 0 → (P ⊗ₖ Q) *ᵥ v = v := by
    intro v hv
    have h₁ : (c.hX ⊗ₖ B) *ᵥ v = 0 := funext fun k => congrFun hv (Sum.inl k)
    have h₂ : (A ⊗ₖ d.hX) *ᵥ v = 0 := funext fun k => congrFun hv (Sum.inr k)
    have left : (P ⊗ₖ B) *ᵥ v = v := by
      have eq := congrArg (fun K => (K ⊗ₖ B) *ᵥ v) sP
      have comp : (S * c.hX) ⊗ₖ B = (S ⊗ₖ B) * (c.hX ⊗ₖ B) := by
        rw [← Matrix.mul_kronecker_mul, show B * B = B from Matrix.one_mul B]
      have unit : (1 : Matrix I I (ZMod 2)) ⊗ₖ B = 1 := Matrix.one_kronecker_one
      rwa [Matrix.add_kronecker, comp, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h₁,
        Matrix.mulVec_zero, add_zero, unit, Matrix.one_mulVec] at eq
    have right : (A ⊗ₖ Q) *ᵥ v = v := by
      have eq := congrArg (fun K => (A ⊗ₖ K) *ᵥ v) sQ
      have comp : A ⊗ₖ (T * d.hX) = (A ⊗ₖ T) * (A ⊗ₖ d.hX) := by
        rw [← Matrix.mul_kronecker_mul, show A * A = A from Matrix.one_mul A]
      have unit : A ⊗ₖ (1 : Matrix J J (ZMod 2)) = 1 := Matrix.one_kronecker_one
      rwa [Matrix.kronecker_add, comp, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h₂,
        Matrix.mulVec_zero, add_zero, unit, Matrix.one_mulVec] at eq
    have product : (P ⊗ₖ B) * (A ⊗ₖ Q) = P ⊗ₖ Q := by
      rw [← Matrix.mul_kronecker_mul, show P * A = P from Matrix.mul_one P,
        show B * Q = Q from Matrix.one_mul Q]
    rw [← product, ← Matrix.mulVec_mulVec, right, left]
  rw [check_kernel_eq_range (xChecks c d) _ annihilates fixes, kP, kQ]
  exact rank_kronecker P Q

/-- The logical dimension is the product of the X nullities minus the product of the Z ranks. -/
theorem encoded_product [Fintype Z] [Fintype W] :
    (asymmetric c d).encodedQubits =
      Module.finrank (ZMod 2) (LinearMap.ker c.hX.mulVecLin) *
      Module.finrank (ZMod 2) (LinearMap.ker d.hX.mulVecLin) - c.hZ.rank * d.hZ.rank := by
  have nullity : Fintype.card (I × J) - (xChecks c d).rank =
      Module.finrank (ZMod 2) (LinearMap.ker (xChecks c d).mulVecLin) := by
    have hr := (xChecks c d).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hr
    rw [← hr, Matrix.rank, Nat.add_sub_cancel_left]
  change Fintype.card (I × J) - (xChecks c d).rank - (zChecks c d).rank = _
  rw [nullity, x_nullity, zChecks, rank_kronecker]

end QatlibQuantumErrorCorrection.Papers.ProductCss22
