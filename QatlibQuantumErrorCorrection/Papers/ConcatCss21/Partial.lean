module

public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.CssBuild.Constructions
public import QatlibQuantumErrorCorrection.Papers.ProductCss22.ProductRank

/-!
# Partially concatenated CSS matrices

ConcatCss21, arXiv:2107.05174v2, §§II–III, equations (10), (11) and (15).
The finite-field arguments allow arbitrary prime powers. The quantum CSS
object at the end uses the existing binary Qatlib model.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.ConcatCss21

open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.ErrorCorrection.CssBuild
open scoped Matrix

/-- The inner generator has independent rows in the check kernel and
their number is exactly the classical code dimension. -/
structure Inner (F I K Z : Type*) [Field F] [Fintype I] [Fintype K] where
  G : Matrix K I F
  H : Matrix Z I F
  orthogonal : G * Hᵀ = 0
  onto : Function.Surjective G.mulVecLin
  dimension : H.rank + Fintype.card K = Fintype.card I

variable {F I K X Z : Type*} [Field F] [Fintype I] [Fintype K]
  (c : Inner F I K Z) (B : Matrix X K F)

/-- Eqs. (10) and (11) give compatible checks for every outer parity matrix. -/
theorem checks_commute : B * c.G * c.Hᵀ = 0 := by
  rw [Matrix.mul_assoc, c.orthogonal, Matrix.mul_zero]

/-- The dual represented by the transposed row generators lies in the opposite kernel. -/
theorem dual_containment [Fintype X] [Fintype Z] :
    LinearMap.range (B * c.G)ᵀ.mulVecLin ≤ LinearMap.ker c.H.mulVecLin ∧
    LinearMap.range c.Hᵀ.mulVecLin ≤ LinearMap.ker (B * c.G).mulVecLin := by
  have h := checks_commute c B
  have ht : c.H * (B * c.G)ᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose h
  constructor
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ht, Matrix.mulVecLin_zero]
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]

/-- Multiplication by the inner generator does not lose any outer check rank. -/
theorem partial_rank : (B * c.G).rank = B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr c.onto)]
  rfl

/-- In the notation of §III, k_X = n₁ − k₁ + k₂, allowing redundant outer checks. -/
theorem x_dimension :
    Module.finrank F (LinearMap.ker (B * c.G).mulVecLin) =
      Fintype.card I - Fintype.card K + Module.finrank F (LinearMap.ker B.mulVecLin) := by
  have inner := c.dimension
  have h₁ := (B * c.G).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₁ h₂
  change (B * c.G).rank + _ = _ at h₁
  change B.rank + _ = _ at h₂
  rw [partial_rank] at h₁
  omega

/-- The q-ary CSS rank count equals the outer code dimension. -/
theorem logical_dimension :
    Fintype.card I - (B * c.G).rank - c.H.rank =
      Module.finrank F (LinearMap.ker B.mulVecLin) := by
  have h := c.dimension
  have hr := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  change B.rank + _ = _ at hr
  rw [partial_rank]
  omega

/-- Eq. (15). Vanishing inner syndrome is exactly membership in C₁'s dual. -/
theorem inner_degeneracy [Fintype Z] :
    LinearMap.ker c.G.mulVecLin = LinearMap.range c.Hᵀ.mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, c.orthogonal,
      Matrix.mulVecLin_zero]
  · have h := c.G.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr c.onto, finrank_top, Module.finrank_pi, Module.finrank_pi] at h
    change c.Hᵀ.rank = _
    rw [Matrix.rank_transpose]
    have hd := c.dimension
    omega

/-- Every error decomposes into a degenerate vector and a lift of its inner syndrome.
The projection lemma was established for the product-code construction. -/
theorem split_error [Fintype Z] [DecidableEq I] :
    ∃ S : Matrix I K F, ∀ v : I → F,
      ∃ u ∈ LinearMap.range c.Hᵀ.mulVecLin, v = u + S *ᵥ (c.G *ᵥ v) := by
  obtain ⟨P, S, _, split, image⟩ :=
    QatlibQuantumErrorCorrection.Papers.ProductCss22.kernel_projection c.G
  refine ⟨S, fun v => ⟨P *ᵥ v, ?_, ?_⟩⟩
  · rw [← inner_degeneracy, image]
    exact ⟨v, rfl⟩
  · rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, split, Matrix.one_mulVec]

/-- The q = 2 specialization is a Qatlib CSS code. -/
def binaryCode (inner : Inner (ZMod 2) I K Z) (outer : Matrix X K (ZMod 2)) :
    CssData I X Z :=
  ofComplex (outer * inner.G) inner.Hᵀ (checks_commute inner outer)

/-- The actual Qatlib encoded-qubit count agrees with the outer nullity. -/
theorem binary_encoded (inner : Inner (ZMod 2) I K Z) (outer : Matrix X K (ZMod 2)) :
    (binaryCode inner outer).encodedQubits =
      Module.finrank (ZMod 2) (LinearMap.ker outer.mulVecLin) :=
  logical_dimension inner outer

end QatlibQuantumErrorCorrection.Papers.ConcatCss21
