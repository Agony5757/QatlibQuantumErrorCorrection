module

public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.CssBuild.Constructions
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Asymmetric product of binary CSS codes

ProductCss22, arXiv:2209.13474v2, §3.1, Definition 1, equations (10)–(12).
The X checks are a vertical concatenation. The Z checks use a tensor product.
Redundant component checks are allowed.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.ProductCss22

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.ErrorCorrection.CssBuild
open scoped Matrix Kronecker

variable {I J X Y Z W : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  (c : CssData I X Z) (d : CssData J Y W)

/-- Equation (11), with physical coordinates indexed by pairs. -/
def xChecks : Matrix ((X × J) ⊕ (I × Y)) (I × J) (ZMod 2) :=
  Matrix.fromRows (c.hX ⊗ₖ (1 : Matrix J J (ZMod 2)))
    ((1 : Matrix I I (ZMod 2)) ⊗ₖ d.hX)

/-- Equation (12). Each Z check is indexed by one Z check of each input. -/
def zChecks : Matrix (Z × W) (I × J) (ZMod 2) :=
  c.hZ ⊗ₖ d.hZ

/-- Both blocks vanish independently by the two component CSS equations (10). -/
theorem checks_commute : xChecks c d * (zChecks c d)ᵀ = 0 := by
  rw [xChecks, zChecks, Matrix.fromRows_mul, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, c.hcompat, d.hcompat,
    Matrix.zero_kronecker, Matrix.kronecker_zero, Matrix.fromRows_zero]

/-- The product exposes the ordinary Qatlib CSS interface. -/
def asymmetric : CssData (I × J) ((X × J) ⊕ (I × Y)) (Z × W) :=
  ofComplex (xChecks c d) (zChecks c d)ᵀ (checks_commute c d)

/-- The general rank identity of §2.4 for this product, including dependent checks. -/
theorem encoded_rank_balance [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] :
    (asymmetric c d).encodedQubits + (xChecks c d).rank + (zChecks c d).rank =
      Fintype.card I * Fintype.card J := by
  have bound : (xChecks c d).rank + (zChecks c d).rank ≤ Fintype.card (I × J) :=
    cssRank_add_le (asymmetric c d)
  change Fintype.card (I × J) - (xChecks c d).rank - (zChecks c d).rank +
    (xChecks c d).rank + (zChecks c d).rank = _
  rw [← Fintype.card_prod]
  omega

/-- The two components in Qatlib's Pauli convention are evaluated on Z and X errors. -/
theorem product_syndrome (e : PauliLabel (I × J)) :
    pauliSyndrome (asymmetric c d) e =
      (Sum.elim ((c.hX ⊗ₖ (1 : Matrix J J (ZMod 2))) *ᵥ e.2)
        (((1 : Matrix I I (ZMod 2)) ⊗ₖ d.hX) *ᵥ e.2), zChecks c d *ᵥ e.1) := by
  change (xChecks c d *ᵥ e.2, zChecks c d *ᵥ e.1) = _
  rw [xChecks, Matrix.fromRows_mulVec]

end QatlibQuantumErrorCorrection.Papers.ProductCss22
