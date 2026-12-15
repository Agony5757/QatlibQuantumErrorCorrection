module

public import QatlibQuantumErrorCorrection.Papers.ProductCss22.Asymmetric

/-!
# Redundant checks and noisy syndrome readout

ProductCss22, arXiv:2209.13474v2, §§3.1 and 5.1–5.2.
The crossing constraints below annihilate every noiseless X syndrome.
For arbitrary dependent component checks the constraints need not span all relations.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.ProductCss22

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open scoped Matrix Kronecker

/-- In §5.1 the readout error adds to the measured syndrome. Every check relation
eliminates the data contribution. This needs only the lower block of (37). -/
theorem noisy_meta_syndrome {I X R : Type*} [Fintype I] [Fintype X]
    (H : Matrix X I (ZMod 2)) (M : Matrix R X (ZMod 2)) (relation : M * H = 0)
    (e : I → ZMod 2) (f : X → ZMod 2) :
    M *ᵥ (H *ᵥ e + f) = M *ᵥ f := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, relation, Matrix.zero_mulVec, zero_add]

/-- Equation (38), with the second component computed from the observed first one. -/
theorem extended_readout {I X R : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (H : Matrix X I (ZMod 2)) (M : Matrix R X (ZMod 2)) (relation : M * H = 0)
    (e : I → ZMod 2) (f : X → ZMod 2) :
    Matrix.fromBlocks H (1 : Matrix X X (ZMod 2)) (0 : Matrix R I (ZMod 2)) M *ᵥ
      Sum.elim e f = Sum.elim (H *ᵥ e + f) (M *ᵥ (H *ᵥ e + f)) := by
  rw [noisy_meta_syndrome H M relation e f]
  simp [Matrix.fromBlocks_mulVec, Function.comp_def]

variable {I J X Y Z W : Type*} [Fintype I] [Fintype J]
  (c : CssData I X Z) (d : CssData J Y W)

/-- One consistency constraint for each pair of component X checks. -/
def crossings [DecidableEq X] [DecidableEq Y] :
    Matrix (X × Y) ((X × J) ⊕ (I × Y)) (ZMod 2) :=
  Matrix.fromCols ((1 : Matrix X X (ZMod 2)) ⊗ₖ d.hX)
    (c.hX ⊗ₖ (1 : Matrix Y Y (ZMod 2)))

variable [DecidableEq I] [DecidableEq J] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]

/-- Each summand is the same Kronecker product. Over the binary field they cancel. -/
theorem crossings_annihilate : crossings c d * xChecks c d = 0 := by
  rw [crossings, xChecks, Matrix.fromCols_mul_fromRows,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  exact ZModModule.add_self _

/-- For the actual asymmetric code, the crossing syndrome detects only readout errors. -/
theorem crossings_readout (e : PauliLabel (I × J)) (f : (X × J) ⊕ (I × Y) → ZMod 2) :
    crossings c d *ᵥ ((pauliSyndrome (asymmetric c d) e).1 + f) = crossings c d *ᵥ f :=
  noisy_meta_syndrome (xChecks c d) (crossings c d) (crossings_annihilate c d) e.2 f

end QatlibQuantumErrorCorrection.Papers.ProductCss22
