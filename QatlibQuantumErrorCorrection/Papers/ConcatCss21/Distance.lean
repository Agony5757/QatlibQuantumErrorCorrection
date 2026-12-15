module

public import QatlibQuantumErrorCorrection.Papers.ConcatCss21.Partial
public import Mathlib.InformationTheory.Hamming

/-!
# Asymmetric logical weights and degeneracy

ConcatCss21, arXiv:2107.05174v2, Lemmas 4 and 6, Eqs. (7)–(9), (13) and (15).
We use extended naturals so the infimum of an empty logical sector is infinity.
The identification with logical Pauli weight below uses the binary Qatlib model.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.ConcatCss21

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open scoped Matrix

variable {F I K X Z : Type*} [Field F] [DecidableEq F] [Fintype I] [Fintype K]

/-- Minimum Hamming weight in the kernel of H outside the row space of the opposite checks. -/
noncomputable def side [Fintype Z] (H : Matrix X I F) (L : Matrix Z I F) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ v : I → F, H *ᵥ v = 0 ∧
    v ∉ LinearMap.range Lᵀ.mulVecLin ∧ (hammingNorm v : ℕ∞) = w}

/-- Minimum weight of a nonzero word of the inner classical code. -/
noncomputable def classicalDistance (H : Matrix Z I F) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ v : I → F, H *ᵥ v = 0 ∧ v ≠ 0 ∧ (hammingNorm v : ℕ∞) = w}

variable (c : Inner F I K Z) (B : Matrix X K F)

/-- The first sector in (13) is a subset of the nonzero inner codewords. -/
theorem first_sector_bound [Fintype X] :
    classicalDistance c.H ≤ side c.H (B * c.G) := by
  apply sInf_le_sInf
  rintro w ⟨v, hv, hout, hw⟩
  exact ⟨v, hv, fun h => hout (h ▸ Submodule.zero_mem _), hw⟩

/-- The second sector in (13) consists of exactly the errors with a nonzero
inner syndrome accepted by the outer code. Degenerate errors have disappeared. -/
theorem second_sector [Fintype Z] :
    side (B * c.G) c.H =
      sInf {w : ℕ∞ | ∃ v : I → F, c.G *ᵥ v ≠ 0 ∧
          B *ᵥ (c.G *ᵥ v) = 0 ∧ (hammingNorm v : ℕ∞) = w} := by
  unfold side
  rw [← inner_degeneracy]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, ne_eq, and_left_comm]

/-- The pair is ordered as the source's dZ, dX in (8) and (9). -/
noncomputable def orderedDistances [Fintype X] [Fintype Z] : ℕ∞ × ℕ∞ :=
  (max (side c.H (B * c.G)) (side (B * c.G) c.H),
   min (side c.H (B * c.G)) (side (B * c.G) c.H))

/-- The smaller sector weight is the minimum nontrivial logical Pauli weight
for the actual binary CSS object, by the public Qatlib distance theorem. -/
theorem binary_min_eq_logical [Fintype X] [Fintype Z]
    (inner : Inner (ZMod 2) I K Z) (outer : Matrix X K (ZMod 2)) :
    (orderedDistances inner outer).2 =
      sInf {w : ℕ∞ | ∃ x z : I → ZMod 2,
        (outer * inner.G) *ᵥ z = 0 ∧ inner.H *ᵥ x = 0 ∧
        ¬(x ∈ LinearMap.range (outer * inner.G)ᵀ.mulVecLin ∧
          z ∈ LinearMap.range inner.Hᵀ.mulVecLin) ∧ (pauliWeight x z : ℕ∞) = w} := by
  change min (side inner.H (outer * inner.G)) (side (outer * inner.G) inner.H) = _
  rw [min_comm]
  exact cssDistance_eq_logical (binaryCode inner outer)

end QatlibQuantumErrorCorrection.Papers.ConcatCss21
