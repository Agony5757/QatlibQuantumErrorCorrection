module

import QatlibQuantumErrorCorrection.Papers.ConcatCss21.Counting
import Mathlib.Data.Matrix.ColumnRowPartitioned

open QatlibQuantumErrorCorrection.Papers.ConcatCss21
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Finset
open scoped Matrix

private abbrev K := Fin 3 ⊕ Unit
private abbrev I := K ⊕ Unit

private def inner (F : Type) [Field F] : Inner F I K Unit where
  G := Matrix.fromCols 1 0
  H := Matrix.fromCols 0 1
  orthogonal := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero]
  onto := by
    intro s
    refine ⟨Sum.elim s 0, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero]
  dimension := by
    have onto : Function.Surjective
        (Matrix.fromCols (0 : Matrix Unit K F) (1 : Matrix Unit Unit F)).mulVecLin := by
      intro s
      refine ⟨Sum.elim 0 s, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec,
        Matrix.zero_mulVec, zero_add]
    rw [Matrix.rank, LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi]
    simp [I, K]

private def outer {F : Type} [Field F] (a : Fin 3 → F) : Matrix (Fin 3) K F :=
  Matrix.fromCols 1 (Matrix.of fun i _ => a i)

private theorem accepts {F : Type} [Field F] {a : Fin 3 → F} {s : K → F}
    (h : outer a *ᵥ s = 0) (i : Fin 3) : s (.inl i) + a i * s (.inr ()) = 0 := by
  rw [outer, Matrix.fromCols_mulVec, Matrix.one_mulVec] at h
  simpa [Matrix.mulVec, dotProduct] using congrFun h i

private theorem incidence {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (s : K → F) (hs : s ≠ 0) : #{a : Fin 3 → F | outer a *ᵥ s = 0} ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have h := accepts (mem_filter.mp ha).2
  have h' := accepts (mem_filter.mp hb).2
  have nz : s (.inr ()) ≠ 0 := by
    intro hz
    apply hs
    funext i
    rcases i with i | ⟨⟩
    · simpa [hz] using h i
    · exact hz
  funext i
  exact mul_right_cancel₀ nz (add_left_cancel ((h i).trans (h' i).symm))

example (a : Fin 3 → ZMod 3) :
    LinearMap.range ((outer a) * (inner (ZMod 3)).G)ᵀ.mulVecLin ≤
      LinearMap.ker (inner (ZMod 3)).H.mulVecLin :=
  (dual_containment (inner (ZMod 3)) (outer a)).1

example (a : Fin 3 → ZMod 2) :
    (binaryCode (inner (ZMod 2)) (outer a)).encodedQubits = 1 := by
  rw [binary_encoded]
  have onto : Function.Surjective (outer a).mulVecLin := by
    intro s
    refine ⟨Sum.elim s 0, ?_⟩
    rw [Matrix.mulVecLin_apply, outer, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec,
      Matrix.mulVec_zero, add_zero]
  have h := (outer a).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi, Module.finrank_pi] at h
  have three : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have four : Fintype.card K = 4 := by simp [K]
  rw [three, four] at h
  omega

/- Five physical coordinates, four inner coordinates and eight choices of a binary column.
Each nonzero inner syndrome is accepted by at most one choice, and 5 < 8. -/
example :
    ∃ a : Fin 3 → ZMod 2, (2 : ℕ∞) ≤ side (outer a * (inner (ZMod 2)).G) (inner (ZMod 2)).H := by
  apply exists_avoiding (inner (ZMod 2)) outer 2 1 incidence
  simp [I, K, ZMod.card]

#print axioms checks_commute
#print axioms dual_containment
#print axioms partial_rank
#print axioms x_dimension
#print axioms logical_dimension
#print axioms inner_degeneracy
#print axioms split_error
#print axioms binary_encoded
#print axioms first_sector_bound
#print axioms second_sector
#print axioms binary_min_eq_logical
#print axioms low_weight_bound
#print axioms exists_avoiding
#print axioms asymmetric_bounds
