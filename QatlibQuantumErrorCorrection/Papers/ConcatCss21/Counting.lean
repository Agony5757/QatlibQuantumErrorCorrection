module

public import QatlibQuantumErrorCorrection.Papers.ConcatCss21.Distance
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite low-weight exclusion in the PC-CSS counting argument

ConcatCss21, arXiv:2107.05174v2, proof of Theorem 1, Eqs. (15)–(19).
The family is indexed by choices, so two parameter values may produce the
same matrix. Its incidence bound must be verified for the chosen ensemble.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.ConcatCss21

open Finset
open scoped Matrix

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I]

/-- The sum in (19) bounds all nonzero physical words of weight below the cutoff.
This counts supports first, then nonzero values on each support. -/
theorem low_weight_bound (F I : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] (cutoff : ℕ) :
    #{v : I → F | v ≠ 0 ∧ hammingNorm v < cutoff} ≤
      ∑ j ∈ Ico 1 cutoff, (Fintype.card F - 1)^j * (Fintype.card I).choose j := by
  let extend (s : Finset I) (v : s → {a : F // a ≠ 0}) (i : I) : F :=
    if h : i ∈ s then (v ⟨i, h⟩).1 else 0
  let block (s : Finset I) := univ.image (extend s)
  let layer (j : ℕ) := (powersetCard j (univ : Finset I)).biUnion block
  have q : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    change Fintype.card {a : F // ¬a = 0} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have size (j : ℕ) : (layer j).card ≤
      (Fintype.card F - 1)^j * (Fintype.card I).choose j := by
    rw [Nat.mul_comm, ← card_univ, ← card_powersetCard]
    apply card_biUnion_le_card_mul
    intro s hs
    have sj := (mem_powersetCard.mp hs).2
    change (univ.image (extend s)).card ≤ _
    apply card_image_le.trans
    rw [card_univ, Fintype.card_fun, q, Fintype.card_coe, sj]
  refine le_trans (b := ((Ico 1 cutoff).biUnion layer).card) (card_le_card ?_)
    (card_biUnion_le.trans (sum_le_sum fun j _ => size j))
  intro v hv
  obtain ⟨hnz, hsmall⟩ := (mem_filter.mp hv).2
  refine mem_biUnion.mpr ⟨hammingNorm v, mem_Ico.mpr ⟨hammingNorm_pos_iff.mpr hnz, hsmall⟩, ?_⟩
  let s := univ.filter fun i => v i ≠ 0
  refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
  let values : s → {a : F // a ≠ 0} := fun i => ⟨v i, (mem_filter.mp i.property).2⟩
  refine mem_image.mpr ⟨values, mem_univ _, ?_⟩
  funext i
  by_cases hi : i ∈ s
  · simp [extend, hi, values]
  · have zero : v i = 0 := by
      by_contra h
      exact hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [extend, hi, zero]

variable {K X Z T : Type*} [Fintype K] [Fintype T]
  (c : Inner F I K Z) (family : T → Matrix X K F)

/-- The incidence and size estimates in (19) suffice to exclude every low-weight
nondegenerate error. There is no lower bound on the dual distance of the inner code. -/
theorem exists_avoiding [Fintype Z] [Fintype X] (cutoff bound : ℕ)
    (incidence : ∀ s : K → F, s ≠ 0 → #{t | family t *ᵥ s = 0} ≤ bound)
    (budget : bound * (∑ j ∈ Ico 1 cutoff,
      (Fintype.card F - 1)^j * (Fintype.card I).choose j) < Fintype.card T) :
    ∃ t, (cutoff : ℕ∞) ≤ side (family t * c.G) c.H := by
  classical
  let low := univ.filter fun v : I → F => v ≠ 0 ∧ hammingNorm v < cutoff
  let bad (v : I → F) := if c.G *ᵥ v = 0 then (∅ : Finset T)
    else univ.filter fun t => family t *ᵥ (c.G *ᵥ v) = 0
  have fewer : (low.biUnion bad).card < (univ : Finset T).card := by
    rw [card_univ]
    have hb : ∀ v ∈ low, (bad v).card ≤ bound := by
      intro v _
      by_cases h : c.G *ᵥ v = 0
      · simp [bad, h]
      · simpa only [bad, ite_eq_right h] using incidence (c.G *ᵥ v) h
    refine lt_of_le_of_lt (card_biUnion_le_card_mul low bad bound hb) ?_
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left bound (low_weight_bound F I cutoff)) budget
  obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card fewer
  refine ⟨t, ?_⟩
  rw [second_sector]
  apply le_sInf
  rintro _ ⟨v, hnz, accepted, rfl⟩
  apply Nat.cast_le.mpr
  by_contra! small
  have nonzero : v ≠ 0 := by
    intro h
    exact hnz (by rw [h, Matrix.mulVec_zero])
  apply ht
  refine mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, nonzero, small⟩, ?_⟩
  simp only [bad, ite_eq_right hnz]
  exact mem_filter.mpr ⟨mem_univ _, accepted⟩

/-- The same selected outer check has both ordered distance lower bounds of Lemma 6. -/
theorem asymmetric_bounds [Fintype Z] [Fintype X] (cutoff bound : ℕ)
    (incidence : ∀ s : K → F, s ≠ 0 → #{t | family t *ᵥ s = 0} ≤ bound)
    (budget : bound * (∑ j ∈ Ico 1 cutoff,
      (Fintype.card F - 1)^j * (Fintype.card I).choose j) < Fintype.card T) :
    ∃ t, max (classicalDistance c.H) (cutoff : ℕ∞) ≤ (orderedDistances c (family t)).1 ∧
      min (classicalDistance c.H) (cutoff : ℕ∞) ≤ (orderedDistances c (family t)).2 := by
  obtain ⟨t, h⟩ := exists_avoiding c family cutoff bound incidence budget
  exact ⟨t, max_le_max (first_sector_bound c (family t)) h,
    min_le_min (first_sector_bound c (family t)) h⟩

end QatlibQuantumErrorCorrection.Papers.ConcatCss21
