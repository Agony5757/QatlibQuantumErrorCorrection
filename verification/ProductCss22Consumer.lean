module

import QatlibQuantumErrorCorrection.Papers.ProductCss22.Dimension
import QatlibQuantumErrorCorrection.Papers.ProductCss22.MetaCheck

open QatlibQuantumErrorCorrection.Papers.ProductCss22
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open scoped Matrix

private def repetitionPair : CssData (Fin 2) (Fin 1) (Fin 1) where
  hX := Matrix.of fun _ _ => 1
  hZ := Matrix.of fun _ _ => 1
  hcompat := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.transpose_apply, one_mul, Matrix.zero_apply]
    exact ZModModule.add_self _

example : (asymmetric repetitionPair repetitionPair).numQubits = 4 := by
  simp [CssData.numQubits]

example : xChecks repetitionPair repetitionPair * (zChecks repetitionPair repetitionPair)ᵀ = 0 :=
  checks_commute repetitionPair repetitionPair

example (e : PauliLabel (Fin 2 × Fin 2)) (f : ((Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 1)) → ZMod 2) :
    crossings repetitionPair repetitionPair *ᵥ
      ((pauliSyndrome (asymmetric repetitionPair repetitionPair) e).1 + f) =
      crossings repetitionPair repetitionPair *ᵥ f :=
  crossings_readout repetitionPair repetitionPair e f

#print axioms checks_commute
#print axioms encoded_rank_balance
#print axioms product_syndrome
#print axioms noisy_meta_syndrome
#print axioms extended_readout
#print axioms crossings_annihilate
#print axioms crossings_readout

example : (asymmetric repetitionPair repetitionPair).encodedQubits =
    Module.finrank (ZMod 2) (LinearMap.ker repetitionPair.hX.mulVecLin) *
    Module.finrank (ZMod 2) (LinearMap.ker repetitionPair.hX.mulVecLin) -
    repetitionPair.hZ.rank * repetitionPair.hZ.rank :=
  encoded_product repetitionPair repetitionPair

private def oneFlip : ((Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 1)) → ZMod 2 :=
  Sum.elim (fun v => if v.2 = 0 then 1 else 0) (fun _ => 0)

example (e : PauliLabel (Fin 2 × Fin 2)) :
    (crossings repetitionPair repetitionPair *ᵥ
      ((pauliSyndrome (asymmetric repetitionPair repetitionPair) e).1 + oneFlip)) (0, 0) = 1 := by
  rw [crossings_readout]
  simp [crossings, oneFlip, repetitionPair, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type]

#print axioms x_nullity
#print axioms encoded_product
#print axioms complete_meta_checks
#print axioms undetected_iff_realizable

example (e : Fin 2 × Fin 2 → ZMod 2) (f : ((Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 1)) → ZMod 2) :
    let H := xChecks repetitionPair repetitionPair
    ∃ M : Matrix (Fin (4 - H.rank)) ((Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 1)) (ZMod 2),
      M * H = 0 ∧ (M *ᵥ (H *ᵥ e + f) = 0 ↔ ∃ u, H *ᵥ u = f) := by
  intro H
  have card : Fintype.card ((Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 1)) = 4 := by simp
  have existsM := complete_meta_checks H
  rw [card] at existsM
  obtain ⟨M, hker, hzero⟩ := existsM
  exact ⟨M, hzero, undetected_iff_realizable H M hker e f⟩

#print axioms rank_kronecker
#print axioms inner_inverse
#print axioms check_kernel_eq_range
#print axioms kernel_projection
