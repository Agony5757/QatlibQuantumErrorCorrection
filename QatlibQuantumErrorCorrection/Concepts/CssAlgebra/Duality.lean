module

public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.CssBuild.Constructions

/-!
# CssAlgebra

A small consumer-facing lemma for stabilizer and CSS codes, recovery, and fault tolerance.
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Concepts.CssAlgebra

open Qatlib.Concepts.ErrorCorrection.CssBuild
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode

/-- Exchanging the X and Z checks preserves both the logical dimension and the distance. -/
theorem dual_preserves_parameters {ι κX κZ : Type*} [Fintype ι] [Fintype κX] [Fintype κZ]
    (c : CssData ι κX κZ) :
    (dual c).encodedQubits = c.encodedQubits ∧ cssDistance (dual c) = cssDistance c :=
  ⟨dual_encoded c, dual_distance c⟩

end QatlibQuantumErrorCorrection.Concepts.CssAlgebra
