module

import QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality

open Qatlib.Concepts.ErrorCorrection.CssBuild
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open QatlibQuantumErrorCorrection.Concepts.CssAlgebra

example (c : CssData (Fin 3) (Fin 1) (Fin 2)) :
    (dual c).encodedQubits = c.encodedQubits ∧ cssDistance (dual c) = cssDistance c :=
  dual_preserves_parameters c
