# ProductCss22 source review

This is the first work in ErrorCorrection issue #2, B01 #1. The source is [Ostrev, Orsucci, Lázaro and Matuz, arXiv:2209.13474v2](https://arxiv.org/pdf/2209.13474v2). The integrated appendices A and B share the PDF digest `c8707f2c08743ddddbf2f0545019eed37ec984bb5d6a042ecb0d48d5638ac9de`. The title page identifies the article as CC BY 4.0. The Lean proofs are original development using the existing Qatlib CSS interface and Mathlib. No paper pages or external proof code are redistributed.

The released provider is Qatlib `5f72bfa81db6e7b64c60b39397577722c660e150`. Its paired Metadata v4.0.6 index has no paper matching arXiv 2209.13474, DOI 10.22331/q-2024-07-22-1420, or the full title. The local proof revision is `9cdfc55862636fc1aee02ac276ef31ca4dba0bba`. The local record has 15 compiled theorem bindings. The pre-existing duality theorem stays in its own Concepts unit.

## Scope and evidence

| Source | What the implementation proves | Limits |
| --- | --- | --- |
| §2.4, pp. 5–6 | The Qatlib rank bound and its ordinary encoded-qubit count yield the exact balance for the product. The input Pauli label is stored as (X, Z). | The paper displays (Z, X). Both conventions send the Z error to the X checks. No stabilizer representation theorem is re-proved. |
| §3.1, pp. 6–7, (10)–(12) | For arbitrary finite binary CSS components, the stacked X checks commute with the tensor Z checks. The product is an ordinary `CssData` via `CssBuild.ofComplex`. | X or Z rows may be redundant. The construction makes no rank or independence assumption. |
| §3.1, parameter table | A rectangular rank factorization gives Kronecker rank multiplication. Tensoring kernel projections proves the stacked X nullity. The encoded count equals k₁ˣk₂ˣ − r₁ᶻr₂ᶻ. | This is a count of logical qubits. It does not establish a distance bound, row weight or decoding success. |
| §5.1, (37) | Quotient coordinates give a complete relation matrix with exactly m − rank H rows and kernel equal to the column space of H. The proof includes zero and full rank. | The proof establishes existence independently of the paper’s Gaussian elimination procedure. |
| §§5.1–5.2, (38) | Any M with M H = 0 removes the data contribution. The extended parity-check matrix returns the measured and meta-syndromes. For complete M, an undetected readout error belongs to the column space of H. | The explicit crossing checks may omit relations for dependent rows. Their annihilation identity is proved directly. |

The ordinary consumer instantiates two binary pairs with one all-ones X row and one all-ones Z row on two physical qubits per component. The resulting four-qubit example verifies commutation and the encoded-count formula, constructs complete relations, and gives a concrete single readout flip with crossing syndrome 1 for every data error. It prints the axioms of all 15 public theorems. The shared-looking rank results remain in this paper until another source actually needs the same interface.

## Remaining work

Sections 3.2–3.4 and Appendix A treat different constructions. For the paper's SPC(3,1) example, the source gives [[512,174,8]], check row weight 8, column weight 3, and 23 redundant rows per check matrix. Appendix A.5 gives meta-check distance 3 for SPC(3,s). None of those numerical parameter or distance claims follows from the four-qubit consumer. The SPC family’s asymptotic distance growth, Appendix B's belief propagation decoder, the error-rate curves in Figs. 2–3, and the geometric scheduling discussion in §6 remain outside the Lean results. The score inputs keep these targets open.
