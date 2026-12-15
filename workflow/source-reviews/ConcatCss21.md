# ConcatCss21 source review

Issue #2, B01 #6, second in the reading order. The fixed source is [Jihao Fan, Jun Li, Ya Wang, Yonghui Li, Min-Hsiu Hsieh and Jiangfeng Du, arXiv:2107.05174v2](https://arxiv.org/pdf/2107.05174v2). The PDF SHA-256 is `3461e4ff593c1b80335a3efe30c289655fd11949bf36f889980aa8ee2b101dc7`. The article identification is taken from the intake roster and the authors from the PDF. No redistribution of the article or third-party proof code is required. The proofs are new code under the repository license.

The mathematical revision is `6a1c7cbf245d5c9738bb90865b264f16435fbb14`. The paired Qatlib release is `5f72bfa81db6e7b64c60b39397577722c660e150` with Metadata v4.0.6. Its Paper index has no matching arXiv work, DOI or full title. The 17 public Paper declarations consist of 14 proved theorems and 3 projections of input hypotheses. The measurements exclude projections when counting new results.

## Field and code assumptions

The matrix arguments hold over any field and apply to every finite field in the source. The inner code record has a generator G, parity matrix H, orthogonality G Hᵀ = 0, surjective map G, and rank H + k₁ = n₁. These hypotheses express that the independent generator rows fill the parity kernel. They do not include a conclusion about the partial concatenation or an outer code. The outer parity matrix B may have redundant rows. The generic maps contain no qubit representation. The existing Qatlib quantum object and the logical Pauli interpretation are used at q = 2.

| Locator | Evidence | Scope |
| --- | --- | --- |
| §II Lemmas 4 and 6, §III (10)–(11) | `checks_commute`, `dual_containment`, `partial_rank`, `x_dimension`, `logical_dimension`, `binary_encoded` | The product B G commutes with H. The transposed check ranges lie in the opposite kernels. The physical width minus the two ranks is the nullity of B. |
| §III (13)–(15) | `inner_degeneracy`, `split_error`, `first_sector_bound`, `second_sector`, `binary_min_eq_logical` | Nontrivial logical sectors exclude the opposite row space. Zero inner syndrome is exactly the degenerate sector. Empty sectors have infinite weight. |
| §III (19) | `low_weight_bound`, `exists_avoiding`, `asymmetric_bounds` | The finite Hamming count and union bound use an explicit per-syndrome incidence hypothesis. The conclusion is for one common choice of outer check. An ensemble is indexed by choices and may include repeated matrices. |

An ordinary consumer checks dual containment over GF(3). Its binary example has five physical coordinates, four inner coordinates and a three-row outer matrix formed from the identity and a variable column. The inner parity check is nonzero. It encodes one qubit. Among the eight possible binary columns, a fixed nonzero syndrome is accepted by at most one choice. The five nonzero words of weight below two give a strict bound of 5 < 8. This proves existence of a choice for the second sector. It establishes no distance-two claim for the whole code.

## Conditions and exclusions

The sentence after (15) uses m dividing n₁ − f, but the formula for kf divides k₁ − f by m. At n₁ = 5, k₁ = 4, f = 1 and m = 2, the former condition holds and the latter divisibility fails. The displayed parameter is 5/2. An application to the alternant construction requires an integral dimension, a valid evaluation set, the incidence bound and a consistent count of parameter choices. The conditional finite exclusion proof uses none of these as implicit facts. This discrepancy does not decide the asymptotic theorem.

The Gilbert–Varshamov limit, the probability and channel estimates, Steane enlargement, the general q-ary quantum existence statement, and the decoder and encoder complexity objectives are open. No asymptotic rate follows merely from the finite example. The implementation uses the earlier ProductCss22 kernel projection in the proof of `split_error`. This is a dependency between the local Lean developments.
