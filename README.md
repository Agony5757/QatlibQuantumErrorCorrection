<div align="center">

# Qatlib · Quantum error correction and fault tolerance

[简体中文](README.zh.md) · [Papers](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumErrorCorrection) · [Findings](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumErrorCorrection&tab=errata) · [Dependencies & builds](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

</div>

The library studies how classical codes give rise to quantum error-correcting codes. Its CSS constructions relate duality to the number of encoded qubits and the code distance.

The [paper index](metadata/papers.json) links each record to its source edition, Lean declarations and proof coverage. Check the hypotheses and remaining gaps before reusing a result.

## Using this library

Install [elan](https://github.com/leanprover/elan) and run the commands from the repository root. The [toolchain](lean-toolchain) selects Lean 4.35.0. [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10) is the only direct [Lake dependency](lakefile.toml). You can build this library without cloning other domain repositories.

Taking the dual preserves the number of encoded qubits and the code distance. The example checks a CSS construction on three coordinates.

```lean
import QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality

#check QatlibQuantumErrorCorrection.Concepts.CssAlgebra.dual_preserves_parameters
```

[Theorem source](QatlibQuantumErrorCorrection/Concepts/CssAlgebra/Duality.lean) · [Worked example](verification/DomainConsumer.lean)

To build just this module, inspect its dependencies, fetch the required cache entries and then run Lake.

```sh
python3 -B scripts/check.py plan --target QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality
python3 -B scripts/check.py cache --target QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality
lake build +QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality
```

## Papers and findings

We formalize results from original research papers. Reviews, surveys, tutorials, lecture notes and textbooks serve as background and help locate primary sources.

Each [paper record](metadata/papers) stores findings in `errata`. The record distinguishes confirmed defects, documented observations and cases where review found no defect. [Open an issue](https://github.com/quantum-atlas-ai/QatlibQuantumErrorCorrection/issues/new) with the source edition, page or equation, and supporting evidence.

### Source editions

With Python 3.11 or later, list the default selection from the [source list](workflow/batch-roster.json) before downloading. The downloader verifies each file against its recorded SHA-256 digest.

```sh
python3 -m venv ../QatlibQuantumErrorCorrection-paper-tools
. ../QatlibQuantumErrorCorrection-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumErrorCorrection-papers
```

## Verification

The [version record](workflow/baseline.json) pairs [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10) with [Metadata v2026.12.10](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.10). The [Lake manifest](lake-manifest.json) fixes transitive dependencies. The [verification workflow](.github/workflows/verify.yml) lists all checks.

For a full build, check the library and its axioms, then run the example above.

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/DomainConsumer.lean
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates)
