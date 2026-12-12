# Quantum Error Correction

An independent Lean 4 library for stabilizer and CSS codes, recovery, and fault tolerance.

The initial concept and ordinary consumer exercise the pinned Qatlib interfaces. Paper implementation records are added after formal verification.

## Paper intake

The [intake](workflow/intake.json) assigns 722 works to 91 paper batches.
Batch 92 checks the completed inventory. Field and paper ordinals follow
the original corpus. The first batch selects 稳定子与 CSS 码的代数和编码 (B01), entries 1–8.
Its [source roster](workflow/batch-roster.json) records the reading order,
versioned originals, SHA-256 digests, and initial proof targets.

Use the [repository issues](https://github.com/Agony5757/QatlibQuantumErrorCorrection/issues) for the full plan,
active batch, and verification receipts.

```bash
python3 -B scripts/fetch_papers.py --check
python3 -B scripts/fetch_papers.py --list --batch 1
python3 -m venv .venv
. .venv/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --download paper-cache --batch 1
```

The downloader tries QAtlas first and can read the same version from its fixed
arXiv PDF URL. Each successful download must match the recorded SHA-256. Raw PDFs
belong in the local cache. The source receipts are kept in
[`workflow/source-receipts/`](workflow/source-receipts/).

## Verification

Lean 4.35.0 and the Qatlib revision are recorded in
[`workflow/baseline.json`](workflow/baseline.json). The read-only GitHub Actions
workflow builds the library, audits its axiom closure, evaluates the ordinary
consumer and compares generated Metadata v4. The source and proof checks run
independently.
