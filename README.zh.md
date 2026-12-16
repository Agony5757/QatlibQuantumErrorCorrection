# 量子纠错与容错

[English](README.md) · [规划 #1](https://github.com/quantum-atlas-ai/QatlibQuantumErrorCorrection/issues/1) · [台账 #3](https://github.com/quantum-atlas-ai/QatlibQuantumErrorCorrection/issues/3) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

本仓以 CSS 码的代数结构为起点，研究量子纠错与容错编码。 [论文索引](metadata/papers.json)有 2 条登记，具体证明范围与缺口见各篇记录。

新增形式化只面向原始研究论文。综述、调查文章、教程、讲义和教科书用于查找原始出处，保留引用和历史记录，不作为新的形式化目标。

第 92 批验收[原 722 篇](workflow/intake.json)。第 93–105 批核对[电路仓原第 66–78 批](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/blob/68d854f3fae21d7787e173199df95b3e99670854/workflow/intake.json)的 [A25 组 103 篇候选](workflow/a25-candidates.csv)。用 `python3 -B scripts/fetch_papers.py --list --batch 93` 查看首批，固定原件后方可下载。第 106 批验收全部 825 篇。

各领域仓独立构建。Qatlib 提供通用定义、算法接口与 Zoo 论文。这里保留领域论文的原文主张和证明。跨论文引用可在 Metadata 查询，其他领域仓无需安装。[可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)按需领取。

[版本锁](workflow/baseline.json)固定 Qatlib v2026.12.10 和 Metadata v2026.12.10，数据格式为 v4。

## 实际调用

安装 [elan](https://github.com/leanprover/elan)，在仓库根目录按 [lean-toolchain](lean-toolchain) 和 [Lake 锁文件](lake-manifest.json) 构建指定模块。当前直接依赖只有 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality
python3 -B scripts/check.py cache --target QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality
lake build +QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality
```

```lean
import QatlibQuantumErrorCorrection.Concepts.CssAlgebra.Duality
```

[消费者示例](verification/DomainConsumer.lean) · 对一个三坐标 CSS 码实例构造对偶，验证编码量子比特数与距离保持不变。

## 固定版论文

[原文清单](workflow/batch-roster.json)记录本例所选范围。需要 Python 3.11 以上版本。先从仓库根目录列单，再按相同选择批量下载并核对 SHA-256。

```sh
python3 -m venv ../QatlibQuantumErrorCorrection-paper-tools
. ../QatlibQuantumErrorCorrection-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --check
python -B scripts/fetch_papers.py --list --batch 1
python -B scripts/fetch_papers.py --download ../QatlibQuantumErrorCorrection-papers --batch 1
```

## 完整验收

首次构建还需准备锁定的上游。以下命令用于整仓验证，完整门禁见 [GitHub Actions](.github/workflows/verify.yml)。

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/DomainConsumer.lean
```

[工具与上游版本](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
