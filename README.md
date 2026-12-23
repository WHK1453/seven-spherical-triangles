# Optimal packings of seven equilateral spherical triangles

[English preprint](papers/Seven-Spherical-Triangles-v7.pdf) · [中文预印本](papers/Hass-Schlafly-5.12-v8.pdf) · [Lean theorem](Seven-Unified/Seven/Unified.lean) · [复验说明](Seven-Unified/README.md)

This repository presents a proposed solution to both parts of Conjecture 5.12 in Joel Hass and Roger Schlafly, [*Maximal Polygonal Packings on the Sphere*](https://arxiv.org/abs/2612.01131v1). The manuscripts are preprints. The Lean proofs check the formal statements. The correspondence with the original conjecture remains open to independent mathematical review.

## Results

Seven congruent equilateral spherical triangles with disjoint interiors have maximum common angle **90°**. In every optimal packing, four triangles share a vertex and tile a hemisphere.

The other three have a unique common point, which can lie inside an edge of one triangle. Section 8 classifies the possibilities and gives a continuous motion to a regular octahedron with one face removed. The space of optimal packings is path connected after identifying simultaneous rotations, permutations of the seven triangles and independent permutations of the vertices of each triangle.

## Manuscripts

| Edition | Paper | XeLaTeX |
| --- | --- | --- |
| English v7 | [PDF](papers/Seven-Spherical-Triangles-v7.pdf) | [Source](papers/Seven-Spherical-Triangles-v7.tex) |
| 中文第八稿 | [PDF](papers/Hass-Schlafly-5.12-v8.pdf) | [源文件](papers/Hass-Schlafly-5.12-v8.tex) |

The papers include their figures and references. Run XeLaTeX twice, repeating if cross-references change. The directory [Seven-Unified](Seven-Unified/) contains the extracted project referred to as Seven-Unified.zip in both papers.

## Verify the proofs

Use Lean 4.29.0 and Mathlib v4.29.0. Start at the repository root with elan, Git, Bash and network access. The first command below enters the Lean project. The setup script retrieves the required cache, recompiles the proof modules, audits their axioms and runs LeanChecker.

```bash
cd Seven-Unified
bash run.sh
lake build Seven.Unified
lake env lean -DwarningAsError=true Check.lean
```

The combined theorem is [Seven.Eight.unified_result](Seven-Unified/Seven/Unified.lean). To inspect it in Lean, use

```lean
import Seven.Unified
#check Seven.Eight.unified_result
#print axioms Seven.Eight.unified_result
```

The archived [verification log](Seven-Unified/verification.log) records 81 proof modules, 480 explicitly declared theorems and 1,623 replayed project declarations. The audit found only `propext`, `Classical.choice` and `Quot.sound`. Replay uses the imported dependencies and does not replay Mathlib itself.

Three [supplementary checks](checks/Reconcile.lean) test the quotient topology, the equivalence relation and the use of one motion and one rotation family throughout. They are separate from the 480-theorem count. From the same directory, run

```bash
lake env lean -DwarningAsError=true ../checks/Reconcile.lean
```

## Provenance

The human participant selected the problem, set methodological and verification requirements, and coordinated reviews. AI systems developed the proofs, prepared the manuscripts and figures, wrote the Lean formalization and performed technical checks. The disclosure at the end of each manuscript describes the contributions in detail. The manuscripts carry no personal byline in this snapshot.

## 中文简介

本仓库收录 Hass–Schlafly 猜想 5.12 两部分的证明、等号分类、刚性加强命题的反例及商空间道路连通性推论。允许边界接触，要求内部两两不交。商空间同时忽略整体旋转、七片的排列次序及每片内部的顶点次序。

中英文稿末尾列有人工智能贡献说明。形式化验证的范围和复验方法见[中文说明](Seven-Unified/README.md)。欢迎指出原始猜想、纸面论证和形式命题之间的任何差异。
