# 七个球面正三角形的最优排列、共同旋转与商空间

项目以 Lean 4.29.0 和 Mathlib v4.29.0 编写。唯一直接外部包为 Mathlib，锁定提交为 8a178386ffc0f5fef0b77738bb5449d50efeea95。源码由 ChatGPT 根据用户提出的任务、已有论文和审查意见编写。旧版 74 个证明模块未改动。新版增加 7 个证明模块，共 81 个模块、7,566 行，另附复验工具。原文与形式命题的自然语言语义对应仍须数学审阅。

## 入口

```lean
import Seven.Unified

#check Seven.Eight.unified_result
#print axioms Seven.Eight.unified_result
#print Seven.Eight.Congruent
#print Seven.Eight.Moduli
#print Seven.Eight.SharedTurn
#print Seven.Eight.Synchronized
```

新合并定理无额外假设。下文除 Seven.MainTheorem 外的名字均相对于 Seven.Eight。旧入口 complete_result 仍保留。其九项结论 MainTheorem、SectionEight、IndependentNorth、Reorientation、SouthVertex、AxisLimit、ExactExample、AllParameters、AllMotions 在新版继续逐项出现。它们覆盖猜想 5.12、分类及反例、五项补强、参数实现与显式运动。新版另含以下六项。

| 结论 | 含义 |
|---|---|
| FixedLabels | 连续追踪始终属于某一有序正交框架的顶点时，可固定同一个列编号 |
| UniqueRotations | 同一有序运动的累计旋转矩阵唯一 |
| ExactStarts | 由空隙线性变化推得三个实数起始经度的显式公式 |
| EveryTurn | 任意满足连续性、时间表及旋转条件的轨迹都在末段同步 |
| AllSynchronized | 任意最优排列和任意完整半球选法，都有同一组轨迹和旋转同时满足全部几何、时间、端点和同步条件 |
| PathConnectedSpace Moduli | 最优排列按整体旋转和重标号取商后道路连通，包括非空性 |

## 商空间的精确定义与证明

Seven/Orbit.lean 的 Optimal 是顶点数组中满足 Arrangement X (sSup Angles) 的子类型，使用子空间拓扑。Congruent 要求存在单个 U ∈ SO(3)、七片的一个置换 σ、每片各一个顶点置换 τₙ，使 U Xₙⱼ = Y_{σ(n),τₙ(j)}。它不允许各片独立旋转或以反射代替整体旋转。orbitSetoid 直接证明自反、对称和传递。Moduli 是 Mathlib 的 Quotient，取商拓扑。orbit_exact 证明商点相等当且仅当存在上述变换，orbit_continuous 证明商映射连续。

Seven/OctaOrbit.lean 以补入的第八片为坐标基。每片在三条轴上各选择一个符号。内点互不相交保证编码单射，八片与八种编码等势，故为双射。match_frame 在需要时交换目标补片的两列，将对齐矩阵的行列式调整为正一。bits_match 配对余下七片，signed_order 处理每片的列次序，deleted_congruent 证明任意两个删面终态整体全等。

Seven/Moduli.lean 把 timed_motion 的同一条轨迹限制到 unitInterval，构造进入最优排列子类型的连续路径，再投影到商空间。用删面终点的商点相等及路径反向、拼接得到 moduli_path_connected。结论没有声称带编号空间道路连通，也没有引入任意非几何的等价关系。

## 同一轨迹与三个相对旋转

Seven/MotionAudit.lean 收录先前独立的三条审查定理，保留原命名空间 Audit，打印命令移至复验工具。Seven/SameTurn.lean 由 Audit.fixed_label 得到连续顶点的固定列编号。末段三片共用极点 p，另外两列对应的顶点集合依次为 (x,y)、(y,−x)、(−x,−y)。据此将相对旋转对同一组基向量的作用逐一比较，得到矩阵相等。即使初始框架列顺序不同，结论仍成立。

Seven/Relative.lean 定义 a = turnStart (G 0) p l。南三片最初共南极顶点时 a=1/2，初始倾斜时 a=3/4。SharedTurn 明确要求对闭区间 [a,1] 中每个 t 和任意两个北四片之外的编号 n,m，都有

    Rₙ(t) Rₙ(a)ᵀ = Rₘ(t) Rₘ(a)ᵀ.

相对矩阵由 relative_formula 识别为 Aₙ(t) Aₙ(a)ᵀ。累计矩阵 Rₙ(t) 无须相等。时间表允许零空隙和静止阶段，不需要路径唯一或最短转角。

Seven/Unified.lean 的 synchronized_iff 证明 Synchronized X q l 与原 Timed X q l 等价。正向丢掉末项，反向直接对原见证 G,R 应用 shared_turn。合并定理还单独陈述 EveryTurn，从而同步性适用于每一个合格见证。

## 复验

在解压后含 lakefile.toml 的目录工作。首次配置可在安装了 elan、Git、Bash 的联网机器运行 bash run.sh。若已有依赖和缓存，可执行

```bash
sha256sum -c SHA256SUMS
lake build Seven.Unified
lake env lean -DwarningAsError=true Check.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true NewChecks.lean
lake env bash verify.sh
```

Check.lean 展示入口与核心定义。Audit.lean 合并遍历 480 条显式定理的公理依赖，遇到白名单外公理即报错。NewChecks.lean 单独打印新增 27 条的依赖。如需逐条重印全部依赖，执行 lake env lean -DwarningAsError=true Each.lean，耗时较长。verify.sh 在临时目录按依赖顺序重编译全部证明模块，执行合并审计并运行 LeanChecker。Replay.lean 拒绝自设公理、unsafe 和 partial 声明。

本次核验使用本地锁定依赖与已有 Mathlib 缓存，项目从空构建目录执行 Lake 构建，未重放整个 Mathlib。合并审计只检出 propext、Classical.choice、Quot.sound。无 sorry、admit、native_decide 或自设公理。LeanChecker 重放并接受全部 1,623 个项目声明，其中包括 1,124 个定理声明（含生成的辅助定理）。verification.log 归档构建、入口、公理审计和重放记录。each.log 拼合上版未改动的 453 条逐项结果与本次新增的 27 条逐项结果，全部 480 条均另经本次合并审计。
