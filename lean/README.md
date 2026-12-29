# 《记忆消除场通论》的 Lean 4 证明

这里验证[场方程](../worldview/记忆消除场.md)在给定假设下的数学推论。唯象方程、参数取值和观测材料的可信度仍需在模型之外判断。

## 电子本附件与证明索引

《记忆消除场通论》的电子本 PDF 附有独立证明包 `FieldModel.zip`，本地排书（`./books/field/build.sh`）会自动嵌入并回读核对，无需安装 Lean。读者从 PDF 阅读器的附件面板保存并解压压缩包后，先读根目录的 `00-索引.txt`（仓库源文件为 [`INDEX.txt`](INDEX.txt)），其中已有按附录与章节编排的定理对照和复核步骤。

## 运行

已安装 Elan 的环境可在仓库根目录执行以下命令。Lean 和 mathlib 都固定为 4.37.0。第一次需要联网，预编译依赖放在本目录的 `.lake/` 下。

```sh
cd lean
lake exe cache get \
  Mathlib.Analysis.InnerProductSpace.Rayleigh Mathlib.Analysis.InnerProductSpace.ProdL2 \
  Mathlib.Analysis.InnerProductSpace.Calculus Mathlib.Analysis.Calculus.Deriv.MeanValue \
  Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.SpecialFunctions.ExpDeriv \
  Mathlib.Analysis.ODE.ExistUnique Mathlib.Analysis.SpecialFunctions.Log.Deriv \
  Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv \
  Mathlib.Analysis.SpecialFunctions.ImproperIntegrals Mathlib.Tactic.Positivity \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build
lake test
```

后续运行 `lake build` 和 `lake test` 即可。[检查程序](Checks.lean)核对第二、四、八章的算例和 A.3 的过渡情形，并检查 `FieldModel` 各模块的声明。允许的公理只有 Lean 标准的 `propext`、`Classical.choice` 和 `Quot.sound`。若要用 Lean 内核逐模块重放证明，可再运行 `LEAN_NUM_THREADS=1 lake env leanchecker -v FieldModel Checks`。

## 对照书稿

| 书稿 | Lean 入口 | 已验证的内容 |
|---|---|---|
| [第三章](../books/field/ch3.tex) | [Ratchet](FieldModel/Ratchet.lean) 的 `SolvesOn`、`segment_solves`、`SolvesOn.exact_value` | 驻留场不降、同初值解的唯一性、退潮与冻结条件、常值段解析解 |
| [第三章](../books/field/ch3.tex) | [Ratchet](FieldModel/Ratchet.lean) 的 `envelope_error`、`tendsto_envelope`、`pulse_bound` | 常值段最大值近似的精确误差、快速耦合极限、矩形尖峰抬升量的上界 |
| [附录定理 A.1](../books/field/backmatter.tex) | [Spectrum](FieldModel/Spectrum.lean) 的 `theorem_A1` 和 [Block](FieldModel/Block.lean) 的 `decay_bound` | 从自伴对角块的谱下界与耦合上界，推出整体增生、无外源解的总模长不增及长期归零 |
| [附录定理 A.2](../books/field/backmatter.tex) | [Sylvester](FieldModel/Sylvester.lean) 的 `integral_tendsto` 和 [Diagonal](FieldModel/Diagonal.lean) 的 `theorem_A2` | 算符积分绝对收敛、解的范数上界与唯一性、块对角相似分解及任意初态的闭式解 |
| [附录推论 A.3](../books/field/backmatter.tex) | [Dominance](FieldModel/Dominance.lean) 的 `share_limit_iff` 和 [Uncoupled](FieldModel/Uncoupled.lean) 的 `corollary_A3` | 实证占比趋零的充要条件与衰减速率、慢分量抵消时的正下界、纯实证记忆始终不激活叙事的充要条件及最大不变子空间 |
| [第四章](../books/field/ch4.tex)与[附录命题 A.4](../books/field/backmatter.tex) | [TwoModes](FieldModel/TwoModes.lean) 的 `solution_unique`、`proposition_A4`、`transient` | 初值为 (1, 0) 的二维闭式解及唯一性、总模长严格下降、叙事分量先升后降、唯一峰值的位置与高度、长期归零 |
| [第二章](../books/field/ch2.tex)与[附录命题 A.5](../books/field/backmatter.tex) | [Scaling](FieldModel/Scaling.lean) 的 `rescale`、`bistable_iff` 和 [Fold](FieldModel/Fold.lean) 的 `nondegenerate` | 均匀约化、时间与存量的无量纲化、折点位置、临界场强及鞍结分岔的非退化条件 |
| [附录命题 A.5](../books/field/backmatter.tex) | [Branches](FieldModel/Branches.lean) 的 `coalescence` 和 [Bistability](FieldModel/Bistability.lean) 的 `proposition_A5`、`critical_basins`、`collapse` | 正平衡支合并、双稳态的充要条件、各吸引域、临界点单侧吸引及超临界场强下的全局归零 |
| [第二章](../books/field/ch2.tex)与[第八章](../books/field/ch8.tex) | [Window](FieldModel/Window.lean) 的 `crossing`、`Branches.window` 及[数值核对](Checks/Fold.lean) | 高场窗口的临界时长存在且唯一，退潮时刻决定恢复与否，示范参数下的平衡点和临界场强 |
| [第八章](../books/field/ch8.tex) | [Passage](FieldModel/Passage.lean) 的 `elapsed` 和 [Peak](FieldModel/Peak.lean) 的 `scenario_exists`、`peak25`、`peak15` | 给出两组高场情景下穿越恢复门槛的时间与第 50 年累计削减率的严格上下界 |

第三章允许每段内部可导、端点连续，便于在环境场跳变处拼接。一般时变环境下的单调性和唯一性以解存在为前提。最大值极限目前只证明了单个常值段。

A.1 直接在两个实希尔伯特空间的正交直和上处理算符指数解。证明采用加权能量 $W = 4\lVert x\rVert^2 + \lVert y\rVert^2$。令 $m$ 为两个谱下界中的较小者，可得 $W(s) \le e^{-ms} W(0)$。这足以推出长期归零。书中通过 Duhamel 展开给出的算符范数估计未单独形式化。

A.2、A.3 沿用 A.1 的实希尔伯特空间。用 `Block.ofSpectrum` 构造算符，再用 `separated_of_spectrum` 引入严格谱间隙。[指数估计](FieldModel/Evolution.lean)允许取任意低于实证谱下界的叙事谱上界。A.2 直接证明积分是 Sylvester 算符的双侧逆，由此得到唯一性。

A.3 区分了慢分量抵消与从未激活叙事。[过渡算例](Checks/Transition.lean)取两个实证分量、一个叙事分量。初始叙事为零，慢分量也为零，但叙事分量的初始导数为 −1。此后叙事一度出现，实证占比始终有正下界，最终总模长趋零。

A.4 还覆盖了临界耦合。总模长平方的导数可以在某一刻为零，但叙事与实证之比严格递增，因此不可能持续为零。检查程序同时验证了一个这样的例子和书中示意参数下的峰值时刻、峰值处的分量之比。

A.5 以空间梯度为零、基础供能等于维生能耗、各系数固定为前提。代码中的 `θ`、`d`、`uMin`、`sn`、`critical` 分别对应 $\theta_{\mathrm c}$、$u_0$、$u_{\min}$、$u_{\mathrm{sn}}$、$\mu_{\mathrm{sn}}$。[正向解](FieldModel/ScalarFlow.lean)对每个物理初值存在且唯一，始终留在 $[0,1]$ 内。[稳定性和收敛性](FieldModel/Attraction.lean)也相对于这个区间定义，包含零阻尼时的端点 $u=1$。

高场窗口取两段恒定的驻留场强，切换时存量连续。若初始存量高于低场的恢复门槛，持续的超临界高场会在有限时间内把存量压到门槛。此前退潮能恢复，恰在此时退潮会停在门槛，此后退潮则趋零。数值核对用有理数区间验证折点和稳态的舍入值。

## 第八章的数值检验

取 $R=1$ 时的精确上稳态为初值，精确下分支正根为恢复门槛。书中展示的 0.943 和 0.0707 仅用于核对舍入。跃升后 $R$ 保持恒定，其他参数沿用第二章示范值。以下均为开区间。

| 驻留场强 | 穿越时间（年） | 第 50 年累计削减率 |
|---|---|---|
| 25 | (37.165, 37.166) | (96.029%, 96.031%) |
| 15 | (92.593, 92.594) | (79.657%, 79.659%) |

验证采用分离变量法。令 $b=0.4R-8$，$D_b(u)=((15u+b)^2+11)/15$。这两组情景都有 $b^2=4$。对正存量定义

$$
F_b(u)=10\log\frac{u^2}{D_b(u)}
+\frac{100-20b}{\sqrt{11}}\arctan\frac{15u+b}{\sqrt{11}}.
$$

沿解有 $dF_b/d\tau=-5$，其中 $\tau=0.2t$。因此从 $h$ 降到 $x$ 所需的年数恰为 $F_b(h)-F_b(x)$。把 $x$ 换成两个试算存量，若所得耗时分居 50 年两侧，就能夹住第 50 年的存量，进而得到削减率。

[有理近似](FieldModel/RationalBounds.lean)通过求导验证对数和反正切增量的误差界。[耗时估计](FieldModel/PassageBounds.lean)分段相加，以精确有理数完成比较。这给出了连续方程的独立验证，未假定书稿数值积分的步长或算法。
