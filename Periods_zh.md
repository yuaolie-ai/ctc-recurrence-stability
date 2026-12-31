# 闭合类时曲线上精确量子回归的结构不稳定性
## 第二节、图 1 与 Gavassino 对称性论证的 Lean 复核

论文作者 Aolie Yu　·　[中文稿](Yu_CTC_Physical_Review_zh.pdf)　·　[English](Yu_CTC_Physical_Review_en.pdf)　·　[复现说明](README.md)

**结论。** 事件回返、整个流恢复恒等、全部量子态恢复初始射线可以发生在不同的时刻。若一圈对应整周对称变换，且完整动力学实现了这种对称性，Lean 推出单圈全态回归。图 1 的候选演化在整周时已经不满足这一推论的必要结果，因而和 Gavassino 的结论相容。

### 1　图 1 在每个刻度上检验什么

轴上固有时间等于流参数，取 $S=I$。两能级哈密顿量 $H=\operatorname{diag}(0,2/3)$ 生成 $G(t)=\operatorname{diag}(1,e^{-2it/3})$。对 $|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt2$，有

$$
|\langle -|G(t)|+\rangle|^2
=\tfrac14|1-e^{-2it/3}|^2=\sin^2(t/3).
$$

| 时钟读数 | 轴上事件回返 | 整个流恢复恒等 | 全态回归 | 暗端口概率 |
|---|---|---|---|---|
| $0$ | 是 | 是 | 是 | $0$ |
| $\pi$ | 是 | 否 | 否 | $3/4$ |
| $2\pi$ | 是 | 是 | 否 | $3/4$ |
| $3\pi$ | 是 | 否 | 是 | $0$ |
| $6\pi$ | 是 | 是 | 是 | $0$ |

[`dynamics`](lean/PeriodLevels.lean#L57) 从向量导数验证生成元、群律及强连续性。[`transmission`](lean/PeriodLevels.lean#L95) 给出概率通式。[`rows`](lean/PeriodFigure.lean#L20) 对所有实数时刻成立，[`marks`](lean/PeriodFigure.lean#L44) 对每个整数 $n$ 判断 $n\pi$ 处的三种标记。[`first_two`](lean/PeriodFigure.lean#L73) 计算前两个正刻度的概率，[`mismatch`](lean/PeriodLevels.lean#L118) 证明第一圈后输入态连自身射线也未返回。[`complete`](lean/PeriodFigure.lean#L85) 与 [`common_least`](lean/PeriodFigure.lean#L66) 将三项最小正周期和首次共同回归时刻 $6\pi$ 连接到具体模型。表中零值由通式直接读出。较晚的回归不会改变第一圈读数。

将能隙改为 $1$，同一背景下 $G(2\pi)=I$，$G(\pi)=\operatorname{diag}(1,-1)$。此时 $|+\rangle$ 恰好变为正交的 $|-\rangle$。[`half_turn_model`](lean/PeriodSynthesis.lean#L72) 给出了满足旋转协变、整周单值和读数对应的具体观测族。此例将“轨道先闭合”与“未实现整周对称性”两个问题区分开来。[`gap_scan`](lean/PeriodStability.lean#L80) 还证明对任意实能隙 $E$，第一圈回归当且仅当 $E\in2\mathbb Z$，整周回归当且仅当 $E\in\mathbb Z$。

### 2　一般的三个周期

设 $\Phi_\ell$ 是给定的周期 Killing 流，$L$ 是事件 $x$ 的最小正回返参数，$P_\Phi$ 是流的最小正周期，$N=\sqrt{-g_x(\xi,\xi)}$。由类时条件和一个全局正周期，[`periods`](lean/PeriodFlow.lean#L58) 推出

$$
\{\ell:\Phi_\ell x=x\}=L\mathbb Z,\qquad
\{\ell:\Phi_\ell=\mathrm{id}\}=P_\Phi\mathbb Z,\qquad
P_\Phi=mL,\quad T=NL,\quad NP_\Phi=mT,\quad m\in\mathbb N_{>0}.
$$

前两个周期使用流参数，$T$ 由随船时钟积分得到。[`rescale_global`](lean/PeriodFlow.lean#L75) 与[原有时钟重标度证明](lean/OrbitInputs.lean) 配合使用。[`cartesian`](lean/PeriodRotation.lean#L29)、[`interval`](lean/PeriodRotation.lean#L33)、[`proper_axis`](lean/PeriodRotation.lean#L83)、[`distinct_push`](lean/PeriodRotation.lean#L96) 和 [`translation_clock`](lean/PeriodRotation.lean#L103) 核对平直商上的生成元、类时范围、轴上时钟及两种横向输运。一般的局部 Killing 条件到等距输运见[几何验证记录](Geometry_zh.md)。

在非零复 Hilbert 空间上，[`quantum_cases`](lean/PeriodGroups.lean#L89) 证明强连续自治酉群的全态回归时刻只可能组成 $\{0\}$、$\mathbb R$ 或 $T_{\rm q}\mathbb Z$。仅第三种有最小正周期。取恒等端点识别，[`one_circuit`](lean/PeriodGroups.lean#L114) 给出 $G(T)$ 为标量当且仅当 $T=nT_{\rm q}$，$n$ 为正整数。若给定一般的酉识别 $S$，[`fixed_seam`](lean/PeriodGroups.lean#L122) 给出 $G(T)=e^{i\alpha}S^{-1}$。[`fixed_group`](lean/PeriodBridge.lean#L17) 证明左乘固定的 $S$ 后仍满足全时间群律当且仅当 $S=I$。仪器标架和校准规则见 [OrbitSeam](lean/OrbitSeam.lean) 和 [OrbitReadout](lean/OrbitReadout.lean)。

**附加的整除判据。** 在同一标架下，[`descent`](lean/PeriodRepresentation.lean#L40) 证明覆盖线上的群能在射线上实现周期 $P_\Phi$ 的圆群作用，当且仅当 $G(NP_\Phi)$ 为标量。该命题验证射影乘法律，强连续性由实参数拉回提供，不要求选取的代表跨越切口连续。若 $T_{\rm q}$ 存在，[`orbits`](lean/PeriodRepresentation.lean#L71) 与 [`periods_and_spectrum`](lean/PeriodBridge.lean#L42) 将条件联立，得到

$$
mT=nT_{\rm q},\qquad G(T)\ \text{为标量}\quad\Longleftrightarrow\quad m\mid n .
$$

当 $m=1$ 时必有单圈回归，$T_{\rm q}$ 可以更短。图 1 中 $m=2$，而 $2T/T_{\rm q}=2/3$ 连整数都不是。[`excluded`](lean/PeriodRepresentation.lean#L82) 排除了该候选群对这一周期群的射影实现。抽象的射影实现判据本身没有指定自然界实际采用的旋转表示。

### 3　与 Gavassino 的推导逐步对应

参照 L. Gavassino 的 [Life on a closed timelike curve，附录 B，式 (B1)–(B3) 与脚注 6](https://arxiv.org/pdf/2405.18640#page=8)。以下重构其中的数学推论。在同一相干扇区中取有界观测族和两个强连续酉群，轴对称轨道的一周对应 $2\pi$，记 $k=2\pi/T$。

**第一步，从协变性到对易关系。** 给定 $V(b)^\dagger O_i(\varphi)V(b)=O_i(\varphi+b)$，[`expectation`](lean/PeriodCovariance.lean#L31) 得到期望值等式。整周单值性 $O_i(2\pi)=O_i(0)$ 与协变性一起，经 [`commutes_at_turn`](lean/PeriodCommutant.lean#L35) 推出 $V(2\pi)$ 与所有 $O_i(0)$ 对易。

**第二步，从对易关系到公共相位。** 若与这些观测量对易的酉算符在该扇区只可能是标量，[`sector_turn`](lean/PeriodCommutant.lean#L41) 给出 $V(2\pi)=e^{i\beta}I$。另一组充分条件是观测期望值能区分纯态射线。[`separated_sector`](lean/PeriodCommutant.lean#L24) 证明这足以推出前一个条件。[`test_separates`](lean/PeriodProbes.lean#L32) 和 [`test_covariant`](lean/PeriodProbes.lean#L39) 显式构造了随角度变化的秩一检验。真实局域观测族能否做到这一点需要另证。

**第三步，识别物理演化。** 对每个单位输入 $x$、每个时刻 $t$ 和每个检验 $i$，要求

$$
\langle G(t)x,O_i(0)G(t)x\rangle=\langle x,O_i(kt)x\rangle .
$$

这是对完整物理系统的读数假设。[`heisenberg`](lean/PeriodCommutant.lean#L65) 用复极化从单位向量对角元得到算符相等。[`sector_calibrated`](lean/PeriodCommutant.lean#L72) 或 [`statistics`](lean/PeriodCovariance.lean#L46) 推出两种演化对所有秩一检验给出相同概率。若只读恒等算符，[`missing_separation`](lean/PeriodSynthesis.lean#L82) 给出失效实例。

**第四步，确定时变相位。** 线性性和酉性使两种演化在每个时刻至多相差一个与输入无关的相位。[`lift`](lean/PeriodCovariance.lean#L54) 与 [`phase`](lean/PeriodCharacter.lean#L54) 用群律和连续性推出它是实参数群的连续特征标 $e^{-ic_0t}$。常数 $c_0$ 决定能量零点。

**第五步，核对生成元与谱。** 取 $V(b)=e^{ibJ_z}$，按 $e^{-ibA}$ 约定其生成元为 $-J_z$。[`equivalence`](lean/PeriodConverse.lean#L48) 与 [`domains`](lean/PeriodGenerator.lean#L67) 证明双向关系和定义域相等

$$
G(t)=e^{-ic_0t}V(kt)\quad\Longleftrightarrow\quad
H=c_0I-kJ_z,\qquad D(H)=D(J_z).
$$

图关系为 $J_zx=y\ \Longleftrightarrow\ Hx=c_0x-ky$。反向使用生成元的唯一性。[`gavassino`](lean/PeriodSynthesis.lean#L31) 与 [`sector_gavassino`](lean/PeriodCommutant.lean#L91) 分别整合上述两组扇区条件，接到原有[谱格点等价式](lean/PaperOneSpectral.lean)，得到

$$
G(T)=e^{-i(Tc_0-\beta)}I,\qquad
\sigma(H)\subseteq\{(Tc_0-\beta+2\pi n)/T:n\in\mathbb Z\}.
$$

[`figure_incompatible`](lean/PeriodSynthesis.lean#L62) 直接证明，在角速度为 $1$ 的图例中，具有完备分辨能力和整周单值性的协变观测族无法再满足图 1 候选演化的实际读数假设。

### 4　与全文结构不稳定性结论的连接

[`universal`](lean/PeriodStability.lean#L45) 验证，若每个参数上的完整系统均满足整周对称性与读数对应，则整个族都回归。若固定时刻的算符族强连续、矩阵元沿每条参数直线实解析，且确有一个参数不能全态回归，[`instability_branch`](lean/PeriodStability.lean#L51) 推出满足上述整周对应的参数集的闭包内点为空，并给出一个固定纯态，它在开稠密参数集上失去回归。在有限维参数空间及相应 Haar 测度条件下，[`null_branch`](lean/PeriodStability.lean#L70) 给出相容参数集为零测集。物理允许哪些扰动仍需独立说明，环境参数空间中的稠密性不能保证受限的对称路径上也存在失效点。

### 5　验证边界与复现

- 以 Lean 4.19.0 编译新增 15 个模块，109 条具名定理逐条输出公理依赖，警告按错误处理。此前 322 个模块沿用已编译产物并核对源文件。统一重放 337 个项目模块，从仅有外部依赖的环境开始。内核通过 5,241 个去重安全声明，其中定理条目 4,106 个，含自动生成的引理。排除 1,433 个 unsafe 或 partial 条目，合并 5 个同名同型条目。传递公理仅有 propext、Classical.choice、Quot.sound。没有 sorryAx。统计包含共享基础模块，不能换算成整篇论文的形式化百分比。
- 本轮重点是第 II A–F 节的新推导、图 1 数值和对称性条件。本版调整了章节次序，详见[32 组辅助推导索引](Verification_32_zh.md)。复核脚本另行比对两份 TeX 的图 1 刻度数组。自然语言、文献阐释、图形渲染以及物理文本与形式命题间的对应仍需人工复核。
- 形式化使用已有流与局部坐标接口。给定几何、端点输运、完整演化及观测条件。没有从一般时空推出周期 Killing 流，没有从孤立性推出读数对应，也没有建立任意曲时空的相互作用量子场论。结果不排除所有闭合类时曲线。
- [109 条定理与行号](PeriodIndex.csv)　·　[公理依赖](lean/PeriodAudit.txt)　·　[内核日志](lean/PeriodReplay.txt)　·　[复核脚本](check_periods.py)。解压后从当前目录运行 python check_periods.py。按 [README](README.md) 中的步骤可重编新模块或重放整个项目。
