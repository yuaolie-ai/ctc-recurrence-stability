# 闭合类时轨道的几何与量子端点比较

Aolie Yu 论文的 Lean 增补验证　·　对应第 2 节、可读版第 03 组及第 3–4 节的动力学入口

**验证结论。** 给定足够光滑的完整流、非退化对称度规和 Killing 方程，流的保度规性质及生成向量的输运都可以证明。给定一个类时点和一次正参数回返，还能证明最小正周期存在。若同时给定量子态所在的物理纤维和两端标架，端点比较算符也可以构造。物理系统怎样实现这些标架，以及完整演化是否实现周期群的射影表示，仍需要物理依据。

本报告补充上一轮的 [32 组公式索引](Verification_32_zh.md)。旧索引描述当时的证明范围。本报告记录几何验证时的推导。随包的修订稿已把反例写入第 2 节，保留原有的 Lean 证明和历史审计日志。下面的链接指向本轮代码。

## 1　从局部 Killing 方程到有限流

记 $\Phi_t$ 为流，$x$ 为起点，$g$ 为度规。$t$ 是流参数，论文中写为 $\ell$。采用 $(-,+,+,+)$ 号差和正向的固有时间。

在每个事件取以该点为原点的局部坐标 $c_x$，局部逆记作 $p_x$。只用到坐标图在相关点附近的值。Lean 将推前和生成向量定义为实际的 Fréchet 导数与一元导数。

$$
P_t(x)=D_0(c_{\Phi_t x}\circ\Phi_t\circ p_x),\qquad
\xi_x=\left.\frac{d}{ds}c_x(\Phi_s x)\right|_{s=0}.
$$

由流的复合律、局部逆和链式法则，得到

$$
P_{t+s}(x)=P_t(\Phi_s x)P_s(x),\qquad
P_{-t}(\Phi_t x)P_t(x)=I,\qquad P_t(x)\xi_x=\xi_{\Phi_t x}.
$$

最后一个等式来自对 $\Phi_t(\Phi_s x)=\Phi_s(\Phi_t x)$ 在 $s=0$ 求导。它与度规无关。见 [`push_add`](lean/OrbitFlow.lean#L49)、[`push_inverse`](lean/OrbitFlow.lean#L61)、[`tangent`](lean/OrbitFlow.lean#L66) 和 [`push_generator`](lean/OrbitFlow.lean#L74)。

**度规的三个导数项。** 在固定坐标中写 $A(t,z)=c_x(\Phi_t(p_x z))$，$X(z)=\partial_t A(0,z)$，$b$ 是这个坐标中的度规。对 $P_t$ 使用随点移动的坐标，对 $A$ 使用固定坐标。[`express`](lean/OrbitKilling.lean#L52) 用坐标过渡的雅可比将两种表达相连。[`variational`](lean/OrbitLocal.lean#L35) 使用二阶导数对称性，得到 $\partial_t D_z A(0,0)v=D X(0)v$。于是

$$
\left.\frac{d}{dt}\right|_0 g_{\Phi_t x}(P_t v,P_t w)
=(D b)_0[X(0)](v,w)
+b_0(DX(0)v,w)+b_0(v,DX(0)w).
$$

这正是局部坐标下的 $\mathcal L_\xi g$。三项分别来自度规本身和它的两个向量参数。见 [`three_terms`](lean/OrbitLocal.lean#L56) 和 [`lie_formula`](lean/OrbitKilling.lean#L88)。这里用到了局部二阶光滑性、度规可微性和过渡映射可微性。

**为何协变写法等价。** 在有限维、对称、非退化的条件下，度规给出的降指标映射可逆。记 $D$ 为度规在坐标原点的一阶导数，则

$$
2g(\Gamma(u,v),w)=D_u g(v,w)+D_v g(u,w)-D_w g(u,v).
$$

[`raise_index`](lean/OrbitConnection.lean#L18)、[`metric_jet`](lean/OrbitConnection.lean#L37)、[`coefficients`](lean/OrbitConnection.lean#L58) 和 [`connection`](lean/OrbitConnection.lean#L87) 构造并证明满足对称性与度规相容性的逐点系数唯一。代入上式，三个导数项之和等于
$g(\nabla_v \xi,w)+g(v,\nabla_w \xi)$。
[`covariant_iff`](lean/OrbitBridge.lean#L30) 由此证明协变 Killing 方程等价于每个基点零时刻的拉回导数为零。此处没有预先假定有限时间的保度规性。

**从零时刻到任意时刻。** 固定 $x,v,w$，令 $f(t)=g_{\Phi_t x}(P_t v,P_t w)$。复合律使 $f'(t)$ 等于从 $\Phi_t x$ 出发、以 $P_t v,P_t w$ 为初始向量的同一导数在零时刻的值。故 $f'(t)=0$，从而 $f(t)=f(0)$。反过来，有限流保度规也给出导数为零。见 [`propagated`](lean/OrbitFlow.lean#L95)、[`isometry`](lean/OrbitFlow.lean#L107) 和 [`local_global`](lean/OrbitKilling.lean#L102)。这是 Killing 流诱导的推前，不能据此把推前等同于沿曲线的平行输运或无旋陀螺输运。

## 2　为什么一圈是确定的正时间

从 [`constant_norm`](lean/OrbitFlow.lean#L120) 和 [`paper_line`](lean/OrbitBridge.lean#L44) 得到

$$
g_{\Phi_t x}(\xi,\xi)=g_x(\xi,\xi),\qquad
d\tau^2=-g_x(\xi,\xi)\,dt^2 .
$$

只需在起点有 $g_x(\xi,\xi)<0$。这保证 $\xi_x\ne 0$，所以轨道在零时刻的穿孔邻域内不能回到 $x$。若已有一次正回返 $p$，全部正回返就有一个正下界 $\delta$。在 $T_1$ 空间中，单点是闭集，连续轨道的回返集与 $[\delta,p]$ 的交非空且紧，故有最小元素 $L$。再对任意回返参数用整数商与余数分解，得到

$$
\Phi_s x=x\quad\Longleftrightarrow\quad s=nL,\quad n\in\mathbb Z .
$$

见 [`positive_gap`](lean/OrbitPeriod.lean#L18)、[`least_return`](lean/OrbitPeriod.lean#L30) 和 [`all_periods`](lean/OrbitPeriod.lean#L51)。若流在某个正参数处对所有事件等于恒等，[`global_to_orbit`](lean/OrbitSeam.lean#L37) 就提供一次正回返。并不要求这个参数是所选轨道的最小周期。

令 $N=\sqrt{-g_x(\xi,\xi)}$。[`clock`](lean/OrbitPeriod.lean#L88)、[`proper_period`](lean/OrbitPeriod.lean#L70) 和 [`unit_tangent`](lean/OrbitPeriod.lean#L99) 证明

$$
T=\int_0^L\sqrt{-g_{\Phi_t x}(\xi,\xi)}\,dt=LN>0,\qquad
g\left(\frac{dx}{d\tau},\frac{dx}{d\tau}\right)=-1 .
$$

$T$ 也是按固有时间重新参数化后的最小正回返时间。正比例重标流参数使 $L\mapsto L/a$、$\xi\mapsto a\xi$，$T$ 保持不变。见 [`rescaled_period`](lean/OrbitInputs.lean#L39)。在真实时钟上读出该固有时间采用了理想时钟的物理约定。

## 3　用具体时空检验假设

**四维紧时间商。** 在 $(\mathbb R/L\mathbb Z)\times\mathbb R^3$ 上令时间平移，空间坐标不变。时间分量采用 Lean 的 AddCircle。局部代表元选在 $[-L/2,L/2)$，在原点邻域内与实数参数一致。[`lift_local`](lean/OrbitCylinder.lean#L20)、[`regular`](lean/OrbitCylinder.lean#L134)、[`pde`](lean/OrbitCylinder.lean#L164)、[`proper`](lean/OrbitCylinder.lean#L126) 和 [`same_geometry`](lean/OrbitBridge.lean#L147) 验证了这个模型的局部坐标、Killing 方程、最小周期和 $T=L$。一般推导可以应用到这个具体模型。

**两种周期的差别。** 另取同类平直时空，令时间周期为 $\pi$，并把两个空间坐标写成 $z\in\mathbb C$。考虑

$$
\Phi_s([t],z,r)=([t+s],e^{is}z,r).
$$

在轴上 $z=0$，轨道在 $s=\pi$ 时第一次回到原点，速度的度规平方为 $-1$。此时推前把一个横向单位向量变成它的负向量。到 $s=2\pi$ 时，整个流和推前均为恒等。见 [`shorter_orbit`](lean/OrbitRotation.lean#L112)。一般的 [`isotropy`](lean/OrbitSeam.lean#L16) 证明单点回返时推前保持度规、固定切向量并保持其正交补。[`full_period`](lean/OrbitSeam.lean#L29) 则从整个流回到恒等推出推前为恒等。

这一区别影响射影表示论证。若只有较长群周期上的射影表示，较短的轨道周期可能对应稳定子中的非平凡群元素。在任意只对一个轨道闭合的情形，都应核实所选周期在实际量子作用中的含义。

**两个独立性检验。** [`noncompact`](lean/OrbitInputs.lean#L85) 证明普通四维 Minkowski 时间平移是类时 Killing 流且没有正回返。[`spatial_circle`](lean/OrbitInputs.lean#L114) 证明二维平直空间圆柱上沿紧空间方向的平移有正周期，生成元却是类空的。周期性与类时性分别需要依据。

## 4　如何从相同事件得到可比较的量子读数

给定时空上的量子态纤维族 $\mathcal B_x$ 和事件相等的证明 $\Phi_L x=x$，[`same_loop`](lean/OrbitSeam.lean#L50) 和 [`fibre_law`](lean/OrbitBridge.lean#L90) 给出同一纤维按等式的识别。这个操作没有计算任何沿途的动力学历程。设 $A,B$ 把初、末两套坐标分别映到同一物理纤维。两端坐标可以属于不同的 Hilbert 空间。若这些映射已经给定且酉，则

$$
A S=B,\qquad S=A^{-1}B,\qquad U=S F_p(T,0).
$$

[`unique`](lean/OrbitSeam.lean#L61) 证明精确矢量坐标下的唯一性。[`ray`](lean/OrbitSeam.lean#L71) 和 [`observable`](lean/OrbitBridge.lean#L97) 验证这样比较的态和仪器读数与共同物理纤维中的读数一致。若两端分别换基 $R,Q$，同时更新演化坐标，得到

$$
A'=AR,\quad B'=BQ,\quad F'=Q^{-1}FR,\qquad U'=R^{-1}UR .
$$

[`frame_change`](lean/OrbitSeam.lean#L77) 与 [`invariant`](lean/OrbitSeam.lean#L86) 证明全态回归不随这种换基改变。若已知所有单位输入和所有秩一投影的测量概率相同，则两种酉识别只相差模为一的公共相位。这需要足够完备的联合校准数据。[`up_to_phase`](lean/OrbitReadout.lean#L15)、[`scalar_independent`](lean/OrbitReadout.lean#L40) 和 [`density_independent`](lean/OrbitReadout.lean#L51) 证明全态回归和任意密度算符的对易判据均与该相位无关。结论限于可以进行这些测试的相干扇区。

若物理比较规则未指定，那么任意酉算符都可以通过选择末端标架写成 $A^{-1}B$，见 [`any_comparison`](lean/OrbitSeam.lean#L98)。若保持演化矩阵不变却更换物理比较规则，结果可以不同，见 [`distinct_gluings`](lean/OrbitReadout.lean#L63)。特别地，允许每个参数独立取 $S_p=F_p^{-1}$ 可使所有过程自动通过测试，见 [`recalibrate`](lean/OrbitSeam.lean#L105)。因此论文固定 $S$ 或保证其物理等价类固定，这一点需要实验设定支持。

## 5　同一几何与不同的量子演化

**能推出精确回归的条件。** [`projective_identity`](lean/OrbitSeam.lean#L129) 从射影乘法律推出群单位元只作用为公共相位。[`projective_return`](lean/OrbitSeam.lean#L135) 要求比较后的演化代表周期群 $\mathbb R/T\mathbb Z$ 的相应元素。更直接地，[`half_turn`](lean/OrbitBridge.lean#L68) 从自治群乘法律和半圈处与该周期群射影作用的一致性，推出整圈为标量。[`phase_modulus`](lean/OrbitBridge.lean#L83) 在存在单位向量时证明相位模为一。半圈定理适用于已在同一空间中满足群律的演化。带任意末端识别的算符族 $S G(t)$ 一般没有这一群律。

**几何不能单独推出的条件。** [`same_geometry`](lean/OrbitBridge.lean#L147) 在同一四维平直时间商、同一 $T$ 且同一恒等识别下，同时验证两套自治酉群。一套由零哈密顿量生成，整圈算符为恒等。另一套使用论文已有的双量子比特模型 $H=(\pi/T)(Z\otimes I+X\otimes X)$，整圈为标量将要求 $\sqrt{2}$ 是自然数，故不成立。两个模型都是覆盖线上可比较的候选动力学。此例没有把第二套模型假定为已经全局自洽的商空间量子理论。

**接回主定理。** [`geometry_to_dichotomy`](lean/OrbitBridge.lean#L107) 从局部协变 Killing 条件、类时性、一次正回返和光滑性推出时钟周期，并把固定标架给出的比较算符送入原工程的 bounded_family。对明确给定的自由自治群与连续实线性有界自伴扰动族，得到全参数回归或回归集闭且内点为空的二择一，并在后一情形给出一个固定纯态，其不回归参数构成开稠密集。这个推论不把任意无界相互作用当作有界扰动。原文其他无界模型仍按各自假设处理。

## 6　尚须独立给定的内容

| 前提 | 这次验证后仍需提供的依据 |
|---|---|
| 时空与流 | 给定完整实参数流、局部坐标及相应正则性。整体时空中是否存在这样的流、是否存在类时点和正回返，取决于所选模型。 |
| 度规与世界线 | 一般等价定理对有限维对称非退化形式成立。洛伦兹号差、时间定向、真实实验能否沿轨道实施，以及理想时钟的适用性属于物理设定。 |
| 量子纤维与标架 | 仪器、场、共同相干扇区、标架运输方案、量子表示或自旋提升和校准数据要另行给定。没有从切丛推导出唯一的量子丛、联络或自旋结构。 |
| 动力学 | 需要候选自治演化或相应的算符假设。全态回归强于某个初态的自洽。要求任意可制备态都回归是一项额外要求。 |
| 周期群的实现 | 需要确认完整演化与相应群元素的表示一致，并核对轨道周期和群周期。单凭孤立性与酉性不能推出这种一致性。 |
| 扰动与初态 | 物理允许哪些参数变化、哪些联合制备和测量可实现、比较规则是否固定，需要独立说明。 |

形式化使用局部坐标与导数的接口。没有把任意时空的抽象流形库对象自动转换成这个接口，没有从任意局部 Killing 场证明全局完备性，没有构造一般曲时空的相互作用场论，也没有证明所有 CTC 都应满足这里的假设。逐点连接系数的存在唯一性没有延伸为一般自旋联络或平行输运的全局存在定理。以上限制不影响已经形式化的条件命题。

## 7　复核

本轮以 Lean 4.19.0 编译 11 个新增模块，警告按错误处理，逐条检查 94 条具名定理的公理依赖。原有 311 个模块使用本地编译产物，未逐个从源文件重编。对全部 322 个项目模块，以仅含外部依赖的环境开始重放，内核通过 5,064 个去重的安全声明，其中 3,957 个定理条目含自动生成的引理。排除 1,345 个 unsafe 或 partial 条目，合并 5 个同名同型条目。全部传递公理只有 propext、Classical.choice 和 Quot.sound。没有 sorryAx。项目统计包含公共模块，不能换算为论文全文的形式化覆盖率。论文与形式化命题之间的对应关系仍需人工复核。

[具名定理及行号](OrbitIndex.csv)　·　[逐条公理报告](lean/OrbitAudit.txt)　·　[内核重放日志](lean/OrbitReplay.txt)　·　[复现步骤](README.md)
