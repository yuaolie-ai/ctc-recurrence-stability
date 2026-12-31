# 《闭合类时曲线上精确量子回归的结构不稳定性》补充验证

作者 Aolie Yu　·　Lean 4.19.0　·　中文与英文可读版

> 本文件保留可读版新增 32 组公式的历史核验范围，节号已对齐新稿。第 03 组后续的证明及物理假设见 [几何验证报告](Geometry_zh.md)。新稿图 1 和新增的排印公式不计入这里的 32 组。

## 复核结果

在该阶段逐行比对当时的两版的中英文 LaTeX 后，两版各有 63 组原有独立公式、32 组新增独立公式。**本次 32 组均有通过 Lean 检查的对应命题**。下表沿用当时的出现次序编号，节号和行号按现稿更新，与论文的式号分开。32 组公式在新稿中未单独编号。

七个新增模块共 57 条具名定理，包括连接引理和进一步推论。所有新文件在将警告当作错误的设置下独立编译，并逐条执行了 `#print axioms`。原有 304 个项目模块沿用了本地编译产物，原始源文件随包逐字保留。复核时在只加载外部依赖的初始环境中，把全部 311 个项目模块交给 Lean 内核重放。内核通过了 **4,759 个去重的安全声明**，其中含 3,717 个定理条目，计入自动生成的引理。工程总数包含公用模块，不能用作全文覆盖率。

传递公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。未检测到 `sorryAx` 或新增公理。重放范围排除外部依赖以及编译器的 unsafe、partial 条目，统计细节见下方原始日志。原有 304 个模块本轮没有从源文件逐一重新编译。

## 物理上最值得核对的三处

1. **第 4 节的符号与共振。** 内积对第二个变量线性，末态一侧的相位取复共轭。整圈条件下，非零格点频差的积分为零，恰好零频时积分为 T。二阶 Dyson 积分保留时间次序，证明仅将固定时刻的有界线性映射移入内层向量积分。
2. **第 6 节的两个距离。** 距离的三角不等式和酉不变性把单圈残差与制备代价联系起来。严格回归时，亮端口测量独立给出二分之一的下界。允许正交补有任意维数。实数下确界的推论明确要求可行集非空，论文中空集的正无穷约定不属于这个实数定理。
3. **第 7 节的具体模型。** `spin_readout` 把有限容差公式代入实际的纵向自旋与场酉演化，允许任意共同归一化场态。令该场态为真空，`vacuum_test` 对同一固定输入证明残差为零当且仅当全态回归。只要残差非零，最近精确回归态的代价就是 1/2。给定正容差后，原制备可行当且仅当残差不大于容差。此结论针对该模型及相应制备。

## 形式化的边界

- 第 3 组从类时积分曲线、保度规的推前及切向量随流输运等前提推出线元与固有周期。没有从任意洛伦兹流形构造全局周期 Killing 流，也没有在此处证明闭合类时曲线存在。比较两端使用的酉识别 S 是物理输入。
- 第 27 组是前作定理 4.2 的直接推论，保留具体共振、空间涂抹及小耦合条件。它给出趋向 1/2 的二阶估计。本文两支严格等权情形则得到精确值，两个命题不能互换。
- 本次核对的单位是独立显示的公式。图形、数值示例的排印与舍入、自然语言、物理解释、文献归属以及每个行内算式没有逐句机器化。公式与 Lean 陈述之间的翻译由逐项对照建立，Lean 检查的是这些陈述及其证明。旧工程的主要入口列在 README。
- 此版本不改变论文、原有 Lean 定义或两条主定理。未向任何外部服务发布。

## 逐式索引

[完整 CSV，含两版 TeX 行号与原式](Reading32.csv)　·　[新定理公理报告](lean/ReadingAudit.txt)　·　[完整内核重放日志](lean/ReadingReplay.txt)　·　[复现步骤](README.md)

| 序号 | 节 | 新增公式 | Lean 入口 | 核验范围 |
|---|---|---|---|---|
| 01 | I | 双臂输入与末态 | [arms](lean/ReadingPaths.lean#L32) | 在正交归一的双臂上，按各自本征相位传播，验证亮、暗端口正交及归一化。 |
| 02 | I | 暗端口概率 | [dark](lean/ReadingPaths.lean#L50) | 振幅取模平方，得到弦长平方的四分之一和半角正弦平方。 |
| 03 | II A | 轨道切向量与固有时 | [orbit_speed](lean/ReadingBridge.lean#L16)、[proper_time](lean/ReadingModels.lean#L18) | 把切向量由流推前且度规保持作为几何输入，导出沿轨道的度规收缩不变、线元与正的固有周期。未形式化一般时空上的 Killing 流存在性。 |
| 04 | II C | 局部读数与联合相位 | [bell_test](lean/ReadingModels.lean#L47) | 用两比特的复振幅求和写出两侧偏迹和 X⊗X 的期望，逐项验证正负号。 |
| 05 | II G | 相对相位与能差格点 | [relative_grid](lean/ReadingPaths.lean#L66) | 取 T>0，整数格点容许正、负及零能差。 |
| 06 | II G | 有限谱叠加的误差 | [finite_error](lean/ReadingPaths.lean#L77)、[spectral_error](lean/ReadingSpectrum.lean#L101) | 先对有限正交族展开平方范数，再证明任意谱测度下的积分版本。 |
| 07 | III A | 两个可独立调节的相位 | [two_knobs](lean/ReadingBridge.lean#L37) | 显式构造两个复数分支上的酉算符，证明本征作用及暗端口响应。 |
| 08 | III B | 沿初态和正交补分解 | [channel](lean/ReadingPaths.lean#L97) | 验证秩一投影分解和余项正交性，适用于任意输出向量。 |
| 09 | III B | 仿射直线与 Tonelli 积分 | [slice_volume](lean/ReadingDynamics.lean#L19)、[tonelli_display](lean/ReadingDynamics.lean#L31) | 用非负扩展实数积分处理可能的无穷体积。对有限维参数空间上的 Haar 测度证明截面体积缩放和交换积分。 |
| 10 | B | 相互作用绘景的求导 | [graph_derivative](lean/ReadingConsequences.lean#L21)、[interaction_derivative](lean/ReadingDynamics.lean#L67)、[cancel_terms](lean/ReadingDynamics.lean#L80) | 在共同图定义域上写出两个生成元项。利用旧工程的强导数定理把抵消后的结果延拓到所有向量。 |
| 11 | B | Dyson 展开的前两项 | [first_two](lean/ReadingDynamics.lean#L87) | 直接展开旧工程的 dysonCoeff 递推，先作用较早时刻的算符，使用有界线性映射与向量积分可交换。 |
| 12 | V B | 共轭产生能量差 | [rotating_entry](lean/ReadingPaths.lean#L103) | 输入自由传播的本征相位关系，证明旋转矩阵元的符号。自由本征态随时演化的关系可由原有 Clifford.eigen_time 得到。 |
| 13 | V B | 共振积分的零频分支 | [resonance](lean/ReadingDynamics.lean#L107) | 假设能量差乘以周期为整圈，分开计算非零频率与零频率，不在零点除法。 |
| 14 | V B | 无翻转时的读出 | [readout](lean/ReadingPaths.lean#L116) | 保留四个矩阵元及其符号，对任意有界复线性 K 展开。 |
| 15 | V C | 能隙平方和与方差 | [variance](lean/ReadingDynamics.lean#L129) | 有限非空指标集逐个无序对计数，核对因子 d 及去均值公式。 |
| 16 | VI A | 反对易算符配方 | [square_path](lean/ReadingModels.lean#L60) | 在两个自伴对合满足反对易关系时逐向量展开平方，再消去交叉项。实际 Pauli 对由原有 pauli_pair 提供。 |
| 17 | VI A | 相切路径的二阶差 | [hdiff](lean/ReadingModels.lean#L72)、[bend](lean/ReadingModels.lean#L78) | 对具体二比特哈密顿量证明恒等式和算符范数下的三阶大 O 余项。 |
| 18 | VI B | 固定输入的两支权重 | [probabilities](lean/ReadingModels.lean#L115) | 在 r>0 下对两种符号分别求投影向量的范数平方与期望，联用原有 input_data 和 Clifford 关系。 |
| 19 | VI B | 返回振幅 | [returned](lean/ReadingModels.lean#L134) | 对实际自治酉演化求输入重叠，并验证其与两支相位加权和同为余弦。 |
| 20 | IV A | 残差和制备代价的关系 | [triangle](lean/ReadingTrace.lean#L20)、[reverse_le](lean/ReadingTrace.lean#L41)、[invariant_pure](lean/ReadingTrace.lean#L77)、[detour](lean/ReadingTrace.lean#L90)、[detour_price](lean/ReadingConsequences.lean#L50) | 从迹范数对偶性证明三角不等式、对称性及纯目标情形的酉不变性。实数下确界的下界明确要求可行集非空。 |
| 21 | IV B | 两臂密度矩阵 | [input_block](lean/ReadingTrace.lean#L114)、[outputs](lean/ReadingTrace.lean#L125) | 按顺序核对出发和返回的四个矩阵元，单圈后两个非对角元的相位符号相反。 |
| 22 | IV B | 亮端口给出的严格下界 | [bright](lean/ReadingTrace.lean#L136)、[feasible_disk](lean/ReadingConsequences.lean#L66) | 精确回归时证明非对角元消失、亮端口概率至多一半及迹距离下界。允许正交补中的任意布居。另给出有限容差的相干约束。 |
| 23 | VI C | 容差阈值反解 | [first_window](lean/ReadingModels.lean#L150) | 证明正弦不等式的等价变换，限制在首个单调区间 1≤r≤3/2 和 0≤ε≤1。 |
| 24 | VII B | 两个频率壳的位移与能移 | [two_shells](lean/ReadingModels.lean#L160)、[two_shell_shift](lean/ReadingBridge.lean#L62) | 计算两个位移范数。将实际 Fock 场源的 S_shells 化为两壳的和，保留各壳全部角向自由度。Lean 内部用 0、1 表示前两个壳。 |
| 25 | VII B | 占据数相位相消 | [turns](lean/ReadingModels.lean#L169)、[occupation_phase](lean/ReadingBridge.lean#L77) | 任意自然数占据数的整圈相位严格为一，并与完整场源演化在任意 Fock 向量上的结果相接。 |
| 26 | VIII | 暗端口、残差和精确代价 | [three_readings](lean/ReadingPaths.lean#L125)、[spin_readout](lean/ReadingBridge.lean#L90)、[vacuum_test](lean/ReadingConsequences.lean#L87) | 先在一般希尔伯特空间证明，再代入具体纵向自旋与场的自治演化，给出真空输入的零残差判据、精确代价和有限容差阈值。 |
| 27 | VIII | 上一篇论文的弱耦合极限 | [previous_distance](lean/ReadingTrace.lean#L166) | 直接专门化上一篇的 theorem42_full，包含共振、涂抹尺度等假设。严格区分零耦合与去心邻域中的二阶余项。这一组属于既有结果。 |
| 28 | A 1 | 预解变量的模 | [compressed](lean/ReadingSpectrum.lean#L12) | 直接计算复数模。一般无界算符的谱映射构造见原有 EnergyModel。 |
| 29 | A 1 | 能量投影的 Born 权重 | [weight_reading](lean/ReadingSpectrum.lean#L18) | 对任意 Borel 集和向量验证测度、投影期望与投影范数平方的关系。归一化后是概率。 |
| 30 | A 2 | 谱截断的高能尾项 | [tail](lean/ReadingSpectrum.lean#L24) | 从同一自治酉群的 Resolves 谱表示和表示唯一性导出精确壳层积分，开闭端点均按原式。 |
| 31 | A 2 | 差商极限和可积控制 | [wave_change](lean/ReadingSpectrum.lean#L64)、[quotient](lean/ReadingSpectrum.lean#L74) | 证明相位差商在去心邻域趋于 −iE，误差平方受 4E² 控制。可积性由原有定义域与二阶矩等价提供。 |
| 32 | A 2 | 窄能窗波包 | [spectral_error](lean/ReadingSpectrum.lean#L101)、[packet](lean/ReadingSpectrum.lean#L121)、[packet_exists](lean/ReadingSpectrum.lean#L151) | 使用一般谱积分界证明任意归一化窗内向量的估计，并从谱点和正窗宽构造满足它的单位向量，无须预设本征向量。 |
