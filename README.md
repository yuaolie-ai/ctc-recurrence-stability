# Structural instability of exact quantum recurrence on a closed timelike curve

闭合类时曲线上精确量子回归的结构不稳定性

**Aolie Yu** · Preprint 1.0.0 · 31 December 2026 · [Zenodo](https://doi.org/10.5281/zenodo.25835198) · [BibTeX](paper.bib) · [GitHub](https://github.com/yuaolie-ai/ctc-recurrence-stability)

[English PDF](Yu_CTC_Physical_Review_en.pdf) · [中文 PDF](Yu_CTC_Physical_Review_zh.pdf) · [English LaTeX](Yu_CTC_Physical_Review_en.tex) · [中文 LaTeX](Yu_CTC_Physical_Review_zh.tex) · [Lean 4](lean/) · [中文验证说明](Periods_zh.md)

How much must an initial state change if it has to return exactly after one circuit of a closed timelike orbit? The orbit fixes the elapsed proper time. In an analytic family of one-circuit unitaries, either all states recur throughout the family or a fixed input fails to recur on an open dense set. For an equal superposition of two orthogonal eigenvectors with distinct eigenphases, the nearest exactly recurrent state lies at trace distance 1/2, however small the phase difference. The paper also determines the cost at finite tolerance. The results concern compatibility with a prescribed orbit and do not exclude closed timelike curves.

闭合类时轨道规定了首次回返的固有时间。在文中给定的连续性与解析性条件下，全态回归要么对整个参数族成立，要么可用一个固定初态在开稠密的参数集上检出回归失效。两条正交本征分支的等权叠加态只要积累了模 2π 非零的相对相位，就与最近的精确回归态相距 1/2（迹距离）。论文还给出允许有限误差时的最小制备代价。

## Authorship and use of AI · 作者贡献与人工智能使用说明

Aolie Yu asked questions and reviewed the manuscript. OpenAI's GPT developed the physical arguments, derived the equations, wrote the mathematical proofs and the Lean formalization, and drafted and revised the English and Chinese manuscripts.

Aolie Yu 的贡献限于在讨论中提出问题和复查文稿。OpenAI 的 GPT 根据讨论内容展开物理分析，推导公式，撰写数学证明和 Lean 形式化代码，并起草和修订中英文稿。

## Materials and scope · 资料与验证范围

The manuscripts use REVTeX 4.2. All figures and references are embedded. The three appendices treat the spectral measure, Dyson expansion and Weyl displacement. The included Lean project has 337 module targets. The audit and replay reports document earlier runs and include shared modules. They do not certify the physical assumptions, the prose, or a line-by-line translation of the paper.

The [earlier preprint on resonant emission](https://doi.org/10.5281/zenodo.25725344) is a separate work cited in the paper.

The manuscripts, figures and explanatory text are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.md). The original Lean code and verification scripts use the [MIT License](LICENSE-MIT). Third-party dependencies retain their own licenses.

| Manuscript | Lean entry point | Topic |
|---|---|---|
| II A–D, Fig. 1, Eq. (6) | [PeriodFigure](lean/PeriodFigure.lean), [PeriodFlow](lean/PeriodFlow.lean) | Clock, rotations and readout |
| II E, Eqs. (7)–(9) | [PeriodRepresentation](lean/PeriodRepresentation.lean), [PeriodBridge](lean/PeriodBridge.lean) | Descent and divisibility |
| II F, Eqs. (10)–(13) | [PeriodCovariance](lean/PeriodCovariance.lean), [PeriodCommutant](lean/PeriodCommutant.lean) | Statistics and sector assumptions |
| II F, Eqs. (14)–(15) | [PeriodCharacter](lean/PeriodCharacter.lean), [PeriodGenerator](lean/PeriodGenerator.lean), [PeriodConverse](lean/PeriodConverse.lean) | Energy offset and common domain |
| II F, II G | [PeriodSynthesis](lean/PeriodSynthesis.lean) | Axial argument and spectral lattice |
| III C, Eq. (20) | [PeriodStability](lean/PeriodStability.lean) | Allowed families |

## Section II and Figure 1 · 既有验证记录

[中文结论和证明路线](Periods_zh.md) · [109 条定理和源码行号](PeriodIndex.csv) · [逐条公理审计](lean/PeriodAudit.txt) · [内核重放](lean/PeriodReplay.txt)

The manuscripts use the latest verification release, which added 15 modules and 109 named theorems. The 337 Lean modules, the replay logs and their hashes are unchanged. The new proofs cover the event, group and proper-time periods, all-state returns, the two-level calculation, both the separating-observable and scalar-commutant versions of the axial argument, equality of generator graphs, and consequences for analytic families. Read Detector.Periods.Figure.complete, Detector.Periods.Bridge.periods_and_spectrum, Detector.Periods.Axial.gavassino, Detector.Periods.Axial.sector_gavassino and Detector.Periods.Stability.instability_branch. The new kernel log covers 337 modules and 5,241 distinct safe declarations. The 322 earlier modules were replayed from cached compiled artifacts. Prior audit reports below refer to their respective versions.

正文结合最近一轮新增的 15 个模块和 109 条具名定理修订，Lean 目录及审计日志保持不变。全部 337 个模块的内核重放通过了 5,241 个去重安全声明。形式化的结论依赖正文跟踪的几何、动力学、扇区和读数前提。后文保留先前各阶段的审计记录。

## Killing flow and endpoint comparison · 几何验证记录

[中文几何推导与物理假设](Geometry_zh.md) · [94 个定理与源文件行号](OrbitIndex.csv) · [公理依赖](lean/OrbitAudit.txt) · [内核重放](lean/OrbitReplay.txt)

The 11 orbit modules extend the earlier 32-display supplement. Start with the declaration Detector.Orbit.Seam.geometry_to_dichotomy in [OrbitBridge.lean](lean/OrbitBridge.lean). The proof derives a least proper period from one positive return, timelikeness and local Killing data. It uses fixed unitary frames and the original bounded-family theorem. The geometric interface uses local charts and their derivatives. A four-dimensional flat cylinder verifies the interface. OrbitRotation distinguishes the period of an orbit from that of the flow. OrbitReadout derives uniqueness up to phase under complete calibration. The construction of a physical quantum bundle, a prescribed spin lift and a global action from an arbitrary local Killing field remain outside the proof.

The eleven additions were compiled with Lean 4.19.0 and warnings as errors. Each of the 94 named theorems has a dependency report. The earlier 311 project modules used cached compiled artifacts. A kernel replay of all 322 modules accepted 5,064 distinct safe declarations, using only the three standard axioms. External imports were loaded separately. Unsafe and partial declarations were excluded. Counts describe the project, including shared infrastructure. The archived 32-display report and earlier audit logs describe prior runs.

## Manuscripts · 双语论文

The English (`en`) and Chinese (`zh`) PDFs have the same theorem, equation and figure numbers. Each UTF-8 LaTeX source includes all four vector figures and all references. Each can be compiled independently with XeLaTeX (repeat until the references settle) or Tectonic. No BibTeX job, external image or shell escape is needed. The Chinese source uses SimSun, Microsoft YaHei and KaiTi when available on Windows, otherwise Fandol from TeX Live. The build used Tectonic with the XeTeX engine. Page breaks can change with the installed fonts.

英文版与中文版采用相同的定理、公式和图号。每个 UTF-8 源文件都可单独编译。四幅图由 TikZ 绘制，参考文献内嵌。请用 XeLaTeX 编译两至三遍，或用 Tectonic 自动处理交叉引用。中文版在 Windows 下使用宋体、微软雅黑和楷体，未检测到宋体时使用 TeX Live 中的 Fandol。字体环境可能影响分页。

```sh
tectonic Yu_CTC_Physical_Review_en.tex
tectonic Yu_CTC_Physical_Review_zh.tex
```

## Reading the formal proofs · 形式化证明索引

The file names in the table are relative to `lean/`. The entries give mathematical statements to compare with the paper. A printed argument can use different intermediate notation. For example, Eq. (2.6) writes the norm of the difference of two unit phases in trigonometric form. Section 3 integrates along affine lines, and the Dyson coefficients in Section 4 are defined recursively. In Section 6 the stronger commutator estimate is for an already chosen rank-one projection with nonzero commutator.

下表各文件均位于 `lean/`。第 2 节把两个单位相位之差的模平方改写为正弦形式。第 3 节沿仿射直线积分。第 4 节采用递归时间有序积分。第 6 节先选取与首个非标量项不对易的秩一投影，然后应用分母为两倍算符范数的加强估计。正文保留直观推导，表内列出对应数学结论的复核入口。

| Paper · 正文 | Lean source · 源文件 | Declarations · 主要声明 |
|---|---|---|
| Sec. II A · 时钟与周期 | OrbitFlow.lean, OrbitPeriod.lean, OrbitKilling.lean, OrbitConnection.lean | push_generator, clock, local_global, connection |
| Sec. II B · 几何反例 | OrbitRotation.lean, OrbitCylinder.lean | shorter_orbit, derivative, proper |
| Sec. II C · 端点识别 | OrbitSeam.lean, OrbitReadout.lean | unique, invariant, up_to_phase |
| Sec. II F · 周期群与物理演化 | OrbitSeam.lean, OrbitBridge.lean | projective_return, half_turn, same_geometry, geometry_to_dichotomy |
| Sec. II C, rays · 射线判据 | ScalarCriterion.lean, UnboundedSpectralTheorem.lean | nonscalar_iff, ray_iff_grid |
| Sec. II G, (16)–(17) · 单态和全谱 | VectorLattice.lean, PaperOneSpectral.lean | Resolves.vector_grid, Resolves.full_grid, Resolves.projection_grid, paper_lattice |
| Theorem 1 · 全态回归的二分性 | AnalyticDichotomy.lean, ReturnNull.lean | instability, dichotomy, null_returns |
| Sec. III, smooth example · 光滑反例 | LatSmoothExample.lean | gate_smooth, gate_not_analytic, all_returns |
| V A, (29), (B1) · 自治群及 Dyson 级数 | StoneDichotomy.lean, AffineAnalytic.lean | stone_family, ray_sum, ray_error, analytic_extension |
| (30) · 回归参数集 | LatticeStability.lean | lattice_set_eq, lattice_dichotomy, lattice_null |
| (31)–(34) · 一阶检验与谱方差 | AffineAverage.lean, EnergySelection.lean, GenericDirections.lean, HermitianTestFlow.lean | endpoint_quadratic, energy_selection, directions_open_dense, finite_pencil |
| Sec. VI, paths · 二比特模型 | PauliFlow.lean, LatRotation.lean, LatResidual.lean | orbit, contrast, ham_conjugation, fixed_residual_bound |
| (28) · 固定纯态下界 | CommutatorPrice.lean | higher_order_gap |
| Theorem 2, (23)–(25) · 有限容差下的最小代价 | PhaseTolerance.lean, PhaseToleranceTrace.lean | exact_tolerance, target_residual, matrix_lower, cross_exact |
| (26), (40) · 极限与阈值 | PhaseTolerance.lean, LatTolerance.lean | cost_small_tolerance, cost_small_phase, resolution_iff, resolution_error, resolution_asymptotic |
| Sec. VII, Appendix C, displacement · 位移及配方 | SegalExp.lean, CompleteSquare.lean, FockSource.lean | series, complete_square, relative_field, sector_phase |
| (42)–(43) · 纵向源的相位与格点 | SpinSource.lean, SpinAnalyticEndpoint.lean | spin_autonomous, spin_scalar_iff, spin_lattice, spin_analytic, spin_generic, spin_null |
| Appendix A · 生成元及谱测度 | StoneExistence.lean, UnboundedSpectralTheorem.lean | stone_operator, spectral_operator, spectral_theorem |
| Appendix A · 投影与支撑 | ProjectionLaw.lean, LatPvmSupport.lean | projection_law, pvm_support |
| (A1) · 定义域与谱矩 | LatTruncation.lean, MomentDomain.lean, MomentIntegral.lean, LatFirstMoment.lean | cut_graph, domain_moment, norm_moment, Resolves.first_moment |
| Appendix A · 演化与唯一性 | LatEvolution.lean, SpectralUniqueness.lean | dynamics_rep, spectral_unique |

## Earlier verification · 上轮可读版验证记录

[中文复核报告和逐式索引](Verification_32_zh.md) · [Display index with TeX and Lean line numbers](Reading32.csv) · [Axiom reports](lean/ReadingAudit.txt) · [Kernel replay](lean/ReadingReplay.txt)

The earlier reading supplement added seven modules with 57 named theorems covering the 32 additional displays in the readable edition. Display numbers 01 to 32 refer to the order in the comparison file. For the physical conclusions of Section 7, see `spin_readout` and `vacuum_test`. Display 27 specializes the previous paper's result. Proper time is derived given a timelike integral curve and metric-preserving transport of its tangent. The existence of a periodic Killing orbit, the endpoint identification and the physical interpretation are inputs. The correspondence between the text and the formal statements is a separate review step.

The seven new modules were compiled from source with warnings treated as errors. The other 304 modules were reused from a local build. The Lean kernel replayed 4,759 distinct safe declarations in 311 project modules against an initial environment containing only external imports. The theorem count includes generated lemmas. Compiler-generated unsafe or partial entries were excluded. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The original audit files document prior runs.

## Reproduction · 复现

Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.11+. Start in the extracted folder. First setup normally requires network access for external dependencies. After the Lake build, use `--periods` for the fifteen new modules, `--geometry` for the eleven additions, `--new` to compile the seven additions, `--final` for the entry points, or no option to rebuild all project modules individually. The final command runs a kernel replay.

解压后从含 README 的目录开始。首次配置通常需要联网下载外部依赖。构建完后，`--periods` 复编本轮 15 个模块，`--geometry` 复编此前 11 个模块，`--new` 复编上轮七个模块，`--final` 检查主要入口，不加参数则按清单逐个复编全部项目模块。最后一行执行内核重放。原工程的旧审计记录保留，最新记录为 PeriodAudit.txt 与 PeriodReplay.txt。

```sh
python check_periods.py
python check_geometry.py
python check_readings.py
cd lean
python recheck.py --hash-only
lake update
lake exe cache get
lake build
lake env python recheck.py --periods
lake env python recheck.py --geometry
lake env python recheck.py --new
lake env lean -s131072 -DwarningAsError=true --run checks/KernelReplay.lean modules.txt
```

Manuscripts, figures and explanatory text · 论文、插图和说明　CC BY 4.0  
Original Lean code and verification scripts · 原创 Lean 代码与复核脚本　MIT  
Third-party dependencies retain their own licences · 外部依赖遵循各自许可
