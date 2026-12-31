import Wightman
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Local relative Hadamard condition and the F-local commutator

* The reference Wightman distribution is identified here with the
  positive-frequency three-momentum integral at the boundary ε → 0+.
* On |s| + ‖x‖ < T, the nonzero images give a smooth real kernel.
  To prove all orders at once, take the inverse in the Banach algebra
  of continuous functions on a compact ball. The evaluation nodes
  (1/a, u/a) lie in this ball for all nonzero integers a and unit u.
  The remaining weights 1/a² define a bounded linear functional.
* local_state applies the result to compact double cones. f_local is
  an equality of smeared commutators on the finite-particle core.
  local_polynomials also proves an injection preserving multiplication,
  involution and unit for finite Weyl sums with test-function labels.
  We work before imposing the field-equation ideal and before completion.
  No propagation of wave-front sets or simplicity of C*-algebras is used.
* Detector.Boson.Smear.theorem41_with_local_state joins this identification
  with the full angular Fock representation and the cut evolution.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace Detector.Shell

abbrev Diff := ℝ × Space
def cone (T : ℝ) := {p : Diff | |p.1| + ‖p.2‖ < T}
abbrev Box := ↥(Metric.closedBall (0 : Diff) 1)
instance boxCompact : CompactSpace Box :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Diff) 1)
abbrev AlgebraC := C(Box, ℝ)

def lin : Diff →ₗ[ℝ] AlgebraC where
  toFun p := ⟨fun z => z.val.1 * p.1 - inner (𝕜 := ℝ) p.2 z.val.2, by fun_prop⟩
  map_add' p q := by
    ext z
    change z.val.1 * (p.1+q.1) - inner (𝕜 := ℝ) (p.2+q.2) z.val.2 = _ + _
    rw [inner_add_left,mul_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' c p := by
    ext z
    change z.val.1 * (c*p.1) - inner (𝕜 := ℝ) (c • p.2) z.val.2 =
      c * (z.val.1*p.1 - inner (𝕜 := ℝ) p.2 z.val.2)
    rw [real_inner_smul_left]
    ring

def denom (T : ℝ) (p : Diff) : AlgebraC := 1 + T⁻¹ • lin p

theorem denom_pos {T : ℝ} (hT : 0 < T) {p : Diff} (hp : p ∈ cone T) (z : Box) :
    0 < denom T p z := by
  have hz : ‖z.val.1‖ ≤ 1 ∧ ‖z.val.2‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using z.property
  have h : |lin p z| ≤ |p.1| + ‖p.2‖ := by
    apply (abs_sub _ _).trans
    refine add_le_add ?_ ((abs_real_inner_le_norm p.2 z.val.2).trans
      (mul_le_of_le_one_right (norm_nonneg _) hz.2))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hz.1
  change |p.1| + ‖p.2‖ < T at hp
  change 0 < 1 + T⁻¹ * lin p z
  rw [← div_eq_inv_mul]
  have hx : -1 < lin p z / T := by
    rw [lt_div_iff₀ hT]
    linarith [neg_le_abs (lin p z)]
  linarith

def unitDen {T : ℝ} (hT : 0 < T) {p : Diff} (hp : p ∈ cone T) : AlgebraCˣ where
  val := denom T p
  inv := ⟨fun z => (denom T p z)⁻¹, (denom T p).continuous.inv₀
    (fun z => (denom_pos hT hp z).ne')⟩
  val_inv := by
    ext z
    exact mul_inv_cancel₀ (denom_pos hT hp z).ne'
  inv_val := by
    ext z
    exact inv_mul_cancel₀ (denom_pos hT hp z).ne'

def resolvent (T : ℝ) (p : Diff) : AlgebraC := Ring.inverse (denom T p) ^ 2

theorem resolvent_eval {T : ℝ} (hT : 0 < T) {p : Diff} (hp : p ∈ cone T) (z : Box) :
    resolvent T p z = ((denom T p z)⁻¹)^2 := by
  unfold resolvent
  change (Ring.inverse (unitDen hT hp).val ^ 2) z = _
  rw [Ring.inverse_unit]
  rfl

theorem resolvent_smooth {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ ∞ (resolvent T) (cone T) := by
  intro p hp
  have hd : ContDiff ℝ ∞ (denom T) :=
    contDiff_const.add (contDiff_const.smul (LinearMap.toContinuousLinearMap lin).contDiff)
  have hi : ContDiffAt ℝ ∞ Ring.inverse (denom T p) :=
    contDiffAt_ringInverse ℝ (unitDen hT hp)
  exact ((hi.comp p hd.contDiffAt).pow 2).contDiffWithinAt

def nodeVal (a : ℤ) (u : Space) : Diff :=
  if ‖u‖ = 1 then ((a:ℝ)⁻¹, (a:ℝ)⁻¹ • u) else 0

def node (a : ℤ) (u : Space) : Box := by
  refine ⟨nodeVal a u,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  unfold nodeVal
  split
  · next hu =>
    have h : ‖(a:ℝ)⁻¹‖ ≤ 1 := by
      by_cases ha : a = 0
      · simp [ha]
      have hh : 0 < |a| := abs_pos.mpr ha
      have hk : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |a| by omega)
      rw [norm_inv,Real.norm_eq_abs]
      exact inv_le_one_of_one_le₀ hk
    rw [Prod.norm_def,max_le_iff]
    exact ⟨h, by rw [norm_smul,hu,mul_one];exact h⟩
  · simp

theorem node_meas (a : ℤ) : Measurable (node a) := by
  have hv : Measurable (nodeVal a) :=
    Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
      (by fun_prop) measurable_const
  exact hv.subtype_mk

def terms (F : AlgebraC) (a : ℤ) (u : Space) : ℝ :=
  1 / (a:ℝ)^2 * F (node a u)

theorem term_dom (F : AlgebraC) (a : ℤ) (u : Space) :
    ‖terms F a u‖ ≤ (1/(a:ℝ)^2)*‖F‖ := by
  unfold terms
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/(a:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (by positivity)

def rays (F : AlgebraC) (u : Space) := ∑' a : ℤ, terms F a u

theorem rays_sum (F : AlgebraC) (u : Space) : HasSum (fun a => terms F a u) (rays F u) :=
  (Summable.of_norm_bounded _
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_right ‖F‖)
      (fun a => term_dom F a u)).hasSum

def Z2 := ∑' a : ℤ, 1 / (a:ℝ)^2

theorem rays_dom (F : AlgebraC) (u : Space) : ‖rays F u‖ ≤ Z2 * ‖F‖ :=
  (rays_sum F u).norm_le_of_bounded
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).hasSum.mul_right _)
      (fun a => term_dom F a u)

theorem rays_meas (F : AlgebraC) : Measurable (rays F) := by
  apply measurable_of_tendsto_metrizable' (f := fun s : Finset ℤ => fun u =>
    ∑ a ∈ s, terms F a u) atTop
  · intro s
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul
      (F.continuous.measurable.comp (node_meas i)))
  · exact tendsto_pi_nhds.mpr (rays_sum F)

theorem rays_int (F : AlgebraC) : Integrable (rays F) area :=
  (integrable_const (Z2*‖F‖)).mono' (rays_meas F).aestronglyMeasurable
    (Eventually.of_forall (rays_dom F))

def averageLin : AlgebraC →ₗ[ℝ] ℝ where
  toFun F := ∫ u, rays F u ∂area
  map_add' F G := by
    rw [← integral_add (rays_int F) (rays_int G)]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    apply (rays_sum _ _).unique
    apply ((rays_sum F u).add (rays_sum G u)).congr_fun
    intro a
    simp [terms,mul_add]
  map_smul' c F := by
    change _ = c * ∫ u, rays F u ∂area
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    apply (rays_sum _ _).unique
    apply ((rays_sum F u).mul_left c).congr_fun
    intro a
    simp [terms,mul_left_comm]

def average : AlgebraC →L[ℝ] ℝ :=
  averageLin.mkContinuous (area.real Set.univ * Z2) fun F => by
    change ‖∫ u, rays F u ∂area‖ ≤ _
    refine (norm_integral_le_of_norm_le (integrable_const (Z2*‖F‖))
      (Eventually.of_forall (rays_dom F))).trans ?_
    rw [integral_const,smul_eq_mul,mul_assoc]

/-- The real correction to the Minkowski vacuum in difference coordinates. -/
def correction (T : ℝ) (p : Diff) : ℝ := -coeff / T^2 * average (resolvent T p)

theorem correction_smooth {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ ∞ (correction T) (cone T) :=
  contDiffOn_const.mul (average.contDiff.comp_contDiffOn (resolvent_smooth hT))

theorem denom_node (T : ℝ) (p : Diff) (a : ℤ) {u : Space} (hu : ‖u‖ = 1) :
    denom T p (node a u) = 1 + T⁻¹ * ((a:ℝ)⁻¹ * ray u p) := by
  change 1 + T⁻¹ * ((nodeVal a u).1*p.1 - inner (𝕜 := ℝ) p.2 (nodeVal a u).2) = _
  rw [nodeVal,if_pos hu]
  simp only [real_inner_smul_right,ray]
  ring

theorem term_identity {T : ℝ} (hT : 0 < T) {p : Diff} (hp : p ∈ cone T)
    {u : Space} (hu : ‖u‖ = 1) (a : ℤ) :
    other T 0 0 a (ray u p) =
    ((-coeff/T^2 : ℝ):ℂ) * (terms (resolvent T p) a u : ℂ) := by
  by_cases h : a = 0
  · simp [h,terms,other]
  have ha : (a:ℝ) ≠ 0 := by exact_mod_cast h
  have hx : ray u p + (a:ℝ)*T = (a:ℝ)*T * denom T p (node a u) := by
    rw [denom_node _ _ _ hu]
    field_simp
    ring
  rw [other,if_neg h,image,reg,add_zero,hx,terms,resolvent_eval hT hp]
  simp only [Complex.ofReal_zero,zero_add,mul_pow,Complex.I_sq,neg_one_mul,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_inv,
    Complex.ofReal_one,div_eq_mul_inv,mul_inv_rev,inv_neg,inv_pow]
  ring

theorem correction_formula {T : ℝ} (hT : 0 < T) {p : Diff} (hp : p ∈ cone T) :
    (correction T p : ℂ) = ∫ u, tailK T 0 0 (ray u p) ∂area := by
  change ((-coeff / T^2 * ∫ u, rays (resolvent T p) u ∂area : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul,← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [area_support] with u hu
  rw [rays, Complex.ofReal_tsum,← tsum_mul_left,tailK]
  exact tsum_congr fun a => (term_identity hT hp hu a).symm

theorem tail_even (T t : ℝ) : tailK T 0 0 (-t) = tailK T 0 0 t := by
  unfold tailK
  rw [← (Equiv.neg ℤ).tsum_eq (fun a => other T 0 0 a (-t))]
  apply tsum_congr
  intro a
  by_cases h : a = 0
  · simp [h,other]
  simp only [Equiv.neg_apply,other,if_neg h,if_neg (neg_ne_zero.mpr h),image,reg]
  push_cast
  ring

theorem correction_even {T : ℝ} (hT : 0 < T) {p : Diff} (hp : p ∈ cone T) :
    correction T (-p) = correction T p := by
  have hn : -p ∈ cone T := by simpa [cone] using hp
  apply Complex.ofReal_injective
  rw [correction_formula hT hn,correction_formula hT hp]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  have he : ray u (-p) = -ray u p := by simp [ray,inner_neg_left];ring
  dsimp only
  rw [he,tail_even]

theorem coord_smooth : ContDiff ℝ ∞ (fun p : ST × ST => coord p.1 p.2) := by
  let L : ST →ₗ[ℝ] Diff := {
    toFun := fun x => (x 0, spatial x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hc := (LinearMap.toContinuousLinearMap L).contDiff (n := (∞ : WithTop ℕ∞))
  exact (hc.comp contDiff_fst).sub (hc.comp contDiff_snd)

theorem kernel_smooth {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun p : ST × ST => correction T (coord p.1 p.2))
      {p | coord p.1 p.2 ∈ cone T} :=
  (correction_smooth hT).comp coord_smooth.contDiffOn (fun _ hp => hp)

def smoothPair (T : ℝ) (f g : Test) : ℂ :=
  ∫ p : ST × ST, conj (f p.1) * g p.2 * (correction T (coord p.1 p.2) : ℂ)
    ∂(volume.prod volume)

theorem smooth_pairing {f g : Test} {R T : ℝ} (hr : BoundedPair f g R)
    (hT : 0 < T) (h : R < T) : act f g (tailK T 0 0) = smoothPair T f g := by
  have hr' : R + |(0:ℝ)| < T := by simpa using h
  have hi := act_int hr (tail_meas hT 0 0) (tail_dom hr' 0)
  unfold act μ smoothPair
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall (fun p => ?_)
  rcases p with ⟨x,y⟩
  change (∫ u, conj (f x) * g y * tailK T 0 0 (ray u (coord x y)) ∂area) =
    conj (f x) * g y * (correction T (coord x y) : ℂ)
  rw [integral_const_mul]
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : g y = 0
  · simp [hy]
  rw [correction_formula hT (show coord x y ∈ cone T from (hr x y hx hy).trans_lt h)]

theorem flip_coord (x y : ST) : coord y x = -coord x y := by
  simp [coord]

theorem bounded_swap {f g : Test} {R : ℝ} (hr : BoundedPair f g R) :
    BoundedPair g f R := by
  intro x y hx hy
  rw [abs_sub_comm,norm_sub_rev]
  exact hr y x hy hx

def RealTest (f : Test) : Prop := ∀ x, conj (f x) = f x

theorem pair_symmetric {f g : Test} {R T : ℝ} (hr : BoundedPair f g R)
    (hT : 0 < T) (h : R < T) (hf : RealTest f) (hg : RealTest g) :
    smoothPair T f g = smoothPair T g f := by
  unfold smoothPair
  rw [← integral_prod_swap (fun p : ST × ST =>
    conj (g p.1) * f p.2 * (correction T (coord p.1 p.2) : ℂ))]
  apply integral_congr_ae
  refine Eventually.of_forall (fun p => ?_)
  rcases p with ⟨x,y⟩
  dsimp only [Prod.swap]
  rw [hf,hg,mul_comm (g y)]
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : g y = 0
  · simp [hy]
  rw [flip_coord x y, correction_even hT
    (show coord x y ∈ cone T from (hr x y hx hy).trans_lt h)]

/-- Local relative Hadamard condition in a flat chart. The reference
    distribution is the positive-frequency massless Minkowski vacuum. -/
theorem local_hadamard {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun p : ST × ST => correction T (coord p.1 p.2))
      {p | coord p.1 p.2 ∈ cone T} ∧
    ∀ (f g : Test) (R : ℝ), 0 < R → R < T → BoundedPair f g R →
      vacuum hT f g - wightman 0 f g = smoothPair T f g := by
  refine ⟨kernel_smooth hT, fun f g R hR h hr => ?_⟩
  rw [local_split hT hr hR h, smooth_pairing hr hT h,add_sub_cancel_left]

theorem local_commutator {T : ℝ} (hT : 0 < T) {f g : Test} {R : ℝ}
    (hr : BoundedPair f g R) (hR : 0 < R) (h : R < T) (hf : RealTest f) (hg : RealTest g) :
    vacuum hT f g - vacuum hT g f = wightman 0 f g - wightman 0 g f := by
  have hh := (local_hadamard hT).2
  have h1 := hh f g R hR h hr
  have h2 := hh g f R hR h (bounded_swap hr)
  rw [pair_symmetric hr hT h hf hg] at h1
  rw [sub_eq_iff_eq_add.mp h1,sub_eq_iff_eq_add.mp h2,add_sub_add_left_eq_sub]

theorem f_local {T : ℝ} (hT : 0 < T) {f g : Test} {R : ℝ}
    (hr : BoundedPair f g R) (hR : 0 < R) (h : R < T) (hf : RealTest f) (hg : RealTest g)
    {m : ℕ} {v : FullFock} (hv : Boson.P m v = v) :
    periodicField hT (project T f) (periodicField hT (project T g) v) -
    periodicField hT (project T g) (periodicField hT (project T f) v) =
      (wightman 0 f g - wightman 0 g f) • v := by
  rw [periodic_ccr _ _ _ hv, periodic_pullback,periodic_pullback,
    local_commutator hT hr hR h hf hg]

/-- Tests localized in an open double cone with centre o. -/
def InDiamond (o : ST) (r : ℝ) (f : Test) : Prop :=
  ∀ x, f x ≠ 0 → |x 0 - o 0| + ‖spatial x - spatial o‖ < r

theorem diamond_bound {o : ST} {r : ℝ} {f g : Test}
    (hf : InDiamond o r f) (hg : InDiamond o r g) :
    BoundedPair f g (2*r) := by
  intro x y hx hy
  have ht := abs_sub_le (x 0) (o 0) (y 0)
  have hs := dist_triangle (spatial x) (spatial o) (spatial y)
  simp only [dist_eq_norm] at hs
  rw [abs_sub_comm (o 0)] at ht
  rw [norm_sub_rev (spatial o) (spatial y)] at hs
  linarith [hf x hx,hg y hy]

/-- On a small common chart the periodic vacuum is the Minkowski
    distribution plus a single smooth, symmetric kernel. -/
theorem local_state {T : ℝ} (hT : 0 < T) {o : ST} {r : ℝ} (hr : 0 < r) (hs : 2*r < T)
    {f g : Test} (hf : InDiamond o r f) (hg : InDiamond o r g) :
    periodicW hT (project T f) (project T g) = wightman 0 f g + smoothPair T f g ∧
    (RealTest f → RealTest g →
      ∀ {m : ℕ} {v : FullFock}, Boson.P m v = v →
      periodicField hT (project T f) (periodicField hT (project T g) v) -
      periodicField hT (project T g) (periodicField hT (project T f) v) =
        (wightman 0 f g - wightman 0 g f) • v) := by
  have h := diamond_bound hf hg
  refine ⟨?_, fun h1 h2 _ _ hv => f_local hT h (by positivity) hs h1 h2 hv⟩
  rw [periodic_pullback,local_split hT h (by positivity) hs,smooth_pairing h hT hs]

#print axioms resolvent_smooth
#print axioms correction_smooth
#print axioms correction_formula
#print axioms correction_even
#print axioms kernel_smooth
#print axioms smooth_pairing
#print axioms local_hadamard
#print axioms local_commutator
#print axioms f_local
#print axioms local_state

open scoped Pointwise ENNReal
abbrev Sphere := ↥(Metric.sphere (0:Space) 1)
abbrev Rad := ↥(Set.Ioi (0:ℝ))
def surface := (volume : Measure Space).toSphere

theorem area_factor : ENNReal.ofReal (4*Real.pi) / volume ball = 3 := by
  have h : 0 < volume ball := Metric.measure_ball_pos volume _ (by norm_num)
  have ht : volume ball < ⊤ := measure_ball_lt_top
  apply (Eq.trans _ (ENNReal.mul_div_cancel_right h.ne' ht.ne : (3 * volume ball)/volume ball = 3))
  congr 1
  rw [ball,EuclideanSpace.volume_ball_fin_three,ENNReal.ofReal_one,one_pow,one_mul]
  rw [show (3:ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem area_polar : Measure.map (fun u : Sphere => u.val) surface = area := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,surface,
    Measure.toSphere_apply' _ (measurable_subtype_coe hs),area,area_factor,
    Measure.smul_apply,smul_eq_mul,Measure.map_apply measurable_direction hs,
    Measure.restrict_apply (measurable_direction hs)]
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [hd, Nat.cast_ofNat]
  congr 1
  apply measure_congr
  have hne : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hne] with x hx
  apply propext
  constructor
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
    have hv : ‖(u:Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hn : ‖r • (u : Space)‖ = r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hv,mul_one]
    exact ⟨by change direction (r • u.val) ∈ s
              rw [direction,hn,inv_smul_smul₀ hr.1.ne']
              exact hu,
      by rw [ball,Metric.mem_ball,dist_zero_right,hn]; exact hr.2⟩
  · rintro ⟨hsx,hb⟩
    rw [ball,Metric.mem_ball,dist_zero_right] at hb
    have hh : ‖direction x‖ = 1 := by
      rw [direction,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    refine ⟨‖x‖,⟨norm_pos_iff.mpr hx,hb⟩, direction x,?_,?_⟩
    · exact ⟨⟨direction x,mem_sphere_zero_iff_norm.mpr hh⟩,hsx,rfl⟩
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

def measureR : Measure Rad := Measure.volumeIoiPow 2
instance : SFinite measureR := by unfold measureR; infer_instance
instance : IsFiniteMeasure surface := by unfold surface; infer_instance

def momentumKernel (ε : ℝ) (p : Diff) (k : Space) : ℂ :=
  (coeff:ℂ) / (‖k‖:ℂ) *
    Complex.exp (-((ε:ℂ) * ‖k‖ + Complex.I *
      (((p.1 * ‖k‖ - inner (𝕜 := ℝ) p.2 k):ℝ):ℂ)))

def rayKernel (ε t r : ℝ) :=
  (coeff:ℂ) / (r:ℂ) * Complex.exp (-((ε:ℂ) + Complex.I * (t:ℂ)) * r)

theorem polar_eq (ε : ℝ) (p : Diff) (u : Sphere) (r : Rad) :
    momentumKernel ε p (r.val • u.val) = rayKernel ε (ray u.val p) r.val := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  rw [momentumKernel, norm_smul,hu,Real.norm_eq_abs,abs_of_pos r.property,mul_one,
    real_inner_smul_right,rayKernel,ray]
  push_cast
  congr 2
  ring

theorem radial_integral {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    (∫ r : Rad, rayKernel ε t r.val ∂measureR) = reg ε t := by
  rw [measureR,Measure.volumeIoiPow,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [integral_subtype_comap measurableSet_Ioi (fun r => (r:ℝ)^2 • rayKernel ε t r),
    reg_integral he,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  dsimp only
  rw [rayKernel,Complex.real_smul,Complex.ofReal_pow]
  field_simp
  ring

theorem radial_major {ε : ℝ} (he : 0 < ε) :
    Integrable (fun r : Rad => rayKernel ε 0 r.val) measureR := by
  by_contra h
  have hz := integral_undef h
  rw [radial_integral he,reg] at hz
  simp [coeff_pos.ne',he.ne'] at hz

def polarKernel (ε : ℝ) (p : Diff) (z : Sphere × Rad) :=
  momentumKernel ε p (z.2.val • z.1.val)

theorem polar_int {ε : ℝ} (he : 0 < ε) (p : Diff) :
    Integrable (polarKernel ε p) (surface.prod measureR) := by
  have hh := (integrable_const (μ := surface) (1:ℝ)).mul_prod (radial_major he).norm
  apply hh.mono' ((show Measurable (polarKernel ε p) by unfold polarKernel momentumKernel; fun_prop).aestronglyMeasurable)
  refine Eventually.of_forall fun z => ?_
  simp only [polarKernel,polar_eq,one_mul,rayKernel,norm_mul,Complex.norm_exp,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    zero_add,add_zero,sub_zero,le_refl]

def regularized (ε : ℝ) (p : Diff) := ∫ k, momentumKernel ε p k

theorem momentum_integral {ε : ℝ} (he : 0 < ε) (p : Diff) :
    regularized ε p = ∫ u, reg ε (ray u p) ∂area := by
  have hm := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Space = 3 by simp [Space]] at hm
  have h1 := hm.integral_comp (Homeomorph.measurableEmbedding _) (polarKernel ε p)
  have h2 : (∫ k : ({0}ᶜ : Set Space), momentumKernel ε p k.val ∂((volume : Measure Space).comap Subtype.val)) =
      regularized ε p := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl (momentumKernel ε p),
      restrict_compl_singleton]
    rfl
  have hx : regularized ε p = ∫ z, polarKernel ε p z ∂(surface.prod measureR) := by
    rw [← h2]
    apply Eq.trans _ h1
    apply integral_congr_ae
    refine Eventually.of_forall (fun k => ?_)
    change momentumKernel ε p k.val =
      momentumKernel ε p ((homeomorphUnitSphereProd Space).symm
        (homeomorphUnitSphereProd Space k)).val
    rw [Homeomorph.symm_apply_apply]
  have hmeas : Measurable (fun u : Space => reg ε (ray u p)) :=
    (reg_meas ε).comp (by unfold ray;fun_prop)
  rw [hx,integral_prod _ (polar_int he p),← area_polar,
    integral_map measurable_subtype_coe.aemeasurable hmeas.aestronglyMeasurable]
  apply integral_congr_ae
  refine Eventually.of_forall (fun u => ?_)
  simp only [polarKernel,polar_eq,radial_integral he]

def momentumPair (ε d : ℝ) (f g : Test) :=
  ∫ p : ST × ST, conj (f p.1) * g p.2 *
    regularized ε ((coord p.1 p.2).1 + d, (coord p.1 p.2).2) ∂(volume.prod volume)

theorem momentum_act {ε : ℝ} (he : 0 < ε) (d : ℝ) (f g : Test) :
    momentumPair ε d f g = act f g (fun t => reg ε (t+d)) := by
  have hi : Integrable (fun z => w f g z * reg ε (D z+d)) μ := by
    apply ((wi f g).norm.mul_const (coeff / ε^2)).mono'
      ((wi f g).aestronglyMeasurable.mul
        ((reg_meas ε).comp (D_cont.measurable.add measurable_const)).aestronglyMeasurable)
    exact Eventually.of_forall fun z => by
      rw [Pi.mul_apply,Function.comp_apply,norm_mul]
      exact mul_le_mul_of_nonneg_left (reg_le _ _ he (Or.inr (le_abs_self _))) (norm_nonneg _)
  unfold momentumPair act μ
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall (fun p => ?_)
  dsimp only
  rw [momentum_integral he,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by simp only [D,w,ray]; rw [add_sub_right_comm])

theorem minkowski_limit {f g : Test} {R : ℝ} (hr : BoundedPair f g R) (hR : 0 < R) (d : ℝ) :
    Tendsto (fun ε => momentumPair ε d f g) (𝓝[>] 0) (𝓝 (wightman d f g)) := by
  apply (wightman_limit hr hR d).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  exact (momentum_act he d f g).symm

#print axioms area_polar
#print axioms momentum_integral
#print axioms minkowski_limit

theorem momentum_formula (ε : ℝ) (p : Diff) (k : Space) :
    momentumKernel ε p k =
      Complex.exp (-((ε:ℂ)*‖k‖) - Complex.I * (‖k‖:ℂ) * p.1 +
        Complex.I * (inner (𝕜 := ℝ) p.2 k:ℂ)) /
        (2 * (2 * (Real.pi:ℂ))^3 * ‖k‖) := by
  have hc : coeff = (2*(2*Real.pi)^3)⁻¹ := by
    unfold coeff
    rw [← mul_inv]
    congr 1
    ring
  rw [momentumKernel,hc,Complex.ofReal_inv,div_eq_mul_inv,← mul_inv, mul_comm]
  push_cast
  rw [div_eq_mul_inv]
  congr 2
  ring

#print axioms momentum_formula

/-- A finite linear combination of lift changes is a single coboundary.
    This uses the period action, not any field equation. -/
theorem one_difference (T : ℝ) {d : Test} (hd : d ∈ translations T) :
    ∃ g : Test, ∀ x, d x = g (x+event T 0) - g x := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,g,hg,rfl⟩ := hx
    exact ⟨-g, fun y => by
      change g y - f y = -g (y+event T 0) - -g y
      rw [hg]
      abel⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,fun z => by simp only [SchwartzMap.add_apply,hu,hv]; abel⟩
  | smul c x _ hx =>
    obtain ⟨u,hu⟩ := hx
    exact ⟨c • u,fun z => by simp [hu,mul_sub]⟩

theorem zero_constant_ray {T : ℝ} (hT : 0 < T) (g : Test) {c : ℂ}
    (h : ∀ n : ℕ, ∃ x : ST, n*T ≤ ‖x‖ ∧ g x = c) : c = 0 := by
  by_contra hc
  have hδ : 0 < T*‖c‖ := mul_pos hT (norm_pos_iff.mpr hc)
  obtain ⟨C,_,hb⟩ := g.decay 1 0
  obtain ⟨n, hn⟩ := exists_nat_gt (C/(T*‖c‖))
  obtain ⟨x,hx,he⟩ := h n
  have hu := hb x
  rw [norm_iteratedFDeriv_zero,pow_one,he] at hu
  have hh := (div_lt_iff₀ hδ).mp hn
  rw [← mul_assoc] at hh
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans hu)) hh

theorem constant_zero (g : Test) (x v : ST) (hv : v 0 ≠ 0)
    (h : ∀ n : ℕ, g (x + n • v) = g x) : g x = 0 := by
  have hT := abs_pos.mpr hv
  apply zero_constant_ray hT g
  intro n
  obtain ⟨m,hm⟩ := exists_nat_gt (|x 0| / |v 0|)
  refine ⟨x+(n+m) • v,?_,h _⟩
  apply le_trans _ (PiLp.norm_apply_le _ 0)
  rw [Real.norm_eq_abs, PiLp.add_apply,PiLp.smul_apply,nsmul_eq_mul]
  have he := abs_sub (x 0+((n+m:ℕ):ℝ)*v 0) (x 0)
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at he
  push_cast at he ⊢
  nlinarith [(div_lt_iff₀ hT).mp hm]

theorem diamond_injective {T r : ℝ} {o : ST} (hT : 0 < T) (hs : 2*r < T) :
    Set.InjOn (project T) {f | InDiamond o r f} := by
  intro f hf g hg heq
  have hd : f-g ∈ translations T := (Submodule.Quotient.eq (translations T)).mp heq
  obtain ⟨k,hk⟩ := one_difference T hd
  ext x
  by_contra hx
  have hloc (l : Test) (hl : InDiamond o r l) (z : ST) (hz : l z ≠ 0) :
      |z 0 - o 0| < r :=
    lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) (hl z hz)
  have hx0 : |x 0 - o 0| < r := by
    by_cases hfx : f x = 0
    · exact hloc g hg _ (fun h => hx (hfx.trans h.symm))
    exact hloc f hf _ hfx
  let v := event T 0
  have shift (z : ST) (hz : T ≤ |z 0 - x 0|) : k (z+v) = k z := by
    have hz' : ¬ |z 0 - o 0| < r := by
      have hu := abs_sub_le (z 0) (o 0) (x 0)
      rw [abs_sub_comm (o 0)] at hu
      linarith
    have h0 : f z = 0 := Classical.byContradiction fun hn => hz' (hloc f hf z hn)
    have h1 : g z = 0 := Classical.byContradiction fun hn => hz' (hloc g hg z hn)
    apply sub_eq_zero.mp
    rw [show v = event T 0 from rfl,← hk,SchwartzMap.sub_apply,h0,h1,sub_zero]
  have hv : v 0 = T := event_zero _ _
  have h1 : k (x+v) = 0 := by
    apply constant_zero k (x+v) v (by rw [hv]; exact hT.ne')
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,← add_assoc,shift _ _,ih]
      rw [PiLp.add_apply,PiLp.add_apply,PiLp.smul_apply,nsmul_eq_mul,hv]
      exact le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hT.le]) (le_abs_self _)
  have h0 : k x = 0 := by
    apply constant_zero k x (-v) (by simp [hv,hT.ne'])
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ht : T ≤ |(x + (n+1) • (-v)) 0 - x 0| := by
        rw [PiLp.add_apply,PiLp.smul_apply,nsmul_eq_mul,PiLp.neg_apply,hv]
        push_cast
        exact le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hT.le]) (neg_le_abs _)
      rw [← shift _ ht,succ_nsmul,← add_assoc,add_assoc _ (-v) v,neg_add_cancel,add_zero,ih]
  apply hx
  apply sub_eq_zero.mp
  change (f-g) x = 0
  rw [hk,h0,h1,sub_zero]

/-- Local labels before quotienting by the field equation. -/
def localTests (o : ST) (r : ℝ) : AddSubgroup Test where
  carrier := {f | InDiamond o r f ∧ RealTest f}
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x hx
      by_cases h : f x = 0
      · exact hg.1 x (fun he => hx (by simp [h,he]))
      exact hf.1 x h
    · intro x
      simp only [SchwartzMap.add_apply,map_add,hf.2 x,hg.2 x]
  zero_mem' := by
    constructor
    · intro x hx
      exact False.elim (hx rfl)
    · intro x
      exact map_zero _
  neg_mem' := by
    intro f hf
    constructor
    · intro x hx
      exact hf.1 x (fun h => hx (show -f x = 0 by rw [h,neg_zero]))
    · intro x
      change conj (-f x) = -f x
      rw [map_neg,hf.2]

def injectLocal (T : ℝ) (o : ST) (r : ℝ) : localTests o r →+ PeriodicTest T where
  toFun f := project T f.val
  map_zero' := (project T).map_zero
  map_add' f g := (project T).map_add f.val g.val

theorem local_inj {T r : ℝ} {o : ST} (hT : 0 < T) (hs : 2*r < T) :
    Function.Injective (injectLocal T o r) :=
  fun f g he => Subtype.ext (diamond_injective hT hs f.property.1 g.property.1 he)

def multiplier {X : Type} (W : X → X → ℂ) (x y : X) : ℂ :=
  Complex.exp (-(W x y - W y x)/2)

def minkForm (o : ST) (r : ℝ) (f g : localTests o r) := wightman 0 f.val g.val

theorem local_multiplier {T r : ℝ} {o : ST} (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T)
    (f g : localTests o r) :
    multiplier (periodicW hT) (injectLocal T o r f) (injectLocal T o r g) =
    multiplier (minkForm o r) f g := by
  have he := local_commutator hT (diamond_bound f.property.1 g.property.1)
    (by positivity) hs f.property.2 g.property.2
  change Complex.exp (-(vacuum hT f.val g.val - vacuum hT g.val f.val)/2) = _
  rw [he]
  rfl

/-- Finite Weyl polynomials indexed by tests. This is a presentation
    before the field-equation ideal and before any C*-completion. -/
abbrev Poly (X : Type) := X →₀ ℂ

def wmul {X : Type} [AddCommGroup X] (W : X → X → ℂ) (P Q : Poly X) : Poly X :=
  P.sum fun x c => Q.sum fun y d => Finsupp.single (x+y) (c*d*multiplier W x y)

def wstar {X : Type} [AddCommGroup X] (P : Poly X) : Poly X :=
  P.sum fun x c => Finsupp.single (-x) (conj c)

def includePoly (T : ℝ) (o : ST) (r : ℝ) : Poly (localTests o r) →ₗ[ℂ] Poly (PeriodicTest T) where
  toFun := Finsupp.mapDomain (injectLocal T o r)
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' c P := Finsupp.mapDomain_smul c P

theorem local_polynomials {T r : ℝ} {o : ST} (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) :
    let J := includePoly T o r
    Function.Injective J ∧
    (∀ P Q, J (wmul (minkForm o r) P Q) = wmul (periodicW hT) (J P) (J Q)) ∧
    (∀ P, J (wstar P) = wstar (J P)) ∧ J (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  have hi := local_inj (o := o) hT hs
  refine ⟨Finsupp.mapDomain_injective hi, ?_, ?_, ?_⟩
  · intro P Q
    change Finsupp.mapDomain (injectLocal T o r) _ =
      wmul (periodicW hT) (Finsupp.mapDomain (injectLocal T o r) P)
        (Finsupp.mapDomain (injectLocal T o r) Q)
    simp only [wmul,Finsupp.sum_mapDomain_index_inj hi,Finsupp.mapDomain_sum,
      Finsupp.mapDomain_single,map_add,local_multiplier hT hr hs]
  · intro P
    change Finsupp.mapDomain (injectLocal T o r) _ =
      wstar (Finsupp.mapDomain (injectLocal T o r) P)
    simp only [wstar,Finsupp.sum_mapDomain_index_inj hi,Finsupp.mapDomain_sum,
      Finsupp.mapDomain_single,map_neg]
  · change Finsupp.mapDomain (injectLocal T o r) (Finsupp.single 0 (1:ℂ)) = _
    rw [Finsupp.mapDomain_single,map_zero]

#print axioms diamond_injective
#print axioms local_multiplier
#print axioms local_polynomials

/-- All statements below concern the same spectral kernel on lifted tests.
    The first clause fixes the reference distribution by its three-dimensional
    momentum prescription. Smoothness is relative to that free vacuum. -/
structure LocalVacuum {T : ℝ} (hT : 0 < T) : Prop where
  boundary : ∀ f g : Test, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) → ∀ d,
    Tendsto (fun ε => momentumPair ε d f g) (𝓝[>] 0) (𝓝 (wightman d f g))
  periodization : ∀ f g : Test, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    HasSum (fun a : ℤ => wightman (a*T) f g) (periodicW hT (project T f) (project T g))
  twoPoint : ∀ f g, inner (𝕜 := ℂ) Ω (periodicField hT f (periodicField hT g Ω)) = periodicW hT f g
  positive : ∀ (n : ℕ) (f : Fin n → PeriodicTest T) (c : Fin n → ℂ),
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * periodicW hT (f i) (f j)).re
  wave : ∀ f g, periodicW hT (project T (kg f)) g = 0 ∧ periodicW hT g (project T (kg f)) = 0
  smooth : ContDiffOn ℝ ∞ (fun p : ST × ST => correction T (coord p.1 p.2))
    {p | coord p.1 p.2 ∈ cone T}
  relative : ∀ (o : ST) (r : ℝ), 0 < r → 2*r < T → ∀ f g,
    InDiamond o r f → InDiamond o r g →
    periodicW hT (project T f) (project T g) = wightman 0 f g + smoothPair T f g
  localCCR : ∀ (o : ST) (r : ℝ), 0 < r → 2*r < T → ∀ f g,
    InDiamond o r f → InDiamond o r g → RealTest f → RealTest g →
    ∀ (m : ℕ) (v : FullFock), Boson.P m v = v →
      periodicField hT (project T f) (periodicField hT (project T g) v) -
      periodicField hT (project T g) (periodicField hT (project T f) v) =
        (wightman 0 f g - wightman 0 g f) • v

  polynomial : ∀ (o : ST) (r : ℝ), 0 < r → 2*r < T →
    let J := includePoly T o r
    Function.Injective J ∧
    (∀ P Q, J (wmul (minkForm o r) P Q) = wmul (periodicW hT) (J P) (J Q)) ∧
    (∀ P, J (wstar P) = wstar (J P)) ∧ J (Finsupp.single 0 1) = Finsupp.single 0 1

theorem localVacuum {T : ℝ} (hT : 0 < T) : LocalVacuum hT where
  boundary f g hf hg d := by
    obtain ⟨R,hR,hr⟩ := bounded_exists f g hf hg
    exact minkowski_limit hr hR d
  periodization := periodic_image_sum hT
  twoPoint := periodic_two_point hT
  positive _ f c := positive_periodic hT Finset.univ f c
  wave f g := by simp [periodicW,periodic_kg]
  smooth := kernel_smooth hT
  relative _ _ hr hs _ _ hf hg := (local_state hT hr hs hf hg).1
  localCCR _ _ hr hs _ _ hf hg h1 h2 _ _ hv := (local_state hT hr hs hf hg).2 h1 h2 hv
  polynomial _ _ hr hs := local_polynomials hT hr hs

#print axioms localVacuum
end Detector.Shell
end

namespace Detector.Boson.Smear
open scoped ComplexConjugate
variable {a : ℝ} (p : Smear a)

/-- The spectral vacuum, its local restriction, its actual fixed-time
    Segal field and the interacting endpoint obstruction in one theorem. -/

theorem theorem41_with_local_state {T : ℝ} (hT : 0 < T) {u : Space} (hu : ‖u‖ = 1)
    {q : ℕ} (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) {c : ℝ} (hc : c ≠ 0)
    (hsmall : |c| ≤ ParticleData.Probe.radius (2*(p.modes hT hu).G*T)
      (Real.sqrt (T^2*(p.modes hT hu).weight q))) :
    let d := p.modes hT hu
    let D := d.field.particle c q
    let R := d.field.probe c q
    Shell.LocalVacuum hT ∧
    (∀ t : ℝ, ∀ m : ℕ, ∀ x : F, P m x = x →
      segal (Shell.basis.repr (d.packet t)) x = d.B t x) ∧
    (∀ x : F, free T T x = x) ∧ harmonic T (q:ℤ) T = 1 ∧
    0 < (q:ℝ)*Real.cos (2*Real.pi*q*a/T)^2 ∧
    (q:ℝ)*Real.cos (2*Real.pi*q*a/T)^2 ≤ T^2*d.weight q ∧
    ∃ W : Joint F ≃ₗᵢ[ℂ] Joint F, D.IsEvolution T W ∧
      R.Endpoint W c (2*d.G*T) (T^2*d.weight q) ∧
      (W : Joint F →L[ℂ] Joint F) ∈ unitary (Joint F →L[ℂ] Joint F) ∧
      (R.channel W : Qubit → Qubit) ≠ id ∧
      (¬ ∃ U : Qubit, ∀ (ρ : Qubit) (i j : Bool), R.channel W ρ i j =
        ∑ k : Bool, ∑ l : Bool, U i k * ρ k l * conj (U j l)) ∧
      ∀ M : Qubit →ₗ[ℂ] Qubit, (∀ ρ, PSD ρ → PSD (M ρ)) → (∀ ρ, tr (M ρ) = tr ρ) →
        ¬ Function.LeftInverse M (R.channel W) := by
  exact ⟨Shell.localVacuum hT, fun t _ _ hx => (p.modes hT hu).field_identification t hx,
    p.theorem41 hT hu hq ha haq hc hsmall⟩

#print axioms theorem41_with_local_state
end Detector.Boson.Smear

namespace Detector.Boson.Smear
open Filter Topology Asymptotics

set_option synthInstance.maxHeartbeats 120000 in
/-- The cut evolution is uniquely fixed by the convergent series on
    the dense finite-particle subspace. -/
theorem evolution_unique {d : Profile} {c T : ℝ} {q : ℕ}
    {U V : Joint F ≃ₗᵢ[ℂ] Joint F} (hu : (d.field.particle c q).IsEvolution T U)
    (hv : (d.field.particle c q).IsEvolution T V) : U = V := by
  have he : (⇑U) = (⇑V) := by
    funext x
    refine closure_minimal ?_ (isClosed_eq U.continuous V.continuous)
      ((d.field.particle c q).dense x)
    rintro y ⟨m,hy⟩
    exact (hu.forward hy).unique (hv.forward hy)
  exact DFunLike.coe_injective he

/-- A single family for all real couplings. Its actual excited-state
    decay probability has the fourth-order remainder of Theorem 4.1. -/
theorem response_asymptotic {a : ℝ} (p : Smear a) {T : ℝ} (hT : 0 < T) {u : Space}
    (hu : ‖u‖ = 1) {q : ℕ} (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT hu
    let R := fun c => d.field.probe c q
    ∃ U : ℝ → (Joint F ≃ₗᵢ[ℂ] Joint F),
      (∀ c, (d.field.particle c q).IsEvolution T (U c)) ∧
      (fun c => ‖(R c).L (U c (R c).e)‖^2 - c^2 * (T^2*d.weight q))
        =O[𝓝[≠] (0:ℝ)] (fun c => c^4) := by
  let d := p.modes hT hu
  let R := fun c => d.field.probe c q
  choose U hU using fun c : ℝ => (d.field.particle c q).dyson_unitary hT
  refine ⟨U,hU,?_⟩
  apply population_bigO (u := fun c => ‖(R c).J (U c (R c).g)‖^2)
    (A := 2*d.G*T) (r := Real.sqrt (T^2*d.weight q)) (s := Real.sqrt 6)
    (p.radius_positive hT hu hq ha haq)
  intro c hc hsmall
  obtain ⟨_,_,_,_,V,hV,hE,_⟩ := p.theorem41 hT hu hq ha haq hc hsmall
  rw [evolution_unique (d := d) (hU c) hV]
  exact hE.probabilities

#print axioms evolution_unique
#print axioms response_asymptotic
end Detector.Boson.Smear
