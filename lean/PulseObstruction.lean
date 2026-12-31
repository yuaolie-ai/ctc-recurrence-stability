import SwitchedDyson

/-! A fixed preparable ray suffices. The rest of the orbit is
unrestricted except for being the same unitary background. -/
open Filter Topology Detector.Return Detector.General
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Pulse
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Probe
variable (B : Probe H) (p : Gate B.T) {a b : H}

theorem nonzero (hk : ⟪b,B.K p a⟫ ≠ 0) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ⟪b,B.U p c a⟫ ≠ 0 := by
  have h : HasDerivAt (fun c => ⟪b,B.U p c a⟫) ⟪b,(-Complex.I) • B.K p a⟫ 0 := by
    simpa only [inner_zero_left,zero_add,add_zero] using
      (hasDerivAt_const (0:ℝ) b).inner ℂ (B.derivative p a)
  exact h.eventually_ne (c := 0) (by
    rw [inner_smul_right]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk)

theorem cannot_both (ha : ‖a‖ = 1) (ho : ⟪b,a⟫ = 0) (hk : ⟪b,B.K p a⟫ ≠ 0) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ¬ (B.Returns p a 0 ∧ B.Returns p a c) := by
  filter_upwards [B.nonzero p hk] with c hc
  rintro ⟨⟨z,hz⟩,⟨w,hw⟩⟩
  change B.G B.T (B.U p 0 a) = z • a at hz
  change B.G B.T (B.U p c a) = w • a at hw
  rw [B.initU] at hz
  have hzn : z ≠ 0 := by
    intro he
    have h := congrArg norm hz
    simp [he,ha] at h
  have h : B.U p c a = (w / z) • a := by
    apply (B.G B.T).injective
    rw [hw,map_smul,hz,smul_smul,div_mul_cancel₀ _ hzn]
  exact hc (by rw [h,inner_smul_right,ho,mul_zero])

theorem finite_gap (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : ⟪b,a⟫ = 0) (hk : ⟪b,B.K p a⟫ ≠ 0)
    (hz : ∃ z : ℂ, z ≠ 0 ∧ ∀ x, B.G B.T x = z • x)
    {κ : Type*} (basis : HilbertBasis κ ℂ H) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ σ ∈ recurrent basis (B.total p c),
      d ≤ singularNorm (rankOne a - σ) / 2 := by
  have hn : ⟪b,(-Complex.I) • B.K p a⟫ ≠ 0 := by
    rw [inner_smul_right]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk
  obtain ⟨d,hd,hh⟩ := fixed_trace_gap (U := B.U p) basis ha hb ho
    (B.initU p) (B.derivative p a) (B.derivative p b) hn
  obtain ⟨z,hz,hZ⟩ := hz
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with c hc
  rw [phase_fixed basis (U := B.total p c) (V := B.U p c) hz (fun x => hZ _)]
  exact hc

/-- A single preparation and arbitrarily short, independently adjustable
pulses. The allowed amplitudes may be one-sided or discrete. -/
def Switchable (allow : Gate B.T → H → ℝ → Prop) (a : H) : Prop :=
  ∀ d : ℝ, 0 < d → d < B.T →
    ∃ p : Gate B.T, Inside p d ∧ allow p a 0 ∧ ∃ᶠ c in 𝓝[≠] (0:ℝ), allow p a c

def Stable (allow : Gate B.T → H → ℝ → Prop) : Prop :=
  ∀ a : H, ‖a‖ = 1 → ∀ p : Gate B.T, ∀ᶠ c in 𝓝 (0:ℝ),
    allow p a c → B.Returns p a c

theorem one_preparation (allow : Gate B.T → H → ℝ → Prop)
    (ha : ‖a‖ = 1) (ho : ⟪b,a⟫ = 0) (hv : ⟪b,B.V a⟫ ≠ 0)
    (h : B.Switchable allow a) : ¬ B.Stable allow := by
  obtain ⟨d,hd,ht,hk⟩ := B.short a b hv
  obtain ⟨q,hq,hzero,hseq⟩ := h d hd ht
  intro hs
  have hret := hs a ha q
  have h₀ := hret.self_of_nhds hzero
  have hnear : ∀ᶠ c in 𝓝[≠] (0:ℝ), allow q a c → B.Returns q a c :=
    eventually_nhdsWithin_of_eventually_nhds hret
  obtain ⟨c,hc,hc',hbad⟩ :=
    (hseq.and_eventually (hnear.and (B.cannot_both q ha ho (hk q hq)))).exists
  exact hbad ⟨h₀,hc' hc⟩

theorem nonscalar (allow : Gate B.T → H → ℝ → Prop)
    (hv : ¬ ∃ z : ℂ, ∀ a, B.V a = z • a)
    (hs : ∀ a : H, ‖a‖ = 1 → B.Switchable allow a) :
    ¬ B.Stable allow := by
  obtain ⟨a,b,ha,_,ho,hh⟩ := (nonscalar_iff _).mp hv
  exact B.one_preparation allow ha ho hh (hs a ha)

end Probe

/-- C names the closed timelike orbits. Admissibility must be defined
by the local physics before imposing a return constraint. -/
theorem no_ctc {L : Type*} (C : L → Prop)
    (allow : L → (B : Probe H) → Gate B.T → H → ℝ → Prop)
    (access : ∀ l, C l → ∃ (B : Probe H) (a b : H), ‖a‖ = 1 ∧
      ⟪b,a⟫ = 0 ∧ ⟪b,B.V a⟫ ≠ 0 ∧ B.Switchable (allow l B) a)
    (consistency : ∀ l, C l → ∀ B : Probe H, B.Stable (allow l B)) :
    ¬ ∃ l, C l := by
  rintro ⟨l,hl⟩
  obtain ⟨B,_,_,ha,ho,hv,hs⟩ := access l hl
  exact B.one_preparation (allow l B) ha ho hv hs (consistency l hl B)

#print axioms Probe.cannot_both
#print axioms Probe.finite_gap
#print axioms Probe.one_preparation
#print axioms Probe.nonscalar
#print axioms no_ctc
end Detector.Pulse
