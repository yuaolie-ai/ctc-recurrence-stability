import EndpointPhase
import FockBackground

/-! An exact spin-preserving conditional projector on the full Fock space.
The projector is mode-selective. No claim of spacetime locality is made. -/
open Filter Topology Detector.Return Detector.Instability Detector.Resonant
open scoped ComplexInnerProductSpace
set_option maxHeartbeats 1500000
noncomputable section
namespace Detector.General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def control (B : Background H) : Family H ℝ where
  T := B.T
  hT := B.hT
  G := B.G
  hc := B.strong
  init := B.init
  cycle := by
    obtain ⟨z,hz⟩ := B.cycle
    refine ⟨z,?_,hz⟩
    intro h
    have hn := congrArg norm (hz B.a)
    simp [h,B.na] at hn
  J := (ContinuousLinearMap.id ℝ ℝ).smulRight (rankOne B.b)
  hs := by
    intro c x y
    change ⟪x,c • (⟪B.b,y⟫ • B.b)⟫ = ⟪c • (⟪B.b,x⟫ • B.b),y⟫
    simp only [← Complex.coe_smul, inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      inner_conj_symm]
    ring

theorem control_apply (B : Background H) (c : ℝ) (x : H) :
    (control B).J c x = c • (⟪B.b,x⟫ • B.b) := rfl

/-- No transfer between the two spin sectors. -/
theorem no_flip (B : Background H) (c : ℝ) (x : H) :
    B.S ((control B).J c x) = (control B).J c (B.S x) := by
  have h := B.symmS B.b x
  rw [B.down,inner_neg_left] at h
  simp only [control_apply,← Complex.coe_smul,map_smul,B.down,← h,neg_smul,smul_neg]

theorem control_commutes (B : Background H) (c t : ℝ) (x : H) :
    (control B).J c ((control B).G t x) = (control B).G t ((control B).J c x) := by
  obtain ⟨z,hz,_,hb⟩ := B.resonant t
  have hm := (B.G t).inner_map_map B.b x
  rw [hb,inner_smul_left] at hm
  have he : ⟪B.b,B.G t x⟫ = z * ⟪B.b,x⟫ := by
    rw [← hm,← mul_assoc,mul_comm z,Complex.conj_mul',hz]
    simp
  change (control B).J c (B.G t x) = B.G t ((control B).J c x)
  rw [control_apply,control_apply,he,← Complex.coe_smul,← Complex.coe_smul,
    map_smul,map_smul,hb,smul_smul,smul_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem control_a (B : Background H) (c : ℝ) :
    (control B).J c B.a = 0 := by simp [control_apply,B.orth]

theorem control_b (B : Background H) (c : ℝ) :
    (control B).J c B.b = (c:ℂ) • B.b := by
  simp [control_apply,inner_self_eq_norm_sq_to_K,B.nb]

variable [CompleteSpace H]

theorem control_nonscalar (B : Background H) :
    ¬ ∃ z : ℂ, ∀ x, (control B).K 1 x = z • x := by
  have hk (x : H) : (control B).K 1 x = (B.T:ℂ) • (control B).J 1 x :=
    average_commuting _ _ (control B).hc _ (control_commutes B 1) x
  rintro ⟨z,hz⟩
  have ha := hz B.a
  have hb := hz B.b
  rw [hk,control_a,smul_zero,eq_comm,smul_eq_zero] at ha
  have h0 : z = 0 := ha.resolve_right (by intro h; have := B.na; simp [h] at this)
  rw [hk,control_b,Complex.ofReal_one,one_smul,h0,zero_smul,smul_eq_zero] at hb
  exact (hb.resolve_left (Complex.ofReal_ne_zero.mpr B.hT.ne')) |>
    fun h => by have := B.nb; simp [h] at this

theorem control_endpoints (B : Background H) (c : ℝ) :
    (control B).physical c B.a = B.G B.T B.a ∧
    (control B).physical c B.b =
      Complex.exp (-Complex.I * ((c*B.T:ℝ):ℂ)) • B.G B.T B.b := by
  have hc (t : ℝ) (x : H) :
      rotating (control B).G ((control B).J c) t x = (control B).J c x := by
    rw [rotating_apply,control_commutes,LinearIsometryEquiv.symm_apply_apply]
  have ha := (control B).step_eigen c B.a 0 (by intro t; rw [hc,control_a]; simp)
  have hb := (control B).step_eigen c B.b c (by intro t; rw [hc,control_b])
  change B.G B.T ((control B).step c B.a) = _ ∧ B.G B.T ((control B).step c B.b) = _
  rw [ha,hb,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_smul,
    map_smul,Complex.ofReal_mul,mul_assoc]
  exact ⟨rfl,rfl⟩

theorem exact_control_gap (B : Background H) {κ : Type*} (basis : HilbertBasis κ ℂ H) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ),
      singularGap basis (plus B.a B.b) ((control B).physical c) = 1/2 ∧
      ¬(control B).Returns c := by
  obtain ⟨z,hn,hz⟩ := (control B).cycle
  change ∀ x, B.G B.T x = z • x at hz
  have hxy : ⟪B.a,B.b⟫ = 0 := by rw [← inner_conj_symm,B.orth,map_zero]
  apply split_gap basis B.na B.nb hxy _ (fun _ => z) (fun c => c * B.T) (fun _ => hn)
  · intro c
    rw [(control_endpoints B c).1,hz]
  · intro c
    rw [(control_endpoints B c).2,hz,smul_smul,mul_comm]
  · apply tendsto_nhdsWithin_iff.mpr
    have ht : Tendsto (fun c : ℝ => c) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine ⟨by simpa using ht.mul_const B.T,?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with c hc
    exact mul_ne_zero hc B.hT.ne'

open Detector.Boson Detector.Instability.FockBackground
theorem fock_no_flip (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q)
    {κ : Type*} (basis : HilbertBasis κ ℂ (Joint F)) :
    let B := control (model d q ht hq)
    (∀ c x, spin (B.J c x) = B.J c (spin x)) ∧ B.Returns 0 ∧
      IsOpen {c | ¬ B.Returns c} ∧ Dense {c | ¬ B.Returns c} ∧
      ∀ᶠ c in 𝓝[≠] (0:ℝ), singularGap basis (plus excited (ground q)) (B.physical c) = 1/2 ∧
        ¬ B.Returns c := by
  let A := model d q ht hq
  have h := Family.general_instability.{0,0,0} (control A) (control_nonscalar A)
  exact ⟨no_flip A,h.1,h.2.1,h.2.2.1,exact_control_gap A basis⟩

#print axioms control
#print axioms no_flip
#print axioms control_commutes
#print axioms control_nonscalar
#print axioms control_endpoints
#print axioms exact_control_gap
#print axioms fock_no_flip
end Detector.General
