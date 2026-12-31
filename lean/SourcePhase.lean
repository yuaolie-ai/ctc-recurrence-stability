import AffineEvolutionDomain

/-!
# Spin-preserving source with a common field profile

The completed-square identity is an input on closed operator graphs.
For any unitary implementing this identity, construct the physical
autonomous group and prove the return condition for the two sectors.
-/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
namespace Detector.General.Source
open Detector.Return Detector.Generator Detector.General.Affine
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

def transformed (G : ℝ → H ≃ₗᵢ[ℂ] H) (D : H ≃ₗᵢ[ℂ] H) (E t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun x := phase t E • D.symm (G t (D x))
  invFun x := D.symm ((G t).symm (D ((phase t E)⁻¹ • x)))
  left_inv x := by
    dsimp only
    rw [inv_smul_smul₀ (show phase t E ≠ 0 from Complex.exp_ne_zero _),LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  right_inv x := by
    dsimp only
    rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply,smul_inv_smul₀ (show phase t E ≠ 0 from Complex.exp_ne_zero _)]
  map_add' x y := by simp only [map_add,smul_add]
  map_smul' z x := by simp only [map_smul,RingHom.id_apply]; rw [smul_comm]
  norm_map' x := by
    change ‖phase t E • D.symm (G t (D x))‖ = ‖x‖
    simp [norm_smul,phase,Complex.norm_exp]

theorem transformed_apply (D : H ≃ₗᵢ[ℂ] H) (E t : ℝ) (x : H) :
    transformed G D E t x = phase t E • D.symm (G t (D x)) := rfl

private theorem phase_move {f : ℝ → H} {x y : H} (hz : f 0 = x)
    (h : HasDerivAt f (-Complex.I • y) 0) (E : ℝ) :
    HasDerivAt (fun t => phase t E • f t) (-Complex.I • (y + (E:ℂ) • x)) 0 := by
  have he : phase 0 E = 1 := by simp [phase]
  have hd : HasDerivAt (fun t => phase t E) ((-Complex.I) * E) 0 := by
    have hh := ((((hasDerivAt_id' (0:ℝ)).neg.mul_const E).ofReal_comp).mul_const Complex.I).cexp
    simpa [phase,mul_comm] using hh
  simpa only [hz,he,one_mul,smul_add,smul_smul,add_comm] using hd.smul h

theorem transformed_generator (hG : Autonomous K G) (D : H ≃ₗᵢ[ℂ] H)
    (E : ℝ) (x y : H) :
    K (D x) (D (y - (E:ℂ) • x)) ↔
      HasDerivAt (fun t => transformed G D E t x) (-Complex.I • y) 0 := by
  rw [hG.generator]
  simp_rw [transformed_apply]
  constructor
  · intro h
    have hd := ((D.symm : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t => D.symm (G t (D x))) (D.symm (-Complex.I • D _)) 0 at hd
    rw [map_smul,LinearIsometryEquiv.symm_apply_apply] at hd
    have hz : D.symm (G 0 (D x)) = x := by rw [hG.zero,LinearIsometryEquiv.symm_apply_apply]
    simpa only [sub_add_cancel] using phase_move hz hd E
  · intro h
    have hz : phase 0 E • D.symm (G 0 (D x)) = x := by simp [hG.zero,phase]
    have de := phase_move hz h (-E)
    have he (t : ℝ) : phase t (-E) = (phase t E)⁻¹ := by
      rw [phase,phase,mul_neg,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    have hne (t : ℝ) : phase t E ≠ 0 := Complex.exp_ne_zero _
    simp only [he,inv_smul_smul₀ (hne _),
      Complex.ofReal_neg,neg_smul,← sub_eq_add_neg] at de
    rw [← neg_smul] at de
    have hh := ((D : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 de
    change HasDerivAt (fun t => D (D.symm (G t (D x)))) (D (-Complex.I • _)) 0 at hh
    simpa only [map_smul,LinearIsometryEquiv.apply_symm_apply] using hh

theorem transformed_autonomous (hG : Autonomous K G) (D : H ≃ₗᵢ[ℂ] H) (E : ℝ) :
    Autonomous (fun x y => K (D x) (D (y - (E:ℂ) • x))) (transformed G D E) := by
  refine ⟨?_,?_,?_,transformed_generator hG D E⟩
  · intro x
    simp [transformed_apply,hG.zero,phase]
  · intro t r x
    have he : phase (t+r) E = phase t E * phase r E := by
      simp only [phase,neg_add,add_mul,Complex.ofReal_add,Complex.exp_add]
    rw [transformed_apply,transformed_apply,transformed_apply,hG.add,
      map_smul,LinearIsometryEquiv.apply_symm_apply,map_smul,map_smul,smul_smul,he]
  · intro x
    have hp : Continuous (fun t => phase t E) := by unfold phase; fun_prop
    exact hp.smul (D.symm.continuous.comp (hG.strong _))

variable [CompleteSpace H]
  (D : ℝ → H ≃ₗᵢ[ℂ] H) {L : ℝ → H → H → Prop} {S T : ℝ}
  (hG : Autonomous K G)
  (hW : ∀ α x y, L α x y ↔ K (D α x) (D α (y + ((α^2*S:ℝ):ℂ) • x)))
  (hT : ∀ x, G T x = x)

include hG hW in
omit [CompleteSpace H] in
theorem sector_exists (α e : ℝ) :
    Autonomous (fun x y => L α x (y - (e:ℂ) • x))
      (transformed G (D α) (e - α^2*S)) := by
  have he : (fun x y => L α x (y - (e:ℂ) • x)) =
      (fun x y => K (D α x) (D α (y - ((e-α^2*S:ℝ):ℂ) • x))) := by
    funext x y
    apply propext
    rw [hW,Complex.ofReal_sub,sub_smul,sub_sub_eq_add_sub,add_sub_right_comm]
  rw [he]
  exact transformed_autonomous hG (D α) _

include hG hW hT in
theorem sector_endpoint (α e : ℝ) {V : ℝ → H ≃ₗᵢ[ℂ] H}
    (hV : Autonomous (fun x y => L α x (y - (e:ℂ) • x)) V) (x : H) :
    V T x = phase T (e - α^2*S) • x := by
  rw [unique_group hV (sector_exists D hG hW α e),transformed_apply,hT,
    LinearIsometryEquiv.symm_apply_apply]

def branch (ω S l m u z : ℝ) := z * (ω/2+u) - (m+z*l)^2*S

theorem branch_phase {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q)
    (l m u : ℝ) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    phase T (branch ω S l m u z) =
      (-1:ℂ)^q * phase T (z*u - (m+z*l)^2*S) := by
  have hp : Complex.exp ((q:ℂ) * (Real.pi * Complex.I)) = (-1:ℂ)^q := by
    rw [Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  have hm : Complex.exp (-((q:ℂ) * (Real.pi * Complex.I))) = (-1:ℂ)^q := by
    rw [Complex.exp_neg,hp,← inv_pow,inv_neg,inv_one]
  have hh : (ω:ℂ)*T = 2*Real.pi*q := by exact_mod_cast hw
  unfold phase branch
  rcases hz with rfl|rfl
  · rw [← hm,← Complex.exp_add]
    congr 1
    push_cast
    rw [show (q:ℂ) * (Real.pi * Complex.I) = (ω:ℂ)*T*Complex.I/2 by rw [hh]; ring]
    ring
  · rw [← hp,← Complex.exp_add]
    congr 1
    push_cast
    rw [show (q:ℂ) * (Real.pi * Complex.I) = (ω:ℂ)*T*Complex.I/2 by rw [hh]; ring]
    ring

theorem phase_diff_iff (T x y : ℝ) :
    phase T x = phase T y ↔ ∃ n : ℤ, T*(x-y) = 2*Real.pi*n := by
  rw [phase,phase,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,hn⟩
    have he := congrArg Complex.im hn
    simp only [Complex.mul_I_im,Complex.ofReal_re,Complex.add_im,← mul_assoc,
      Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_im,
      Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero] at he
    refine ⟨-n,?_⟩
    rw [Int.cast_neg]
    linarith
  · rintro ⟨n,hn⟩
    refine ⟨-n,?_⟩
    have he : -T*x = -T*y + (-n:ℝ)*(2*Real.pi) := by linarith
    rw [he]
    push_cast
    ring

theorem phase_condition {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) (S l m u : ℝ) :
    phase T (branch ω S l m u 1) = phase T (branch ω S l m u (-1)) ↔
      ∃ n : ℤ, T*(u-2*S*m*l) = Real.pi*n := by
  rw [branch_phase hw l m u (Or.inl rfl),branch_phase hw l m u (Or.inr rfl),
    mul_right_inj' (pow_ne_zero q (neg_ne_zero.mpr one_ne_zero)),phase_diff_iff]
  apply exists_congr
  intro n
  constructor <;> intro h <;> linarith

/-- Common scalar on the entire direct sum of the two sectors. -/
def Returns (T : ℝ) (Vp Vm : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ z : ℂ, ∀ x y : H, (Vp T x,Vm T y) = (z • x,z • y)

include hW hG hT in
theorem return_iff [Nontrivial H] {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q)
    (l m u : ℝ) {Vp Vm : ℝ → H ≃ₗᵢ[ℂ] H}
    (hp : Autonomous (fun x y => L (m+1*l) x (y - ((1*(ω/2+u):ℝ):ℂ) • x)) Vp)
    (hm : Autonomous (fun x y => L (m+(-1)*l) x (y - (((-1)*(ω/2+u):ℝ):ℂ) • x)) Vm) :
    Returns T Vp Vm ↔ ∃ n : ℤ, T*(u-2*S*m*l) = Real.pi*n := by
  have ep (x : H) : Vp T x = phase T (branch ω S l m u 1) • x :=
    sector_endpoint D hG hW hT _ _ hp x
  have em (y : H) : Vm T y = phase T (branch ω S l m u (-1)) • y :=
    sector_endpoint D hG hW hT _ _ hm y
  rw [← phase_condition hw]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := exists_ne (0:H)
    have he := hz x x
    rw [ep,em,Prod.mk.injEq] at he
    exact smul_left_injective ℂ hx (he.1.trans he.2.symm)
  · intro h
    refine ⟨phase T (branch ω S l m u (-1)),fun x y => ?_⟩
    rw [ep,em,h]

/-- The complete parameter locus for joint scalar recurrence. -/
def Grid (T S l m u : ℝ) := ∃ n : ℤ, T*(u-2*S*m*l) = Real.pi*n

theorem compensated (T S l m : ℝ) : Grid T S l m (2*S*m*l) := by
  exact ⟨0,by simp⟩

theorem protected_axis (T S l : ℝ) : Grid T S l 0 0 := by
  simpa using compensated T S l 0

theorem near_zero {a : ℝ} (ha : |a| < Real.pi) :
    (∃ n : ℤ, a = Real.pi*n) ↔ a = 0 := by
  constructor
  · rintro ⟨n,rfl⟩
    rw [abs_mul,abs_of_pos Real.pi_pos] at ha
    have hh : |(n:ℝ)| < 1 := by
      exact (mul_lt_mul_left Real.pi_pos).mp (by simpa only [mul_one] using ha)
    have hi : |n| < (1:ℤ) := by exact_mod_cast hh
    have hn : n = 0 := by rw [abs_lt] at hi; omega
    rw [hn,Int.cast_zero,mul_zero]
  · rintro rfl
    exact ⟨0,by simp⟩

theorem axes {l m : ℝ} (ht : 0 < T) (hs : 0 < S)
    (ha : |T*(2*S*m*l)| < Real.pi) :
    Grid T S l m 0 ↔ m = 0 ∨ l = 0 := by
  have he : |T*(0-2*S*m*l)| < Real.pi := by simpa using ha
  rw [Grid,near_zero he]
  simp [mul_eq_zero,hs.ne',ht.ne']

theorem transverse_to_grid {l m u : ℝ} (ht : 0 < T) (hr : Grid T S l m u) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ¬ Grid T S l m (u+e) := by
  obtain ⟨n,hn⟩ := hr
  have hc : Continuous (fun e : ℝ => |T*e|) := by fun_prop
  have hi : ∀ᶠ e in 𝓝[≠] (0:ℝ), |T*e| < Real.pi :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [hi,eventually_mem_nhdsWithin] with e he he'
  rintro ⟨k,hk⟩
  have hz : T*e = 0 := (near_zero he).mp ⟨k-n,by rw [Int.cast_sub]; linarith⟩
  exact (show e ≠ 0 from he') ((mul_eq_zero.mp hz).resolve_left ht.ne')

theorem no_interior (ht : 0 < T) (S : ℝ) :
    interior {p : ℝ × ℝ × ℝ | Grid T S p.1 p.2.1 p.2.2} = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨⟨l,m,u⟩,h⟩
  have h0 := interior_subset h
  change Grid T S l m u at h0
  have hc : Continuous (fun e : ℝ => (l,m,u+e)) := by fun_prop
  have hh := mem_interior_iff_mem_nhds.mp h
  have ht' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  rw [add_zero] at ht'
  have ho : ∀ᶠ e in 𝓝[≠] (0:ℝ), Grid T S l m (u+e) := ht'.eventually hh
  obtain ⟨e,he,he'⟩ := (ho.and (transverse_to_grid ht h0)).exists
  exact he' he

theorem analytic_phase (T ω S z : ℝ) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ × ℝ => phase T (branch ω S p.1 p.2.1 p.2.2 z))
      Set.univ := by
  intro p _
  have h1 : AnalyticAt ℝ (fun a : ℝ × ℝ × ℝ => a.1) p :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt _
  have h2 : AnalyticAt ℝ (fun a : ℝ × ℝ × ℝ => a.2.1) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt _
  have h3 : AnalyticAt ℝ (fun a : ℝ × ℝ × ℝ => a.2.2) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt _
  have hr : AnalyticAt ℝ (fun a : ℝ × ℝ × ℝ =>
      -T * branch ω S a.1 a.2.1 a.2.2 z) p := by
    simp only [branch,pow_two]
    apply analyticAt_const.fun_mul
    exact (analyticAt_const.fun_mul (analyticAt_const.add h3)).sub
      (((h2.add (analyticAt_const.fun_mul h1)).fun_mul
        (h2.add (analyticAt_const.fun_mul h1))).fun_mul analyticAt_const)
  have hi : AnalyticAt ℝ (fun a : ℝ × ℝ × ℝ =>
      ((-T * branch ω S a.1 a.2.1 a.2.2 z:ℝ):ℂ) * Complex.I) p :=
    ((Complex.ofRealCLM.analyticAt _).comp hr).fun_mul analyticAt_const
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hi

#print axioms analytic_phase

/-- The displacement energy is finite and strictly positive for a
nonzero square-summable sequence of shell amplitudes. -/
theorem shell_energy {E : Type*} [NormedAddCommGroup E] (g : ℕ → E)
    (hg : Summable (fun n => ‖g n‖^2)) (hn : ∃ n, g n ≠ 0) (ht : 0 < T) :
    let a := fun n : ℕ => ‖g n‖^2 / (2 * Real.pi * (n+1:ℝ) / T)
    Summable a ∧ 0 < ∑' n, a n := by
  intro a
  have ha (i : ℕ) : 0 ≤ a i := by dsimp only [a]; positivity
  have hs : Summable a := by
    apply Summable.of_nonneg_of_le ha _ (hg.mul_right (2 * Real.pi / T)⁻¹)
    intro n
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by simp)) ht.le
  obtain ⟨n,hne⟩ := hn
  have hp : 0 < a n := by
    exact div_pos (pow_pos (norm_pos_iff.mpr hne) _) (by positivity)
  exact ⟨hs,hp.trans_le (hs.le_tsum n (fun i _ => ha i))⟩

#print axioms shell_energy

#print axioms transformed_apply
#print axioms transformed_generator
#print axioms transformed_autonomous
#print axioms sector_exists
#print axioms sector_endpoint
#print axioms branch_phase
#print axioms phase_diff_iff
#print axioms phase_condition
#print axioms return_iff
#print axioms compensated
#print axioms protected_axis
#print axioms near_zero
#print axioms axes
#print axioms transverse_to_grid
#print axioms no_interior
end Detector.General.Source
