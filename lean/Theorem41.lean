import DetectorChannel
import IntrinsicKG
import SmearProfile

open Filter Topology Asymptotics
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Smear

/-- The rest orbit in the time-translation quotient. -/
def rest (T t : ℝ) : (ℝ ⧸ AddSubgroup.zmultiples T) × Space :=
  (QuotientAddGroup.mk t,0)

theorem rest_closes (T : ℝ) : rest T T = rest T 0 := by
  refine Prod.ext ?_ rfl
  change (QuotientAddGroup.mk T : ℝ ⧸ AddSubgroup.zmultiples T) = QuotientAddGroup.mk (0:ℝ)
  rw [QuotientAddGroup.mk_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples T)

/-- Ground and excited components acquire opposite half-gap phases. -/
def freeJoint (T : ℝ) (q : ℕ) (t : ℝ) (x : Joint F) : Joint F :=
  let z := (Real.pi : ℂ) * Complex.I * q / T * t
  FieldCuts.pair (Complex.exp z • free T t (x false)) (Complex.exp (-z) • free T t (x true))

theorem freeJoint_closes {T : ℝ} (hT : 0 < T) (q : ℕ) (x : Joint F) :
    freeJoint T q T x = (-1 : ℂ)^q • x := by
  have hz : (Real.pi : ℂ) * Complex.I * q / T * T = (q : ℂ) * (Real.pi * Complex.I) := by
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hT.ne'),mul_comm]
  have hp : Complex.exp ((q : ℂ) * (Real.pi * Complex.I)) = (-1:ℂ)^q := by
    rw [Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  apply PiLp.ext
  intro i
  cases i <;> simp [freeJoint,hz,hp,Complex.exp_neg,free_period hT]
  rw [← inv_pow, inv_neg, inv_one]

#print axioms rest_closes
#print axioms freeJoint_closes


variable {a T : ℝ} {q : ℕ} (p : Smear a)


/-- Rank-one density operator for a normalized joint vector. -/
def density (x : Joint F) : Joint F → Joint F := fun y => ⟪x,y⟫ • x

theorem end_density {x y : Joint F} (hy : ‖y‖ = 1) (hne : ∀ z : ℂ, y ≠ z • x) :
    density y ≠ density x := by
  intro he
  have hh := congrFun he y
  rw [density,density,inner_self_eq_norm_sq_to_K,hy] at hh
  exact hne ⟪x,y⟫ (by simpa using hh)

theorem free_density (hT : 0 < T) (q : ℕ) (x : Joint F) :
    density (freeJoint T q T x) = density x := by
  rw [freeJoint_closes hT]
  funext y
  rw [density,density,inner_smul_left,smul_smul]
  simp only [map_pow,map_neg,map_one]
  rw [mul_right_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

#print axioms end_density
#print axioms free_density

def referenceAxis : Space := EuclideanSpace.single 0 1
theorem referenceAxis_unit : ‖referenceAxis‖ = 1 := by simp [referenceAxis]

/-- A detector-field product vector has proportional environmental components. -/
def ProductVector (x : Joint F) : Prop :=
  ∃ (a : Bool → ℂ) (v : F), ∀ i, x i = a i • v

theorem nonproduct {x : Joint F}
    (hm : ¬ ∃ z : Bool → ℂ, reduced (FieldCuts.read false) (FieldCuts.read true) x =
        fun i j => z i * conj (z j)) : ¬ ProductVector x := by
  rintro ⟨a,v,h⟩
  apply hm
  refine ⟨fun i => a i * (‖v‖ : ℂ),?_⟩
  have he (i : Bool) :
      (if i then FieldCuts.read true x else FieldCuts.read false x) = a i • v := by
    cases i <;> exact h _
  funext i j
  rw [reduced,he,he,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp only [map_mul,Complex.conj_ofReal]
  change conj (a j) * (a i * (‖v‖ : ℂ)^2) = _
  ring

/-- Quantitative conclusions for a single member of the evolution family. -/
def Obstruction (d : Profile) (T : ℝ) (q : ℕ) (c : ℝ) (U : Joint F ≃ₗᵢ[ℂ] Joint F) : Prop :=
  let R := d.field.probe c q
  let pDown := ‖R.L (U R.e)‖^2
  R.Endpoint U c (2*d.G*T) (T^2*d.weight q) ∧
  (0 < c^2*(T^2*d.weight q)/4 ∧ c^2*(T^2*d.weight q)/4 ≤ pDown ∧ pDown ≤ 1/4 ∧ pDown < 1) ∧
  (∀ z : ℂ, U R.e ≠ z • R.e) ∧
  density (U R.e) ≠ density R.e ∧ ProductVector R.e ∧
  (¬ ProductVector (U R.e)) ∧ CPTP (R.channel U) ∧ (R.channel U : Qubit → Qubit) ≠ id ∧
  (¬ ∃ V : Qubit, ∀ ρ : Qubit, ∀ i j, R.channel U ρ i j =
    ∑ k : Bool, ∑ l : Bool, V i k * ρ k l * conj (V j l)) ∧
  (¬ ∃ M : Qubit →ₗ[ℂ] Qubit, CPTP M ∧ Function.LeftInverse M (R.channel U)) ∧
  ∀ M : Qubit →ₗ[ℂ] Qubit, (∀ ρ, PSD ρ → PSD (M ρ)) → (∀ ρ, tr (M ρ) = tr ρ) →
    ¬ Function.LeftInverse M (R.channel U)

theorem obstruction_of_evolution (hT : 0 < T) (hq : 0 < q) (ha : 0 < a)
    (haq : a < T/(4*q)) {c : ℝ} (hc : c ≠ 0)
    (hsmall : |c| ≤ ParticleData.Probe.radius (2*(p.modes hT referenceAxis_unit).G*T)
      (Real.sqrt (T^2*(p.modes hT referenceAxis_unit).weight q)))
    {U : Joint F ≃ₗᵢ[ℂ] Joint F}
    (hU : ((p.modes hT referenceAxis_unit).field.particle c q).IsEvolution T U) :
    Obstruction (p.modes hT referenceAxis_unit) T q c U := by
  let d := p.modes hT referenceAxis_unit
  let R := d.field.probe c q
  obtain ⟨_,_,_,_,V,hV,hE,_,hI,hNU,hR⟩ :=
    p.theorem41 hT referenceAxis_unit hq ha haq hc hsmall
  have he := evolution_unique hV hU
  subst V
  have hb := hE.probabilities
  exact ⟨hE,⟨hb.positive,hb.lower,hb.upper,hb.upper.trans_lt (by norm_num)⟩,hE.noRay,
    end_density ((U.norm_map R.e).trans R.en) hE.noRay,
    ⟨fun i => if i then 1 else 0, d.field.vacuum, by
      intro i
      cases i
      · simpa using (show R.e false = 0 from rfl)
      · simpa using (show R.e true = d.field.vacuum from rfl)⟩,
    nonproduct hE.mixed,R.channel_cptp U,hI,hNU,R.no_cptp_recovery hE,hR⟩


/-- Theorem 4.1 for the chosen vacuum and cut interaction.
    The profile is arbitrary in the stated class. The same unitary family
    appears in the fourth-order estimate and every nonrecurrence claim. -/
theorem theorem41_intrinsic (hT : 0 < T) (hq : 0 < q) (ha : 0 < a)
    (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let R := fun c => d.field.probe c q
    let response := T^2*d.weight q
    let cutoff := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt response)
    Shell.IntrinsicLocality hT ∧
    rest T T = rest T 0 ∧ (∀ x : F, free T T x = x) ∧
    (∀ x, freeJoint T q T x = (-1 : ℂ)^q • x) ∧
    (∀ x, density (freeJoint T q T x) = density x) ∧
    (∀ t : ℝ, ∀ m : ℕ, ∀ x : F, P m x = x →
      segal (Shell.basis.repr (d.packet t)) x = d.B t x) ∧
    0 < (q:ℝ)*Real.cos (2*Real.pi*q*a/T)^2 ∧
    (q:ℝ)*Real.cos (2*Real.pi*q*a/T)^2 ≤ response ∧ 0 < cutoff ∧
    ∃ U : ℝ → (Joint F ≃ₗᵢ[ℂ] Joint F),
      (∀ c, (d.field.particle c q).IsEvolution T (U c)) ∧
      (∀ c V, (d.field.particle c q).IsEvolution T V → V = U c) ∧
      (∀ c, (U c : Joint F →L[ℂ] Joint F) ∈ unitary (Joint F →L[ℂ] Joint F)) ∧
      (∀ c, CPTP ((R c).channel (U c))) ∧
      ((fun c => ‖(R c).L (U c (R c).e)‖^2 - c^2*response)
        =O[𝓝[≠] (0:ℝ)] (fun c => c^4)) ∧
      ∀ c, c ≠ 0 → |c| ≤ cutoff → Obstruction d T q c (U c) := by
  let d := p.modes hT referenceAxis_unit
  let Y := fun x : Space => inner (𝕜 := ℝ) x referenceAxis
  have hb := (radial_shell (b := d.weight) p.law (fun x => 2*Real.pi*q*Y x/T)
    (by fun_prop) hT hq ha haq (phase_bound p.law Y hT (p.support _ referenceAxis_unit))
    (radial_weight p.law Y (p.regular hT _ referenceAxis_unit) q)).2
  obtain ⟨U,hU,hO⟩ := p.response_asymptotic hT referenceAxis_unit hq ha haq
  exact ⟨Shell.intrinsic_locality hT,rest_closes T,free_period hT,freeJoint_closes hT q,free_density hT q,
    fun t _ _ hx => d.field_identification t hx, hb.1,hb.2,
    p.radius_positive hT referenceAxis_unit hq ha haq,U,hU,
    fun c _ hv => evolution_unique hv (hU c),fun c => (hilbert_unitary (U c)).1,
    fun c => (d.field.probe c q).channel_cptp (U c),hO,
    fun c hc hs => p.obstruction_of_evolution hT hq ha haq hc hs (hU c)⟩

#print axioms nonproduct
#print axioms obstruction_of_evolution
#print axioms theorem41_intrinsic


/-- A concrete existence statement, with neither a supplied detector profile
    nor a supplied nonzero coupling. Pick half the proven coupling cutoff. -/
theorem theorem41_witness (hT : 0 < T) (hq : 0 < q) :
    ∃ (a : ℝ) (p : Smear a) (c : ℝ) (U : Joint F ≃ₗᵢ[ℂ] Joint F),
      0 < a ∧ a < T/(4*q) ∧ 0 < c ∧
      c ≤ ParticleData.Probe.radius (2*(p.modes hT referenceAxis_unit).G*T)
        (Real.sqrt (T^2*(p.modes hT referenceAxis_unit).weight q)) ∧
      ((p.modes hT referenceAxis_unit).field.particle c q).IsEvolution T U ∧
      Obstruction (p.modes hT referenceAxis_unit) T q c U := by
  have hr : 0 < T/(4*(q:ℝ)) := by positivity
  obtain ⟨a,ha,haq⟩ := exists_between hr
  obtain ⟨p⟩ := smear_exists ha
  let d := p.modes hT referenceAxis_unit
  let b := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt (T^2*d.weight q))
  have hb : 0 < b := p.radius_positive hT referenceAxis_unit hq ha haq
  have hc := half_pos hb
  have hs := (half_lt_self hb).le
  obtain ⟨U,hU⟩ := (d.field.particle (b/2) q).dyson_unitary hT
  exact ⟨a,p,b/2,U,ha,haq,hc,hs,hU,p.obstruction_of_evolution hT hq ha haq hc.ne'
    (by rw [abs_of_pos hc]; exact hs) hU⟩

#print axioms theorem41_witness
end Detector.Boson.Smear
end
