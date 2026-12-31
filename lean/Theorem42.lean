import PhaseWitness
import TrialState
import ReturnDistance

/-! A quantitative theorem for separated pairs, valid without any regularity
of the competing density matrices and without bounds on their energy. -/
noncomputable section
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
namespace Detector.Return
open Trial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {a b ψ : H} {U : H ≃ₗᵢ[ℂ] H} {z w : ℂ}

theorem normal_trial (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    NormalState (mixture a b) := by
  refine ⟨mixture_symm a b, Bool, inferInstance, fun _ => 1/2,
    fun i => if i then a else b, fun _ => by norm_num, ?_, ?_, ?_⟩
  · convert hasSum_fintype (fun _ : Bool => (1/2:ℝ)) using 1
    norm_num [Fintype.sum_bool]
  · intro i
    cases i <;> simp [ha,hb]
  · intro v
    convert hasSum_fintype (fun i : Bool => ((1/2:ℝ):ℂ) •
      (⟪(if i then a else b),v⟫ • (if i then a else b))) using 1
    simp [Fintype.sum_bool,mixture_apply,projection_apply,smul_add]

theorem two_sided (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hψ : ‖ψ‖ = 1) (hua : U a = z • a) (hub : U b = w • b) (hne : z ≠ w) :
    (costs ψ U).Nonempty ∧
    ‖⟪a,ψ⟫‖ * ‖⟪b,ψ⟫‖ ≤ gap ψ U ∧
    gap ψ U ≤ 1/2 + ‖ψ - projection a b ψ‖^2 := by
  have hm : distance ψ (mixture a b) ∈ costs ψ U :=
    ⟨mixture a b, normal_trial ha hb, mixture_fixed hua hub, rfl⟩
  refine ⟨⟨_,hm⟩,le_csInf ⟨_,hm⟩ ?_,(csInf_le ⟨0,costs_lower ψ U⟩ hm).trans
    (distance_le (upper_bound ha hb hab hψ))⟩
  rintro _ ⟨σ,hs,hf,rfl⟩
  exact PhaseWitness.lower_bound ha hb hua hub hne hf hs.1 (test_le ψ σ)

theorem quadratic_gap (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hψ : ‖ψ‖ = 1) (hua : U a = z • a) (hub : U b = w • b) (hne : z ≠ w) :
    |gap ψ U - 1/2| ≤ ‖a + b - (Real.sqrt 2 : ℂ) • ψ‖^2 / 2 := by
  obtain ⟨_,h₁,h₂⟩ := two_sided ha hb hab hψ hua hub hne
  exact quadratic_sandwich (residual_sq ha hb hab hψ) (sum_bound ha hb hab hψ) h₁ h₂

/-- Spectral data independent of any state distance. -/
def SplitPair (ψ : H) (W : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ K : ℝ, ∀ᶠ c in 𝓝[≠] (0:ℝ), ∃ (a b : H) (z w : ℂ),
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧ W c a = z • a ∧ W c b = w • b ∧ z ≠ w ∧
    ‖a + b - (Real.sqrt 2 : ℂ) • ψ‖ ≤ K * |c|

def GapLaw (ψ : H) (W : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  (∀ᶠ c in 𝓝[≠] (0:ℝ), (costs ψ (W c)).Nonempty) ∧
  ((fun c => gap ψ (W c) - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)) ∧
  Tendsto (fun c => gap ψ (W c)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2 : ℝ))

theorem theorem42_pair {W : ℝ → H ≃ₗᵢ[ℂ] H} (hψ : ‖ψ‖ = 1) (h : SplitPair ψ W) :
    GapLaw ψ W := by
  obtain ⟨K,hK⟩ := h
  have hh : ∀ᶠ c in 𝓝[≠] (0:ℝ), (costs ψ (W c)).Nonempty ∧
      ‖gap ψ (W c) - 1/2‖ ≤ K^2/2 * ‖c^2‖ := by
    filter_upwards [hK] with c hc
    obtain ⟨a,b,z,w,ha,hb,hab,hua,hub,hne,hr⟩ := hc
    refine ⟨(two_sided ha hb hab hψ hua hub hne).1, ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
    apply (quadratic_gap ha hb hab hψ hua hub hne).trans
    have ht := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rw [mul_pow,sq_abs] at ht
    linarith
  have hO : (fun c => gap ψ (W c) - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2) :=
    IsBigO.of_bound (K^2/2) (hh.mono fun _ hc => hc.2)
  refine ⟨hh.mono fun _ hc => hc.1,hO,?_⟩
  have ht : Tendsto (fun c : ℝ => c^2) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).pow 2
  simpa using (hO.trans_tendsto ht).add (tendsto_const_nhds (x := (1/2:ℝ)))

#print axioms normal_trial
#print axioms two_sided
#print axioms quadratic_gap
#print axioms theorem42_pair
end Detector.Return
