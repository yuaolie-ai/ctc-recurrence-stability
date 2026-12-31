import PeriodFigure
/-! A projective action of the flow circle on one coherent sector.
The chosen representatives need not be continuous across a cut.
The pullback on rays is represented by the given strongly continuous lift. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Symmetry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D B : H → H → Prop} {G V : ℝ → H ≃ₗᵢ[ℂ] H}

def Implements (G : ℝ → H ≃ₗᵢ[ℂ] H) (P N : ℝ) : Prop :=
  ∃ R : AddCircle P → H ≃ₗᵢ[ℂ] H,
    (∀ a b, ∃ z : ℂ, ∀ x, R a (R b x) = z • R (a+b) x) ∧
    ∀ s : ℝ, ∃ z : ℂ, ∀ x, G (s*N) x = z • R (s : AddCircle P) x

theorem endpoint {P N : ℝ} (h : Implements G P N) : Scalar (G (P*N)) := by
  obtain ⟨R,law,ag⟩ := h
  obtain ⟨w,hw⟩ := projective_identity R law
  obtain ⟨z,hz⟩ := ag P
  exact ⟨z*w,fun x => by rw [hz,AddCircle.coe_period,hw,smul_smul]⟩

theorem same_class (u : Autonomous D G) {P N : ℝ}
    (h : Scalar (G (P*N))) (s t : ℝ) (hst : (s : AddCircle P) = (t : AddCircle P)) :
    ∃ z : ℂ, ∀ x, G (s*N) x = z • G (t*N) x := by
  have he : ((s-t:ℝ) : AddCircle P) = 0 := by
    rw [AddCircle.coe_sub,hst,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff P).mp he
  have h' : Scalar (G (n • (P*N))) := (quantum u).zsmul_mem h n
  rw [← smul_mul_assoc,hn] at h'
  obtain ⟨z,hz⟩ := h'
  refine ⟨z,fun x => ?_⟩
  rw [← hz,← u.add,show (s-t)*N+t*N=s*N by ring]

theorem descent (u : Autonomous D G) (P N : ℝ) :
    Implements G P N ↔ Scalar (G (P*N)) := by
  refine ⟨endpoint,fun h => ?_⟩
  have hq : Function.Surjective (fun s : ℝ => (s : AddCircle P)) :=
    QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples P)
  choose r hr using hq
  change ∀ b : AddCircle P, (r b : AddCircle P) = b at hr
  refine ⟨fun a => G (r a*N),?_,fun s => same_class u h s (r (s : AddCircle P))
    (hr _).symm⟩
  intro a b
  obtain ⟨z,hz⟩ := same_class u h (r a + r b) (r (a+b)) (by
    rw [AddCircle.coe_add,hr,hr,hr])
  exact ⟨z,fun x => by rw [← u.add,← add_mul,hz]⟩

theorem divisibility (u : Autonomous D G) (a : H) (ha : ‖a‖=1)
    {p T : ℝ} (hp : IsLeast {t | 0<t ∧ Scalar (G t)} p) (ht : 0<T)
    {m n : ℕ} (hm : 0<m) (eq : (m:ℝ)*T=(n:ℝ)*p) :
    Scalar (G T) ↔ m ∣ n := by
  rw [one_circuit u a ha hp ht]
  have hmp : (0:ℝ)<m := by exact_mod_cast hm
  have hp' : 0<p := hp.1.1
  constructor
  · rintro ⟨k,_,hk⟩
    rw [hk,← mul_assoc] at eq
    have e := (mul_right_cancel₀ hp'.ne' eq).symm
    exact ⟨k,by exact_mod_cast e⟩
  · rintro ⟨k,hk⟩
    rw [hk,Nat.cast_mul,mul_assoc] at eq
    have e := mul_left_cancel₀ hmp.ne' eq
    exact ⟨k,Nat.pos_of_ne_zero (fun h0 => by simp [h0] at e; linarith),e⟩

theorem orbits (u : Autonomous D G) (a : H) (ha : ‖a‖=1)
    {p L P N : ℝ} (hp : IsLeast {t | 0<t ∧ Scalar (G t)} p)
    (ht : 0<L*N) {m : ℕ} (hm : 0<m) (eq : P=(m:ℝ)*L)
    (h : Implements G P N) :
    ∃ n : ℕ, 0<n ∧ (m:ℝ)*(L*N)=(n:ℝ)*p ∧ (Scalar (G (L*N)) ↔ m ∣ n) := by
  have he := endpoint h
  rw [eq,mul_assoc] at he
  obtain ⟨n,hn,hg⟩ := (one_circuit u a ha hp (mul_pos (by exact_mod_cast hm : (0:ℝ)<m) ht)).mp he
  exact ⟨n,hn,hg,divisibility u a ha hp ht hm hg⟩

open Levels Real Detector.Spectral Detector.Resonant Detector.FieldCuts Detector.Autonomy
theorem excluded : ¬ Implements (U (2/3)) (2*π) 1 := by
  rw [descent (dynamics _),mul_one]
  exact Figure.first_two.2.2.2.2.1

theorem realizable (p : ℝ) (hp : 0<p) :
    ∃ E : ℝ, 0<E ∧ IsLeast {t | 0<t ∧ Scalar (U E t)} p := by
  have he : 0<2*π/p := by positivity
  have h := least _ he
  rw [show 2*π/(2*π/p)=p by field_simp] at h
  exact ⟨_,he,h⟩

theorem half_turn :
    Implements (U 1) (2*π) 1 ∧ (∀ x, U 1 (2*π) x = x) ∧
    (∀ x, U 1 π x = pair (x false) (-x true)) ∧
    ¬Scalar (U 1 π) ∧ ⟪U 1 π input,input⟫ = 0 := by
  have h : wave (2*π) 1 = 1 := (wave_turns _ _).mpr ⟨1,by simp⟩
  have hi : wave π 1 = -1 := by simp [wave,Complex.exp_neg,Complex.exp_pi_mul_I]
  refine ⟨(descent (dynamics _) _ _).mpr (by rw [mul_one,scalar_iff];exact h),
    fun x => by rw [apply_U,h,one_mul,pair_split],
    fun x => by rw [apply_U,hi,neg_one_mul],?_,by rw [half_swap,ports.2.2]⟩
  rw [scalar_iff,hi]; norm_num
end Symmetry
end Detector.Periods

#print axioms Detector.Periods.Symmetry.endpoint
#print axioms Detector.Periods.Symmetry.same_class
#print axioms Detector.Periods.Symmetry.descent
#print axioms Detector.Periods.Symmetry.divisibility
#print axioms Detector.Periods.Symmetry.orbits
#print axioms Detector.Periods.Symmetry.excluded
#print axioms Detector.Periods.Symmetry.realizable
#print axioms Detector.Periods.Symmetry.half_turn
