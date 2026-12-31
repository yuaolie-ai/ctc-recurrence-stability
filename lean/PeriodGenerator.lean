import PeriodCovariance
/-! Change of clock and energy origin for possibly unbounded generators.
All generator identities are graph equivalences, including equality of
domains. The positive sign in exp(+ib J) means the generator of V is -J. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Axial
open Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D B : H → H → Prop} {G V : ℝ → H ≃ₗᵢ[ℂ] H}

variable {k c : ℝ}

theorem dilate {f : ℝ → H} {y : H} (k : ℝ) (h : HasDerivAt f y 0) :
    HasDerivAt (fun t => f (k*t)) ((k:ℂ) • y) 0 := by
  have hd : HasDerivAt (fun t => k*t) k 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul k
  have h' : HasDerivAt f y (k*0) := by rwa [mul_zero]
  rw [Complex.coe_smul]
  exact h'.scomp (h := fun t => k*t) 0 hd

theorem translate {f : ℝ → H} {x y : H} (c : ℝ) (hf : f 0 = x)
    (h : HasDerivAt f ((-Complex.I) • y) 0) :
    HasDerivAt (fun t => wave t c • f t)
      ((-Complex.I) • ((c:ℂ) • x + y)) 0 := by
  have hw : wave 0 c = 1 := by simp [wave]
  have hd := (wave_deriv c 0).smul h
  rw [hw,hf,one_smul,one_mul,add_comm,neg_mul, mul_comm (c:ℂ),← neg_mul,
    ← smul_smul,← smul_add] at hd
  exact hd

theorem graph (u : Autonomous D G) (v : Autonomous B V) (hk : k ≠ 0)
    (hh : ∀ t x, G t x = wave t c • V (k*t) x) (x y : H) :
    B x y ↔ D x ((c:ℂ) • x + (k:ℂ) • y) := by
  rw [v.generator,u.generator]
  constructor
  · intro h
    have hd := dilate k h
    rw [smul_comm (k:ℂ) (-Complex.I)] at hd
    have hd' := translate (x := x) c (by rw [mul_zero,v.zero]) hd
    simp only [hh]
    exact hd'
  · intro h
    have hd := translate (-c) (u.zero x) h
    have hf : (fun t => wave t (-c) • G t x) = (fun t => V (k*t) x) := by
      funext t
      rw [hh,smul_smul,mul_comm,Character.inverse,one_smul]
    rw [hf,Complex.ofReal_neg,neg_smul (c:ℂ) x,neg_add_cancel_left] at hd
    have hh' := dilate k⁻¹ hd
    simp only [← mul_assoc,mul_inv_cancel₀ hk,one_mul] at hh'
    rw [smul_comm ((k⁻¹:ℝ) : ℂ) (-Complex.I),smul_smul ((k⁻¹:ℝ) : ℂ) (k:ℂ),← Complex.ofReal_mul,
        inv_mul_cancel₀ hk,Complex.ofReal_one,one_smul] at hh'
    exact hh'

theorem angular {J : H → H → Prop} (u : Autonomous D G)
    (v : Autonomous (fun x y => J x (-y)) V) (hk : k ≠ 0)
    (hh : ∀ t x, G t x = wave t c • V (k*t) x) (x y : H) :
    J x y ↔ D x ((c:ℂ) • x - (k:ℂ) • y) := by
  simpa only [neg_neg, smul_neg, sub_eq_add_neg] using graph u v hk hh x (-y)

theorem domains {J : H → H → Prop} (u : Autonomous D G)
    (v : Autonomous (fun x y => J x (-y)) V) (hk : k ≠ 0)
    (hh : ∀ t x, G t x = wave t c • V (k*t) x) (x : H) :
    (∃ y, J x y) ↔ ∃ z, D x z := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(angular u v hk hh x y).mp hy⟩
  · rintro ⟨z,hz⟩
    refine ⟨(k:ℂ)⁻¹ • ((c:ℂ) • x - z),(angular u v hk hh _ _).mpr ?_⟩
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hk : (k:ℂ) ≠ 0),
        one_smul,sub_sub_cancel]
    exact hz
end Axial
end Detector.Periods

#print axioms Detector.Periods.Axial.dilate
#print axioms Detector.Periods.Axial.translate
#print axioms Detector.Periods.Axial.graph
#print axioms Detector.Periods.Axial.angular
#print axioms Detector.Periods.Axial.domains
