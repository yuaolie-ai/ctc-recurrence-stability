import WeylJets
import WeylLimits
import SegalExp

/-! The second commutator is central. The free energy acts on every
power on the common core and both resulting series converge in norm. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

variable {T S₀ : ℝ} {x y : F} {u g : Coeff Labels}

structure Relations (T : ℝ) (g u : Coeff Labels) (S₀ : ℝ) : Prop where
  free_step : ∀ {x y : F}, Core x → K T x y → K T (gen u x) (gen u y + segal g x)
  central : ∀ {x : F}, Core x → segal g (gen u x) =
    gen u (segal g x) + (2*(S₀:ℂ)) • x

variable (h : Relations T g u S₀)
include h

theorem field_power (hx : Core x) (n : ℕ) :
    segal g (power u x n) =
      power u (segal g x) n + (2*(S₀:ℂ)) • lag (power u x) n := by
  induction n with
  | zero => simp [power,lag]
  | succ n ih =>
    have h₁ := (hx.step g).iterate u n
    have h₂ := lag_core (hx.iterate u) n
    rw [power,h.central (hx.iterate u n),ih,gen_plus u h₁ (h₂.scale _),
      gen_scale u h₂,lag_next u hx n,power,smul_add,add_assoc]

theorem energy_power (hx : Core x) (hk : K T x y) (n : ℕ) :
    K T (power u x n)
      (power u y n + lag (power u (segal g x)) n +
        (S₀:ℂ) • lag (lag (power u x)) n) := by
  have hy : Core y := by
    obtain ⟨m,hx⟩ := hx
    exact ⟨m,hk.preserve hx⟩
  induction n with
  | zero => simpa only [power,lag,smul_zero,add_zero] using hk
  | succ n ih =>
    have h₁ := hy.iterate u n
    have h₂ := lag_core ((hx.step g).iterate u) n
    have h₃ := lag_core (lag_core (hx.iterate u)) n
    have hstep := h.free_step (hx.iterate u n) ih
    rw [gen_plus u (h₁.sum h₂) (h₃.scale _),gen_plus u h₁ h₂,
      gen_scale u h₃,field_power h hx] at hstep
    rw [power,power,lag_next u (hx.step g) n,lag_two u hx n]
    convert hstep using 1
    module

theorem square_core (t : ℝ) (hx : Core x) (hk : K T x y) :
    K T (displacement u t x)
        (displacement u t (y + (t:ℂ) • segal g x + ((t^2*S₀:ℝ):ℂ) • x)) := by
  obtain ⟨m,hm⟩ := hx
  have hs := series u t hm
  have hy := series u t (hk.preserve hm)
  have hg := series u t (segal_raise g hm)
  have total := (hy.add (lag_sum hg)).add ((lag_sum (lag_sum hs)).const_smul (S₀:ℂ))
  have he : displacement u t (y + (t:ℂ) • segal g x + ((t^2*S₀:ℝ):ℂ) • x) =
      displacement u t y + (t:ℂ) • displacement u t (segal g x) +
      (S₀:ℂ) • (t:ℂ) • (t:ℂ) • displacement u t x := by
    simp only [map_add,map_smul,Complex.ofReal_mul,Complex.ofReal_pow]
    module
  rw [he]
  apply K.series _ hs total
  intro n
  have hn := (energy_power h ⟨m,hm⟩ hk n).scale (weight t n)
  rw [smul_add,smul_add,smul_comm (weight t n) (S₀:ℂ)] at hn
  exact hn

#print axioms field_power
#print axioms energy_power
#print axioms square_core
end Detector.Boson.Weyl
