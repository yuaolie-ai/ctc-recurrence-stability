import SegalExpBase
/-! Polynomial identities on the particle-bounded space. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

def Core (x : F) := ∃ m, P m x = x

variable {x y : F}

theorem Core.zero : Core 0 := ⟨0,map_zero _⟩

theorem Core.scale (h : Core x) (z : ℂ) : Core (z • x) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [map_smul,hm]⟩

theorem Core.shared (hx : Core x) (hy : Core y) : ∃ m, P m x = x ∧ P m y = y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨max i j,p_fix.mpr (fun a ha => p_fix.mp hi a ((le_max_left _ _).trans_lt ha)),
    p_fix.mpr (fun a ha => p_fix.mp hj a ((le_max_right _ _).trans_lt ha))⟩

theorem Core.sum (hx : Core x) (hy : Core y) : Core (x+y) := by
  obtain ⟨m,h₁,h₂⟩ := hx.shared hy
  exact ⟨m,by rw [map_add,h₁,h₂]⟩

theorem Core.step (h : Core x) (u : Coeff Labels) : Core (segal u x) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m+1,segal_raise u hm⟩

theorem Core.iterate (h : Core x) (u : Coeff Labels) (n : ℕ) : Core (power u x n) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m+n,power_core u hm n⟩

theorem gen_plus (u : Coeff Labels) (hx : Core x) (hy : Core y) :
    gen u (x+y) = gen u x + gen u y := by
  obtain ⟨m,h₁,h₂⟩ := hx.shared hy
  have h : P m (x+y) = x+y := by rw [map_add,h₁,h₂]
  simp only [gen,segal_core u h,segal_core u h₁,segal_core u h₂,map_add,smul_add]

theorem field_scale (u : Coeff Labels) (hx : Core x) (z : ℂ) :
    segal u (z • x) = z • segal u x := by
  obtain ⟨m,hm⟩ := hx
  have h : P m (z • x) = z • x := by rw [map_smul,hm]
  rw [segal_core u h,segal_core u hm,map_smul]

theorem gen_scale (u : Coeff Labels) (hx : Core x) (z : ℂ) :
    gen u (z • x) = z • gen u x := by
  rw [gen,field_scale u hx,smul_comm,gen]

def lag (v : ℕ → F) : ℕ → F
  | 0 => 0
  | n+1 => ((n+1:ℕ):ℂ) • v n

theorem lag_core {v : ℕ → F} (h : ∀ n, Core (v n)) (n : ℕ) :
    Core (lag v n) := by
  cases n with
  | zero => exact Core.zero
  | succ n => exact (h n).scale _

theorem gen_zero (u : Coeff Labels) : gen u 0 = 0 := by
  simp only [gen,segal_core u (map_zero (P 0 : F →L[ℂ] F)),map_zero,smul_zero]

theorem lag_next (u : Coeff Labels) (hx : Core x) (n : ℕ) :
    lag (power u x) (n+1) = gen u (lag (power u x) n) + power u x n := by
  cases n with
  | zero => simp [lag,gen_zero]
  | succ n =>
    rw [lag,lag,gen_scale u (hx.iterate u n),Nat.cast_succ (n+1),add_smul,one_smul]
    rfl

theorem lag_two (u : Coeff Labels) (hx : Core x) (n : ℕ) :
    lag (lag (power u x)) (n+1) =
      gen u (lag (lag (power u x)) n) + (2:ℂ) • lag (power u x) n := by
  cases n with
  | zero => simp [lag,gen_zero]
  | succ n =>
    change ((n+1+1:ℕ):ℂ) • lag (power u x) (n+1) =
      gen u (((n+1:ℕ):ℂ) • lag (power u x) n) + (2:ℂ) • lag (power u x) (n+1)
    have he := eq_sub_of_add_eq (lag_next u hx n).symm
    rw [gen_scale u (lag_core (hx.iterate u) n),he,lag]
    push_cast
    module

theorem lag_sum {v : ℕ → F} {t : ℝ} {w : F}
    (hs : HasSum (fun n => weight t n • v n) w) :
    HasSum (fun n => weight t n • lag v n) ((t:ℂ) • w) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,lag,smul_zero,sub_zero]
  apply (hs.const_smul (t:ℂ)).congr_fun
  intro n
  rw [lag,smul_smul,smul_smul]
  congr 1
  unfold weight
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hf : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Nat.cast_succ] at hn ⊢
  field_simp
  ring

#print axioms gen_plus
#print axioms gen_scale
#print axioms lag_next
#print axioms lag_two
#print axioms lag_sum
end Detector.Boson.Weyl
