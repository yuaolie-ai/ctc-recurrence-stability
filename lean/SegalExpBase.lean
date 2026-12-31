import CompactTime

/-! The exponential of the skew Segal generator on the
particle-bounded core of the compact-time Fock space. -/
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
open scoped ComplexInnerProductSpace

def gen (k : Coeff Labels) (x : F) : F := -Complex.I • segal k x

def power (k : Coeff Labels) (x : F) : ℕ → F
  | 0 => x
  | n+1 => gen k (power k x n)

def weight (t : ℝ) (n : ℕ) : ℂ := (t:ℂ)^n / (n.factorial:ℂ)

theorem gen_core (k : Coeff Labels) {m : ℕ} {x : F} (hx : P m x = x) :
    P (m+1) (gen k x) = gen k x := by
  simp only [gen,map_smul,segal_raise k hx]

theorem power_core (k : Coeff Labels) {m : ℕ} {x : F} (hx : P m x = x) (n : ℕ) :
    P (m+n) (power k x n) = power k x n := by
  induction n with
  | zero => exact hx
  | succ n ih => exact gen_core k ih

#print axioms gen_core
#print axioms power_core
end Detector.Boson.Weyl
