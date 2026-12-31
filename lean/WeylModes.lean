import CompactTime

/-! The maximal diagonal free-boson graph in occupation coordinates. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Boson.Weyl

def K (T : ℝ) (x y : F) : Prop :=
  ∀ a : Occ Shell.Labels, y a = ((2 * Real.pi * (energy a:ℝ) / T:ℝ):ℂ) * x a

theorem K.preserve {T : ℝ} {x y : F} {m : ℕ} (h : K T x y)
    (hx : P m x = x) : P m y = y := by
  apply p_fix.mpr
  intro a ha
  rw [h a,p_fix.mp hx a ha,mul_zero]

theorem K.unique {T : ℝ} {x y z : F} (h : K T x y) (h' : K T x z) : y = z := by
  apply lp.ext
  funext a
  rw [h a,h' a]

#print axioms K.preserve
#print axioms K.unique
end Detector.Boson.Weyl
