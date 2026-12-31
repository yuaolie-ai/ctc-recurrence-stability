import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Local detector readout, subnormalized Bloch coordinates

A detector block of trace q has the matrix (q I + x X + y Y + z Z)/2.
The coordinates in this file are unnormalized, so both endpoints p=0,1
are included. The field is a spectator in this separate longitudinal model.
-/
noncomputable section
namespace Detector.LocalBloch
set_option maxHeartbeats 1000000

/-- Positivity criterion in the fixed Pauli coordinates. -/
def Ball (q x y z : ℝ) : Prop := x^2 + y^2 + z^2 ≤ q^2

/-- The two eigenvalues (q ± radius)/2 must be nonnegative. -/
theorem ball_spectrum {q x y z : ℝ} (hq : 0 ≤ q) :
    Ball q x y z ↔ 0 ≤ (q - Real.sqrt (x^2 + y^2 + z^2))/2 ∧
                  0 ≤ (q + Real.sqrt (x^2 + y^2 + z^2))/2 := by
  rw [Ball, ← Real.sqrt_le_left hq]
  constructor
  · intro h
    constructor <;> linarith [Real.sqrt_nonneg (x^2 + y^2 + z^2)]
  · rintro ⟨h,_⟩
    linarith

def L (x y z : ℝ) : ℝ := Real.sqrt (x^2+y^2+z^2)
def D (a b c x y z : ℝ) : ℝ := L (a-x) (b-y) (c-z) / 2

theorem Lsq (x y z : ℝ) : (L x y z)^2 = x^2+y^2+z^2 :=
  Real.sq_sqrt (by positivity)
theorem Lnn (x y z : ℝ) : 0 ≤ L x y z := Real.sqrt_nonneg _

theorem Ball.abscissa {q x y z : ℝ} (h : Ball q x y z) (hq : 0 ≤ q) : |x| ≤ q :=
  le_of_sq_le_sq (by rw [sq_abs]; exact (show x^2 ≤ x^2+y^2+z^2 by
    linarith [sq_nonneg y,sq_nonneg z]).trans h) hq

theorem dot_le (a b c x y z : ℝ) :
    a*x+b*y+c*z ≤ L a b c * L x y z := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Lnn _ _ _) (Lnn _ _ _))
  rw [mul_pow,Lsq,Lsq]
  linarith only [sq_nonneg (a*y-b*x),sq_nonneg (a*z-c*x),sq_nonneg (b*z-c*y)]

theorem triangle (a b c x y z : ℝ) :
    L (a+x) (b+y) (c+z) ≤ L a b c + L x y z := by
  refine le_of_sq_le_sq ?_ (add_nonneg (Lnn _ _ _) (Lnn _ _ _))
  rw [Lsq,add_sq (L a b c),Lsq,Lsq]
  linarith only [dot_le a b c x y z]

/-- The radius of half the difference of the two detector Bloch vectors
under the relative phase exp(2 i θ), before normalization by block weight. -/
theorem rotation_residual (θ x y z : ℝ) :
    D (Real.cos (2*θ)*x - Real.sin (2*θ)*y)
      (Real.sin (2*θ)*x + Real.cos (2*θ)*y) z x y z =
      |Real.sin θ| * Real.sqrt (x^2+y^2) := by
  rw [D,div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
  apply (sq_eq_sq₀ (Lnn _ _ _) (by positivity)).mp
  rw [Lsq,mul_pow,mul_pow,sq_abs,Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2)]
  have h : 2-2*Real.cos (2*θ) = 4*Real.sin θ^2 := by
    rw [Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq θ]
  calc
    _ = (Real.sin (2*θ)^2 + Real.cos (2*θ)^2 - 2*Real.cos (2*θ) + 1) * (x^2+y^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; linarith only [congrArg (fun t => t * (x^2+y^2)) h]

/-- (u,v,w) is the on block. The off block is the difference.
The last bound is the residual of the block-diagonal detector state. -/
def Feasible (p s k x y z : ℝ) : Prop :=
  ∃ u v w : ℝ, Ball p u v w ∧ Ball (1-p) (x-u) (y-v) (z-w) ∧
    s * Real.sqrt (u^2+v^2) ≤ k

variable {p s k x y z : ℝ}

theorem exact_iff (hp : 0 ≤ p) (hs : 0 < s) :
    Feasible p s 0 x y z ↔ ∃ w : ℝ, |w| ≤ p ∧ Ball (1-p) x y (z-w) := by
  constructor
  · rintro ⟨u,v,w,hu,ho,he⟩
    have hn : Real.sqrt (u^2+v^2) = 0 :=
      le_antisymm (le_of_mul_le_mul_left (by rwa [mul_zero]) hs) (Real.sqrt_nonneg _)
    have hj := (Real.sqrt_eq_zero (by positivity : 0 ≤ u^2+v^2)).mp hn
    have hx : u = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u,sq_nonneg v])
    have hy : v = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u,sq_nonneg v])
    subst u v
    refine ⟨w,le_of_sq_le_sq ?_ hp,by simpa using ho⟩
    simpa [Ball] using hu
  · rintro ⟨w,hw,ho⟩
    exact ⟨0,0,w,by simpa [Ball] using (sq_le_sq₀ (abs_nonneg w) hp).mpr hw,
      by simpa using ho,by simp⟩

theorem axis_min (hp : 0 ≤ p) (z : ℝ) :
    IsLeast {d : ℝ | ∃ w : ℝ, |w| ≤ p ∧ d = |z-w|} (max (|z|-p) 0) := by
  constructor
  · by_cases h : |z| ≤ p
    · exact ⟨z,h,by simp [max_eq_right (sub_nonpos.mpr h)]⟩
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz] at h ⊢
      exact ⟨p,le_of_eq (abs_of_nonneg hp), (abs_of_nonneg (by linarith : 0 ≤ z-p)).symm⟩
    · rw [abs_of_nonpos hz] at h ⊢
      exact ⟨-p,by rw [abs_neg,abs_of_nonneg hp],by rw [abs_of_nonpos (by linarith : z- -p ≤ 0)]; ring⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact max_le ((sub_le_sub_left hw |z|).trans (abs_sub_abs_le_abs_sub z w)) (abs_nonneg _)

/-- Capsule in all three coordinates, including the collapsed and full balls. -/
theorem capsule (hp : 0 ≤ p) (hs : 0 < s) :
    Feasible p s 0 x y z ↔ Ball (1-p) x y (max (|z|-p) 0) := by
  rw [exact_iff hp hs]
  constructor
  · rintro ⟨w,hw,ho⟩
    have h := (axis_min hp z).2 (show |z-w| ∈ _ from ⟨w,hw,rfl⟩)
    have ht := (sq_le_sq₀ (le_max_right _ _) (abs_nonneg _)).mpr h
    rw [sq_abs] at ht
    exact (add_le_add_left ht _).trans ho
  · intro h
    obtain ⟨w,hw,he⟩ := (axis_min hp z).1
    rw [Ball,he,sq_abs] at h
    exact ⟨w,hw,h⟩

theorem scaled (a b c r : ℝ) (hr : 0 ≤ r) :
    L (r*a) (r*b) (r*c) = r * L a b c := by
  apply (sq_eq_sq₀ (Lnn _ _ _) (mul_nonneg hr (Lnn _ _ _))).mp
  rw [Lsq,mul_pow r (L a b c),Lsq]
  ring

theorem ball_point (a b c r : ℝ) (hr : 0 ≤ r) :
    ∃ x y z : ℝ, Ball r x y z ∧ L (a-x) (b-y) (c-z) = max (L a b c-r) 0 := by
  by_cases h : L a b c ≤ r
  · exact ⟨a,b,c,(Real.sqrt_le_left hr).mp h,
      by rw [max_eq_right (sub_nonpos.mpr h)]; simp [L]⟩
  have hp : 0 < L a b c := lt_of_le_of_lt hr (lt_of_not_ge h)
  let t := r/L a b c
  have ht : 0 ≤ t := div_nonneg hr hp.le
  have hq : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hp).mpr (le_of_not_ge h))
  have he : t*L a b c = r := div_mul_cancel₀ r hp.ne'
  refine ⟨t*a,t*b,t*c,(Real.sqrt_le_left hr).mp ((scaled a b c t ht).trans he).le,?_⟩
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  simp only [show ∀ x : ℝ, x - t*x = (1-t)*x by intro x; ring,scaled a b c _ hq]
  linarith only [he]

/-- The minimum is attained, including targets inside the capsule. -/
theorem local_cost (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 < s) (a b c : ℝ) :
    IsLeast {d : ℝ | ∃ x y z, Feasible p s 0 x y z ∧ d = D a b c x y z}
      (max (L a b (max (|c|-p) 0) - (1-p)) 0 / 2) := by
  constructor
  · obtain ⟨w,hw,he⟩ := (axis_min hp c).1
    obtain ⟨x,y,z,hb,hd⟩ := ball_point a b (c-w) (1-p) (sub_nonneg.mpr hp')
    refine ⟨x,y,z+w,(exact_iff hp hs).mpr ⟨w,hw,by simpa using hb⟩,?_⟩
    have hh : L a b (max (|c|-p) 0) = L a b (c-w) := by rw [L,he,sq_abs]; rfl
    rw [D,hh,← hd,show c-(z+w) = c-w-z by ring]
  · rintro _ ⟨x,y,z,h,rfl⟩
    obtain ⟨w,hw,hb⟩ := (exact_iff hp hs).mp h
    have h1 : L x y (z-w) ≤ 1-p := (Real.sqrt_le_left (sub_nonneg.mpr hp')).mpr hb
    have h2 := (axis_min hp c).2 (show |c-w| ∈ _ from ⟨w,hw,rfl⟩)
    have h3 := (sq_le_sq₀ (le_max_right _ _) (abs_nonneg _)).mpr h2
    rw [sq_abs] at h3
    have h4 : L a b (max (|c|-p) 0) ≤ L a b (c-w) := Real.sqrt_le_sqrt (add_le_add_left h3 _)
    have h5 := triangle (a-x) (b-y) (c-z) x y (z-w)
    rw [sub_add_cancel,sub_add_cancel,show c-z+(z-w) = c-w by ring] at h5
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
    exact max_le (by linarith only [h1,h4,h5]) (Lnn _ _ _)

theorem finite_upper (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 < s)
    (h : Feasible p s k x y z) :
    |x| ≤ 1-p + min p (k/s) := by
  obtain ⟨u,v,w,hu,ho,he⟩ := h
  have h1 := ho.abscissa (sub_nonneg.mpr hp')
  have h2 : |u| ≤ Real.sqrt (u^2+v^2) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg v])
  have h3 : |u| ≤ k/s := h2.trans ((le_div_iff₀ hs).mpr (by rwa [mul_comm]))
  exact (abs_sub_abs_le_abs_sub x u |>.trans h1 |> sub_le_iff_le_add.mp).trans
    (add_le_add_left (le_min (hu.abscissa hp) h3) _)

theorem finite_witness (hp : 0 ≤ p) (hs : 0 < s) (hk : 0 ≤ k) :
    Feasible p s k (1-p+min p (k/s)) 0 0 ∧
    D 1 0 0 (1-p+min p (k/s)) 0 0 = max (p-k/s) 0 / 2 := by
  let m := min p (k/s)
  have hm : 0 ≤ m := le_min hp (div_nonneg hk hs.le)
  have hm' : m ≤ p := min_le_left _ _
  constructor
  · refine ⟨m,0,0,?_,?_,?_⟩
    · simpa [Ball] using (sq_le_sq₀ hm hp).mpr hm'
    · simp [Ball,m]
    · simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq hm]
      rw [mul_comm]
      exact (le_div_iff₀ hs).mp (min_le_right _ _)
  · change L (1-(1-p+m)) (0-0) (0-0) / 2 = _
    rw [show 1-(1-p+m) = p-m by ring]
    simp only [L,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq (sub_nonneg.mpr hm')]
    rcases le_total p (k/s) with h|h
    · simp [m,min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    · rw [max_eq_left (sub_nonneg.mpr h),show m = _ from min_eq_right h]

/-- Both sharp endpoints, for arbitrary nonnegative return tolerance. -/
theorem finite_optima (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 < s) (hk : 0 ≤ k) :
    IsGreatest {r : ℝ | ∃ x y z, Feasible p s k x y z ∧ r = |x|}
      (1-p + min p (k/s)) ∧
    IsLeast {d : ℝ | ∃ x y z, Feasible p s k x y z ∧ d = D 1 0 0 x y z}
      (max (p-k/s) 0 / 2) := by
  obtain ⟨hw,hd⟩ := finite_witness hp hs hk
  have hn : 0 ≤ 1-p + min p (k/s) :=
    add_nonneg (sub_nonneg.mpr hp') (le_min hp (div_nonneg hk hs.le))
  refine ⟨⟨⟨_,_,_,hw,(abs_of_nonneg hn).symm⟩,?_⟩,⟨⟨_,_,_,hw,hd.symm⟩,?_⟩⟩
  · rintro _ ⟨x,y,z,h,rfl⟩
    exact finite_upper hp hp' hs h
  · rintro _ ⟨x,y,z,h,rfl⟩
    have hx := (le_abs_self x).trans ((finite_upper hp hp' hs h).trans
      (add_le_add_left (min_le_right p (k/s)) _))
    have hl : 1-x ≤ L (1-x) (0-y) (0-z) := Real.le_sqrt_of_sq_le (by
      linarith [sq_nonneg (0-y),sq_nonneg (0-z)])
    exact div_le_div_of_nonneg_right
      (max_le (by linarith only [hx,hl]) (Lnn _ _ _)) (by norm_num)

theorem zero_split (p k : ℝ) (hk : 0 ≤ k) :
    Feasible p 0 k 1 0 0 ∧ D 1 0 0 1 0 0 = 0 := by
  exact ⟨⟨p,0,0,by simp [Ball],by simp [Ball],by simpa using hk⟩,by simp [D,L]⟩

#print axioms ball_spectrum
#print axioms local_cost
#print axioms finite_optima
#print axioms zero_split

#print axioms capsule
#print axioms rotation_residual
end Detector.LocalBloch
