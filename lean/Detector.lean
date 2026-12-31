import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Choose
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Theorem 4.1. Dyson evolution and endpoint consistency

Companion to “Free recurrence and interacting endpoint consistency on a closed
timelike orbit”. Lean 4.19.0 and Mathlib at the revision in lakefile.toml.

Main results in the namespace Detector
* ParticleData.absolute and ParticleData.dyson_unitary give the norm-convergent
  Dyson series on the core and the two-sided strong limit on the whole space.
* ParticleData.Probe.theorem41 joins the radial shell bound, frequency selection,
  evolution, transition estimates, and reduced and joint endpoint tests.
* ParticleData.Probe.no_positive_left_inverse and no_conjugation apply to
  the linear channel written in energy-basis coordinates.

ParticleData, Probe and Probe.Spectrum record the model assumptions. The
quotient field state and a concrete Fock representation are outside this file.
DysonTerms, FlipLimit and RecoveryTest are intermediate interfaces. They
are discharged below for the analytic and qubit models.
-/

/-!
Discrete shell selection in (3.5)–(3.6). The input from Fourier analysis is
the squared modulus of the constant switch's transform at integer harmonics.
The analytic proof of the weight appears below in full_period_integral.
-/

namespace Detector

variable {K : Type*} [Field K]

/-- Squared Fourier weight for an integer harmonic of a full period. -/
def fullPeriodWeight (T : K) (m : ℤ) : K := if m = 0 then T ^ 2 else 0

/-- Vacuum shells 1 through N, with no zero-frequency mode. -/
def shells (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).erase 0

def excitation (T : K) (b : ℕ → K) (q N : ℕ) : K :=
  ∑ n ∈ shells N, b n * fullPeriodWeight T ((q : ℤ) + n)

def emission (T : K) (b : ℕ → K) (q N : ℕ) : K :=
  ∑ n ∈ shells N, b n * fullPeriodWeight T ((n : ℤ) - q)

theorem excitation_zero (T : K) (b : ℕ → K) (q N : ℕ) :
    excitation T b q N = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have hn0 := (Finset.mem_erase.mp hn).1
  have h : (q : ℤ) + n ≠ 0 := by omega
  simp [fullPeriodWeight, h]

theorem emission_single (T : K) (b : ℕ → K) {q N : ℕ} (hq : 0 < q) (hN : q ≤ N) :
    emission T b q N = T ^ 2 * b q := by
  have hmem : q ∈ shells N :=
    Finset.mem_erase.mpr ⟨hq.ne', Finset.mem_range.mpr (by omega)⟩
  unfold emission
  rw [Finset.sum_eq_single_of_mem q hmem]
  · simp [fullPeriodWeight, mul_comm]
  · intro n _ hn
    have h : (n : ℤ) - q ≠ 0 := by omega
    simp [fullPeriodWeight, h]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Both vacuum responses are independent of the cutoff once it includes q. -/
theorem shell_selection {q N : ℕ} {T : K} {b : ℕ → K}
    (hq : 0 < q) (hN : q ≤ N) (hT : 0 < T) (hb : 0 < b q) :
    excitation T b q N = 0 ∧ emission T b q N = T ^ 2 * b q ∧ 0 < T ^ 2 * b q :=
  ⟨excitation_zero T b q N, emission_single T b hq hN, mul_pos (pow_pos hT 2) hb⟩

#print axioms shell_selection

end Detector

/-!
The scalar comparison sequence in the vacuum Dyson estimate, Eqs. (4.6)–(4.8).
The recurrence describes tₙ = zⁿ / √(n!) without depending on a square-root API.
The analytic majorant later supplies these terms and their convergence.
-/
namespace Detector

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Squared recurrence for the nonnegative majorant, including order zero. -/
structure DysonTerms (z : K) (t : ℕ → K) : Prop where
  initial : t 0 = 1
  nonneg : ∀ n, 0 ≤ t n
  step : ∀ n : ℕ, ((n : K) + 1) * t (n + 1) ^ 2 = z ^ 2 * t n ^ 2

/-- Sum of the first n entries, starting with index zero. -/
def partialSum (f : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 => partialSum f n + f n

/-- Two-sided epsilon definition of convergence of partial sums to L. -/
def PartialLimit (f : ℕ → K) (L : K) : Prop :=
  ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    L - ε < partialSum f n ∧ partialSum f n < L + ε

private theorem limit_upper {f : ℕ → K} {L B : K}
    (hL : PartialLimit f L) (hB : ∀ n, partialSum f n ≤ B) : L ≤ B := by
  by_contra! h
  obtain ⟨N, hN⟩ := hL (L - B) (sub_pos.mpr h)
  linarith only [(hN N le_rfl).1, hB N]

/-- A geometric comparison bound with no appeal to completeness of the field. -/
theorem geometric_partial {f : ℕ → K} {r : K} (hr : 0 ≤ r)
    (hf : ∀ n, 0 ≤ f n) (hstep : ∀ n, r * f (n+1) ≤ f n) (n : ℕ) :
    (r - 1) * partialSum f n ≤ r * f 0 := by
  have h : (r - 1) * partialSum f n + r * f n ≤ r * f 0 := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      rw [partialSum]
      linarith only [ih, hstep n]
  linarith only [h, mul_nonneg hr (hf n)]

private theorem first_term {z : K} {t : ℕ → K} (hz : 0 ≤ z)
    (ht : DysonTerms z t) : t 1 = z := by
  apply (sq_eq_sq₀ (ht.nonneg 1) hz).mp
  simpa [ht.initial] using ht.step 0

private theorem third_term {z s : K} {t : ℕ → K}
    (hz : 0 ≤ z) (hs : 0 < s) (hs2 : s ^ 2 = 6)
    (ht : DysonTerms z t) : s * t 3 = z ^ 3 := by
  apply (sq_eq_sq₀ (mul_nonneg hs.le (ht.nonneg 3)) (pow_nonneg hz 3)).mp
  have h2 := ht.step 1
  have h3 := ht.step 2
  rw [first_term hz ht] at h2
  norm_num at h2 h3
  rw [mul_pow, hs2]
  linarith only [h3, congrArg (fun x => z ^ 2 * x) h2]

/-- Bound each finite truncation of the series starting at order three. -/
theorem dyson_tail_partial {z s : K} {t : ℕ → K}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 < s) (hs2 : s ^ 2 = 6)
    (ht : DysonTerms z t) (n : ℕ) :
    partialSum (fun k => t (k+3)) n ≤ 2 * z ^ 3 / s := by
  have hstep : ∀ k : ℕ, 2 * t (k + 1 + 3) ≤ t (k + 3) := by
    intro k
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (ht.nonneg _)) (ht.nonneg _)).mp
    have h := ht.step (k + 3)
    norm_num at h
    have hz2 : z ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hz hz1 2
    have hk := mul_nonneg (Nat.cast_nonneg (α := K) k) (sq_nonneg (t (k + 3 + 1)))
    linarith only [h, hk, mul_le_mul_of_nonneg_right hz2 (sq_nonneg (t (k + 3)))]
  have hb := geometric_partial (r := (2 : K)) (by norm_num)
    (f := fun k => t (k + 3)) (fun k => ht.nonneg _) hstep n
  have hpartial : partialSum (fun k => t (k+3)) n ≤ 2 * t 3 := by
    linarith only [hb]
  apply le_trans hpartial
  apply le_of_mul_le_mul_right _ hs
  rw [div_mul_cancel₀ _ hs.ne']
  linarith only [third_term hz hs hs2 ht]

/-- The bound in Eq. (4.8) at any existing limit of the tail sums. -/
theorem dyson_tail_le {z s L : K} {t : ℕ → K}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 < s) (hs2 : s ^ 2 = 6)
    (ht : DysonTerms z t) (hL : PartialLimit (fun n => t (n+3)) L) :
    L ≤ 2 * z ^ 3 / s :=
  limit_upper hL (dyson_tail_partial hz hz1 hs hs2 ht)

/-- All positive orders, including the first, for z ≤ 1/3. -/
theorem dyson_full_partial {z : K} {t : ℕ → K}
    (hz : 0 ≤ z) (hz3 : 3 * z ≤ 1) (ht : DysonTerms z t) (n : ℕ) :
    partialSum (fun k => t (k+1)) n ≤ 1 / 2 := by
  have hstep : ∀ k : ℕ, 3 * t (k + 1 + 1) ≤ t (k + 1) := by
    intro k
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (ht.nonneg _)) (ht.nonneg _)).mp
    have h := ht.step (k + 1)
    norm_num at h
    have hz2 : (3*z) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg (by norm_num) hz) hz3 2
    have hk := mul_nonneg (Nat.cast_nonneg (α := K) (k+1)) (sq_nonneg (t (k + 1 + 1)))
    norm_num at hk
    linarith only [h, hk, mul_le_mul_of_nonneg_right hz2 (sq_nonneg (t (k + 1)))]
  have hb := geometric_partial (r := (3 : K)) (by norm_num)
    (f := fun k => t (k + 1)) (fun k => ht.nonneg _) hstep n
  apply le_of_mul_le_mul_right _ (by norm_num : (0 : K) < 2)
  rw [div_mul_cancel₀ _ (by norm_num : (2 : K) ≠ 0)]
  linarith only [hb, first_term hz ht, hz3]

/-- At the paper's weak-coupling threshold the total norm majorant is at most 1/2. -/
theorem dyson_full_le {z L : K} {t : ℕ → K}
    (hz : 0 ≤ z) (hz3 : 3 * z ≤ 1) (ht : DysonTerms z t)
    (hL : PartialLimit (fun n => t (n+1)) L) : L ≤ 1 / 2 :=
  limit_upper hL (dyson_full_partial hz hz3 ht)

#print axioms dyson_tail_le
#print axioms dyson_full_le

end Detector

/-!
The scalar estimates (4.2), (4.3), (4.9), (4.10).
The argument works in every linearly ordered field with the specified roots.
For the paper take K = ℝ, c = λ, r = √F, s = √6 and d = √(sr/(4A³)).
The scalar m denotes the norm of the exact flip amplitude.
-/

namespace Detector

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A c r s d m F : K}

/-- The threshold controls both the full sum and the error relative to the
    leading amplitude. The two square roots involving F are encoded by
    nonnegative scalars r and d in the combined theorem. -/
theorem threshold (hA : 0 < A) (hs : 0 < s)
    (hd : d ^ 2 = s * r / (4 * A ^ 3))
    (hsmall : |c| ≤ min (1 / (3 * A)) d) :
    3 * (A * |c|) ≤ 1 ∧ 2 * (A * |c|) ^ 3 / s ≤ |c| * r / 2 := by
  obtain ⟨h1, h2⟩ := le_min_iff.mp hsmall
  have h3 := (le_div_iff₀ (mul_pos (by norm_num : (0 : K) < 3) hA)).mp h1
  have h4 : |c| ^ 2 ≤ d ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg c) h2
  rw [hd] at h4
  have h5 := (le_div_iff₀ (mul_pos (by norm_num : (0 : K) < 4) (pow_pos hA 3))).mp h4
  constructor
  · linarith only [h3]
  · apply (div_le_iff₀ hs).mpr
    linarith only [mul_le_mul_of_nonneg_left h5 (abs_nonneg c)]

/-- Squaring a controlled amplitude. This uses the norm error after the
    reverse triangle inequality. -/
theorem square_error {x y D : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x - y| ≤ D) :
    |x ^ 2 - y ^ 2| ≤ 2 * y * D + D ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hlow := mul_le_mul_of_nonneg_left hl hy
  have hupp := mul_self_le_mul_self hx (show x ≤ y + D by linarith only [hu])
  apply abs_le.mpr
  constructor
  · linarith only [hlow, sq_nonneg (x - y), sq_nonneg D]
  · linarith only [hupp]

theorem prob_upper (hm : 0 ≤ m) (hm1 : m ≤ 1 / 2) : m ^ 2 ≤ 1 / 4 := by
  linarith only [mul_self_le_mul_self hm hm1]

private theorem lead_sq (hr2 : r ^ 2 = F) : (|c| * r) ^ 2 = c ^ 2 * F := by
  have heq : |c| ^ 2 = c ^ 2 := by
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_sq]
  rw [mul_pow, hr2, heq]

/-- The non-cancellation step in (4.9), including the sign condition. -/
theorem prob_lower (hc : c ≠ 0) (hF : 0 < F) (hr : 0 ≤ r) (hr2 : r ^ 2 = F)
    (err : |m - |c| * r| ≤ |c| * r / 2) :
    0 < c ^ 2 * F / 4 ∧ c ^ 2 * F / 4 ≤ m ^ 2 := by
  have hpos : 0 < |c| * r := by
    apply mul_pos (abs_pos.mpr hc)
    by_contra! h
    have : r = 0 := le_antisymm h hr
    rw [this, zero_pow (by decide)] at hr2
    exact (ne_of_gt hF) hr2.symm
  have hhalf : |c| * r / 2 ≤ m := by linarith only [(abs_le.mp err).1]
  have hhalfpos : 0 < |c| * r / 2 := by linarith only [hpos]
  rw [← lead_sq hr2]
  constructor
  · linarith only [pow_pos hpos 2]
  · linarith only [mul_self_le_mul_self hhalfpos.le hhalf]

/-- The explicit bound (4.10) retains the fourth- and sixth-order terms. -/
theorem population_remainder (hs : 0 < s) (hs2 : s ^ 2 = 6)
    (hr : 0 ≤ r) (hr2 : r ^ 2 = F) (hm : 0 ≤ m)
    (err : |m - |c| * r| ≤ 2 * (A * |c|) ^ 3 / s) :
    |m ^ 2 - c ^ 2 * F| ≤
      (4 * A ^ 3 * r / s) * |c| ^ 4 + (2 * A ^ 6 / 3) * |c| ^ 6 := by
  let D := 2 * (A * |c|) ^ 3 / s
  have hcancel : D * s = 2 * (A * |c|) ^ 3 := div_mul_cancel₀ _ hs.ne'
  have h6 : D ^ 2 * 6 = 4 * A ^ 6 * |c| ^ 6 := by
    calc
      _ = (D * s) ^ 2 := by rw [mul_pow, hs2]
      _ = _ := by rw [hcancel]; ring
  have hD : D ^ 2 = (2 * A ^ 6 / 3) * |c| ^ 6 := by linarith only [h6]
  have hlin : 2 * (|c| * r) * D = (4 * A ^ 3 * r / s) * |c| ^ 4 := by
    unfold D
    ring
  rw [← lead_sq hr2, ← hD, ← hlin]
  exact square_error hm (mul_nonneg (abs_nonneg c) hr) err

#print axioms threshold
#print axioms prob_lower
#print axioms prob_upper
#print axioms population_remainder

end Detector

/-!
For diagonal energy outputs, the excited-outcome probability after a fixed
recovery is affine in the input populations. Let a and b denote this probability
on the ground and excited projectors. Only a ≥ 0 and b ≤ 1 are needed below.
No representation of quantum channels or trace norms is assumed in this file.
-/

namespace Detector

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u p a b : K}

/-- The two energy-test errors sum to at least the sum of the flip probabilities. -/
theorem recovery_error_sum (hu : u ≤ 1 / 4) (hp : p ≤ 1 / 4)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    u + p ≤ ((1 - u) * a + u * b) + (1 - (p * a + (1 - p) * b)) := by
  have hs : 0 ≤ 1 - u - p := by linarith
  have hr : 0 ≤ a + 1 - b := by linarith
  linarith only [mul_nonneg hs hr]

/-- The larger binary measurement error is at least (u+p)/2. -/
theorem recovery_error (hu : u ≤ 1 / 4) (hp : p ≤ 1 / 4)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    (u + p) / 2 ≤ max ((1 - u) * a + u * b) (1 - (p * a + (1 - p) * b)) := by
  have h := recovery_error_sum hu hp ha hb
  generalize (1 - u) * a + u * b = x at *
  generalize 1 - (p * a + (1 - p) * b) = y at *
  linarith only [h, le_max_left x y, le_max_right x y]

/-- A common detector-only recovery cannot restore both energy inputs. -/
theorem no_simultaneous_recovery (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4)
    (hp0 : 0 < p) (hp : p ≤ 1 / 4) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ¬ ((1 - u) * a + u * b = 0 ∧ p * a + (1 - p) * b = 1) := by
  rintro ⟨hg, he⟩
  linarith only [hu0, hp0, hg, he, recovery_error_sum hu hp ha hb]

variable {S : Type*}

/-- On the diagonal segment σ(t), t is the excited population. The energy
    readout E after recovery R is affine there. R may produce coherences. -/
structure RecoveryTest (σ : K → S) (E : S → K) (R : S → S) : Prop where
  ground : E (σ 0) = 0
  excited : E (σ 1) = 1
  lower : 0 ≤ E (R (σ 0))
  upper : E (R (σ 1)) ≤ 1
  affine : ∀ t : K, 0 ≤ t → t ≤ 1 →
    E (R (σ t)) = (1 - t) * E (R (σ 0)) + t * E (R (σ 1))

/-- Two diagonal outputs rule out a left inverse meeting the readout test. -/
theorem no_affine_left_inverse {σ : K → S} {E : S → K} {R Φ : S → S}
    (h : RecoveryTest σ E R)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hp0 : 0 < p) (hp : p ≤ 1 / 4)
    (hg : Φ (σ 0) = σ u) (he : Φ (σ 1) = σ (1 - p)) :
    ¬ Function.LeftInverse R Φ := by
  intro hinv
  have h0 := h.affine u hu0 (by linarith only [hu])
  have h1 := h.affine (1 - p) (by linarith only [hp]) (by linarith only [hp0])
  rw [← hg, hinv (σ 0), h.ground] at h0
  rw [← he, hinv (σ 1), h.excited, sub_sub_cancel] at h1
  exact no_simultaneous_recovery hu0 hu hp0 hp h.lower h.upper ⟨h0.symm, h1.symm⟩

#print axioms recovery_error_sum
#print axioms recovery_error
#print axioms no_simultaneous_recovery
#print axioms no_affine_left_inverse

end Detector

/-!
Pass from the bounds on individual vacuum Dyson coefficients to actual flip
probabilities. This section uses convergence of the amplitude norms supplied
by the operator argument. No limit of the majorant series is required here.
-/

namespace Detector

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- x n is the norm of the flip amplitude through Dyson order n+2.
    At order two only the first order survives. The increment bound is
    the scalar consequence of the reverse triangle inequality and (4.6).
    The last field states convergence to the norm m of the exact amplitude. -/
structure FlipLimit (t : ℕ → K) (lead m : K) (x : ℕ → K) : Prop where
  nonneg : 0 ≤ m
  first : x 0 = lead
  first_bound : x 0 ≤ t 1
  step : ∀ n, |x (n+1) - x n| ≤ t (n+3)
  converges : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |x n - m| < ε

/-- First bound each truncated amplitude by telescoping, then pass to its limit. -/
theorem flip_control {t x : ℕ → K} {z s lead m : K}
    (hz : 0 ≤ z) (hz3 : 3 * z ≤ 1) (hs : 0 < s) (hs2 : s ^ 2 = 6)
    (ht : DysonTerms z t) (h : FlipLimit t lead m x) :
    |m - lead| ≤ 2 * z ^ 3 / s ∧ m ≤ 1 / 2 := by
  have finite (n : ℕ) :
      |x n - lead| ≤ partialSum (fun k => t (k+3)) n ∧
      x n ≤ partialSum (fun k => t (k+1)) (n+2) := by
    induction n with
    | zero =>
      constructor
      · simp [h.first, partialSum]
      · change x 0 ≤ partialSum (fun k => t (k+1)) 2
        simpa [partialSum] using
          (show x 0 ≤ t 1 + t 2 by linarith only [h.first_bound, ht.nonneg 2])
    | succ n ih =>
      obtain ⟨hl, hu⟩ := abs_le.mp (h.step n)
      constructor
      · rw [partialSum]
        obtain ⟨hL, hU⟩ := abs_le.mp ih.1
        apply abs_le.mpr
        constructor
        · linarith only [hl, hL]
        · linarith only [hu, hU]
      · change x (n+1) ≤ partialSum (fun k => t (k+1)) (n+2) + t (n+3)
        linarith only [ih.2, hu]
  have tail (n : ℕ) := (finite n).1.trans
    (dyson_tail_partial hz (by linarith only [hz3]) hs hs2 ht n)
  have full (n : ℕ) := (finite n).2.trans (dyson_full_partial hz hz3 ht (n+2))
  let B := 2 * z ^ 3 / s
  constructor
  · apply abs_le.mpr
    constructor
    · by_contra! hc
      obtain ⟨N, hN⟩ := h.converges (-B - (m - lead)) (sub_pos.mpr hc)
      have hstrict := lt_of_le_of_lt (le_abs_self _) (hN N le_rfl)
      unfold B at hstrict
      linarith only [hstrict, (abs_le.mp (tail N)).1]
    · by_contra! hc
      obtain ⟨N, hN⟩ := h.converges ((m - lead) - B) (sub_pos.mpr hc)
      have hstrict := lt_of_le_of_lt (neg_le_abs _) (hN N le_rfl)
      unfold B at hstrict
      linarith only [hstrict, (abs_le.mp (tail N)).2]
  · by_contra! hc
    obtain ⟨N, hN⟩ := h.converges (m - 1/2) (sub_pos.mpr hc)
    have hstrict := lt_of_le_of_lt (neg_le_abs _) (hN N le_rfl)
    linarith only [hstrict, full N]

/-- p and u stand for the emission and excitation probabilities p₋ and p₊. -/
structure ProbabilityBounds (p u c F A r s : K) : Prop where
  positive : 0 < c ^ 2 * F / 4
  lower : c ^ 2 * F / 4 ≤ p
  upper : p ≤ 1 / 4
  excitation_nonneg : 0 ≤ u
  excitation_upper : u ≤ 1 / 4
  remainder : |p - c ^ 2 * F| ≤
    (4 * A ^ 3 * r / s) * |c| ^ 4 + (2 * A ^ 6 / 3) * |c| ^ 6

/-- Conditional quantitative core of Theorem 4.1.

    m and w are exact norms for emission and excitation. The shell identities
    fix their leading coefficients at any cutoff containing q. The analytic
    assumptions on Dyson coefficients and their limits are visible in FlipLimit.
    Here s, r, d encode the roots in the paper's coupling threshold. -/
theorem theorem41_bounds {q N : ℕ} {b t x y : ℕ → K}
    {T A c r v s d m w : K}
    (hq : 0 < q) (hN : q ≤ N) (hT : 0 < T) (hb : 0 < b q)
    (hA : 0 < A) (hs : 0 < s) (hs2 : s ^ 2 = 6)
    (hr : 0 ≤ r) (hr2 : r ^ 2 = emission T b q N)
    (hv2 : v ^ 2 = excitation T b q N)
    (hd : d ^ 2 = s * r / (4 * A ^ 3))
    (hc : c ≠ 0) (hsmall : |c| ≤ min (1 / (3 * A)) d)
    (ht : DysonTerms (A * |c|) t)
    (hm : FlipLimit t (|c| * r) m x) (hw : FlipLimit t (|c| * v) w y) :
    ProbabilityBounds (m ^ 2) (w ^ 2) c (T ^ 2 * b q) A r s ∧
    w ≤ 2 * (A * |c|) ^ 3 / s := by
  obtain ⟨hexc, hemi, hF⟩ := shell_selection hq hN hT hb
  have hrF := hr2.trans hemi
  have hv : v = 0 := by
    have hz : v ^ 2 = 0 := hv2.trans hexc
    exact (sq_eq_zero_iff.mp hz)
  obtain ⟨hz3, htail⟩ := threshold hA hs hd hsmall
  have hz := mul_nonneg hA.le (abs_nonneg c)
  obtain ⟨em, um⟩ := flip_control hz hz3 hs hs2 ht hm
  obtain ⟨ew, uw⟩ := flip_control hz hz3 hs hs2 ht hw
  obtain ⟨hpos, hlow⟩ := prob_lower hc hF hr hrF (em.trans htail)
  refine ⟨⟨hpos, hlow, prob_upper hm.nonneg um, sq_nonneg w, prob_upper hw.nonneg uw,
    population_remainder hs hs2 hr hrF hm.nonneg em⟩, ?_⟩
  simpa only [hv, mul_zero, sub_zero, abs_of_nonneg hw.nonneg] using ew

/-- A positive downward transition distinguishes the initial and final
    joint states using just one detector measurement. -/
theorem endpoint_mismatch {J : Type*} {j₀ jT : J}
    {p u c F A r s : K} (bound : ProbabilityBounds p u c F A r s)
    (excited : J → K) (initial : excited j₀ = 1) (final : excited jT = 1 - p) :
    jT ≠ j₀ := by
  intro h
  rw [h, initial] at final
  linarith only [bound.positive, bound.lower, final]

#print axioms flip_control
#print axioms theorem41_bounds
#print axioms endpoint_mismatch

/-- The scalar estimate also rules out a detector-only left inverse whenever
    the two diagonal output identities and the affine recovery law are supplied.
    Here σ x denotes a detector state of excited population x. -/
theorem incompatible_recovery {S : Type*} {σ : K → S} {E : S → K} {Φ R : S → S}
    {p u c F A r s : K} (bound : ProbabilityBounds p u c F A r s)
    (h : RecoveryTest σ E R) (hg : Φ (σ 0) = σ u) (he : Φ (σ 1) = σ (1 - p)) :
    ¬ Function.LeftInverse R Φ :=
  no_affine_left_inverse h bound.excitation_nonneg bound.excitation_upper
    (lt_of_lt_of_le bound.positive bound.lower) bound.upper hg he

#print axioms incompatible_recovery

end Detector

/-!
Convergence of the cutoff expansions on individual vectors. For an evolution
through a finite particle sector, the stabilisation hypothesis follows once
the cutoff exceeds the initial sector index plus the Dyson order.
-/
namespace Detector

open Filter Topology

/-- Absolute convergence and the limit of the cutoff sums. The summable
    majorant must be independent of the cutoff, but may depend on the input. -/
theorem cutoff_convergence {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (w : ℕ → ℝ) (hw : Summable w) (a : ℕ → E) (b : ℕ → ℕ → E) (u : ℕ → E)
    (hb : ∀ M k, ‖b M k‖ ≤ w k)
    (hst : ∀ k, ∀ᶠ M in atTop, b M k = a k)
    (hu : ∀ M, HasSum (b M) (u M)) :
    Summable (fun k => ‖a k‖) ∧ Summable a ∧ Tendsto u atTop (𝓝 (∑' k, a k)) := by
  have ha (k : ℕ) : ‖a k‖ ≤ w k := by
    obtain ⟨M, hM⟩ := (hst k).exists
    rw [← hM]
    exact hb M k
  have habs : Summable (fun k => ‖a k‖) := by
    apply Summable.of_norm_bounded w hw
    intro k
    simpa only [norm_norm] using ha k
  have hk (k : ℕ) : Tendsto (fun M => b M k) atTop (𝓝 (a k)) :=
    tendsto_const_nhds.congr' ((hst k).mono fun _ h => h.symm)
  have ht := tendsto_tsum_of_dominated_convergence (f := b) hw hk (Eventually.of_forall hb)
  exact ⟨habs, habs.of_norm, ht.congr (fun M => (hu M).tsum_eq)⟩

#print axioms cutoff_convergence

section Bounded

open scoped ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
variable {T : ℝ}

/-- The norm of each strong solution of a skew evolution is constant.
    Derivatives are taken within the closed interval, including one-sided
    derivatives at its endpoints. -/
theorem skew_norm_const (hT : 0 < T) (G : ℝ → E →L[ℂ] E)
    (skew : ∀ t ∈ Set.Icc 0 T, ∀ x, ⟪x, G t x⟫ + ⟪G t x, x⟫ = 0)
    (f : ℝ → E)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (G t (f t)) (Set.Icc 0 T) t) :
    ‖f T‖ = ‖f 0‖ := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivWithinAt (fun s => ⟪f s, f s⟫) (0 : ℂ) (Set.Icc 0 T) t := by
    have h := (hf t ht).inner ℂ (hf t ht)
    rw [skew t ht] at h
    exact h
  have hsub := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℂ)) (C := 0) hd (fun _ _ => by simp)
    (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le)
  have he : ⟪f T, f T⟫ = ⟪f 0, f 0⟫ := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hsub
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (f T), norm_eq_sqrt_re_inner (𝕜 := ℂ) (f 0), he]

/-- A forward initial-value family and a terminal-value family solve the
    same skew equation. The endpoint maps are inverse isometries. No
    surjectivity or unitarity of either family is assumed. -/
theorem cutoff_unitary (hT : 0 < T) (G : ℝ → E →L[ℂ] E)
    (U V : ℝ → E →ₗ[ℂ] E)
    (skew : ∀ t ∈ Set.Icc 0 T, ∀ x, ⟪x, G t x⟫ + ⟪G t x, x⟫ = 0)
    (hU : ∀ x t, t ∈ Set.Icc 0 T →
      HasDerivWithinAt (fun s => U s x) (G t (U t x)) (Set.Icc 0 T) t)
    (hV : ∀ x t, t ∈ Set.Icc 0 T →
      HasDerivWithinAt (fun s => V s x) (G t (V t x)) (Set.Icc 0 T) t)
    (h0 : ∀ x, U 0 x = x) (h1 : ∀ x, V T x = x) :
    ∃ W : E ≃ₗᵢ[ℂ] E, (∀ x, W x = U T x) ∧ (∀ x, W.symm x = V 0 x) := by
  have hiso (x : E) : ‖U T x‖ = ‖x‖ := by
    simpa only [h0] using skew_norm_const hT G skew (fun s => U s x) (hU x)
  have diff (x y : E) : ‖U T x - y‖ = ‖x - V 0 y‖ := by
    have h := skew_norm_const hT G skew (fun s => U s x - V s y) (by
      intro t ht
      rw [map_sub]
      exact (hU x t ht).sub (hV y t ht))
    simpa only [h0, h1] using h
  have hUV : (U T).comp (V 0) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change U T (V 0 x) = x
    simpa only [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] using diff (V 0 x) x
  have hVU : (V 0).comp (U T) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change V 0 (U T x) = x
    symm
    simpa only [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] using (diff x (U T x)).symm
  let W : E ≃ₗᵢ[ℂ] E :=
    { toLinearEquiv := LinearEquiv.ofLinear (U T) (V 0) hUV hVU
      norm_map' := hiso }
  exact ⟨W, fun _ => rfl, fun _ => rfl⟩

#print axioms skew_norm_const
#print axioms cutoff_unitary

end Bounded

section Dyson

open MeasureTheory
open scoped Interval ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [CompleteSpace E] {G : ℝ → E →L[ℂ] E} {M : ℝ}

/-- Iterated integrals from an arbitrary base point. The terminal-value
    expansion uses c = T and decreasing integration limits. -/
noncomputable def dysonCoeff (G : ℝ → E →L[ℂ] E) (c : ℝ) : ℕ → E → ℝ → E
  | 0, x, _ => x
  | n+1, x, t => ∫ s in c..t, G s (dysonCoeff G c n x s)

theorem dysonCoeff_continuous (hG : Continuous G) (c : ℝ) (n : ℕ) (x : E) :
    Continuous (dysonCoeff G c n x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := hG.clm_apply ih
    refine continuous_iff_continuousAt.mpr ?_
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable c t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

theorem dysonCoeff_deriv (hG : Continuous G) (c : ℝ) (n : ℕ) (x : E) (t : ℝ) :
    HasDerivAt (dysonCoeff G c (n+1) x) (G t (dysonCoeff G c n x t)) t := by
  have hc := hG.clm_apply (dysonCoeff_continuous hG c n x)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable c t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

omit [CompleteSpace E] in
/-- A fixed bounded generator admits the usual factorial estimate.
    This bound may depend on the cutoff. -/
theorem dysonCoeff_norm (hM : ∀ t, ‖G t‖ ≤ M) (c : ℝ) (n : ℕ) (x : E) (t : ℝ) :
    ‖dysonCoeff G c n x t‖ ≤ ((M * |t-c|)^n / (n.factorial : ℝ)) * ‖x‖ := by
  induction n generalizing t with
  | zero => simp [dysonCoeff]
  | succ n ih =>
    have hM0 := (norm_nonneg (G c)).trans (hM c)
    rw [dysonCoeff, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    calc
      _ ≤ ∫ s in Ι c t, M * ((M * |s-c|)^n / (n.factorial : ℝ) * ‖x‖) := by
        refine MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop)) (Eventually.of_forall ?_)
        intro s
        exact ((G s).le_opNorm _).trans <|
          (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (ih s) hM0)
      _ = _ := by
        simp_rw [mul_pow, div_eq_mul_inv, mul_assoc, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_mul_const, integral_pow_abs_sub_uIoc, div_eq_mul_inv,
          pow_succ' M, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_assoc]

theorem dysonCoeff_summable (hM : ∀ t, ‖G t‖ ≤ M) (c : ℝ) (x : E) (t : ℝ) :
    Summable (fun n => dysonCoeff G c n x t) :=
  Summable.of_norm_bounded _
    ((Real.summable_pow_div_factorial (M * |t-c|)).mul_right ‖x‖)
    (fun n => dysonCoeff_norm hM c n x t)

set_option maxHeartbeats 1800000 in
/-- Local uniform derivative domination justifies termwise differentiation. -/
theorem dyson_deriv (hG : Continuous G) (hM : ∀ t, ‖G t‖ ≤ M)
    (c : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun y => ∑' n, dysonCoeff G c n x y)
      (G t (∑' n, dysonCoeff G c n x t)) t := by
  have hM0 := (norm_nonneg (G c)).trans (hM c)
  let R := |t-c| + 1
  have hD (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (t-1) (t+1)) :
      ‖G y (dysonCoeff G c n x y)‖ ≤ M * ((M * R)^n / (n.factorial : ℝ) * ‖x‖) := by
    have h1 : |y-t| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : |y-c| ≤ R := by
      unfold R
      linarith [abs_sub_le y t c]
    refine ((G y).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hM0
    refine (dysonCoeff_norm hM c n x y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 hM0) n)
        (Nat.cast_nonneg _)) (norm_nonneg _)
  have ht : t ∈ Set.Ioo (t-1) (t+1) := ⟨by linarith, by linarith⟩
  have hsum := dysonCoeff_summable hM c x t
  have hdr := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => dysonCoeff G c (n+1) x)
    (g' := fun n y => G y (dysonCoeff G c n x y))
    (((Real.summable_pow_div_factorial (M * R)).mul_right ‖x‖).mul_left M)
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => dysonCoeff_deriv hG c n x y) hD ht ((summable_nat_add_iff 1).mpr hsum) ht
  rw [(G t).map_tsum hsum]
  refine (hdr.const_add x).congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro y
  exact (dysonCoeff_summable hM c x y).tsum_eq_zero_add

theorem dysonCoeff_add (hG : Continuous G) (c : ℝ) (n : ℕ) (x y : E) (t : ℝ) :
    dysonCoeff G c n (x+y) t = dysonCoeff G c n x t + dysonCoeff G c n y t := by
  induction n generalizing t with
  | zero => simp [dysonCoeff]
  | succ n ih =>
    simp_rw [dysonCoeff, ih, map_add]
    exact intervalIntegral.integral_add
      ((hG.clm_apply (dysonCoeff_continuous hG c n x)).intervalIntegrable c t)
      ((hG.clm_apply (dysonCoeff_continuous hG c n y)).intervalIntegrable c t)

variable [SMulCommClass ℝ ℂ E]

omit [CompleteSpace E] in
theorem dysonCoeff_smul (c : ℝ) (n : ℕ) (a : ℂ) (x : E) (t : ℝ) :
    dysonCoeff G c n (a • x) t = a • dysonCoeff G c n x t := by
  induction n generalizing t with
  | zero => simp [dysonCoeff]
  | succ n ih =>
    simp_rw [dysonCoeff, ih, map_smul, intervalIntegral.integral_smul]

/-- Sum the iterated integrals as a linear operator on input vectors. -/
noncomputable def dysonEvolution (hG : Continuous G) (hM : ∀ t, ‖G t‖ ≤ M)
    (c t : ℝ) : E →ₗ[ℂ] E where
  toFun x := ∑' n, dysonCoeff G c n x t
  map_add' x y := by
    simp_rw [dysonCoeff_add hG c]
    exact (dysonCoeff_summable hM c x t).tsum_add (dysonCoeff_summable hM c y t)
  map_smul' a x := by
    simp_rw [dysonCoeff_smul c]
    exact (dysonCoeff_summable hM c x t).tsum_const_smul a

theorem dysonEvolution_base (hG : Continuous G) (hM : ∀ t, ‖G t‖ ≤ M)
    (c : ℝ) (x : E) : dysonEvolution hG hM c c x = x := by
  change (∑' n, dysonCoeff G c n x c) = x
  rw [(dysonCoeff_summable hM c x c).tsum_eq_zero_add]
  simp [dysonCoeff]

end Dyson

section BoundedDyson

open scoped ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [CompleteSpace E] [SMulCommClass ℝ ℂ E] {T : ℝ}

/-- Construct the bounded-cutoff unitary and both of its series from the
    bounded continuous skew generator alone. -/
theorem bounded_dyson_unitary (hT : 0 < T) (G : ℝ → E →L[ℂ] E)
    (hG : Continuous G) (hbound : ∃ M : ℝ, ∀ t, ‖G t‖ ≤ M)
    (skew : ∀ t ∈ Set.Icc 0 T, ∀ x, ⟪x, G t x⟫ + ⟪G t x, x⟫ = 0) :
    ∃ W : E ≃ₗᵢ[ℂ] E, (∀ x, HasSum (fun k => dysonCoeff G 0 k x T) (W x)) ∧
      (∀ x, HasSum (fun k => dysonCoeff G T k x 0) (W.symm x)) := by
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨W, wf, wb⟩ := cutoff_unitary hT G
    (dysonEvolution hG hM 0) (dysonEvolution hG hM T) skew
    (fun x t _ => (dyson_deriv hG hM 0 x t).hasDerivWithinAt)
    (fun x t _ => (dyson_deriv hG hM T x t).hasDerivWithinAt)
    (dysonEvolution_base hG hM 0) (dysonEvolution_base hG hM T)
  refine ⟨W, ?_, ?_⟩
  · intro x
    rw [wf]
    exact (dysonCoeff_summable hM 0 x T).hasSum
  · intro x
    rw [wb]
    exact (dysonCoeff_summable hM T x 0).hasSum

#print axioms dysonCoeff_norm
#print axioms dyson_deriv
#print axioms bounded_dyson_unitary

end BoundedDyson

end Detector

/-!
Absolute majorization on each finite-particle sector, Eq. (4.6).
The bound is valid at every nonnegative value of z, including z = 0.
-/

namespace Detector
open Filter

/-- Scalar bound per unit input norm, with z including the absolute coupling. -/
noncomputable def majorant (z : ℝ) (m k : ℕ) : ℝ :=
  z ^ k / (k.factorial : ℝ) * Real.sqrt (((m+k).factorial : ℝ) / (m.factorial : ℝ))

theorem majorant_nonneg {z : ℝ} (hz : 0 ≤ z) (m k : ℕ) : 0 ≤ majorant z m k :=
  mul_nonneg (div_nonneg (pow_nonneg hz k) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

/-- The extra field factor and the simplex integration factor in one recurrence. -/
theorem majorant_step (z : ℝ) (m k : ℕ) :
    ((k : ℝ) + 1) * majorant z m (k+1) =
      z * Real.sqrt ((m : ℝ) + k + 1) * majorant z m k := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hs : ((m + (k + 1)).factorial : ℝ) / (m.factorial : ℝ) =
      ((m : ℝ) + k + 1) * (((m + k).factorial : ℝ) / (m.factorial : ℝ)) := by
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add,
      mul_div_assoc]
  unfold majorant
  rw [hs, Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ) + k + 1), pow_succ',
    Nat.factorial_succ k, Nat.cast_mul, Nat.cast_succ, ← div_mul_div_comm,
    ← mul_assoc, ← mul_assoc ((k : ℝ) + 1), mul_div_cancel₀ z hk.ne']
  ring

/-- For k ≥ m and k ≥ 8z² the next term is at most half the current one.
    The argument never divides by a term that could vanish. -/
theorem majorant_half {z : ℝ} (hz : 0 ≤ z) {m k : ℕ}
    (hmk : m ≤ k) (hk : 8 * z ^ 2 ≤ (k : ℝ)) :
    majorant z m (k + 1) ≤ 1 / 2 * majorant z m k := by
  have hk0 : 0 < (k : ℝ) + 1 := by positivity
  have hm : (m : ℝ) ≤ k := Nat.cast_le.mpr hmk
  have hroot : z * Real.sqrt ((m : ℝ) + k + 1) ≤ ((k : ℝ) + 1) / 2 := by
    apply (sq_le_sq₀ (mul_nonneg hz (Real.sqrt_nonneg _)) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : (m : ℝ) + k + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith only [hm]
    have h2 : 8 * z ^ 2 ≤ (k : ℝ) + 1 := by linarith only [hk]
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg z),
      mul_le_mul_of_nonneg_right h2 hk0.le]
  apply le_of_mul_le_mul_left _ hk0
  rw [majorant_step]
  linarith only [mul_le_mul_of_nonneg_right hroot (majorant_nonneg hz m k)]

/-- Summability holds for all finite m and all z ≥ 0. -/
theorem majorant_summable (z : ℝ) (m : ℕ) (hz : 0 ≤ z) :
    Summable (majorant z m) := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1 : ℝ) / 2 < 1)
  have hz8 : ∀ᶠ k : ℕ in atTop, 8 * z ^ 2 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop m, hz8] with k hmk hk
  rw [Real.norm_of_nonneg (majorant_nonneg hz m _),
    Real.norm_of_nonneg (majorant_nonneg hz m _)]
  exact majorant_half hz hmk hk

/-- The vacuum majorant supplies the scalar recurrence used in Theorem 4.1. -/
theorem vacuum_terms {z : ℝ} (hz : 0 ≤ z) : DysonTerms z (majorant z 0) := by
  refine ⟨by simp [majorant], majorant_nonneg hz 0, ?_⟩
  intro k
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have h := congrArg (fun x : ℝ => x ^ 2) (majorant_step z 0 k)
  simp only [Nat.cast_zero, zero_add, mul_pow, Real.sq_sqrt hk.le] at h
  apply mul_left_cancel₀ hk.ne'
  linarith only [h]

#print axioms majorant_step
#print axioms majorant_summable
#print axioms vacuum_terms

theorem majorant_scale (B u : ℝ) (m k : ℕ) :
    majorant (B * u) m k = majorant B m k * u ^ k := by
  unfold majorant
  rw [mul_pow]
  ring

open MeasureTheory
open scoped Interval

/-- Integrate the particle-sector growth estimate one order at a time.
    Integrating over the unoriented interval treats both time directions. -/
theorem dysonCoeff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : ℝ → E →L[ℂ] E} {c B : ℝ}
    {x : E} {m : ℕ} (hB : 0 ≤ B)
    (hg : ∀ (n : ℕ) (s : ℝ), ‖G s (dysonCoeff G c n x s)‖ ≤
      B * Real.sqrt ((m : ℝ) + n + 1) * ‖dysonCoeff G c n x s‖)
    (n : ℕ) (t : ℝ) :
    ‖dysonCoeff G c n x t‖ ≤ majorant (B * |t-c|) m n * ‖x‖ := by
  induction n generalizing t with
  | zero =>
    have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    simp [dysonCoeff, majorant, hm]
  | succ n ih =>
    let C := B * Real.sqrt ((m : ℝ) + n + 1) * majorant B m n * ‖x‖
    rw [dysonCoeff, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    calc
      _ ≤ ∫ s in Ι c t, C * |s-c|^n := by
        refine MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop)) (Eventually.of_forall fun s => ?_)
        refine (hg n s).trans ((mul_le_mul_of_nonneg_left (ih s)
          (mul_nonneg hB (Real.sqrt_nonneg _))).trans ?_)
        rw [majorant_scale]
        unfold C
        exact le_of_eq (by ring)
      _ = majorant (B * |t-c|) m (n+1) * ‖x‖ := by
        rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, majorant_scale]
        unfold C
        rw [← majorant_step, ← mul_div_assoc, div_eq_iff (by positivity : (n : ℝ) + 1 ≠ 0)]
        ring

#print axioms dysonCoeff_bound

end Detector

/-!
Strong limits of cutoff unitaries. The proof uses only completeness and
linear isometry, so it applies to any complex Banach space. On a complex
Hilbert space, a surjective complex-linear isometry is unitary.
-/

open Filter Topology

namespace Detector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- To pass from the dense domain to the full space we first prove that
    the images of each vector form a Cauchy sequence. -/
theorem strong_on_dense [CompleteSpace E] {D : Set E} (hD : Dense D)
    (U : ℕ → E ≃ₗᵢ[ℂ] E)
    (hf : ∀ x ∈ D, ∃ y, Tendsto (fun n => U n x) atTop (𝓝 y)) :
    ∀ x, ∃ y, Tendsto (fun n => U n x) atTop (𝓝 y) := by
  intro x
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hsmall : 0 < ε / 3 := by linarith
  obtain ⟨y, hy, hxy⟩ := hD.exists_dist_lt x hsmall
  obtain ⟨z, hz⟩ := hf y hy
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / 3) hsmall
  refine ⟨N, ?_⟩
  intro m hm n hn
  refine lt_of_le_of_lt (dist_triangle4 (U m x) (U m y) (U n y) (U n x)) ?_
  rw [(U m).isometry.dist_eq, (U n).isometry.dist_eq, dist_comm y x]
  linarith only [hxy, hN m hm n hn]

/-- At a fixed x the distance from the cutoff inverse applied to V x
    to x equals the forward error. This identifies the inverse limit. -/
private theorem strong_left_inv (U : ℕ → E ≃ₗᵢ[ℂ] E) {V W : E → E}
    (hV : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (V x)))
    (hW : ∀ x, Tendsto (fun n => (U n).symm x) atTop (𝓝 (W x))) :
    Function.LeftInverse W V := by
  intro x
  apply tendsto_nhds_unique (hW (V x))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp (hV x)).congr ?_
  intro n
  change dist (U n x) (V x) = dist ((U n).symm (V x)) x
  rw [← (U n).isometry.dist_eq ((U n).symm (V x)) x,
    (U n).apply_symm_apply, dist_comm]

/-- If cutoff unitaries and their inverses converge on a dense set, both
    sequences converge strongly on the whole space to mutually inverse
    linear isometries. In particular, the forward limit is surjective. -/
theorem strong_unitary [CompleteSpace E] {D : Set E} (hD : Dense D)
    (U : ℕ → E ≃ₗᵢ[ℂ] E)
    (hf : ∀ x ∈ D, ∃ y, Tendsto (fun n => U n x) atTop (𝓝 y))
    (hb : ∀ x ∈ D, ∃ y, Tendsto (fun n => (U n).symm x) atTop (𝓝 y)) :
    ∃ V : E ≃ₗᵢ[ℂ] E, (∀ x, Tendsto (fun n => U n x) atTop (𝓝 (V x))) ∧
      (∀ x, Tendsto (fun n => (U n).symm x) atTop (𝓝 (V.symm x))) := by
  choose V hV using strong_on_dense hD U hf
  choose W hW using strong_on_dense hD (fun n => (U n).symm) hb
  have hleft : Function.LeftInverse W V := strong_left_inv U hV hW
  have hright : Function.RightInverse W V :=
    strong_left_inv (fun n => (U n).symm) hW hV
  have hadd : ∀ x y, V (x+y) = V x + V y := by
    intro x y
    apply tendsto_nhds_unique (hV (x+y))
    simpa only [map_add] using (hV x).add (hV y)
  have hsmul : ∀ (c : ℂ) x, V (c • x) = c • V x := by
    intro c x
    apply tendsto_nhds_unique (hV (c • x))
    simpa only [map_smul] using (hV x).const_smul c
  have hnorm : ∀ x, ‖V x‖ = ‖x‖ := by
    intro x
    apply tendsto_nhds_unique (hV x).norm
    simp only [LinearIsometryEquiv.norm_map]
    exact tendsto_const_nhds
  let L : E ≃ₗᵢ[ℂ] E :=
    { toFun := V
      invFun := W
      left_inv := hleft
      right_inv := hright
      map_add' := hadd
      map_smul' := hsmul
      norm_map' := hnorm }
  exact ⟨L, hV, hW⟩

/-- On a Hilbert space the constructed isometric equivalence belongs to
    Mathlib's unitary group and its adjoint is its two-sided inverse. -/
theorem hilbert_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : H ≃ₗᵢ[ℂ] H) :
    (V : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) ∧
      ContinuousLinearMap.adjoint (V : H →L[ℂ] H) = (V.symm : H →L[ℂ] H) :=
  ⟨(unitary.linearIsometryEquiv.symm V).property, V.adjoint_eq_symm⟩

#print axioms strong_unitary
#print axioms hilbert_unitary

end Detector

namespace Detector
noncomputable section
open scoped ComplexConjugate ComplexInnerProductSpace

/-- Entries indexed by the ground (false) and excited (true) levels. -/
abbrev Qubit := Bool → Bool → ℂ

def diag (p : ℝ) : Qubit := fun i j => if i = j then
  (if i then (p : ℂ) else 1 - (p : ℂ)) else 0

def pop (ρ : Qubit) : ℝ := (ρ true true).re
def tr (ρ : Qubit) : ℂ := ρ false false + ρ true true

/-- Positive semidefiniteness written as a Hermitian condition and a quadratic form. -/
def PSD (ρ : Qubit) : Prop :=
  (∀ i j, conj (ρ i j) = ρ j i) ∧
  ∀ a b : ℂ, 0 ≤ (conj a * (ρ false false * a + ρ false true * b) +
    conj b * (ρ true false * a + ρ true true * b)).re

theorem basis_psd : PSD (diag 0) ∧ PSD (diag 1) := by
  constructor
  · constructor
    · intro i j
      cases i <;> cases j <;> simp [diag]
    · intro a b
      simp [diag, Complex.mul_re]
      nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  · constructor
    · intro i j
      cases i <;> cases j <;> simp [diag]
    · intro a b
      simp [diag, Complex.mul_re]
      nlinarith [sq_nonneg b.re, sq_nonneg b.im]

theorem recovery_test (R : Qubit →ₗ[ℂ] Qubit) (pos : ∀ ρ, PSD ρ → PSD (R ρ))
    (tp : ∀ ρ, tr (R ρ) = tr ρ) : RecoveryTest diag pop R := by
  refine ⟨by simp [pop, diag], by simp [pop, diag], ?_, ?_, ?_⟩
  · simpa [pop] using (pos _ basis_psd.1).2 0 1
  · have h : 0 ≤ (R (diag 1) false false).re := by
      simpa using (pos _ basis_psd.2).2 1 0
    have ht : (R (diag 1) false false).re + pop (R (diag 1)) = 1 := by
      simpa [pop, tr, diag] using congrArg Complex.re (tp (diag 1))
    linarith
  · intro p _ _
    have ha : diag p = (1 - (p : ℂ)) • diag 0 + (p : ℂ) • diag 1 := by
      funext i j
      cases i <;> cases j <;> simp [diag]
    rw [ha, map_add, map_smul, map_smul]
    simp [pop, Complex.mul_re]

/-- No positive trace-preserving linear map recovers even the two basis preparations. -/
theorem recovery_obstruction {p u c F A r s : ℝ} (h : ProbabilityBounds p u c F A r s)
    (R : Qubit →ₗ[ℂ] Qubit) (pos : ∀ ρ, PSD ρ → PSD (R ρ)) (tp : ∀ ρ, tr (R ρ) = tr ρ) :
    ¬ (R (diag u) = diag 0 ∧ R (diag (1 - p)) = diag 1) := by
  rintro ⟨hg,he⟩
  have a := recovery_test R pos tp
  have bg := a.affine u h.excitation_nonneg (by linarith [h.excitation_upper])
  have be := a.affine (1-p) (by linarith [h.upper]) (by linarith [h.lower, h.positive])
  rw [hg, a.ground] at bg
  rw [he, a.excited] at be
  have h0 : 0 ≤ pop (R (diag 0)) := a.lower
  have h1 : pop (R (diag 1)) ≤ 1 := a.upper
  have hh : 0 < p := h.positive.trans_le h.lower
  have diff : 0 < 1-p-u := by linarith [h.upper, h.excitation_upper]
  linarith only [bg, be, hh, h.excitation_nonneg, mul_nonneg diff.le h0,
    mul_le_mul_of_nonneg_left h1 diff.le]

#print axioms recovery_obstruction
end
end Detector

namespace Detector
noncomputable section
open scoped ComplexConjugate ComplexInnerProductSpace
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The reduced density matrix of the detector as a Gram matrix. -/
def reduced (L J : H →L[ℂ] F) (x : H) : Qubit :=
  fun i j => ⟪if j then J x else L x, if i then J x else L x⟫

theorem reduced_diag {L J : H →L[ℂ] F} {x : H} {p : ℝ}
    (hg : ‖L x‖^2 = 1-p) (he : ‖J x‖^2 = p) (ho : ⟪L x, J x⟫ = 0) :
    reduced L J x = diag p := by
  have ho' : ⟪J x, L x⟫ = 0 := by rw [← inner_conj_symm, ho, map_zero]
  funext i j
  cases i <;> cases j <;> simp [reduced, diag, ho, ho', inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow, hg, he]

/-- The strictly mixed output cannot be a rank-one qubit ket projector. -/
theorem no_ket {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ¬ ∃ v : Bool → ℂ, diag (1-p) = fun i j => v i * conj (v j) := by
  rintro ⟨v,h⟩
  have a := congrFun (congrFun h false) false
  have b := congrFun (congrFun h true) true
  have c := congrFun (congrFun h false) true
  simp only [diag, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_sub,
    Complex.ofReal_one, sub_sub_cancel] at a b c
  rcases mul_eq_zero.mp c.symm with hv|hv
  · rw [hv, zero_mul] at a
    exact hp.ne' (by exact_mod_cast a)
  · rw [hv, mul_zero] at b
    exact (sub_pos.mpr hp').ne' (by exact_mod_cast b)
end
end Detector

/-!
One-period integration of the vacuum creation amplitude in (3.4). Positive
frequencies in the vector B_f(t)|0⟩ have the opposite phase to the contracted
two-point function. This explains the sign used for harmonic below.
-/

open Filter

namespace Detector

noncomputable def harmonic (T : ℝ) (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * m / T) * t)

theorem norm_harmonic (T : ℝ) (m : ℤ) (t : ℝ) : ‖harmonic T m t‖ = 1 := by
  unfold harmonic
  have h : Complex.I * (2 * (Real.pi : ℂ) * m / T) * t =
      ((2 * Real.pi * m / T * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Evaluation at every integer harmonic, including negative frequencies. -/
theorem integral_harmonic {T : ℝ} (hT : 0 < T) (m : ℤ) :
    (∫ t in (0 : ℝ)..T, harmonic T m t) = if m = 0 then (T : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [harmonic, intervalIntegral.integral_const, Complex.real_smul]
  rw [if_neg hm]
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  let c := Complex.I * (2 * (Real.pi : ℂ) * m / T)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hm') ht)
  have he : c * T = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold c
    rw [mul_assoc, div_mul_cancel₀ _ ht]
    ring
  change (∫ t in (0 : ℝ)..T, Complex.exp (c * t)) = 0
  rw [integral_exp_mul_complex hc, he, Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- Squared Fourier weight with the negative sign in the switch transform. -/
theorem full_period_integral {T : ℝ} (hT : 0 < T) (m : ℤ) :
    ‖∫ t in (0 : ℝ)..T, harmonic T (-m) t‖ ^ 2 =
      if m = 0 then T ^ 2 else 0 := by
  rw [integral_harmonic hT]
  by_cases hm : m = 0 <;> simp [hm, Complex.norm_real, Real.norm_of_nonneg hT.le]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- Interchanging the shell sum and the Bochner integral. The integrable
    majorant is the constant sum of shell-vector norms. -/
theorem harmonic_hasSum_integral {T : ℝ} (hT : 0 < T)
    (k : ℕ → ℤ) (v : ℕ → F) (hv : Summable (fun n => ‖v n‖))
    (f : ℝ → F) (hf : ∀ t : ℝ, HasSum (fun n => harmonic T (k n) t • v n) (f t)) :
    HasSum (fun n => (if k n = 0 then (T : ℂ) else 0) • v n)
      (∫ t in (0 : ℝ)..T, f t) := by
  have h : HasSum (fun n => ∫ t in (0 : ℝ)..T, harmonic T (k n) t • v n)
      (∫ t in (0 : ℝ)..T, f t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n t => harmonic T (k n) t • v n) (fun n _ => ‖v n‖) ?_ ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (fun t : ℝ => harmonic T (k n) t • v n) := by
        unfold harmonic
        fun_prop
      exact hcont.aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun t _ => by simp [norm_smul, norm_harmonic]
    · exact Eventually.of_forall fun _ _ => hv
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ => hf t
  simpa only [intervalIntegral.integral_smul_const, integral_harmonic hT] using h

/-- Only the resonant shell remains, with no finite spectral cutoff. -/
theorem emission_integral {T : ℝ} (hT : 0 < T) (q : ℕ)
    (v : ℕ → F) (hv : Summable (fun n => ‖v n‖))
    (f : ℝ → F) (hf : ∀ t : ℝ,
      HasSum (fun n : ℕ => harmonic T ((n : ℤ) - q) t • v n) (f t)) :
    (∫ t in (0 : ℝ)..T, f t) = (T : ℂ) • v q := by
  apply (harmonic_hasSum_integral hT (fun n => (n : ℤ) - q) v hv f hf).unique
  convert hasSum_ite_eq q ((T : ℂ) • v q) using 1
  funext n
  by_cases h : n = q
  · subst n
    simp
  · have hk : (n : ℤ) - q ≠ 0 := by omega
    simp [hk, h]

/-- For a positive gap, the upward transition has no first-order vacuum
    amplitude under constant coupling over the period. -/
theorem excitation_integral {T : ℝ} (hT : 0 < T) (q : ℕ) (hq : 0 < q)
    (v : ℕ → F) (hv : Summable (fun n => ‖v n‖))
    (f : ℝ → F) (hf : ∀ t : ℝ,
      HasSum (fun n : ℕ => harmonic T ((n : ℤ) + q) t • v n) (f t)) :
    (∫ t in (0 : ℝ)..T, f t) = 0 := by
  apply (harmonic_hasSum_integral hT (fun n => (n : ℤ) + q) v hv f hf).unique
  have hzero : (fun n : ℕ => (if (n : ℤ) + q = 0 then (T : ℂ) else 0) • v n) =
      fun _ => (0 : F) := by
    funext n
    have hk : (n : ℤ) + q ≠ 0 := by omega
    simp [hk]
  rw [hzero]
  exact hasSum_zero

#print axioms full_period_integral
#print axioms emission_integral
#print axioms excitation_integral

end Detector

namespace Detector
open MeasureTheory Filter

/-- For the normalized spatial profile measure, every phase in the support
    lies in [-α,α]. This bounds the real part of the resonant form factor. -/
theorem overlap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (phase : X → ℝ) (hφ : Measurable phase)
    {α : ℝ} (ha : 0 ≤ α) (hα : α < Real.pi / 2)
    (hb : ∀ᵐ x ∂μ, |phase x| ≤ α) :
    0 < Real.cos α ∧ Real.cos α ≤ ∫ x, Real.cos (phase x) ∂μ := by
  have hi : Integrable (fun x => Real.cos (phase x)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.measurable.comp hφ).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (phase x)
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩, ?_⟩
  calc
    Real.cos α = ∫ _ : X, Real.cos α ∂μ := by simp [integral_const]
    _ ≤ ∫ x, Real.cos (phase x) ∂μ := by
      refine integral_mono_ae (integrable_const _) hi (hb.mono fun x hx => ?_)
      simpa only [Real.cos_abs] using
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (phase x)) (by linarith : α ≤ Real.pi) hx

#print axioms overlap

end Detector

namespace Detector
open MeasureTheory Filter

set_option maxHeartbeats 750000 in
/-- Bound the radial shell by the real part of its complex form factor. -/
theorem radial_shell {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (phase : X → ℝ) (hφ : Measurable phase)
    {T a : ℝ} {q : ℕ} {b : ℕ → ℝ}
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    (hphase : ∀ᵐ x ∂μ, |phase x| ≤ 2*Real.pi*q*a/T)
    (hrad : b q = (q : ℝ) / T^2 * ‖∫ x, Complex.exp ((phase x : ℂ) * Complex.I) ∂μ‖ ^ 2) :
    0 < b q ∧ 0 < (q : ℝ) * Real.cos (2*Real.pi*q*a/T)^2 ∧
      (q : ℝ) * Real.cos (2*Real.pi*q*a/T)^2 ≤ T^2*b q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hα : 2*Real.pi*q*a/T < Real.pi / 2 := by
    apply (div_lt_iff₀ hT).mpr
    have ha' := (lt_div_iff₀ (by positivity : 0 < (4 : ℝ) * q)).mp haq
    linarith only [mul_lt_mul_of_pos_left ha' Real.pi_pos]
  have ⟨hp,hi⟩ := overlap μ phase hφ (by positivity) hα hphase
  have hnorm : (∫ x, Real.cos (phase x) ∂μ) ≤ ‖∫ x, Complex.exp ((phase x : ℂ) * Complex.I) ∂μ‖ := by
    let f := fun x => Complex.exp ((phase x : ℂ) * Complex.I)
    have hf : Integrable f μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · have hc : Continuous (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) := by fun_prop
        exact (hc.measurable.comp hφ).aestronglyMeasurable
      · exact Eventually.of_forall fun x => by simp [f, Complex.norm_exp_ofReal_mul_I]
    have hr : (fun x => Real.cos (phase x)) = fun x => (f x).re := by
      funext x
      simp [f, Complex.exp_re]
    rw [hr]
    exact (integral_re hf).le.trans (Complex.re_le_norm _)
  have hlow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (hi.trans hnorm) 2) hq'.le
  have hpos := mul_pos hq' (pow_pos hp 2)
  have he : T^2*b q = (q : ℝ) * ‖∫ x, Complex.exp ((phase x : ℂ) * Complex.I) ∂μ‖^2 := by
    rw [hrad, ← mul_assoc, ← mul_div_assoc, mul_comm (T^2) _, mul_div_cancel_right₀ _ (pow_ne_zero 2 hT.ne')]
  rw [← he] at hlow
  exact ⟨pos_of_mul_pos_right (hpos.trans_le hlow) (sq_nonneg T), hpos, hlow⟩

#print axioms radial_shell
end Detector

namespace Detector
section Ladder

open scoped ComplexInnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a finite-particle core the detector is an isometry, and the two
    terms of the field have the usual annihilation and creation bounds.
    The maps a,b need not be bounded or linear outside this core. -/
theorem ladder_generator (D : ℕ → Submodule ℂ E)
    (a b : ℝ → E → E) (μ : ℝ → E ≃ₗᵢ[ℂ] E)
    (l g : ℝ) (hg : 0 ≤ g) (hD : Monotone D)
    (ha : ∀ m t x, x ∈ D m → a t x ∈ D m ∧ ‖a t x‖ ≤ g * Real.sqrt m * ‖x‖)
    (hb : ∀ m t x, x ∈ D m → b t x ∈ D (m+1) ∧
      ‖b t x‖ ≤ g * Real.sqrt ((m : ℝ)+1) * ‖x‖)
    (hμ : ∀ m t x, x ∈ D m → μ t x ∈ D m)
    (hμs : ∀ t x y, ⟪x, μ t y⟫ = ⟪μ t x, y⟫)
    (hcomm : ∀ m t x, x ∈ D m → a t (μ t x) + b t (μ t x) = μ t (a t x + b t x))
    (hadj : ∀ m t x y, x ∈ D m → y ∈ D m → ⟪x, a t y⟫ = ⟪b t x, y⟫) :
    let K := fun t x => (-Complex.I * (l:ℂ)) • μ t (a t x + b t x)
    ∀ m t x, x ∈ D m → K t x ∈ D (m+1) ∧
      ‖K t x‖ ≤ (2 * |l| * g) * Real.sqrt ((m:ℝ)+1) * ‖x‖ ∧
      ⟪x, K t x⟫ + ⟪K t x, x⟫ = 0 := by
  intro K m t x hx
  obtain ⟨ax,an⟩ := ha m t x hx
  obtain ⟨bx,bn⟩ := hb m t x hx
  refine ⟨(D _).smul_mem _ (hμ _ _ _ ((D _).add_mem (hD (Nat.le_succ m) ax) bx)), ?_, ?_⟩
  · have hs : Real.sqrt m ≤ Real.sqrt ((m:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have an' := an.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hg)
      (norm_nonneg _))
    unfold K
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add an' bn)) (abs_nonneg l)).trans (le_of_eq (by ring))
  · have hx' := hμ m t x hx
    have hy := congrArg (starRingEnd ℂ) (hadj m t x (μ t x) hx hx')
    simp only [inner_conj_symm] at hy
    have hh : ⟪x, μ t (a t x + b t x)⟫ = ⟪μ t (a t x + b t x), x⟫ := by
      rw [hμs, ← hcomm m t x hx, inner_add_right, inner_add_left, hadj m t _ _ hx' hx,
        ← hy, add_comm]
    unfold K
    rw [inner_smul_left, inner_smul_right, hh]
    simp

#print axioms ladder_generator
end Ladder
end Detector

namespace Detector
open Filter Topology

/-- Sufficient criterion for the operator-norm continuity input. For each fixed
    cutoff the coefficient K may grow with the cutoff index. -/
theorem compression_continuous {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup F] (C : ℝ → H →L[ℂ] H) (g : ℝ → F) (hg : Continuous g)
    (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ t s x, ‖C t x - C s x‖ ≤ (K * ‖g t - g s‖) * ‖x‖) :
    Continuous C := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun t => K * ‖g t - g s‖) (𝓝 s) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul
      ((hg.tendsto s).sub (tendsto_const_nhds (x := g s))).norm
  refine squeeze_zero (fun t => dist_nonneg) (fun t => ?_) ht
  rw [dist_eq_norm]
  exact (C t - C s).opNorm_le_bound (mul_nonneg hK (norm_nonneg _)) (h t s)

#print axioms compression_continuous
end Detector

namespace Detector
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- G is used only on the union of the number sectors. Its extension elsewhere
    is immaterial. C M is the continuous compression, with no uniform bound
    on its operator norm as M grows. B incorporates the absolute coupling. -/
structure ParticleData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : ℝ) where
  P : ℕ → H →L[ℂ] H
  G : ℝ → H → H
  C : ℕ → ℝ → H →L[ℂ] H
  nonneg : 0 ≤ B
  nested : ∀ i j x, P i (P j x) = P (min i j) x
  contract : ∀ i x, ‖P i x‖ ≤ ‖x‖
  symmetric : ∀ i x y, ⟪x, P i y⟫ = ⟪P i x, y⟫
  dense : Dense {x | ∃ m, P m x = x}
  raise : ∀ m t x, P m x = x → P (m+1) (G t x) = G t x
  growth : ∀ m t x, P m x = x → ‖G t x‖ ≤ B * Real.sqrt ((m:ℝ)+1) * ‖x‖
  skew : ∀ m t x, P m x = x → ⟪x, G t x⟫ + ⟪G t x, x⟫ = 0
  compress : ∀ M t x, C M t x = P M (G t (P M x))
  continuous : ∀ M, Continuous (C M)

variable {B : ℝ} (D : ParticleData H B)
namespace ParticleData

/-- Construction of the abstract particle data from a ladder pair, a
    self-adjoint detector isometry, and continuous projected operators.
    No global operator norm is assumed for a or b. -/
def ofLadder (D : ℕ → Submodule ℂ H)
    (a b : ℝ → H → H) (μ : ℝ → H ≃ₗᵢ[ℂ] H)
    (l g : ℝ) (hg : 0 ≤ g)
    (ha : ∀ m t x, x ∈ D m → a t x ∈ D m ∧ ‖a t x‖ ≤ g * Real.sqrt m * ‖x‖)
    (hb : ∀ m t x, x ∈ D m → b t x ∈ D (m+1) ∧
      ‖b t x‖ ≤ g * Real.sqrt ((m : ℝ)+1) * ‖x‖)
    (hμ : ∀ m t x, x ∈ D m → μ t x ∈ D m)
    (hμs : ∀ t x y, ⟪x, μ t y⟫ = ⟪μ t x, y⟫)
    (hcomm : ∀ m t x, x ∈ D m → a t (μ t x) + b t (μ t x) = μ t (a t x + b t x))
    (hadj : ∀ m t x y, x ∈ D m → y ∈ D m → ⟪x, a t y⟫ = ⟪b t x, y⟫)
    (P : ℕ → H →L[ℂ] H) (C : ℕ → ℝ → H →L[ℂ] H)
    (fix : ∀ m x, x ∈ D m ↔ P m x = x)
    (nested : ∀ i j x, P i (P j x) = P (min i j) x)
    (contract : ∀ i x, ‖P i x‖ ≤ ‖x‖)
    (symmetric : ∀ i x y, ⟪x, P i y⟫ = ⟪P i x, y⟫)
    (dense : Dense {x | ∃ m, P m x = x})
    (compress : ∀ M t x, C M t x =
      P M ((-Complex.I * (l:ℂ)) • μ t (a t (P M x) + b t (P M x))))
    (continuous : ∀ M, Continuous (C M)) :
    ParticleData H (2*g*|l|) := by
  have hd : Monotone D := by
    intro i j hij x hx
    rw [fix] at hx ⊢
    calc
      _ = P j (P i x) := congrArg _ hx.symm
      _ = x := by rw [nested, min_eq_right hij, hx]
  have hk := ladder_generator D a b μ l g hg hd ha hb hμ hμs hcomm hadj
  refine ⟨P, fun t x => (-Complex.I * (l:ℂ)) • μ t (a t x + b t x), C, by positivity,
    nested, contract, symmetric, dense, ?_, ?_, ?_, compress, continuous⟩
  · intro m t x hx
    exact (fix _ _).mp (hk m t x ((fix m x).mpr hx)).1
  · intro m t x hx
    rw [show 2 * g * |l| = 2 * |l| * g by ring]
    exact (hk m t x ((fix m x).mpr hx)).2.1
  · intro m t x hx
    exact (hk m t x ((fix m x).mpr hx)).2.2

#print axioms ofLadder

/-- Iterated oriented Bochner integrals, including the reversed initial time. -/
def coeff [NormedSpace ℝ H] (a : ℝ) : ℕ → H → ℝ → H
  | 0, x, _ => x
  | n+1, x, t => ∫ s in a..t, D.G s (coeff a n x s)

theorem proj_mono {i j : ℕ} {x : H} (hij : i ≤ j) (hx : D.P i x = x) :
    D.P j x = x := by
  calc
    _ = D.P j (D.P i x) := congrArg _ hx.symm
    _ = x := by rw [D.nested, min_eq_right hij, hx]

theorem commute_cut (i j : ℕ) (x : H) : D.P i (D.P j x) = D.P j (D.P i x) := by
  rw [D.nested, D.nested, min_comm]

theorem proj_cut {m : ℕ} {x : H} (hx : D.P m x = x) (M : ℕ) :
    D.P m (D.P M x) = D.P M x := by rw [D.commute_cut, hx]

theorem compressed_growth {m : ℕ} {x : H} (hx : D.P m x = x) (M : ℕ) (s : ℝ) :
    ‖D.C M s x‖ ≤ B * Real.sqrt ((m:ℝ)+1) * ‖x‖ := by
  rw [D.compress]
  exact (D.contract M _).trans ((D.growth m s _ (D.proj_cut hx M)).trans
    (mul_le_mul_of_nonneg_left (D.contract M x) (mul_nonneg D.nonneg (Real.sqrt_nonneg _))))

theorem bounded (M : ℕ) : ∃ L : ℝ, ∀ t, ‖D.C M t‖ ≤ L := by
  refine ⟨B * Real.sqrt ((M:ℝ)+1), fun t =>
    (D.C M t).opNorm_le_bound (mul_nonneg D.nonneg (Real.sqrt_nonneg _)) ?_⟩
  intro x
  have he : D.P M (D.P M x) = D.P M x := by rw [D.nested, min_self]
  rw [D.compress]
  exact (D.contract M _).trans ((D.growth M t _ he).trans
    (mul_le_mul_of_nonneg_left (D.contract M x) (mul_nonneg D.nonneg (Real.sqrt_nonneg _))))

theorem compressed_skew (M : ℕ) (t : ℝ) (x : H) :
    ⟪x, D.C M t x⟫ + ⟪D.C M t x, x⟫ = 0 := by
  rw [D.compress, D.symmetric, ← D.symmetric M _ x]
  exact D.skew M t _ (by rw [D.nested, min_self])

variable [NormedSpace ℝ H] [CompleteSpace H]

theorem finite_order {m : ℕ} {x : H} (hx : D.P m x = x)
    (M : ℕ) (a : ℝ) (k : ℕ) (t : ℝ) :
    D.P (m+k) (dysonCoeff (D.C M) a k x t) = dysonCoeff (D.C M) a k x t := by
  induction k generalizing t with
  | zero => simpa [dysonCoeff] using hx
  | succ k ih =>
    have hcont : Continuous (fun s => D.C M s (dysonCoeff (D.C M) a k x s)) :=
      (D.continuous M).clm_apply (dysonCoeff_continuous (D.continuous M) a k x)
    rw [dysonCoeff, ← (D.P (m+(k+1))).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) a t)]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [D.compress, D.commute_cut, ← Nat.add_assoc m k 1, D.raise (m+k) s _ (D.proj_cut (ih s) M)]

/-- Stabilisation at a fixed order only requires M ≥ m+k.
    This also identifies the unbounded recursion with integrable functions. -/
theorem stable {m : ℕ} {x : H} (hx : D.P m x = x)
    (M : ℕ) (a : ℝ) (k : ℕ) (t : ℝ) (hk : m+k ≤ M) :
    dysonCoeff (D.C M) a k x t = D.coeff a k x t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [dysonCoeff, coeff]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    have hf := D.finite_order hx M a k s
    have hmk : m+k ≤ M := by omega
    rw [D.compress, D.proj_mono hmk hf, D.proj_mono hk (D.raise _ s _ hf), ih s hmk]

theorem core_integrand {m : ℕ} {x : H} (hx : D.P m x = x) (a : ℝ) (k : ℕ) :
    Continuous (fun s => D.G s (D.coeff a k x s)) := by
  let M := m+k+1
  have hmk : m+k ≤ M := Nat.le_succ _
  have heq : (fun s => D.G s (D.coeff a k x s)) =
      fun s => D.C M s (dysonCoeff (D.C M) a k x s) := by
    funext s
    have hf := D.finite_order hx M a k s
    rw [D.compress, D.proj_mono hmk hf, D.proj_mono (le_refl M) (D.raise _ s _ hf),
      D.stable hx M a k s hmk]
  rw [heq]
  exact (D.continuous M).clm_apply (dysonCoeff_continuous (D.continuous M) a k x)

theorem cut_bound {m : ℕ} {x : H} (hx : D.P m x = x)
    (M : ℕ) (a : ℝ) (k : ℕ) (t : ℝ) :
    ‖dysonCoeff (D.C M) a k x t‖ ≤ majorant (B * |t-a|) m k * ‖x‖ := by
  apply dysonCoeff_bound D.nonneg _ k t
  intro n s
  simpa only [Nat.cast_add] using D.compressed_growth (D.finite_order hx M a n s) M s

theorem coeff_bound {m : ℕ} {x : H} (hx : D.P m x = x) (a : ℝ) (k : ℕ) (t : ℝ) :
    ‖D.coeff a k x t‖ ≤ majorant (B * |t-a|) m k * ‖x‖ := by
  rw [← D.stable hx (m+k) a k t le_rfl]
  exact D.cut_bound hx _ _ _ _

/-- Absolute norm convergence for any real endpoints on the dense particle core. -/
theorem absolute {m : ℕ} {x : H} (hx : D.P m x = x) (a t : ℝ) :
    Summable (fun k => ‖D.coeff a k x t‖) := by
  apply Summable.of_norm_bounded (fun k => majorant (B * |t-a|) m k * ‖x‖)
    ((majorant_summable _ m (mul_nonneg D.nonneg (abs_nonneg _))).mul_right _)
  intro k
  simpa only [norm_norm] using D.coeff_bound hx a k t

theorem core_limit {m : ℕ} {x : H} (hx : D.P m x = x) (a t : ℝ) (u : ℕ → H)
    (hu : ∀ M, HasSum (fun k => dysonCoeff (D.C M) a k x t) (u M)) :
    Tendsto u atTop (𝓝 (∑' k, D.coeff a k x t)) := by
  exact (cutoff_convergence _ ((majorant_summable (B * |t-a|) m
    (mul_nonneg D.nonneg (abs_nonneg _))).mul_right ‖x‖)
    (fun k => D.coeff a k x t) (fun M k => dysonCoeff (D.C M) a k x t) u
    (fun M k => D.cut_bound hx M a k t)
    (fun k => (eventually_ge_atTop (m+k)).mono (fun M h => D.stable hx M a k t h)) hu).2.2

/-- The two series on the core represent a surjective complex linear isometry
    and its inverse. Both limits are strong on the entire Hilbert space. -/
structure IsEvolution (T : ℝ) (W : H ≃ₗᵢ[ℂ] H) : Prop where
  forward : ∀ {m x}, D.P m x = x → HasSum (fun k => D.coeff 0 k x T) (W x)
  backward : ∀ {m x}, D.P m x = x → HasSum (fun k => D.coeff T k x 0) (W.symm x)
  cutoffs : ∃ U : ℕ → H ≃ₗᵢ[ℂ] H,
    (∀ M x, HasSum (fun k => dysonCoeff (D.C M) 0 k x T) (U M x)) ∧
    (∀ M x, HasSum (fun k => dysonCoeff (D.C M) T k x 0) ((U M).symm x)) ∧
    (∀ x, Tendsto (fun M => U M x) atTop (𝓝 (W x))) ∧
    (∀ x, Tendsto (fun M => (U M).symm x) atTop (𝓝 (W.symm x)))

section
variable [SMulCommClass ℝ ℂ H]

theorem dyson_unitary {T : ℝ} (hT : 0 < T) :
    ∃ W : H ≃ₗᵢ[ℂ] H, D.IsEvolution T W := by
  choose U hU hV using fun M => bounded_dyson_unitary hT (D.C M)
    (D.continuous M) (D.bounded M) (fun t _ => D.compressed_skew M t)
  obtain ⟨W, hw, hwi⟩ := strong_unitary D.dense U
    (by
      rintro x ⟨m,hx⟩
      exact ⟨_, D.core_limit hx 0 T (fun M => U M x) (fun M => hU M x)⟩)
    (by
      rintro x ⟨m,hx⟩
      exact ⟨_, D.core_limit hx T 0 (fun M => (U M).symm x) (fun M => hV M x)⟩)
  refine ⟨W, ?_, ?_, U, hU, hV, hw, hwi⟩
  · intro m x hx
    rw [tendsto_nhds_unique (hw x) (D.core_limit hx 0 T (fun M => U M x) (fun M => hU M x))]
    exact (D.absolute hx 0 T).of_norm.hasSum
  · intro m x hx
    rw [tendsto_nhds_unique (hwi x)
      (D.core_limit hx T 0 (fun M => (U M).symm x) (fun M => hV M x))]
    exact (D.absolute hx T 0).of_norm.hasSum

#print axioms absolute
#print axioms dyson_unitary

end

theorem coeff_sector {m : ℕ} {x : H} (hx : D.P m x = x) (a : ℝ) (k : ℕ) (t : ℝ) :
    D.P (m+k) (D.coeff a k x t) = D.coeff a k x t := by
  rw [← D.stable hx (m+k) a k t le_rfl]
  exact D.finite_order hx _ _ _ _

section Readout
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [CompleteSpace F]

theorem zero_step {m : ℕ} {x : H} (hx : D.P m x = x) (L : H →L[ℂ] F)
    (k : ℕ) (hz : ∀ s, L (D.G s (D.coeff 0 k x s)) = 0) (t : ℝ) :
    L (D.coeff 0 (k+1) x t) = 0 := by
  rw [coeff, ← L.intervalIntegral_comp_comm
    ((D.core_integrand hx 0 k).intervalIntegrable (μ := volume) 0 t)]
  simp [Function.comp_def, hz]

/-- Alternating detector levels remove every even term from the flip amplitude. -/
theorem even_zero {m : ℕ} {x : H} (hx : D.P m x = x) {L J : H →L[ℂ] F}
    (hx0 : L x = 0)
    (hL : ∀ n s y, D.P n y = y → J y = 0 → L (D.G s y) = 0)
    (hJ : ∀ n s y, D.P n y = y → L y = 0 → J (D.G s y) = 0) (n : ℕ) (t : ℝ) :
    L (D.coeff 0 (2*n) x t) = 0 := by
  induction n generalizing t with
  | zero => exact hx0
  | succ n ih =>
    rw [Nat.mul_succ]
    apply D.zero_step hx
    intro s
    apply hL _ s _ (D.coeff_sector hx 0 (2*n+1) s)
    exact D.zero_step hx J (2*n) (fun r => hJ _ r _ (D.coeff_sector hx 0 (2*n) r) (ih r)) s

/-- Projecting the actual Dyson sum supplies every field of FlipLimit. -/
theorem projected_flip {T : ℝ} (hT : 0 < T) {W : H ≃ₗᵢ[ℂ] H}
    (hW : D.IsEvolution T W) {x : H} (hx : D.P 0 x = x) (hn : ‖x‖ = 1)
    {L J : H →L[ℂ] F} (hc : ∀ y, ‖L y‖ ≤ ‖y‖) (hx0 : L x = 0)
    (hL : ∀ n s y, D.P n y = y → J y = 0 → L (D.G s y) = 0)
    (hJ : ∀ n s y, D.P n y = y → L y = 0 → J (D.G s y) = 0) :
    ∃ f, FlipLimit (majorant (B*T) 0) ‖L (D.coeff 0 1 x T)‖ ‖L (W x)‖ f := by
  let a := fun k => L (D.coeff 0 k x T)
  have ha (k) : ‖a k‖ ≤ majorant (B*T) 0 k := by
    apply (hc _).trans
    simpa only [hn, mul_one, sub_zero, abs_of_pos hT] using D.coeff_bound hx 0 k T
  let f := fun n : ℕ => ‖∑ k ∈ Finset.range (n+3), a k‖
  have h2 : a 2 = 0 := D.even_zero hx hx0 hL hJ 1 T
  have h0 : a 0 = 0 := hx0
  have hf : f 0 = ‖a 1‖ := by simp [f, Finset.sum_range_succ, h0, h2]
  refine ⟨f, norm_nonneg _, hf, hf.le.trans (ha 1), ?_, ?_⟩
  · intro n
    dsimp only [f]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [show n+1+3 = n+3+1 by omega, Finset.sum_range_succ, add_sub_cancel_left]
    exact ha _
  · intro ε hε
    have hp : HasSum a (L (W x)) := L.hasSum (hW.forward hx)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hp.tendsto_sum_nat.norm ε hε
    refine ⟨N,fun n hn' => ?_⟩
    simpa only [Real.dist_eq, f] using hN (n+3) (by omega)
end Readout

/-- A closed linear constraint preserved by the generator on each finite
    sector is preserved by the unbounded Dyson sum. -/
theorem invariant {T : ℝ} {W : H ≃ₗᵢ[ℂ] H} (hW : D.IsEvolution T W)
    {x : H} {m : ℕ} (hx : D.P m x = x) (Q : H →L[ℂ] H) (hq : Q x = x)
    (hp : ∀ n t y, D.P n y = y → Q y = y → Q (D.G t y) = D.G t y) :
    Q (W x) = W x := by
  have hk (k : ℕ) (t : ℝ) : Q (D.coeff 0 k x t) = D.coeff 0 k x t := by
    induction k generalizing t with
    | zero => exact hq
    | succ k ih =>
      rw [coeff, ← Q.intervalIntegral_comp_comm
        ((D.core_integrand hx 0 k).intervalIntegrable (μ := volume) 0 t)]
      apply intervalIntegral.integral_congr
      intro s _
      have hf := D.finite_order hx (m+k) 0 k s
      rw [D.stable hx (m+k) 0 k s le_rfl] at hf
      exact hp _ _ _ hf (ih s)
  have h := Q.hasSum (hW.forward hx)
  simp only [hk] at h
  exact h.unique (hW.forward hx)

section DetectorModel
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Kinematics of the qubit readout on the joint space. L and J extract
    the ground and excited components. All generator laws are restricted
    to the finite-particle core. Q is joint parity and S field parity. -/
structure Probe (D : ParticleData H B) (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] where
  L : H →L[ℂ] F
  J : H →L[ℂ] F
  e : H
  g : H
  e0 : D.P 0 e = e
  g0 : D.P 0 g = g
  en : ‖e‖ = 1
  gn : ‖g‖ = 1
  ev : L e = 0
  gv : J g = 0
  split : ∀ x, ‖L x‖^2 + ‖J x‖^2 = ‖x‖^2
  flipL : ∀ n s y, D.P n y = y → J y = 0 → L (D.G s y) = 0
  flipJ : ∀ n s y, D.P n y = y → L y = 0 → J (D.G s y) = 0
  Q : H →L[ℂ] H
  S : F ≃ₗᵢ[ℂ] F
  qe : Q e = e
  qg : Q g = -g
  qL : ∀ x, L (Q x) = -S (L x)
  qJ : ∀ x, J (Q x) = S (J x)
  comm : ∀ n t y, D.P n y = y → Q (D.G t y) = D.G t (Q y)

omit [NormedSpace ℝ H] [CompleteSpace H] in
theorem neg_core {m : ℕ} {x : H} (hx : D.P m x = x) (t : ℝ) :
    D.G t (-x) = -D.G t x := by
  have h (y : H) (hy : D.P m y = y) : D.C (m+1) t y = D.G t y := by
    rw [D.compress, D.proj_mono (Nat.le_succ m) hy, D.raise m t y hy]
  rw [← h x hx, ← h (-x) (by rw [map_neg, hx]), map_neg]

namespace Probe
variable {D} (R : Probe D F)

omit [NormedSpace ℝ H] [CompleteSpace H] in
theorem contractL (x : H) : ‖R.L x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [R.split x, sq_nonneg ‖R.J x‖]

omit [NormedSpace ℝ H] [CompleteSpace H] in
theorem contractJ (x : H) : ‖R.J x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [R.split x, sq_nonneg ‖R.L x‖]

omit [NormedSpace ℝ H] [CompleteSpace H] in
theorem orthogonal {x : H} (hx : R.Q x = x ∨ R.Q x = -x) :
    ⟪R.L x, R.J x⟫ = 0 := by
  have h : ⟪R.L (R.Q x), R.J (R.Q x)⟫ = -⟪R.L x, R.J x⟫ := by
    rw [R.qL, R.qJ, inner_neg_left, R.S.inner_map_map]
  have he : ⟪R.L x, R.J x⟫ = -⟪R.L x, R.J x⟫ := by
    rcases hx with hx | hx
    · rwa [hx] at h
    · rwa [hx, map_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg] at h
  have hh : (2 : ℂ) * ⟪R.L x, R.J x⟫ = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

variable {T : ℝ} {W : H ≃ₗᵢ[ℂ] H}

theorem outputs (hW : D.IsEvolution T W) :
    reduced R.L R.J (W R.e) = diag (1 - ‖R.L (W R.e)‖ ^ 2) ∧
    reduced R.L R.J (W R.g) = diag (‖R.J (W R.g)‖ ^ 2) := by
  have he : R.Q (W R.e) = W R.e := by
    apply D.invariant hW R.e0 R.Q R.qe
    intro n t y hy hq
    rw [R.comm n t y hy, hq]
  have hg : R.Q (W R.g) = -W R.g := by
    have h := D.invariant hW R.g0 (-R.Q) (by simp [R.qg]) (by
      intro n t y hy hq
      change -(R.Q y) = y at hq
      change -(R.Q (D.G t y)) = D.G t y
      rw [R.comm n t y hy, neg_eq_iff_eq_neg.mp hq, D.neg_core hy, neg_neg])
    exact neg_eq_iff_eq_neg.mp h
  have e := R.split (W R.e)
  have g := R.split (W R.g)
  rw [W.norm_map, R.en] at e
  rw [W.norm_map, R.gn] at g
  exact ⟨reduced_diag (by ring) (by linarith) (R.orthogonal (.inl he)),
    reduced_diag (by linarith) rfl (R.orthogonal (.inr hg))⟩

variable [NormedSpace ℝ F] [CompleteSpace F]

/-- The threshold in (4.2), with r denoting the square root of the response. -/
def radius (A r : ℝ) : ℝ := min (1 / (3*A)) (Real.sqrt (Real.sqrt 6 * r / (4*A^3)))

theorem bounds {q : ℕ} {b : ℕ → ℝ} {c A : ℝ}
    (hT : 0 < T) (hq : 0 < q) (hb : 0 < b q) (hA : 0 < A)
    (hB : B*T = A*|c|) (hc : c ≠ 0) (hsmall : |c| ≤ radius A (Real.sqrt (T^2*b q)))
    (hW : D.IsEvolution T W)
    (hd : ‖R.L (D.coeff 0 1 R.e T)‖ = |c| * Real.sqrt (T^2*b q))
    (hu : R.J (D.coeff 0 1 R.g T) = 0) :
    ProbabilityBounds (‖R.L (W R.e)‖^2) (‖R.J (W R.g)‖^2) c
      (T^2*b q) A (Real.sqrt (T^2*b q)) (Real.sqrt 6) ∧
      ‖R.J (W R.g)‖ ≤ 2*(A*|c|)^3 / Real.sqrt 6 := by
  obtain ⟨f,hf⟩ := D.projected_flip hT hW R.e0 R.en R.contractL R.ev R.flipL R.flipJ
  obtain ⟨g,hg⟩ := D.projected_flip hT hW R.g0 R.gn R.contractJ R.gv R.flipJ R.flipL
  rw [hd, hB] at hf
  rw [hu, norm_zero, hB, ← mul_zero |c|] at hg
  apply theorem41_bounds (N := q) hq le_rfl hT hb hA (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<6))
    (Real.sq_sqrt (by norm_num)) (Real.sqrt_nonneg _) _ _ _ hc hsmall
    (vacuum_terms (mul_nonneg hA.le (abs_nonneg c))) hf hg
  · rw [emission_single T b hq le_rfl, Real.sq_sqrt (by positivity)]
  · rw [excitation_zero]
    norm_num
  · exact Real.sq_sqrt (by positivity)

/-- The vacuum action of the generator, before integration. Shell vectors
    include the factor -i c. No integrated response is assumed. -/
structure Spectrum (T c : ℝ) (q : ℕ) (b : ℕ → ℝ) where
  v : ℕ → F
  summable : Summable (fun n => ‖v n‖)
  noZero : v 0 = 0
  weight : ∀ n, ‖v n‖ ^ 2 = c ^ 2 * b n
  down : ∀ t : ℝ, HasSum (fun n : ℕ => harmonic T ((n : ℤ) - q) t • v n)
    (R.L (D.G t R.e))
  up : ∀ t : ℝ, HasSum (fun n : ℕ => harmonic T ((n : ℤ) + q) t • v n)
    (R.J (D.G t R.g))

theorem first_order {c : ℝ} {q : ℕ} {b : ℕ → ℝ} (hT : 0 < T) (hq : 0 < q)
    (hb : 0 < b q) (S : R.Spectrum T c q b) :
    ‖R.L (D.coeff 0 1 R.e T)‖ = |c| * Real.sqrt (T^2*b q) ∧
    R.J (D.coeff 0 1 R.g T) = 0 := by
  have he : R.L (D.coeff 0 1 R.e T) = (T : ℂ) • S.v q := by
    rw [coeff, ← R.L.intervalIntegral_comp_comm
      ((D.core_integrand R.e0 0 0).intervalIntegrable (μ := volume) 0 T)]
    exact emission_integral hT q S.v S.summable _ S.down
  constructor
  · rw [he]
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg _))).mp
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT,
      mul_pow, S.weight, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  · rw [coeff, ← R.J.intervalIntegral_comp_comm
      ((D.core_integrand R.g0 0 0).intervalIntegrable (μ := volume) 0 T)]
    exact excitation_integral hT q hq S.v S.summable _ S.up

#print axioms first_order

open scoped ComplexConjugate

/-- Endpoint conclusions for the specified cut process. The two probabilities
    are computed from the same unitary, not from an auxiliary channel model. -/
structure Endpoint (W : H ≃ₗᵢ[ℂ] H) (c A response : ℝ) : Prop where
  probabilities : ProbabilityBounds (‖R.L (W R.e)‖ ^ 2) (‖R.J (W R.g)‖ ^ 2)
    c response A (Real.sqrt response) (Real.sqrt 6)
  upAmplitude : ‖R.J (W R.g)‖ ≤ 2 * (A * |c|)^3 / Real.sqrt 6
  excited : reduced R.L R.J (W R.e) = diag (1 - ‖R.L (W R.e)‖ ^ 2)
  ground : reduced R.L R.J (W R.g) = diag (‖R.J (W R.g)‖ ^ 2)
  changed : reduced R.L R.J (W R.e) ≠ reduced R.L R.J R.e
  noRay : ∀ z : ℂ, W R.e ≠ z • R.e
  mixed : ¬ ∃ v : Bool → ℂ, reduced R.L R.J (W R.e) = fun i j => v i * conj (v j)
  noRecovery : ∀ M : Qubit →ₗ[ℂ] Qubit, (∀ ρ, PSD ρ → PSD (M ρ)) → (∀ ρ, tr (M ρ) = tr ρ) →
    ¬ (M (reduced R.L R.J (W R.g)) = diag 0 ∧ M (reduced R.L R.J (W R.e)) = diag 1)

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem endpoint {c A r : ℝ} (hW : D.IsEvolution T W)
    (h : ProbabilityBounds (‖R.L (W R.e)‖ ^ 2) (‖R.J (W R.g)‖ ^ 2)
      c r A (Real.sqrt r) (Real.sqrt 6))
    (hu : ‖R.J (W R.g)‖ ≤ 2 * (A * |c|)^3 / Real.sqrt 6) :
    R.Endpoint W c A r := by
  obtain ⟨he,hg⟩ := R.outputs hW
  have hp := h.positive.trans_le h.lower
  have h0 : reduced R.L R.J R.e = diag 1 := by
    have hn := R.split R.e
    rw [R.ev, norm_zero, R.en] at hn
    exact reduced_diag (by simp [R.ev]) (by linarith) (R.orthogonal (.inl R.qe))
  refine ⟨h, hu, he, hg, ?_, ?_, ?_, ?_⟩
  · rw [he,h0]
    intro heq
    have hpop (t : ℝ) : pop (diag t) = t := by simp [pop, diag]
    have heq' := congrArg pop heq
    rw [hpop, hpop] at heq'
    linarith
  · intro z hz
    rw [hz, map_smul, R.ev, smul_zero, norm_zero] at hp
    norm_num at hp
  · rw [he]
    exact no_ket hp (by linarith [h.upper])
  · intro M pos tp
    rw [he,hg]
    exact recovery_obstruction h M pos tp

/-- The four matrix units are sent to the four partial traces
    |W i⟩⟨W j|. Bool indices give the two detector energy levels. -/
def outputComponent (W : H ≃ₗᵢ[ℂ] H) (i k : Bool) : F :=
  (if i then R.J else R.L) (W (if k then R.e else R.g))

open scoped ComplexConjugate in
def channel (W : H ≃ₗᵢ[ℂ] H) : Qubit →ₗ[ℂ] Qubit where
  toFun ρ i j := ∑ k : Bool, ∑ l : Bool,
    ρ k l * ⟪R.outputComponent W j l, R.outputComponent W i k⟫
  map_add' x y := by
    funext i j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i j
    simp [Finset.mul_sum, mul_add, mul_assoc]

omit [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace ℝ H] [CompleteSpace H] in
theorem channel_basis (V : H ≃ₗᵢ[ℂ] H) :
    R.channel V (diag 0) = reduced R.L R.J (V R.g) ∧
    R.channel V (diag 1) = reduced R.L R.J (V R.e) := by
  constructor <;> funext i j <;> cases i <;> cases j <;>
    simp [channel, outputComponent, reduced, diag, Fintype.sum_bool]

omit [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace ℝ H] [CompleteSpace H] in
theorem no_positive_left_inverse {c A r : ℝ} (h : R.Endpoint W c A r)
    (M : Qubit →ₗ[ℂ] Qubit) (pos : ∀ ρ, PSD ρ → PSD (M ρ)) (tp : ∀ ρ, tr (M ρ) = tr ρ) :
    ¬ Function.LeftInverse M (R.channel W) := by
  intro hi
  apply h.noRecovery M pos tp
  rw [← (R.channel_basis W).1, ← (R.channel_basis W).2]
  exact ⟨hi _, hi _⟩

/- A channel of the form UρU† maps the excited input to the outer product
    of the excited column with itself. This fails even for arbitrary U. -/
omit [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace ℝ H] [CompleteSpace H] in
theorem no_conjugation {c A r : ℝ} (h : R.Endpoint W c A r) :
    ¬ ∃ U : Qubit, ∀ (ρ : Qubit) (i j : Bool), R.channel W ρ i j =
      ∑ k : Bool, ∑ l : Bool, U i k * ρ k l * conj (U j l) := by
  rintro ⟨U,hU⟩
  apply h.mixed
  refine ⟨fun i => U i true, ?_⟩
  rw [← (R.channel_basis W).2]
  funext i j
  simpa [diag, Fintype.sum_bool] using hU (diag 1) i j

omit [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace ℝ H] [CompleteSpace H] in
theorem channel_ne_id {c A r : ℝ} (h : R.Endpoint W c A r) :
    (R.channel W : Qubit → Qubit) ≠ id := by
  intro he
  have hb := (R.channel_basis W).2
  have h1 : R.channel W (diag 1) = diag 1 := congrFun he (diag 1)
  apply h.mixed
  rw [← hb, h1]
  refine ⟨fun i => if i then 1 else 0, ?_⟩
  funext i j
  cases i <;> cases j <;> simp [diag]

#print axioms channel_ne_id
#print axioms no_positive_left_inverse
#print axioms no_conjugation

variable [SMulCommClass ℝ ℂ H]

/-- Main analytic result, including the threshold, strict positivity, mixed
    output and impossibility of positive trace-preserving recovery. -/
theorem theorem41_shell {c G₀ : ℝ} {q : ℕ} {b : ℕ → ℝ}
    (hT : 0 < T) (hq : 0 < q) (hG : 0 < G₀) (hB : B = 2*G₀*|c|)
    (hb : 0 < b q) (S : R.Spectrum T c q b)
    (hc : c ≠ 0) (hsmall : |c| ≤ radius (2*G₀*T) (Real.sqrt (T^2*b q))) :
    ∃ W : H ≃ₗᵢ[ℂ] H, D.IsEvolution T W ∧ R.Endpoint W c (2*G₀*T) (T^2*b q) := by
  obtain ⟨V,hV⟩ := D.dyson_unitary hT
  obtain ⟨hd,hu⟩ := R.first_order hT hq hb S
  have hA : 0 < 2*G₀*T := by positivity
  obtain ⟨hp,ha⟩ := R.bounds hT hq hb hA (by rw [hB]; ring) hc hsmall hV hd hu
  exact ⟨V,hV,R.endpoint hV hp ha⟩

#print axioms theorem41_shell

/-- Theorem 4.1 at the level of a particle filtration and a specified radial
    shell representation. The normalized profile and its phase are supplied
    as a probability measure and a measurable real-valued function. -/
theorem theorem41 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (phase : X → ℝ) (hφ : Measurable phase)
    {a c G₀ : ℝ} {q : ℕ} {b : ℕ → ℝ}
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    (hphase : ∀ᵐ x ∂μ, |phase x| ≤ 2*Real.pi*q*a/T)
    (hrad : b q = (q : ℝ) / T^2 * ‖∫ x, Complex.exp ((phase x : ℂ) * Complex.I) ∂μ‖ ^ 2)
    (hG : 0 < G₀) (hB : B = 2*G₀*|c|) (S : R.Spectrum T c q b)
    (hc : c ≠ 0) (hsmall : |c| ≤ radius (2*G₀*T) (Real.sqrt (T^2*b q))) :
    (0 < (q : ℝ) * Real.cos (2*Real.pi*q*a/T)^2) ∧
    (q : ℝ) * Real.cos (2*Real.pi*q*a/T)^2 ≤ T^2*b q ∧
    ∃ W : H ≃ₗᵢ[ℂ] H, D.IsEvolution T W ∧ R.Endpoint W c (2*G₀*T) (T^2*b q) ∧
      (W : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) ∧
      (R.channel W : Qubit → Qubit) ≠ id ∧
      (¬ ∃ U : Qubit, ∀ (ρ : Qubit) (i j : Bool), R.channel W ρ i j =
        ∑ k : Bool, ∑ l : Bool, U i k * ρ k l * conj (U j l)) ∧
      ∀ M : Qubit →ₗ[ℂ] Qubit, (∀ ρ, PSD ρ → PSD (M ρ)) → (∀ ρ, tr (M ρ) = tr ρ) →
        ¬ Function.LeftInverse M (R.channel W) := by
  obtain ⟨hb,hp,hle⟩ := radial_shell μ phase hφ hT hq ha haq hphase hrad
  obtain ⟨V,hV,he⟩ := R.theorem41_shell hT hq hG hB hb S hc hsmall
  exact ⟨hp, hle, V, hV, he, (hilbert_unitary V).1, R.channel_ne_id he,
    R.no_conjugation he, R.no_positive_left_inverse he⟩

#print axioms theorem41

end Probe
end DetectorModel

end ParticleData
end
end Detector

namespace Detector
open Filter Topology Asymptotics
noncomputable section

theorem harmonic_period {T : ℝ} (hT : 0 < T) (m : ℤ) : harmonic T m T = 1 := by
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  unfold harmonic
  rw [mul_assoc, div_mul_cancel₀ _ ht]
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  ring

/-- Free recurrence on a space with an integer harmonic decomposition.
    A common overall phase may be removed before applying this lemma. -/
theorem free_recurrence {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : ℝ → E → E) (v : E → ℕ → E) (m : ℕ → ℤ)
    (h : ∀ x t, HasSum (fun n => harmonic T (m n) t • v x n) (U t x)) :
    U T = U 0 := by
  funext x
  have hT' := h x T
  have h0 := h x 0
  simp only [harmonic_period hT, one_smul] at hT'
  simp [harmonic] at h0
  exact hT'.unique h0

/-- Explicit remainder estimates for a family imply the stated fourth-order
    asymptotic on the punctured neighbourhood, with a fixed response F. -/
theorem population_bigO {p u : ℝ → ℝ} {A F r s δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ c : ℝ, c ≠ 0 → |c| ≤ δ → ProbabilityBounds (p c) (u c) c F A r s) :
    (fun c => p c - c ^ 2 * F) =O[𝓝[≠] (0:ℝ)] (fun c => c ^ 4) := by
  apply IsBigO.of_bound (4 * A ^ 3 * r / s + 2 * A ^ 6 / 3)
  have hnear : ∀ᶠ c in 𝓝[≠] (0 : ℝ), |c| < min δ 1 := by
    have h := Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ zero_lt_one)
    simpa [Metric.mem_ball, Real.dist_eq] using
      (show ∀ᶠ c in 𝓝[≠] (0 : ℝ), c ∈ Metric.ball (0 : ℝ) (min δ 1) from
        nhdsWithin_le_nhds h)
  filter_upwards [hnear, self_mem_nhdsWithin] with c hc hn
  obtain ⟨hd,h1⟩ := lt_min_iff.mp hc
  simp only [Real.norm_eq_abs, abs_pow]
  apply (hf c hn hd.le).remainder.trans
  rw [add_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one (abs_nonneg _) h1.le (by decide : 4 ≤ 6)

#print axioms free_recurrence
#print axioms population_bigO
end
end Detector

#print axioms Detector.ParticleData.stable
#print axioms Detector.ParticleData.coeff_bound
#print axioms Detector.ParticleData.core_integrand
#print axioms Detector.ParticleData.even_zero
#print axioms Detector.ParticleData.projected_flip
#print axioms Detector.ParticleData.Probe.outputs
#print axioms Detector.ParticleData.Probe.bounds
#print axioms Detector.ParticleData.Probe.endpoint
