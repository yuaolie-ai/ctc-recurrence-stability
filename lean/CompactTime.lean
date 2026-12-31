import Detector
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Compact-time quantum field and the radial detector

* Detector.Shell.quotient_state constructs the spectral vacuum on Schwartz
  tests on the cover. Its two-point functional is continuous, positive,
  invariant under a change of lift by one period, and a massless bisolution.
* Detector.Shell.field_two_point realizes it in the occupation Fock space
  over the full angular one-particle Hilbert space. PeriodicTest is the
  quotient by the span of period-translation differences. periodic_two_point
  and periodic_ccr descend the fields and the two-point form to this quotient.
* Detector.Boson.Smear.theorem41 starts with a normalized radial profile on
  Euclidean three-space. No field cutoffs, spectral weights or summability
  conditions are supplied to that theorem. The Hilbert space includes
  every angular mode. Only the normalized constant direction on each
  positive-frequency shell couples to the radial profile.
* Detector.Boson.Smear.packet_fourier and Detector.Boson.Profile.field_identification
  identify the interaction on the full finite-particle core with a Segal
  field whose wave function is the fixed-time spatial Fourier restriction.
  Detector.Shell.time_covariance and Detector.Boson.Profile.B_translate
  verify that the same free unitary implements both translations.

Detector.lean supplies the unbounded Dyson theorem and endpoint arguments.
Neither frequencies nor particle numbers are truncated in the final dynamics.
The distributional equivalence with the image prescription, F-locality
and microlocal Hadamard regularity are separate questions.
-/

open scoped ComplexInnerProductSpace ComplexConjugate
open Filter Topology
namespace Detector.Boson
noncomputable section

/-- Occupation representation of the symmetric Fock space over a Hilbert
    basis with arbitrary index type. Each configuration has finite support. -/
abbrev Occ (ι : Type) := ι →₀ ℕ
abbrev Fock (ι : Type) := lp (fun _ : Occ ι => ℂ) 2

section Generic
open scoped Classical
variable {ι : Type}

def number (a : Occ ι) : ℕ := a.sum (fun _ k => k)

theorem number_add_single (a : Occ ι) (i : ι) :
    number (a + Finsupp.single i 1) = number a + 1 := by
  simp [number, Finsupp.sum_add_index']

theorem sub_single_add_back (a : Occ ι) (i : ι) (h : a i ≠ 0) :
    a - Finsupp.single i 1 + Finsupp.single i 1 = a := by
  ext j
  by_cases he : i = j
  · subst j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne he]

theorem number_sub_single (a : Occ ι) (i : ι) (h : a i ≠ 0) :
    number (a - Finsupp.single i 1) + 1 = number a := by
  rw [← number_add_single, sub_single_add_back a i h]

theorem occ_le_number (a : Occ ι) (i : ι) : a i ≤ number a := by
  by_cases h : a i = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)

def ket (a : Occ ι) : Fock ι := lp.single 2 a 1
theorem ket_self (a : Occ ι) : ket a a = 1 := lp.single_apply_self _ _ _
theorem ket_other {a b : Occ ι} (h : b ≠ a) : ket a b = 0 := lp.single_apply_ne _ _ _ h
theorem ket_inner (a : Occ ι) (x : Fock ι) : ⟪ket a, x⟫ = x a := by
  rw [ket, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

def row (m : ℕ) (i : ι) (x : Fock ι) (a : Occ ι) : ℂ :=
  if number a < m then (Real.sqrt ((a i : ℝ)+1) : ℂ) * x (a+Finsupp.single i 1) else 0

def charge (m : ℕ) (i : ι) (x : Fock ι) (a : Occ ι) : ℝ :=
  if number a ≤ m then (a i : ℝ) * ‖x a‖ ^ 2 else 0

theorem row_identity (m : ℕ) (i : ι) (x : Fock ι) (a : Occ ι) :
    ‖row m i x a‖ ^ 2 = charge m i x (a + Finsupp.single i 1) := by
  simp only [row, charge, number_add_single, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one]
  split_ifs <;> first | omega | simp [norm_mul, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (a i : ℝ)+1)]

theorem row_sum (m : ℕ) (i : ι) (x : Fock ι) (s : Finset (Occ ι)) :
    ∑ a ∈ s, ‖row m i x a‖ ^ 2 ≤ m * ‖x‖ ^ 2 := by
  let g := fun a : Occ ι => a + Finsupp.single i 1
  have hi : Function.Injective g := fun _ _ h => add_right_cancel h
  have hn : ∑ a ∈ (s.image g), ‖x a‖^2 ≤ ‖x‖^2 := by
    simpa using lp.sum_rpow_le_norm_rpow (by norm_num) x (s.image g)
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m))
  rw [Finset.sum_image hi.injOn, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [row_identity]
  change charge m i x (g a) ≤ _
  unfold charge
  split
  · next h => exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((occ_le_number _ _).trans h)) (sq_nonneg _)
  · positivity

def lower (m : ℕ) (i : ι) : Fock ι →L[ℂ] Fock ι :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨row m i x, memℓp_gen' (C := m * ‖x‖^2) (fun s => by
        simpa using row_sum m i x s)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext a
        change row m i (x+y) a = row m i x a + row m i y a
        simp only [row, lp.coeFn_add, Pi.add_apply]
        split <;> ring
      map_smul' := by
        intro c x
        apply lp.ext
        funext a
        change row m i (c • x) a = c * row m i x a
        simp only [row, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split <;> ring }
    (Real.sqrt m) (by
      intro x
      apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
      intro s
      simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] using row_sum m i x s)

theorem lower_apply (m : ℕ) (i : ι) (x : Fock ι) (a : Occ ι) :
    lower m i x a = if number a < m then (Real.sqrt ((a i : ℝ)+1) : ℂ) * x (a + Finsupp.single i 1) else 0 := rfl

theorem lower_norm (m : ℕ) (i : ι) : ‖lower m i‖ ≤ Real.sqrt m := by
  refine (lower m i).opNorm_le_bound (Real.sqrt_nonneg _) (fun x => ?_)
  apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
  intro s
  simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] using row_sum m i x s

theorem lower_ket (m : ℕ) (i : ι) (a : Occ ι) :
    lower m i (ket a) =
      if a i = 0 ∨ m < number a then 0 else
        (Real.sqrt (a i) : ℂ) • ket (a - Finsupp.single i 1) := by
  apply lp.ext
  funext b
  rw [lower_apply]
  by_cases ha : b + Finsupp.single i 1 = a
  · subst a
    have hr : b + Finsupp.single i 1 - Finsupp.single i 1 = b := by
      ext j
      simp only [Finsupp.tsub_apply, Finsupp.add_apply]
      omega
    simp only [ket_self, mul_one, number_add_single, hr, Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, false_or]
    split_ifs <;> simp_all [lp.coeFn_smul, ket_self] <;> omega
  · rw [ket_other ha]
    split_ifs
    all_goals first | rfl | simp
    all_goals
      have hn : b ≠ a - Finsupp.single i 1 := by
        intro he
        exact ha (by rw [he, sub_single_add_back _ _ (by omega)])
      simp [lp.coeFn_smul, ket_other hn]

theorem adjoint_lower_apply (m : ℕ) (i : ι) (x : Fock ι) (a : Occ ι) :
    (ContinuousLinearMap.adjoint (lower m i) x) a =
      if a i = 0 ∨ m < number a then 0 else (Real.sqrt (a i) : ℂ) * x (a - Finsupp.single i 1) := by
  rw [← ket_inner, ContinuousLinearMap.adjoint_inner_right, lower_ket]
  split
  · simp
  · rw [inner_smul_left, ket_inner, Complex.conj_ofReal]

theorem number_partial (a : Occ ι) (s : Finset ι) : ∑ i ∈ s, a i ≤ number a := by
  rw [number, Finsupp.sum_of_support_subset a (s := s ∪ a.support) Finset.subset_union_right (fun _ v => v)
    (by intros; rfl)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.zero_le _)

/-- Sum over the occupied modes before using the sector bound. This is what
    yields the one-particle norm, even for infinitely many active modes. -/
theorem row_joint (m : ℕ) (x : Fock ι) (s : Finset ι) (r : Finset (Occ ι)) :
    ∑ i ∈ s, ∑ a ∈ r, ‖row m i x a‖^2 ≤ m * ‖x‖^2 := by
  let g := fun i (a : Occ ι) => a + Finsupp.single i 1
  let t := s.biUnion (fun i => r.image (g i))
  have hn : ∑ a ∈ t, ‖x a‖^2 ≤ ‖x‖^2 := by
    simpa using lp.sum_rpow_le_norm_rpow (by norm_num) x t
  calc
    _ ≤ ∑ i ∈ s, ∑ b ∈ t, charge m i x b := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : Function.Injective (g i) := fun _ _ h => add_right_cancel h
      have hsub : r.image (g i) ⊆ t := fun _ ha => Finset.mem_biUnion.mpr ⟨i,hi,ha⟩
      have hpos : ∀ b ∈ t, b ∉ r.image (g i) → 0 ≤ charge m i x b := by
        intro b _ _
        unfold charge
        split <;> positivity
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub hpos)
      rw [Finset.sum_image hin.injOn]
      simp only [row_identity, g, le_refl]
    _ ≤ m * (∑ b ∈ t, ‖x b‖^2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : number b ≤ m
      · simp only [charge, if_pos hb, ← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast (number_partial b s).trans hb
      · simp only [charge, if_neg hb, Finset.sum_const_zero]
        positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

theorem lower_sum_bound (m : ℕ) (w : ι → ℂ) (s : Finset ι) :
    ‖∑ i ∈ s, w i • lower m i‖ ≤ Real.sqrt (∑ i ∈ s, ‖w i‖^2) * Real.sqrt m := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
  intro r
  have hh (a : Occ ι) :
      ‖((∑ i ∈ s, w i • lower m i) x) a‖^2 ≤
        (∑ i ∈ s, ‖w i‖^2) * ∑ i ∈ s, ‖row m i x a‖^2 := by
    rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    change ‖∑ i ∈ s, w i * row m i x a‖^2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h := Finset.sum_le_sum (s := r) (fun a _ => hh a)
  rw [← Finset.mul_sum, Finset.sum_comm] at h
  have he := h.trans (mul_le_mul_of_nonneg_left (row_joint m x s r)
    (Finset.sum_nonneg (fun i (_ : i ∈ s) => sq_nonneg ‖w i‖)))
  simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
    Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ s) => sq_nonneg ‖w i‖)), mul_assoc] using he

/-- Diagonal contractions on the full occupation Hilbert space. -/
private theorem diag_sum (d : Occ ι → ℂ) (hd : ∀ a, ‖d a‖ ≤ 1) (x : Fock ι) (s : Finset (Occ ι)) :
    ∑ a ∈ s, ‖d a * x a‖ ^ (2 : ENNReal).toReal ≤ ‖x‖ ^ (2 : ENNReal).toReal := by
  refine le_trans (Finset.sum_le_sum ?_) (lp.sum_rpow_le_norm_rpow (by norm_num) x s)
  intro a _
  apply Real.rpow_le_rpow (norm_nonneg _) _ ENNReal.toReal_nonneg
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hd a)

def mulOp (d : Occ ι → ℂ) (hd : ∀ a, ‖d a‖ ≤ 1) : Fock ι →L[ℂ] Fock ι :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun a => d a * x a, memℓp_gen' (diag_sum d hd x)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext a
        change d a * (x a + y a) = d a * x a + d a * y a
        ring
      map_smul' := by
        intro c x
        apply lp.ext
        funext a
        change d a * (c * x a) = c * (d a * x a)
        ring } 1 (by
      intro x
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (diag_sum d hd x))

theorem mulOp_contract (d : Occ ι → ℂ) (hd : ∀ a, ‖d a‖ ≤ 1) (x : Fock ι) :
    ‖mulOp d hd x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (diag_sum d hd x)

def P (m : ℕ) : Fock ι →L[ℂ] Fock ι :=
  mulOp (fun a => if number a ≤ m then 1 else 0) (by intro a; dsimp only; split <;> simp)

theorem p_apply (m : ℕ) (x : Fock ι) (a : Occ ι) :
    P m x a = if number a ≤ m then x a else 0 := by
  change (if number a ≤ m then (1:ℂ) else 0) * x a = _
  split <;> simp

theorem p_fix {m : ℕ} {x : Fock ι} : P m x = x ↔ ∀ a, m < number a → x a = 0 := by
  constructor
  · intro h a ha
    have hh := p_apply m x a
    rwa [h, if_neg (not_le.mpr ha)] at hh
  · intro h
    apply lp.ext
    funext a
    rw [p_apply]
    split
    · rfl
    · exact (h a (by omega)).symm

theorem p_nested (m n : ℕ) (x : Fock ι) : P m (P n x) = P (min m n) x := by
  apply lp.ext
  funext a
  simp only [p_apply, le_min_iff]
  split_ifs <;> simp_all

theorem p_contract (m : ℕ) (x : Fock ι) : ‖P m x‖ ≤ ‖x‖ := mulOp_contract _ _ _

theorem p_symmetric (m : ℕ) (x y : Fock ι) : ⟪x,P m y⟫ = ⟪P m x,y⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro a
  simp only [p_apply]
  split <;> simp

theorem p_dense : Dense {x : Fock ι | ∃ m, P m x = x} := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
  apply Eventually.of_forall
  intro s
  refine ⟨s.sup number, ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply p_fix.mpr
  intro b hb
  apply lp.single_apply_ne
  rintro rfl
  exact (not_lt_of_ge (Finset.le_sup (f := number) ha)) hb

def parityOp : Fock ι →L[ℂ] Fock ι :=
  mulOp (fun a => (-1) ^ number a) (by intro a; simp)

theorem parityOp_apply (x : Fock ι) (a : Occ ι) : parityOp x a = (-1)^number a * x a := rfl

theorem parity_twice (x : Fock ι) : parityOp (parityOp x) = x := by
  apply lp.ext
  funext a
  rw [parityOp_apply, parityOp_apply, ← mul_assoc, ← mul_pow]
  simp

def parity : Fock ι ≃ₗᵢ[ℂ] Fock ι where
  toLinearEquiv := LinearEquiv.ofLinear parityOp.toLinearMap parityOp.toLinearMap
    (LinearMap.ext parity_twice) (LinearMap.ext parity_twice)
  norm_map' x := by
    change ‖parityOp x‖ = ‖x‖
    have h (y : Fock ι) : ‖parityOp y‖ ≤ ‖y‖ := mulOp_contract _ _ _
    exact le_antisymm (h x) (by simpa only [parity_twice] using h (parityOp x))

theorem parity_apply (x : Fock ι) (a : Occ ι) : parity x a = (-1)^number a * x a := rfl

theorem parity_p (m : ℕ) (x : Fock ι) : parity (P m x) = P m (parity x) := by
  apply lp.ext
  funext a
  rw [parity_apply, p_apply, p_apply, parity_apply]
  split <;> simp

open ContinuousLinearMap (adjoint)

/-- A compressed Segal field in one oscillator, with the complex conjugation
    on the annihilation coefficient. -/
def term (m : ℕ) (i : ι) (z : ℂ) (x : Fock ι) : Fock ι :=
  conj z • lower m i x + z • adjoint (lower m i) x

theorem term_compress {m n : ℕ} (hmn : m ≤ n) (i : ι) (z : ℂ) (x : Fock ι) :
    P m (term n i z (P m x)) = term m i z x := by
  have hl : P m (lower n i (P m x)) = lower m i x := by
    apply lp.ext
    funext a
    simp only [p_apply, lower_apply, number_add_single]
    split_ifs <;> first | rfl | omega | simp
  have hr : P m (adjoint (lower n i) (P m x)) = adjoint (lower m i) x := by
    apply lp.ext
    funext a
    by_cases h : a i = 0
    · simp [p_apply, adjoint_lower_apply, h]
    · have hh := number_sub_single a i h
      simp only [p_apply, adjoint_lower_apply]
      split_ifs <;> first | rfl | omega
  rw [term, term, map_add, map_smul, map_smul, hl, hr]

theorem term_stable {m n : ℕ} (hmn : m+1 ≤ n) (i : ι) (z : ℂ) {x : Fock ι} (hx : P m x = x) :
    term n i z x = term (m+1) i z x := by
  have hl : lower n i x = lower (m+1) i x := by
    apply lp.ext
    funext a
    simp only [lower_apply]
    by_cases h : number a < m+1
    · rw [if_pos h, if_pos (h.trans_le hmn)]
    · have hz := p_fix.mp hx (a + Finsupp.single i 1) (by rw [number_add_single]; omega)
      simp [hz]
  have hr : adjoint (lower n i) x = adjoint (lower (m+1) i) x := by
    apply lp.ext
    funext a
    simp only [adjoint_lower_apply]
    by_cases h : a i = 0
    · simp [h]
    by_cases ha : number a ≤ m+1
    · rw [if_neg (by omega), if_neg (by omega)]
    · have hh := number_sub_single a i h
      have hz := p_fix.mp hx (a - Finsupp.single i 1) (by omega)
      simp [hz]
  rw [term, term, hl, hr]

theorem term_odd (m : ℕ) (i : ι) (z : ℂ) (x : Fock ι) :
    parityOp (term m i z x) = -term m i z (parityOp x) := by
  have hl : parityOp (lower m i x) = -lower m i (parityOp x) := by
    apply lp.ext
    funext a
    simp only [parityOp_apply, lp.coeFn_neg, Pi.neg_apply, lower_apply, number_add_single]
    split <;> ring
  have hr : parityOp (adjoint (lower m i) x) = -adjoint (lower m i) (parityOp x) := by
    apply lp.ext
    funext a
    simp only [parityOp_apply, lp.coeFn_neg, Pi.neg_apply, adjoint_lower_apply]
    split
    · simp
    · next h =>
      rw [← number_sub_single a i (by omega), pow_succ]
      ring
  rw [term, term, map_add, map_smul, map_smul, hl, hr, smul_neg, smul_neg, neg_add]

def vacuum : Fock ι := ket 0

def mono (i : ι) : Fock ι := ket (Finsupp.single i 1)

theorem ket_norm (a : Occ ι) : ‖ket a‖ = 1 := by
  unfold ket
  rw [lp.norm_single (by norm_num), norm_one]

theorem vac0 : P (ι := ι) 0 vacuum = vacuum := by
  apply p_fix.mpr
  intro a ha
  apply ket_other
  rintro rfl
  simp [number] at ha

theorem vacEven : parity (ι := ι) vacuum = vacuum := by
  apply lp.ext
  funext a
  rw [parity_apply]
  by_cases h : a = 0
  · simp [h, number]
  · simp [vacuum, ket_other h]

theorem lower_vacuum (m : ℕ) (i : ι) : lower m i vacuum = 0 := by
  apply lp.ext
  funext a
  have hn : a + Finsupp.single i 1 ≠ (0 : Occ ι) := by
    intro he
    have h := number_add_single a i
    rw [he] at h
    simp [number] at h
  simp [lower_apply, vacuum, ket_other hn]

theorem create_vacuum (m : ℕ) (i : ι) : adjoint (lower (m+1) i) vacuum = mono i := by
  apply lp.ext
  funext a
  rw [adjoint_lower_apply]
  by_cases h : a = Finsupp.single i 1
  · subst a
    have h1 : number (Finsupp.single i 1) = 1 := by
      simp [number]
    simp [h1, mono, vacuum, ket_self, Finsupp.single_eq_same]
  · rw [mono, ket_other h]
    split
    · rfl
    · next hi =>
      have hs : a - Finsupp.single i 1 ≠ (0 : Occ ι) := by
        intro he
        have hh := sub_single_add_back a i (by omega)
        rw [he, zero_add] at hh
        exact h hh.symm
      rw [vacuum, ket_other hs, mul_zero]

theorem term_vacuum (m : ℕ) (i : ι) (z : ℂ) :
    term (m+1) i z vacuum = z • mono i := by
  rw [term, lower_vacuum, smul_zero, zero_add, create_vacuum]

theorem term_fixed (m : ℕ) (i : ι) (z : ℂ) (x : Fock ι) :
    P m (term m i z x) = term m i z x := by
  have h := term_compress (le_refl m) i z x
  calc
    _ = P m (P m (term m i z (P m x))) := congrArg (P m) h.symm
    _ = _ := by rw [p_nested, min_self, h]

/-- Commuting annihilators. The two cutoff tests are the same in either order. -/
theorem lower_comm (m : ℕ) (i j : ι) (x : Fock ι) : lower m i (lower m j x) = lower m j (lower m i x) := by
  by_cases hij : i = j
  · rw [hij]
  apply lp.ext
  funext a
  simp only [lower_apply, number_add_single, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
    Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
  rw [add_right_comm a (Finsupp.single j 1) (Finsupp.single i 1)]
  split_ifs <;> ring

theorem create_comm (m : ℕ) (i j : ι) (x : Fock ι) :
    adjoint (lower m i) (adjoint (lower m j) x) =
      adjoint (lower m j) (adjoint (lower m i) x) := by
  have h : (lower m j).comp (lower m i) = (lower m i).comp (lower m j) :=
    ContinuousLinearMap.ext (lower_comm m j i)
  have he := congrArg adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at he
  exact DFunLike.congr_fun he x

private theorem remove_add (a : Occ ι) (i j : ι) (h : i ≠ j) :
    a + Finsupp.single i 1 - Finsupp.single j 1 =
      a - Finsupp.single j 1 + Finsupp.single i 1 := by
  ext k
  by_cases hi : i = k
  · subst k
    simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h.symm]
  · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi]

theorem mixed_off {m : ℕ} {i j : ι} (hij : i ≠ j) {x : Fock ι} (hx : P m x = x) :
    lower (m+1) i (adjoint (lower (m+1) j) x) =
      adjoint (lower (m+1) j) (lower (m+1) i x) := by
  apply lp.ext
  funext a
  simp only [lower_apply, adjoint_lower_apply, number_add_single, Finsupp.add_apply,
    Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij),
    add_zero, tsub_zero, remove_add a i j hij]
  by_cases hz : a j = 0
  · simp [hz]
  have hn := number_sub_single a j hz
  by_cases ha : number a ≤ m
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    ring
  · have he := p_fix.mp hx (a - Finsupp.single j 1 + Finsupp.single i 1)
      (by rw [number_add_single]; omega)
    simp [he]

private theorem sq_smul {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    (Real.sqrt b : ℂ) * ((Real.sqrt b : ℂ) * z) = (b : ℂ) * z := by
  rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hb]

theorem mixed_diag {m : ℕ} (i : ι) {x : Fock ι} (hx : P m x = x) :
    lower (m+1) i (adjoint (lower (m+1) i) x) =
      adjoint (lower (m+1) i) (lower (m+1) i x) + x := by
  apply lp.ext
  funext a
  have hb : a + Finsupp.single i 1 - Finsupp.single i 1 = a := by
    ext j
    simp only [Finsupp.tsub_apply, Finsupp.add_apply]
    omega
  simp only [lp.coeFn_add, Pi.add_apply, lower_apply, adjoint_lower_apply, number_add_single,
    Finsupp.add_apply, Finsupp.single_eq_same, hb, Nat.cast_add, Nat.cast_one]
  by_cases hi : a i = 0
  · by_cases h : number a ≤ m
    · simp [hi, show number a < m+1 by omega, show ¬m+1 < number a + 1 by omega]
    · simp [hi, p_fix.mp hx a (by omega)]
  have hn := number_sub_single a i hi
  rw [sub_single_add_back _ _ hi, Finsupp.tsub_apply, Finsupp.single_eq_same,
    Nat.cast_sub (by omega : 1 ≤ a i), Nat.cast_one, sub_add_cancel]
  by_cases h : number a ≤ m
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      sq_smul (by positivity), sq_smul (by positivity)]
    push_cast
    ring
  · simp [p_fix.mp hx a (by omega)]

/-- Exact mixed CCR on every finite-particle vector. One spare particle
    level prevents the spurious boundary term of a truncated oscillator. -/
theorem mode_ccr {m : ℕ} (i j : ι) {x : Fock ι} (hx : P m x = x) :
    lower (m+1) i (adjoint (lower (m+1) j) x) -
      adjoint (lower (m+1) j) (lower (m+1) i x) = if i = j then x else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, mixed_diag i hx, add_sub_cancel_left]
  · rw [if_neg h, mixed_off h hx, sub_self]

#print axioms mode_ccr
#print axioms lower_comm
#print axioms create_comm

/-- Arbitrary square-summable one-particle data, including all angular
    degrees of freedom. No ℓ¹ condition is needed to smear the full field. -/
abbrev Coeff (ι : Type) := lp (fun _ : ι => ℂ) 2

def annihilator (m : ℕ) (g : Coeff ι) : Fock ι →L[ℂ] Fock ι :=
  ∑' i, conj (g i) • lower m i

theorem coeff_square (g : Coeff ι) : HasSum (fun i => ‖g i‖^2) (‖g‖^2) := by
  simpa using lp.hasSum_norm (by norm_num) g

theorem ann_sum (m : ℕ) (g : Coeff ι) :
    HasSum (fun i => conj (g i) • lower m i) (annihilator m g) := by
  apply Summable.hasSum
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  have hδ : 0 < ε / (Real.sqrt m + 1) := by positivity
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (coeff_square g).summable _ (pow_pos hδ 2)
  refine ⟨s, fun t ht => ?_⟩
  apply (lower_sum_bound m (fun i => conj (g i)) t).trans_lt
  simp only [Complex.norm_conj]
  have hsq : Real.sqrt (∑ i ∈ t, ‖g i‖^2) < ε / (Real.sqrt m + 1) := by
    apply (Real.sqrt_lt' hδ).mpr
    exact (le_abs_self _).trans_lt (hs t ht)
  exact (mul_le_mul_of_nonneg_left (by linarith : Real.sqrt m ≤ Real.sqrt m + 1)
    (Real.sqrt_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).mp hsq)

def segalCut (m : ℕ) (g : Coeff ι) :=
  annihilator m g + adjoint (annihilator m g)

theorem segal_sum (m : ℕ) (g : Coeff ι) (x : Fock ι) :
    HasSum (fun i => term m i (g i) x) (segalCut m g x) := by
  have h := ann_sum m g
  have ha := h.map adjoint adjoint.continuous
  have hsum := (ContinuousLinearMap.apply ℂ (Fock ι) x).hasSum (h.add ha)
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Function.comp_apply, map_smulₛₗ, Complex.conj_conj,
    segalCut, term] using hsum

def segal (g : Coeff ι) (x : Fock ι) : Fock ι :=
  if h : ∃ m, P m x = x then segalCut (Nat.find h+1) g x else 0

theorem segal_core (g : Coeff ι) {x : Fock ι} {m : ℕ} (hx : P m x = x) :
    segal g x = segalCut (m+1) g x := by
  have h : ∃ k, P k x = x := ⟨m,hx⟩
  rw [segal, dif_pos h]
  have hv := segal_sum (m+1) g x
  simp only [term_stable (Nat.succ_le_succ (Nat.find_min' h hx)) _ _ (Nat.find_spec h)] at hv
  exact ((segal_sum (Nat.find h+1) g x).unique hv)

theorem segal_vac (g : Coeff ι) :
    HasSum (fun i => g i • mono i) (segal g vacuum) := by
  rw [segal_core g vac0]
  simpa only [term_vacuum] using segal_sum (0+1) g vacuum

theorem mono_inner (i j : ι) : ⟪mono i,mono j⟫ = if j = i then 1 else 0 := by
  rw [mono, mono, ket_inner]
  by_cases h : j = i
  · rw [h, if_pos rfl, ket_self]
  · rw [if_neg h, ket_other]
    exact fun he => h (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) he.symm)

theorem coordinate (g : Coeff ι) (i : ι) :
    ⟪mono i,segal g vacuum⟫ = g i := by
  have h := (innerSL ℂ (mono i)).hasSum (segal_vac g)
  apply h.unique
  convert hasSum_ite_eq i (g i) using 1
  funext j
  change ⟪mono i, g j • mono j⟫ = _
  rw [inner_smul_right, mono_inner]
  split <;> simp_all

theorem segal_pair (g h : Coeff ι) :
    ⟪segal g vacuum, segal h vacuum⟫ = ⟪g,h⟫ := by
  have hp := (innerSL ℂ (segal g vacuum)).hasSum (segal_vac h)
  apply hp.unique
  apply (lp.hasSum_inner (𝕜 := ℂ) g h).congr_fun
  intro i
  change ⟪segal g vacuum, h i • mono i⟫ = _
  rw [inner_smul_right, ← inner_conj_symm, coordinate, RCLike.inner_apply]

theorem segal_raise (g : Coeff ι) {x : Fock ι} {m : ℕ} (hx : P m x = x) :
    P (m+1) (segal g x) = segal g x := by
  rw [segal_core g hx]
  have h := (P (m+1)).hasSum (segal_sum (m+1) g x)
  simp only [term_fixed] at h
  exact h.unique (segal_sum _ _ _)

theorem segal_symm (g : Coeff ι) {x y : Fock ι} {m : ℕ} (hx : P m x = x) (hy : P m y = y) :
    ⟪x,segal g y⟫ = ⟪segal g x,y⟫ := by
  rw [segal_core g hx, segal_core g hy]
  simp only [segalCut, ContinuousLinearMap.add_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm]

theorem segal_two_point (g h : Coeff ι) :
    ⟪vacuum,segal g (segal h vacuum)⟫ = ⟪g,h⟫ := by
  have hv : P 1 (vacuum : Fock ι) = vacuum := by
    rw [← vac0 (ι := ι), p_nested, min_eq_right (by decide : 0 ≤ 1)]
  rw [segal_symm g hv (segal_raise h vac0), segal_pair]

#print axioms segal_two_point

def localMode (m : ℕ) (i : ι) (z : ℂ) : Fock ι →L[ℂ] Fock ι :=
  conj z • lower m i + z • adjoint (lower m i)

theorem localMode_apply (m : ℕ) (i : ι) (z : ℂ) (x : Fock ι) :
    localMode m i z x = term m i z x := rfl

theorem term_bracket (i j : ι) (z w : ℂ) {m : ℕ} {x : Fock ι} (hx : P m x = x) :
    term (m+1) i z (term (m+1) j w x) - term (m+1) j w (term (m+1) i z x) =
      if j = i then (conj z * w - conj w * z) • x else 0 := by
  have hij := sub_eq_iff_eq_add.mp (mode_ccr i j hx)
  have hji := sub_eq_iff_eq_add.mp (mode_ccr j i hx)
  simp only [term, map_add, map_smul, smul_add]
  rw [lower_comm _ i j, create_comm _ i j, hij, hji]
  by_cases h : j = i
  · subst j
    simp only [ite_true]
    module
  · simp only [h, Ne.symm h, ite_false, zero_add]
    module

theorem term_sum_bracket (i : ι) (g h : Coeff ι) {m : ℕ} {x : Fock ι} (hx : P m x = x) :
    term (m+1) i (g i) (segalCut (m+1) h x) -
      segalCut (m+1) h (term (m+1) i (g i) x) = (conj (g i) * h i - conj (h i) * g i) • x := by
  have hu := ((localMode (m+1) i (g i)).hasSum (segal_sum (m+1) h x)).sub
    (segal_sum (m+1) h (term (m+1) i (g i) x))
  simp only [localMode_apply] at hu
  apply hu.unique
  apply (hasSum_ite_eq i ((conj (g i) * h i - conj (h i) * g i) • x)).congr_fun
  intro j
  rw [term_bracket _ _ _ _ hx]
  split <;> simp_all

theorem segal_commute (g h : Coeff ι) {m : ℕ} {x : Fock ι} (hx : P m x = x) :
    segal g (segal h x) - segal h (segal g x) = (⟪g,h⟫ - ⟪h,g⟫) • x := by
  have h1 := (segal_sum (m+2) g (segalCut (m+2) h x)).sub
    ((segalCut (m+2) h).hasSum (segal_sum (m+2) g x))
  have he : P (m+1) x = x := by
    apply p_fix.mpr
    intro a ha
    exact p_fix.mp hx a (by omega)
  rw [segal_core g (segal_raise h hx), segal_core h (segal_raise g hx),
    segal_core h he, segal_core g he]
  apply h1.unique
  apply (((lp.hasSum_inner (𝕜 := ℂ) g h).sub
    (lp.hasSum_inner (𝕜 := ℂ) h g)).smul_const x).congr_fun
  intro i
  rw [term_sum_bracket i g h he, RCLike.inner_apply, RCLike.inner_apply,
    mul_comm (h i), mul_comm (g i)]

#print axioms segal_commute

theorem symm_pair (A : Fock ι →L[ℂ] Fock ι) (x y : Fock ι) :
    ⟪x,(A + adjoint A) y⟫ = ⟪(A + adjoint A) x,y⟫ := by
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm]

end Generic
end
end Detector.Boson

namespace Detector
open scoped ComplexInnerProductSpace
structure FieldCuts (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T G : ℝ) (b : ℕ → ℝ) where
  P : ℕ → F →L[ℂ] F
  S : F ≃ₗᵢ[ℂ] F
  vacuum : F
  v : ℕ → F
  B : ℝ → F → F
  C : ℕ → ℝ → F →L[ℂ] F
  nonneg : 0 ≤ G
  nested : ∀ i j x, P i (P j x) = P (min i j) x
  contract : ∀ i x, ‖P i x‖ ≤ ‖x‖
  symmetric : ∀ i x y, ⟪x, P i y⟫ = ⟪P i x, y⟫
  dense : Dense {x | ∃ m, P m x = x}
  vac0 : P 0 vacuum = vacuum
  vacNorm : ‖vacuum‖ = 1
  vacEven : S vacuum = vacuum
  parityP : ∀ m x, S (P m x) = P m (S x)
  raise : ∀ m t x, P m x = x → P (m+1) (B t x) = B t x
  growth : ∀ m t x, P m x = x → ‖B t x‖ ≤ 2*G * Real.sqrt ((m:ℝ)+1) * ‖x‖
  fieldSymm : ∀ m t x y, P m x = x → P m y = y → ⟪x,B t y⟫ = ⟪B t x,y⟫
  odd : ∀ m t x, P m x = x → S (B t x) = -B t (S x)
  compress : ∀ M t x, C M t x = P M (B t (P M x))
  continuous : ∀ M, Continuous (C M)
  noZero : v 0 = 0
  summable : Summable (fun n => ‖v n‖)
  weight : ∀ n, ‖v n‖ ^ 2 = b n
  spectrum : ∀ t, HasSum (fun n : ℕ => harmonic T (n:ℤ) t • v n) (B t vacuum)
end Detector

section

open MeasureTheory Filter Topology
open scoped FourierTransform SchwartzMap ComplexConjugate ComplexInnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
namespace Detector.Shell
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev ST := EuclideanSpace ℝ (Fin 4)

/-- Angular measure obtained by radial projection of volume on the unit ball.
    Rescaling to mass 4π fixes the normalization of the positive shell measure. -/
def ball : Set Space := Metric.ball 0 1

def direction (x : Space) : Space := ‖x‖⁻¹ • x

theorem measurable_direction : Measurable direction := by unfold direction; fun_prop

def area : Measure Space :=
  (ENNReal.ofReal (4*Real.pi) / volume ball) •
    Measure.map direction (volume.restrict ball)

theorem area_mass : area Set.univ = ENNReal.ofReal (4*Real.pi) := by
  have h0 : 0 < volume ball := Metric.measure_ball_pos volume _ (by norm_num)
  have h1 : volume ball < ⊤ := measure_ball_lt_top
  rw [area, Measure.smul_apply, Measure.map_apply measurable_direction MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.div_mul_cancel h0.ne' h1.ne]

instance : IsFiniteMeasure area := ⟨by rw [area_mass]; exact ENNReal.ofReal_lt_top⟩

theorem area_total : area.real Set.univ = 4 * Real.pi := by
  rw [measureReal_def, area_mass, ENNReal.toReal_ofReal (by positivity)]

theorem area_support : ∀ᵐ u ∂area, ‖u‖ = 1 := by
  have hh : ∀ᵐ u ∂Measure.map direction (volume.restrict ball), ‖u‖ = 1 := by
    apply (ae_map_iff measurable_direction.aemeasurable
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)).mpr
    apply ae_restrict_of_ae
    have h0 : ∀ᵐ x : Space ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with x hx
    rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rw [ae_iff, area, Measure.smul_apply, ae_iff.mp hh, smul_zero]

theorem area_invariant (U : Space ≃ₗᵢ[ℝ] Space) : Measure.map U area = area := by
  have h := U.continuous.measurable
  have hu : U ⁻¹' ball = ball := by
    ext x
    simp [ball, Metric.mem_ball, U.norm_map]
  have hvol : Measure.map U (volume.restrict ball) = volume.restrict ball := by
    have he := Measure.restrict_map (μ := volume) h (s := ball) measurableSet_ball
    rwa [U.measurePreserving.map_eq, hu, eq_comm] at he
  have hc : U ∘ direction = direction ∘ U := by
    funext x
    simp [direction, U.norm_map]
  rw [area, Measure.map_smul, Measure.map_map h measurable_direction, hc,
    ← Measure.map_map measurable_direction h, hvol]

abbrev Test := SchwartzMap ST ℂ
abbrev Angular (σ : Measure Space) := Lp ℂ 2 σ
abbrev One (σ : Measure Space) := lp (fun _ : ℕ => Angular σ) 2

def event (t : ℝ) (v : Space) : ST :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm (Fin.cons t (fun i => v i))

theorem event_zero (t : ℝ) (v : Space) : event t v 0 = t := rfl

theorem event_next (t : ℝ) (v : Space) (i : Fin 3) : event t v i.succ = v i := by
  change Fin.cons (α := fun _ : Fin 4 => ℝ) t (fun i => v i) i.succ = v i
  rw [Fin.cons_succ]

theorem event_inner (t s : ℝ) (v w : Space) :
    inner (𝕜 := ℝ) (event t v) (event s w) = t*s + inner (𝕜 := ℝ) v w := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply (x := v)]
  simp only [event_zero, event_next, RCLike.inner_apply, conj_trivial, mul_comm]

def momentum (T : ℝ) (n : ℕ) (u : Space) : ST :=
  event (-((n:ℝ)/T)) (((n:ℝ)/T) • u)

theorem null_shell (T : ℝ) (n : ℕ) (u : Space) (hu : ‖u‖ = 1) :
    (momentum T n u 0)^2 = ‖((n:ℝ)/T) • u‖^2 := by
  rw [momentum, event_zero, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]

theorem momentum_continuous (T : ℝ) (n : ℕ) : Continuous (momentum T n) := by
  let f := (PiLp.continuousLinearEquiv (ι := Fin 3) 2 ℝ (fun _ => ℝ))
  have hc : Continuous (fun u : Space => f (((n:ℝ)/T) • u)) :=
    f.continuous.comp (continuous_const.smul continuous_id)
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp
    (Continuous.finCons («π» := fun _ : Fin 4 => ℝ) continuous_const hc)

def alpha (T : ℝ) (n : ℕ) := (1/(2 * Real.sqrt Real.pi * T)) * Real.sqrt n

theorem alpha_sq {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (alpha T n)^2 = (2*Real.pi*n/T)/(8*Real.pi^2*T) := by
  have hp := Real.pi_pos
  rw [alpha, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_pow, mul_pow, mul_pow,
    Real.sq_sqrt hp.le]
  field_simp
  ring

def transform (T : ℝ) (f : Test) (n : ℕ) (u : Space) : ℂ :=
  (alpha T n : ℂ) * (SchwartzMap.fourierTransformCLM ℂ f) (momentum T n u)

theorem transform_continuous (T : ℝ) (f : Test) (n : ℕ) :
    Continuous (transform T f n) :=
  continuous_const.mul ((SchwartzMap.fourierTransformCLM ℂ f).continuous.comp
    (momentum_continuous T n))

theorem transform_integral (T : ℝ) (f : Test) (n : ℕ) (u : Space) :
    transform T f n u = (alpha T n : ℂ) *
      ∫ x : ST, Complex.exp (((-2 * Real.pi * inner (𝕜 := ℝ) x (momentum T n u) : ℝ):ℂ) *
        Complex.I) * f x := by
  rw [transform, SchwartzMap.fourierTransformCLM_apply, Real.fourierIntegral_eq']
  rfl

def coeffBound (T : ℝ) (f : Test) : ℝ :=
  (1/(2 * Real.sqrt Real.pi * T)) *
  SchwartzMap.seminorm ℂ 3 0 (SchwartzMap.fourierTransformCLM ℂ f) * T^3

theorem decay {T : ℝ} (hT : 0 < T) (f : Test) :
    0 ≤ coeffBound T f ∧ ∀ n : ℕ, ∀ u : Space,
      ‖transform T f n u‖ ≤ coeffBound T f * (1/(n:ℝ)^2) := by
  let g := SchwartzMap.fourierTransformCLM ℂ f
  let K := SchwartzMap.seminorm ℂ 3 0 g
  have hk : 0 ≤ K := apply_nonneg _ _
  have h (w : ST) : ‖w‖^3 * ‖g w‖ ≤ K := SchwartzMap.norm_pow_mul_le_seminorm ℂ g 3 w
  let A := 1/(2 * Real.sqrt Real.pi * T)
  have ha : 0 ≤ A := by unfold A; positivity
  change 0 ≤ A*K*T^3 ∧ ∀ n : ℕ, ∀ u : Space, ‖transform T f n u‖ ≤ A*K*T^3 * (1/(n:ℝ)^2)
  refine ⟨by positivity, ?_⟩
  intro n u
  by_cases hz : n = 0
  · simp [hz, transform, alpha]
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hn' : 0 < (n:ℝ) := by linarith
  have hs : Real.sqrt (n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn'.le, by nlinarith⟩
  let w := momentum T n u
  have hw : (n:ℝ)/T ≤ ‖w‖ := by
    have hh := PiLp.norm_apply_le w 0
    change ‖-((n:ℝ)/T)‖ ≤ ‖w‖ at hh
    rwa [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)] at hh
  have hk' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 3)
    (norm_nonneg (g w))).trans (h w)
  change ‖((A * Real.sqrt n : ℝ) : ℂ) * g w‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ A * (n:ℝ) * ‖g w‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha) (norm_nonneg _)
    _ = (((n:ℝ)/T)^3 * ‖g w‖) * (A*T^3*(1/(n:ℝ)^2)) := by field_simp; ring
    _ ≤ K * (A*T^3*(1/(n:ℝ)^2)) := mul_le_mul_of_nonneg_right hk' (by positivity)
    _ = _ := by ring

variable (σ : Measure Space) [IsFiniteMeasure σ] {T : ℝ} (hT : 0 < T)
include hT in
theorem angular_mem (f : Test) (n : ℕ) : MemLp (transform T f n) 2 σ := by
  have h := (decay hT f).2
  let C := coeffBound T f
  exact MemLp.of_bound (transform_continuous _ _ _).aestronglyMeasurable
    (C * (1/(n:ℝ)^2)) (Eventually.of_forall (h n))

def shell (f : Test) (n : ℕ) : Angular σ :=
  (angular_mem σ hT f n).toLp _

theorem shell_ae (f : Test) (n : ℕ) : ⇑(shell σ hT f n) =ᵐ[σ] transform T f n :=
  (angular_mem σ hT f n).coeFn_toLp

def flat : Angular σ := (memLp_const (1:ℂ)).toLp _

theorem shell_estimate (f : Test) (n : ℕ) :
    ‖shell σ hT f n‖ ≤ coeffBound T f * (1/(n:ℝ)^2) * ‖flat σ‖ := by
  let C := coeffBound T f
  have hC : 0 ≤ C := (decay hT f).1
  let one := flat σ
  have h1 : ⇑one =ᵐ[σ] (fun _ => (1:ℂ)) :=
    (memLp_const (1:ℂ) (p := 2) (μ := σ)).coeFn_toLp
  let r := C*(1/(n:ℝ)^2)
  have hr : 0 ≤ r := by unfold r; positivity
  have hnorm : ‖r • one‖ = r * ‖one‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  refine le_trans ?_ hnorm.le
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [shell_ae σ hT f n, Lp.coeFn_smul r one, h1] with u h0 h2 h3
  rw [h0, h2, Pi.smul_apply, h3, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  exact (decay hT f).2 n u

theorem shell_summable (f : Test) : Summable (fun n => ‖shell σ hT f n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (shell_estimate σ hT f)
    (((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _).mul_right _)

def vector (f : Test) : One σ := by
  refine ⟨fun i => shell σ hT f (i+1), ?_⟩
  apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
  apply memℓp_gen
  simpa using (summable_nat_add_iff 1).mpr (shell_summable σ hT f)

theorem vector_eq (f : Test) (i : ℕ) :
    vector σ hT f i = shell σ hT f (i+1) := rfl

def W (f g : Test) : ℂ := inner (𝕜 := ℂ) (vector σ hT f) (vector σ hT g)

theorem W_sum (f g : Test) :
    HasSum (fun i : ℕ => ∫ u, conj (transform T f (i+1) u) *
      transform T g (i+1) u ∂σ) (W σ hT f g) := by
  apply (lp.hasSum_inner (𝕜 := ℂ) (vector σ hT f) (vector σ hT g)).congr_fun
  intro i
  rw [vector_eq, vector_eq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shell_ae σ hT f (i+1), shell_ae σ hT g (i+1)] with u hf hg
  rw [hf,hg,RCLike.inner_apply,mul_comm]

theorem hermitian (f g : Test) : conj (W σ hT g f) = W σ hT f g :=
  inner_conj_symm _ _

theorem positive (f : Test) : 0 ≤ (W σ hT f f).re := by
  exact inner_self_nonneg (𝕜 := ℂ) (x := vector σ hT f)

theorem positive_type {ι : Type*} (s : Finset ι) (f : ι → Test) (c : ι → ℂ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * W σ hT (f i) (f j)).re := by
  let v := ∑ i ∈ s, c i • vector σ hT (f i)
  have he : inner (𝕜 := ℂ) v v =
       ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * W σ hT (f i) (f j) := by
    unfold v
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, W, mul_assoc, mul_left_comm]
  rw [← he]
  exact inner_self_nonneg (𝕜 := ℂ) (x := v)

/- A one-period change of lift is invisible to every shell. -/
include hT in
theorem shift_transform (f g : Test) (hg : ∀ x, g (x + event T 0) = f x)
    (n : ℕ) (u : Space) : transform T g n u = transform T f n u := by
  have hh : inner (𝕜 := ℝ) (event T 0) (momentum T n u) = -(n:ℝ) := by
    rw [momentum, event_inner, inner_zero_left, add_zero]
    field_simp
    ring
  rw [transform_integral, transform_integral, ← integral_add_right_eq_self _ (event T 0)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  dsimp only
  rw [hg, inner_add_left, hh, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have he : ((-2 * Real.pi * -(n:ℝ) : ℝ):ℂ) * Complex.I =
      ((n:ℤ):ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem shift (f g : Test) (hg : ∀ x, g (x + event T 0) = f x) :
    vector σ hT g = vector σ hT f := by
  apply lp.ext
  funext i
  apply Lp.ext
  refine (shell_ae σ hT g (i+1)).trans (EventuallyEq.trans ?_ (shell_ae σ hT f (i+1)).symm)
  exact Eventually.of_forall (shift_transform hT f g hg _)

def derivAt (j : Fin 4) := SchwartzMap.pderivCLM (E := ST) (F := ℂ) ℂ
  (EuclideanSpace.single j 1)

def kg (f : Test) : Test :=
  derivAt 0 (derivAt 0 f) - ∑ j : Fin 3, derivAt j.succ (derivAt j.succ f)

theorem diff_symbol (j : Fin 4) (f : Test) (w : ST) :
    (SchwartzMap.fourierTransformCLM ℂ (derivAt j f)) w =
      (2 * (Real.pi : ℂ) * Complex.I) * (w j : ℂ) *
      (SchwartzMap.fourierTransformCLM ℂ f) w := by
  have hi : Integrable (fderiv ℝ (⇑f)) volume :=
    (SchwartzMap.fderivCLM ℂ f).integrable
  have he : ⇑(derivAt j f) = fun x => (fderiv ℝ (⇑f) x) (EuclideanSpace.single j 1) := rfl
  simp only [SchwartzMap.fourierTransformCLM_apply, he]
  rw [← Real.fourierIntegral_continuousLinearMap_apply hi,
    Real.fourierIntegral_fderiv f.integrable f.differentiable hi,
    VectorFourier.fourierSMulRight_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, innerSL_apply,
    real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
  ring

theorem wave_zero (f : Test) (n : ℕ) (u : Space) (hu : ‖u‖ = 1) :
    transform T (kg f) n u = 0 := by
  let w := momentum T n u
  have hw : (w 0)^2 = ∑ j : Fin 3, (w j.succ)^2 := by
    rw [show (w 0)^2 = _ from null_shell T n u hu, PiLp.norm_sq_eq_of_L2]
    simp only [w, momentum, event_next, Real.norm_eq_abs, sq_abs]
  have hwc : (w 0:ℂ)^2 = ∑ j : Fin 3, (w j.succ:ℂ)^2 := by exact_mod_cast hw
  let Z := SchwartzMap.fourierTransformCLM (V := ST) (E := ℂ) ℂ
  let δ := SchwartzMap.delta ℂ ℂ w
  have hs (j : Fin 4) : δ (Z (derivAt j (derivAt j f))) =
      (w j : ℂ)^2 * ((2 * Real.pi * Complex.I)^2 * Z f w) := by
    unfold δ Z
    rw [SchwartzMap.delta_apply, diff_symbol, diff_symbol]
    ring
  change (alpha T n : ℂ) * δ (Z (kg f)) = 0
  rw [kg, map_sub, map_sum, map_sub, map_sum]
  simp only [hs, ← Finset.sum_mul, hwc, sub_self, mul_zero]

theorem bisolution (hs : ∀ᵐ u ∂σ, ‖u‖ = 1) (f g : Test) :
    W σ hT (kg f) g = 0 ∧ W σ hT g (kg f) = 0 := by
  have hz : vector σ hT (kg f) = 0 := by
    apply lp.ext
    funext i
    rw [vector_eq]
    apply Lp.ext
    filter_upwards [shell_ae σ hT (kg f) (i+1), hs, Lp.coeFn_zero ℂ 2 σ] with u he hu hz
    rw [he, wave_zero _ _ _ hu]
    exact hz.symm
  simp [W,hz]

def V : Test →ₗ[ℂ] One σ where
  toFun := vector σ hT
  map_add' f g := by
    apply lp.ext
    funext i
    apply Lp.ext
    change ⇑(shell σ hT (f+g) (i+1)) =ᵐ[σ] ⇑(shell σ hT f (i+1) + shell σ hT g (i+1))
    filter_upwards [shell_ae σ hT (f+g) (i+1), shell_ae σ hT f (i+1), shell_ae σ hT g (i+1),
      Lp.coeFn_add (shell σ hT f (i+1)) (shell σ hT g (i+1))] with u h hf hg ha
    rw [h,ha,Pi.add_apply,hf,hg]
    simp only [transform, map_add, SchwartzMap.add_apply, mul_add]
  map_smul' c f := by
    apply lp.ext
    funext i
    apply Lp.ext
    change ⇑(shell σ hT (c • f) (i+1)) =ᵐ[σ] ⇑(c • shell σ hT f (i+1))
    filter_upwards [shell_ae σ hT (c • f) (i+1), shell_ae σ hT f (i+1),
      Lp.coeFn_smul c (shell σ hT f (i+1))] with u h hf ha
    rw [h,ha,Pi.smul_apply,hf]
    simp only [transform, map_smul, SchwartzMap.smul_apply, smul_eq_mul, mul_left_comm]

theorem continuous_vector : Continuous (vector σ hT) := by
  apply continuous_of_continuousAt_zero (V σ hT)
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  let Z := ∑' n : ℕ, (1/((n+1:ℕ):ℝ)^2)
  have hZ : HasSum (fun n : ℕ => (1/((n+1:ℕ):ℝ)^2)) Z :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).hasSum
  have hc : Continuous (coeffBound T) := by
    have hs : Continuous (fun f : Test => SchwartzMap.seminorm ℂ 3 0 f) :=
      (schwartz_withSeminorms ℂ ST ℂ).continuous_seminorm (3,0)
    exact (continuous_const.mul (hs.comp (SchwartzMap.fourierTransformCLM ℂ).continuous)).mul
      continuous_const
  have ht : Tendsto (fun f : Test => coeffBound T f * Z * ‖flat σ‖) (𝓝 0) (𝓝 0) := by
    have hh := ((hc.tendsto 0).mul_const Z).mul_const ‖flat σ‖
    simpa [coeffBound] using hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun f => ?_) ht
  apply (lp.hasSum_single (by norm_num) (vector σ hT f)).norm_le_of_bounded
    ((hZ.mul_left (coeffBound T f)).mul_right ‖flat σ‖)
  intro i
  rw [lp.norm_single (by norm_num), vector_eq]
  exact shell_estimate σ hT f (i+1)

theorem continuous_W : Continuous (fun p : Test × Test => W σ hT p.1 p.2) :=
  ((continuous_vector σ hT).comp continuous_fst).inner
    ((continuous_vector σ hT).comp continuous_snd)

/-- The massless spectral kernel on lifts of spacetime tests. -/
def vacuum (hT : 0 < T) : Test → Test → ℂ := W area hT

/-- Collect the properties that follow from the positive-energy shells.
    The shift hypothesis says precisely that g is a translate of f by T. -/
theorem quotient_state :
    Continuous (fun p : Test × Test => vacuum hT p.1 p.2) ∧
    (∀ f g, conj (vacuum hT g f) = vacuum hT f g) ∧
    (∀ f, 0 ≤ (vacuum hT f f).re) ∧
    (∀ f g, vacuum hT (kg f) g = 0 ∧ vacuum hT g (kg f) = 0) ∧
    (∀ f g : Test, (∀ x, g (x + event T 0) = f x) →
      ∀ k, vacuum hT g k = vacuum hT f k ∧ vacuum hT k g = vacuum hT k f) := by
  refine ⟨continuous_W area hT, hermitian area hT, positive area hT,
    bisolution area hT area_support, ?_⟩
  intro f g h k
  simp only [vacuum, W, shift area hT f g h, and_self]

/- Geometric ingredient for the image argument. Nonzero images of a local
    pair lie strictly inside the timelike region. -/
include hT in
theorem local_images {s : ℝ} {x : Space} (hx : |s| + ‖x‖ < T)
    {k : ℤ} (hk : k ≠ 0) : ‖x‖ < |s + (k:ℝ)*T| := by
  have hk0 : 0 < |k| := abs_pos.mpr hk
  have h1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |k| by omega)
  have h2 : T ≤ |(k:ℝ)*T| := by
    rw [abs_mul, abs_of_pos hT]
    exact le_mul_of_one_le_left hT.le h1
  have h3 := abs_sub (s+(k:ℝ)*T) s
  rw [add_sub_cancel_left] at h3
  linarith

#print axioms area_support
#print axioms area_invariant
#print axioms area_total
#print axioms null_shell
#print axioms transform_integral
#print axioms W_sum
#print axioms V
#print axioms continuous_vector
#print axioms positive_type
#print axioms shift
#print axioms bisolution
#print axioms quotient_state
#print axioms local_images

end Detector.Shell
end

end

namespace Detector.Shell
noncomputable section
open MeasureTheory
open scoped Classical

def unitFlat : Angular area := ((2 * Real.sqrt Real.pi : ℝ)⁻¹ : ℝ) • flat area

theorem flat_ae : ⇑(flat area) =ᵐ[area] (fun _ => (1:ℂ)) :=
  (memLp_const (1:ℂ) (p := 2) (μ := area)).coeFn_toLp

theorem unitFlat_norm : ‖unitFlat‖ = 1 := by
  have he : inner (𝕜 := ℂ) (flat area) (flat area) = ((4 * Real.pi : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have ha : (fun u => inner (𝕜 := ℂ) (flat area u) (flat area u)) =ᵐ[area]
        (fun _ => (1:ℂ)) := by
      filter_upwards [flat_ae] with u hu
      rw [hu,RCLike.inner_apply]
      simp
    rw [integral_congr_ae ha, integral_const, area_total, Complex.real_smul, mul_one]
  have hsq : ‖flat area‖^2 = 4*Real.pi := by
    rw [inner_self_eq_norm_sq_to_K] at he
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact he
  have hn : ‖flat area‖ = 2 * Real.sqrt Real.pi := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi, norm_nonneg (flat area)]
  rw [unitFlat,norm_smul,hn,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]

theorem angular_system :
    ∃ (w : Set (Angular area)) (b : HilbertBasis w ℂ (Angular area)), ∃ j, b j = unitFlat := by
  let s : Set (Angular area) := {unitFlat}
  have ho : Orthonormal ℂ ((↑) : s → Angular area) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [show i.val = unitFlat from i.property,unitFlat_norm]
    · exact False.elim (hij (Subtype.ext ((show i.val = unitFlat from i.property).trans
        (show j.val = unitFlat from j.property).symm)))
  obtain ⟨w,b,hsub,hb⟩ := ho.exists_hilbertBasis_extension
  exact ⟨w,b,⟨unitFlat,hsub (Set.mem_singleton _)⟩,by rw [hb]⟩

def Index := ↥angular_system.choose
def angularBasis : HilbertBasis Index ℂ (Angular area) := angular_system.choose_spec.choose
def pole : Index := angular_system.choose_spec.choose_spec.choose

theorem angular_pole : angularBasis pole = unitFlat :=
  angular_system.choose_spec.choose_spec.choose_spec

abbrev Labels := ℕ × Index
def modeBasis (k : Labels) : One area := lp.single 2 k.1 (angularBasis k.2)

theorem mode_on : Orthonormal ℂ modeBasis := by
  apply orthonormal_iff_ite.mpr
  rintro ⟨i,j⟩ ⟨p,q⟩
  simp only [modeBasis, lp.inner_single_left, Prod.mk.injEq]
  by_cases h : i = p
  · subst p
    rw [lp.single_apply_self, orthonormal_iff_ite.mp angularBasis.orthonormal]
    simp
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, if_neg (fun he => h he.1)]

theorem mode_complete : (Submodule.span ℂ (Set.range modeBasis))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply lp.ext
  funext i
  change x i = 0
  apply angularBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext j
  rw [HilbertBasis.repr_apply_apply]
  have h := (Submodule.mem_orthogonal _ _).mp hx (modeBasis (i,j))
    (Submodule.subset_span (Set.mem_range_self _))
  rw [modeBasis, lp.inner_single_left] at h
  exact h

def basis : HilbertBasis Labels ℂ (One area) :=
  HilbertBasis.mkOfOrthogonalEqBot mode_on mode_complete

theorem basis_eq : ⇑basis = modeBasis := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
#print axioms basis
end
end Detector.Shell

namespace Detector.Shell
open scoped ComplexInnerProductSpace
noncomputable section

abbrev FullFock := Boson.Fock Labels

def Ω : FullFock := Boson.vacuum

variable {T : ℝ} (hT : 0 < T)

def modes (f : Test) : Boson.Coeff Labels := basis.repr (vector area hT f)

/-- Segal fields, real-linear in the smearing data. On complex test vectors
    this notation is used to compute the sesquilinear vacuum form. -/
def field (f : Test) := Boson.segal (modes hT f)

theorem field_period (f g : Test) (hg : ∀ x, g (x + event T 0) = f x) :
    field hT g = field hT f := by
  rw [field, field, modes, modes, shift area hT f g hg]

theorem field_two_point (f g : Test) :
    inner (𝕜 := ℂ) Ω (field hT f (field hT g Ω)) = vacuum hT f g := by
  rw [Ω, field, field, Boson.segal_two_point, modes, modes, basis.repr.inner_map_map]
  rfl

theorem field_symmetric (f : Test) {x y : FullFock} {m : ℕ}
    (hx : Boson.P m x = x) (hy : Boson.P m y = y) :
    inner (𝕜 := ℂ) x (field hT f y) = inner (𝕜 := ℂ) (field hT f x) y :=
  Boson.segal_symm _ hx hy

theorem field_raise (f : Test) {x : FullFock} {m : ℕ} (hx : Boson.P m x = x) :
    Boson.P (m+1) (field hT f x) = field hT f x := Boson.segal_raise _ hx

theorem field_kg (f : Test) {x : FullFock} {m : ℕ} (hx : Boson.P m x = x) :
    field hT (kg f) x = 0 := by
  have hz : vector area hT (kg f) = 0 := by
    have h := (bisolution area hT area_support f (kg f)).1
    exact inner_self_eq_zero.mp h
  rw [field, modes, hz, map_zero, Boson.segal_core _ hx]
  simp [Boson.segalCut, Boson.annihilator, lp.coeFn_zero]

theorem field_ccr (f g : Test) {x : FullFock} {m : ℕ} (hx : Boson.P m x = x) :
    field hT f (field hT g x) - field hT g (field hT f x) =
    (vacuum hT f g - vacuum hT g f) • x := by
  unfold field
  rw [Boson.segal_commute _ _ hx]
  unfold modes vacuum W
  rw [basis.repr.inner_map_map, basis.repr.inner_map_map]

#print axioms field_ccr
#print axioms field_period
#print axioms field_two_point
#print axioms field_symmetric
#print axioms field_raise
#print axioms field_kg
end
end Detector.Shell

open scoped ComplexInnerProductSpace ComplexConjugate
open Filter Topology
namespace Detector.Boson
noncomputable section

open scoped Classical
abbrev F := Fock Shell.Labels
def radialIndex (i : ℕ) : Shell.Labels := (i,Shell.pole)
theorem ri_injective : Function.Injective radialIndex := fun _ _ h => congrArg Prod.fst h

/-- Label (i,j) carries frequency 2π(i+1)/T for every angular index j. -/
def energy (a : Occ Shell.Labels) : ℕ := a.sum (fun i k => (i.1+1)*k)

def free (T t : ℝ) : F →L[ℂ] F :=
  mulOp (fun a => harmonic T (-(energy a : ℤ)) t)
    (fun a => (norm_harmonic T (-(energy a : ℤ)) t).le)

theorem free_apply (T t : ℝ) (x : F) (a : Occ Shell.Labels) :
    free T t x a = harmonic T (-(energy a : ℤ)) t * x a := rfl

theorem free_period {T : ℝ} (h : 0 < T) (x : F) : free T T x = x := by
  apply lp.ext
  funext a
  rw [free_apply, harmonic_period h, one_mul]

theorem free_add (T s t : ℝ) (x : F) : free T s (free T t x) = free T (s+t) x := by
  apply lp.ext
  funext a
  simp only [free_apply, harmonic, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

theorem free_zero (T : ℝ) (x : F) : free T 0 x = x := by
  apply lp.ext
  funext a
  simp [free_apply, harmonic]

def freeUnitary (T t : ℝ) : F ≃ₗᵢ[ℂ] F where
  toLinearEquiv := LinearEquiv.ofLinear (free T t).toLinearMap (free T (-t)).toLinearMap
    (LinearMap.ext (fun x => show free T t (free T (-t) x) = x by
      rw [free_add, add_neg_cancel, free_zero]))
    (LinearMap.ext (fun x => show free T (-t) (free T t x) = x by
      rw [free_add, neg_add_cancel, free_zero]))
  norm_map' x := by
    change ‖free T t x‖ = ‖x‖
    have h (s : ℝ) (y : F) : ‖free T s y‖ ≤ ‖y‖ := mulOp_contract _ _ _
    refine le_antisymm (h t x) ?_
    simpa only [free_add, neg_add_cancel, free_zero] using h (-t) (free T t x)

#print axioms p_dense
#print axioms free_period
#print axioms freeUnitary

open ContinuousLinearMap (adjoint)

/-- Spectral data of the spatially smeared field, before multiplying by the
    detector phase or coupling. The index 0 has no oscillator. -/
structure Profile where
  T : ℝ
  amp : ℕ → ℂ
  zero : amp 0 = 0
  regular : Summable (fun n => ‖amp n‖)

namespace Profile
variable (d : Profile)

def weight (n : ℕ) : ℝ := ‖d.amp n‖ ^ 2

def G : ℝ := Real.sqrt (∑' n, d.weight n)

theorem weights : Summable d.weight := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ (d.regular.mul_right (∑' n, ‖d.amp n‖))
  intro n
  change ‖d.amp n‖ ^ 2 ≤ ‖d.amp n‖ * ∑' i, ‖d.amp i‖
  rw [sq]
  exact mul_le_mul_of_nonneg_left (d.regular.le_tsum n (fun i _ => norm_nonneg _)) (norm_nonneg _)

theorem G_sq : d.G ^ 2 = ∑' n, d.weight n :=
  Real.sq_sqrt (tsum_nonneg (fun i => sq_nonneg ‖d.amp i‖))

theorem G_pos {q : ℕ} (h : 0 < d.weight q) : 0 < d.G :=
  Real.sqrt_pos.mpr (h.trans_le (d.weights.le_tsum q (fun _ _ => sq_nonneg _)))

def z (i : ℕ) (t : ℝ) : ℂ :=
  harmonic d.T (((i+1 : ℕ) : ℤ)) t * d.amp (i+1)

theorem norm_z (i : ℕ) (t : ℝ) : ‖d.z i t‖ = ‖d.amp (i+1)‖ := by
  rw [z, norm_mul, norm_harmonic, one_mul]

/-- The annihilator at a particle cutoff still includes infinitely many modes. -/
def A (m : ℕ) (t : ℝ) : F →L[ℂ] F :=
  ∑' i, conj (d.z i t) • lower m (radialIndex i)

theorem A_dom (m i : ℕ) (t : ℝ) :
    ‖conj (d.z i t) • lower m (radialIndex i)‖ ≤ ‖d.amp (i+1)‖ * Real.sqrt m := by
  apply (norm_smul_le (conj (d.z i t)) (lower m (radialIndex i))).trans
  rw [Complex.norm_conj, norm_z]
  exact mul_le_mul_of_nonneg_left (lower_norm m (radialIndex i)) (norm_nonneg _)

theorem A_sum (m : ℕ) (t : ℝ) :
    HasSum (fun i => conj (d.z i t) • lower m (radialIndex i)) (d.A m t) :=
  (Summable.of_norm_bounded _
    (((summable_nat_add_iff 1).mpr d.regular).mul_right (Real.sqrt m))
    (fun i => d.A_dom m i t)).hasSum

theorem A_continuous (m : ℕ) : Continuous (d.A m) := by
  apply continuous_tsum (f := fun i t => conj (d.z i t) • lower m (radialIndex i)) _
    (((summable_nat_add_iff 1).mpr d.regular).mul_right (Real.sqrt m)) (d.A_dom m)
  intro i
  apply Continuous.smul _ continuous_const
  apply Complex.continuous_conj.comp
  unfold z harmonic
  fun_prop

def C (m : ℕ) (t : ℝ) := d.A m t + adjoint (d.A m t)

theorem C_continuous (m : ℕ) : Continuous (d.C m) :=
  (d.A_continuous m).add (adjoint.continuous.comp (d.A_continuous m))

theorem C_symmetric (m : ℕ) (t : ℝ) (x y : F) :
    ⟪x,d.C m t y⟫ = ⟪d.C m t x,y⟫ := by
  exact symm_pair _ x y

theorem C_sum (m : ℕ) (t : ℝ) (x : F) :
    HasSum (fun i => term m (radialIndex i) (d.z i t) x) (d.C m t x) := by
  have h := d.A_sum m t
  have ha := h.map adjoint adjoint.continuous
  have hsum := (ContinuousLinearMap.apply ℂ F x).hasSum (h.add ha)
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Function.comp_apply, map_smulₛₗ, Complex.conj_conj, C, term] using hsum

theorem C_fixed (m : ℕ) (t : ℝ) (x : F) : P m (d.C m t x) = d.C m t x := by
  have h := (P m).hasSum (d.C_sum m t x)
  simp only [term_fixed] at h
  exact h.unique (d.C_sum m t x)

theorem C_compress {m n : ℕ} (hmn : m ≤ n) (t : ℝ) (x : F) :
    P m (d.C n t (P m x)) = d.C m t x := by
  have h := (P m).hasSum (d.C_sum n t (P m x))
  simp only [term_compress hmn] at h
  exact h.unique (d.C_sum m t x)

theorem C_stable {m n : ℕ} (hmn : m+1 ≤ n) (t : ℝ) {x : F} (hx : P m x = x) :
    d.C n t x = d.C (m+1) t x := by
  have h := d.C_sum n t x
  simp only [term_stable hmn _ _ hx] at h
  exact h.unique (d.C_sum (m+1) t x)

theorem C_odd (m : ℕ) (t : ℝ) (x : F) :
    parity (d.C m t x) = -d.C m t (parity x) := by
  have h := parityOp.hasSum (d.C_sum m t x)
  simp only [term_odd] at h
  exact h.unique (d.C_sum m t (parityOp x)).neg

/-- No loss in the constant G from summing the shell series. -/
theorem A_bound (m : ℕ) (t : ℝ) : ‖d.A m t‖ ≤ d.G * Real.sqrt m := by
  apply le_of_tendsto' (d.A_sum m t).norm
  intro s
  have hsum := lower_sum_bound m (fun k : Shell.Labels => conj (d.z k.1 t))
    (s.image radialIndex)
  rw [Finset.sum_image ri_injective.injOn, Finset.sum_image ri_injective.injOn] at hsum
  apply hsum.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  simp only [Complex.norm_conj, norm_z]
  change ∑ i ∈ s, d.weight (i+1) ≤ ∑' n, d.weight n
  have h := d.weights.sum_le_tsum (s.image (fun i : ℕ => i+1)) (fun _ _ => sq_nonneg _)
  rw [Finset.sum_image (by intro i _ j _ he; exact Nat.succ.inj he)] at h
  exact h

theorem C_bound (m : ℕ) (t : ℝ) : ‖d.C m t‖ ≤ 2*d.G * Real.sqrt m := by
  refine (norm_add_le _ _).trans ?_
  rw [adjoint.norm_map, ← two_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (d.A_bound m t) (by norm_num)

/-- B is defined by the first sufficient cutoff on the finite-particle core.
    Its extension by zero off the core is never used in a field identity. -/
def B (t : ℝ) (x : F) : F := by
  classical
  exact if h : ∃ m, P m x = x then d.C (Nat.find h + 1) t x else 0

theorem B_eq {m : ℕ} {x : F} (hx : P m x = x) (t : ℝ) :
    d.B t x = d.C (m+1) t x := by
  classical
  have h : ∃ k, P k x = x := ⟨m,hx⟩
  rw [B, dif_pos h]
  exact (d.C_stable (Nat.succ_le_succ (Nat.find_min' h hx)) t (Nat.find_spec h)).symm

theorem B_compress (m : ℕ) (t : ℝ) (x : F) :
    d.C m t x = P m (d.B t (P m x)) := by
  have hf : P m (P m x) = P m x := by rw [p_nested, min_self]
  rw [d.B_eq hf, d.C_compress (Nat.le_succ m)]

theorem B_odd {m : ℕ} {x : F} (hx : P m x = x) (t : ℝ) :
    parity (d.B t x) = -d.B t (parity x) := by
  have h : P m (parity x) = parity x := by rw [← parity_p, hx]
  rw [d.B_eq hx, d.B_eq h, d.C_odd]

def vec (n : ℕ) : F := d.amp n • mono (radialIndex (n-1))

theorem vec_norm (n : ℕ) : ‖d.vec n‖ = ‖d.amp n‖ := by
  rw [vec, norm_smul, mono, ket_norm, mul_one]

theorem vec_zero : d.vec 0 = 0 := by rw [vec, d.zero, zero_smul]

theorem spectrum (t : ℝ) :
    HasSum (fun n : ℕ => harmonic d.T (n:ℤ) t • d.vec n) (d.B t vacuum) := by
  rw [d.B_eq vac0]
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one, Finset.sum_singleton, vec_zero, smul_zero, sub_zero]
  have h := d.C_sum 1 t vacuum
  simpa only [term_vacuum 0, z, vec, Nat.add_sub_cancel, mul_smul] using h
theorem oneParticle (t : ℝ) :
    HasSum (fun i => d.z i t • mono (radialIndex i)) (d.B t vacuum) := by
  rw [d.B_eq vac0]
  simpa only [term_vacuum] using d.C_sum (0+1) t vacuum

theorem inner_mode (i : ℕ) (t : ℝ) :
    ⟪mono (radialIndex i),d.B t vacuum⟫ = d.z i t := by
  have h := (innerSL ℂ (mono (radialIndex i))).hasSum (d.oneParticle t)
  apply h.unique
  convert hasSum_ite_eq i (d.z i t) using 1
  funext j
  change ⟪mono (radialIndex i), d.z j t • mono (radialIndex j)⟫ = _
  rw [inner_smul_right, mono_inner,ri_injective.eq_iff]
  split <;> simp_all

theorem harmonic_product (T : ℝ) (n : ℤ) (s t : ℝ) :
    harmonic T n s * conj (harmonic T n t) = harmonic T (-n) (t-s) := by
  unfold harmonic
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_intCast,
    map_ofNat, Int.cast_neg, Complex.ofReal_sub]
  ring

theorem z_product (i : ℕ) (t s : ℝ) :
    d.z i s * conj (d.z i t) =
      (d.weight (i+1) : ℂ) * harmonic d.T (-((i+1:ℕ):ℤ)) (t-s) := by
  rw [z, z, map_mul, mul_mul_mul_comm, harmonic_product, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, weight, mul_comm]

/-- The concrete two-point function has the negative frequency sign in the
    time difference, even though creation acting on the vacuum has +iνt. -/
theorem vacuum_covariance (t s : ℝ) :
    HasSum (fun n : ℕ => (d.weight n : ℂ) * harmonic d.T (-(n:ℤ)) (t-s))
      ⟪d.B t vacuum, d.B s vacuum⟫ := by
  have h := (innerSL ℂ (d.B t vacuum)).hasSum (d.oneParticle s)
  apply (hasSum_nat_add_iff' 1).mp
  have hz : d.weight 0 = 0 := by simp [weight, d.zero]
  simp only [Finset.range_one, Finset.sum_singleton, hz, Complex.ofReal_zero, zero_mul, sub_zero]
  convert h using 1
  funext i
  change _ = ⟪d.B t vacuum, d.z i s • mono (radialIndex i)⟫
  rw [inner_smul_right, ← inner_conj_symm, d.inner_mode, d.z_product]

/-- A concrete model of all the field-side inputs to the joint construction. -/
def field : FieldCuts F d.T d.G d.weight where
  P := P
  S := parity
  vacuum := vacuum
  v := d.vec
  B := d.B
  C := d.C
  nonneg := Real.sqrt_nonneg _
  nested := p_nested
  contract := p_contract
  symmetric := p_symmetric
  dense := p_dense
  vac0 := vac0
  vacNorm := ket_norm 0
  vacEven := vacEven
  parityP := parity_p
  raise := by
    intro m t x hx
    rw [d.B_eq hx, d.C_fixed]
  growth := by
    intro m t x hx
    rw [d.B_eq hx]
    have h := ((d.C (m+1) t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (d.C_bound (m+1) t) (norm_nonneg _))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  fieldSymm := by
    intro m t x y hx hy
    rw [d.B_eq hx, d.B_eq hy, d.C_symmetric]
  odd := fun _ t _ hx => d.B_odd hx t
  compress := d.B_compress
  continuous := d.C_continuous
  noZero := d.vec_zero
  summable := by simp only [vec_norm]; exact d.regular
  weight := by intro n; rw [vec_norm, weight]
  spectrum := d.spectrum

#print axioms field
end Profile

open MeasureTheory
section Radial

variable {X : Type*} [MeasurableSpace X]

/-- One coordinate Y of the spatial smearing measure along the selected axis.
    In the radial sector each positive frequency contributes one oscillator. -/
def amplitude (μ : Measure X) (Y : X → ℝ) (T : ℝ) (n : ℕ) : ℂ :=
  ((Real.sqrt n / T : ℝ) : ℂ) *
    ∫ x, Complex.exp (((2*Real.pi*n*Y x/T : ℝ):ℂ) * Complex.I) ∂μ

def radial (μ : Measure X) (Y : X → ℝ) (T : ℝ)
    (hs : Summable (fun n => ‖amplitude μ Y T n‖)) : Profile where
  T := T
  amp := amplitude μ Y T
  zero := by simp [amplitude]
  regular := hs

variable (μ : Measure X) (Y : X → ℝ) {T : ℝ}

theorem radial_weight (hs : Summable (fun n => ‖amplitude μ Y T n‖)) (n : ℕ) :
    (radial μ Y T hs).weight n = (n:ℝ)/T^2 *
      ‖∫ x, Complex.exp (((2*Real.pi*n*Y x/T : ℝ):ℂ) * Complex.I) ∂μ‖^2 := by
  change ‖amplitude μ Y T n‖ ^ 2 = _
  rw [amplitude, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem phase_bound {q : ℕ} {a : ℝ} (hT : 0 < T) (hy : ∀ᵐ x ∂μ, |Y x| ≤ a) :
    ∀ᵐ x ∂μ, |2*Real.pi*q*Y x/T| ≤ 2*Real.pi*q*a/T := by
  filter_upwards [hy] with x hx
  rw [abs_div, abs_mul, abs_of_pos hT, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(q:ℝ))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hT.le

theorem radial_positive [IsProbabilityMeasure μ]
    (hY : Measurable Y) (hT : 0 < T) {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (haq : a < T/(4*q)) (hy : ∀ᵐ x ∂μ, |Y x| ≤ a)
    (hs : Summable (fun n => ‖amplitude μ Y T n‖)) : 0 < (radial μ Y T hs).G := by
  have hp := radial_shell (b := (radial μ Y T hs).weight) μ
    (fun x => 2*Real.pi*q*Y x/T) (by fun_prop) hT hq ha haq
    (phase_bound μ Y hT hy) (radial_weight μ Y hs q)
  exact (radial μ Y T hs).G_pos hp.1

end Radial
end
end Detector.Boson

open scoped ComplexInnerProductSpace ComplexConjugate
open Filter Topology

namespace Detector
noncomputable section
abbrev Joint (F : Type*) := PiLp 2 (fun _ : Bool => F)
namespace FieldCuts
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] 

def coords : Joint F ≃L[ℂ] Bool → F := PiLp.continuousLinearEquiv 2 ℂ _

instance jointComplete [CompleteSpace F] : CompleteSpace (Joint F) :=
  ((coords (F := F)).isUniformEmbedding.isUniformInducing.completeSpace_congr
    coords.surjective).mpr inferInstance

def read (i : Bool) : Joint F →L[ℂ] F := PiLp.proj 2 _ i

def join : (F × F) →L[ℂ] Joint F :=
  coords.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i =>
    if i then ContinuousLinearMap.snd ℂ F F else ContinuousLinearMap.fst ℂ F F)

def pair (x y : F) := join (x,y)
@[simp] theorem fst (x y : F) : pair x y false = x := rfl
@[simp] theorem snd (x y : F) : pair x y true = y := rfl

def block (u v : Joint F →L[ℂ] F) : Joint F →L[ℂ] Joint F :=
  join.comp (u.prod v)

omit [InnerProductSpace ℂ F] in
theorem norm_split (x : Joint F) : ‖x‖^2 = ‖x false‖^2 + ‖x true‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, add_comm]

theorem inner_split (x y : Joint F) :
    ⟪x,y⟫ = ⟪x false,y false⟫ + ⟪x true,y true⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_bool, add_comm]

theorem block_continuous {u v : ℝ → Joint F →L[ℂ] F}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => block (u t) (v t)) := by
  have he (t : ℝ) : block (u t) (v t) =
      ((join.comp (ContinuousLinearMap.inl ℂ F F)).comp (u t)) +
      ((join.comp (ContinuousLinearMap.inr ℂ F F)).comp (v t)) := by
    ext x
    simp only [block, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp_rw [he]
  exact (continuous_const.clm_comp hu).add (continuous_const.clm_comp hv)

variable {T G : ℝ} {b : ℕ → ℝ} (D : FieldCuts F T G b)

def P₂ (m : ℕ) : Joint F →L[ℂ] Joint F :=
  block ((D.P m).comp (read false)) ((D.P m).comp (read true))

@[simp] theorem proj (m : ℕ) (x : Joint F) (i : Bool) :
    D.P₂ m x i = D.P m (x i) := by cases i <;> rfl

theorem component {m : ℕ} {x : Joint F} (h : D.P₂ m x = x) (i : Bool) : D.P m (x i) = x i := by
  rw [← D.proj, h]

theorem joint_dense : Dense {x : Joint F | ∃ m, D.P₂ m x = x} := by
  apply Metric.dense_iff.mpr
  intro x r hr
  have half : 0 < r/2 := by positivity
  obtain ⟨u,⟨i,hi⟩,hu⟩ := D.dense.exists_dist_lt (x false) half
  obtain ⟨v,⟨j,hj⟩,hv⟩ := D.dense.exists_dist_lt (x true) half
  refine ⟨pair u v, ?_, max i j, ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    rw [norm_split, PiLp.sub_apply, PiLp.sub_apply, fst, snd]
    rw [dist_eq_norm] at hu hv
    nlinarith [sq_lt_sq₀ (norm_nonneg _) half.le |>.mpr hu, sq_lt_sq₀ (norm_nonneg _) half.le |>.mpr hv]
  · have he (k : ℕ) (z : F) (hz : D.P k z = z) (hk : k ≤ max i j) : D.P (max i j) z = z := by
      calc
        _ = D.P (max i j) (D.P k z) := congrArg _ hz.symm
        _ = z := by rw [D.nested, min_eq_right hk, hz]
    apply PiLp.ext
    intro a
    rw [D.proj]
    cases a
    · exact he i u hi (le_max_left _ _)
    · exact he j v hj (le_max_right _ _)

def phase (T c : ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  (-Complex.I * (c:ℂ)) * harmonic T k t

theorem phase_conj (c : ℝ) (k : ℤ) (t : ℝ) :
    conj (phase T c k t) = -phase T c (-k) t := by
  unfold phase harmonic
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    map_intCast, map_ofNat, Int.cast_neg]
  ring_nf

theorem phase_norm (c : ℝ) (k : ℤ) (t : ℝ) : ‖phase T c k t‖ = |c| := by
  simp [phase, norm_mul, norm_harmonic]

def dyn (c : ℝ) (q : ℕ) (t : ℝ) (x : Joint F) : Joint F :=
  pair (phase T c (-(q:ℤ)) t • D.B t (x true)) (phase T c q t • D.B t (x false))

def trunc (c : ℝ) (q m : ℕ) (t : ℝ) : Joint F →L[ℂ] Joint F :=
  block (phase T c (-(q:ℤ)) t • (D.C m t).comp (read true))
    (phase T c (q:ℤ) t • (D.C m t).comp (read false))

theorem tcont (c : ℝ) (q m : ℕ) : Continuous (D.trunc c q m) := by
  have hc (k : ℤ) : Continuous (phase T c k) := by unfold phase harmonic; fun_prop
  exact block_continuous ((hc _).smul ((D.continuous m).clm_comp continuous_const))
    ((hc _).smul ((D.continuous m).clm_comp continuous_const))

theorem dyn_growth (c : ℝ) (q m : ℕ) (t : ℝ) (x : Joint F) (hx : D.P₂ m x = x) :
    ‖D.dyn c q t x‖ ≤ 2*G*|c| * Real.sqrt ((m:ℝ)+1) * ‖x‖ := by
  have hg := D.nonneg
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_split]
  simp only [dyn, fst, snd, norm_smul, phase_norm]
  have h (i : Bool) := pow_le_pow_left₀ (mul_nonneg (abs_nonneg c) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (D.growth m t (x i) (D.component hx i)) (abs_nonneg c)) 2
  apply (add_le_add (h true) (h false)).trans
  rw [mul_pow (2*G*|c| * _) ‖x‖, norm_split x]
  exact le_of_eq (by ring)

def particle (c : ℝ) (q : ℕ) : ParticleData (Joint F) (2*G*|c|) where
  P := D.P₂
  G := D.dyn c q
  C := D.trunc c q
  nonneg := mul_nonneg (mul_nonneg (by norm_num) D.nonneg) (abs_nonneg _)
  nested := by
    intro i j x
    apply PiLp.ext
    intro k
    rw [proj, proj, proj, D.nested]
  contract := by
    intro m x
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_split, norm_split x, proj, proj]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (D.contract _ _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (D.contract _ _) 2)
  symmetric := by
    intro m x y
    rw [inner_split, inner_split]
    simp only [proj, D.symmetric]
  dense := D.joint_dense
  raise := by
    intro m t x hx
    apply PiLp.ext
    intro i
    rw [proj]
    cases i <;> simp only [dyn, fst, snd, map_smul, D.raise m t _ (D.component hx _)]
  growth := D.dyn_growth c q
  skew := by
    intro m t x hx
    rw [inner_split, inner_split]
    simp only [dyn, fst, snd, inner_smul_right, inner_smul_left, phase_conj, neg_neg,
      D.fieldSymm m t _ _ (D.component hx _) (D.component hx _)]
    ring
  compress := by
    intro m t x
    apply PiLp.ext
    intro i
    rw [proj]
    cases i
    · change phase T c (-(q:ℤ)) t • D.C m t (x true) = _
      rw [D.compress, dyn, fst, map_smul, proj]
    · change phase T c q t • D.C m t (x false) = _
      rw [D.compress, dyn, snd, map_smul, proj]
  continuous := D.tcont c q

theorem B_zero (t : ℝ) : D.B t 0 = 0 := by
  apply norm_eq_zero.mp
  have h := D.growth 0 t 0 (map_zero _)
  simpa only [norm_zero, mul_zero] using le_antisymm h (by simp)

theorem B_neg {m : ℕ} {x : F} (hx : D.P m x = x) (t : ℝ) :
    D.B t (-x) = -D.B t x := by
  have he (y : F) (hy : D.P m y = y) : D.C (m+1) t y = D.B t y := by
    have hh : D.P (m+1) y = y := by
      calc
        _ = D.P (m+1) (D.P m y) := congrArg _ hy.symm
        _ = y := by rw [D.nested, min_eq_right (Nat.le_succ _), hy]
    rw [D.compress, hh, D.raise m t y hy]
  rw [← he _ hx, ← he (-x) (by rw [map_neg, hx]), map_neg]

def Q : Joint F →L[ℂ] Joint F :=
  block (-((D.S : F →L[ℂ] F).comp (read false))) ((D.S : F →L[ℂ] F).comp (read true))

theorem Q_comm (c : ℝ) (q n : ℕ) (t : ℝ) (x : Joint F) (hx : D.P₂ n x = x) :
    D.Q (D.dyn c q t x) = D.dyn c q t (D.Q x) := by
  apply PiLp.ext
  intro i
  cases i
  · change -D.S (phase T c (-(q:ℤ)) t • D.B t (x true)) =
      phase T c (-(q:ℤ)) t • D.B t (D.S (x true))
    rw [map_smul, D.odd n t _ (D.component hx _), smul_neg, neg_neg]
  · change D.S (phase T c q t • D.B t (x false)) =
      phase T c q t • D.B t (-D.S (x false))
    have h : D.P n (D.S (x false)) = D.S (x false) := by
      rw [← D.parityP, D.component hx]
    rw [map_smul, D.odd n t _ (D.component hx _), D.B_neg h]

def probe (c : ℝ) (q : ℕ) : (D.particle c q).Probe F where
  L := read false
  J := read true
  e := pair 0 D.vacuum
  g := pair D.vacuum 0
  e0 := by
    change D.P₂ 0 _ = _
    apply PiLp.ext
    intro i
    cases i <;> simp [proj, D.vac0]
  g0 := by
    change D.P₂ 0 _ = _
    apply PiLp.ext
    intro i
    cases i <;> simp [proj, D.vac0]
  en := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [norm_split, D.vacNorm]
  gn := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [norm_split, D.vacNorm]
  ev := rfl
  gv := rfl
  split := fun x => (norm_split x).symm
  flipL := by
    intro n t y _ hy
    change y true = 0 at hy
    change phase T c (-(q:ℤ)) t • D.B t (y true) = 0
    rw [hy, D.B_zero, smul_zero]
  flipJ := by
    intro n t y _ hy
    change y false = 0 at hy
    change phase T c q t • D.B t (y false) = 0
    rw [hy, D.B_zero, smul_zero]
  Q := D.Q
  S := D.S
  qe := by
    change pair (-D.S 0) (D.S D.vacuum) = pair 0 D.vacuum
    rw [map_zero, neg_zero, D.vacEven]
  qg := by
    change pair (-D.S D.vacuum) (D.S 0) = -pair D.vacuum 0
    apply PiLp.ext
    intro i
    cases i <;> simp [PiLp.neg_apply, D.vacEven]
  qL := fun _ => rfl
  qJ := fun _ => rfl
  comm := D.Q_comm c q

theorem harmonic_mul (T : ℝ) (m n : ℤ) (t : ℝ) :
    harmonic T m t * harmonic T n t = harmonic T (m+n) t := by
  unfold harmonic
  rw [← Complex.exp_add, Int.cast_add]
  congr 1
  ring

theorem shifted (c : ℝ) (k : ℤ) (t : ℝ) :
    HasSum (fun n : ℕ => harmonic T ((n:ℤ)+k) t • ((-Complex.I * (c:ℂ)) • D.v n))
      (phase T c k t • D.B t D.vacuum) := by
  apply ((D.spectrum t).const_smul (phase T c k t)).congr_fun
  intro n
  rw [phase, smul_smul, smul_smul, ← harmonic_mul]
  congr 1
  ring

def vacuumSpectrum (c : ℝ) (q : ℕ) : (D.probe c q).Spectrum T c q b where
  v := fun n => (-Complex.I * (c:ℂ)) • D.v n
  summable := by
    simp only [norm_smul]
    exact D.summable.mul_left _
  noZero := by rw [D.noZero, smul_zero]
  weight := by
    intro n
    rw [norm_smul, mul_pow, D.weight, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  down := by
    intro t
    simp only [sub_eq_add_neg]
    exact D.shifted c (-(q:ℤ)) t
  up := D.shifted c q

#print axioms particle
#print axioms probe
#print axioms vacuumSpectrum

end FieldCuts
end
end Detector

open Filter Topology MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff
namespace Detector.Boson
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A smooth compactly supported spatial profile, normalized with respect
    to Euclidean volume. Direction independence enters separately. -/
structure Smear (a : ℝ) where
  f : Space → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  positive : ∀ x, 0 ≤ f x
  normalized : (∫ x, f x) = 1
  radius : ∀ x, f x ≠ 0 → ‖x‖ ≤ a
  radial : ∀ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, f (U x) = f x

namespace Smear
variable {a : ℝ} (p : Smear a)

def law : Measure Space := volume.withDensity (fun x => ENNReal.ofReal (p.f x))

instance prob : IsProbabilityMeasure p.law := by
  constructor
  have hi := p.smooth.continuous.integrable_of_hasCompactSupport p.compact (μ := volume)
  have hn : 0 ≤ᶠ[ae (volume : Measure Space)] p.f := Eventually.of_forall p.positive
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, p.normalized, ENNReal.ofReal_one]

theorem support (u : Space) (hu : ‖u‖ = 1) : ∀ᵐ x ∂p.law, |⟪x,u⟫| ≤ a := by
  apply (ae_withDensity_iff p.smooth.continuous.measurable.ennreal_ofReal).mpr
  refine Eventually.of_forall (fun x hx => ?_)
  have h : p.f x ≠ 0 := fun h => hx (by simp [h])
  simpa only [hu, mul_one] using (abs_real_inner_le_norm x u).trans
    (mul_le_mul_of_nonneg_right (p.radius x h) (norm_nonneg u))

def schwartz : 𝓢(Space,ℂ) where
  toFun := fun x => (p.f x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp p.smooth
  decay' := by
    intro k n
    let g := fun x => (p.f x : ℂ)
    have hc : HasCompactSupport g := p.compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have hs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp p.smooth
    have hcc : HasCompactSupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    obtain ⟨C,hC⟩ := hcc.exists_bound_of_continuous ((continuous_norm.pow k).mul
      (hs.continuous_iteratedFDeriv (m := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).norm)
    refine ⟨C, fun x => ?_⟩
    exact (le_abs_self _).trans (hC x)

def formFactor (w : Space) := ∫ x, Complex.exp (((-2*Real.pi*⟪x,w⟫ : ℝ):ℂ)*Complex.I) ∂p.law

theorem form_eq (w : Space) :
    p.formFactor w = (SchwartzMap.fourierTransformCLM ℂ p.schwartz) w := by
  rw [formFactor, law, integral_withDensity_eq_integral_toReal_smul
    p.smooth.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    SchwartzMap.fourierTransformCLM_apply, Real.fourierIntegral_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (p.positive x), Complex.real_smul, smul_eq_mul, mul_comm]
  rfl

theorem decay :
    ∃ K : ℝ, 0 < K ∧ ∀ w : Space, ‖w‖^3 * ‖p.formFactor w‖ ≤ K := by
  obtain ⟨K,hk,h⟩ := (SchwartzMap.fourierTransformCLM ℂ p.schwartz).decay 3 0
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨K,hk,fun w => by rw [p.form_eq]; exact h w⟩

theorem direction (w : Space) (U : Space ≃ₗᵢ[ℝ] Space) :
    p.formFactor (U w) = p.formFactor w := by
  have he : (⇑p.schwartz ∘ U) = p.schwartz := by
    funext x
    change (p.f (U x) : ℂ) = (p.f x : ℂ)
    rw [p.radial]
  rw [p.form_eq, p.form_eq, SchwartzMap.fourierTransformCLM_apply,
    ← Real.fourierIntegral_comp_linearIsometry, he]

theorem axis (T : ℝ) (u : Space) (n : ℕ) :
    amplitude p.law (fun x => ⟪x,u⟫) T n =
      ((Real.sqrt n / T : ℝ):ℂ) * p.formFactor ((-((n:ℝ)/T)) • u) := by
  rw [amplitude, formFactor]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  dsimp only
  rw [real_inner_smul_right]
  congr 3
  ring

/-- Schwartz decay eliminates the summability hypothesis of the Fock series. -/
theorem regular {T : ℝ} (hT : 0 < T) (u : Space) (hu : ‖u‖ = 1) :
    Summable (fun n => ‖amplitude p.law (fun x => ⟪x,u⟫) T n‖) := by
  obtain ⟨K,hK,hb⟩ := p.decay
  have hsum := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (K*T^2)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  by_cases h : n = 0
  · simp [h, amplitude]
  have hn : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hs : Real.sqrt (n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn0.le, by nlinarith⟩
  let w := (-((n:ℝ)/T)) • u
  have hw : ‖w‖ = n/T := by
    unfold w
    rw [norm_smul, hu, mul_one, norm_neg, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hh := hb w
  rw [hw] at hh
  rw [p.axis, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n:ℝ)/T) * ‖p.formFactor w‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hT.le) (norm_nonneg _)
    _ = (((n:ℝ)/T)^3 * ‖p.formFactor w‖) * (T^2*(1/(n:ℝ)^2)) := by
      field_simp
      ring
    _ ≤ K * (T^2*(1/(n:ℝ)^2)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem form_sphere {v w : Space} (h : ‖v‖ = ‖w‖) : p.formFactor v = p.formFactor w := by
  exact (p.direction v _).symm.trans (congrArg p.formFactor (Submodule.reflection_sub h))

/-- Reduction of the angular integral in the quotient two-point function.
    The measure is supported on unit vectors and has total area 4π. -/
theorem angular_weight (σ : Measure Space) [IsFiniteMeasure σ]
    (hs : ∀ᵐ v ∂σ, ‖v‖ = 1) (hσ : σ.real Set.univ = 4 * Real.pi)
    {T : ℝ} (hT : 0 < T) (u : Space) (hu : ‖u‖ = 1) (n : ℕ) :
    ‖amplitude p.law (fun x => ⟪x,u⟫) T n‖^2 =
      (2*Real.pi*n/T)/(8*Real.pi^2*T) *
      ∫ v, ‖p.formFactor ((-((n:ℝ)/T)) • v)‖^2 ∂σ := by
  have he : (fun v => ‖p.formFactor ((-((n:ℝ)/T)) • v)‖^2) =ᵐ[σ]
      fun _ => ‖p.formFactor ((-((n:ℝ)/T)) • u)‖^2 := by
    filter_upwards [hs] with v hv
    rw [p.form_sphere (v := (-((n:ℝ)/T)) • v) (w := (-((n:ℝ)/T)) • u)
      (by rw [norm_smul, norm_smul, hv, hu])]
  rw [integral_congr_ae he, integral_const, hσ, smul_eq_mul, p.axis, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp := Real.pi_pos
  field_simp
  ring

/-- No spectral weight, convergence or Fock-space axiom is an input to this
    construction. The axis is arbitrary, fixed once for the cyclic modes. -/
def modes {T : ℝ} (hT : 0 < T) {u : Space} (hu : ‖u‖ = 1) :=
  Boson.radial p.law (fun x => ⟪x,u⟫) T (p.regular hT u hu)

open scoped ComplexConjugate

/-- Radial compact-time model. W is the actual cut evolution.
    Free detector recurrence uses the relative phase, removing an overall phase. -/
theorem theorem41 {T : ℝ} (hT : 0 < T) {u : Space} (hu : ‖u‖ = 1)
    {q : ℕ} (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) {c : ℝ} (hc : c ≠ 0)
    (hsmall : |c| ≤ ParticleData.Probe.radius (2*(p.modes hT hu).G*T)
      (Real.sqrt (T^2*(p.modes hT hu).weight q))) :
    let d := p.modes hT hu
    let D := d.field.particle c q
    let R := d.field.probe c q
    (∀ x : F, free T T x = x) ∧ harmonic T (q:ℤ) T = 1 ∧
    0 < (q:ℝ)*Real.cos (2*Real.pi*q*a/T)^2 ∧
    (q:ℝ)*Real.cos (2*Real.pi*q*a/T)^2 ≤ T^2*d.weight q ∧
    ∃ W : Joint F ≃ₗᵢ[ℂ] Joint F, D.IsEvolution T W ∧
      R.Endpoint W c (2*d.G*T) (T^2*d.weight q) ∧
      (W : Joint F →L[ℂ] Joint F) ∈ unitary (Joint F →L[ℂ] Joint F) ∧
      (R.channel W : Qubit → Qubit) ≠ id ∧
      (¬ ∃ U : Qubit, ∀ (ρ : Qubit) (i j : Bool), R.channel W ρ i j =
        ∑ k : Bool, ∑ l : Bool, U i k * ρ k l * conj (U j l)) ∧
      ∀ M : Qubit →ₗ[ℂ] Qubit, (∀ ρ, PSD ρ → PSD (M ρ)) → (∀ ρ, tr (M ρ) = tr ρ) →
        ¬ Function.LeftInverse M (R.channel W) := by
  let d := p.modes hT hu
  let Y := fun x : Space => ⟪x,u⟫
  have hy : Measurable Y := by unfold Y; fun_prop
  have hsp := p.support u hu
  have hg : 0 < d.G := radial_positive p.law Y hy hT hq ha haq hsp (p.regular hT u hu)
  refine ⟨free_period hT, harmonic_period hT _, ?_⟩
  exact (d.field.probe c q).theorem41 p.law (fun x => 2*Real.pi*q*Y x/T)
    (by fun_prop) hT hq ha haq (phase_bound p.law Y hT hsp)
    (radial_weight p.law Y (p.regular hT u hu) q) hg rfl (d.field.vacuumSpectrum c q) hc hsmall

#print axioms theorem41

end Smear
end
end Detector.Boson

#print axioms Detector.Boson.lower_norm
#print axioms Detector.Boson.adjoint_lower_apply
#print axioms Detector.Boson.lower_sum_bound
#print axioms Detector.Boson.Profile.A_bound
#print axioms Detector.Boson.Profile.C_continuous
#print axioms Detector.Boson.Profile.B_eq
#print axioms Detector.Boson.Profile.B_odd
#print axioms Detector.Boson.Profile.spectrum
#print axioms Detector.Boson.Profile.vacuum_covariance
#print axioms Detector.Boson.Smear.decay
#print axioms Detector.Boson.Smear.regular
#print axioms Detector.Boson.Smear.angular_weight

namespace Detector.Boson.Smear
open MeasureTheory
open scoped ComplexInnerProductSpace RealInnerProductSpace

/-- Agreement of the radial Fock vacuum covariance with the angular shell
    integral of the spatially smeared quotient field. No time smearing or
    finite frequency cutoff is used here. -/
theorem angular_covariance {a T : ℝ} (p : Smear a) (hT : 0 < T)
    {u : Space} (hu : ‖u‖ = 1) (t s : ℝ) :
    let d := p.modes hT hu
    HasSum (fun n : ℕ =>
      (((Shell.alpha T n)^2 * ∫ v, ‖p.formFactor ((-((n:ℝ)/T)) • v)‖^2
        ∂Shell.area : ℝ) : ℂ) * harmonic T (-(n:ℤ)) (t-s))
      (inner (𝕜 := ℂ) (d.B t vacuum) (d.B s vacuum)) := by
  let d := p.modes hT hu
  apply (d.vacuum_covariance t s).congr_fun
  intro n
  have hw : d.weight n = (2*Real.pi*n/T)/(8*Real.pi^2*T) *
      ∫ v, ‖p.formFactor ((-((n:ℝ)/T)) • v)‖^2 ∂Shell.area :=
    p.angular_weight Shell.area Shell.area_support Shell.area_total hT u hu n
  rw [hw, Shell.alpha_sq hT]
  rfl

#print axioms angular_covariance
end Detector.Boson.Smear

namespace Detector.Boson.Profile
open scoped Classical
noncomputable section
variable (d : Profile)

/-- One-particle vector of the spatially smeared field at a fixed time.
    The index i labels the shell n=i+1. -/
def packet (t : ℝ) : Shell.One Shell.area := by
  refine ⟨fun i => d.z i t • Shell.unitFlat, ?_⟩
  apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
  apply memℓp_gen
  simpa only [norm_smul, Shell.unitFlat_norm, mul_one, norm_z, Real.rpow_one,
    ENNReal.toReal_one] using (summable_nat_add_iff 1).mpr d.regular

theorem packet_coordinates (t : ℝ) (k : Shell.Labels) :
    Shell.basis.repr (d.packet t) k = if k.2 = Shell.pole then d.z k.1 t else 0 := by
  rw [HilbertBasis.repr_apply_apply,Shell.basis_eq,Shell.modeBasis,lp.inner_single_left]
  change inner (𝕜 := ℂ) (Shell.angularBasis k.2) (d.z k.1 t • Shell.unitFlat) = _
  have hh := orthonormal_iff_ite.mp Shell.angularBasis.orthonormal k.2 Shell.pole
  rw [Shell.angular_pole] at hh
  rw [inner_smul_right,hh]
  split <;> simp

/-- Equality on the finite-particle core of the actual Segal operator and
    the field used in the Dyson evolution. It holds on all angular sectors. -/
theorem field_identification (t : ℝ) {m : ℕ} {x : F} (hx : P m x = x) :
    segal (Shell.basis.repr (d.packet t)) x = d.B t x := by
  rw [segal_core _ hx,d.B_eq hx]
  apply (segal_sum (m+1) (Shell.basis.repr (d.packet t)) x).unique
  refine (ri_injective.hasSum_iff ?_).mp ?_
  · rintro ⟨i,j⟩ hj
    have h : j ≠ Shell.pole := by
      intro he
      subst j
      exact hj ⟨i,rfl⟩
    simp [packet_coordinates,h,term]
  · apply (d.C_sum (m+1) t x).congr_fun
    intro i
    simp [Function.comp_apply,packet_coordinates,radialIndex]
#print axioms field_identification
end
end Detector.Boson.Profile

namespace Detector.Boson.Smear
open MeasureTheory
variable {a T : ℝ} (p : Smear a) (hT : 0 < T) {u : Space} (hu : ‖u‖ = 1)

/-- Direct Fourier formula at fixed time, including the normalization
    of the angular constant mode and the positive creation phase. -/
theorem packet_fourier (t : ℝ) (i : ℕ) :
    ⇑((p.modes hT hu).packet t i) =ᵐ[Shell.area] fun v =>
      (Shell.alpha T (i+1) : ℂ) * harmonic T ((i+1:ℕ):ℤ) t *
        p.formFactor ((-(((i+1:ℕ):ℝ)/T)) • v) := by
  let d := p.modes hT hu
  let c := (2 * Real.sqrt Real.pi)⁻¹
  change ⇑(d.z i t • (c • Shell.flat Shell.area)) =ᵐ[Shell.area] _
  filter_upwards [Shell.area_support, Lp.coeFn_smul (d.z i t) (c • Shell.flat Shell.area),
    Lp.coeFn_smul c (Shell.flat Shell.area), Shell.flat_ae] with v hv h1 h2 h3
  have hF : p.formFactor ((-(((i+1:ℕ):ℝ)/T)) • v) =
      p.formFactor ((-(((i+1:ℕ):ℝ)/T)) • u) := p.form_sphere
        (by rw [norm_smul,norm_smul,hu,hv])
  rw [h1,Pi.smul_apply,h2,Pi.smul_apply,h3,Complex.real_smul,smul_eq_mul,hF]
  change (harmonic T ((i+1:ℕ):ℤ) t * amplitude p.law (fun x => inner (𝕜 := ℝ) x u) T (i+1))
    * ((c:ℂ)*1) = _
  rw [p.axis, Shell.alpha]
  unfold c
  push_cast
  ring

#print axioms packet_fourier
end Detector.Boson.Smear

namespace Detector.Shell
open scoped ComplexConjugate
variable {T : ℝ} (hT : 0 < T)

theorem field_add (f g : Test) {x : FullFock} {m : ℕ} (hx : Boson.P m x = x) :
    field hT (f + g) x = field hT f x + field hT g x := by
  have he : modes hT (f + g) = modes hT f + modes hT g := by
    change basis.repr (V area hT (f + g)) = _
    rw [map_add,map_add]
    rfl
  unfold field
  rw [he, Boson.segal_core _ hx, Boson.segal_core _ hx, Boson.segal_core _ hx]
  apply (Boson.segal_sum (m+1) _ x).unique
  apply ((Boson.segal_sum (m+1) (modes hT f) x).add
    (Boson.segal_sum (m+1) (modes hT g) x)).congr_fun
  intro i
  simp only [Boson.term,lp.coeFn_add,Pi.add_apply,map_add,add_smul]
  abel

theorem field_real_smul (r : ℝ) (f : Test) {x : FullFock} {m : ℕ} (hx : Boson.P m x = x) :
    field hT ((r:ℂ) • f) x = (r:ℂ) • field hT f x := by
  have he : modes hT ((r:ℂ) • f) = (r:ℂ) • modes hT f := by
    change basis.repr (V area hT ((r:ℂ) • f)) = _
    rw [map_smul,map_smul]
    rfl
  unfold field
  rw [he,Boson.segal_core _ hx,Boson.segal_core _ hx]
  apply (Boson.segal_sum (m+1) _ x).unique
  apply ((Boson.segal_sum (m+1) (modes hT f) x).const_smul (r:ℂ)).congr_fun
  intro i
  simp only [Boson.term,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,map_mul,
    Complex.conj_ofReal,mul_smul,smul_add]

#print axioms field_add
#print axioms field_real_smul
end Detector.Shell

namespace Detector.Boson
open scoped Classical ComplexConjugate
open ContinuousLinearMap (adjoint)

theorem energy_plus (a : Occ Shell.Labels) (k : Shell.Labels) :
    energy (a + Finsupp.single k 1) = energy a + (k.1+1) := by
  simp [energy,Finsupp.sum_add_index',mul_add]

theorem phase_plus (T t : ℝ) (n j : ℕ) :
    harmonic T (-((n+j:ℕ):ℤ)) t =
    harmonic T (-(n:ℤ)) t * conj (harmonic T (j:ℤ) t) := by
  unfold harmonic
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,map_div₀,Complex.conj_I,Complex.conj_ofReal,map_intCast,map_ofNat]
  push_cast
  ring

theorem phase_minus (T t : ℝ) {a : Occ Shell.Labels} {k : Shell.Labels} (h : a k ≠ 0) :
    harmonic T (-(energy (a - Finsupp.single k 1):ℤ)) t =
      harmonic T (-(energy a:ℤ)) t * harmonic T ((k.1+1:ℕ):ℤ) t := by
  have h1 := energy_plus (a - Finsupp.single k 1) k
  rw [sub_single_add_back _ _ h] at h1
  rw [h1,phase_plus,mul_assoc]
  have h2 : ∀ j : ℤ, conj (harmonic T j t) * harmonic T j t = 1 := by
    intro j
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,norm_harmonic]
    simp
  rw [h2,mul_one]

/-- Implementation of time translation on each Segal summand, with the
    free unitary on every mode in each shell, not only the coupled ones. -/
theorem free_term (T t : ℝ) (m : ℕ) (k : Shell.Labels) (z : ℂ) (x : F) :
    term m k z (free T t x) =
      free T t (term m k (harmonic T ((k.1+1:ℕ):ℤ) t * z) x) := by
  have hl : lower m k (free T t x) =
      conj (harmonic T ((k.1+1:ℕ):ℤ) t) • free T t (lower m k x) := by
    apply lp.ext
    funext a
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,free_apply,lower_apply]
    split
    · rw [energy_plus,phase_plus]
      ring
    · ring
  have hr : adjoint (lower m k) (free T t x) =
      harmonic T ((k.1+1:ℕ):ℤ) t • free T t (adjoint (lower m k) x) := by
    apply lp.ext
    funext a
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,free_apply,adjoint_lower_apply]
    split
    · ring
    · next h =>
      rw [phase_minus T t (not_or.mp h).1]
      ring
  simp only [term,hl,hr,map_add,map_smul,map_mul,mul_smul]
  module

theorem free_core (T t : ℝ) {x : F} {m : ℕ} (hx : P m x = x) :
    P m (free T t x) = free T t x := by
  apply p_fix.mpr
  intro a ha
  rw [free_apply, p_fix.mp hx a ha, mul_zero]

#print axioms free_term
end Detector.Boson

namespace Detector.Shell
open MeasureTheory Filter
variable {T : ℝ} (hT : 0 < T)

theorem translate_transform (t : ℝ) (f g : Test) (hg : ∀ x, g (x + event t 0) = f x)
    (n : ℕ) (u : Space) : transform T g n u = harmonic T (n:ℤ) t * transform T f n u := by
  have hh : inner (𝕜 := ℝ) (event t 0) (momentum T n u) = t * (-((n:ℝ)/T)) := by
    rw [momentum, event_inner, inner_zero_left, add_zero]
  rw [transform_integral, transform_integral, ← integral_add_right_eq_self _ (event t 0),
    mul_left_comm (harmonic T (n:ℤ) t), ← integral_const_mul (harmonic T (n:ℤ) t)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  dsimp only
  rw [hg,inner_add_left,hh,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  have he : Complex.exp (((-2 * Real.pi * (t * (-((n:ℝ)/T))) : ℝ):ℂ)*Complex.I) =
      harmonic T (n:ℤ) t := by
    unfold harmonic
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem translate_modes (t : ℝ) (f g : Test) (hg : ∀ x, g (x + event t 0) = f x)
    (k : Labels) :
    modes hT g k = harmonic T ((k.1+1:ℕ):ℤ) t * modes hT f k := by
  let n := k.1+1
  have he : shell area hT g n = harmonic T (n:ℤ) t • shell area hT f n := by
    apply Lp.ext
    filter_upwards [shell_ae area hT g n, shell_ae area hT f n,
      Lp.coeFn_smul (harmonic T (n:ℤ) t) (shell area hT f n)] with u h1 h2 h3
    rw [h1,h3,Pi.smul_apply,h2,smul_eq_mul,translate_transform t f g hg]
  simp only [modes,HilbertBasis.repr_apply_apply,basis_eq,modeBasis,
    lp.inner_single_left, vector_eq]
  rw [he,inner_smul_right]

theorem time_covariance (t : ℝ) (f g : Test) (hg : ∀ x, g (x + event t 0) = f x)
    {m : ℕ} {x : FullFock} (hx : Boson.P m x = x) :
    field hT f (Boson.free T t x) = Boson.free T t (field hT g x) := by
  unfold field
  rw [Boson.segal_core _ (Boson.free_core _ _ hx), Boson.segal_core _ hx]
  apply (Boson.segal_sum (m+1) (modes hT f) (Boson.free T t x)).unique
  apply ((Boson.free T t).hasSum (Boson.segal_sum (m+1) (modes hT g) x)).congr_fun
  intro i
  rw [Boson.free_term,translate_modes hT t f g hg]

#print axioms time_covariance
end Detector.Shell

namespace Detector.Boson.Profile

theorem B_translate (d : Profile) (t : ℝ) {m : ℕ} {x : F} (hx : P m x = x) :
    d.B 0 (free d.T t x) = free d.T t (d.B t x) := by
  rw [d.B_eq (free_core _ _ hx),d.B_eq hx]
  apply (d.C_sum (m+1) 0 _).unique
  apply ((free d.T t).hasSum (d.C_sum (m+1) t x)).congr_fun
  intro i
  have hz : d.z i 0 = d.amp (i+1) := by simp [z,harmonic]
  rw [free_term,hz]
  rfl

#print axioms B_translate
end Detector.Boson.Profile

namespace Detector.Boson.Smear
open MeasureTheory

/-- The small-coupling interval in the endpoint theorem has positive length. -/
theorem radius_positive {a T : ℝ} (p : Smear a) (hT : 0 < T) {u : Space} (hu : ‖u‖ = 1)
    {q : ℕ} (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    0 < ParticleData.Probe.radius (2*(p.modes hT hu).G*T)
      (Real.sqrt (T^2*(p.modes hT hu).weight q)) := by
  let Y := fun x : Space => inner (𝕜 := ℝ) x u
  have hb : 0 < (p.modes hT hu).weight q :=
    (radial_shell (b := (p.modes hT hu).weight) p.law (fun x => 2*Real.pi*q*Y x/T)
      (by fun_prop) hT hq ha haq (phase_bound p.law Y hT (p.support u hu))
      (radial_weight p.law Y (p.regular hT u hu) q)).1
  have hg := (p.modes hT hu).G_pos hb
  unfold ParticleData.Probe.radius
  exact lt_min (by positivity) (by positivity)

#print axioms radius_positive
end Detector.Boson.Smear

namespace Detector.Shell
noncomputable section

/-- Test functions modulo the complex span of period-translation differences.
    The quotient is defined independently of any choice of field or vacuum. -/
def translations (T : ℝ) : Submodule ℂ Test :=
  Submodule.span ℂ {d | ∃ f g : Test, (∀ x, g (x + event T 0) = f x) ∧ d = g - f}

abbrev PeriodicTest (T : ℝ) := Test ⧸ translations T

def project (T : ℝ) : Test →ₗ[ℂ] PeriodicTest T := (translations T).mkQ

theorem project_shift (T : ℝ) (f g : Test) (hg : ∀ x, g (x + event T 0) = f x) :
    project T g = project T f := by
  apply (Submodule.Quotient.eq (translations T)).mpr
  exact Submodule.subset_span ⟨f,g,hg,rfl⟩

variable {T : ℝ} (hT : 0 < T)
theorem kills_translations : translations T ≤ LinearMap.ker (V area hT) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,g,hg,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub]
  exact sub_eq_zero.mpr (shift area hT f g hg)

def periodicVector : PeriodicTest T →ₗ[ℂ] One area :=
  (translations T).liftQ (V area hT) (kills_translations hT)

theorem periodic_project (f : Test) :
    periodicVector hT (project T f) = vector area hT f := rfl

def periodicW (f g : PeriodicTest T) : ℂ :=
  inner (𝕜 := ℂ) (periodicVector hT f) (periodicVector hT g)

theorem periodic_pullback (f g : Test) :
    periodicW hT (project T f) (project T g) = vacuum hT f g := rfl

theorem continuous_periodic : Continuous (fun p : PeriodicTest T × PeriodicTest T =>
    periodicW hT p.1 p.2) := by
  have hv : Continuous (periodicVector hT) :=
    (translations T).isOpenQuotientMap_mkQ.continuous_comp_iff.mp (continuous_vector area hT)
  exact (hv.comp continuous_fst).inner (hv.comp continuous_snd)

theorem positive_periodic {ι : Type*} (s : Finset ι) (f : ι → PeriodicTest T) (c : ι → ℂ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * periodicW hT (f i) (f j)).re := by
  choose g hg using (fun i => Submodule.Quotient.mk_surjective (translations T) (f i))
  have he : ∀ i, project T (g i) = f i := hg
  simp only [← he,periodic_pullback]
  exact positive_type area hT s g c

theorem periodic_kg (f : Test) : periodicVector hT (project T (kg f)) = 0 := by
  rw [periodic_project]
  exact inner_self_eq_zero.mp (bisolution area hT area_support f (kg f)).1

#print axioms project_shift
#print axioms periodic_pullback
#print axioms continuous_periodic
#print axioms positive_periodic
#print axioms periodic_kg

def periodicField (f : PeriodicTest T) := Boson.segal (basis.repr (periodicVector hT f))

theorem field_pullback (f : Test) : periodicField hT (project T f) = field hT f := rfl

theorem periodic_two_point (f g : PeriodicTest T) :
    inner (𝕜 := ℂ) Ω (periodicField hT f (periodicField hT g Ω)) = periodicW hT f g := by
  unfold periodicField Ω periodicW
  rw [Boson.segal_two_point, basis.repr.inner_map_map]

theorem periodic_ccr (f g : PeriodicTest T) {x : FullFock} {m : ℕ} (hx : Boson.P m x = x) :
    periodicField hT f (periodicField hT g x) - periodicField hT g (periodicField hT f x) =
      (periodicW hT f g - periodicW hT g f) • x := by
  unfold periodicField periodicW
  rw [Boson.segal_commute _ _ hx,basis.repr.inner_map_map,basis.repr.inner_map_map]

#print axioms field_pullback
#print axioms periodic_two_point
#print axioms periodic_ccr

end
end Detector.Shell
