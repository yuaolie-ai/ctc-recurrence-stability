import Mathlib.LinearAlgebra.Matrix.Trace
import PhaseSplit

/-!
# Finite-dimensional spectral-variance test

We use the spectral representation of a finite Hamiltonian and its
endpoint at each candidate return. There is no continuity assumption
on diagonalizers across crossings. The invariant below is the dimension
times the centered trace, avoiding divisions until the final identity.
-/
open Matrix
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
namespace Detector.General.Variance
open Detector.Return
variable {d : Type*} [Fintype d] [DecidableEq d]
  (A B : Matrix d d ℂ)

/-- Centered trace times dimension. -/
def weight (M : Matrix d d ℂ) : ℝ :=
  ((Fintype.card d : ℂ) * trace (M * M) - trace M * trace M).re

def centered (M : Matrix d d ℂ) : Matrix d d ℂ :=
  M - (trace M / (Fintype.card d : ℂ)) • 1

def mixed (A B : Matrix d d ℂ) : ℝ :=
  ((Fintype.card d : ℂ) * (trace (A * B) + trace (B * A)) -
    (trace A * trace B + trace B * trace A)).re

omit [DecidableEq d] in
theorem quadratic (t : ℝ) : weight (A + t • B) =
    weight A + mixed A B * t + weight B * t^2 := by
  simp only [weight,mixed,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,
    trace_smul,Complex.real_smul,Complex.sub_re,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

variable [Nonempty d]
theorem centered_trace :
    (trace (centered A * centered A)).re = weight A / Fintype.card d := by
  have hd : (Fintype.card d : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : trace (centered A * centered A) = ((Fintype.card d : ℂ) * trace (A*A) -
      trace A * trace A) / (Fintype.card d : ℂ) := by
    simp only [centered,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,
      trace_smul,Matrix.one_mul,Matrix.mul_one,trace_one,smul_eq_mul]
    field_simp
    ring
  rw [ht,weight,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.ofReal_natCast]

omit [Nonempty d] in
theorem centered_hermitian (h : ∀ i j, A j i = conj (A i j)) :
    ∀ i j, centered A j i = conj (centered A i j) := by
  have hc : conj (trace A) = trace A := by
    simp only [trace,diag_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => (h i i).symm
  intro i j
  simp only [centered,Matrix.sub_apply,Matrix.smul_apply,map_sub,map_smul,
    smul_eq_mul,map_mul,map_div₀,hc,map_natCast]
  by_cases e : i = j
  · subst j
    rw [Matrix.one_apply_eq,map_one,← h]
  rw [Matrix.one_apply_ne e,Matrix.one_apply_ne (Ne.symm e),map_zero,← h]

omit [Nonempty d] [DecidableEq d] in
theorem trace_positive (h : ∀ i j, A j i = conj (A i j)) (hn : A ≠ 0) :
    0 < (trace (A*A)).re := by
  have he (i j : d) : (A i j * A j i).re = Complex.normSq (A i j) := by
    rw [h i j,Complex.mul_conj,Complex.ofReal_re]
  simp only [trace,diag_apply,Matrix.mul_apply,Complex.re_sum,he]
  have ex : ∃ i j, A i j ≠ 0 := by
    by_contra! hz
    exact hn (Matrix.ext fun i j => hz i j)
  obtain ⟨i,j,hij⟩ := ex
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg
    (fun _ _ => Complex.normSq_nonneg _)) ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hij⟩

theorem positive (h : ∀ i j, B j i = conj (B i j)) (hn : ¬ ∃ z : ℂ, B = z • 1) :
    0 < weight B := by
  have hne : centered B ≠ 0 := fun he => hn ⟨_,sub_eq_zero.mp he⟩
  have hp := trace_positive _ (centered_hermitian B h) hne
  rw [centered_trace] at hp
  rw [lt_div_iff₀ (by positivity),zero_mul] at hp
  exact hp


/-- A spectral display of the Hamiltonian together with its unitary
endpoint. Both are in the same eigenbasis, which can depend on the
parameter. We do not use orthogonality of the diagonalizer. -/
def SpectralEndpoint (T : ℝ) (M U : Matrix d d ℂ) : Prop :=
  ∃ (E : d → ℝ) (X Y : Matrix d d ℂ), X * Y = 1 ∧ Y * X = 1 ∧
    M = X * diagonal (fun i => (E i : ℂ)) * Y ∧
    U = X * diagonal (fun i => phase T (E i)) * Y

def spread (E : d → ℝ) : ℝ :=
  (Fintype.card d : ℝ) * (∑ i, E i ^ 2) - (∑ i, E i)^2

omit [DecidableEq d] [Nonempty d] in
theorem pair_sum (E : d → ℝ) :
    ∑ i, ∑ j, (E i - E j)^2 = 2 * spread E := by
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
  unfold spread
  ring

omit [Nonempty d] in
theorem spectral_weight (E : d → ℝ) (X Y : Matrix d d ℂ) (h : Y * X = 1) :
    weight (X * diagonal (fun i => (E i : ℂ)) * Y) = spread E := by
  let D := diagonal (fun i => (E i : ℂ))
  have hh : X * D * Y * (X * D * Y) = X * (D * D) * Y := by
    rw [← mul_assoc,← mul_assoc,mul_assoc (X * D) Y X,h,mul_one,mul_assoc X D D]
  have ht (C : Matrix d d ℂ) : trace (X * C * Y) = trace C := by
    rw [trace_mul_cycle,h,one_mul]
  change ((Fintype.card d : ℂ) * trace (X * D * Y * (X * D * Y)) -
    trace (X * D * Y) * trace (X * D * Y)).re = _
  rw [hh,ht,ht]
  unfold D
  rw [diagonal_mul_diagonal,trace_diagonal,trace_diagonal]
  have he : ((Fintype.card d : ℂ) * (∑ i, (E i:ℂ) * (E i:ℂ)) -
      (∑ i, (E i:ℂ)) * (∑ i, (E i:ℂ))) = (spread E : ℂ) := by
    simp only [spread,pow_two,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_sum]
  rw [he,Complex.ofReal_re]

theorem phase_lattice {T x y : ℝ} (ht : 0 < T) (hh : phase T x = phase T y) :
    ∃ n : ℤ, x - y = (2 * Real.pi / T) * n := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hh
  have he := congrArg Complex.im hn
  simp only [Complex.mul_I_im,Complex.ofReal_re,Complex.add_im,← mul_assoc,
    Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero] at he
  refine ⟨-n,?_⟩
  rw [Int.cast_neg,div_mul_eq_mul_div,eq_div_iff ht.ne']
  linarith

omit [DecidableEq d] in
theorem energy_grid {T : ℝ} (ht : 0 < T) (E : d → ℝ)
    (hs : ∀ i j, phase T (E i) = phase T (E j)) :
    ∃ n : ℕ, spread E = (2 * Real.pi / T)^2 * n := by
  let k := Classical.choice (inferInstance : Nonempty d)
  let g := 2 * Real.pi / T
  choose m hm using fun i => phase_lattice ht (hs i k)
  have hc : spread E = g^2 * spread (fun i => (m i : ℝ)) := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
    rw [← pair_sum,mul_left_comm,← pair_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : E i - E j = g * ((m i:ℝ) - m j) := by
      rw [mul_sub]
      exact (sub_sub_sub_cancel_right (E i) (E j) (E k)).symm.trans
        (congrArg₂ (· - ·) (hm i) (hm j))
    rw [he,mul_pow]
  let n := (Fintype.card d : ℤ) * (∑ i, m i ^ 2) - (∑ i, m i)^2
  have hn : (n : ℝ) = spread (fun i => (m i : ℝ)) := by
    unfold n spread
    push_cast
    rfl
  have hp : 0 ≤ n := by
    have h2 : 0 ≤ (n : ℝ) := by
      have hl : 0 ≤ 2 * spread (fun i => (m i : ℝ)) := by
        rw [← pair_sum]
        exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith
    exact_mod_cast h2
  refine ⟨n.toNat,?_⟩
  rw [hc,← hn,← Int.cast_natCast,Int.toNat_of_nonneg hp]

/-- Each lattice level has at most two preimages. -/
theorem fiber_pair {a b c : ℝ} (ha : 0 < a) {u : ℝ} (y : ℝ)
    (hy : c + b*y + a*y^2 = u) :
    {x : ℝ | c + b*x + a*x^2 = u} ⊆ {y, -b/a-y} := by
  intro x hx
  change c + b*x + a*x^2 = u at hx
  have he : (x-y)*(a*(x+y)+b) = 0 := by
    rw [show (x-y)*(a*(x+y)+b) = (c+b*x+a*x^2) - (c+b*y+a*y^2) by ring,hx,hy,sub_self]
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · apply Or.inr
    change x = -b/a-y
    rw [eq_sub_iff_add_eq,eq_div_iff ha.ne']
    linarith

theorem finite_grid {a b c g : ℝ} (ha : 0 < a) (hg : 0 < g) (l r : ℝ) :
    {t ∈ Set.Icc l r | ∃ n : ℕ, c + b*t + a*t^2 = g*n}.Finite := by
  by_cases h : l ≤ r
  · let f := fun t : ℝ => c + b*t + a*t^2
    have hc : Continuous f := by unfold f; fun_prop
    obtain ⟨u,_,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h) hc.continuousOn
    let E := fun n : ℕ => {x : ℝ | c + b*x + a*x^2 = g*n}
    have he (n : ℕ) : (E n).Finite := by
      by_cases hx : (E n).Nonempty
      · obtain ⟨x,hx⟩ := hx
        exact ((Set.finite_singleton _).insert _).subset (fiber_pair ha x hx)
      rw [Set.not_nonempty_iff_eq_empty.mp hx]
      exact Set.finite_empty
    apply ((Set.finite_Iic ⌊f u / g⌋₊).biUnion (fun n _ => he n)).subset
    rintro t ⟨ht,n,hn⟩
    have hu : c + b*t + a*t^2 ≤ f u := hm ht
    rw [hn,mul_comm] at hu
    exact Set.mem_iUnion₂.mpr ⟨n,Nat.le_floor ((le_div_iff₀ hg).mpr hu),hn⟩
  simp only [Set.Icc_eq_empty_of_lt (lt_of_not_ge h),Set.mem_empty_iff_false,false_and,
    Set.setOf_false,Set.finite_empty]

omit [Nonempty d] in
/-- Inverting the diagonalizer transfers a scalar endpoint to all
eigenphases, including arbitrarily degenerate levels. -/
theorem scalar_phases {T : ℝ} {E : d → ℝ} {X Y : Matrix d d ℂ} (h : Y * X = 1)
    {z : ℂ} (hz : X * diagonal (fun i => phase T (E i)) * Y = z • 1) :
    ∀ i j, phase T (E i) = phase T (E j) := by
  have he : diagonal (fun i => phase T (E i)) = z • (1 : Matrix d d ℂ) := by
    have hc := congrArg (fun M : Matrix d d ℂ => Y * M * X) hz
    dsimp only at hc
    rw [← mul_assoc,← mul_assoc,h,one_mul,mul_assoc,h,mul_one,Matrix.mul_smul,
      mul_one,Matrix.smul_mul,h] at hc
    exact hc
  have ha (i : d) : phase T (E i) = z := by
    simpa only [diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      using congrArg (fun M => M i i) he
  exact fun i j => (ha i).trans (ha j).symm

theorem return_grid {T : ℝ} (ht : 0 < T) {M U : Matrix d d ℂ}
    (hd : SpectralEndpoint T M U) (hs : ∃ z : ℂ, U = z • 1) :
    ∃ n : ℕ, weight M = (2 * Real.pi / T)^2 * n := by
  obtain ⟨E,X,Y,_,hy,rfl,rfl⟩ := hd
  obtain ⟨_,hz⟩ := hs
  rw [spectral_weight E X Y hy]
  exact energy_grid ht E (scalar_phases hy hz)

/-- Centered trace grid in the manuscript's normalization. -/
theorem normalized_grid {T : ℝ} (ht : 0 < T) {M U : Matrix d d ℂ}
    (hd : SpectralEndpoint T M U) (hs : ∃ z : ℂ, U = z • 1) :
    ∃ n : ℕ, (trace (centered M * centered M)).re =
      (4 * Real.pi^2 / (Fintype.card d * T^2)) * n := by
  obtain ⟨n,hn⟩ := return_grid ht hd hs
  refine ⟨n,?_⟩
  rw [centered_trace,hn]
  ring

/-- Local finiteness of scalar returns along a finite-dimensional
Hermitian pencil. A spectral display is needed only at candidate returns. -/
theorem finite_returns (h : ∀ i j, B j i = conj (B i j)) (hn : ¬ ∃ z : ℂ, B = z • 1)
    {T : ℝ} (ht : 0 < T) (l r : ℝ) :
    {t ∈ Set.Icc l r | ∃ U, SpectralEndpoint T (A + t • B) U ∧
      ∃ z : ℂ, U = z • 1}.Finite := by
  have hg : 0 < (2 * Real.pi / T)^2 := by positivity
  refine (finite_grid (b := mixed A B) (c := weight A) (positive B h hn) hg l r).subset ?_
  rintro t ⟨hi,_,hd,hs⟩
  obtain ⟨n,hg'⟩ := return_grid ht hd hs
  exact ⟨hi,n,(quadratic A B t).symm.trans hg'⟩

#print axioms quadratic
#print axioms centered_trace
#print axioms centered_hermitian
#print axioms trace_positive
#print axioms positive
#print axioms pair_sum
#print axioms spectral_weight
#print axioms phase_lattice
#print axioms energy_grid
#print axioms fiber_pair
#print axioms finite_grid
#print axioms scalar_phases
#print axioms return_grid
#print axioms normalized_grid
#print axioms finite_returns
end Detector.General.Variance
