import FockExactPrice
import NoOverlap
import OneAtomFull

/-! Exhaustive spectral classification. Infeasibility is kept separate
from every real-valued price, including zero. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H}

variable {ι : Type*} (b : HilbertBasis ι ℂ H) {z : ℂ} {p : ℝ}

theorem single_price {i : ℂ} (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x)
    (hp : 0 < p) (hq : p ≤ 1) (ha : 0 < atom U ψ i)
    (ho : ∀ j, j ≠ i → atom U ψ j = 0) :
    IsLeast (jointCosts b V U ψ p)
      ((Real.sqrt ((1-p)^2+4*p*(1-atom U ψ i^2)) - (1-p))/2) ∧
    ((∃! σ, Winner b V U ψ p σ) ↔ p=1 ∨ z ≠ i) := by
  by_cases h : p ≠ 1 ∨ atom U ψ i ≠ 1
  · have hj := one_active hψ hp hq ha ho h
    rw [← one_cost (atom U ψ) i p]
    exact ⟨hj.least b hp hψ hV hq,by simpa using hj.winner_iff b hp hψ hV hq⟩
  push_neg at h
  obtain ⟨rfl,he⟩ := h
  obtain ⟨hl,hd⟩ := degenerate_atom b hψ hV he
  refine ⟨by simpa [he] using hl,iff_of_true ?_ (.inl rfl)⟩
  obtain ⟨σ,hs,hs'⟩ := hl.1
  refine ⟨σ,⟨hs,hs'.symm.trans hl.csInf_eq.symm⟩,?_⟩
  rintro τ ⟨ht,ht'⟩
  exact program_unique_one ht hs ((hd τ ht (ht'.trans hl.csInf_eq).le).2.trans
    (hd σ hs hs'.symm.le).2.symm)

/-- The cases are determined solely by the point projections of ψ,
and in the zero-overlap case by existence of an invariant on-state. -/
def PriceLaw (V U : H ≃ₗᵢ[ℂ] H) (ψ : H) (z : ℂ) (p : ℝ) :=
  (p=0 ∧ IsLeast (jointCosts b V U ψ p) 0 ∧ ∃! σ, Winner b V U ψ p σ) ∨
  (0<p ∧ ((∃ σ, ProgramState b V U p σ) ↔ ∃ τ, BranchState U τ) ∧
    (((∀ i, atom U ψ i = 0) ∧
       ((∃ τ, BranchState U τ) → IsLeast (jointCosts b V U ψ p) p) ∧
       ((∃! σ, Winner b V U ψ p σ) ↔
        (∃! τ, BranchState U τ) ∧ (p = 1 ∨ ∀ x, U x = z • x → x = 0))) ∨
     (∃ i, 0 < atom U ψ i ∧ (∀ j, j ≠ i → atom U ψ j = 0) ∧
       IsLeast (jointCosts b V U ψ p)
         ((Real.sqrt ((1-p)^2+4*p*(1-atom U ψ i^2)) - (1-p))/2) ∧
       ((∃! σ, Winner b V U ψ p σ) ↔ p=1 ∨ z ≠ i)) ∨
     ((∃ i j, i ≠ j ∧ 0 < atom U ψ i ∧ 0 < atom U ψ j) ∧
       ∃! J, Active (atom U ψ) J p ∧
         IsLeast (jointCosts b V U ψ p) (level (atom U ψ) J p + p - 1) ∧
         ((∃! σ, Winner b V U ψ p σ) ↔ p=1 ∨ z ∉ J))))

theorem price_law (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x)
    (U : H ≃ₗᵢ[ℂ] H) (hp : 0 ≤ p) (hq : p ≤ 1) : PriceLaw b V U ψ z p := by
  rcases hp.eq_or_lt with hh|hh
  · subst p
    exact .inl ⟨rfl,zero_price b U hψ hV⟩
  refine .inr ⟨hh,program_iff_on b hV hh hq,?_⟩
  by_cases hn : ∀ i, atom U ψ i = 0
  · exact .inl ⟨hn,fun hU => (no_atom b hψ hV hU hh hq hn).1,
      no_overlap_unique b hψ hV hh hq hn⟩
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  have hi' : 0 < atom U ψ i := lt_of_le_of_ne (norm_nonneg _) hi.symm
  right
  by_cases ho : ∀ j, j ≠ i → atom U ψ j = 0
  · exact .inl ⟨i,hi',ho,single_price b hψ hV hh hq hi' ho⟩
  push_neg at ho
  obtain ⟨j,hji,hj⟩ := ho
  have ha : ∃ i j, i ≠ j ∧ 0 < atom U ψ i ∧ 0 < atom U ψ j :=
    ⟨i,j,hji.symm,hi',lt_of_le_of_ne (norm_nonneg _) hj.symm⟩
  exact .inr ⟨ha,spectral_price b hψ hV hh hq ha⟩

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear

theorem fock_all_couplings {T a : ℝ} (f : Smear a) (hT : 0 < T) (q : ℕ)
    {κ : Type*} (e : HilbertBasis κ ℂ (Joint F)) (c : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    PriceLaw e (group d q hT 0 T) (group d q hT c T) ψ ((-1:ℂ)^q) p := by
  intro d ψ
  exact price_law e (d.field.probe 0 q).en
    (fun x => (free_group d q hT T x).trans (freeJoint_closes hT q x)) _ hp hq

#print axioms single_price
#print axioms price_law
#print axioms fock_all_couplings
end Detector.Marginal
