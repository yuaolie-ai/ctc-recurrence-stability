import Detector
namespace Detector
noncomputable section
open scoped ComplexConjugate ComplexInnerProductSpace

/-- Hermitian positivity on an arbitrary finite ancilla tensored with the detector. -/
def BlockPSD {ι : Type*} [Fintype ι] (ρ : ι → ι → Qubit) : Prop :=
  (∀ a b i j, conj (ρ a b i j) = ρ b a j i) ∧
  ∀ z : ι → Bool → ℂ, 0 ≤ (∑ a, ∑ b, ∑ i, ∑ j, conj (z a i) * ρ a b i j * z b j).re

def CompletelyPositive (Φ : Qubit →ₗ[ℂ] Qubit) : Prop :=
  ∀ (n : ℕ) (ρ : Fin n → Fin n → Qubit), BlockPSD ρ → BlockPSD (fun a b => Φ (ρ a b))

theorem blockPSD_one (ρ : Qubit) :
    BlockPSD (fun _ _ : Fin 1 => ρ) ↔ PSD ρ := by
  constructor
  · rintro ⟨hs,hq⟩
    refine ⟨hs 0 0, fun a b => ?_⟩
    have h := hq (fun _ i => if i then b else a)
    simp only [Fin.sum_univ_one,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at h
    convert h using 2
    ring
  · rintro ⟨hs,hq⟩
    refine ⟨fun _ _ => hs, fun z => ?_⟩
    simp only [Fin.sum_univ_one,Fintype.sum_bool]
    convert hq (z 0 false) (z 0 true) using 2
    ring

theorem CompletelyPositive.positive {Φ : Qubit →ₗ[ℂ] Qubit} (h : CompletelyPositive Φ)
    (ρ : Qubit) (hρ : PSD ρ) : PSD (Φ ρ) :=
  (blockPSD_one _).mp (h 1 _ ((blockPSD_one _).mpr hρ))

variable {ι : Type*} [Fintype ι]

private theorem blockPSD_sum {κ : Type*} [Fintype κ] (u : κ → ι → ι → Qubit)
    (hu : ∀ p, BlockPSD (u p)) :
    BlockPSD (fun a b i j => ∑ p, u p a b i j) := by
  constructor
  · intro a b i j
    rw [map_sum]
    exact Finset.sum_congr rfl (fun p _ => (hu p).1 a b i j)
  · intro z
    have he : (∑ a, ∑ b, ∑ i, ∑ j, conj (z a i) * (∑ p, u p a b i j) * z b j) =
        ∑ p, ∑ a, ∑ b, ∑ i, ∑ j, conj (z a i) * u p a b i j * z b j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [he, Complex.re_sum]
    exact Finset.sum_nonneg fun p _ => (hu p).2 z

private def krausTerm (M σ : Qubit) : Qubit :=
  fun i j => ∑ k, ∑ l, σ k l * (conj (M j l) * M i k)

private theorem blockPSD_kraus (M : Qubit) {ρ : ι → ι → Qubit} (h : BlockPSD ρ) :
    BlockPSD (fun a b => krausTerm M (ρ a b)) := by
  constructor
  · intro a b i j
    simp only [krausTerm,map_sum,map_mul,starRingEnd_self_apply,h.1]
    rw [Finset.sum_comm]
    simp only [mul_comm (M j _)]
  · intro z
    let w := fun a k => ∑ i, conj (M i k) * z a i
    have he (a b : ι) :
        (∑ i, ∑ j, conj (z a i) * krausTerm M (ρ a b) i j * z b j) =
        ∑ k, ∑ l, conj (w a k) * ρ a b k l * w b l := by
      simp only [krausTerm,w,Fintype.sum_bool,map_add,map_mul,starRingEnd_self_apply]
      ring
    simp only [he]
    exact h.2 w

def CPTP (Φ : Qubit →ₗ[ℂ] Qubit) : Prop :=
  CompletelyPositive Φ ∧ ∀ ρ, tr (Φ ρ) = tr ρ

namespace ParticleData.Probe

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {B : ℝ} {D : ParticleData H B} (R : Probe D F) (W : H ≃ₗᵢ[ℂ] H)

/-- Only the span of the four environmental components is needed for Parseval. -/
theorem channel_blockPSD {ρ : ι → ι → Qubit} (h : BlockPSD ρ) :
    BlockPSD (fun a b => R.channel W (ρ a b)) := by
  let v := fun p : Bool × Bool => R.outputComponent W p.1 p.2
  let S := Submodule.span ℂ (Set.range v)
  letI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let u (i k : Bool) : S := ⟨v (i,k),Submodule.subset_span (Set.mem_range_self (i,k))⟩
  let e := stdOrthonormalBasis ℂ S
  let M : Fin (Module.finrank ℂ S) → Qubit := fun p i k => ⟪e p, u i k⟫
  have hs (j l i k : Bool) :
      ⟪R.outputComponent W j l, R.outputComponent W i k⟫ =
        ∑ p, conj (M p j l) * M p i k := by
    simp only [M,inner_conj_symm,e.sum_inner_mul_inner]
    rfl
  have he : (fun a b => R.channel W (ρ a b)) =
      fun a b i j => ∑ p, krausTerm (M p) (ρ a b) i j := by
    funext a b i j
    simp only [channel,hs,Finset.mul_sum,krausTerm]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [he]
  exact blockPSD_sum (fun p a b => krausTerm (M p) (ρ a b)) (fun p => blockPSD_kraus (M p) h)

theorem channel_cp : CompletelyPositive (R.channel W) :=
  fun _ _ h => R.channel_blockPSD W h

#print axioms channel_cp
#print axioms CompletelyPositive.positive
end ParticleData.Probe
end
end Detector

open scoped ComplexInnerProductSpace
namespace Detector.ParticleData.Probe

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {B : ℝ} {D : ParticleData H B} (R : Probe D F)

theorem split_inner (x y : H) :
    ⟪R.L x, R.L y⟫ + ⟪R.J x, R.J y⟫ = ⟪x, y⟫ := by
  have h (z : H) : (‖z‖ : ℂ)^2 = (‖R.L z‖ : ℂ)^2 + (‖R.J z‖ : ℂ)^2 := by
    exact_mod_cast (R.split z).symm
  have h' (z : H) : (RCLike.ofReal ‖z‖ : ℂ)^2 =
      (RCLike.ofReal ‖R.L z‖ : ℂ)^2 + (RCLike.ofReal ‖R.J z‖ : ℂ)^2 := h z
  simp only [inner_eq_sum_norm_sq_div_four, ← map_smul, ← map_add, ← map_sub, h']
  ring

theorem channel_tp (W : H ≃ₗᵢ[ℂ] H) (ρ : Qubit) : tr (R.channel W ρ) = tr ρ := by
  have he : ⟪R.e, R.g⟫ = 0 := by rw [← R.split_inner, R.ev, R.gv]; simp
  have hg : ⟪R.g, R.e⟫ = 0 := by rw [← R.split_inner, R.ev, R.gv]; simp
  simp only [tr, channel, LinearMap.coe_mk, AddHom.coe_mk, outputComponent, Bool.false_eq_true,
    if_false,if_true, ← Finset.sum_add_distrib, ← mul_add, R.split_inner, W.inner_map_map]
  simp [Fintype.sum_bool,he,hg,inner_self_eq_norm_sq_to_K,R.en,R.gn,add_comm]

#print axioms channel_tp

theorem channel_cptp (W : H ≃ₗᵢ[ℂ] H) : CPTP (R.channel W) :=
  ⟨R.channel_cp W, R.channel_tp W⟩

theorem no_cptp_recovery {W : H ≃ₗᵢ[ℂ] H} {c A response : ℝ} (he : R.Endpoint W c A response) :
    ¬ ∃ M : Qubit →ₗ[ℂ] Qubit, CPTP M ∧ Function.LeftInverse M (R.channel W) := by
  rintro ⟨M,hm,hi⟩
  exact R.no_positive_left_inverse he M hm.1.positive hm.2 hi

#print axioms channel_cptp
#print axioms no_cptp_recovery
end Detector.ParticleData.Probe
