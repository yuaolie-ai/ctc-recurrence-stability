import SegalExpProductLabels
import SourceGraph

/-! Algebraic cyclicity of the vacuum under infinitesimal displacements
in single-mode directions. Only the phases 1 and i enter the proof. -/
noncomputable section
open scoped Classical ComplexInnerProductSpace ComplexConjugate
namespace Detector.Boson.Weyl
open ContinuousLinearMap (adjoint)
set_option maxHeartbeats 1000000

theorem annihilator_mode (m : ℕ) (i : Shell.Labels) :
    annihilator m (lp.single 2 i 1 : Coeff Shell.Labels) = lower m i := by
  classical
  apply (ann_sum m (lp.single 2 i 1 : Coeff Shell.Labels)).unique
  apply (hasSum_ite_eq i (lower m i)).congr_fun
  intro j
  by_cases hj : j = i
  · subst j
    simp only [ite_true,lp.single_apply_self,map_one,one_smul]
  simp [hj,Ne.symm hj,lp.single_apply_ne _ _ _ hj]

theorem raise_occupation (i : Shell.Labels) (a : Occ Shell.Labels) :
    adjoint (lower (number a + 1) i) (ket a) =
        (Real.sqrt ((a i:ℝ)+1):ℂ) • ket (a + Finsupp.single i 1) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,ket_inner,lower_apply,
    if_pos (Nat.lt_succ_self _),inner_smul_left,Complex.conj_ofReal,ket_inner]

theorem create_in_submodule (L : Submodule ℂ F) {m : ℕ} {x : F} (hx : P m x = x)
    (u : Coeff Shell.Labels) (h : ∀ z : ℂ, gen (Complex.I • (z • u)) x ∈ L) :
    adjoint (annihilator (m+1) u) x ∈ L := by
  have h₁ := h 1
  have h₂ := h Complex.I
  rw [creation_minus_annihilation u hx,map_one,one_smul,one_smul] at h₁
  rw [creation_minus_annihilation u hx,Complex.conj_I,neg_smul,sub_neg_eq_add,
    ← smul_add] at h₂
  have h₃ := L.add_mem h₁ (L.smul_mem Complex.I⁻¹ h₂)
  rw [inv_smul_smul₀ Complex.I_ne_zero] at h₃
  rw [show ∀ y z : F, y-z+(y+z) = (2:ℂ) • y from
    fun y z => by rw [two_smul]; abel] at h₃
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using L.smul_mem (2:ℂ)⁻¹ h₃

theorem cyclic_kets (L : Submodule ℂ F) (hv : (ket 0 : F) ∈ L)
    (h : ∀ (a : Occ Shell.Labels) (i : Shell.Labels) (z : ℂ),
      ket a ∈ L → gen (Complex.I • (z • (lp.single 2 i (1:ℂ) : Coeff Shell.Labels))) (ket a) ∈ L)
    (a : Occ Shell.Labels) : ket a ∈ L := by
  classical
  have step (b : Occ Shell.Labels) (hb : ket b ∈ L) (i : Shell.Labels) :
      ket (b + Finsupp.single i 1) ∈ L := by
    have hp : P (number b) (ket b) = ket b := by
      apply p_fix.mpr
      intro c hc
      exact ket_other (fun he => (ne_of_lt hc) (congrArg number he.symm))
    have hm := create_in_submodule L hp (lp.single 2 i 1 : Coeff Shell.Labels)
      (fun z => h b i z hb)
    rw [annihilator_mode,raise_occupation] at hm
    have hn : (Real.sqrt ((b i:ℝ)+1):ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      positivity
    simpa only [inv_smul_smul₀ hn] using L.smul_mem (Real.sqrt ((b i:ℝ)+1):ℂ)⁻¹ hm
  induction a using WellFounded.induction (measure number).wf with
  | h a ih =>
    by_cases ha : a = 0
    · rwa [ha]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      exact not_forall.mp (fun hz : ∀ i, a i = 0 => ha (Finsupp.ext hz))
    have hl : number (a - Finsupp.single i 1) < number a := by
      have := number_sub_single a i hi
      omega
    simpa only [sub_single_add_back a i hi] using
      step _ (ih (a - Finsupp.single i 1) hl) i

#print axioms annihilator_mode
#print axioms raise_occupation
#print axioms create_in_submodule
#print axioms cyclic_kets
end Detector.Boson.Weyl
