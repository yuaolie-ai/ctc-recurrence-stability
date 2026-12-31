import AllTimeDyson

/-! Schrödinger evolution in the original energy convention. The relative
Hamiltonian measures energy from the excited vacuum, so restoring the
physical phase adds half the detector gap to its generator. -/
open Filter Topology
noncomputable section
namespace Detector.Boson.Graph
open Smear FieldCuts

variable (T : ℝ) (q : ℕ) (W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F)

private theorem phase_unit (t E : ℝ) : ‖Return.phase t E‖ = 1 := by
  simp [Return.phase,Complex.norm_exp]

private theorem phase_nonzero (t E : ℝ) : Return.phase t E ≠ 0 :=
  Complex.exp_ne_zero _

private theorem phase_plus (t s E : ℝ) :
    Return.phase (t+s) E = Return.phase t E * Return.phase s E := by
  simp only [Return.phase,neg_add,add_mul,Complex.ofReal_add,Complex.exp_add]

def fullFlow (t : ℝ) : Joint F ≃ₗᵢ[ℂ] Joint F where
  toFun x := Return.phase t (Real.pi*q/T) • flow T q W t x
  invFun x := (flow T q W t).symm ((Return.phase t (Real.pi*q/T))⁻¹ • x)
  left_inv x := by dsimp only; rw [inv_smul_smul₀ (phase_nonzero _ _),LinearIsometryEquiv.symm_apply_apply]
  right_inv x := by dsimp only; rw [LinearIsometryEquiv.apply_symm_apply,smul_inv_smul₀ (phase_nonzero _ _)]
  map_add' x y := by rw [map_add,smul_add]
  map_smul' z x := by rw [map_smul,smul_comm]; rfl
  norm_map' x := by
    change ‖Return.phase t (Real.pi*q/T) • flow T q W t x‖ = ‖x‖
    rw [norm_smul,phase_unit,one_mul,LinearIsometryEquiv.norm_map]

theorem fullFlow_mul (t : ℝ) (x : Joint F) :
    fullFlow T q W t x = Return.phase t (Real.pi*q/T) • flow T q W t x := rfl

theorem fullFlow_apply (t : ℝ) (x : Joint F) :
    fullFlow T q W t x = freeJoint T q t (W t x) := by
  rw [fullFlow_mul,flow_apply]
  apply PiLp.ext
  intro i
  cases i <;> simp only [PiLp.smul_apply,turn,trial_apply,rot,ContinuousLinearMap.smul_apply,
    rotPhase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,Bool.false_eq_true,
    ↓reduceIte,neg_neg,smul_smul,freeJoint,fst,snd,mul_one]
  · congr 1
    rw [Return.phase,harmonic,← Complex.exp_add]
    congr 1
    push_cast
    ring
  · congr 1
    rw [Return.phase]
    congr 1
    push_cast
    ring

theorem fullFlow_period (hT : 0 < T) (x : Joint F) :
    fullFlow T q W T x = (-1:ℂ)^q • W T x := by
  rw [fullFlow_apply,freeJoint_closes hT]

theorem fullFlow_zero (d : Profile) (q : ℕ) (c : ℝ)
    {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hW : ∀ t, (d.field.particle c q).IsEvolution t (W t)) (x : Joint F) :
    fullFlow d.T q W 0 x = x := by
  rw [fullFlow_mul,flow_zero d q c hW]
  simp [Return.phase]

theorem fullFlow_add (d : Profile) (q : ℕ) (c : ℝ)
    {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hW : ∀ t, (d.field.particle c q).IsEvolution t (W t)) (t s : ℝ) (x : Joint F) :
    fullFlow d.T q W (t+s) x = fullFlow d.T q W t (fullFlow d.T q W s x) := by
  rw [fullFlow_mul,fullFlow_mul,fullFlow_mul,flow_add d q c hW,map_smul,smul_smul,phase_plus]

private theorem phase_deriv (E : ℝ) :
    HasDerivAt (fun t => Return.phase t E) ((-Complex.I) * E) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).neg.mul_const E).ofReal_comp).mul_const Complex.I).cexp
  simpa [Return.phase,mul_comm] using h

private theorem restore_energy {f : ℝ → Joint F} {x y : Joint F}
    (hz : f 0 = x) (h : HasDerivAt f ((-Complex.I) • y) 0) (E : ℝ) :
    HasDerivAt (fun t => Return.phase t E • f t)
      ((-Complex.I) • (y + (E:ℂ) • x)) 0 := by
  have he : Return.phase 0 E = 1 := by simp [Return.phase]
  simpa only [hz,he,one_mul,smul_add,smul_smul,add_comm] using (phase_deriv E).smul h

theorem fullFlow_deriv {x y : Joint F} (hz : flow T q W 0 x = x)
    (h : HasDerivAt (fun t => flow T q W t x) ((-Complex.I) • y) 0) :
    HasDerivAt (fun t => fullFlow T q W t x)
      ((-Complex.I) • (y + ((Real.pi*q/T : ℝ):ℂ) • x)) 0 :=
  restore_energy hz h _

theorem flow_deriv_of_full {x y : Joint F} (hz : fullFlow T q W 0 x = x)
    (h : HasDerivAt (fun t => fullFlow T q W t x) ((-Complex.I) • y) 0) :
    HasDerivAt (fun t => flow T q W t x)
      ((-Complex.I) • (y - ((Real.pi*q/T : ℝ):ℂ) • x)) 0 := by
  let E := Real.pi*q/T
  have hi (t : ℝ) : Return.phase t (-E) • fullFlow T q W t x = flow T q W t x := by
    have he : Return.phase t (-E) = (Return.phase t E)⁻¹ := by
      rw [Return.phase,Return.phase,mul_neg,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    rw [he,fullFlow_mul,inv_smul_smul₀ (phase_nonzero _ _)]
  have hh := restore_energy hz h (-E)
  simpa only [hi,Complex.ofReal_neg,neg_smul,← sub_eq_add_neg] using hh

theorem fullFlow_continuous (x : Joint F) (h : Continuous (fun t => flow T q W t x)) :
    Continuous (fun t => fullFlow T q W t x) := by
  have hp : Continuous (fun t => Return.phase t (Real.pi*q/T)) := by
    unfold Return.phase
    fun_prop
  exact hp.smul h

#print axioms fullFlow_continuous
#print axioms fullFlow_mul
#print axioms fullFlow_apply
#print axioms fullFlow_period
#print axioms fullFlow_zero
#print axioms fullFlow_add
#print axioms fullFlow_deriv
#print axioms flow_deriv_of_full
end Detector.Boson.Graph
end
