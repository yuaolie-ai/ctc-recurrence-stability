import FockBackground

/-! The untruncated Hamiltonian on the two resonant vectors. The graph
chart is the identity on the resonant energy subspace. Convergence of the
cutoffs there gives the exact matrix element of the physical interaction. -/
open Filter Topology
open scoped ComplexInnerProductSpace Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000
noncomputable section
namespace Detector.Instability.FockBackground
open Boson Boson.Graph FieldCuts

theorem shell_excited (q : ℕ) : shellP q excited = excited := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext a
  rw [shellP_apply]
  cases i
  · simp [excited]
  · rw [excited,snd,Boson.vacuum]
    by_cases h : a = 0
    · subst a
      simp [detune,energy]
    · simp [ket_other h]

theorem shell_ground (q : ℕ) (hq : 0 < q) : shellP q (ground q) = ground q := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext a
  rw [shellP_apply]
  cases i
  · rw [ground,fst,mono]
    by_cases h : a = Finsupp.single (radialIndex (q-1)) 1
    · subst a
      simp [detune,shell_energy q hq]
    · simp [ket_other h]
  · simp [ground]

/-- The scalar matrix element passes to the graph limit. No uniform
lower bound on a cutoff-dependent interval of couplings is needed. -/
theorem field_mode (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q) :
    ⟪ground q,fieldOnGraph d q excited⟫ = d.amp q := by
  have hc := convergence d q excited
  rw [Jp q (shell_excited q)] at hc
  have h : Tendsto (fun m => ⟪ground q,Vcut d q m excited⟫) atTop
      (𝓝 ⟪ground q,fieldOnGraph d q excited⟫) :=
    ((innerSL ℂ (ground q)).continuous.tendsto _).comp hc
  apply tendsto_nhds_unique h
  apply (tendsto_const_nhds (x := d.amp q)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact (cutoff_mode d q m ht hq hm).symm

/-- On the full resonant eigenspace the graph coordinates equal the vector
itself, and the physical free energy is half the detector gap. -/
theorem on_shell (d : Profile) (q : ℕ) (c : ℝ) (x : Joint F) (hx : shellP q x = x) :
    hamiltonian d q c x (((Real.pi * q / d.T : ℝ) : ℂ) • x + c • fieldOnGraph d q x) := by
  refine ⟨x,Jp q hx,?_⟩
  rw [fullAction,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    action_apply,hx,sub_self,smul_zero,zero_add,Jp q hx,offset,Complex.coe_smul,add_comm]

theorem common_energy (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q) :
    ∃ E : ℝ, ∃ u v : Joint F, ⟪ground q,u⟫ = d.amp q ∧ ∀ c : ℝ,
      hamiltonian d q c excited ((E:ℂ) • excited + c • u) ∧
      hamiltonian d q c (ground q) ((E:ℂ) • ground q + c • v) :=
  ⟨Real.pi * q / d.T,fieldOnGraph d q excited,fieldOnGraph d q (ground q),
    field_mode d q ht hq,fun c =>
      ⟨on_shell d q c excited (shell_excited q),on_shell d q c (ground q) (shell_ground q hq)⟩⟩

#print axioms shell_excited
#print axioms shell_ground
#print axioms field_mode
#print axioms on_shell
#print axioms common_energy
end Detector.Instability.FockBackground
