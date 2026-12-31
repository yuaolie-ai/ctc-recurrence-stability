import ScalarCriterion

/-! Exact deterministic programming. The product embedding is specified
by its inner products, sufficient without choosing a tensor basis.
The processor is the same joint unitary for all programs. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Programming

variable {C H K : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure Processor (C H K : Type*)
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  J : C → H → K
  product : ∀ p q x y, ⟪J p x,J q y⟫ = ⟪p,q⟫ * ⟪x,y⟫
  W : K ≃ₗᵢ[ℂ] K

def SameGate (U V : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, U x = z • V x

namespace Processor
variable (P : Processor C H K)

/-- Exact programming on every data vector. Even the output program
is initially allowed to depend on that vector. -/
def Exact (p : C) (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ‖p‖ = 1 ∧ ∀ x : H, ∃ q : C, ‖q‖ = 1 ∧ P.W (P.J p x) = P.J q (U x)

theorem zero_data (p : C) : P.J p 0 = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp [P.product]

variable {p q : C} {U V : H ≃ₗᵢ[ℂ] H}

/-- A pure unitary data operation leaves no input-dependent output
program. Orthogonal inputs are compared through their superposition. -/
theorem fixed_output [Nontrivial H] (hp : P.Exact p U) :
    ∃ r : C, ‖r‖ = 1 ∧ ∀ x, P.W (P.J p x) = P.J r (U x) := by
  choose f hf he using hp.2
  have coincide (x y : H) (hne : ⟪x,y⟫ ≠ 0) : f x = f y := by
    have h := P.W.inner_map_map (P.J p x) (P.J p y)
    rw [he,he,P.product,P.product,U.inner_map_map] at h
    have e : ⟪f x,f y⟫ = 1 := by
      rw [mul_right_cancel₀ hne h,inner_self_eq_norm_sq_to_K,hp.1]
      simp
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have e' : ⟪f y,f x⟫ = 1 := by rw [← inner_conj_symm,e,map_one]
    rw [inner_sub_left,inner_sub_right,inner_sub_right,e,e',
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hf,hf]
    simp
  obtain ⟨y,hy⟩ := exists_ne (0:H)
  refine ⟨f y,hf y,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx,P.zero_data]
  have eq : f x = f y := by
    by_cases h : ⟪x,y⟫ = 0
    · have a : ⟪x,x+y⟫ ≠ 0 := by rw [inner_add_right,h,add_zero]; exact inner_self_ne_zero.mpr hx
      have b : ⟪x+y,y⟫ ≠ 0 := by rw [inner_add_left,h,zero_add]; exact inner_self_ne_zero.mpr hy
      exact (coincide _ _ a).trans (coincide _ _ b)
    · exact coincide _ _ h
  rw [he,eq]

variable [Nontrivial H]

/-- Nielsen-Chuang inner-product argument. -/
theorem nonorthogonal (hp : P.Exact p U) (hq : P.Exact q V) (hn : ⟪p,q⟫ ≠ 0) :
    SameGate U V := by
  obtain ⟨r,_,hr⟩ := P.fixed_output hp
  obtain ⟨s,_,hs⟩ := P.fixed_output hq
  let z := ⟪r,s⟫ / ⟪p,q⟫
  have e (y : H) : U y = z • V y := by
    apply ext_inner_left ℂ
    intro v
    obtain ⟨x,rfl⟩ := U.surjective v
    have h := P.W.inner_map_map (P.J p x) (P.J q y)
    rw [hr,hs,P.product,P.product] at h
    rw [U.inner_map_map,inner_smul_right]
    unfold z
    rw [div_mul_eq_mul_div,h,mul_div_cancel_left₀ _ hn]
  obtain ⟨y,hy⟩ := exists_ne (0:H)
  have h := congrArg norm (e y)
  rw [norm_smul,U.norm_map,V.norm_map] at h
  refine ⟨z,?_,e⟩
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hy)
  rw [one_mul]
  exact h.symm

theorem orthogonal (hp : P.Exact p U) (hq : P.Exact q V) (h : ¬ SameGate U V) :
    ⟪p,q⟫ = 0 := by
  by_contra hn
  exact h (P.nonorthogonal hp hq hn)

/-- Arbitrarily close but projectively different exact gates still
require maximally separated pure program rays, for every phase choice. -/
theorem change_cost (hp : P.Exact p U) (hq : P.Exact q V)
    (h : ¬ SameGate U V) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p - z • q‖ = Real.sqrt 2 := by
  have he : ‖p - z • q‖^2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,P.orthogonal hp hq h,
      mul_zero,norm_smul,hp.1,hq.1,hz]
    norm_num
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

theorem locally_constant {A : Type*} [TopologicalSpace A] {a : A}
    {p : A → C} {U : A → H ≃ₗᵢ[ℂ] H}
    (hc : ContinuousAt p a) (h : P.Exact (p a) (U a)) :
    ∀ᶠ t in 𝓝 a, P.Exact (p t) (U t) → SameGate (U a) (U t) := by
  have ne : ⟪p a,p a⟫ ≠ 0 := by simp [inner_self_eq_norm_sq_to_K,h.1]
  have hh : ContinuousAt (fun t => ⟪p a,p t⟫) a := continuousAt_const.inner hc
  filter_upwards [hh.eventually_ne ne] with t ht
  exact fun h' => P.nonorthogonal h h' ht

variable {ι : Type*} {p' : ι → C} {U' : ι → H ≃ₗᵢ[ℂ] H}

theorem programs_orthonormal (hr : ∀ i, P.Exact (p' i) (U' i))
    (hd : Pairwise (fun i j => ¬ SameGate (U' i) (U' j))) : Orthonormal ℂ p' :=
  ⟨fun i => (hr i).1,fun i j h => P.orthogonal (hr i) (hr j) (hd h)⟩

theorem gate_count [FiniteDimensional ℂ C] [Fintype ι]
    (hr : ∀ i, P.Exact (p' i) (U' i))
    (hd : Pairwise (fun i j => ¬ SameGate (U' i) (U' j))) :
    Fintype.card ι ≤ Module.finrank ℂ C :=
  (P.programs_orthonormal hr hd).linearIndependent.fintype_card_le_finrank

theorem finite_gates [FiniteDimensional ℂ C]
    (hr : ∀ i, P.Exact (p' i) (U' i))
    (hd : Pairwise (fun i j => ¬ SameGate (U' i) (U' j))) : Finite ι :=
  (P.programs_orthonormal hr hd).linearIndependent.finite

/-- If the entire programmed input returns as a ray for every data
preparation then the programmed data gate at that same instant is scalar. -/
theorem return_forces_scalar (hp : P.Exact p U)
    (h : ∀ x, ‖x‖ = 1 → ∃ z : ℂ, P.W (P.J p x) = z • P.J p x) :
    SameGate U (LinearIsometryEquiv.refl ℂ H) := by
  have hs : ∃ z : ℂ, ∀ x, U x = z • x := by
    by_contra hn
    obtain ⟨a,b,ha,_,ho,hb⟩ :=
      (General.nonscalar_iff U.toContinuousLinearEquiv.toContinuousLinearMap).mp hn
    obtain ⟨r,hr,he⟩ := hp.2 a
    obtain ⟨z,hz⟩ := h a ha
    have hh := congrArg (fun v => ⟪P.J r b,v⟫) (he.symm.trans hz)
    dsimp only at hh
    rw [P.product,inner_smul_right,P.product,inner_self_eq_norm_sq_to_K,hr,ho] at hh
    exact hb (by simpa using hh)
  obtain ⟨z,hz⟩ := hs
  obtain ⟨x,hx⟩ := exists_ne (0:H)
  have he := congrArg norm (hz x)
  rw [norm_smul,U.norm_map] at he
  refine ⟨z,?_,hz⟩
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
  rw [one_mul]
  exact he.symm

#print axioms fixed_output
#print axioms nonorthogonal
#print axioms orthogonal
#print axioms change_cost
#print axioms locally_constant
#print axioms gate_count
#print axioms finite_gates
#print axioms return_forces_scalar
end Processor
end Detector.Programming
