import ControlledFlow

/-! Countably many orthogonal program labels with a single autonomous
unitary group. Strong continuity is obtained by a uniform finite-tail
estimate, with no uniform bound on the infinitesimal generators. -/
set_option maxHeartbeats 1200000
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Autonomy.CountableFlow

abbrev Register (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℕ => H) 2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def insert (n : ℕ) : H →ₗᵢ[ℂ] Register H where
  toFun := fun x => lp.single 2 n x
  map_add' x y := by
    apply lp.ext
    funext k
    by_cases h : k = n
    · subst k
      simp
    · simp [lp.single_apply_ne _ _ _ h]
  map_smul' z x := by
    apply lp.ext
    funext k
    by_cases h : k = n
    · subst k
      simp
    · simp [lp.single_apply_ne _ _ _ h]
  norm_map' x := lp.norm_single (p := 2) (E := fun _ : ℕ => H) (by norm_num) n x

theorem insert_apply (n : ℕ) (x : H) : insert n x n = x :=
  lp.single_apply_self _ _ _

theorem insert_other {n m : ℕ} (h : n ≠ m) (x : H) : insert m x n = 0 :=
  lp.single_apply_ne _ _ _ h

theorem insert_orthogonal {n m : ℕ} (h : n ≠ m) (x y : H) :
    ⟪insert n x,insert m y⟫ = 0 := by
  change ⟪(lp.single 2 n x : Register H),insert m y⟫ = 0
  rw [lp.inner_single_left,insert_other h,inner_zero_right]

private theorem fiber_sum (A : ℕ → H ≃ₗᵢ[ℂ] H) (x : Register H) (s : Finset ℕ) :
    ∑ n ∈ s, ‖A n (x n)‖ ^ (2 : ENNReal).toReal ≤ ‖x‖ ^ (2 : ENNReal).toReal := by
  simp only [LinearIsometryEquiv.norm_map]
  exact lp.sum_rpow_le_norm_rpow (by norm_num) x s

def action (A : ℕ → H ≃ₗᵢ[ℂ] H) (x : Register H) : Register H :=
  ⟨fun n => A n (x n),memℓp_gen' (fiber_sum A x)⟩

theorem action_apply (A : ℕ → H ≃ₗᵢ[ℂ] H) (x : Register H) (n : ℕ) :
    action A x n = A n (x n) := rfl

theorem action_left (A : ℕ → H ≃ₗᵢ[ℂ] H) (x : Register H) :
    action (fun n => (A n).symm) (action A x) = x := by
  apply lp.ext
  funext n
  exact (A n).symm_apply_apply _

theorem action_norm (A : ℕ → H ≃ₗᵢ[ℂ] H) (x : Register H) :
    ‖action A x‖ = ‖x‖ := by
  refine le_antisymm (lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (fiber_sum A x)) ?_
  have h : ‖action (fun n => (A n).symm) (action A x)‖ ≤ ‖action A x‖ :=
    lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (fiber_sum _ _)
  rwa [action_left] at h

def unitary (A : ℕ → H ≃ₗᵢ[ℂ] H) : Register H ≃ₗᵢ[ℂ] Register H where
  toFun := action A
  invFun := action (fun n => (A n).symm)
  left_inv := action_left A
  right_inv x := by
    apply lp.ext
    funext n
    exact (A n).apply_symm_apply _
  map_add' x y := by
    apply lp.ext
    funext n
    exact map_add (A n) (x n) (y n)
  map_smul' z x := by
    apply lp.ext
    funext n
    exact map_smul (A n) z (x n)
  norm_map' := action_norm A

theorem unitary_apply (A : ℕ → H ≃ₗᵢ[ℂ] H) (x : Register H) (n : ℕ) :
    unitary A x n = A n (x n) := rfl

theorem unitary_insert (A : ℕ → H ≃ₗᵢ[ℂ] H) (n : ℕ) (x : H) :
    unitary A (insert n x) = insert n (A n x) := by
  apply lp.ext
  funext k
  rw [unitary_apply]
  by_cases h : k = n
  · subst k
    rw [insert_apply,insert_apply]
  · rw [insert_other h,insert_other h,map_zero]

variable (A : ℕ → Flow H)

def evolve (t : ℝ) := unitary (fun n => (A n).U t)

theorem uniform_approx (x : Register H) :
    TendstoUniformly (fun s : Finset ℕ => fun t => ∑ n ∈ s, evolve A t (insert n (x n)))
      (fun t => evolve A t x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  have hs := Metric.tendsto_nhds.mp (lp.hasSum_single (by norm_num) x) ε he
  filter_upwards [hs] with s h
  intro t
  rw [← map_sum,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]
  exact h

theorem continuous_evolution (x : Register H) : Continuous (fun t => evolve A t x) := by
  apply (uniform_approx A x).continuous
  apply Eventually.of_forall
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    apply Continuous.add _ ih
    simp only [evolve,unitary_insert]
    exact (insert n).continuous.comp ((A n).cont (x n))

def bank : Flow (Register H) where
  U := evolve A
  zero x := by
    apply lp.ext
    funext n
    exact (A n).zero (x n)
  add t s x := by
    apply lp.ext
    funext n
    exact (A n).add t s (x n)
  cont := continuous_evolution A

theorem bank_apply (t : ℝ) (x : Register H) (n : ℕ) :
    (bank A).U t x n = (A n).U t (x n) := rfl

theorem bank_insert (t : ℝ) (n : ℕ) (x : H) :
    (bank A).U t (insert n x) = insert n ((A n).U t x) :=
  unitary_insert _ n x

theorem returns_insert (T : ℝ) (n : ℕ) (x : H) :
    Returns (bank A) T (insert n x) ↔ Returns (A n) T x := by
  unfold Returns
  simp only [bank_insert,← map_smul, (insert n).injective.eq_iff]

theorem returns_iff (T : ℝ) (x : Register H) :
    Returns (bank A) T x ↔ ∃ z : ℂ, ∀ n, (A n).U T (x n) = z • x n := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,fun n => congrArg (fun y : Register H => y n) hz⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    apply lp.ext
    exact funext hz

#print axioms returns_iff
#print axioms insert_apply
#print axioms insert_orthogonal
#print axioms action_norm
#print axioms uniform_approx
#print axioms continuous_evolution
#print axioms bank_apply
#print axioms bank_insert
#print axioms returns_insert
end Detector.Autonomy.CountableFlow
