import TwoLimits

/-! Free energy arithmetic and a bounded coordinate chart for the domain
of the shifted two-level plus bosonic free Hamiltonian. The energy unit is
2π/T; resonant vectors have detuning zero. -/
noncomputable section
open scoped ComplexInnerProductSpace ComplexConjugate Classical
namespace Detector.Boson.Graph

def detune (q : ℕ) (i : Bool) (a : Occ Shell.Labels) : ℤ :=
  (energy a : ℤ) - if i then 0 else (q:ℤ)

theorem number_le_energy (a : Occ Shell.Labels) : number a ≤ energy a := by
  unfold number energy Finsupp.sum
  apply Finset.sum_le_sum
  intro i _
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem inv_int_le (n : ℤ) : ‖(n : ℂ)⁻¹‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [norm_inv, Complex.norm_intCast]
  have hi : (1:ℤ) ≤ |n| := by have h : 0 < |n| := abs_pos.mpr hn; omega
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hi)

/-- Joint diagonal bounded multiplier. -/
def diagonal (f : Bool → Occ Shell.Labels → ℂ) (hf : ∀ i a, ‖f i a‖ ≤ 1) :
    Joint F →L[ℂ] Joint F :=
  FieldCuts.block ((mulOp (f false) (hf false)).comp (FieldCuts.read false))
    ((mulOp (f true) (hf true)).comp (FieldCuts.read true))

theorem diagonal_apply (f : Bool → Occ Shell.Labels → ℂ) (hf : ∀ i a, ‖f i a‖ ≤ 1)
    (x : Joint F) (i : Bool) (a : Occ Shell.Labels) :
    diagonal f hf x i a = f i a * x i a := by cases i <;> rfl

def shellP (q : ℕ) : Joint F →L[ℂ] Joint F :=
  diagonal (fun i a => if detune q i a = 0 then 1 else 0)
    (by intro i a; dsimp only; split <;> simp)

def invD (q : ℕ) : Joint F →L[ℂ] Joint F :=
  diagonal (fun i a => (detune q i a : ℂ)⁻¹) (fun i a => inv_int_le (detune q i a))

def graphJ (q : ℕ) : Joint F →L[ℂ] Joint F := shellP q + invD q

theorem shellP_apply (q : ℕ) (x : Joint F) (i : Bool) (a : Occ Shell.Labels) :
    shellP q x i a = if detune q i a = 0 then x i a else 0 := by
  rw [shellP,diagonal_apply]
  split <;> simp

theorem invD_apply (q : ℕ) (x : Joint F) (i : Bool) (a : Occ Shell.Labels) :
    invD q x i a = (detune q i a : ℂ)⁻¹ * x i a := by rw [invD,diagonal_apply]

theorem graphJ_apply (q : ℕ) (x : Joint F) (i : Bool) (a : Occ Shell.Labels) :
    graphJ q x i a = if detune q i a = 0 then x i a else (detune q i a : ℂ)⁻¹ * x i a := by
  change shellP q x i a + invD q x i a = _
  rw [shellP_apply, invD_apply]
  split <;> simp_all

theorem shellP_core (d : Profile) (q : ℕ) (x : Joint F) :
    d.field.P₂ q (shellP q x) = shellP q x := by
  apply PiLp.ext
  intro i
  rw [FieldCuts.proj]
  change P q (shellP q x i) = shellP q x i
  apply p_fix.mpr
  intro a h
  rw [shellP_apply, if_neg]
  have h₁ := number_le_energy a
  unfold detune
  split <;> omega

theorem shellP_idem (q : ℕ) (x : Joint F) :
    shellP q (shellP q x) = shellP q x := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext a
  rw [shellP_apply,shellP_apply]
  split <;> rfl

theorem shellP_invD (q : ℕ) (x : Joint F) :
    shellP q (invD q x) = 0 := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext a
  change shellP q _ i a = 0
  rw [shellP_apply, invD_apply]
  split <;> simp_all

theorem invD_shellP (q : ℕ) (x : Joint F) :
    invD q (shellP q x) = 0 := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext a
  change invD q _ i a = 0
  rw [invD_apply,shellP_apply]
  split <;> simp_all

theorem shellP_symmetric (q : ℕ) (x y : Joint F) :
    ⟪x,shellP q y⟫ = ⟪shellP q x,y⟫ := by
  rw [FieldCuts.inner_split,FieldCuts.inner_split]
  congr 1 <;> rw [lp.inner_eq_tsum, lp.inner_eq_tsum] <;> apply tsum_congr <;>
    intro a <;> rw [shellP_apply,shellP_apply] <;> split <;> simp


theorem joint_domination {x y : Joint F} (h : ∀ i a, ‖x i a‖ ≤ ‖y i a‖) : ‖x‖ ≤ ‖y‖ := by
  have hi (i : Bool) : ‖x i‖ ≤ ‖y i‖ := by
    apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
    intro s
    refine le_trans (Finset.sum_le_sum ?_) (lp.sum_rpow_le_norm_rpow (by norm_num) (y i) s)
    intro a _
    exact Real.rpow_le_rpow (norm_nonneg _) (h i a) ENNReal.toReal_nonneg
  have hh := add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hi false) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hi true) 2)
  rw [← FieldCuts.norm_split, ← FieldCuts.norm_split] at hh
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem graph_decay (d : Profile) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ x : Joint F,
    ‖graphJ q x - d.field.P₂ m (graphJ q x)‖ ≤ C / ((m:ℝ)+1) * ‖x‖ := by
  refine ⟨q+1, by positivity, ?_⟩
  intro m x
  let c := ((q:ℝ)+1)/((m:ℝ)+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : ‖(c:ℂ) • x‖ = c * ‖x‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  change _ ≤ c * ‖x‖
  rw [← he]
  apply joint_domination
  intro i a
  rw [PiLp.sub_apply,FieldCuts.proj]
  change ‖graphJ q x i a - P m (graphJ q x i) a‖ ≤ ‖(c:ℂ) * x i a‖
  rw [p_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  by_cases hm : number a ≤ m
  · rw [if_pos hm,sub_self,norm_zero]
    exact mul_nonneg hc (norm_nonneg _)
  rw [if_neg hm, sub_zero, graphJ_apply]
  have he' := number_le_energy a
  have hd : (m:ℤ)+1 ≤ detune q i a + (q:ℤ) := by
    unfold detune
    split <;> omega
  by_cases hz : detune q i a = 0
  · rw [if_pos hz]
    apply le_mul_of_one_le_left (norm_nonneg _)
    unfold c
    apply (one_le_div (by positivity : (0:ℝ) < (m:ℝ)+1)).mpr
    have hmq : m ≤ q := by omega
    exact add_le_add_right (by exact_mod_cast hmq : (m:ℝ) ≤ q) _
  rw [if_neg hz, norm_mul, norm_inv, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hpos : (1:ℤ) ≤ |detune q i a| := by
    have hp := abs_pos.mpr hz
    omega
  have hk : (m:ℤ)+1 ≤ ((q:ℤ)+1) * |detune q i a| := by
    nlinarith [le_abs_self (detune q i a), Int.natCast_nonneg q]
  have hh : (1:ℝ) ≤ |(detune q i a : ℝ)| := by exact_mod_cast hpos
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by linarith : 0 < |(detune q i a : ℝ)|) (by positivity : (0:ℝ)<(m:ℝ)+1)).mpr
  rw [one_mul]
  exact_mod_cast hk


/-- Graph of the shifted, rescaled free Hamiltonian D. Requiring a square
summable output, not just a scalar function, specifies the maximal domain. -/
def Acts (q : ℕ) (u y : Joint F) : Prop :=
  ∀ i a, (detune q i a : ℂ) * u i a = y i a

theorem acts_graphJ (q : ℕ) (x : Joint F) : Acts q (graphJ q x) (x - shellP q x) := by
  intro i a
  change _ = x i a - shellP q x i a
  rw [graphJ_apply, shellP_apply]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [mul_inv_cancel_left₀ (by exact_mod_cast h : (detune q i a : ℂ) ≠ 0),sub_zero]

theorem Acts.unique {q : ℕ} {u y z : Joint F} (hy : Acts q u y) (hz : Acts q u z) :
    y = z := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext a
  exact (hy i a).symm.trans (hz i a)

theorem Acts.inverse {q : ℕ} {u y : Joint F} (h : Acts q u y) :
    graphJ q (shellP q u + y) = u := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext a
  rw [graphJ_apply]
  change (if detune q i a = 0 then shellP q u i a + y i a
    else (detune q i a : ℂ)⁻¹ * (shellP q u i a + y i a)) = u i a
  rw [shellP_apply,← h i a]
  split
  · rename_i hz
    simp [hz]
  · rename_i hz
    rw [zero_add,inv_mul_cancel_left₀ (by exact_mod_cast hz : (detune q i a : ℂ) ≠ 0)]

theorem graphJ_injective (q : ℕ) : Function.Injective (graphJ q) := by
  intro x y h
  have hy := acts_graphJ q y
  rw [← h] at hy
  have hh := (acts_graphJ q x).unique hy
  have he := congrArg (shellP q) h
  simp only [graphJ,ContinuousLinearMap.add_apply,map_add,shellP_idem,shellP_invD,add_zero] at he
  rw [he] at hh
  exact sub_left_inj.mp hh

theorem acts_iff (q : ℕ) (u y : Joint F) :
    Acts q u y ↔ ∃! x, graphJ q x = u ∧ x - shellP q x = y := by
  constructor
  · intro h
    let x := shellP q u + y
    have hx : graphJ q x = u := h.inverse
    have he := acts_graphJ q x
    rw [hx] at he
    exact ⟨x, ⟨hx,he.unique h⟩, fun _ hv => graphJ_injective q (hv.1.trans hx.symm)⟩
  · rintro ⟨x,⟨rfl,rfl⟩,_⟩
    exact acts_graphJ q x

theorem Acts.symmetric {q : ℕ} {u y v z : Joint F} (hy : Acts q u y) (hz : Acts q v z) :
    ⟪u,z⟫ = ⟪y,v⟫ := by
  have h (i : Bool) : ⟪u i,z i⟫ = ⟪y i,v i⟫ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro a
    rw [← hy i a,← hz i a]
    change ⟪u i a, (detune q i a : ℂ) • v i a⟫ =
      ⟪(detune q i a : ℂ) • u i a, v i a⟫
    rw [inner_smul_left,inner_smul_right,map_intCast]
  rw [FieldCuts.inner_split,FieldCuts.inner_split,h,h]

theorem graphJ_real (q : ℕ) (x : Joint F) : (⟪graphJ q x,x-shellP q x⟫).im = 0 := by
  have h := (acts_graphJ q x).symmetric (acts_graphJ q x)
  have hc : conj ⟪graphJ q x,x-shellP q x⟫ = ⟪graphJ q x,x-shellP q x⟫ :=
    (inner_conj_symm (𝕜 := ℂ) _ _).trans h.symm
  have he := congrArg Complex.im hc
  rw [Complex.conj_im] at he
  linarith

#print axioms acts_graphJ
#print axioms Acts.inverse
#print axioms graphJ_injective
#print axioms acts_iff
#print axioms Acts.symmetric
#print axioms graphJ_real

#print axioms shellP_idem
#print axioms shellP_invD
#print axioms invD_shellP
#print axioms shellP_symmetric
#print axioms graph_decay

#print axioms number_le_energy
#print axioms shellP_apply
#print axioms invD_apply
#print axioms graphJ_apply
#print axioms shellP_core
end Detector.Boson.Graph
