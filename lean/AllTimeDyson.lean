import Complete42

/-! Dyson evolution for arbitrary real time. At fixed particle cutoff a
skew equation preserves differences of solutions on the entire real line.
The resulting cocycle identity passes to the strong cutoff limit. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]

theorem skew_norm_all (G : ℝ → H →L[ℂ] H)
    (skew : ∀ t x, ⟪x,G t x⟫ + ⟪G t x,x⟫ = 0)
    (f : ℝ → H) (hf : ∀ t, HasDerivAt f (G t (f t)) t) (T : ℝ) :
    ‖f T‖ = ‖f 0‖ := by
  have hd (t : ℝ) (_ : t ∈ Set.univ) :
      HasDerivWithinAt (fun s => ⟪f s,f s⟫) (0 : ℂ) Set.univ t := by
    have h := (hf t).inner ℂ (hf t)
    rw [skew t] at h
    exact h.hasDerivWithinAt
  have hs := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℂ)) (C := 0) hd (fun _ _ => by simp)
    (Set.mem_univ (0:ℝ)) (Set.mem_univ T)
  have he : ⟪f T,f T⟫ = ⟪f 0,f 0⟫ := by
    simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using hs
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (f T),norm_eq_sqrt_re_inner (𝕜 := ℂ) (f 0),he]

variable [CompleteSpace H] [SMulCommClass ℝ ℂ H]

theorem bounded_dyson_all (T : ℝ) (G : ℝ → H →L[ℂ] H)
    (hG : Continuous G) (hbound : ∃ M : ℝ, ∀ t, ‖G t‖ ≤ M)
    (skew : ∀ t x, ⟪x,G t x⟫ + ⟪G t x,x⟫ = 0) :
    ∃ W : H ≃ₗᵢ[ℂ] H, (∀ x, HasSum (fun k => dysonCoeff G 0 k x T) (W x)) ∧
      (∀ x, HasSum (fun k => dysonCoeff G T k x 0) (W.symm x)) := by
  obtain ⟨M,hM⟩ := hbound
  let U := dysonEvolution hG hM 0
  let V := dysonEvolution hG hM T
  have h0 (x : H) : U 0 x = x := dysonEvolution_base _ _ _ _
  have h1 (x : H) : V T x = x := dysonEvolution_base _ _ _ _
  have hiso (x : H) : ‖U T x‖ = ‖x‖ := by
    simpa only [h0] using skew_norm_all G skew (fun s => U s x)
      (dyson_deriv hG hM 0 x) T
  have diff (x y : H) : ‖U T x - y‖ = ‖x - V 0 y‖ := by
    have h := skew_norm_all G skew (fun s => U s x - V s y) (by
      intro t
      rw [map_sub]
      exact (dyson_deriv hG hM 0 x t).sub (dyson_deriv hG hM T y t)) T
    simpa only [h0,h1] using h
  have hUV : (U T).comp (V 0) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change U T (V 0 x) = x
    simpa only [sub_self,norm_zero,norm_eq_zero,sub_eq_zero] using diff (V 0 x) x
  have hVU : (V 0).comp (U T) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change V 0 (U T x) = x
    symm
    simpa only [sub_self,norm_zero,norm_eq_zero,sub_eq_zero] using (diff x (U T x)).symm
  let W : H ≃ₗᵢ[ℂ] H :=
    { toLinearEquiv := LinearEquiv.ofLinear (U T) (V 0) hUV hVU
      norm_map' := hiso }
  exact ⟨W, fun x => (dysonCoeff_summable hM 0 x T).hasSum,
    fun x => (dysonCoeff_summable hM T x 0).hasSum⟩

namespace ParticleData
variable {B : ℝ} (D : ParticleData H B)

theorem dyson_all (T : ℝ) :
    ∃ W : H ≃ₗᵢ[ℂ] H, D.IsEvolution T W := by
  choose U hU hV using fun M => bounded_dyson_all T (D.C M)
    (D.continuous M) (D.bounded M) (D.compressed_skew M)
  obtain ⟨W, hw, hwi⟩ := strong_unitary D.dense U
    (by
      rintro x ⟨m,hx⟩
      exact ⟨_, D.core_limit hx 0 T (fun M => U M x) (fun M => hU M x)⟩)
    (by
      rintro x ⟨m,hx⟩
      exact ⟨_, D.core_limit hx T 0 (fun M => (U M).symm x) (fun M => hV M x)⟩)
  refine ⟨W, ?_, ?_, U, hU, hV, hw, hwi⟩
  · intro m x hx
    rw [tendsto_nhds_unique (hw x) (D.core_limit hx 0 T (fun M => U M x) (fun M => hU M x))]
    exact (D.absolute hx 0 T).of_norm.hasSum
  · intro m x hx
    rw [tendsto_nhds_unique (hwi x)
      (D.core_limit hx T 0 (fun M => (U M).symm x) (fun M => hV M x))]
    exact (D.absolute hx T 0).of_norm.hasSum

def cut_evo (m : ℕ) (t : ℝ) (x : H) := ∑' k, dysonCoeff (D.C m) 0 k x t

omit [SMulCommClass ℝ ℂ H] in
theorem cut_deriv (m : ℕ) (x : H) (t : ℝ) :
    HasDerivAt (fun u => D.cut_evo m u x) (D.C m t (D.cut_evo m t x)) t := by
  obtain ⟨_,hb⟩ := D.bounded m
  exact dyson_deriv (D.continuous m) hb 0 x t

theorem cut_zero (m : ℕ) (x : H) : D.cut_evo m 0 x = x := by
  obtain ⟨_,hb⟩ := D.bounded m
  exact dysonEvolution_base (D.continuous m) hb 0 x

omit [SMulCommClass ℝ ℂ H] [CompleteSpace H] in
theorem cut_tendsto {T : ℝ} {W : H ≃ₗᵢ[ℂ] H} (hW : D.IsEvolution T W) (x : H) :
    Tendsto (fun m => D.cut_evo m T x) atTop (𝓝 (W x)) := by
  obtain ⟨U,hU,_,hu,_⟩ := hW.cutoffs
  exact (hu x).congr (fun m => (hU m x).tsum_eq.symm)

theorem at_zero {W : H ≃ₗᵢ[ℂ] H} (hW : D.IsEvolution 0 W) (x : H) : W x = x := by
  exact tendsto_nhds_unique (D.cut_tendsto hW x) (by simp [D.cut_zero])

#print axioms dyson_all
#print axioms at_zero
end ParticleData
end Detector

namespace Detector.Boson.Graph
open scoped Classical
open FieldCuts

def turn (T : ℝ) (q : ℕ) (t : ℝ) (x : Joint F) := trial T q 0 t x

theorem turn_zero (T : ℝ) (q : ℕ) (x : Joint F) : turn T q 0 x = x :=
  trial_zero T q 0 x

theorem turn_norm (T : ℝ) (q : ℕ) (t : ℝ) (x : Joint F) :
    ‖turn T q t x‖ = ‖x‖ := trial_norm T q 0 t x

theorem turn_sub (T : ℝ) (q : ℕ) (t : ℝ) (x y : Joint F) :
    turn T q t (x-y) = turn T q t x - turn T q t y := trial_sub T q 0 t x y

theorem turn_smul (T : ℝ) (q : ℕ) (t : ℝ) (a : ℂ) (x : Joint F) :
    turn T q t (a • x) = a • turn T q t x := by
  apply PiLp.ext
  intro i
  simp [turn,trial_apply,map_smul]

theorem turn_add (T : ℝ) (q : ℕ) (t s : ℝ) (x : Joint F) :
    turn T q (t+s) x = turn T q t (turn T q s x) := by
  apply PiLp.ext
  intro i
  have h : rotPhase T q 0 i (t+s) = rotPhase T q 0 i t * rotPhase T q 0 i s := by
    cases i <;> simp [rotPhase,harmonic,mul_add,Complex.exp_add]
  simp only [turn,trial_apply,rot,ContinuousLinearMap.smul_apply,h,map_smul,
    smul_smul,free_add,neg_add]
  rw [mul_comm]

def turn_bounded (T : ℝ) (q : ℕ) (t : ℝ) : Joint F ≃ₗᵢ[ℂ] Joint F where
  toFun := turn T q t
  invFun := turn T q (-t)
  left_inv x := by rw [← turn_add,neg_add_cancel,turn_zero]
  right_inv x := by rw [← turn_add,add_neg_cancel,turn_zero]
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [turn,trial_apply,map_add]
  map_smul' a x := turn_smul T q t a x
  norm_map' x := turn_norm T q t x

theorem turn_bounded_apply (T : ℝ) (q : ℕ) (t : ℝ) (x : Joint F) :
    turn_bounded T q t x = turn T q t x := rfl

variable (T : ℝ) (q : ℕ) (W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F)

/-- The Schrödinger-picture propagator relative to the excited vacuum. -/
def flow (t : ℝ) : Joint F ≃ₗᵢ[ℂ] Joint F := (W t).trans (turn_bounded T q (-t))

theorem flow_apply (t : ℝ) (x : Joint F) :
    flow T q W t x = turn T q (-t) (W t x) := rfl

theorem turn_cov (d : Profile) (q : ℕ) (c : ℝ) (m : ℕ) (t s : ℝ) (x : Joint F) :
    (d.field.particle c q).C m (t+s) (turn d.T q s x) =
      turn d.T q s ((d.field.particle c q).C m t x) := by
  have h (y : Joint F) :
      d.field.trunc c q m (t+s) (turn d.T q s (turn d.T q t y)) =
      turn d.T q s (d.field.trunc c q m t (turn d.T q t y)) := by
    rw [← turn_add,add_comm t s]
    unfold turn
    rw [trial_cov,trial_cov]
    exact turn_add _ _ _ _ _
  simpa only [← turn_add,add_neg_cancel,turn_zero] using h (turn d.T q (-t) x)

#print axioms turn_bounded
#print axioms turn_cov

private theorem cut_dist (d : Profile) (q : ℕ) (c : ℝ) (m : ℕ) (t s : ℝ)
    (x y : Joint F) :
    let D := d.field.particle c q
    ‖D.cut_evo m (t+s) x - turn d.T q s (D.cut_evo m t y)‖ =
      ‖D.cut_evo m s x - turn d.T q s y‖ := by
  let D := d.field.particle c q
  let f := fun u => D.cut_evo m (u+s) x - turn d.T q s (D.cut_evo m u y)
  have df (u : ℝ) : HasDerivAt f (D.C m (u+s) (f u)) u := by
    have hx : HasDerivAt (fun v => D.cut_evo m (v+s) x)
        (D.C m (u+s) (D.cut_evo m (u+s) x)) u := by
      have h := (D.cut_deriv m x (u+s)).scomp u ((hasDerivAt_id' u).add_const s)
      simpa only [one_smul] using h
    have hy : HasDerivAt (fun v => turn d.T q s (D.cut_evo m v y))
        (turn d.T q s (D.C m u (D.cut_evo m u y))) u := by
      let A := (turn_bounded d.T q s).toContinuousLinearEquiv.toContinuousLinearMap
      exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (D.cut_deriv m y u)
    dsimp only [f,D]
    rw [map_sub,turn_cov]
    exact hx.sub hy
  have h := skew_norm_all (fun u => D.C m (u+s))
    (fun u => D.compressed_skew m (u+s)) f df t
  simpa only [f,zero_add,D.cut_zero] using h

variable {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}

theorem flow_zero (d : Profile) (q : ℕ) (c : ℝ)
    (hW : ∀ u, (d.field.particle c q).IsEvolution u (W u)) (x : Joint F) :
    flow d.T q W 0 x = x := by
  rw [flow_apply,neg_zero,turn_zero,(d.field.particle c q).at_zero (hW 0)]

theorem cocycle (d : Profile) (q : ℕ) (c : ℝ)
    (hW : ∀ u, (d.field.particle c q).IsEvolution u (W u)) (t s : ℝ) (x : Joint F) :
    W (t+s) x = turn d.T q s (W t (flow d.T q W s x)) := by
  let D := d.field.particle c q
  let y := flow d.T q W s x
  have hy : turn d.T q s y = W s x := by
    dsimp only [y,flow_apply]
    rw [← turn_add,add_neg_cancel,turn_zero]
  have ht : Tendsto (fun m => turn d.T q s (D.cut_evo m t y))
      atTop (𝓝 (turn d.T q s (W t y))) :=
    ((turn_bounded d.T q s).continuous.tendsto _).comp (D.cut_tendsto (hW t) y)
  have hl := ((D.cut_tendsto (hW (t+s)) x).sub ht).norm
  have hr := ((D.cut_tendsto (hW s) x).sub (tendsto_const_nhds (x := turn d.T q s y))).norm
  have h := tendsto_nhds_unique (hl.congr (fun m => cut_dist d q c m t s x y)) hr
  simpa only [hy,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] using h

theorem flow_add (d : Profile) (q : ℕ) (c : ℝ)
    (hW : ∀ u, (d.field.particle c q).IsEvolution u (W u)) (t s : ℝ) (x : Joint F) :
    flow d.T q W (t+s) x = flow d.T q W t (flow d.T q W s x) := by
  rw [flow_apply,cocycle d q c hW,← turn_add,neg_add,add_assoc,neg_add_cancel,add_zero,
    flow_apply d.T q W t]

#print axioms flow_zero
#print axioms cocycle
#print axioms flow_add
end Detector.Boson.Graph
