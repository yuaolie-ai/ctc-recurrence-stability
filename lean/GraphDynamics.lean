import TwoLimits

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Graph

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [CompleteSpace E] [SMulCommClass ℝ ℂ E] {T : ℝ} {B : ℝ}

/-- If the defect of a trial solution in the cutoff ODE tends to zero
uniformly on the interval, its endpoint is the uncut Dyson endpoint. -/
theorem endpoint_by_defect (D : ParticleData E B) (hT : 0 < T)
    {W : E ≃ₗᵢ[ℂ] E} (hW : D.IsEvolution T W)
    (y y' : ℝ → E) (hd : ∀ t, HasDerivAt y (y' t) t)
    (hn : ∀ t, ‖y t‖ = ‖y 0‖)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (herr : ∀ m t, ‖y' t - D.C m t (y t)‖ ≤ ε m) :
    W (y 0) = y T := by
  obtain ⟨U,hU,_,hu,_⟩ := hW.cutoffs
  have hineq (m : ℕ) :
      ‖⟪y T - U m (y 0),y T - U m (y 0)⟫‖ ≤
        ((2 * ‖y 0‖) * ε m + ε m * (2 * ‖y 0‖)) * ‖T - 0‖ := by
    obtain ⟨M,hM⟩ := D.bounded m
    let u := fun t => dysonEvolution (D.continuous m) hM 0 t (y 0)
    have du (t : ℝ) : HasDerivAt u (D.C m t (u t)) t :=
      dyson_deriv (D.continuous m) hM 0 (y 0) t
    have hu₀ : u 0 = y 0 := dysonEvolution_base _ _ _ _
    have hut : u T = U m (y 0) := (hU m (y 0)).tsum_eq
    have hnu (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖u t‖ = ‖y 0‖ := by
      rw [← hu₀]
      rcases ht.1.eq_or_lt with h|h
      · rw [h]
      exact skew_norm_const h (D.C m) (fun s _ x => D.compressed_skew m s x) u
        (fun s _ => (du s).hasDerivWithinAt)
    let f := fun t => y t - u t
    let r := fun t => y' t - D.C m t (y t)
    let g := fun t => ⟪f t,r t⟫ + ⟪r t,f t⟫
    have df (t : ℝ) : HasDerivAt f (D.C m t (f t) + r t) t := by
      have hx : D.C m t (f t) + r t = y' t - D.C m t (u t) := by
        unfold f r
        rw [map_sub]
        abel
      rw [hx]
      exact (hd t).sub (du t)
    have dg (t : ℝ) (_ : t ∈ Set.Icc 0 T) :
        HasDerivWithinAt (fun s => ⟪f s,f s⟫) (g t) (Set.Icc 0 T) t := by
      have h := (df t).inner ℂ (df t)
      rw [inner_add_right,inner_add_left,add_add_add_comm,D.compressed_skew,zero_add] at h
      exact h.hasDerivWithinAt
    have hb (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
        ‖g t‖ ≤ (2 * ‖y 0‖) * ε m + ε m * (2 * ‖y 0‖) := by
      have hf : ‖f t‖ ≤ 2 * ‖y 0‖ := (norm_sub_le _ _).trans (by rw [hn t,hnu t ht,two_mul])
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
          (mul_le_mul hf (herr m t) (norm_nonneg _) (by positivity)))
        ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
          (mul_le_mul (herr m t) hf (norm_nonneg _) ((norm_nonneg _).trans (herr m t)))))
    have hi := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      dg hb (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le)
    simpa only [f,hut,hu₀,sub_self,inner_zero_right,sub_zero] using hi
  have hz := ((hu (y 0)).const_sub (y T))
  have hl := (hz.inner (𝕜 := ℂ) hz).norm
  have hr := (((he.const_mul (2 * ‖y 0‖)).add (he.mul_const (2 * ‖y 0‖))).mul_const ‖T - 0‖)
  have hh := le_of_tendsto_of_tendsto' hl hr hineq
  symm
  simpa only [mul_zero,zero_mul,zero_add,norm_le_zero_iff,inner_self_eq_zero,sub_eq_zero] using hh

end
#print axioms endpoint_by_defect

open scoped Classical
open FieldCuts
abbrev rowLabel := Occ Shell.Labels

def rotPhase (T : ℝ) (q : ℕ) (E : ℝ) (i : Bool) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * E) * (if i then 1 else harmonic T (-(q:ℤ)) t)

def rot (T : ℝ) (q : ℕ) (E : ℝ) (i : Bool) (t : ℝ) : F →L[ℂ] F :=
  rotPhase T q E i t • free T (-t)

theorem rot_norm (T : ℝ) (q : ℕ) (E : ℝ) (i : Bool) (t : ℝ) (x : F) :
    ‖rot T q E i t x‖ = ‖x‖ := by
  have hp : ‖Complex.exp (-Complex.I * (t : ℂ) * E)‖ = 1 := by
    rw [show -Complex.I * (t : ℂ) * E = ((↑(-t*E):ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h := (freeUnitary T (-t)).norm_map x
  change ‖free T (-t) x‖ = ‖x‖ at h
  simp only [rot,ContinuousLinearMap.smul_apply,norm_smul,rotPhase,norm_mul,hp,h]
  cases i <;> simp [norm_harmonic]

def rowSpeed (T : ℝ) (q : ℕ) (E : ℝ) (i : Bool) (a : rowLabel) : ℂ :=
  Complex.I * (((2*Real.pi/T:ℝ):ℂ)*((energy a:ℂ) - if i then 0 else (q:ℂ)) - E)

theorem rot_single (T : ℝ) (q : ℕ) (E : ℝ) (i : Bool) (t : ℝ) (a : rowLabel) (z : ℂ) :
    rot T q E i t (lp.single 2 a z) =
      Complex.exp (rowSpeed T q E i a * t) • (lp.single 2 a z : F) := by
  apply lp.ext
  funext b
  simp only [rot,ContinuousLinearMap.smul_apply,lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, free_apply]
  by_cases hb : b = a
  · subst b
    rw [← mul_assoc]
    congr 1
    unfold rotPhase rowSpeed harmonic
    cases i <;> simp only [Bool.false_eq_true,↓reduceIte, mul_one, ← Complex.exp_add]
      <;> congr 1 <;> push_cast <;> ring
  · simp only [lp.single_apply_ne _ _ _ hb, mul_zero]

theorem rot_unif (T : ℝ) (q : ℕ) (E : ℝ) (i : Bool) (x : F) :
    TendstoUniformly (fun s : Finset rowLabel => fun t =>
      ∑ a ∈ s, rot T q E i t (lp.single 2 a (x a)))
      (fun t => rot T q E i t x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  have hs := Metric.tendsto_nhds.mp (lp.hasSum_single (by norm_num) x) ε he
  filter_upwards [hs] with s h
  intro t
  rw [← map_sum,dist_eq_norm,← map_sub, rot_norm, norm_sub_rev]
  exact h

theorem rot_deriv (T : ℝ) (q : ℕ) (E : ℝ) (i : Bool) (x y : F)
    (he : ∀ a, rowSpeed T q E i a * x a = y a) (t : ℝ) :
    HasDerivAt (fun u => rot T q E i u x) (rot T q E i t y) t := by
  refine hasDerivAt_of_tendstoUniformly (rot_unif T q E i y)
    (Eventually.of_forall fun s u => ?_) ((rot_unif T q E i x).tendsto_at) t
  apply HasDerivAt.sum
  intro a _
  let w := rowSpeed T q E i a
  have hx : (lp.single 2 a (y a) : F) = w • lp.single 2 a (x a) := by
    apply lp.ext
    funext b
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hb : b = a
    · subst b
      rw [lp.single_apply_self, lp.single_apply_self, he]
    · simp only [lp.single_apply_ne _ _ _ hb, mul_zero]
  simp_rw [rot_single]
  rw [hx,smul_smul]
  have h : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 u := by
    simpa using (hasDerivAt_id' u).ofReal_comp
  have h' := (h.const_mul w).cexp.smul_const (lp.single 2 a (x a) : F)
  rw [mul_one] at h'
  exact h'

#print axioms rot_deriv

theorem p_free (T t : ℝ) (m : ℕ) (x : F) :
    P m (free T t x) = free T t (P m x) := by
  apply lp.ext
  funext a
  simp only [p_apply,free_apply]
  split <;> simp

theorem C_cov (d : Profile) (m : ℕ) (t : ℝ) (x : F) :
    d.C m t (free d.T (-t) x) = free d.T (-t) (d.C m 0 x) := by
  have hx : P m (free d.T (-t) (P m x)) = free d.T (-t) (P m x) := by
    rw [p_free,p_nested,min_self]
  have h := d.B_translate t hx
  rw [free_add,add_neg_cancel,free_zero] at h
  rw [d.B_compress,p_free,d.B_compress,←p_free _ _ _ (d.B 0 _), h,free_add,neg_add_cancel,free_zero]

def trial (T : ℝ) (q : ℕ) (E t : ℝ) (x : Joint F) : Joint F :=
  pair (rot T q E false t (x false)) (rot T q E true t (x true))

theorem trial_apply (T : ℝ) (q : ℕ) (E t : ℝ) (x : Joint F) (i : Bool) :
    trial T q E t x i = rot T q E i t (x i) := by cases i <;> rfl

theorem trial_norm (T : ℝ) (q : ℕ) (E t : ℝ) (x : Joint F) :
    ‖trial T q E t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_split, norm_split x]
  simp only [trial_apply,rot_norm]

theorem trial_zero (T : ℝ) (q : ℕ) (E : ℝ) (x : Joint F) :
    trial T q E 0 x = x := by
  apply PiLp.ext
  intro i
  simp [trial_apply,rot,rotPhase,free_zero,harmonic]

theorem trial_end {T : ℝ} (hT : 0 < T) (q : ℕ) (E : ℝ) (x : Joint F) :
    trial T q E T x = Complex.exp (-Complex.I * (T:ℂ) * E) • x := by
  have hz (z : F) : free T (-T) z = z := by
    calc
      _ = free T (-T) (free T T z) := by rw [free_period hT]
      _ = _ := by rw [free_add,neg_add_cancel,free_zero]
  apply PiLp.ext
  intro i
  simp [trial_apply,rot,rotPhase,hz,harmonic_period hT]

theorem trial_sub (T : ℝ) (q : ℕ) (E t : ℝ) (x y : Joint F) :
    trial T q E t (x-y) = trial T q E t x - trial T q E t y := by
  apply PiLp.ext
  intro i
  simp [trial_apply,map_sub]

theorem trial_deriv (T : ℝ) (q : ℕ) (E : ℝ) (x y : Joint F)
    (hy : ∀ i a, rowSpeed T q E i a * x i a = y i a) (t : ℝ) :
    HasDerivAt (fun u => trial T q E u x) (trial T q E t y) t := by
  have hd i := rot_deriv T q E i (x i) (y i) (hy i) t
  exact ((FieldCuts.join (F := F)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t ((hd false).prodMk (hd true))

theorem phase_rot (T : ℝ) (q : ℕ) (E t c : ℝ) :
    (FieldCuts.phase T c (-(q:ℤ)) t * rotPhase T q E true t =
      rotPhase T q E false t * (-(Complex.I) * c) ) ∧
    (FieldCuts.phase T c q t * rotPhase T q E false t =
      rotPhase T q E true t * (-(Complex.I) * c)) := by
  have hh : harmonic T (q:ℤ) t * harmonic T (-(q:ℤ)) t = 1 := by
    unfold harmonic
    rw [← Complex.exp_add,Int.cast_neg]
    ring_nf
    exact Complex.exp_zero
  simp only [FieldCuts.phase,rotPhase, ↓reduceIte, Bool.false_eq_true]
  constructor
  · ring
  · conv_rhs => rw [← hh]
    ring

theorem trial_cov (d : Profile) (q : ℕ) (E t c : ℝ) (m : ℕ) (x : Joint F) :
    d.field.trunc c q m t (trial d.T q E t x) =
      trial d.T q E t ((-Complex.I * (c:ℂ)) • (Complex.I • d.field.trunc 1 q m 0 x)) := by
  apply PiLp.ext
  intro i
  cases i
  · change FieldCuts.phase d.T c (-(q:ℤ)) t •
      d.C m t (rot d.T q E true t (x true)) =
      rot d.T q E false t ((-Complex.I * (c:ℂ)) • (Complex.I •
      (FieldCuts.phase d.T 1 (-(q:ℤ)) 0 • d.C m 0 (x true))))
    simp only [rot,ContinuousLinearMap.smul_apply,map_smul,C_cov,smul_smul]
    rw [(phase_rot d.T q E t c).1]
    simp [FieldCuts.phase,harmonic]
    rw [mul_comm (rotPhase _ _ _ _ _)]
  · change FieldCuts.phase d.T c q t • d.C m t (rot d.T q E false t (x false)) =
      rot d.T q E true t ((-Complex.I * (c:ℂ)) • (Complex.I •
      (FieldCuts.phase d.T 1 q 0 • d.C m 0 (x false))))
    simp only [rot,ContinuousLinearMap.smul_apply,map_smul,C_cov,smul_smul]
    rw [(phase_rot d.T q E t c).2]
    simp [FieldCuts.phase,harmonic]
    rw [mul_comm (rotPhase _ _ _ _ _)]


/-- The graph eigenvalue equation implies a Dyson eigenphase. E denotes
energy *relative* to the excited-vacuum energy Ω/2. No operator norm
differentiability of the unbounded field is needed. -/
theorem endpoint (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) (E : ℝ) (x y : Joint F)
    (hV : Tendsto (fun m => Complex.I • d.field.trunc 1 q m 0 x) atTop (𝓝 y))
    (he : ∀ i a, ((2*Real.pi/d.T:ℝ):ℂ)*((energy a:ℂ) - if i then 0 else (q:ℂ)) *
      x i a + (c:ℂ) * y i a = (E:ℂ) * x i a)
    {W : Joint F ≃ₗᵢ[ℂ] Joint F} (hW : (d.field.particle c q).IsEvolution d.T W) :
    W x = Complex.exp (-Complex.I * (d.T:ℂ) * E) • x := by
  let z : ℂ := -Complex.I * (c:ℂ)
  have hd := trial_deriv d.T q E x (z • y) (by
    intro i a
    simp only [PiLp.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,rowSpeed,z]
    rw [mul_assoc,sub_mul,← he i a]
    ring)
  have hh := endpoint_by_defect (d.field.particle c q) ht hW
    (fun t => trial d.T q E t x) (fun t => trial d.T q E t (z • y))
    hd (fun t => by rw [trial_norm,trial_norm])
    (fun m => ‖z • y - z • (Complex.I • d.field.trunc 1 q m 0 x)‖)
    (by simpa only [sub_self,norm_zero] using ((hV.const_smul z).const_sub (z • y)).norm)
    (fun m t => by
      change ‖trial d.T q E t (z • y) - d.field.trunc c q m t (trial d.T q E t x)‖ ≤ _
      rw [trial_cov,← trial_sub,trial_norm])
  simpa only [trial_zero,trial_end ht] using hh

#print axioms trial_cov
#print axioms endpoint
end Detector.Boson.Graph
