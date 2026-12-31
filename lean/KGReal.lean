import LocalState

/-! Descent of the wave operator and preservation of the real diamond test space. -/
open Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Detector.Shell

def kgLinear : Test →ₗ[ℂ] Test where
  toFun := kg
  map_add' f g := by
    simp only [kg,map_add,Finset.sum_add_distrib,sub_add_sub_comm]
  map_smul' c f := by
    simp only [kg,map_smul, RingHom.id_apply,smul_sub,Finset.smul_sum]

theorem deriv_shift (j : Fin 4) (u : ST) {f g : Test} (h : ∀ x, g (x+u) = f x) (x : ST) :
    derivAt j g (x + u) = derivAt j f x := by
  have h₁ : HasFDerivAt (fun y : ST => y + u) (ContinuousLinearMap.id ℝ ST) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add_const u
  have h₂ := (g.differentiable (x+u)).hasFDerivAt.comp x h₁
  have h₃ : HasFDerivAt (⇑f) _ x :=
    h₂.congr_of_eventuallyEq (Eventually.of_forall (fun y => (h y).symm))
  exact DFunLike.congr_fun (h₃.unique (f.differentiable x).hasFDerivAt)
    (EuclideanSpace.single j 1)

theorem kg_shift (u : ST) {f g : Test} (h : ∀ x, g (x+u) = f x) (x : ST) :
    kg g (x+u) = kg f x := by
  have hd (j : Fin 4) := deriv_shift j u (deriv_shift j u h) x
  simp only [kg,Fin.sum_univ_three,SchwartzMap.sub_apply,SchwartzMap.add_apply,hd]

theorem kg_translations (T : ℝ) : translations T ≤ (translations T).comap kgLinear := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,g,h,rfl⟩
  change kgLinear (g-f) ∈ translations T
  rw [map_sub]
  exact Submodule.subset_span ⟨kg f, kg g, kg_shift (event T 0) h, rfl⟩

def period_kg (T : ℝ) : PeriodicTest T →ₗ[ℂ] PeriodicTest T :=
  (translations T).mapQ (translations T) kgLinear (kg_translations T)

theorem period_kg_project (T : ℝ) (f : Test) :
    period_kg T (project T f) = project T (kg f) := rfl

theorem kg_vanish {T : ℝ} (hT : 0 < T) (g : PeriodicTest T) :
    periodicVector hT (period_kg T g) = 0 := by
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective (translations T) g
  exact periodic_kg hT f

#print axioms period_kg_project
#print axioms kg_vanish

theorem deriv_real (j : Fin 4) {f : Test} (hf : RealTest f) : RealTest (derivAt j f) := by
  intro x
  have h₁ := Complex.conjCLE.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt
  have h₂ : HasFDerivAt (⇑f) _ x :=
    h₁.congr_of_eventuallyEq (Eventually.of_forall (fun y => (hf y).symm))
  exact DFunLike.congr_fun (h₂.unique (f.differentiable x).hasFDerivAt)
    (EuclideanSpace.single j 1)

theorem deriv_diamond (j : Fin 4) {o : ST} {r : ℝ} {f : Test} (hf : InDiamond o r f) :
    InDiamond o r (derivAt j f) := by
  have h₁ : Continuous (fun z : ST => |z 0 - o 0| + ‖spatial z - spatial o‖) :=
    ((time_cont 0).sub continuous_const).abs.add ((continuous_spatial.sub continuous_const).norm)
  have hz (z : ST) (hz : r < |z 0 - o 0| + ‖spatial z - spatial o‖) : derivAt j f z = 0 := by
    have he : (⇑f) =ᶠ[𝓝 z] fun _ => (0:ℂ) := by
      filter_upwards [h₁.continuousAt.eventually (lt_mem_nhds hz)] with y hy
      exact Classical.byContradiction fun hn => (not_lt_of_ge (le_of_lt hy)) (hf y hn)
    change fderiv ℝ (⇑f) z (EuclideanSpace.single j 1) = 0
    rw [he.fderiv_eq, fderiv_const]
    rfl
  intro x hx
  apply lt_of_not_ge
  intro h
  let s : ℝ := if x 0 - o 0 < 0 then -1 else 1
  let path : ℝ → ST := fun t => x + t • event s 0
  have hpath : Continuous path := by unfold path; fun_prop
  have h0 : path 0 = x := by simp [path]
  have he : (fun t => derivAt j f (path t)) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    apply hz
    have hsp : spatial (path t) = spatial x := by
      ext i
      change (x+t • event s 0) i.succ = x i.succ
      rw [PiLp.add_apply,PiLp.smul_apply,event_next]
      simp
    have hab : |path t 0 - o 0| = |x 0 - o 0| + t := by
      unfold path
      rw [PiLp.add_apply, PiLp.smul_apply, event_zero, smul_eq_mul]
      unfold s
      split
      · next hneg => rw [abs_of_neg hneg, abs_of_neg (by linarith)]; ring
      · next hpos => rw [abs_of_nonneg (le_of_not_gt hpos), abs_of_nonneg (by linarith)]; ring
    rw [hsp,hab]
    linarith
  have hc : Continuous (fun t => derivAt j f (path t)) := (derivAt j f).continuous.comp hpath
  have ht := tendsto_nhds_unique ((hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) (tendsto_const_nhds.congr' he.symm)
  exact hx (h0 ▸ ht)

theorem deriv_local {o : ST} {r : ℝ} {f : Test} (hf : f ∈ localTests o r) (j : Fin 4) :
    derivAt j f ∈ localTests o r :=
  ⟨deriv_diamond j hf.1,deriv_real j hf.2⟩

theorem kg_local {o : ST} {r : ℝ} {f : Test} (hf : f ∈ localTests o r) :
    kg f ∈ localTests o r := by
  have hs (j : Fin 4) := deriv_local (deriv_local hf j) j
  rw [kg,Fin.sum_univ_three]
  exact (localTests o r).sub_mem (hs 0)
    ((localTests o r).add_mem ((localTests o r).add_mem (hs _) (hs _)) (hs _))

def local_kg (o : ST) (r : ℝ) : localTests o r →+ localTests o r where
  toFun f := ⟨kg f.val,kg_local f.property⟩
  map_zero' := Subtype.ext (map_zero kgLinear)
  map_add' f g := Subtype.ext (map_add kgLinear f.val g.val)

theorem local_kg_apply {o : ST} {r : ℝ} (f : localTests o r) :
    (local_kg o r f).val = kg f.val := rfl

theorem injectLocal_kg (T : ℝ) {o : ST} {r : ℝ} (f : localTests o r) :
    injectLocal T o r (local_kg o r f) = period_kg T (injectLocal T o r f) := rfl

#print axioms deriv_diamond
#print axioms local_kg
#print axioms injectLocal_kg

theorem kg_real {f : Test} (hf : RealTest f) : RealTest (kg f) := by
  intro x
  have h (j : Fin 4) := deriv_real j (deriv_real j hf) x
  simp only [kg,Fin.sum_univ_three,SchwartzMap.sub_apply,SchwartzMap.add_apply,map_sub,map_add,h]

def localRealTests (o : ST) (r : ℝ) : Submodule ℝ Test where
  carrier := (localTests o r : Set Test)
  add_mem' := (localTests o r).add_mem
  zero_mem' := (localTests o r).zero_mem
  smul_mem' c f hf := by
    change f ∈ localTests o r at hf
    constructor
    · intro x hx
      exact hf.1 x (fun h => hx (by simp [h]))
    · intro x
      simp only [SchwartzMap.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,hf.2 x]

def localKGLinear (o : ST) (r : ℝ) : localRealTests o r →ₗ[ℝ] localRealTests o r :=
  (kgLinear.restrictScalars ℝ).restrict (fun _ hf => kg_local hf)

theorem localKGLinear_apply {o : ST} {r : ℝ} (f : localRealTests o r) :
    (localKGLinear o r f).val = kg f.val := rfl

#print axioms localKGLinear

end Detector.Shell
end
