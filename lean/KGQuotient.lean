import KGCone

/-! Real Klein-Gordon quotient, comparison of the three local kernels and
    nondegenerate reduction. All tests and the wave operator are concrete. -/
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace Detector.Shell
variable {T r : ℝ} {o : ST}

def realCover : Submodule ℝ Test where
  carrier := {f | RealTest f}
  add_mem' := by
    intro f g hf hg x
    simp only [SchwartzMap.add_apply,map_add,hf x,hg x]
  zero_mem' := fun _ => map_zero _
  smul_mem' := by
    intro c f hf x
    simp only [SchwartzMap.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,hf x]

def realPeriod (T : ℝ) := realCover.map ((project T).restrictScalars ℝ)

def waveReal (T : ℝ) : realPeriod T →ₗ[ℝ] realPeriod T :=
  ((period_kg T).restrictScalars ℝ).restrict (by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨kg f,kg_real hf,rfl⟩)

def intoPeriod (T : ℝ) (o : ST) (r : ℝ) : localRealTests o r →ₗ[ℝ] realPeriod T where
  toFun f := ⟨project T f.val, f.val, f.property.2,rfl⟩
  map_add' f g := Subtype.ext (map_add (project T) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul ((project T).restrictScalars ℝ) c f.val)

abbrev KG (T : ℝ) := ↥(realPeriod T) ⧸ LinearMap.range (waveReal T)
abbrev testD (o : ST) (r : ℝ) := ↥(localRealTests o r)
abbrev localIdeal (o : ST) (r : ℝ) := LinearMap.range (localKGLinear o r)
abbrev LocalKG (o : ST) (r : ℝ) := testD o r ⧸ localIdeal o r

def toKG (T : ℝ) (o : ST) (r : ℝ) : testD o r →ₗ[ℝ] KG T :=
  (LinearMap.range (waveReal T)).mkQ.comp (intoPeriod T o r)

theorem kg_law (T : ℝ) (x : testD o r) :
    toKG T o r (localKGLinear o r x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨intoPeriod T o r x,rfl⟩

theorem local_ideal_le (T : ℝ) (o : ST) (r : ℝ) :
    localIdeal o r ≤ LinearMap.ker (toKG T o r) := by
  rintro _ ⟨x,rfl⟩
  exact kg_law T x

def place (T : ℝ) (o : ST) (r : ℝ) : LocalKG o r →ₗ[ℝ] KG T :=
  (localIdeal o r).liftQ (toKG T o r) (local_ideal_le T o r)

def oneKG (hT : 0 < T) : KG T →ₗ[ℝ] One area :=
  (LinearMap.range (waveReal T)).liftQ
    (((periodicVector hT).restrictScalars ℝ).comp (realPeriod T).subtype) (by
      rintro _ ⟨x,rfl⟩
      exact kg_vanish hT x.val)

theorem oneKG_apply (hT : 0 < T) (x : testD o r) :
    oneKG hT (toKG T o r x) = periodicVector hT (project T x.val) := rfl

def comm {E : Type} [AddCommGroup E] [Module ℝ E] (v : E →ₗ[ℝ] One area)
    (x y : E) : ℂ := ⟪v x,v y⟫ - ⟪v y,v x⟫

theorem global_radical (hT : 0 < T) (x : KG T) :
    (∀ y, comm (oneKG hT) x y = 0) ↔ oneKG hT x = 0 := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (waveReal T)) x
    obtain ⟨u,hu⟩ := a
    obtain ⟨f,hf,rfl⟩ := hu
    exact energy_detects_vector hT f
      (h (Submodule.Quotient.mk (⟨project T (derivAt 0 f),derivAt 0 f,deriv_real 0 hf,rfl⟩ :
        realPeriod T)))
  · intro hx y
    rw [comm,hx,inner_zero_left,inner_zero_right,sub_self]

theorem local_kg_comm (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (x y : testD o r) :
    comm (oneKG hT) (toKG T o r x) (toKG T o r y) =
      minkForm o r x y - minkForm o r y x :=
  local_commutator hT (diamond_bound x.property.1 y.property.1)
    (by positivity) hs x.property.2 y.property.2

theorem kernel_cone (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (x : testD o r) :
    oneKG hT (toKG T o r x) = 0 ↔ FullConeZero x.val :=
  (local_energy_iff hT hr hs x).symm.trans (radical_iff_full_cone hr x)


/-- The sharp condition on the literal, unreduced quotients. -/
def LocalExact (T : ℝ) (o : ST) (r : ℝ) : Prop :=
  ∀ x : testD o r, (∃ y : realPeriod T, waveReal T y = intoPeriod T o r x) →
    ∃ z : testD o r, kg z.val = x.val

theorem injection_criterion {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (p : Submodule ℝ A) (f : A →ₗ[ℝ] B)
    (hp : p ≤ LinearMap.ker f) :
    Function.Injective (p.liftQ f hp) ↔ LinearMap.ker f ≤ p := by
  constructor
  · intro hi x hx
    apply (Submodule.Quotient.mk_eq_zero p).mp
    apply hi
    rw [map_zero]
    exact hx
  · intro h x y hxy
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective p x
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective p y
    change f a = f b at hxy
    change p.mkQ a = p.mkQ b
    rw [← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero p).mpr (h (by
      rw [LinearMap.mem_ker,map_sub,hxy,sub_self]))

theorem place_iff (T : ℝ) (o : ST) (r : ℝ) :
    Function.Injective (place T o r) ↔ LocalExact T o r := by
  rw [place,injection_criterion]
  constructor
  · intro h x hx
    obtain ⟨z,hz⟩ := h (show x ∈ LinearMap.ker (toKG T o r) from
      (Submodule.Quotient.mk_eq_zero (LinearMap.range (waveReal T))).mpr hx)
    exact ⟨z,congrArg Subtype.val hz⟩
  · intro h x hx
    obtain ⟨z,hz⟩ := h x ((Submodule.Quotient.mk_eq_zero (LinearMap.range (waveReal T))).mp hx)
    exact ⟨z,Subtype.ext hz⟩

/-- The stronger support-preserving division statement is a PDE hypothesis,
    deliberately kept separate from the proved Fourier uniqueness statements. -/
def DiamondDivision (o : ST) (r : ℝ) : Prop :=
  ∀ x : testD o r, FullConeZero x.val → ∃ g : Test, RealTest g ∧ InDiamond o r g ∧ kg g = x.val

theorem division_exact (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T)
    (hd : DiamondDivision o r) : LocalExact T o r := by
  intro x hx
  have he : toKG T o r x = 0 :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (waveReal T))).mpr hx
  have hv := (kernel_cone hT hr hs x).mp (by rw [he,map_zero])
  obtain ⟨g,hg,hl,hkg⟩ := hd x hv
  exact ⟨⟨g,hl,hg⟩,hkg⟩

def coneIdeal (o : ST) (r : ℝ) : Submodule ℝ (testD o r) where
  carrier := {x | FullConeZero x.val}
  zero_mem' := by
    intro ρ u _
    change (SchwartzMap.fourierTransformCLM ℂ (0 : Test)) _ = 0
    rw [map_zero]
    rfl
  add_mem' := by
    intro x y hx hy ρ u hu
    change (SchwartzMap.fourierTransformCLM ℂ (x.val+y.val)) _ = 0
    rw [map_add,SchwartzMap.add_apply,hx ρ u hu,hy ρ u hu,add_zero]
  smul_mem' := by
    intro a x hx ρ u hu
    change (SchwartzMap.fourierTransformCLM ℂ (a • x.val)) _ = 0
    rw [← Complex.coe_smul,map_smul,SchwartzMap.smul_apply,hx ρ u hu,smul_zero]

theorem cone_is_radical (hr : 0 < r) (x : testD o r) :
    x ∈ coneIdeal o r ↔ InRadical x := (radical_iff_full_cone hr x).symm

theorem kernel_chain (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    localIdeal o r ≤ LinearMap.ker (toKG T o r) ∧
    LinearMap.ker (toKG T o r) ≤ coneIdeal o r := by
  refine ⟨local_ideal_le _ _ _,?_⟩
  intro x hx
  apply (kernel_cone hT hr hs x).mp
  rw [LinearMap.mem_ker] at hx
  rw [hx,map_zero]

theorem division_iff (hr : 0 < r) (o : ST) :
    DiamondDivision o r ↔ localIdeal o r = coneIdeal o r := by
  have hk := kernel_chain (T := 2*r+1) (by positivity) hr (by linarith) o
  constructor
  · intro hd
    refine le_antisymm (hk.1.trans hk.2) ?_
    intro x hx
    obtain ⟨f,hf,hd',he⟩ := hd x hx
    exact ⟨⟨f,hd',hf⟩,Subtype.ext he⟩
  · intro he x hx
    have hm : x ∈ localIdeal o r := he.symm ▸ (show x ∈ coneIdeal o r from hx)
    obtain ⟨g,rfl⟩ := hm
    exact ⟨g.val,g.property.2,g.property.1,rfl⟩

abbrev ReducedGlobal (hT : 0 < T) := KG T ⧸ LinearMap.ker (oneKG hT)
abbrev ReducedLocal (o : ST) (r : ℝ) := testD o r ⧸ coneIdeal o r

def toReduced (hT : 0 < T) (o : ST) (r : ℝ) : testD o r →ₗ[ℝ] ReducedGlobal hT :=
  (LinearMap.ker (oneKG hT)).mkQ.comp (toKG T o r)

theorem reduced_kernel (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    LinearMap.ker (toReduced hT o r) = coneIdeal o r := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.ker (oneKG hT))).trans (kernel_cone hT hr hs x)

def placeReduced (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    ReducedLocal o r →ₗ[ℝ] ReducedGlobal hT :=
  (coneIdeal o r).liftQ (toReduced hT o r) (reduced_kernel hT hr hs o).ge

theorem reduced_injective (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    Function.Injective (placeReduced hT hr hs o) :=
  (injection_criterion _ _ _).mpr (reduced_kernel hT hr hs o).le

def oneReduced (hT : 0 < T) : ReducedGlobal hT →ₗ[ℝ] One area :=
  (LinearMap.ker (oneKG hT)).liftQ (oneKG hT) le_rfl

theorem oneReduced_injective (hT : 0 < T) : Function.Injective (oneReduced hT) :=
  (injection_criterion _ _ _).mpr le_rfl

#print axioms kg_law
#print axioms oneKG_apply
#print axioms global_radical
#print axioms local_kg_comm
#print axioms kernel_cone
#print axioms place_iff
#print axioms kernel_chain
#print axioms division_exact
#print axioms division_iff
#print axioms reduced_kernel
#print axioms reduced_injective
#print axioms oneReduced_injective


/-- Restricting the global KG quotient to a diamond amounts to quotienting
    its test space by the pullback of the global equation ideal. -/
abbrev RestrictedKG (T : ℝ) (o : ST) (r : ℝ) :=
  testD o r ⧸ LinearMap.ker (toKG T o r)

def placeRestricted (T : ℝ) (o : ST) (r : ℝ) : RestrictedKG T o r →ₗ[ℝ] KG T :=
  (LinearMap.ker (toKG T o r)).liftQ (toKG T o r) le_rfl

theorem restricted_injective (T : ℝ) (o : ST) (r : ℝ) :
    Function.Injective (placeRestricted T o r) :=
  (injection_criterion _ _ _).mpr le_rfl

theorem global_nondegenerate (hT : 0 < T) (x : ReducedGlobal hT)
    (hx : ∀ y, comm (oneReduced hT) x y = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker (oneKG hT)) x
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((global_radical hT a).mp
    (fun y => hx (Submodule.Quotient.mk y)))

theorem local_nondegenerate (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T)
    (x : ReducedLocal o r)
    (hx : ∀ y, comm ((oneReduced hT).comp (placeReduced hT hr hs o)) x y = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (coneIdeal o r) x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (cone_is_radical hr a).mpr
  intro y
  exact (local_kg_comm hT hr hs a y).symm.trans (hx (Submodule.Quotient.mk y))

#print axioms restricted_injective
#print axioms global_nondegenerate
#print axioms local_nondegenerate
end Detector.Shell
end
