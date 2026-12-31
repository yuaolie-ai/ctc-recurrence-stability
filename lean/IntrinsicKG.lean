import RetardedInverse

/-! The literal local field-equation quotient, without analytic hypotheses.
    Both choices of global algebra are included. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Detector.Shell

variable {T r : ℝ} {o : ST}

theorem diamond_division (o : ST) (r : ℝ) : DiamondDivision o r :=
  division_from_kirchhoff (slice_formula o r) (retarded_inverse o r)

theorem diamond_radical (hr : 0 < r) (o : ST) : localIdeal o r = coneIdeal o r :=
  (division_iff hr o).mp (diamond_division o r)

theorem local_exact (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    LocalExact T o r :=
  division_exact hT hr hs (diamond_division o r)

theorem diamond_kernel (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    LinearMap.ker (toKG T o r) = localIdeal o r := by
  obtain ⟨h₁,h₂⟩ := kernel_chain hT hr hs o
  exact le_antisymm (h₂.trans (diamond_radical hr o).ge) h₁

theorem intrinsic_nondegenerate (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T)
    (x : LocalKG o r)
    (hx : ∀ y, comm ((oneKG hT).comp (place T o r)) x y = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (localIdeal o r) x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [diamond_radical hr o]
  apply (cone_is_radical hr a).mpr
  intro y
  exact (local_kg_comm hT hr hs a y).symm.trans (hx (Submodule.Quotient.mk y))

/-- The local form and generators are the intrinsic ones, see phase_kg. -/
theorem intrinsic_faithful (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    Weyl.Cocycle.Embeds (localCCR hT o r) (globalCCR hT) (place T o r).toAddMonoidHom :=
  (kg_faithful_iff hT o r).mpr (local_exact hT hr hs o)

theorem intrinsic_faithful_reduced (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    Weyl.Cocycle.Embeds (localCCR hT o r) (globalRed hT) (kgToRed hT o r).toAddMonoidHom :=
  (kg_to_reduced_iff hT hr hs o).mpr (diamond_division o r)

#print axioms diamond_division
#print axioms diamond_radical
#print axioms local_exact
#print axioms diamond_kernel
#print axioms intrinsic_nondegenerate
#print axioms intrinsic_faithful
#print axioms intrinsic_faithful_reduced


/-- For the usual open diamond, place the closed support strictly inside.
    The condition is equivalent to fitting in a smaller concentric diamond. -/
def interiorD (o : ST) (r : ℝ) : Submodule ℝ (testD o r) where
  carrier := {x | ∃ s, s < r ∧ InDiamond o s x.val}
  zero_mem' := by
    refine ⟨r-1, by linarith, fun y hy => ?_⟩
    exact (hy rfl).elim
  add_mem' := by
    rintro x z ⟨s,hs,hx⟩ ⟨t,ht,hz⟩
    refine ⟨max s t,max_lt hs ht,fun y hy => ?_⟩
    change x.val y + z.val y ≠ 0 at hy
    by_cases h : x.val y = 0
    · exact (hz y (fun h' => hy (by rw [h,h',add_zero]))).trans_le (le_max_right _ _)
    · exact (hx y h).trans_le (le_max_left _ _)
  smul_mem' := by
    rintro c x ⟨s,hs,hx⟩
    refine ⟨s,hs,fun y hy => hx y (fun h => hy ?_)⟩
    change c • x.val y = 0
    rw [h,smul_zero]

theorem mem_interiorD (hr : 0 < r) (x : testD o r) :
    x ∈ interiorD o r ↔ ∃ s, 0 < s ∧ s < r ∧ InDiamond o s x.val := by
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨t,ht,htr⟩ := exists_between (max_lt hr hs)
    exact ⟨t,(le_max_left _ _).trans_lt ht,
      htr,fun y hy => (hx y hy).trans ((le_max_right _ _).trans_lt ht)⟩
  · rintro ⟨s,_,hs,hx⟩
    exact ⟨s,hs,hx⟩

theorem interiorD_iff_tsupport (hr : 0 < r) (x : testD o r) :
    x ∈ interiorD o r ↔ ∀ y ∈ tsupport (⇑x.val),
      |y 0 - o 0| + ‖spatial y - spatial o‖ < r := by
  let d : ST → ℝ := fun y => |y 0 - o 0| + ‖spatial y - spatial o‖
  have hc : Continuous d := ((time_cont 0).sub continuous_const).abs.add
    (continuous_spatial.sub continuous_const).norm
  rw [mem_interiorD hr]
  constructor
  · rintro ⟨s,_,hs,hx⟩
    have hb : tsupport (⇑x.val) ⊆ {y | d y ≤ s} :=
      closure_minimal (fun y hy => (hx y hy).le) (isClosed_le hc continuous_const)
    exact fun _ hy => (show d _ ≤ s from hb hy).trans_lt hs
  · intro h
    have hk : IsCompact (tsupport (⇑x.val)) := diamond_compact x.property.1
    by_cases he : (tsupport (⇑x.val)).Nonempty
    · obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn he hc.continuousOn
      obtain ⟨s,hs,hsr⟩ := exists_between (max_lt hr (h z hz))
      exact ⟨s,(le_max_left _ _).trans_lt hs,hsr,fun y hy =>
        (hm (subset_tsupport _ hy)).trans_lt ((le_max_right _ _).trans_lt hs)⟩
    · obtain ⟨s,hs,hsr⟩ := exists_between hr
      exact ⟨s,hs,hsr,fun y hy => (he ⟨y,subset_tsupport _ hy⟩).elim⟩

theorem kg_interiorD {x : testD o r} (hx : x ∈ interiorD o r) :
    localKGLinear o r x ∈ interiorD o r := by
  obtain ⟨s,hs,h⟩ := hx
  exact ⟨s,hs,(kg_local (f := x.val) (o := o) (r := s) ⟨h,x.property.2⟩).1⟩

#print axioms interiorD_iff_tsupport
#print axioms kg_interiorD


set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

abbrev InnerTest (o : ST) (r : ℝ) := ↥(interiorD o r)

def openWave (o : ST) (r : ℝ) : InnerTest o r →ₗ[ℝ] InnerTest o r :=
  (localKGLinear o r).restrict (fun _ hx => kg_interiorD hx)

abbrev OpenKG (o : ST) (r : ℝ) := InnerTest o r ⧸ LinearMap.range (openWave o r)

def openToKG (T : ℝ) (o : ST) (r : ℝ) : InnerTest o r →ₗ[ℝ] KG T :=
  (toKG T o r).comp (interiorD o r).subtype

theorem open_law (T : ℝ) (o : ST) (r : ℝ) :
    LinearMap.range (openWave o r) ≤ LinearMap.ker (openToKG T o r) := by
  rintro _ ⟨x,rfl⟩
  exact kg_law T x.val

def openPlace (T : ℝ) (o : ST) (r : ℝ) : OpenKG o r →ₗ[ℝ] KG T :=
  (LinearMap.range (openWave o r)).liftQ (openToKG T o r) (open_law T o r)

def openToRed (hT : 0 < T) (o : ST) (r : ℝ) : OpenKG o r →ₗ[ℝ] ReducedGlobal hT :=
  (LinearMap.ker (oneKG hT)).mkQ.comp (openPlace T o r)

theorem open_division (x : InnerTest o r) (hx : FullConeZero x.val.val) :
    x ∈ LinearMap.range (openWave o r) := by
  obtain ⟨s,hs,hx'⟩ := x.property
  let y : testD o s := ⟨x.val.val,hx',x.val.property.2⟩
  obtain ⟨g,hg,hd,he⟩ := diamond_division o s y hx
  let z : testD o r := ⟨g,fun v hv => (hd v hv).trans hs,hg⟩
  exact ⟨⟨z,s,hs,hd⟩,Subtype.ext (Subtype.ext he)⟩

theorem open_kernel (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    LinearMap.ker (openToKG T o r) = LinearMap.range (openWave o r) := by
  refine le_antisymm ?_ (open_law _ _ _)
  intro x hx
  apply open_division
  apply (kernel_cone hT hr hs x.val).mp
  change toKG T o r x.val = 0 at hx
  rw [hx,map_zero]

theorem open_one_inj (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    Function.Injective ((oneKG hT).comp (openPlace T o r)) := by
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (openWave o r)) x
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (open_division a ((kernel_cone hT hr hs a.val).mp hx))

def openCCR (hT : 0 < T) (o : ST) (r : ℝ) : Weyl.Cocycle (OpenKG o r) :=
  weylPhase ((oneKG hT).comp (openPlace T o r))

theorem open_phase (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (x y : InnerTest o r) :
    (openCCR hT o r).phase (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      multiplier (minkForm o r) x.val y.val :=
  local_multiplier hT hr hs x.val y.val

theorem open_nondegenerate (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T)
    (x : OpenKG o r) (hx : ∀ y, comm ((oneKG hT).comp (openPlace T o r)) x y = 0) :
    x = 0 := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (openWave o r)) x
  let b : testD o r := ⟨derivAt 0 a.val.val,deriv_local a.val.property 0⟩
  have hb : b ∈ interiorD o r := by
    obtain ⟨s,hs,h⟩ := a.property
    exact ⟨s,hs,deriv_diamond 0 h⟩
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply open_division
  apply (kernel_cone hT hr hs a.val).mp
  exact energy_detects_vector hT a.val.val
    (hx (Submodule.Quotient.mk (⟨b,hb⟩ : InnerTest o r)))

theorem open_faithful (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    Weyl.Cocycle.Embeds (openCCR hT o r) (globalCCR hT) (openPlace T o r).toAddMonoidHom :=
  (Weyl.Cocycle.embeds_iff _ _ _ (fun _ _ => rfl)).mpr
    ((injection_criterion _ _ (open_law T o r)).mpr (open_kernel hT hr hs o).le)

theorem open_reduced_faithful (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    Weyl.Cocycle.Embeds (openCCR hT o r) (globalRed hT) (openToRed hT o r).toAddMonoidHom := by
  refine (Weyl.Cocycle.embeds_iff _ _ _ (fun _ _ => rfl)).mpr ?_
  intro x y he
  apply open_one_inj hT hr hs o
  exact congrArg (oneReduced hT) he

#print axioms open_division
#print axioms open_kernel
#print axioms open_one_inj
#print axioms open_phase
#print axioms open_nondegenerate
#print axioms open_faithful
#print axioms open_reduced_faithful


open scoped ContDiff ComplexConjugate

/-- The underlying functions are precisely the real smooth functions
    with compact support in the chosen open diamond of the cover. -/
theorem open_test_iff (hr : 0 < r) (g : ST → ℂ) :
    (∃ x : InnerTest o r, ⇑x.val.val = g) ↔
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ y, conj (g y) = g y) ∧
        ∀ y ∈ tsupport g, |y 0 - o 0| + ‖spatial y - spatial o‖ < r := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.val.smooth',diamond_compact x.val.property.1,x.val.property.2,
      (interiorD_iff_tsupport hr x.val).mp x.property⟩
  · rintro ⟨hc,hk,he,hd⟩
    let x : testD o r := ⟨testOfCompact g hc hk, fun y hy => hd y (subset_tsupport _ hy), he⟩
    exact ⟨⟨x,(interiorD_iff_tsupport hr x).mpr hd⟩,rfl⟩

#print axioms open_test_iff

/-- All analytic and algebraic results for a given period. -/
structure IntrinsicLocality {T : ℝ} (hT : 0 < T) : Prop where
  vacuum : LocalVacuum hT
  slice : ∀ o r, SliceFormula o r
  inverse : ∀ o r, RetardedInverse o r
  kernel : ∀ o r, 0 < r → 2*r < T →
    LinearMap.ker (toKG T o r) = localIdeal o r ∧ localIdeal o r = coneIdeal o r
  intrinsic : ∀ o r, 0 < r → 2*r < T →
    Weyl.Cocycle.Embeds (localCCR hT o r) (globalCCR hT) (place T o r).toAddMonoidHom
  phase : ∀ o r, 0 < r → 2*r < T → ∀ x y : InnerTest o r,
    (openCCR hT o r).phase (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      multiplier (minkForm o r) x.val y.val
  compact : ∀ o r, 0 < r → 2*r < T →
    Weyl.Cocycle.Embeds (openCCR hT o r) (globalCCR hT) (openPlace T o r).toAddMonoidHom
  compactReduced : ∀ o r, 0 < r → 2*r < T →
    Weyl.Cocycle.Embeds (openCCR hT o r) (globalRed hT) (openToRed hT o r).toAddMonoidHom

theorem intrinsic_locality (hT : 0 < T) : IntrinsicLocality hT where
  vacuum := localVacuum hT
  slice := slice_formula
  inverse := retarded_inverse
  kernel o _ hr hs := ⟨diamond_kernel hT hr hs o,diamond_radical hr o⟩
  intrinsic o _ hr hs := intrinsic_faithful hT hr hs o
  phase _ _ hr hs := open_phase hT hr hs
  compact o _ hr hs := open_faithful hT hr hs o
  compactReduced o _ hr hs := open_reduced_faithful hT hr hs o

#print axioms intrinsic_locality
end Detector.Shell
end
