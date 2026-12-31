import GraphInverse
import GraphChart

/-! Removal of the singular parameter from an isolated, possibly
infinitely degenerate shell. The bounded maps J and A model the domain
coordinate and V ∘ J, respectively. -/
noncomputable section
open Filter Topology
open scoped ComplexInnerProductSpace
namespace Detector.Branch
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Undo the division by the coupling in the P equation, without any
division by c in the resulting equality. -/
theorem restore {P : H →L[ℂ] H} (hP : ∀ v, P (P v) = P v) {ω : ℂ} (hw : ω ≠ 0)
    {c : ℂ} {u v : H}
    (he : u - P u + P v + c • (ω⁻¹ • (v - P v)) = 0) :
    ω • (u - P u) + c • v = 0 := by
  have hp := congrArg P he
  simp only [map_add,map_sub,map_smul,hP,sub_self,zero_add,smul_zero,add_zero,map_zero] at hp
  rw [hp,add_zero,sub_zero] at he
  have hh := congrArg (fun z : H => ω • z) he
  simpa only [smul_add,smul_comm ω c,smul_inv_smul₀ hw,smul_zero] using hh

namespace Axis
variable {P A J : H →L[ℂ] H} {x y : H} {s : ℂ} (h : Axis P A x y s)
include h

theorem equation (hJ : ∀ v, P (J v) = P v)
    {D : H →L[ℂ] H} {l : H →L[ℂ] ℂ}
    (hd : ∀ z, (D z - P (D z)) + P (A (D z)) - s • P (D z) - l z • x = z)
    (z : H) :
    let u := x + D z
    let v := A u - (s + l z) • J u
    u - P u + P v = z - l z • P (D z) := by
  dsimp only
  rw [map_sub,map_smul,hJ,map_add P,map_add A,map_add P,h.px,h.action,add_smul,smul_add,
    smul_add]
  exact (show _ = (D z - P (D z) + P (A (D z)) - s • P (D z) - l z • x) - l z • P (D z) by abel).trans (by rw [hd])

theorem lift [CompleteSpace H] (hJ : ∀ v, P (J v) = P v) (hX : J x = x)
    {ω : ℂ} (hw : ω ≠ 0) :
    ∃ (u : ℂ → H) (E : ℂ → ℂ),
      AnalyticAt ℂ u 0 ∧ u 0 = x ∧ AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧ HasDerivAt E s 0 ∧
      AnalyticAt ℂ (fun c => J (u c)) 0 ∧
      ∀ᶠ c in 𝓝 (0:ℂ), J (u c) ≠ 0 ∧
        ω • (u c - P (u c)) + c • A (u c) = E c • J (u c) := by
  obtain ⟨D,l,hd⟩ := h.chart
  let X : H → H := fun z => x + D z
  let S : H → ℂ := fun z => s + l z
  let R : H → H := fun z => A (X z) - S z • J (X z)
  let Q := ω⁻¹ • (ContinuousLinearMap.id ℂ H - P)
  have hX₀ : AnalyticAt ℂ X 0 := analyticAt_const.add (D.analyticAt _)
  have hS₀ : AnalyticAt ℂ S 0 := analyticAt_const.add (l.analyticAt _)
  have hR : AnalyticAt ℂ R 0 := ((A.analyticAt _).comp hX₀).sub
    (hS₀.smul ((J.analyticAt _).comp hX₀))
  obtain ⟨z,hz,hz0,he⟩ := implicit_zero l (P.comp D) ((Q.analyticAt _).comp hR)
  let u : ℂ → H := X ∘ z
  let E : ℂ → ℂ := fun c => c * S (z c)
  have hu : AnalyticAt ℂ u 0 := (show AnalyticAt ℂ X (z 0) by rw [hz0]; exact hX₀).comp hz
  have hs : AnalyticAt ℂ (S ∘ z) 0 :=
    (show AnalyticAt ℂ S (z 0) by rw [hz0]; exact hS₀).comp hz
  have hu0 : u 0 = x := by simp [u,X,hz0]
  have hj := (J.analyticAt _).comp hu
  have hne : J (u 0) ≠ 0 := by
    rw [hu0,hX]
    exact norm_ne_zero_iff.mp (by rw [h.nx]; norm_num)
  refine ⟨u,E,hu,hu0,analyticAt_id.mul hs,by simp [E],?_,hj,?_⟩
  · have ht := (hasDerivAt_id' (0:ℂ)).mul hs.differentiableAt.hasDerivAt
    simpa [S,hz0,Function.comp_def,E] using ht
  · filter_upwards [he,hj.continuousAt.eventually_ne hne] with c hc hnc
    refine ⟨hnc,?_⟩
    have hh : u c - P (u c) + P (R (z c)) + c • (ω⁻¹ • (R (z c) - P (R (z c)))) = 0 := by
      rw [show u c - P (u c) + P (R (z c)) = z c - l (z c) • P (D (z c)) from
        h.equation hJ hd (z c)]
      exact hc
    have ht := restore h.idem hw hh
    change ω • (u c - P (u c)) + c • (A (u c) - S (z c) • J (u c)) = 0 at ht
    rw [smul_sub c,← add_sub_assoc,smul_smul] at ht
    exact sub_eq_zero.mp ht

#print axioms restore
#print axioms equation
#print axioms lift
end Axis
end Detector.Branch
