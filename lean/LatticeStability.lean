import VectorLattice
import StoneDichotomy
import ReturnNull

/-! Combine the graph spectral criterion with the affine-family theorem.
There is no choice of dynamics in the statement about the set of spectra. -/

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Detector.Generator Detector.Stone
variable {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

open Detector.General.Affine Detector.General.AnalyticEndpoint
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

def latticeSet (K : H → H → Prop) (J : A →L[ℝ] (H →L[ℂ] H)) (T : ℝ) : Set A :=
  {p | ∃ θ, spec (fun x y => K x (y - J p x)) ⊆ grid T θ}

theorem lattice_set_eq (J : A →L[ℝ] (H →L[ℂ] H)) {T : ℝ} (ht : 0 < T)
    {V : A → ℝ → H ≃ₗᵢ[ℂ] H} (hv : ∀ p, Autonomous (fun x y => K x (y-J p x)) (V p)) :
    latticeSet K J T = {p | AllReturns (endpoint V (LinearIsometryEquiv.refl ℂ H) T) p} := by
  ext p
  exact (scalar_iff_grid (hv p) ht).symm

theorem lattice_dichotomy (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0)
    (J : A →L[ℝ] (H →L[ℂ] H)) (hs : ∀ p x y, ⟪x,J p y⟫ = ⟪J p x,y⟫)
    {T : ℝ} (ht : 0 < T) :
    latticeSet K J T = Set.univ ∨
    (IsClosed (latticeSet K J T) ∧ interior (latticeSet K J T) = ∅ ∧
      IsOpen (latticeSet K J T)ᶜ ∧ Dense (latticeSet K J T)ᶜ) := by
  obtain ⟨V,⟨hv,_,_,_,h⟩,_⟩ := stone_family hk hu J hs (LinearIsometryEquiv.refl ℂ H) T
  rw [lattice_set_eq J ht hv]
  rcases h with h | ⟨hc,hi,_⟩
  · exact Or.inl (Set.eq_univ_of_forall h)
  · exact Or.inr ⟨hc,hi,hc.isOpen_compl,by
      rw [dense_iff_closure_eq,closure_compl,hi,Set.compl_empty]⟩

theorem lattice_null [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
    (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0)
    (J : A →L[ℝ] (H →L[ℂ] H)) (hs : ∀ p x y, ⟪x,J p y⟫ = ⟪J p x,y⟫)
    {T : ℝ} (ht : 0 < T) (μ : Measure A) [μ.IsAddHaarMeasure] [SFinite μ]
    {w : A} (hw : w ∉ latticeSet K J T) : μ (latticeSet K J T) = 0 := by
  obtain ⟨U,hU,_⟩ := stone hk hu
  obtain ⟨V,hV,_⟩ := stone_perturb hk hu J hs
  have hd := Detector.General.Affine.dense_domain hU
  rw [lattice_set_eq J ht hV] at hw ⊢
  let S := LinearIsometryEquiv.refl ℂ H
  exact (null_returns μ (endpoint V S T) (fun x => S.continuous.comp (strong hd hV x T))
    (line_analytic hd hV S T) (w := w) hw).1

#print axioms lattice_null
#print axioms lattice_set_eq
#print axioms lattice_dichotomy
end Detector.Spectral
