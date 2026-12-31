import ProjectionSetsRamps

/-! Borel generation for a class of functions containing continuous
functions and stable under subtraction, multiplication and bounded
sequential pointwise limits. Only limits bounded by one are used. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem borel_indicator (P : (X → ℂ) → Prop)
    (hcont : ∀ g : C(X,ℂ), P g)
    (hsub : ∀ {f g}, P f → P g → P (fun z => f z - g z))
    (hmul : ∀ {f g}, P f → P g → P (fun z => f z * g z))
    (hlim : ∀ {g : ℕ → X → ℂ} {f : X → ℂ}, (∀ n, P (g n)) →
      (∀ n z, ‖g n z‖ ≤ 1) →
      (∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z))) → P f)
    (s : Set X) (hs : MeasurableSet s) :
    P (s.indicator (fun _ => (1:ℂ))) := by
  let Q := fun t : Set X => P (t.indicator (fun _ => (1:ℂ)))
  have h1 : P (fun _ => (1:ℂ)) := hcont 1
  have h0 : Q ∅ := by
    have h : P (fun _ => (0:ℂ)) := hcont 0
    simpa [Q,Set.indicator] using h
  have hc (t : Set X) (ht : Q t) : Q tᶜ := by
    have he : tᶜ.indicator (fun _ => (1:ℂ)) =
        (fun z => 1 - t.indicator (fun _ => (1:ℂ)) z) := by
      funext z
      by_cases h : z ∈ t <;> simp [Set.indicator,h]
    unfold Q
    rw [he]
    exact hsub h1 ht
  have hu (t u : Set X) (ht : Q t) (hu : Q u) : Q (t ∪ u) := by
    have he : (t ∪ u).indicator (fun _ => (1:ℂ)) =
        (fun z => 1 - tᶜ.indicator (fun _ => (1:ℂ)) z *
          uᶜ.indicator (fun _ => (1:ℂ)) z) := by
      funext z
      by_cases h : z ∈ t <;> by_cases k : z ∈ u <;> simp [Set.indicator,h,k]
    unfold Q
    rw [he]
    exact hsub h1 (hmul (hc t ht) (hc u hu))
  rw [BorelSpace.measurable_eq (α := X)] at hs
  change MeasurableSpace.GenerateMeasurable {t : Set X | IsOpen t} s at hs
  change Q s
  induction hs with
  | basic t ht =>
    obtain ⟨g,hb,hf⟩ := indicator_ramps t ht
    exact hlim (g := fun n => g n) (fun n => hcont (g n)) hb hf
  | empty => exact h0
  | compl t _ ih => exact hc t ih
  | iUnion t _ ih =>
    have hl (n : ℕ) : Q (initialUnion t n) := by
      induction n with
      | zero =>
        have he : initialUnion t 0 = ∅ := by ext z; simp [initialUnion]
        rw [he]
        exact h0
      | succ n h =>
        rw [initialUnion_succ]
        exact hu _ _ h (ih n)
    refine hlim (g := fun n => (initialUnion t n).indicator (fun _ => (1:ℂ)))
      hl ?_ (initialUnion_limit t)
    intro n z
    by_cases h : z ∈ initialUnion t n <;> simp [Set.indicator,h]

#print axioms borel_indicator
end Detector.Spectral
