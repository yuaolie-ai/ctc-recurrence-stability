import Complete42

/-! Sequential compactness of the image of the unit ball, allowing
limits in the ambient space. -/
open Filter Topology
namespace Detector.Return

def SeqCompactOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : Prop :=
  ∀ x : ℕ → H, (∀ n, ‖x n‖ ≤ 1) →
    ∃ (y : H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => A (x (φ n))) atTop (𝓝 y)

#print axioms SeqCompactOp
end Detector.Return
