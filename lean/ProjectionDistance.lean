import ReturnDistance

/-!
# Theorem 4.2: full projective distinguishability of a pure state

Each representation of a normal state by a countable ensemble defines its
Born probability for an arbitrary orthogonal projection. For a pure reference,
the supremum over all projection tests equals the rank-one test distance.
This proof uses positive sums and projection geometry, with no spectral
decomposition of the difference of the two states.
-/
noncomputable section
open scoped ComplexInnerProductSpace
namespace Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} {p : ι → ℝ} {e : ι → H} {σ : H →L[ℂ] H} {ψ : H}

/-- An orthogonal projection, given by its bounded operator. -/
def OrthProj (P : H →L[ℂ] H) : Prop :=
  (∀ x, P (P x) = P x) ∧ ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫

/-- Event probabilities of the ensemble need not be finite sums. -/
def projectionTests (ψ : H) (p : ι → ℝ) (e : ι → H) : Set ℝ :=
  {r | ∃ P : H →L[ℂ] H, OrthProj P ∧ r = |‖P ψ‖^2 - ∑' i, p i * ‖P (e i)‖^2|}

variable {P : H →L[ℂ] H}

private theorem OrthProj.other (h : OrthProj P) : OrthProj (1 - P) := by
  constructor
  · intro x
    change (x-P x) - P (x-P x) = x - P x
    rw [map_sub,h.1,sub_self,sub_zero]
  · intro x y
    change ⟪x-P x,y⟫ = ⟪x,y-P y⟫
    rw [inner_sub_left,inner_sub_right,h.2]

private theorem OrthProj.pythagoras (h : OrthProj P) (v : H) :
    ‖P v‖^2 + ‖(1-P) v‖^2 = ‖v‖^2 := by
  have he : ⟪v,P v⟫ = ⟪P v,P v⟫ := by rw [h.2 v (P v),h.1]
  change ‖P v‖^2 + ‖v-P v‖^2 = _
  rw [norm_sub_sq (𝕜 := ℂ),he,inner_self_eq_norm_sq]
  ring

private theorem OrthProj.summable (h : OrthProj P) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1) :
    Summable fun i => p i * ‖P (e i)‖^2 := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (sq_nonneg _)) ?_ hs.summable
  intro i
  refine mul_le_of_le_one_right (hp i) ?_
  have hpy := h.pythagoras (e i)
  rw [he] at hpy
  linarith [sq_nonneg ‖(1-P) (e i)‖]

private theorem OrthProj.total (h : OrthProj P) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1) :
    (∑' i, p i * ‖P (e i)‖^2) + (∑' i, p i * ‖(1-P) (e i)‖^2) = 1 := by
  rw [← (h.summable hp hs he).tsum_add (h.other.summable hp hs he)]
  apply HasSum.tsum_eq
  apply hs.congr_fun
  intro i
  rw [← mul_add,h.pythagoras,he,one_pow,mul_one]

/-- Evaluation of the ensemble on a rank-one test. -/
theorem ensemble_test
    (hσ : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v))
    (v : H) : HasSum (fun i => p i * ‖⟪e i,v⟫‖^2) (⟪v,σ v⟫).re := by
  have ht := Complex.hasSum_re ((innerSL ℂ v).hasSum (hσ v))
  apply ht.congr_fun
  intro i
  rw [innerSL_apply,inner_smul_right,inner_smul_right,Complex.re_ofReal_mul,
    ← inner_conj_symm v (e i),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- Unit vector in the range of P attaining the pure input's event probability. -/
private theorem OrthProj.attain (h : OrthProj P) (hψ : P ψ ≠ 0) :
    ∃ u : H, ‖u‖ = 1 ∧ P u = u ∧ ‖⟪ψ,u⟫‖ = ‖P ψ‖ := by
  let u := (‖P ψ‖:ℂ)⁻¹ • P ψ
  have ht := norm_ne_zero_iff.mpr hψ
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ ht]
  have hpu : P u = u := by simp only [u,map_smul,h.1]
  have hsu : (‖P ψ‖:ℂ) • u = P ψ := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht) _
  refine ⟨u,hu,hpu,?_⟩
  calc
    _ = ‖⟪P ψ,u⟫‖ := by rw [h.2,hpu]
    _ = ‖⟪(‖P ψ‖:ℂ) • u,u⟫‖ := by rw [hsu]
    _ = _ := by
      rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,hu]
      simp

private theorem OrthProj.one_sided (h : OrthProj P) (ψ : H) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (hσ : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v)) :
    ‖P ψ‖^2 - (∑' i, p i * ‖P (e i)‖^2) ≤ distance ψ σ := by
  by_cases hzero : P ψ = 0
  · have hn : 0 ≤ distance ψ σ := (abs_nonneg _).trans (test_le ψ σ 0 (by simp))
    have hsum : 0 ≤ ∑' i, p i * ‖P (e i)‖^2 :=
      tsum_nonneg fun i => mul_nonneg (hp i) (sq_nonneg _)
    rw [hzero,norm_zero]
    linarith
  obtain ⟨u,hu,hpu,hat⟩ := h.attain hzero
  have hle : (⟪u,σ u⟫).re ≤ ∑' i, p i * ‖P (e i)‖^2 := by
    rw [← (ensemble_test hσ u).tsum_eq]
    refine Summable.tsum_le_tsum ?_ (ensemble_test hσ u).summable (h.summable hp hs he)
    intro i
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hp i)
    have hv := norm_inner_le_norm (𝕜 := ℂ) (P (e i)) u
    rwa [h.2,hpu,hu,mul_one] at hv
  have hk := (abs_le.mp (test_le ψ σ u hu.le)).2
  rw [hat] at hk
  exact (sub_le_sub_left hle _).trans hk

/-- Every orthogonal projection, including those of infinite rank, satisfies
the bound by the rank-one test distance. The complementary projection controls
the negative difference of probabilities. -/
theorem projected_le (hψ : ‖ψ‖ = 1) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (hσ : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v))
    (h : OrthProj P) :
    |‖P ψ‖^2 - (∑' i, p i * ‖P (e i)‖^2)| ≤ distance ψ σ := by
  refine abs_le.mpr ⟨?_,h.one_sided ψ hp hs he hσ⟩
  have hpy := h.pythagoras ψ
  rw [hψ] at hpy
  linarith [h.other.one_sided ψ hp hs he hσ, h.total hp hs he]

/-- A unit test is a genuine projection measurement. -/
private theorem unit_mem
    (hσ : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v))
    {u : H} (hu : ‖u‖ = 1) :
    |‖⟪ψ,u⟫‖^2 - (⟪u,σ u⟫).re| ∈ projectionTests ψ p e := by
  let Q : H →L[ℂ] H := (innerSL ℂ u).smulRight u
  have happ (v : H) : Q v = ⟪u,v⟫ • u := rfl
  have hnorm (v : H) : ‖Q v‖ = ‖⟪v,u⟫‖ := by
    rw [happ,norm_smul,hu,mul_one,norm_inner_symm (𝕜 := ℂ)]
  refine ⟨Q,⟨?_,?_⟩,?_⟩
  · intro x
    rw [happ,happ,inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
    simp
  · intro x y
    rw [happ,happ,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
  · simp only [hnorm,(ensemble_test hσ u).tsum_eq]

/-- The common value is independent of the chosen normal-state ensemble. -/
theorem projection_distance (hψ : ‖ψ‖ = 1) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (hσ : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v)) :
    distance ψ σ = sSup (projectionTests ψ p e) := by
  have hub : ∀ r ∈ projectionTests ψ p e, r ≤ distance ψ σ := by
    rintro _ ⟨P,hP,rfl⟩
    exact projected_le hψ hp hs he hσ hP
  have hzero : (0:ℝ) ∈ projectionTests ψ p e := by
    refine ⟨0,⟨?_,?_⟩,?_⟩ <;> simp
  have hb : BddAbove (projectionTests ψ p e) := ⟨_,hub⟩
  refine le_antisymm (distance_le ?_) (csSup_le ⟨_,hzero⟩ hub)
  intro v hv
  by_cases hz : v = 0
  · simpa [hz] using le_csSup hb hzero
  let u := (‖v‖:ℂ)⁻¹ • v
  have ht := norm_ne_zero_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ ht]
  have heq : (‖v‖:ℂ) • u = v := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht) _
  have h1 : ‖⟪ψ,v⟫‖ = ‖v‖ * ‖⟪ψ,u⟫‖ := by
    calc
      _ = ‖⟪ψ,(‖v‖:ℂ) • u⟫‖ := by rw [heq]
      _ = _ := by rw [inner_smul_right,norm_mul,Complex.norm_real,norm_norm]
  have h2 : (⟪v,σ v⟫).re = ‖v‖^2 * (⟪u,σ u⟫).re := by
    calc
      _ = (⟪(‖v‖:ℂ) • u,σ ((‖v‖:ℂ) • u)⟫).re := by rw [heq]
      _ = _ := by
        rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
          Complex.re_ofReal_mul,Complex.re_ofReal_mul,pow_two,mul_assoc]
  rw [h1,h2,mul_pow,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hs2 : ‖v‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2
  exact (mul_le_of_le_one_left (abs_nonneg _) hs2).trans (le_csSup hb (unit_mem hσ hu))

#print axioms ensemble_test
#print axioms projected_le
#print axioms projection_distance

end Detector.Return
end
