import AllTimeDyson

/-! Two-time evolution for arbitrary real endpoints. The finite-particle
series start at the chosen initial time, including reversed intervals.
The propagators and their inverses converge strongly on the whole space. -/
open Filter Topology
noncomputable section
namespace Detector.ParticleData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  {B : ℝ} (D : ParticleData H B)

structure IsInterval (s t : ℝ) (U : H ≃ₗᵢ[ℂ] H) : Prop where
  forward : ∀ {m x}, D.P m x = x → HasSum (fun k => D.coeff s k x t) (U x)
  backward : ∀ {m x}, D.P m x = x → HasSum (fun k => D.coeff t k x s) (U.symm x)
  cutoffs : ∃ V : ℕ → H ≃ₗᵢ[ℂ] H,
    (∀ M x, HasSum (fun k => dysonCoeff (D.C M) s k x t) (V M x)) ∧
    (∀ M x, HasSum (fun k => dysonCoeff (D.C M) t k x s) ((V M).symm x)) ∧
    (∀ x, Tendsto (fun M => V M x) atTop (𝓝 (U x))) ∧
    (∀ x, Tendsto (fun M => (V M).symm x) atTop (𝓝 (U.symm x)))

theorem interval_unique {s t : ℝ} {U V : H ≃ₗᵢ[ℂ] H}
    (hu : D.IsInterval s t U) (hv : D.IsInterval s t V) : U = V := by
  obtain ⟨M,hm,_,hmu,_⟩ := hu.cutoffs
  obtain ⟨N,hn,_,hnv,_⟩ := hv.cutoffs
  ext x
  exact tendsto_nhds_unique ((hmu x).congr fun k => (hm k x).unique (hn k x)) (hnv x)

omit [NormedSpace ℝ H] in
private theorem strong_trans {U V : ℕ → H ≃ₗᵢ[ℂ] H} {u v : H ≃ₗᵢ[ℂ] H}
    (hu : ∀ x, Tendsto (fun m => U m x) atTop (𝓝 (u x)))
    (hv : ∀ x, Tendsto (fun m => V m x) atTop (𝓝 (v x))) (x : H) :
    Tendsto (fun m => V m (U m x)) atTop (𝓝 (v (u x))) := by
  apply (hv (u x)).congr_dist
  have h (m : ℕ) : dist (V m (u x)) (V m (U m x)) = dist (U m x) (u x) :=
    ((V m).isometry.dist_eq _ _).trans (dist_comm _ _)
  simpa only [h] using tendsto_iff_dist_tendsto_zero.mp (hu x)

variable [CompleteSpace H] [SMulCommClass ℝ ℂ H]

/-- Factorization with an arbitrary base time at fixed cutoff. -/
private theorem cut_interval (M : ℕ) {s t : ℝ} {U V : H ≃ₗᵢ[ℂ] H}
    (hu : ∀ x, HasSum (fun k => dysonCoeff (D.C M) 0 k x s) (U x))
    (hv : ∀ x, HasSum (fun k => dysonCoeff (D.C M) 0 k x t) (V x)) (x : H) :
    HasSum (fun k => dysonCoeff (D.C M) s k x t) (V (U.symm x)) := by
  obtain ⟨_,hb⟩ := D.bounded M
  let f := fun r => dysonEvolution (D.continuous M) hb s r x
  let g := fun r => D.cut_evo M r (U.symm x)
  have df (r : ℝ) : HasDerivAt f (D.C M r (f r)) r :=
    dyson_deriv (D.continuous M) hb s x r
  have hn := skew_norm_all (D.C M) (D.compressed_skew M) (fun r => f r - g r)
    (by
      intro r
      rw [map_sub]
      exact (df r).sub (D.cut_deriv M (U.symm x) r))
  have hfs : f s = x := dysonEvolution_base _ _ _ _
  have hgs : g s = x := (hu (U.symm x)).tsum_eq.trans (U.apply_symm_apply x)
  have hgt : g t = V (U.symm x) := (hv (U.symm x)).tsum_eq
  have ht : f t = V (U.symm x) := by
    simpa only [hfs,hgs,hgt,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] using
      (hn t).trans (hn s).symm
  rw [← ht]
  exact (dysonCoeff_summable hb s x t).hasSum

theorem interval_of_endpoints {s t : ℝ} {U V : H ≃ₗᵢ[ℂ] H}
    (hu : D.IsEvolution s U) (hv : D.IsEvolution t V) :
    D.IsInterval s t (U.symm.trans V) := by
  obtain ⟨L,hl,_,hlu,hli⟩ := hu.cutoffs
  obtain ⟨R,hr,_,hrv,hri⟩ := hv.cutoffs
  let C := fun m => (L m).symm.trans (R m)
  have hf (m : ℕ) (x : H) :
      HasSum (fun k => dysonCoeff (D.C m) s k x t) (C m x) :=
    D.cut_interval m (hl m) (hr m) x
  have hb (m : ℕ) (x : H) :
      HasSum (fun k => dysonCoeff (D.C m) t k x s) ((C m).symm x) :=
    D.cut_interval m (hr m) (hl m) x
  have hfw (x : H) : Tendsto (fun m => C m x) atTop (𝓝 ((U.symm.trans V) x)) :=
    strong_trans (U := fun m => (L m).symm) (u := U.symm) hli hrv x
  have hbw (x : H) :
      Tendsto (fun m => (C m).symm x) atTop (𝓝 ((U.symm.trans V).symm x)) :=
    strong_trans (U := fun m => (R m).symm) (u := V.symm) hri hlu x
  refine ⟨?_,?_,C,hf,hb,hfw,hbw⟩
  · intro m x hx
    rw [tendsto_nhds_unique (hfw x) (D.core_limit hx s t (fun n => C n x) (fun n => hf n x))]
    exact (D.absolute hx s t).of_norm.hasSum
  · intro m x hx
    rw [tendsto_nhds_unique (hbw x)
      (D.core_limit hx t s (fun n => (C n).symm x) (fun n => hb n x))]
    exact (D.absolute hx t s).of_norm.hasSum

theorem interval {W : ℝ → H ≃ₗᵢ[ℂ] H} (hW : ∀ t, D.IsEvolution t (W t)) (s t : ℝ) :
    D.IsInterval s t ((W s).symm.trans (W t)) :=
  D.interval_of_endpoints (hW s) (hW t)


/-- Composition holds for any three real times in any order, independently
of how the two interval propagators were selected. -/
theorem interval_trans {s t u : ℝ} {U V : H ≃ₗᵢ[ℂ] H}
    (hu : D.IsInterval s t U) (hv : D.IsInterval t u V) :
    D.IsInterval s u (U.trans V) := by
  choose W hW using D.dyson_all
  rw [D.interval_unique hu (D.interval hW s t),D.interval_unique hv (D.interval hW t u)]
  convert D.interval hW s u using 1
  ext x
  simp

#print axioms interval_trans
#print axioms interval_unique
#print axioms interval_of_endpoints
#print axioms interval
end Detector.ParticleData
