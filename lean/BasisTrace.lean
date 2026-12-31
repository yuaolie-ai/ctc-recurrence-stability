import TraceSum

/-! The diagonal in every Hilbert basis of a countable ensemble state
is nonnegative and has sum one. The basis need not be countable. -/
noncomputable section
open scoped ComplexInnerProductSpace
namespace Detector.Return

theorem exchange_nonnegative {α β : Type*} {f : α → β → ℝ} {p : α → ℝ} {q : β → ℝ}
    {r : ℝ} (hn : ∀ i j, 0 ≤ f i j) (hr : ∀ i, HasSum (f i) (p i))
    (hc : ∀ j, HasSum (fun i => f i j) (q j)) (hs : HasSum p r) : HasSum q r := by
  have hp : (fun i => ∑' j, f i j) = p := funext fun i => (hr i).tsum_eq
  have hq : (fun j => ∑' i, f i j) = q := funext fun j => (hc j).tsum_eq
  have h : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun a => hn a.1 a.2)).2 ⟨fun i => (hr i).summable, ?_⟩
    change Summable (fun i => ∑' j, f i j)
    rw [hp]
    exact hs.summable
  have h' : Summable (fun z : β × α => f z.2 z.1) :=
    (Equiv.prodComm β α).summable_iff.mpr h
  have hq' : Summable q := by rw [← hq]; exact h'.prod
  have hcomm := h.tsum_comm
  rw [hp,hq,hs.tsum_eq] at hcomm
  exact hcomm ▸ hq'.hasSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : H →L[ℂ] H} {ι : Type*}

theorem basis_sum_sq (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i,x⟫‖^2) (‖x‖^2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) x]
  apply (Complex.hasSum_re (b.hasSum_inner_mul_inner x x)).congr_fun
  intro i
  rw [mul_comm,← inner_conj_symm x (b i),Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem basis_of_normalState (hs : NormalState σ) (b : HilbertBasis ι ℂ H) :
    (∀ v u, ⟪σ v,u⟫ = ⟪v,σ u⟫) ∧ (∀ v, 0 ≤ (⟪v,σ v⟫).re) ∧
      HasSum (fun i => (⟪b i,σ (b i)⟫).re) 1 := by
  obtain ⟨hsymm,α,_,p,e,hp,hsum,he,hv⟩ := hs
  refine ⟨hsymm,fun v => (eval_sum hv v).nonneg
    (fun i => mul_nonneg (hp i) (sq_nonneg _)),?_⟩
  refine exchange_nonnegative (f := fun i j => p i * ‖⟪b j,e i⟫‖^2)
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) ?_ (fun j => eval_sum hv (b j)) hsum
  intro i
  simpa only [he, one_pow, mul_one] using (basis_sum_sq b (e i)).mul_left (p i)

#print axioms exchange_nonnegative
#print axioms basis_sum_sq
#print axioms basis_of_normalState
end Detector.Return
end
