import Programming

/-! One fixed data input. Even when the actual outgoing composite
states are entangled, unitary distance conservation bounds the error
of an implementation that would leave both programs undisturbed. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Programming.Processor
variable {C H K : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (P : Processor C H K)

theorem product_unit {p : C} {a : H} (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) :
    ‖P.J p a‖ = 1 := by
  have hh := P.product p p a a
  simp only [inner_self_eq_norm_sq_to_K,hp,ha] at hh
  have he := congrArg Complex.re hh
  simp [pow_two] at he
  nlinarith [norm_nonneg (P.J p a)]

/-- The ideal joint targets preserve program overlaps (the programs
can also undergo any common free unitary). -/
def errors (S : C ≃ₗᵢ[ℂ] C) (p q : C) (a x y : H) :=
  ‖P.W (P.J p a) - P.J (S p) x‖ + ‖P.W (P.J q a) - P.J (S q) y‖

theorem input_distance {p q : C} {a : H} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ha : ‖a‖ = 1) :
    ‖P.W (P.J p a) - P.W (P.J q a)‖ = ‖p-q‖ := by
  rw [← map_sub, P.W.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ) p q, P.product_unit hp ha,
    P.product_unit hq ha,P.product,inner_self_eq_norm_sq_to_K,ha,hp,hq]
  simp

theorem target_distance (S : C ≃ₗᵢ[ℂ] C) {p q : C} {x y : H} {r : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hr : ⟪p,q⟫ = (r:ℂ)) :
    ‖P.J (S p) x - P.J (S q) y‖^2 = ‖p-q‖^2 + r*‖x-y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ) p q,norm_sub_sq (𝕜 := ℂ) x y,
    P.product_unit ((S.norm_map p).trans hp) hx, P.product_unit ((S.norm_map q).trans hq) hy,
    P.product,S.inner_map_map,hr,hp,hq,hx,hy]
  simp only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- The comparison is on one input only. Phases of x and y may be
chosen independently. Program ray phases align the overlap. -/
theorem tradeoff (S : C ≃ₗᵢ[ℂ] C) {p q : C} {a x y : H} {r : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ha : ‖a‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hr : ⟪p,q⟫ = (r:ℂ)) :
    r*‖x-y‖^2 ≤ P.errors S p q a x y * (2*‖p-q‖ + P.errors S p q a x y) := by
  have h := dist_triangle4_right (P.J (S p) x) (P.J (S q) y)
    (P.W (P.J p a)) (P.W (P.J q a))
  rw [dist_comm (P.J (S p) x) (P.W (P.J p a)),
    dist_comm (P.J (S q) y) (P.W (P.J q a))] at h
  simp only [dist_eq_norm_sub,P.input_distance hp hq ha] at h
  change _ ≤ P.errors S p q a x y + ‖p-q‖ at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [P.target_distance S hp hq hx hy hr] at hs
  nlinarith only [hs]

theorem exact_one (S : C ≃ₗᵢ[ℂ] C) {p q : C} {a x y : H}
    (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : P.W (P.J p a) = P.J (S p) x)
    (hq : P.W (P.J q a) = P.J (S q) y) (hn : ⟪p,q⟫ ≠ 0) : x = y := by
  have h := P.W.inner_map_map (P.J p a) (P.J q a)
  rw [hp,hq,P.product,P.product,S.inner_map_map] at h
  have e : ⟪x,y⟫ = 1 := by
    rw [mul_left_cancel₀ hn h,inner_self_eq_norm_sq_to_K,ha]
    simp
  have e' : ⟪y,x⟫ = 1 := by rw [← inner_conj_symm,e,map_one]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,e,e',
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hx,hy]
  simp

#print axioms product_unit
#print axioms input_distance
#print axioms target_distance
#print axioms tradeoff
#print axioms exact_one
end Detector.Programming.Processor
