import LocalBlochJoint

/-!
# Attaining local targets in the full longitudinal model

Each detector block is lifted with the same unit field vector and at most
two amplitudes.  The residual is bounded against *every joint contraction*.
Combining the two directions of the proof gives the full feasible region
in the operational trace-distance formulation.
-/
noncomputable section
namespace Detector.LocalBloch
open FieldCuts
open scoped ComplexInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {p θ k x y z : ℝ}

private theorem coefficients {q : ℝ} (hq : 0 ≤ q) (hb : Ball q x y z) :
    ∃ a b : ℂ, ‖a‖^2 = (q+z)/2 ∧ ‖b‖^2 ≤ (q-z)/2 ∧
      2*(conj a*b).re = x ∧ 2*(conj a*b).im = y ∧
      2*‖a‖*‖b‖ = Real.sqrt (x^2+y^2) := by
  have hz : |z| ≤ q := le_of_sq_le_sq (by
    rw [sq_abs]
    exact (show z^2 ≤ x^2+y^2+z^2 by linarith [sq_nonneg x,sq_nonneg y]).trans hb) hq
  have hq' : 0 ≤ (q+z)/2 := by linarith [(abs_le.mp hz).1]
  have hq'' : 0 ≤ (q-z)/2 := by linarith [(abs_le.mp hz).2]
  rw [Ball] at hb
  rcases hq'.eq_or_lt with h|h
  · have hz' : z = -q := by linarith
    rw [hz',neg_sq] at hb
    have hx : x = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x,sq_nonneg y])
    have hy : y = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x,sq_nonneg y])
    exact ⟨0,0,by simp [← h],by simpa using hq'',by simp [hx],by simp [hy],by simp [hx,hy]⟩
  let a := Real.sqrt ((q+z)/2)
  have ha : 0 < a := Real.sqrt_pos.mpr h
  have ha' : a^2 = (q+z)/2 := Real.sq_sqrt hq'
  have ha'' : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_of_nonneg ha.le]
  let c : ℂ := ⟨x/2,y/2⟩
  let b := c/(a:ℂ)
  have he : conj (a:ℂ)*b = c := by
    rw [Complex.conj_ofReal]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')
  have hs := congrArg (fun d : ℂ => ‖d‖^2) he
  change ‖conj (a:ℂ)*b‖^2 = ‖c‖^2 at hs
  rw [norm_mul,Complex.norm_conj,ha'',mul_pow,Complex.sq_norm c,Complex.normSq_apply] at hs
  change a^2*‖b‖^2 = x/2*(x/2)+y/2*(y/2) at hs
  refine ⟨a,b,by rwa [ha''],?_,by rw [he]; change 2*(x/2) = x; ring,
    by rw [he]; change 2*(y/2) = y; ring,?_⟩
  · apply le_of_mul_le_mul_left _ (pow_pos ha 2)
    rw [hs,ha']
    linarith only [hb]
  · rw [ha'']
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2)]
    linarith only [hs]

structure Prep (a b : Joint F) (p x y z : ℝ) : Prop where
  mass : ‖a‖^2 + ‖b‖^2 = p
  rx : X a + X b = x
  ry : Y a + Y b = y
  rz : Z a + Z b = z
  size : 2 * ‖a false‖ * ‖a true‖ = Real.sqrt (x^2 + y^2)
  diag : b false = 0

theorem prepare (f : F) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hb : Ball p x y z) :
    ∃ a b : Joint F, Prep a b p x y z := by
  obtain ⟨a,b,ha,hb,hx,hy,he⟩ := coefficients hp hb
  let c := Real.sqrt ((p-z)/2 - ‖b‖^2)
  have hc : ‖(c:ℂ)‖^2 = (p-z)/2 - ‖b‖^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Real.sq_sqrt (sub_nonneg.mpr hb)
  refine ⟨pair (a • f) (b • f),pair 0 ((c:ℂ) • f),?_⟩
  constructor
  · rw [norm_split,norm_split (pair 0 _)]
    simp only [fst,snd,norm_smul,hf,mul_one,ha,hc,norm_zero]
    ring
  · simpa [X,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hf,mul_comm,add_comm] using hx
  · simpa [Y,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hf,mul_comm,add_comm] using hy
  · simp only [Z,fst,snd,norm_smul,hf,mul_one,ha,hc,norm_zero]
    ring
  · simpa [norm_smul,hf] using he
  · rfl

private theorem phase_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (θ : ℝ) (a b : K) (A : K →ₗ[ℂ] K) (hA : ∀ v, ‖A v‖ ≤ ‖v‖) :
    let w := conj (phase θ) • a + phase θ • b
    |⟪w,A w⟫.re - ⟪a+b,A (a+b)⟫.re| ≤ 2 * |Real.sin θ| * (2 * ‖a‖ * ‖b‖) := by
  let t := phase θ
  have ht : conj t * t = 1 := by rw [Complex.conj_mul',show ‖t‖ = 1 from phase_norm θ]; simp
  have ht' : t * conj t = 1 := (mul_comm _ _).trans ht
  let w := conj t • a + t • b
  have he : ⟪w,A w⟫ - ⟪a+b,A (a+b)⟫ =
      (t*t-1)*⟪a,A b⟫ + conj (t*t-1)*⟪b,A a⟫ := by
    simp only [w,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      starRingEnd_self_apply,← mul_assoc,ht,ht',map_sub,map_one,map_mul]
    ring_nf
    rw [ht]
    ring
  have ha := (norm_inner_le_norm (𝕜 := ℂ) a (A b)).trans (mul_le_mul_of_nonneg_left (hA b) (norm_nonneg _))
  have hb := (norm_inner_le_norm (𝕜 := ℂ) b (A a)).trans (mul_le_mul_of_nonneg_left (hA a) (norm_nonneg _))
  dsimp only
  rw [← Complex.sub_re,he]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,show ‖t*t-1‖ = _ from phase_sep θ]
  apply (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*|Real.sin θ|))
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*|Real.sin θ|))).trans
  exact le_of_eq (by ring)

private theorem joint_bound (θ : ℝ) (u : Joint F) (A : J F →ₗ[ℂ] J F)
    (hA : ∀ v, ‖A v‖ ≤ ‖v‖) :
    |⟪W θ (pair 0 u),A (W θ (pair 0 u))⟫.re - ⟪pair 0 u,A (pair 0 u)⟫.re|
      ≤ 2 * |Real.sin θ| * (2 * ‖u false‖ * ‖u true‖) := by
  let a : J F := pair 0 (pair (u false) 0)
  let b : J F := pair 0 (pair 0 (u true))
  have ha : ‖a‖ = ‖u false‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_split a]
    simp only [a,fst,snd,norm_zero]
    rw [norm_split (pair (u false) 0)]
    simp
  have hb : ‖b‖ = ‖u true‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_split b]
    simp only [b,fst,snd,norm_zero]
    rw [norm_split (pair 0 (u true))]
    simp
  have h1 : a+b = pair 0 u := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [a,b]
  have h2 : conj (phase θ) • a + phase θ • b = W θ (pair 0 u) := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [a,b,W]
  have h := phase_bound θ a b A hA
  dsimp only at h
  rwa [h1,h2,ha,hb] at h

private def bank (a b c d : Joint F) : Bool × Bool → J F
  | (false,false) => pair a 0
  | (false,true) => pair b 0
  | (true,false) => pair 0 c
  | (true,true) => pair 0 d

private theorem sum4 {g : Bool × Bool → ℝ} {r : ℝ} (h : ∑ i, g i = r) : HasSum g r :=
  h ▸ hasSum_fintype g

private theorem read_left {a b c d : Joint F} (h : Prep a b p x y z) :
    Reads (bank a b c d) false p x y z := by
  constructor <;> apply sum4
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,bank,add_comm] using h.mass
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,bank,add_comm,X] using h.rx
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,bank,add_comm,Y] using h.ry
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,bank,add_comm,show Z (0 : Joint F) = 0 by simp [Z]] using h.rz

private theorem read_right {a b c d : Joint F} (h : Prep c d p x y z) :
    Reads (bank a b c d) true p x y z := by
  constructor <;> apply sum4
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,bank,add_comm] using h.mass
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,bank,add_comm,X] using h.rx
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,bank,add_comm,Y] using h.ry
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,bank,add_comm,show Z (0 : Joint F) = 0 by simp [Z]] using h.rz

private theorem bank_within (a b : Joint F) {c d : Joint F}
    (h : Prep c d p x y z) (hk : |Real.sin θ| * Real.sqrt (x^2+y^2) ≤ k) :
    Within (bank a b c d) θ k := by
  intro A hA
  have h0 (v : Joint F) : W θ (pair v 0) = pair v 0 := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [W]
  have hd := joint_bound θ d A hA
  rw [h.diag,norm_zero,mul_zero,zero_mul,mul_zero,abs_nonpos_iff] at hd
  simp only [tsum_fintype,Fintype.sum_prod_type,Fintype.sum_bool,bank,h0,sub_self,hd,zero_add,add_zero]
  have hc := joint_bound θ c A hA
  rw [h.size,mul_assoc] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hk (by norm_num))

theorem joint_iff (f : F) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Attainable F p θ k x y z ↔ Feasible p |Real.sin θ| k x y z := by
  refine ⟨necessary hp hp',?_⟩
  rintro ⟨u,v,w,hu,ho,he⟩
  obtain ⟨a,b,hab⟩ := prepare f hf (sub_nonneg.mpr hp') ho
  obtain ⟨c,d,hcd⟩ := prepare f hf hp hu
  exact ⟨Bool × Bool,bank a b c d,u,v,w,read_left hab,read_right hcd,bank_within a b hcd he⟩

theorem joint_capsule (f : F) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : Real.sin θ ≠ 0) :
    Attainable F p θ 0 x y z ↔ x^2+y^2+(max (|z|-p) 0)^2 ≤ (1-p)^2 :=
  (joint_iff f hf hp hp').trans (capsule hp (abs_pos.mpr hs))

theorem joint_local_cost (f : F) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : Real.sin θ ≠ 0) (a b c : ℝ) :
    IsLeast {d : ℝ | ∃ x y z, Attainable F p θ 0 x y z ∧ d = D a b c x y z}
      (max (L a b (max (|c|-p) 0) - (1-p)) 0 / 2) := by
  simp only [joint_iff f hf hp hp']
  exact local_cost hp hp' (abs_pos.mpr hs) a b c

theorem joint_finite_optima (f : F) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : Real.sin θ ≠ 0) (hk : 0 ≤ k) :
    IsGreatest {r : ℝ | ∃ x y z, Attainable F p θ k x y z ∧ r = |x|}
      (1-p + min p (k/|Real.sin θ|)) ∧
    IsLeast {d : ℝ | ∃ x y z, Attainable F p θ k x y z ∧ d = D 1 0 0 x y z}
      (max (p-k/|Real.sin θ|) 0 / 2) := by
  simp only [joint_iff f hf hp hp']
  exact finite_optima hp hp' (abs_pos.mpr hs) hk

theorem joint_zero_split (f : F) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : Real.sin θ = 0) (hk : 0 ≤ k) :
    Attainable F p θ k 1 0 0 ∧ D 1 0 0 1 0 0 = 0 := by
  rw [joint_iff f hf hp hp',hs,abs_zero]
  exact zero_split p k hk

#print axioms joint_capsule
#print axioms joint_local_cost
#print axioms joint_finite_optima
#print axioms joint_zero_split

#print axioms prepare
#print axioms joint_iff
end Detector.LocalBloch
