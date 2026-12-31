import LocalBlochJoint
import DensityTrace

/-! The Bloch-vector distance formula uses the same singular-value norm
as the joint return condition. Both singular values are counted. -/
noncomputable section
namespace Detector.LocalBloch
open Detector.Return FieldCuts
open scoped ComplexInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1400000

/-- Half the traceless Pauli operator xX+yY+zZ. -/
def halfSpin (x y z : ℝ) : Joint ℂ →L[ℂ] Joint ℂ :=
  block ((z/2 : ℂ) • read false + ((x-y*Complex.I)/2:ℂ) • read true)
    (((x+y*Complex.I)/2:ℂ) • read false - (z/2 : ℂ) • read true)

def qubit (x y z : ℝ) : Joint ℂ →L[ℂ] Joint ℂ :=
  (1/2 : ℂ) • ContinuousLinearMap.id ℂ _ + halfSpin x y z

private theorem gram (x y z : ℝ) (u v : Joint ℂ) :
    ⟪halfSpin x y z u,halfSpin x y z v⟫ = ((L x y z / 2 : ℝ) : ℂ)^2 * ⟪u,v⟫ := by
  have hin (a b : ℂ) : ⟪a,b⟫ = b*conj a := rfl
  rw [← Complex.ofReal_pow,div_pow,Lsq,inner_split,inner_split u v]
  change ⟪(z/2:ℂ)*u false + ((x-y*Complex.I)/2:ℂ)*u true,
    (z/2:ℂ)*v false + ((x-y*Complex.I)/2:ℂ)*v true⟫ +
    ⟪((x+y*Complex.I)/2:ℂ)*u false - (z/2:ℂ)*u true,
    ((x+y*Complex.I)/2:ℂ)*v false - (z/2:ℂ)*v true⟫ = _
  simp only [hin,map_mul,map_add,map_sub,map_div₀,map_ofNat,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem halfSpin_norm (x y z : ℝ) :
    singularNorm (halfSpin x y z) = L x y z := by
  let b : HilbertBasis Bool ℂ (Joint ℂ) := (EuclideanSpace.basisFun Bool ℂ).toHilbertBasis
  have hs : SingularSystem (halfSpin x y z) b (fun _ => L x y z/2) :=
    ⟨fun _ => div_nonneg (Lnn _ _ _) (by norm_num),fun i v => gram x y z (b i) v⟩
  have ht := (trace_class_iff b _).mpr (hs.bounded b (hasSum_fintype _).summable)
  rw [← (trace_duality b ht).2.2.1,hs.dual_eq b (hasSum_fintype _).summable,tsum_fintype,Fintype.sum_bool]
  ring

theorem qubit_distance (a b c x y z : ℝ) :
    singularNorm (qubit a b c - qubit x y z) / 2 = D a b c x y z := by
  have he : qubit a b c - qubit x y z = halfSpin (a-x) (b-y) (c-z) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [qubit,qubit,add_sub_add_left_eq_sub]
    apply PiLp.ext
    intro i
    cases i
    · change (c/2:ℂ)*v false + ((a-b*Complex.I)/2:ℂ)*v true -
        ((z/2:ℂ)*v false + ((x-y*Complex.I)/2:ℂ)*v true) =
        (((c-z:ℝ):ℂ)/2)*v false + ((((a-x:ℝ):ℂ)-((b-y:ℝ):ℂ)*Complex.I)/2)*v true
      simp only [Complex.ofReal_sub]
      ring
    · change ((a+b*Complex.I)/2:ℂ)*v false - (c/2:ℂ)*v true -
        (((x+y*Complex.I)/2:ℂ)*v false - (z/2:ℂ)*v true) =
        ((((a-x:ℝ):ℂ)+((b-y:ℝ):ℂ)*Complex.I)/2)*v false - (((c-z:ℝ):ℂ)/2)*v true
      simp only [Complex.ofReal_sub]
      ring
  rw [he,halfSpin_norm,D]

#print axioms halfSpin_norm
#print axioms qubit_distance
end Detector.LocalBloch
