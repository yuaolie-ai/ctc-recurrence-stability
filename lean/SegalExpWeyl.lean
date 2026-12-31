import SegalExpShift
import SourcePhase

/-! Exponentiated canonical commutation relations on the full Fock space.
The phase sign uses the inner product linear in its second argument. -/
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
open Detector.General.Affine Detector.General.Source
open scoped ComplexInnerProductSpace
set_option maxHeartbeats 1400000
variable (k l : Coeff Labels)

theorem conjugation (t : ℝ) :
    transformed (displacement k) (displacement l t) (-(t * area k l)) = displacement k := by
  apply unique_group _ (weak_autonomous k)
  have h := transformed_autonomous (weak_autonomous k) (displacement l t) (-(t * area k l))
  have he : (fun x y => weakGraph k (displacement l t x)
      (displacement l t (y - ((-(t * area k l):ℝ):ℂ) • x))) = weakGraph k := by
    funext x y
    rw [Complex.ofReal_neg,neg_smul,sub_neg_eq_add]
    exact propext (translate_iff k l x y t).symm
  rw [he] at h
  exact h

theorem exchange (s t : ℝ) (x : F) :
    displacement k s (displacement l t x) =
      Detector.Return.phase s (t * area k l) • displacement l t (displacement k s x) := by
  have h : displacement k s x =
      transformed (displacement k) (displacement l t) (-(t * area k l)) s x := by
    rw [conjugation]
  have hp : Detector.Return.phase s (t * area k l) *
      Detector.Return.phase s (-(t * area k l)) = 1 := by
    simp [Detector.Return.phase,← Complex.exp_add]
  conv_rhs => rw [h,transformed_apply,map_smul,LinearIsometryEquiv.apply_symm_apply,
    smul_smul,hp,one_smul]

#print axioms conjugation
#print axioms exchange
end Detector.Boson.Weyl
