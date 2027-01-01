import Frames
import QTensor

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K : Kernel F) (L : Kernel G)

def joint (b c : Grid) := tile K L b + I • tile K L c

lemma square_joint (b c : Grid) :
    corr (joint K L b c)=selfSquare (tile K L b)+selfSquare (tile K L c) := by
  rw [joint,corr,refl_add,refl_smul,Complex.conj_I,tile_star,tile_star]
  simp only [selfSquare,add_conv,conv_add,smul_conv,conv_smul]
  rw [conv_flip (tile K L c) (tile K L b)]
  generalize convolve (tile K L b) (tile K L b)=x
  generalize convolve (tile K L c) (tile K L c)=y
  generalize convolve (tile K L b) (tile K L c)=z
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -(y i)*Complex.I_sq

lemma square_rule {a b c : Grid}
    (h : sqSum (Fintype.card F) (Fintype.card G) a b c=
      baseGrid (2*(Fintype.card F:ℝ)*Fintype.card G-1)) :
    selfSquare (tile K L a)+corr (joint K L b c)=
    (2*(Fintype.card (F × G):ℂ)-1) • delta (F × G) := by
  rw [square_joint,←add_assoc,selfSquare,selfSquare,selfSquare,
    ←tile_prod,←tile_prod,←tile_prod,←tile_add,←tile_add]
  rw [sqSum] at h
  rw [h,tile_base,Fintype.card_prod]
  push_cast
  rw [mul_assoc]

lemma generate {a b c : Grid} (h0 : tile K L a 0=0)
    (hu : ∀ x, x≠0 → ‖tile K L a x‖=1)
    (hc : ∀ x, ‖joint K L b c x‖=1)
    (hs : sqSum (Fintype.card F) (Fintype.card G) a b c=
      baseGrid (2*(Fintype.card F:ℝ)*Fintype.card G-1)) :
    Generated (F × G) := produce (tile_star K L a) h0 hu hc (square_rule K L hs)

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.square_joint
#print axioms FHTransfer.Bridge.Deform.PairsLift.square_rule
#print axioms FHTransfer.Bridge.Deform.PairsLift.generate
