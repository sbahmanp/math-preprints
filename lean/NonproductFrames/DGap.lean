import JDisc

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Example

open Complex
structure Centers where
  re : Row 8
  im : Row 8

namespace Centers
variable (c : Centers)
def z (i : Fin 8) : ℂ := ⟨c.re i,c.im i⟩
def r (i j : Fin 8) := c.re i*c.re j-c.im i*c.im j
def s (i j : Fin 8) := c.re i*c.im j+c.im i*c.re j


structure Gaps (c : Centers) : Prop where
  triple_gap : ∀ i j k : Fin 8,
    7000000000000000< |c.r i j*c.re k-c.s i j*c.im k|
  plus_gap : ∀ i j : Fin 8, i.val<4 →
    10000000000< |c.r i i+c.r j j| ∨ 10000000000< |c.s i i+c.s j j|
  minus_gap : ∀ i j : Fin 8, i.val<4 → i≠j →
    10000000000< |c.r i i-c.r j j| ∨ 10000000000< |c.s i i-c.s j j|
lemma r_center (i j : Fin 8) : (c.z i*c.z j).re=(c.r i j:ℝ) := by
  simp [z,r]
lemma s_center (i j : Fin 8) : (c.z i*c.z j).im=(c.s i j:ℝ) := by
  simp [z,s]


variable {c : Centers}
namespace Gaps
variable (g : Gaps c)
include g
lemma triple_gap' (i j k : Fin 8) :
    7000000000000000< |(c.z i*c.z j*c.z k).re| := by
  rw [mul_re,r_center,s_center]
  change _< |(c.r i j:ℝ)*c.re k-(c.s i j:ℝ)*c.im k|
  exact_mod_cast g.triple_gap i j k

lemma plus_gap' {i j : Fin 8} (hi : i.val<4) :
    10000000000<‖c.z i*c.z i+c.z j*c.z j‖ := by
  rcases g.plus_gap i j hi with h|h
  · refine lt_of_lt_of_le ?_ (abs_re_le_norm _)
    rw [add_re,r_center,r_center]
    exact_mod_cast h
  refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
  rw [add_im,s_center,s_center]
  exact_mod_cast h

lemma minus_gap' {i j : Fin 8} (hi : i.val<4) (hj : i≠j) :
    10000000000<‖c.z i*c.z i-c.z j*c.z j‖ := by
  rcases g.minus_gap i j hi hj with h|h
  · refine lt_of_lt_of_le ?_ (abs_re_le_norm _)
    rw [sub_re,r_center,r_center]
    exact_mod_cast h
  refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
  rw [sub_im,s_center,s_center]
  exact_mod_cast h


end Gaps
end Centers
end Example

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Example.Centers.Gaps.triple_gap'
#print axioms FHTransfer.Validation.Example.Centers.Gaps.plus_gap'
#print axioms FHTransfer.Validation.Example.Centers.Gaps.minus_gap'
#print axioms FHTransfer.Validation.Example.Centers.r_center
#print axioms FHTransfer.Validation.Example.Centers.s_center
