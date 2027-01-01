import Duality

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Family

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
   {A u v : G → ℂ}

omit [AddCommGroup G] [DecidableEq G] in
lemma ip_left (f g : G → ℂ) : ip (fun i => -f i) g= -ip f g := by simp [ip,Finset.sum_neg_distrib]

omit [AddCommGroup G] [DecidableEq G] in
lemma ip_right (f g : G → ℂ) : ip f (fun i => -g i)= -ip f g := by simp [ip,Finset.sum_neg_distrib]

omit [DecidableEq G] in
lemma dual_shift (f g : G → ℂ) (x y : G) :
    ip (fun i => reflected f (i-x)) (fun i => reflected g (i-y))=
      ip (fun i => g (i-x)) (fun i => f (i-y)) := by
  have hr : reflected (reflected f)=f := by funext i; simp [reflected]
  rw [ip_shift,ip_shift,hr,conv_flip]

omit [DecidableEq G] in
lemma dual_op (f : G → ℂ) (i j : G) :
    (∑ x, reflected f (i-x)*conj (reflected f (j-x)))=
      ∑ x, f (i-x)*conj (f (j-x)) := by
  have hr : reflected (reflected f)=f := by funext k; simp [reflected]
  rw [operator_shift,operator_shift,hr,conv_flip]

lemma complement_etf (h : ETF (synth u v)) : ETF (synth (reflected v) (-reflected u)) := by
  constructor
  · rintro (x|x)
    · change ip (fun i => reflected v (i-x)) (fun i => reflected v (i-x))=_
      rw [dual_shift];exact h.unit (.inr x)
    change ip (fun i => -reflected u (i-x)) (fun i => -reflected u (i-x))=_
    rw [ip_left,ip_right,neg_neg,dual_shift];exact h.unit (.inl x)
  · intro i j
    have he := h.tight i j
    simp only [Fintype.sum_sum_type,synth] at he
    simp only [Fintype.sum_sum_type,synth,Pi.neg_apply,map_neg,neg_mul_neg,dual_op]
    rw [add_comm];exact he
  rintro (x|x) (y|y) hn
  · change ‖ip (fun i => reflected v (i-x)) (fun i => reflected v (i-y))‖=_
    rw [dual_shift]
    exact h.equal (.inr x) (.inr y) (fun he => hn (congrArg Sum.inl (Sum.inr.inj he)))
  · change ‖ip (fun i => reflected v (i-x)) (fun i => -reflected u (i-y))‖=_
    rw [ip_right,dual_shift,norm_neg]
    exact h.equal (.inl x) (.inr y) hn
  · change ‖ip (fun i => -reflected u (i-x)) (fun i => reflected v (i-y))‖=_
    rw [ip_left,dual_shift,norm_neg]
    exact h.equal (.inr x) (.inl y) hn
  change ‖ip (fun i => -reflected u (i-x)) (fun i => -reflected u (i-y))‖=_
  rw [ip_left,ip_right,neg_neg,dual_shift]
  exact h.equal (.inl x) (.inl y) (fun he => hn (congrArg Sum.inr (Sum.inl.inj he)))

lemma complement_gram (h : ExactGram u v (sheet A)) :
    ExactGram (reflected v) (-reflected u) (-(sheet A)) := by
  rintro ⟨x,_|_⟩ ⟨y,_|_⟩
  · change ip (fun i => reflected v (i-x)) (fun i => reflected v (i-y))=_
    rw [dual_shift]
    simpa [sheet,wrap,synth] using h (x,true) (y,true)
  · change ip (fun i => reflected v (i-x)) (fun i => -reflected u (i-y))=_
    rw [ip_right,dual_shift]
    simpa [sheet,wrap,synth] using congrArg Neg.neg (h (x,false) (y,true))
  · change ip (fun i => -reflected u (i-x)) (fun i => reflected v (i-y))=_
    rw [ip_left,dual_shift]
    simpa [sheet,wrap,synth] using congrArg Neg.neg (h (x,true) (y,false))
  change ip (fun i => -reflected u (i-x)) (fun i => -reflected u (i-y))=_
  rw [ip_left,ip_right,neg_neg,dual_shift]
  simpa [sheet,wrap,synth] using h (x,false) (y,false)

theorem no_template_neg {T : Type} {B : T → T → ℂ} (h : NoTemplate B) : NoTemplate (-B) := by
  rintro R C _ _ e hr hc ⟨s,v,a,hs,ha,ht⟩
  apply h R C e hr hc
  refine ⟨s,-v,a,hs,ha,?_⟩
  intro x y hxy
  simpa using congrArg Neg.neg (ht x y hxy)

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.ip_left
#print axioms FHTransfer.Recognition.ip_right
#print axioms FHTransfer.Recognition.dual_shift
#print axioms FHTransfer.Recognition.dual_op
#print axioms FHTransfer.Recognition.complement_etf
#print axioms FHTransfer.Recognition.complement_gram
#print axioms FHTransfer.Recognition.no_template_neg
