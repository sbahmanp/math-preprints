import Peak

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example

variable {G H : Type} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup H] [DecidableEq H]
variable {A : G → ℂ} {D : H → ℂ} {e : Site G ≃ Site H} {b : Bool}

def tint (z : ℂ) := (z*z).re

lemma tint_axial {v : Fin 8 → ℂ} (hs : Separated v) {i : Fin 8} (hi : i.val<4) :
    tint (v i)≠0 := by
  intro h
  apply hs.plus i (flip i) hi
  rw [←hs.closed,←map_mul]
  unfold tint at h
  apply Complex.ext <;> simp only [Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg,h,neg_zero]

lemma tri_im {x y : Site G} (h : x.1≠y.1) :
    (tri (sheet A) x (twin x) y).im=
    if x.2=y.2 then -tint (A (x.1-y.1)) else tint (A (x.1-y.1)) := by
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;>
    simp only at h <;> simp [tri,Obstruction.ratio,twin,sheet,h,tint]

lemma tone_im (b : Bool) (z : ℂ) : (tone b z).im=if b then -z.im else z.im := by
  cases b <;> simp [tone]

lemma Tracks.parity (hc : Tracks b A D e) (hr : Recurrent A) (hd : Clear D)
    {x y : G} (hne : x≠y)
    (hv : A (x-y)=D (induced e x-induced e y)) (ht : tint (A (x-y))≠0) :
    ((e (x,false)).2=(e (y,false)).2 ↔ b=false) := by
  have hx : (x,false).1≠(y,false).1 := hne
  have h := congrArg Complex.im (hc (x,false) (twin (x,false)) (y,false))
  rw [tri_im hx,tone_im,hc.twins hr hd,tri_im (hc.distinct hr hd hx)] at h
  change A (x-y)=D ((e (x,false)).1-(e (y,false)).1) at hv
  rw [←hv] at h
  by_cases he : (e (x,false)).2=(e (y,false)).2 <;> cases b <;>
    simp [he] at h ⊢ <;> exact ht (by linarith only [h])

lemma Tracks.not_swapped (hc : Tracks false A D e) (ha : Clear A)
    {x y z : G} (hxy : x≠y) (hyz : y≠z) (hxz : x≠z)
    (hv : ∀ i j, A (i-j)=D (induced e i-induced e j))
    (hs : ∀ i, (e (i,false)).2=true) : False := by
  have ht := hc (x,false) (y,false) (z,false)
  have he (i : G) : e (i,false)=(induced e i,true) := Prod.ext rfl (hs i)
  simp only [he,tri,Obstruction.ratio,sheet,tone,←hv] at ht
  have hn (i j : G) (hij : i≠j) : A (i-j)≠0 := by
    intro h
    have hw := ha.unit _ (sub_ne_zero.mpr hij)
    rw [h,norm_zero] at hw
    norm_num at hw
  have hn' : A (x-z)*conj (A (y-z))*conj (A (x-y))≠0 :=
    mul_ne_zero (mul_ne_zero (hn x z hxz) ((map_ne_zero _).mpr (hn y z hyz))) ((map_ne_zero _).mpr (hn x y hxy))
  apply hn'
  simp at ht
  linear_combination ht/2

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.tint_axial
#print axioms FHTransfer.Recognition.tri_im
#print axioms FHTransfer.Recognition.tone_im
#print axioms FHTransfer.Recognition.Tracks.parity
#print axioms FHTransfer.Recognition.Tracks.not_swapped
