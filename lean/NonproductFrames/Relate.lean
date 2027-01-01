import Recover

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 450000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction

variable {T U V : Type} {B : T → T → ℂ} {C : U → U → ℂ} {D : V → V → ℂ}

theorem Congruent.refl (B : T → T → ℂ) : Congruent B B :=
  ⟨Equiv.refl T,fun _ => 1,fun _ => norm_one,fun _ _ => by simp⟩

theorem Congruent.symm (hc : Congruent B C) : Congruent C B := by
  obtain ⟨e,a,ha,hs⟩ := hc
  have hm (i : T) : a i*conj (a i)=1 := by rw [Complex.mul_conj',ha];norm_num
  refine ⟨e.symm,fun x => conj (a (e.symm x)),fun x => by simp [ha],?_⟩
  intro x y
  rw [hs,e.apply_symm_apply,e.apply_symm_apply,starRingEnd_self_apply]
  calc
    _=C x y*(a (e.symm x)*conj (a (e.symm x)))*(a (e.symm y)*conj (a (e.symm y))) := by
      rw [hm,hm,mul_one,mul_one]
    _=_ := by ring

theorem Congruent.trans (hc : Congruent B C) (hd : Congruent C D) : Congruent B D := by
  obtain ⟨e,a,ha,hs⟩ := hc
  obtain ⟨f,b,hb,ht⟩ := hd
  refine ⟨e.trans f,fun i => a i*b (e i),fun i => by simp [ha,hb],?_⟩
  intro x y
  rw [hs,ht,map_mul,Equiv.trans_apply,Equiv.trans_apply]
  ring

theorem Congruent.minus (hc : Congruent B C) : Congruent (-B) (-C) := by
  obtain ⟨e,a,ha,hs⟩ := hc
  exact ⟨e,a,ha,fun x y => by simp [hs]⟩

variable {G H : Type} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup H] [DecidableEq H]

theorem relabel {A : G → ℂ} {D : H → ℂ} (f : G ≃ H)
    (h : ∀ i j, A (i-j)=D (f i-f j)) : Congruent (sheet A) (sheet D) := by
  refine ⟨Equiv.prodCongr f (Equiv.refl Bool),fun _ => 1,fun _ => norm_one,?_⟩
  intro x y
  rw [one_mul,map_one,mul_one]
  change sheet _ x y=sheet _ (f x.1,x.2) (f y.1,y.2)
  simp only [sheet,h,f.injective.eq_iff]

theorem reverse_sheet (A : G → ℂ) : Congruent (sheet A) (sheet (-A)) := by
  let sw : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  refine ⟨Equiv.prodCongr (Equiv.refl G) sw,fun x => if x.2 then -1 else 1,
    fun x => by dsimp;split <;> simp,?_⟩
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ <;> by_cases h : i=j <;> simp [sheet,sw,h]

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.Congruent.refl
#print axioms FHTransfer.Recognition.Congruent.symm
#print axioms FHTransfer.Recognition.Congruent.trans
#print axioms FHTransfer.Recognition.Congruent.minus
#print axioms FHTransfer.Recognition.relabel
#print axioms FHTransfer.Recognition.reverse_sheet
