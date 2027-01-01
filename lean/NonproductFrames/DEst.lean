import DGap

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Example
open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open Complex

namespace Centers
variable {c : Centers}

structure Fits (c : Centers) (v : Fin 8 → ℂ) : Prop where
  gaps : Gaps c
  norm : ∀ i, ‖v i‖≤1000000
  near : ∀ i, ‖v i-c.z i‖≤2000


variable {v : Fin 8 → ℂ}

lemma Fits.upper (h : Fits c v) (i : Fin 8) : ‖c.z i‖≤1002000 := by
  have hh := h.near i
  rw [norm_sub_rev] at hh
  linarith [h.norm i,norm_sub_norm_le (c.z i) (v i)]

lemma Fits.pair (h : Fits c v) (i j : Fin 8) :
    ‖v i*v j-c.z i*c.z j‖≤4100000000 := by
  rw [show v i*v j-c.z i*c.z j=(v i-c.z i)*v j+c.z i*(v j-c.z j) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ 2000*1000000+1002000*2000 :=
      add_le_add (mul_le_mul (h.near i) (h.norm j) (norm_nonneg _) (by norm_num))
        (mul_le_mul (h.upper i) (h.near j) (norm_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num

lemma Fits.triple (h : Fits c v) (i j k : Fin 8) :
    (v i*v j*v k).re≠0 := by
  have hd : ‖v i*v j*v k-c.z i*c.z j*c.z k‖≤7000000000000000 := by
    rw [show v i*v j*v k-c.z i*c.z j*c.z k=
      (v i*v j-c.z i*c.z j)*v k+c.z i*c.z j*(v k-c.z k) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,norm_mul]
    calc
      _ ≤ 4100000000*1000000+1002000*1002000*2000 :=
        add_le_add (mul_le_mul (h.pair i j) (h.norm k) (norm_nonneg _) (by norm_num))
          (mul_le_mul (mul_le_mul (h.upper i) (h.upper j) (norm_nonneg _) (by norm_num))
            (h.near k) (norm_nonneg _) (by norm_num))
      _ ≤ _ := by norm_num
  intro hz
  have hb := (abs_re_le_norm _).trans hd
  rw [sub_re,hz,zero_sub,abs_neg] at hb
  exact (h.gaps.triple_gap' i j k).not_ge hb

lemma Fits.plus (h : Fits c v) {i j : Fin 8} (hi : i.val<4) :
    v i*v i≠-(v j*v j) := by
  intro e
  have hh := (norm_add_le (v i*v i-c.z i*c.z i)
    (v j*v j-c.z j*c.z j)).trans (add_le_add (h.pair i i) (h.pair j j))
  rw [e,show -(v j*v j)-c.z i*c.z i+(v j*v j-c.z j*c.z j)=
    -(c.z i*c.z i+c.z j*c.z j) by ring,norm_neg] at hh
  linarith [h.gaps.plus_gap' (j:=j) hi]

lemma Fits.minus (h : Fits c v) {i j : Fin 8} (hi : i.val<4) (hj : i≠j) :
    v i*v i≠v j*v j := by
  intro e
  have hh := (norm_sub_le (v j*v j-c.z j*c.z j)
    (v i*v i-c.z i*c.z i)).trans (add_le_add (h.pair j j) (h.pair i i))
  rw [e,show v j*v j-c.z j*c.z j-(v j*v j-c.z i*c.z i)=
    c.z i*c.z i-c.z j*c.z j by ring] at hh
  linarith [h.gaps.minus_gap' hi hj]


theorem Fits.separated {p : Point} (h : Fits c (scaled p)) (hp : UnitPairs p) :
    Separated (palette p) := by
  refine ⟨palette_unit hp,flip_val _,?_,?_,?_⟩
  · intro i j k he
    apply h.triple i j k
    rw [show scaled p i*scaled p j*scaled p k=
          (1000000:ℂ)^3*(palette p i*palette p j*palette p k)
          by unfold scaled; ring,mul_re,he]
    norm_num
  · intro i j hi he
    apply h.plus (j:=j) hi
    unfold scaled
    linear_combination (1000000:ℂ)^2*he
  intro i j hi he
  by_contra hj
  apply h.minus hi hj
  unfold scaled
  linear_combination (1000000:ℂ)^2*he


end Centers
end Example

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Example.Centers.Fits.triple
#print axioms FHTransfer.Validation.Example.Centers.Fits.separated
#print axioms FHTransfer.Validation.Example.Centers.Fits.upper
#print axioms FHTransfer.Validation.Example.Centers.Fits.pair
#print axioms FHTransfer.Validation.Example.Centers.Fits.plus
#print axioms FHTransfer.Validation.Example.Centers.Fits.minus
