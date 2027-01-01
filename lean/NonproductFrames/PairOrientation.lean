import PairLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.PairForm
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition

variable {T : Type} {X Y : Site T → Site T → ℂ}

/-- The numerator of an intrinsic orientation test. -/
def orient (X : Site T → Site T → ℂ) (x y z : Site T) : ℂ :=
  linked X x z * conj (linked X y z) * conj (linked X x y)

def Oriented (X : Site T → Site T → ℂ) :=
  ∀ x y z : Site T, x.1≠y.1 → x.1≠z.1 → y.1≠z.1 →
    orient X x y z=I*(tri X x y z)^2

lemma Oriented.pass (h : Oriented X) (g : Switch X Y) : Oriented Y := by
  intro x y z h1 h2 h3
  simp only [orient,linked,←g.triangles]
  exact h x y z h1 h2 h3

variable [DecidableEq T] {A C : T → T → ℂ}

lemma linked_square (A : T → T → ℂ) {x y : Site T} (h : x.1≠y.1) :
    linked (companion A) x y=
      (if x.2=y.2 then -I else I)*(companion A x y)^2 := by
  rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;> simp only at h <;>
    simp [linked,companion,paired,tri,Obstruction.ratio,twin,mirror,h] <;> ring

lemma companion_oriented (A : T → T → ℂ) : Oriented (companion A) := by
  intro x y z hxy hxz hyz
  unfold orient
  rw [linked_square _ hxz,linked_square _ hyz,linked_square _ hxy]
  have h (a b c : Bool) : (if a=c then -I else I) * conj (if b=c then -I else I) *
      conj (if a=b then -I else I)=I := by
    cases a <;> cases b <;> cases c <;> simp
  simp only [map_mul,map_pow]
  calc
    _ = ((if x.2=z.2 then -I else I) * conj (if y.2=z.2 then -I else I) *
        conj (if x.2=y.2 then -I else I))*(tri (companion A) x y z)^2 := by
      unfold tri Obstruction.ratio
      ring
    _ = _ := by rw [h]

lemma orient_top {i j k : T} (h1 : i≠j) (h2 : i≠k) (h3 : j≠k) :
    orient (paired A C) (i,false) (j,false) (k,false)=
      I*tri A i j k*conj (tri C i j k) := by
  simp only [orient,linked,tri,Obstruction.ratio,paired,twin,Bool.not_false,
    Bool.true_eq_false, Bool.false_eq_true,if_neg h1,if_neg h2,if_neg h3,
    ↓reduceIte,map_mul,starRingEnd_self_apply,Complex.conj_I,map_neg,neg_neg]
  linear_combination -I*A i k*conj (C i k)*conj (A j k)*C j k*conj (A i j)*C i j*Complex.I_sq

lemma oriented_product (ha : Phase A) (h : Oriented (paired A C))
    {i j k : T} (h1 : i≠j) (h2 : i≠k) (h3 : j≠k) :
    tri A i j k=conj (tri C i j k) := by
  have hh := h (i,false) (j,false) (k,false) h1 h2 h3
  have ht : tri (paired A C) (i,false) (j,false) (k,false)=tri A i j k := by
    simp [tri,Obstruction.ratio,paired,h1,h2,h3]
  rw [orient_top h1 h2 h3,ht,sq,←mul_assoc] at hh
  exact (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero
    (nz_of_unit (ha.tri_unit h1 h2 h3))) hh).symm

end FHTransfer.PairForm
#print axioms FHTransfer.PairForm.Oriented.pass
#print axioms FHTransfer.PairForm.linked_square
#print axioms FHTransfer.PairForm.companion_oriented
#print axioms FHTransfer.PairForm.orient_top
#print axioms FHTransfer.PairForm.oriented_product
