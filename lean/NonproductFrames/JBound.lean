import QLocal

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Row (n : ℕ) := Fin n → ℤ
variable {n : ℕ}

def action (l : Row n) (x : Vec n) := ∑ i,(l i:ℝ)*x i
def length (l : Row n) : ℤ := ∑ i, |l i|

lemma length_nonneg (l : Row n) : 0≤length l :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma apply_bound (l : Row n) (x : Vec n) : |action l x|≤(length l:ℝ)*‖x‖ := by
  rw [action,length,Int.cast_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
    (abs_nonneg _)

lemma apply_add (l m : Row n) (x : Vec n) :
    action (fun i => l i+m i) x=action l x+action m x := by
  simp [action,add_mul,Finset.sum_add_distrib]

lemma apply_sub (l m : Row n) (x : Vec n) :
    action (fun i => l i-m i) x=action l x-action m x := by
  simp [action,sub_mul,Finset.sum_sub_distrib]

lemma apply_mul (a : ℤ) (l : Row n) (x : Vec n) :
    action (fun i => a*l i) x=(a:ℝ)*action l x := by
  simp [action,mul_assoc,Finset.mul_sum]

lemma apply_diff (l : Row n) (x y : Vec n) :
    action l (x-y)=action l x-action l y := by
  simp [action,mul_sub,Finset.sum_sub_distrib]

def elementary (a : ℤ) (j : Fin n) : Row n := fun i => if i=j then a else 0

lemma apply_element (a : ℤ) (j : Fin n) (x : Vec n) :
    action (elementary a j) x=(a:ℝ)*x j := by
  simp [action,elementary,ite_mul]

structure Jet (n : ℕ) where
  c : ℤ
  l : Row n
  b : ℤ
  e : ℤ

namespace Jet
def affine (a : ℤ) (l : Row n) : Jet n := ⟨a,l,length l,0⟩
def num (a : ℤ) : Jet n := ⟨a,fun _ => 0,0,0⟩
def add (x y : Jet n) : Jet n := ⟨x.c+y.c,fun i => x.l i+y.l i,x.b+y.b,x.e+y.e⟩
def sub (x y : Jet n) : Jet n := ⟨x.c-y.c,fun i => x.l i-y.l i,x.b+y.b,x.e+y.e⟩
def mul (x y : Jet n) : Jet n := ⟨x.c*y.c,fun i => x.c*y.l i+y.c*x.l i,
  |x.c| *y.b+|y.c| *x.b+2*x.b*y.b,|x.c| *y.e+|y.c| *x.e+2*x.b*y.b⟩
end Jet

structure Bound (f : Vec n → ℝ) (j : Jet n) : Prop where
  origin : f 0=j.c
  pos : 0≤j.b
  global : ∀ x y : Vec n, ‖x‖≤1 → ‖y‖≤1 → |f x-f y|≤(j.b:ℝ)*‖x-y‖
  local' : ∀ x y : Vec n, ‖x‖≤1 → ‖y‖≤1 →
    |f x-f y-action j.l (x-y)|≤(j.e:ℝ)*‖x-y‖

namespace Bound
lemma affine (a : ℤ) (l : Row n) : Bound (fun x => a+action l x) (Jet.affine a l) := by
  refine ⟨by simp [Jet.affine,action],length_nonneg _,?_,?_⟩
  · intro x y _ _
    simpa [apply_diff,Jet.affine] using apply_bound l (x-y)
  intro x y _ _
  simp [Jet.affine,apply_diff]
lemma num (a : ℤ) : Bound (n:=n) (fun _ => (a:ℝ)) (Jet.num a) :=
  ⟨rfl,le_rfl,by intros; simp [Jet.num],by intros; simp [Jet.num,action]⟩

variable {f g : Vec n → ℝ} {j k : Jet n}

lemma deviation (hf : Bound f j) (x : Vec n) (hx : ‖x‖≤1) :
    |f x-j.c|≤(j.b:ℝ) := by
  have h := hf.global x 0 hx (by simp)
  rw [hf.origin,sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (by exact_mod_cast hf.pos) hx)

lemma add (hf : Bound f j) (hg : Bound g k) : Bound (fun x => f x+g x) (j.add k) := by
  refine ⟨by simp [hf.origin,hg.origin,Jet.add],add_nonneg hf.pos hg.pos,?_,?_⟩
  · intro x y hx hy
    rw [show f x+g x-(f y+g y)=f x-f y+(g x-g y) by ring]
    simpa only [Jet.add,Int.cast_add,add_mul] using
      (abs_add_le ..).trans (add_le_add (hf.global x y hx hy) (hg.global x y hx hy))
  intro x y hx hy
  simp only [Jet.add,Int.cast_add,add_mul,apply_add]
  rw [show f x+g x-(f y+g y)-(action j.l (x-y)+action k.l (x-y))=
    (f x-f y-action j.l (x-y))+(g x-g y-action k.l (x-y)) by ring]
  exact (abs_add_le ..).trans (add_le_add (hf.local' x y hx hy) (hg.local' x y hx hy))

lemma sub (hf : Bound f j) (hg : Bound g k) : Bound (fun x => f x-g x) (j.sub k) := by
  refine ⟨by simp [hf.origin,hg.origin,Jet.sub],add_nonneg hf.pos hg.pos,?_,?_⟩
  · intro x y hx hy
    rw [show f x-g x-(f y-g y)=f x-f y-(g x-g y) by ring]
    simpa only [Jet.sub,Int.cast_add,add_mul] using
      (abs_sub ..).trans (add_le_add (hf.global x y hx hy) (hg.global x y hx hy))
  intro x y hx hy
  simp only [Jet.sub,Int.cast_add,add_mul,apply_sub]
  rw [show f x-g x-(f y-g y)-(action j.l (x-y)-action k.l (x-y))=
    (f x-f y-action j.l (x-y))-(g x-g y-action k.l (x-y)) by ring]
  exact (abs_sub ..).trans (add_le_add (hf.local' x y hx hy) (hg.local' x y hx hy))
end Bound

end FHTransfer.Validation
#print axioms FHTransfer.Validation.apply_bound
#print axioms FHTransfer.Validation.Bound.add
#print axioms FHTransfer.Validation.Bound.sub
#print axioms FHTransfer.Validation.length_nonneg
#print axioms FHTransfer.Validation.apply_add
#print axioms FHTransfer.Validation.apply_sub
#print axioms FHTransfer.Validation.apply_mul
#print axioms FHTransfer.Validation.apply_diff
#print axioms FHTransfer.Validation.apply_element
#print axioms FHTransfer.Validation.Bound.affine
#print axioms FHTransfer.Validation.Bound.num
#print axioms FHTransfer.Validation.Bound.deviation
