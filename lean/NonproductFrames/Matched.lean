import STwin

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {C : Type} {A : G → ℂ} {e : Site G ≃ Bool × C}

/-- Two enumerated halves of the set of sites. -/
def leftHalf (e : Site G ≃ Bool × C) (i : C) : Site G := e.symm (false,i)
def rightHalf (e : Site G ≃ Bool × C) (i : C) : Site G := e.symm (true,i)

omit [AddCommGroup G] [DecidableEq G] in
lemma halves_disjoint (e : Site G ≃ Bool × C) (i j : C) :
    leftHalf e i ≠ rightHalf e j := by simp [leftHalf,rightHalf]

omit [AddCommGroup G] [DecidableEq G] in
lemma twin_involutive (x : Site G) : twin (twin x)=x := by simp [twin]

omit [AddCommGroup G] [DecidableEq G] in
lemma twin_ne_self (x : Site G) : twin x≠x := by rcases x with ⟨_,_|_⟩ <;> simp [twin]

lemma Clear.witness (h : Clear A) {x y : Site G} (hne : x≠y)
    (hnt : twin x≠y) : Signed A (sheet A x y) := by
  apply h.signed
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;> simp_all [twin]

omit [DecidableEq G] in
lemma Clear.isolated (h : Clear A) {u a b c : ℂ} (hu : u.re=0)
    (ha : Signed A a) (hb : Signed A b) (hc : Signed A c)
    (he : (u*a)^2=(b*c)^2) : False := by
  have hn := h.nonzero hb hc (ha.bar h)
  have hh : (u*a*conj a).re=0 := by
    rw [mul_assoc,Complex.mul_conj',ha.norm h]
    simpa using hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh'|hh'
  · rw [hh'] at hh
    exact hn hh
  rw [hh',neg_mul,neg_re,neg_eq_zero] at hh
  exact hn hh

def crossHalf (A : G → ℂ) (e : Site G ≃ Bool × C) (i j : C) : ℂ :=
  sheet A (leftHalf e i) (rightHalf e j)

def Balanced (A : G → ℂ) (e : Site G ≃ Bool × C) : Prop :=
  ∃ (w : C → ℂ) (s : ℂ), ∀ i j, crossHalf A e i j * crossHalf A e j i=s*w i*w j

lemma Balanced.square (h : Balanced A e) (i j : C) :
    (crossHalf A e i j * crossHalf A e j i)^2=
      (crossHalf A e i i * crossHalf A e j j)^2 := by
  obtain ⟨w,s,t⟩ := h
  rw [t i j,mul_pow (crossHalf A e i i),show _^2=s*w i*w i from (pow_two _).trans (t i i),
    show _^2=s*w j*w j from (pow_two _).trans (t j j)]
  ring

lemma Balanced.mirror (h : Balanced A e) (ha : Clear A) {i j : C} (hij : i≠j)
    (he : twin (leftHalf e i)=rightHalf e j) : twin (leftHalf e j)=rightHalf e i := by
  by_contra hc
  have h1 : twin (leftHalf e i)≠rightHalf e i := by rw [he]; simp [rightHalf,hij.symm]
  have h2 : twin (leftHalf e j)≠rightHalf e j := by
    rw [←he]
    intro hi
    have q := congrArg twin hi
    simp [twin_involutive,leftHalf] at q
    exact hij q.symm
  have hh : (crossHalf A e i j).re=0 := by rw [crossHalf,←he,twin_re]
  exact ha.isolated hh (ha.witness (halves_disjoint e j i) hc)
    (ha.witness (halves_disjoint e i i) h1) (ha.witness (halves_disjoint e j j) h2)
    (h.square i j)

lemma Balanced.propagate (h : Balanced A e) (ha : Clear A) {i : C}
    (he : twin (leftHalf e i)=rightHalf e i) (j : C) : twin (leftHalf e j)=rightHalf e j := by
  by_cases hij : i=j
  · rwa [←hij]
  by_contra hc
  have h1 : twin (leftHalf e i)≠rightHalf e j := by rw [he]; simp [rightHalf,hij]
  have h2 : twin (leftHalf e j)≠rightHalf e i := by
    rw [←he]
    intro hi
    have q := congrArg twin hi
    simp [twin_involutive,leftHalf] at q
    exact hij q.symm
  have hh : (crossHalf A e i i).re=0 := by rw [crossHalf,←he,twin_re]
  exact ha.isolated hh (ha.witness (halves_disjoint e j j) hc)
    (ha.witness (halves_disjoint e i j) h1) (ha.witness (halves_disjoint e j i) h2)
    (h.square i j).symm

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.halves_disjoint
#print axioms FHTransfer.Obstruction.twin_involutive
#print axioms FHTransfer.Obstruction.twin_ne_self
#print axioms FHTransfer.Obstruction.Clear.witness
#print axioms FHTransfer.Obstruction.Clear.isolated
#print axioms FHTransfer.Obstruction.Balanced.square
#print axioms FHTransfer.Obstruction.Balanced.mirror
#print axioms FHTransfer.Obstruction.Balanced.propagate
