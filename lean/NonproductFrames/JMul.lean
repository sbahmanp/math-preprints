import JBound

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {n : ℕ}

namespace Bound
variable {f g : Vec n → ℝ} {j k : Jet n}

lemma part {a b x y : ℝ} (h : |a|≤x) (w : |b|≤y) : |a*b|≤x*y := by
  rw [abs_mul]
  exact mul_le_mul h w (abs_nonneg _) ((abs_nonneg _).trans h)

lemma calc_mul {a b c d p q r s A B D X Y : ℝ}
    (ha : |a-p|≤A) (hd : |d-q|≤B)
    (he : |a-b|≤A*D) (hf : |c-d|≤B*D)
    (hg : |a-b-r|≤X*D) (hh : |c-d-s|≤Y*D) :
    |a*c-b*d-(p*s+q*r)|≤(|p| *Y+|q| *X+2*A*B)*D := by
  rw [show a*c-b*d-(p*s+q*r)=p*(c-d-s)+q*(a-b-r)+
    ((a-p)*(c-d)+(d-q)*(a-b)) by ring]
  calc
    _ ≤ |p| *(Y*D)+|q| *(X*D)+(A*(B*D)+B*(A*D)) :=
      (abs_add_le ..).trans (add_le_add
        ((abs_add_le ..).trans (add_le_add (part le_rfl hh) (part le_rfl hg)))
        ((abs_add_le ..).trans (add_le_add (part ha hf) (part hd he))))
    _ = _ := by ring

lemma mul (hf : Bound f j) (hg : Bound g k) : Bound (fun x => f x*g x) (j.mul k) := by
  refine ⟨by simp [Jet.mul,hf.origin,hg.origin],?_,?_,?_⟩
  · have hp := hf.pos
    have hq := hg.pos
    change 0≤|j.c| *k.b+|k.c| *j.b+2*j.b*k.b
    positivity
  · intro x y hx hy
    have h1 := hf.global x y hx hy
    have h2 := hg.global x y hx hy
    have h := calc_mul (r:=0) (s:=0) (X:=j.b) (Y:=k.b)
      (hf.deviation x hx) (hg.deviation y hy) h1 h2 (by simpa using h1) (by simpa using h2)
    simpa [Jet.mul] using h
  intro x y hx hy
  have h := calc_mul (hf.deviation x hx) (hg.deviation y hy)
    (hf.global x y hx hy) (hg.global x y hx hy)
    (hf.local' x y hx hy) (hg.local' x y hx hy)
  simpa [Jet.mul,apply_add,apply_mul] using h

end Bound

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Bound.mul
#print axioms FHTransfer.Validation.Bound.part
#print axioms FHTransfer.Validation.Bound.calc_mul
