import QBuild

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

lemma orthogonal {x y : ℝ} (hu : x^2+y^2=1) {a b : ℂ}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hz : a*conj b+b*conj a=0) :
    ‖(x:ℂ)*a+(y:ℂ)*b‖=1 := by
  have hp : a*conj a=1 := by rw [Complex.mul_conj',ha]; norm_num
  have hq : b*conj b=1 := by rw [Complex.mul_conj',hb]; norm_num
  have hh : (x:ℂ)^2+(y:ℂ)^2=1 := by exact_mod_cast hu
  let v := (x:ℂ)*a+(y:ℂ)*b
  have he : v*conj v=1 := by
    unfold v
    simp only [map_add,map_mul,Complex.conj_ofReal]
    linear_combination hh+(x:ℂ)^2*hp+(y:ℂ)^2*hq+(x:ℂ)*y*hz
  rw [Complex.mul_conj',←Complex.ofReal_pow] at he
  have ht : ‖v‖^2=1 := Complex.ofReal_injective (by simpa using he)
  change ‖v‖=1
  nlinarith [norm_nonneg v]

lemma norm_prod {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) : ‖a*b‖=1 := by
  rw [norm_mul,ha,hb,one_mul]

lemma rotate_even {x y : ℝ} (hu : x^2+y^2=1) {a : ℂ} (ha : ‖a‖=1)
    (hz : conj a=a) : ‖(x:ℂ)+I*y*a‖=1 := by
  have ht : ‖I*a‖=1 := by rw [norm_mul,Complex.norm_I,ha,one_mul]
  have hh : 1*conj (I*a)+(I*a)*conj (1:ℂ)=0 := by simp [hz]
  simpa [mul_left_comm,mul_assoc] using orthogonal hu norm_one ht hh

lemma rotate_swap {x y : ℝ} (hu : x^2+y^2=1) {a : ℂ} (ha : ‖a‖=1)
    (hz : conj a=a) : ‖I*x+(y:ℂ)*a‖=1 := by
  have hh : I*conj a+a*conj I=0 := by simp [hz,mul_comm]
  simpa [mul_comm I] using orthogonal hu Complex.norm_I ha hh

lemma rotate_odd {x y : ℝ} (hu : x^2+y^2=1) {a : ℂ} (ha : ‖a‖=1)
    (hz : conj a= -a) : ‖(x:ℂ)+(y:ℂ)*a‖=1 := by
  have hh : 1*conj a+a*conj (1:ℂ)=0 := by simp [hz]
  simpa using orthogonal hu norm_one ha hh

lemma rotate_free {x y : ℝ} (hu : x^2+y^2=1) : ‖(x:ℂ)+I*y‖=1 := by
  simpa using rotate_even hu (a:=1) norm_one (by simp)

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K : Kernel F) (L : Kernel G)

lemma even_value (h : quiet K.p) (x : F) : conj (K.p x)=K.p x :=
  (refl_entry K.adj x).trans (h x)

lemma odd_value (h : alternating K.p) (x : F) : conj (K.p x)= -K.p x :=
  (refl_entry K.adj x).trans (h x)

lemma origin (p : Grid) : tile K L p 0=(p.1.1:ℂ) := by
  simp [tile,tensor,series,delta,rest,K.zero,L.zero]

lemma first_value (p : Grid) {x : F} (hx : x≠0) :
    tile K L p (x,0)=(p.2.1.1:ℂ)+(p.2.2.1:ℂ)*K.p x := by
  simp [tile,tensor,series,delta,rest,hx,L.zero,mul_comm]

lemma second_value (p : Grid) {x : G} (hx : x≠0) :
    tile K L p (0,x)=(p.1.2.1:ℂ)+(p.1.2.2:ℂ)*L.p x := by
  simp [tile,tensor,series,delta,rest,hx,K.zero]

lemma outer_value (p : Grid) {x : F} {y : G} (hx : x≠0) (hy : y≠0) :
    tile K L p (x,y)=
    ((p.2.1.2.1:ℂ)+(p.2.1.2.2:ℂ)*L.p y)+K.p x*((p.2.2.2.1:ℂ)+(p.2.2.2.2:ℂ)*L.p y) := by
  simp [tile,tensor,series,delta,rest,hx,hy]

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.orthogonal
#print axioms FHTransfer.Bridge.Deform.PairsLift.rotate_even
#print axioms FHTransfer.Bridge.Deform.PairsLift.rotate_swap
#print axioms FHTransfer.Bridge.Deform.PairsLift.rotate_odd
#print axioms FHTransfer.Bridge.Deform.PairsLift.outer_value
#print axioms FHTransfer.Bridge.Deform.PairsLift.norm_prod
#print axioms FHTransfer.Bridge.Deform.PairsLift.rotate_free
#print axioms FHTransfer.Bridge.Deform.PairsLift.even_value
#print axioms FHTransfer.Bridge.Deform.PairsLift.odd_value
#print axioms FHTransfer.Bridge.Deform.PairsLift.origin
#print axioms FHTransfer.Bridge.Deform.PairsLift.first_value
#print axioms FHTransfer.Bridge.Deform.PairsLift.second_value
