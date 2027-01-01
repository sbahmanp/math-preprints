import RecoverKernels
import SkewPairs

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example


open FHTransfer.Family
variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}
    {p : Point}
variable {P Q : Type} [AddCommGroup P] [Fintype P] [DecidableEq P]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {U : Kernel P} {V : Kernel Q}

def width (p : Point) := 2*p 0*p 1

/-- A strict condition that makes the first axial phase recoverable
without any assumptions about separation of the interior labels. -/
structure Peak (p : Point) : Prop where
  pos : 0<Family.delta p^2
  wide : 0<width p
  second : |2*p 2*p 3|<width p
  bulk : |2*(p 4*p 6-p 5*p 7)*(p 4*p 7+p 5*p 6)|<width p
  other : |2*(p 4*p 6+p 5*p 7)*(p 4*p 7-p 5*p 6)|<width p

lemma Peak.upper (h : Peak p) (i : Fin 8) :
    |shade (palette p i)|≤width p := by
  have eq1 : shade (palette p 0)=width p := by simp [palette,shade,width];ring
  have eq2 : shade (palette p 2)=2*p 2*p 3 := by simp [palette,shade];ring
  have eq4 : shade (palette p 4)=2*(p 4*p 6-p 5*p 7)*(p 4*p 7+p 5*p 6) := by
    simp [palette,shade];ring
  have eq5 : shade (palette p 5)= -(2*(p 4*p 6+p 5*p 7)*(p 4*p 7-p 5*p 6)) := by
    simp [palette,shade];ring
  have hc (j : Fin 8) : |shade (palette p (flip j))|=|shade (palette p j)| := by
    rw [←flip_val,shade,shade,←map_mul,conj_im,abs_neg]
  have h0 : |shade (palette p 0)|≤width p := by rw [eq1,abs_of_pos h.wide]
  have h2 : |shade (palette p 2)|≤width p := by rw [eq2];exact h.second.le
  have h4 : |shade (palette p 4)|≤width p := by rw [eq4];exact h.bulk.le
  have h5 : |shade (palette p 5)|≤width p := by rw [eq5,abs_neg];exact h.other.le
  fin_cases i
  · exact h0
  · exact (hc 0).le.trans h0
  · exact h2
  · exact (hc 2).le.trans h2
  · exact h4
  · exact h5
  · exact (hc 5).le.trans h5
  · exact (hc 4).le.trans h4

lemma Peak.attain (h : Peak p) (hk : alternating K.p) (L : Kernel G)
    {x : F} (hx : x≠0) : |shade (tile K L (gridA p) (x,0))|=width p := by
  rw [first_value K L _ hx]
  rcases signs hk _ hx with e|e
  · have : shade (((p 0):ℂ)+(p 1:ℂ)*K.p x)=width p := by simp [shade,e,width];ring
    exact (congrArg (fun a : ℝ => |a|) this).trans (abs_of_pos h.wide)
  have : shade (((p 0):ℂ)+(p 1:ℂ)*K.p x)= -width p := by simp [shade,e,width];ring
  exact (congrArg (fun a : ℝ => |a|) this).trans ((abs_neg _).trans (abs_of_pos h.wide))

lemma unit_width (hp : UnitPairs p) : Family.delta p^2+width p^2=1 := by
  unfold Family.delta width
  linear_combination (p 0^2+p 1^2+1)*hp.x

theorem projected_measure [Nontrivial P] {q : Point} (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p)
    (hm : 4≤Fintype.card F)
    (hp : UnitPairs p) (hq : UnitPairs q)
    (h1 : Peak p) (h2 : Peak q)
    (f : F × G ≃ P × Q)
    (hf : ∀ x y : F × G, x≠y →
      shade (tile K L (gridA p) (x-y))=shade (tile U V (gridA q) (f x-f y))) :
    Family.delta p^2=Family.delta q^2 := by
  have hw : width p≤width q := by
    haveI : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,hx⟩ := exists_ne (0:F)
    have h : (x,(0:G))≠0 := by simp [hx]
    have hd := hf _ _ h
    rw [sub_zero] at hd
    obtain ⟨i,hi,_⟩ := colors hu hv q _ (sub_ne_zero.mpr (f.injective.ne h))
    rw [←h1.attain hk L hx,hd,hi]
    exact h2.upper i
  have ht : width q≤width p := by
    obtain ⟨y,hy⟩ := exists_ne (0:P)
    have h : (y,(0:Q))≠0 := by simp [hy]
    have hn' := f.symm.injective.ne h
    have hd := hf _ _ hn'
    rw [f.apply_symm_apply,f.apply_symm_apply,sub_zero] at hd
    obtain ⟨i,hi,_⟩ := colors hk hl p _ (sub_ne_zero.mpr hn')
    rw [←h2.attain hu V hy,←hd,hi]
    exact h1.upper i
  have h := unit_width hp
  rw [hw.antisymm ht] at h
  exact add_right_cancel (h.trans (unit_width hq).symm)

theorem measure [Nontrivial P] {q : Point} (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G)
    (hp : UnitPairs p) (hq : UnitPairs q)
    (h1 : Peak p) (h2 : Peak q) (hs : Separated (palette q))
    (hc : Congruent (sheet (tile K L (gridA p))) (sheet (tile U V (gridA q)))) :
    Family.delta p^2=Family.delta q^2 := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨f,_,hf⟩ := he.descend (all_recurrent hk hl hm hn) (palette_clear hu hv hs)
  exact projected_measure hk hl hu hv hm hp hq h1 h2 f hf

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.Peak.upper
#print axioms FHTransfer.Recognition.Peak.attain
#print axioms FHTransfer.Recognition.unit_width
#print axioms FHTransfer.Recognition.measure
#print axioms FHTransfer.Recognition.projected_measure
