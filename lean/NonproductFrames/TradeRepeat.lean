import TradeTransport

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {H : Type} [AddCommGroup H] [DecidableEq H] {A : H → ℂ}
    {e : Equiv.Perm (Site H)}

omit [DecidableEq H] in
def Repeated (A : H → ℂ) (d : H) :=
  ∃ u v, u≠0 ∧ v≠0 ∧ d≠u ∧ d≠v ∧ u≠v ∧ A d=A u ∧ A d=A v

lemma Rival.rare (h : Rival (sheet A) e) (ha : Clear A) {x : Site H}
    (hx : x.1≠(other e x).1) : ¬Repeated A (x.1-(other e x).1) := by
  let y := other e x
  have hy : x.1≠y.1 := hx
  let copy (t : H) : Site H := (x.1-t,y.2)
  have fresh (u : H) (hu : u≠0) : x.1≠(copy u).1 := by
    intro he
    exact hu ((sub_sub_cancel x.1 u).symm.trans (sub_eq_zero.mpr he))
  have away (u : H) (hu : x.1-y.1≠u) : y≠copy u := by
    intro he
    exact hu ((congrArg (fun z : Site H => x.1-z.1) he).trans (sub_sub_cancel _ _))
  have same (u : H) (hu : u≠0) (he : A (x.1-y.1)=A u) :
      linked (sheet A) x y=linked (sheet A) x (copy u) := by
    have hn : x.1≠x.1-u := fresh u hu
    simp [linked,tri,Obstruction.ratio,sheet,twin,copy,hy,hn,he]
  rintro ⟨u,v,hu,hv,a,b,c,hu',hv'⟩
  apply h.at_most_two ha hx (fresh u hu) (fresh v hv) (away u a) (away v b) _
    (same u hu hu') (same v hv hv')
  intro hf
  have hsub := congrArg (fun z : Site H => x.1-z.1) hf
  exact c (by simpa [copy] using hsub)

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift Skew
variable {F : Type} [AddCommGroup F] [Fintype F] [DecidableEq F] {K : Kernel F}

lemma three_signs (hk : alternating K.p) (hm : 6≤Fintype.card F) {x : F} (hx : x≠0) :
    ∃ y z, y≠0 ∧ z≠0 ∧ x≠y ∧ x≠z ∧ y≠z ∧ K.p x=K.p y ∧ K.p x=K.p z := by
  obtain ⟨y,hy,he,hg⟩ := second_sign hk (by omega) hx
  have hs : ∃ z : F, z∉({0,x,-x,y,-y} : Finset F) := by
    by_contra! h
    have hh : (Finset.univ : Finset F)⊆{0,x,-x,y,-y} := fun i _ => h i
    have ht := Finset.card_le_card hh
    have h1 := Finset.card_insert_le (0:F) {x,-x,y,-y}
    have h2 := Finset.card_insert_le x {-x,y,-y}
    have h3 := Finset.card_insert_le (-x) {y,-y}
    have h4 := Finset.card_insert_le y {-y}
    rw [Finset.card_singleton] at h4
    rw [Finset.card_univ] at ht
    omega
  obtain ⟨z,hz⟩ := hs
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  obtain ⟨hz,h1,h2,h3,h4⟩ := hz
  by_cases h : K.p x=K.p z
  · exact ⟨y,z,hy,hz,he,Ne.symm h1,Ne.symm h3,hg,h⟩
  refine ⟨y,-z,hy,neg_ne_zero.mpr hz,he,fun a => h2 (by rw [a,neg_neg]),
    fun a => h4 (by rw [a,neg_neg]),hg,?_⟩
  rw [hk]
  rcases signs hk _ hx with q|q <;> rcases signs hk _ hz with r|r <;> simp_all

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Rival.rare
#print axioms FHTransfer.Trades.three_signs
