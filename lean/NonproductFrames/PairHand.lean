import PairCycle

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.PairForm
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition

variable {T U : Type} {X : Site T → Site T → ℂ} {Y : Site U → Site U → ℂ}

/-- A triangle meeting three pairs has a fixed orientation sign.
Conjugation reverses this sign. -/
theorem no_reversal [Fintype T] [DecidableEq T] (ht : 3≤Fintype.card T)
    (hx : Phase X) (ox : Oriented X) (oy : Oriented Y) {e : Site T ≃ Site U}
    (he : ∀ x, e (twin x)=twin (e x))
    (hc : ∀ x y z, tri X x y z=conj (tri Y (e x) (e y) (e z))) : False := by
  haveI : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne T
  obtain ⟨k,hik,hjk⟩ := third_choice ht i j
  let x : Site T := (i,false)
  let y : Site T := (j,false)
  let z : Site T := (k,false)
  have hne {a b : Site T} (h : a.1≠b.1) : a≠b := fun hh => h (congrArg Prod.fst hh)
  have hd {a b : Site T} (h : a.1≠b.1) : (e a).1≠(e b).1 := by
    intro g
    have q := same_site (e.injective.ne (hne h)) g
    rw [←he] at q
    exact h (show (twin a).1=b.1 from congrArg Prod.fst (e.injective q.symm))
  have hxy : x.1≠y.1 := hij
  have hxz : x.1≠z.1 := hik
  have hyz : y.1≠z.1 := hjk
  have h1 : orient X x y z=conj (orient Y (e x) (e y) (e z)) := by
    simp only [orient,linked,hc,he,map_mul]
  rw [ox x y z hxy hxz hyz,oy _ _ _ (hd hxy) (hd hxz) (hd hyz),map_mul,
    Complex.conj_I,map_pow,←hc] at h1
  have hn := nz_of_unit (hx.tri_unit (hne hxy) (hne hxz) (hne hyz))
  have hi := mul_right_cancel₀ (pow_ne_zero 2 hn) h1
  exact Complex.I_ne_zero (by linear_combination hi/2)

variable {G H : Type} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]
    {A : G → ℂ} {D : H → ℂ}

def diff (A : G → ℂ) (i j : G) : ℂ := A (i-j)

omit [DecidableEq G] in
lemma phase_diff (ha : Clear A) (h0 : A 0=0) : Phase (diff A) := by
  refine ⟨fun i => by simp [diff,h0],fun _ _ h => ha.unit _ (sub_ne_zero.mpr h),?_⟩
  intro i j
  rw [diff,diff,refl_entry ha.herm,neg_sub]

lemma exact_companion (h0 : A 0=0) : sheet A=companion (diff A) := by
  funext x y
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;> by_cases h : x=y <;>
    simp [companion,paired,mirror,diff,sheet,h,h0]

theorem tracks_sign [Fintype G] [Fintype H] (hg : 3≤Fintype.card G)
    (hh : 4≤Fintype.card H) (ha : Clear A) (hd : Clear D)
    (h0 : A 0=0) (h1 : D 0=0) {b : Bool} {e : Site G ≃ Site H}
    (hc : Tracks b A D e) : b=false := by
  cases b with
  | false => rfl
  | true =>
    have hp := phase_diff ha h0
    have hx : Phase (sheet A) := by rw [exact_companion h0]; exact paired_phase hp hp.mirrored
    have ox : Oriented (sheet A) := by rw [exact_companion h0]; exact companion_oriented _
    have oy : Oriented (sheet D) := by rw [exact_companion h1]; exact companion_oriented _
    exact (no_reversal hg hx ox oy (hc.partner hh ha hd) hc).elim

end FHTransfer.PairForm
#print axioms FHTransfer.PairForm.no_reversal
#print axioms FHTransfer.PairForm.phase_diff
#print axioms FHTransfer.PairForm.exact_companion
#print axioms FHTransfer.PairForm.tracks_sign
