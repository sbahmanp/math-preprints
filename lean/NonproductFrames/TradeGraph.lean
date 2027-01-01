import TradeUnique

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} {m : Equiv.Perm T}

structure Pairing (m : Equiv.Perm T) : Prop where
  back : ∀ i, m (m i)=i
  free : ∀ i, m i≠i

def Edge (m : Equiv.Perm T) (i j : T) := i≠j ∧ j≠m i

variable {i j k : T}

lemma Edge.symm (he : Edge m i j) (hp : Pairing m) : Edge m j i := by
  refine ⟨he.1.symm,?_⟩
  intro h
  apply he.2
  rw [h,hp.back]

lemma Pairing.replace (hp : Pairing m) (he : Edge m i j) (h : ¬Edge m i k) :
    Edge m k j := by
  by_cases g : i=k
  · rwa [←g]
  have e : k=m i := by by_contra u;exact h ⟨g,u⟩
  rw [e,Edge,hp.back]
  exact ⟨he.2.symm,he.1.symm⟩

lemma common_vertex [Fintype T] (hn : 5≤Fintype.card T) (m : Equiv.Perm T) (i j : T) :
    ∃ k, Edge m i k ∧ Edge m j k := by
  classical
  have h : ∃ k : T, k∉({i,m i,j,m j} : Finset T) := by
    by_contra! e
    have hc := Finset.card_le_card (show (Finset.univ : Finset T)⊆{i,m i,j,m j} from fun k _ => e k)
    have ha := Finset.card_insert_le i {m i,j,m j}
    have hb := Finset.card_insert_le (m i) {j,m j}
    have hd := Finset.card_insert_le j {m j}
    rw [Finset.card_singleton] at hd
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨k,hk⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact ⟨k,⟨Ne.symm hk.1,hk.2.1⟩,Ne.symm hk.2.2.1,hk.2.2.2⟩

/-- A function on directed edges with zero phase around each triangle. -/
structure Gain (m : Equiv.Perm T) (g : T → T → ℂ) : Prop where
  unit : ∀ i j, Edge m i j → ‖g i j‖=1
  rev : ∀ i j, Edge m i j → g j i=conj (g i j)
  chain : ∀ i j k, Edge m i j → Edge m j k → Edge m i k → g i j*g j k=g i k

variable {g : T → T → ℂ}

lemma Gain.bridge [Fintype T] (hg : Gain m g) (hp : Pairing m) (hn : 5≤Fintype.card T)
    {r x y : T} (a : Edge m i x) (b : Edge m x r) (c : Edge m i y) (d : Edge m y r) :
    g i x*g x r=g i y*g y r := by
  by_cases h : Edge m i r
  · rw [hg.chain _ _ _ a b h,hg.chain _ _ _ c d h]
  have step {s t : T} (u : Edge m i s) (v : Edge m s r) (z : Edge m i t)
      (w : Edge m t r) (e : Edge m s t) : g i s*g s r=g i t*g t r := by
    rw [←hg.chain _ _ _ e w v,←mul_assoc,hg.chain _ _ _ u e z]
  by_cases hxy : Edge m x y
  · exact step a b c d hxy
  obtain ⟨t,ht,ht'⟩ := common_vertex hn m i x
  have hr := (hp.replace ht h).symm hp
  have hy := hp.replace ht' hxy
  exact (step a b ht hr ht').trans (step c d ht hr hy).symm

/-- Triangles suffice on the complement of a matching with at least three pairs. -/
theorem Gain.potential [Fintype T] (hg : Gain m g) (hp : Pairing m) (hn : 5≤Fintype.card T) :
    ∃ a : T → ℂ, (∀ i, ‖a i‖=1) ∧ ∀ i j, Edge m i j → g i j=a i*conj (a j) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card T by omega)
  choose f h1 h2 using fun i => common_vertex hn m i r
  let a (i : T) := g i (f i)*g (f i) r
  have ha (i : T) : ‖a i‖=1 := by
    unfold a
    rw [norm_mul,hg.unit _ _ (h1 i),hg.unit _ _ ((h2 i).symm hp),one_mul]
  have to_anchor {x y : T} (h : Edge m x y) (hy : Edge m y r) : g x y=a x*conj (a y) := by
    have h4 : a x=g x y*g y r := hg.bridge hp hn (h1 x) ((h2 x).symm hp) h hy
    have h5 : a y=g y r := hg.chain _ _ _ (h1 y) ((h2 y).symm hp) hy
    rw [h4,h5,mul_assoc,unit_cancel (hg.unit _ _ hy),mul_one]
  refine ⟨a,ha,?_⟩
  intro x y h
  by_cases h3 : Edge m y r
  · exact to_anchor h h3
  have h4 := (hp.replace (h.symm hp) h3).symm hp
  rw [hg.rev _ _ (h.symm hp),to_anchor (h.symm hp) h4,map_mul,starRingEnd_self_apply,mul_comm]

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Edge.symm
#print axioms FHTransfer.Trades.Pairing.replace
#print axioms FHTransfer.Trades.common_vertex
#print axioms FHTransfer.Trades.Gain.bridge
#print axioms FHTransfer.Trades.Gain.potential
