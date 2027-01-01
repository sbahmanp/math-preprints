import TradeSpin

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : F × G → ℂ} {e : Equiv.Perm (Site (F × G))}

lemma Rival.cubic (h : Rival (sheet A) e) (ha : Clear A) (h0 : A 0=0)
    (hm : Fintype.card F=3) (hn : 3≤Fintype.card G) (hf : Within e)
    {x : Site (F × G)} (hx : x.1≠(other e x).1) :
    spin A x (other e x)^3=1 := by
  obtain ⟨c,a,b⟩ := third_choice hn x.1.2 (e x).1.2
  have hp := phase_diff ha h0
  have ph : Phase (sheet A) := by rw [exact_companion h0];exact paired_phase hp hp.mirrored
  have co : Coherent (sheet A) := by rw [exact_companion h0];exact paired_coherent hp hp.mirrored
  let q (j : F × Bool) := tri (sheet A) x (other e x) (sliceAt c j)
  have hh : (∏ j : F × Bool, q j)=1 := by
    exact Finset.prod_involution (fun j _ => slicePerm e c j)
      (fun j _ => h.slice_product ph co hf hx a b j)
      (fun j _ _ => hf.free h.pairing c j) (fun _ _ => Finset.mem_univ _)
      (fun j _ => hf.back h.pairing c j)
  have he (j : F) : q (j,true)*q (j,false)=spin A x (other e x) := by
    have h1 : x.1≠(j,c) := fun g => a (congrArg Prod.snd g)
    have h2 : (other e x).1≠(j,c) := fun g => a ((hf x).symm.trans (congrArg Prod.snd g))
    exact natural_product (z:=((j,c),true)) ha h1 h2
  rw [Fintype.prod_prod_type] at hh
  simpa [Fintype.prod_bool,he,hm] using hh

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift Skew
variable {K : Kernel F} {L : Kernel G} {p : Point}

theorem Rival.twins_three (h : Rival (sheet (tile K L (gridA p))) e)
    (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    (hm : Fintype.card F=3) (hn : 6≤Fintype.card G) (x : Site (F × G)) :
    other e x=twin x := by
  apply same_site (h.pairing.other_free x).symm
  by_contra g
  have ht : 3≤Fintype.card G := by omega
  obtain ⟨c,a,b⟩ := third_choice ht x.1.2 (e x).1.2
  have hf : Within e := h.fiber hk hl hs hn
  obtain ⟨z,hz⟩ := hf.crosses h.pairing hm c
  have ho := h.outside hk hl hs hf g a b z
  have ha := palette_clear hk hl hs
  have hc := h.cubic ha (by simp [hollow]) hm ht hf ho
  exact spin_not_cubic ha ho (Ne.symm hz) hc

theorem Rival.preserves (h : Rival (sheet (tile K L (gridA p))) e)
    (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    (hm : Fintype.card F=3 ∨ 6≤Fintype.card F) (hn : 6≤Fintype.card G) (x : Site (F × G)) :
    e (twin x)=twin (e x) := by
  have ht : other e x=twin x := by
    rcases hm with hh|hh
    · exact h.twins_three hk hl hs hh hn x
    exact h.twins_large hk hl hs hh hn x
  rw [←ht,h.pairing.map_other]

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Rival.cubic
#print axioms FHTransfer.Trades.Rival.twins_three
#print axioms FHTransfer.Trades.Rival.preserves
