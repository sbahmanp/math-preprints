import TradeLine

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift Skew

variable {G : Type} [Fintype G]

lemma leave_four (hn : 5≤Fintype.card G) (a b c d : G) :
    ∃ t, a≠t ∧ b≠t ∧ c≠t ∧ d≠t := by
  classical
  have h : ∃ t : G, t∉({a,b,c,d} : Finset G) := by
    by_contra! e
    have hc := Finset.card_le_card (show (Finset.univ : Finset G)⊆{a,b,c,d} from fun t _ => e t)
    have ha := Finset.card_insert_le a {b,c,d}
    have hb := Finset.card_insert_le b {c,d}
    have hd := Finset.card_insert_le c {d}
    rw [Finset.card_singleton] at hd
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨t,ht⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  exact ⟨t,Ne.symm ht.1,Ne.symm ht.2.1,Ne.symm ht.2.2.1,Ne.symm ht.2.2.2⟩

variable [AddCommGroup G] [DecidableEq G] {L : Kernel G}

lemma no_opposition (hl : alternating L.p) (hn : 4≤Fintype.card G)
    {d : G} (hd : d≠0)
    (h : ∀ u, u≠0 → u≠d → L.p u=L.p (d-u)) : False := by
  have ht (u : G) :
      L.p (d-u)*L.p u=(if u=0 then (1:ℂ) else 0)+(if u=d then 1 else 0)-1 := by
    by_cases hu : u=0
    · subst u;simp [L.zero,hd.symm]
    by_cases hv : u=d
    · subst u;simp [L.zero,hd]
    rw [←h u hu hv,if_neg hu,if_neg hv]
    rcases signs hl u hu with a|a <;> simp [a]
  have h1 := congrFun L.square d
  simp only [conv_sum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,delta,if_neg hd,Pi.one_apply,
    mul_zero,zero_sub] at h1
  simp_rw [ht] at h1
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib] at h1
  have h2 : (Fintype.card G:ℂ)=3 := by linear_combination -h1
  have he : Fintype.card G=3 := by exact_mod_cast h2
  omega

end FHTransfer.Trades
#print axioms FHTransfer.Trades.leave_four
#print axioms FHTransfer.Trades.no_opposition
