import TradeSigns

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T] [DecidableEq T]
variable {X Y : Matrix T T ℂ} {m : Equiv.Perm T}

lemma phase_of_conference (hx : Conference X) : Phase X :=
  ⟨hx.diag,hx.unit,fun i j => (hx.herm i j).symm⟩

lemma neg_conference (hx : Conference X) : Conference (-X) := by
  refine ⟨fun i => by simp [hx.diag],fun i j => by simp [hx.herm i j],
    fun i j h => by simp [hx.unit _ _ h],?_⟩
  rw [neg_mul,mul_neg,neg_neg,hx.square]

lemma move_square (hx : Conference X) (he : Moves Y X m) : Conference Y := by
  obtain ⟨a,ha,h⟩ := he
  refine ⟨?_,?_,?_,?_⟩
  · intro i;rw [h,hx.diag,mul_zero,zero_mul]
  · intro i j
    rw [h,h,map_mul,map_mul,starRingEnd_self_apply,hx.herm]
    ring
  · intro i j hne
    rw [h,norm_mul,norm_mul,norm_conj,ha,ha,hx.unit _ _ (m.injective.ne hne),one_mul,one_mul]
  ext i j
  have term (k : T) : Y i k*Y k j=a i*(X (m i) (m k)*X (m k) (m j))*conj (a j) := by
    rw [h,h]
    calc
      _ = a i*(X (m i) (m k)*X (m k) (m j))*conj (a j)*(a k*conj (a k)) := by ring
      _ = _ := by rw [unit_cancel (ha k),mul_one]
  rw [Matrix.mul_apply]
  simp_rw [term]
  rw [←Finset.sum_mul,←Finset.mul_sum,Equiv.sum_comp m (fun k => X (m i) k*X k (m j)),
    ←Matrix.mul_apply,hx.square]
  by_cases hij : i=j
  · subst j
    simp
    rw [mul_right_comm,unit_cancel (ha i),one_mul]
  simp [hij,m.injective.ne hij]

theorem Reverses.extend (h : Reverses X m) (hx : Conference X)
    (hp : Pairing m) (hn : 5≤Fintype.card T) :
    ∃ Y : Matrix T T ℂ, Conference Y ∧ Moves Y (-X) m ∧
      ∀ i j, j≠m i → X i j=Y i j := by
  have ha := phase_of_conference hx
  obtain ⟨a,hu,he⟩ := switch_away ha (partner_phase ha m) (h.agree hp) hp hn
  let Y := Matrix.of (fun i j => a i*partnerNeg X m i j*conj (a j))
  have hy : Moves Y (-X) m := ⟨a,hu,fun _ _ => rfl⟩
  exact ⟨Y,move_square (neg_conference hx) hy,hy,he⟩

lemma matching_of_partial (hx : Conference X) (hy : Conference Y)
    (hp : Pairing m) (hd : X≠Y) (h : ∀ i j, j≠m i → X i j=Y i j) :
    Matching X Y m := by
  have sub (i : T) : changes X Y i ⊆ {m i} := by
    intro j hj
    exact Finset.mem_singleton.mpr (by by_contra hn; exact (changed.mp hj) (h i j hn))
  have hs : distance X Y≤Fintype.card T := by
    have hh : distance X Y≤∑ _i : T, (1:ℕ) := Finset.sum_le_sum (fun i _ => by
      simpa using Finset.card_le_card (sub i))
    simpa using hh
  refine ⟨hp.back,hp.free,?_⟩
  intro i j
  constructor
  · intro hij
    exact Finset.mem_singleton.mp (sub i (changed.mpr hij))
  rintro rfl
  obtain ⟨k,hk,_⟩ := unique_columns hx hy hd hs i
  rwa [←Finset.mem_singleton.mp (sub i (changed.mpr hk))]

end FHTransfer.Trades
#print axioms FHTransfer.Trades.phase_of_conference
#print axioms FHTransfer.Trades.neg_conference
#print axioms FHTransfer.Trades.move_square
#print axioms FHTransfer.Trades.Reverses.extend
#print axioms FHTransfer.Trades.matching_of_partial
