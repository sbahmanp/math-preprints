import TradeMatch
import PowerReject

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} {X Y : Matrix T T ℂ} {m : Equiv.Perm T}

def jump (X Y : Matrix T T ℂ) (m : Equiv.Perm T) (i : T) := X i (m i)-Y i (m i)

lemma Matching.nz (h : Matching X Y m) (i : T) : jump X Y m i≠0 :=
  sub_ne_zero.mpr ((h.edges _ _).mpr rfl)

lemma Matching.off (h : Matching X Y m) {i j : T} (hij : j≠m i) :
    Y (m i) (m j)=X (m i) (m j) :=
  (h.common (m.injective.ne hij)).symm

variable [Fintype T] [DecidableEq T]

/-- Restrict X(X−Y)=−(X−Y)Y to a matching support. -/
lemma Matching.intertwine (h : Matching X Y m) (hx : Conference X) (hy : Conference Y)
    (i j : T) : X i j*jump X Y m j= -(jump X Y m i)*Y (m i) (m j) := by
  have h0 : X*(X-Y)= -((X-Y)*Y) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hx.square,hy.square];abel
  have he := congrArg (fun B : Matrix T T ℂ => B i (m j)) h0
  simp only [Matrix.neg_apply,mul_apply] at he
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (m i) (Finset.mem_univ _)] at he
  · simpa only [jump,Matrix.sub_apply,neg_mul] using he
  · intro k _ hk
    simp [h.common hk]
  intro k _ hk
  simp [h.common (m.injective.ne (Ne.symm hk))]

lemma Matching.equal_jump (h : Matching X Y m) (hx : Conference X) (hy : Conference Y)
    (i j : T) : ‖jump X Y m i‖=‖jump X Y m j‖ := by
  by_cases g : i=j
  · rw [g]
  have e := congrArg norm (h.intertwine hx hy i j)
  simpa [norm_mul,hx.unit i j g,hy.unit (m i) (m j) (m.injective.ne g)] using e.symm

theorem Matching.complement (h : Matching X Y m) (hx : Conference X) (hy : Conference Y)
    [Nonempty T] : Moves (-X) Y m := by
  obtain ⟨r⟩ := ‹Nonempty T›
  let a (i : T) := jump X Y m i/jump X Y m r
  have ha (i : T) : ‖a i‖=1 := by
    unfold a
    rw [norm_div,h.equal_jump hx hy i r]
    exact div_self (norm_ne_zero_iff.mpr (h.nz _))
  refine ⟨a,ha,?_⟩
  intro i j
  have he : -(X i j)*a j=a i*Y (m i) (m j) := by
    unfold a
    rw [←mul_div_assoc,neg_mul,h.intertwine hx hy,neg_mul,neg_neg,div_mul_eq_mul_div]
  rw [Matrix.neg_apply,←he,mul_assoc,unit_cancel (ha j),mul_one]

theorem Matching.triple (h : Matching X Y m) (hx : Conference X) (hy : Conference Y)
    {i j k : T} (hij : j≠m i) (hik : k≠m i) (hjk : k≠m j) :
    tri X i j k= -tri X (m i) (m j) (m k) := by
  letI : Nonempty T := ⟨i⟩
  have he := (h.complement hx hy).triangle i j k
  have h1 : -tri X i j k=tri Y (m i) (m j) (m k) := (tri_neg i j k).symm.trans he
  unfold tri Obstruction.ratio at h1 ⊢
  rw [h.off hij,h.off hik,h.off hjk] at h1
  exact neg_eq_iff_eq_neg.mp h1

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Matching.nz
#print axioms FHTransfer.Trades.Matching.off
#print axioms FHTransfer.Trades.Matching.intertwine
#print axioms FHTransfer.Trades.Matching.equal_jump
#print axioms FHTransfer.Trades.Matching.complement
#print axioms FHTransfer.Trades.Matching.triple
