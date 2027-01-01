import TradeSet

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T] [DecidableEq T] {X Y : Matrix T T ℂ}

/-- The weighing-matrix trade inequality, allowing an arbitrary bounded
matrix on the first side and only the same row Gram on the second. -/
theorem weight_bound {w : ℕ} (h : Xᴴ*X=(w:ℂ) • (1:Matrix T T ℂ)) (g : X*Xᴴ=Y*Yᴴ)
    (hu : ∀ i j, ‖X i j‖≤1) (hd : X≠Y) : w≤distance X Y := by
  obtain ⟨i,hi,hmin⟩ := least_support hd
  have ht := trade_energy h g hi
  have he : (w:ℝ)≤∑ _a ∈ active X Y, ∑ _b ∈ changes X Y i, (1:ℝ) := by
    refine ht.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
    nlinarith [hu a b,norm_nonneg (X a b)]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at he
  exact (show w≤(active X Y).card*(changes X Y i).card by exact_mod_cast he).trans (lower_count hmin)

lemma changed_symm (hx : Conference X) (hy : Conference Y) {i j : T}
    (h : X i j≠Y i j) : X j i≠Y j i := by
  rw [←hx.herm,←hy.herm]
  exact (starRingEnd ℂ).injective.ne h

lemma row_present (hx : Conference X) (hy : Conference Y) {i : T} :
    changes X Y i⊆active X Y := by
  intro j h
  exact affected_ne (changed_symm hx hy (changed.mp h))

lemma conference_norms (hx : Conference X) {R : Finset T} {j : T} (hj : j∈R) :
    (∑ i ∈ R, ‖X i j‖^2)+1=R.card := by
  have h (i : T) : ‖X i j‖^2=1-(if i=j then (1:ℝ) else 0) := by
    by_cases g : i=j
    · simp [g,hx.diag]
    simp [g,hx.unit i j g]
  simp [h,Finset.sum_sub_distrib,hj]

lemma conference_orthogonal (hx : Conference X) (hy : Conference Y)
    (hn : 1≤Fintype.card T) :
    Xᴴ*X=((Fintype.card T-1:ℕ):ℂ) • (1:Matrix T T ℂ) ∧ X*Xᴴ=Y*Yᴴ := by
  have ha (A : Matrix T T ℂ) (h : Conference A) : Aᴴ=A := by
    ext i j
    exact h.herm j i
  rw [ha X hx,ha Y hy,hx.square,hy.square,Nat.cast_sub hn,Nat.cast_one]
  exact ⟨rfl,rfl⟩

/-- Every affected row gives an extra diagonal loss, once at each
column where the row was changed. -/
theorem conference_row (hx : Conference X) (hy : Conference Y)
    {i : T} (hi : i∈active X Y) :
    Fintype.card T-1+(changes X Y i).card≤(active X Y).card*(changes X Y i).card := by
  have hn : 1≤Fintype.card T := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨h,g⟩ := conference_orthogonal hx hy hn
  have ht := trade_energy h g hi
  have he : ((Fintype.card T-1:ℕ):ℝ)+(changes X Y i).card≤
      ((active X Y).card:ℝ)*(changes X Y i).card := by
    apply (add_le_add_right ht ((changes X Y i).card:ℝ)).trans
    rw [Finset.sum_comm,←show (∑ _j ∈ changes X Y i, (1:ℝ))=(changes X Y i).card by simp,
      ←Finset.sum_add_distrib]
    have hc := Finset.sum_congr (s₁:=changes X Y i) rfl
      (fun j hj => conference_norms hx (row_present hx hy hj))
    rw [hc]
    simp [mul_comm]
  exact_mod_cast he

theorem conference_bound (hx : Conference X) (hy : Conference Y) (hd : X≠Y) :
    Fintype.card T≤distance X Y := by
  obtain ⟨i,hi,hm⟩ := least_support hd
  have hp := Finset.card_pos.mpr (affected.mp hi)
  have h := (conference_row hx hy hi).trans (lower_count hm)
  omega

end FHTransfer.Trades
#print axioms FHTransfer.Trades.weight_bound
#print axioms FHTransfer.Trades.changed_symm
#print axioms FHTransfer.Trades.row_present
#print axioms FHTransfer.Trades.conference_norms
#print axioms FHTransfer.Trades.conference_orthogonal
#print axioms FHTransfer.Trades.conference_row
#print axioms FHTransfer.Trades.conference_bound
