import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HD001

open scoped BigOperators RealInnerProductSpace

variable {ι E : Type*} [DecidableEq ι]
  [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ordinary sum of vectors over a deterministic mask. -/
def maskedSum (v : ι → E) (s : Finset ι) : E :=
  ∑ i ∈ s, v i

/-- Squared norm minus the same-realization sum of squared column contributions. -/
def discrepancy (v : ι → E) (s : Finset ι) : ℝ :=
  ‖maskedSum v s‖ ^ 2 - ∑ i ∈ s, ‖v i‖ ^ 2

/-- Sum of cross inner products across all oriented choices of the first half. -/
def cutSum (v : ι → E) (s : Finset ι) : ℝ :=
  ∑ t ∈ s.powerset, ⟪maskedSum v t, maskedSum v (s \ t)⟫

theorem cutSum_insert (v : ι → E) {a : ι} {s : Finset ι} (ha : a ∉ s) :
    cutSum v (insert a s) =
      2 * cutSum v s + (2 : ℝ) ^ s.card * ⟪v a, maskedSum v s⟫ := by
  unfold cutSum
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hconst : (2 : ℝ) ^ s.card * ⟪v a, maskedSum v s⟫ =
      ∑ _ ∈ s.powerset, ⟪v a, maskedSum v s⟫ := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  rw [hconst, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hts : t ⊆ s := Finset.mem_powerset.mp ht
  have hat : a ∉ t := fun h => ha (hts h)
  have hasd : a ∉ s \ t := fun h => ha (Finset.sdiff_subset h)
  have he : maskedSum v (s \ t) + maskedSum v t = maskedSum v s := by
    exact Finset.sum_sdiff hts
  rw [Finset.insert_sdiff_of_notMem s hat, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem ha]
  simp only [maskedSum, Finset.sum_insert hat, Finset.sum_insert hasd, inner_add_left,
    inner_add_right] at he ⊢
  rw [real_inner_comm (v a) (∑ i ∈ t, v i)]
  rw [← he, inner_add_right]
  ring

theorem discrepancy_insert (v : ι → E) {a : ι} {s : Finset ι} (ha : a ∉ s) :
    discrepancy v (insert a s) =
      discrepancy v s + 2 * ⟪v a, maskedSum v s⟫ := by
  simp only [discrepancy, maskedSum, Finset.sum_insert ha, norm_add_sq_real]
  ring

/-- Exact finite fair-cut decoupling. Empty and singleton masks require no exceptions. -/
theorem fairCut_scaled (v : ι → E) (s : Finset ι) :
    (2 : ℝ) ^ s.card * discrepancy v s = 4 * cutSum v s := by
  induction s using Finset.induction_on with
  | empty => simp [discrepancy, cutSum, maskedSum]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ,
      discrepancy_insert v ha, cutSum_insert v ha]
    calc
      _ = 2 * ((2 : ℝ) ^ s.card * discrepancy v s) +
          4 * ((2 : ℝ) ^ s.card * ⟪v a, maskedSum v s⟫) := by ring
      _ = _ := by rw [ih]; ring

/-- The average over all equally weighted masks, with the exact factor four. -/
theorem fairCut (v : ι → E) (s : Finset ι) :
    discrepancy v s = 4 * (cutSum v s / (2 : ℝ) ^ s.card) := by
  have hpos : 0 < (2 : ℝ) ^ s.card := pow_pos (by norm_num) _
  rw [← mul_div_assoc, eq_div_iff hpos.ne']
  rw [mul_comm]
  exact fairCut_scaled v s

/-- The same lemma with real coefficient weights and the geometric realized diagonal. -/
theorem fairCut_realizedColumns (a : ι → E) (x : ι → ℝ) (s : Finset ι) :
    ‖∑ i ∈ s, x i • a i‖ ^ 2 - (∑ i ∈ s, (x i)^2 * ‖a i‖^2) =
      4 * ((∑ t ∈ s.powerset, ⟪∑ i ∈ t, x i • a i,
        ∑ i ∈ s \ t, x i • a i⟫) / (2 : ℝ) ^ s.card) := by
  simpa only [discrepancy, maskedSum, cutSum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    using fairCut (fun i => x i • a i) s


/-- The cut triangle inequality is applied *after* the exact signed average. -/
theorem fairCut_abs_le (v : ι → E) (s : Finset ι) :
    |discrepancy v s| ≤
      4 * ((∑ t ∈ s.powerset, |⟪maskedSum v t, maskedSum v (s \ t)⟫|) /
        (2 : ℝ) ^ s.card) := by
  have hp : 0 < (2 : ℝ) ^ s.card := pow_pos (by norm_num) _
  rw [fairCut, abs_mul, abs_div, abs_of_nonneg hp.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hp.le) (by norm_num)
  exact Finset.abs_sum_le_sum_abs _ _

/-- The Euclidean size of the realized diagonal on the finite mask. -/
noncomputable def realizedEnergy (v : ι → E) (s : Finset ι) : ℝ :=
  Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
theorem realizedEnergy_sq (v : ι → E) (s : Finset ι) :
    realizedEnergy v s ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖v i‖)

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
theorem realizedEnergy_mono (v : ι → E) {t s : Finset ι} (ht : t ⊆ s) :
    realizedEnergy v t ≤ realizedEnergy v s :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg ht fun i _ _ => sq_nonneg ‖v i‖)

omit [InnerProductSpace ℝ E] in
theorem realizedEnergy_sq_split (v : ι → E) {t s : Finset ι} (ht : t ⊆ s) :
    realizedEnergy v (s \ t) ^ 2 + realizedEnergy v t ^ 2 = realizedEnergy v s ^ 2 := by
  simp only [realizedEnergy_sq]
  exact Finset.sum_sdiff ht

/-- Scalar conversion with the actual diagonal and a strictly positive offset. -/
theorem abs_norm_sub_le_offset (a d h : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hh : 0 < h) :
    |a - d| ≤ h + 2 * (|a ^ 2 - d ^ 2| / (d + h)) := by
  have hpos : 0 < d + h := add_pos_of_nonneg_of_pos hd hh
  by_cases hsmall : |a - d| ≤ h
  · linarith [div_nonneg (abs_nonneg (a ^ 2 - d ^ 2)) hpos.le]
  · have hab : |a - d| ≤ a + d := abs_le.mpr ⟨by linarith, by linarith⟩
    have hden : d + h ≤ 2 * (a + d) := by linarith [lt_of_not_ge hsmall]
    have hfac : |a ^ 2 - d ^ 2| = |a - d| * (a + d) := by
      rw [show a ^ 2 - d ^ 2 = (a - d) * (a + d) by ring, abs_mul,
        abs_of_nonneg (add_nonneg ha hd)]
    have hstep : |a - d| ≤ 2 * (|a ^ 2 - d ^ 2| / (d + h)) := by
      rw [← mul_div_assoc, le_div_iff₀ hpos, hfac]
      calc
        |a - d| * (d + h) ≤ |a - d| * (2 * (a + d)) :=
          mul_le_mul_of_nonneg_left hden (abs_nonneg _)
        _ = _ := by ring
    linarith

/-- Pathwise bridge from the geometric realized diagonal to the normalized cut average.
No probability, symmetry, nonzero radius, or assumptions on the family of vectors are needed. -/
theorem norm_error_le_fairCuts (v : ι → E) (s : Finset ι) (h : ℝ) (hh : 0 < h) :
    |‖maskedSum v s‖ - realizedEnergy v s| ≤
      h + 8 * ((∑ t ∈ s.powerset, |⟪maskedSum v t, maskedSum v (s \ t)⟫|) /
        (2 : ℝ) ^ s.card / (realizedEnergy v s + h)) := by
  have he : 0 ≤ realizedEnergy v s := Real.sqrt_nonneg _
  have hpos : 0 < realizedEnergy v s + h := add_pos_of_nonneg_of_pos he hh
  have hconv := abs_norm_sub_le_offset ‖maskedSum v s‖ (realizedEnergy v s) h
    (norm_nonneg _) he hh
  rw [realizedEnergy_sq, ← discrepancy] at hconv
  refine hconv.trans ?_
  have hsum := div_le_div_of_nonneg_right (fairCut_abs_le v s) hpos.le
  rw [mul_div_assoc] at hsum
  linarith

/-- Coordinates of the same-draw diagonal map on a finite mask. -/
def realizedDiagonal (a : ι → E) (x : ι → ℝ) (s : Finset ι) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 fun i => x i * ‖a i‖

omit [DecidableEq ι] in
theorem realizedDiagonal_norm (a : ι → E) (x : ι → ℝ) (s : Finset ι) :
    ‖realizedDiagonal a x s‖ = realizedEnergy (fun i => x i • a i) s := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [realizedDiagonal, WithLp.ofLp_toLp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact Finset.sum_attach s (fun i => x i ^ 2 * ‖a i‖ ^ 2)

/-- The signed squared comparison with the actual finite Euclidean diagonal. -/
theorem fairCut_actualDiagonal (a : ι → E) (x : ι → ℝ) (s : Finset ι) :
    ‖∑ i ∈ s, x i • a i‖ ^ 2 - ‖realizedDiagonal a x s‖ ^ 2 =
      4 * ((∑ t ∈ s.powerset, ⟪∑ i ∈ t, x i • a i,
        ∑ i ∈ s \ t, x i • a i⟫) / (2 : ℝ) ^ s.card) := by
  rw [realizedDiagonal_norm, realizedEnergy_sq]
  simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
    fairCut_realizedColumns a x s

/-- Exact geometry in the published problem's variables:
the pointwise norm error for arbitrary same-draw columns and real coefficients. -/
theorem normalized_cut_bound_realizedColumns (a : ι → E) (x : ι → ℝ) (s : Finset ι)
    (h : ℝ) (hh : 0 < h) :
    |‖∑ i ∈ s, x i • a i‖ - ‖realizedDiagonal a x s‖| ≤
      h + 8 * ((∑ t ∈ s.powerset,
        |⟪∑ i ∈ t, x i • a i, ∑ i ∈ s \ t, x i • a i⟫|) /
             (2 : ℝ) ^ s.card / (‖realizedDiagonal a x s‖ + h)) := by
  simpa only [realizedDiagonal_norm, maskedSum] using
    norm_error_le_fairCuts (fun i => x i • a i) s h hh


omit [DecidableEq ι] [InnerProductSpace ℝ E] in
/-- If a half's model norm has additive error z, its cut multiplier is bounded
using only the full realized energy and offset; no bound on individual radii is needed. -/
theorem half_multiplier_le (v : ι → E) {t s : Finset ι} (ht : t ⊆ s)
    (h z : ℝ) (hh : 0 < h) (hz : 0 ≤ z)
    (hnorm : ‖maskedSum v t‖ ≤ realizedEnergy v t + z) :
    ‖maskedSum v t‖ / (realizedEnergy v s + h) ≤ 1 + z / h := by
  have he : 0 ≤ realizedEnergy v s := Real.sqrt_nonneg _
  have hpos : 0 < realizedEnergy v s + h := add_pos_of_nonneg_of_pos he hh
  calc
    _ ≤ (realizedEnergy v t + z) / (realizedEnergy v s + h) :=
      div_le_div_of_nonneg_right hnorm hpos.le
    _ ≤ (realizedEnergy v s + z) / (realizedEnergy v s + h) :=
      div_le_div_of_nonneg_right (add_le_add (realizedEnergy_mono v ht) le_rfl) hpos.le
    _ = realizedEnergy v s / (realizedEnergy v s + h) + z / (realizedEnergy v s + h) :=
      add_div _ _ _
    _ ≤ 1 + z / h :=
      add_le_add ((div_le_one hpos).2 (le_add_of_nonneg_right hh.le))
        (div_le_div_of_nonneg_left hz hh (le_add_of_nonneg_left he))

/-- Before taking any supremum or moment, replace each cut by its own pointwise majorant. -/
theorem norm_error_le_fairCut_majorants (v : ι → E) (s : Finset ι)
    (h : ℝ) (hh : 0 < h) (b : Finset ι → ℝ)
    (hb : ∀ t ∈ s.powerset,
      |⟪maskedSum v t, maskedSum v (s \ t)⟫| / (realizedEnergy v s + h) ≤ b t) :
    |‖maskedSum v s‖ - realizedEnergy v s| ≤
      h + 8 * ((∑ t ∈ s.powerset, b t) / (2 : ℝ) ^ s.card) := by
  have hp : 0 < (2 : ℝ) ^ s.card := pow_pos (by norm_num) _
  refine (norm_error_le_fairCuts v s h hh).trans ?_
  apply add_le_add le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ (8 : ℝ) by norm_num)
  rw [div_right_comm, Finset.sum_div]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hb) hp.le


/-- Exact finite two-chain product decomposition with both signs retained. -/
theorem signed_two_anchor_telescope (u v : ℕ → E) (N : ℕ) :
    ⟪u N, v N⟫ - ⟪u 0, v 0⟫ =
      ∑ k ∈ Finset.range N,
        (⟪u (k + 1) - u k, v (k + 1)⟫ + ⟪u k, v (k + 1) - v k⟫) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, inner_sub_left, inner_sub_right]
    ring

#print axioms fairCut_scaled
#print axioms fairCut_realizedColumns
#print axioms fairCut_actualDiagonal
#print axioms realizedEnergy_sq_split
#print axioms normalized_cut_bound_realizedColumns
#print axioms half_multiplier_le
#print axioms norm_error_le_fairCut_majorants
#print axioms signed_two_anchor_telescope

end HD001

