import HD001.GaussianGeometry

/-!
Greedy decomposition with a two-scale width potential. The choice of small
sets is deterministic, independent of the random outputs.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical

namespace HD001

variable {n : ℕ} {S : Finset (Vec n)}

private def candidates (S : Finset (Vec n)) (s : ℝ) :=
  S.powerset.filter (fun A => A.Nonempty ∧ diamF A ≤ s)

private theorem candidates_mem {A : Finset (Vec n)} {s : ℝ} :
    A ∈ candidates S s ↔ A ⊆ S ∧ A.Nonempty ∧ diamF A ≤ s := by
  simp [candidates]

private theorem candidates_ne (hS : S.Nonempty) {s : ℝ} (hs : 0 ≤ s) :
    (candidates S s).Nonempty := by
  obtain ⟨x,hx⟩ := hS
  exact ⟨{x}, candidates_mem.mpr ⟨singleton_subset_iff.mpr hx, singleton_nonempty _,
    by simpa using hs⟩⟩

def localW (S : Finset (Vec n)) :=
  if h : S.Nonempty then
    (candidates S (diamF S / 16)).sup'
      (candidates_ne h (div_nonneg (diamF_nonneg S) (by norm_num))) width
  else 0

theorem localW_attained (hS : S.Nonempty) :
    ∃ A ⊆ S, A.Nonempty ∧ diamF A ≤ diamF S/16 ∧ localW S = width A := by
  have hc := candidates_ne hS (div_nonneg (diamF_nonneg S) (by norm_num : (0:ℝ) ≤ 16))
  obtain ⟨A,ha,he⟩ := Finset.exists_mem_eq_sup' hc width
  obtain ⟨hsub,hn,hd⟩ := candidates_mem.mp ha
  exact ⟨A,hsub,hn,hd,by rw [localW,dif_pos hS]; exact he⟩

theorem width_le_localW {A : Finset (Vec n)} (hn : A.Nonempty)
    (hsub : A ⊆ S) (hd : diamF A ≤ diamF S/16) : width A ≤ localW S := by
  rw [localW, dif_pos (hn.mono hsub)]
  exact Finset.le_sup' width (candidates_mem.mpr ⟨hsub,hn,hd⟩)

theorem localW_bounds (hn : S.Nonempty) : 0 ≤ localW S ∧ localW S ≤ width S := by
  obtain ⟨A,ha,hA,_,he⟩ := localW_attained hn
  rw [he]
  exact ⟨width_nonneg hA, width_mono hA ha⟩

/-- The raw deterministic data in one greedy split. -/
private structure Group (n : ℕ) where
  cell : Finset (Vec n)
  core : Finset (Vec n)
  c : Vec n

private structure Groups (S : Finset (Vec n)) (s : ℝ) (N : ℕ) (g : ℕ → Group n) : Prop where
  sub : ∀ i, i < N → (g i).cell ⊆ S
  nested : ∀ i, i < N → (g i).core ⊆ (g i).cell
  mem : ∀ i, i < N → (g i).c ∈ (g i).core
  cellD : ∀ i, i < N → diamF (g i).cell ≤ s/16
  coreD : ∀ i, i < N → diamF (g i).core ≤ s/256
  sep : ∀ i j, i < j → j < N → s/32 < dist (g i).c (g j).c
  charge : ∀ i j, i ≤ j → j < N → localW (g j).cell ≤ width (g i).core
  cover : ∀ x ∈ S, ∃ i, i < N ∧ x ∈ (g i).cell

private theorem greedy (S : Finset (Vec n)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ N g, Groups S s N g := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · refine ⟨0, fun _ => ⟨∅,∅,0⟩, ?_⟩
      constructor <;> simp
    have he := candidates_ne hn (div_nonneg hs (by norm_num : (0:ℝ) ≤ 256))
    obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image _ width he
    obtain ⟨ha,hnA,hdA⟩ := candidates_mem.mp hA
    obtain ⟨c,hc⟩ := hnA
    let C := S.filter (fun x => dist c x ≤ s/32)
    have hC : C ⊆ S := filter_subset _ _
    have hAC : A ⊆ C := by
      intro x hx
      exact mem_filter.mpr ⟨ha hx, by linarith [dist_diam hc hx]⟩
    have hdC : diamF C ≤ s/16 := by
      apply diamF_le (by positivity)
      intro x hx y hy
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      linarith [dist_triangle x c y, dist_comm x c]
    have hstrict : S \ C ⊂ S :=
      (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨c, ha hc, notMem_sdiff_of_mem_right (hAC hc)⟩
    obtain ⟨N,g,hg⟩ := ih _ hstrict
    let f : ℕ → Group n
      | 0 => ⟨C,A,c⟩
      | i+1 => g i
    have hsub : ∀ i, i < N+1 → (f i).cell ⊆ S := by
      rintro (_|i) hi
      · exact hC
      · exact (hg.sub i (by omega)).trans sdiff_subset
    have hnest : ∀ i, i < N+1 → (f i).core ⊆ (f i).cell := by
      rintro (_|i) hi
      · exact hAC
      · exact hg.nested i (by omega)
    have hmem : ∀ i, i < N+1 → (f i).c ∈ (f i).core := by
      rintro (_|i) hi
      · exact hc
      · exact hg.mem i (by omega)
    have hdiam : ∀ i, i < N+1 → diamF (f i).cell ≤ s/16 := by
      rintro (_|i) hi
      · exact hdC
      · exact hg.cellD i (by omega)
    refine ⟨N+1,f,hsub,hnest,hmem,hdiam,?_,?_,?_,?_⟩
    · rintro (_|i) hi
      · exact hdA
      · exact hg.coreD i (by omega)
    · rintro (_|i) (_|j) hij hj
      · omega
      · have hJ : j < N := by omega
        have hx := mem_sdiff.mp (hg.sub j hJ (hg.nested j hJ (hg.mem j hJ)))
        exact lt_of_not_ge fun hle => hx.2 (mem_filter.mpr ⟨hx.1,hle⟩)
      · omega
      · exact hg.sep i j (by omega) (by omega)
    · rintro (_|i) j hij hj
      · obtain ⟨B,hB,hnB,hdB,hwB⟩ :=
          localW_attained ⟨_,hnest j hj (hmem j hj)⟩
        rw [hwB]
        exact hmax B (candidates_mem.mpr
          ⟨hB.trans (hsub j hj),hnB,by linarith [hdiam j hj]⟩)
      · cases j with
        | zero => omega
        | succ k => exact hg.charge i k (by omega) (by omega)
    · intro x hx
      by_cases hxc : x ∈ C
      · exact ⟨0,by omega,hxc⟩
      · obtain ⟨j,hj,hjx⟩ := hg.cover x (mem_sdiff.mpr ⟨hx,hxc⟩)
        exact ⟨j+1,by omega,hjx⟩

def logIndex (i : ℕ) : ℝ := √(Real.log ((i:ℝ)+1))

theorem logIndex_nonneg (i : ℕ) : 0 ≤ logIndex i := Real.sqrt_nonneg _

private theorem Groups.pay {N : ℕ} {g : ℕ → Group n} {s : ℝ}
    (hg : Groups S s N g) (hs : 0 ≤ s) (i : ℕ) (hi : i < N) :
    localW (g i).cell + s/768 * logIndex i ≤ width S := by
  cases i with
  | zero =>
    simpa [logIndex] using (hg.charge 0 0 le_rfl hi).trans
      (width_mono ⟨_,hg.mem 0 hi⟩ ((hg.nested 0 hi).trans (hg.sub 0 hi)))
  | succ j =>
    let A : Fin (j+2) → Finset (Vec n) := fun k => (g k).core
    let c : Fin (j+2) → Vec n := fun k => (g k).c
    have hk (k : Fin (j+2)) : k.val < N := by omega
    have hsep : ∀ k l, k ≠ l → s/32 < dist (c k) (c l) := by
      intro k l hkl
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · exact hg.sep _ _ hlt (hk l)
      · rw [dist_comm]; exact hg.sep _ _ hgt (hk k)
    have H := gaussian_growth A c (S := S) (s := s) (b := localW (g (j+1)).cell)
      (by omega) hs (fun k => hg.mem _ (hk k))
      (fun k => (hg.nested _ (hk k)).trans (hg.sub _ (hk k)))
      (fun k => hg.coreD _ (hk k)) hsep (fun k => hg.charge k (j+1) (by omega) hi)
    rw [logIndex, show ((j.succ : ℕ) : ℝ)+1 = ((j+2 : ℕ) : ℝ) by push_cast; ring]
    exact H

/-- The two width terms telescope after one generation of delay. -/
def Fcost (S : Finset (Vec n)) : ℝ := 16384 * (width S + localW S) + 64 * diamF S

def Gcost (S : Finset (Vec n)) (z : ℝ) : ℝ := Fcost S + diamF S * z

theorem Fcost_ge (hS : S.Nonempty) : 64 * diamF S ≤ Fcost S := by
  unfold Fcost
  linarith [width_nonneg hS, (localW_bounds hS).1]

theorem Fcost_nonneg (hS : S.Nonempty) : 0 ≤ Fcost S := by
  linarith [diamF_nonneg S,Fcost_ge hS]

theorem Gcost_nonneg (hS : S.Nonempty) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Gcost S z :=
  add_nonneg (Fcost_nonneg hS) (mul_nonneg (diamF_nonneg S) hz)

theorem Gcost_mono {z y : ℝ} (h : z ≤ y) : Gcost S z ≤ Gcost S y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h (diamF_nonneg S))

theorem Fcost_le (hS : S.Nonempty) : Fcost S ≤ (32768+64*diamCoeff)*width S := by
  unfold Fcost
  linarith [(localW_bounds hS).2,diamF_le_width hS]

/-- For every child the unused part of the potential pays for its edge,
including the tail allocation. -/
structure Split (S : Finset (Vec n)) (N : ℕ) (C : ℕ → Finset (Vec n)) : Prop where
  strict : ∀ i, i < N → C i ⊂ S
  nonempty : ∀ i, i < N → (C i).Nonempty
  small : ∀ i, i < N → diamF (C i) ≤ diamF S/16
  cover : ∀ x ∈ S, ∃ i, i < N ∧ x ∈ C i
  step : ∀ i, i < N → ∀ z u : ℝ, 0 ≤ z → 0 ≤ u → u ≤ z + 8 + 2*logIndex i →
    Gcost (C i) u + diamF S * (1+u)/2 ≤ Gcost S z

theorem split_exists (hs : 0 < diamF S) :
    ∃ N C, Split S N C := by
  obtain ⟨N,g,hg⟩ := greedy S hs.le
  have hn (i : ℕ) (hi : i < N) : (g i).cell.Nonempty := ⟨_, hg.nested i hi (hg.mem i hi)⟩
  refine ⟨N, fun i => (g i).cell, ?_, hn, hg.cellD, hg.cover, ?_⟩
  · intro i hi
    refine ⟨hg.sub i hi, fun h => ?_⟩
    have he : (g i).cell = S := Finset.Subset.antisymm (hg.sub i hi) h
    have hD := hg.cellD i hi
    rw [he] at hD
    linarith
  · intro i hi z u hz hu hul
    have hw := width_le_localW (hn i hi) (hg.sub i hi) (hg.cellD i hi)
    have hp := hg.pay hs.le i hi
    have h1 := mul_le_mul_of_nonneg_right (hg.cellD i hi) hu
    have h2 := mul_le_mul_of_nonneg_left hul hs.le
    have h3 := mul_nonneg hs.le (logIndex_nonneg i)
    have h4 := mul_nonneg hs.le hz
    unfold Gcost Fcost
    linarith [hg.cellD i hi]

theorem zero_dim_eq (h : diamF S = 0) {x y : Vec n} (hx : x ∈ S) (hy : y ∈ S) : x = y := by
  have hd := dist_diam hx hy
  rw [h] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

end HD001

