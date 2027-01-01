import HD001.PairTail

/-!
The normalized quadratic oscillation on arbitrary bounded sets. We
keep the signed width and the *diameter* of the set for this theorem.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter TopologicalSpace FoML.ToMathlib
open scoped Topology RealInnerProductSpace Classical

namespace HD001

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m n : ℕ} {K W D u : ℝ} {A : Fin n → Ω → Vec m}
  {T : Set (Vec n)} {S : Finset (Vec n)}

def signedWidth (T : Set (Vec n)) := ∫ g, supT T lin g ∂stdGaussianPi n

private theorem lin_bdd (hT : Bornology.IsBounded T) (g : Fin n → ℝ) :
    BddAbove (Set.range (fun x : T => lin x.1 g)) := by
  refine ⟨gaussianSup T g,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (le_abs_self _).trans (abs_lin_le_gaussianSup hT g x.2)

private theorem signed_dense [Nonempty T] (hT : Bornology.IsBounded T) (g : Fin n → ℝ) :
    supT T lin g = ⨆ j : ℕ, lin (denseSeq T j).1 g := by
  have hb := lin_bdd hT g
  have hb' : BddAbove (Set.range (fun j : ℕ => lin (denseSeq T j).1 g)) := by
    apply hb.mono
    rintro _ ⟨j,rfl⟩
    exact ⟨denseSeq T j,rfl⟩
  apply le_antisymm _ (ciSup_le fun j => le_ciSup hb (denseSeq T j))
  apply ciSup_le
  intro x
  have hc : Continuous fun y : T => lin y.1 g := (lin_continuous g).comp continuous_subtype_val
  apply (denseRange_denseSeq T).induction_on x
    (p := fun y => lin y.1 g ≤ ⨆ j : ℕ, lin (denseSeq T j).1 g)
    (isClosed_le hc continuous_const)
  exact fun i => le_ciSup hb' i

theorem signed_integrable (hT : Bornology.IsBounded T) (hn : T.Nonempty) :
    Integrable (supT T lin) (stdGaussianPi n) := by
  haveI : Nonempty T := hn.to_subtype
  have hm : Measurable (supT T lin) := by
    rw [show supT T lin = fun g => ⨆ j : ℕ, lin (denseSeq T j).1 g from
      funext (signed_dense hT)]
    exact Measurable.iSup fun j => lin_measurable _
  apply (gaussianSup_integrable hT hn).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro g
  rw [Real.norm_eq_abs,abs_le]
  obtain ⟨x,hx⟩ := hn
  exact ⟨(abs_le.mp (abs_lin_le_gaussianSup hT g hx)).1.trans
    (le_ciSup (lin_bdd hT g) ⟨x,hx⟩),
    ciSup_le fun y : T => (abs_le.mp (abs_lin_le_gaussianSup hT g y.2)).2⟩

theorem width_le_signed (hT : Bornology.IsBounded T) (hn : S.Nonempty)
    (h : (S : Set (Vec n)) ⊆ T) : width S ≤ signedWidth T := by
  haveI : Nonempty S := Finset.nonempty_coe_sort.mpr hn
  apply integral_mono (supportF_integrable hn) (signed_integrable hT (hn.to_set.mono h))
  intro g
  exact ciSup_le fun x : S => le_ciSup (lin_bdd hT g) ⟨x.1,h x.2⟩

theorem signedWidth_nonneg (hT : Bornology.IsBounded T) (hn : T.Nonempty) :
    0 ≤ signedWidth T := by
  obtain ⟨x,hx⟩ := hn
  rw [← lin_mean x]
  exact integral_mono (lin_integrable x) (signed_integrable hT ⟨_,hx⟩)
    (fun g => le_ciSup (lin_bdd hT g) ⟨x,hx⟩)

private def net (T : Set (Vec n)) [Nonempty T] (k : ℕ) :=
  (range (k+1)).image fun j => (denseSeq T j).1

private theorem mem_net (T : Set (Vec n)) [Nonempty T] {i k : ℕ} (hi : i ≤ k) :
    (denseSeq T i).1 ∈ net T k :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

private theorem net_ne (T : Set (Vec n)) [Nonempty T] (k : ℕ) : (net T k).Nonempty :=
  ⟨_,mem_net T (Nat.zero_le k)⟩

private theorem net_sub (T : Set (Vec n)) [Nonempty T] (k : ℕ) :
    (net T k : Set (Vec n)) ⊆ T := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (denseSeq T j).2

private theorem net_mono (T : Set (Vec n)) [Nonempty T] : Monotone (net T) :=
  fun _ _ h => image_subset_image (range_mono (Nat.succ_le_succ h))

private theorem dense_pair_le {X : Type*} [TopologicalSpace X]
    {z : ℕ → X} (hz : DenseRange z) {q e : X → ℝ} (hq : Continuous q) (he : Continuous e)
    {r : ℝ} (h : ∀ i j, |q (z i) - q (z j)| ≤ r * max (e (z i)) (e (z j))) (c d : X) :
    |q c - q d| ≤ r * max (e c) (e d) := by
  have hclosed : IsClosed {p : X × X | |q p.1 - q p.2| ≤ r * max (e p.1) (e p.2)} :=
    isClosed_le ((hq.comp continuous_fst).sub (hq.comp continuous_snd)).abs
      (continuous_const.mul ((he.comp continuous_fst).max (he.comp continuous_snd)))
  exact isClosed_property2 (p := fun a b => |q a - q b| ≤ r * max (e a) (e b))
    hz hclosed h c d

omit [MeasurableSpace Ω] in
private theorem q_continuous (A : Fin n → Ω → Vec m) (ω : Ω) :
    Continuous (fun x => qValue A x ω) := by
  simp_rw [qValue,dx_norm,realizedEnergy,imageSum]
  fun_prop

omit [MeasurableSpace Ω] in
private theorem end_continuous (A : Fin n → Ω → Vec m) (ω : Ω) :
    Continuous (fun x => endpoint A x ω) := by
  simp_rw [endpoint,dx_norm,realizedEnergy,imageSum]
  fun_prop

omit [MeasurableSpace Ω] in
theorem badPairs_mono (A : Fin n → Ω → Vec m) {U : Set (Vec n)}
    (h : T ⊆ U) (r : ℝ) : badPairs A T r ⊆ badPairs A U r := by
  rintro ω ⟨x,hx,y,hy,hh⟩
  exact ⟨x,h hx,y,h hy,hh⟩

omit [MeasurableSpace Ω] in
private theorem badPairs_dense (A : Fin n → Ω → Vec m) (T : Set (Vec n)) [Nonempty T]
    (r : ℝ) : badPairs A T r = ⋃ k : ℕ, badPairs A (net T k : Set (Vec n)) r := by
  apply Set.Subset.antisymm _ (Set.iUnion_subset (fun k => badPairs_mono _ (net_sub T k) r))
  rintro ω ⟨x,hx,y,hy,hh⟩
  by_contra h
  have hq : Continuous (fun z : T => qValue A z.1 ω) :=
    (q_continuous A ω).comp continuous_subtype_val
  have he : Continuous (fun z : T => endpoint A z.1 ω) :=
    (end_continuous A ω).comp continuous_subtype_val
  have hgood (c d : T) : |qValue A c.1 ω - qValue A d.1 ω| ≤
      r * max (endpoint A c.1 ω) (endpoint A d.1 ω) := by
    refine dense_pair_le (denseRange_denseSeq T) hq he (r := r) ?_ c d
    intro i j
    apply le_of_not_gt
    intro hij
    exact h (Set.mem_iUnion.mpr ⟨max i j,_,mem_net T (le_max_left _ _),
      _,mem_net T (le_max_right _ _),hij⟩)
  exact hh.not_ge (hgood ⟨x,hx⟩ ⟨y,hy⟩)

theorem Columns.badPairs_meas (h : Columns μ K A) (T : Set (Vec n)) (r : ℝ) :
    MeasurableSet (badPairs A T r) := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simp [badPairs]
  haveI : Nonempty T := hn.to_subtype
  rw [badPairs_dense]
  apply MeasurableSet.iUnion
  intro k
  let F (x y : Vec n) := {ω | r * max (endpoint A x ω) (endpoint A y ω)
    < |qValue A x ω - qValue A y ω|}
  have he : badPairs A (net T k : Set (Vec n)) r =
      ⋃ x ∈ net T k, ⋃ y ∈ net T k, F x y := by
    ext
    simp [badPairs,F]
  rw [he]
  refine Finset.measurableSet_biUnion _ fun x _ => Finset.measurableSet_biUnion _ fun y _ => ?_
  have hm (x : Vec n) : Measurable (fun ω => ‖dx A x ω‖) := by
    simp_rw [dx_norm,realizedEnergy]
    have ha := h.meas
    fun_prop
  have hq (x : Vec n) : Measurable (qValue A x) :=
    ((h.imageMeas univ x).norm.pow_const 2).sub ((hm x).pow_const 2)
  have hs (x : Vec n) : Measurable (endpoint A x) :=
    (h.imageMeas univ x).norm.add (hm x)
  exact measurableSet_lt (measurable_const.mul ((hs x).max (hs y))) ((hq x).sub (hq y)).abs

def oscThreshold (K : ℝ) (T : Set (Vec n)) (u : ℝ) :=
  8*(pairScale K*((32768+64*diamCoeff)*signedWidth T+Metric.diam T*u))

private theorem diameter_factor : 0 < 32768+64*diamCoeff := by
  unfold diamCoeff
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

variable [IsProbabilityMeasure μ]

/-- A translated-set tail estimate at a positive square-exponential scale. -/
theorem Columns.pair_tail (h : Columns μ K A) (hT : Bornology.IsBounded T)
    (hn : T.Nonempty) (hu : 0 ≤ u) :
    μ (badPairs A T (oscThreshold K T u)) ≤ ENNReal.ofReal (64/Real.exp (u^2)) := by
  haveI : Nonempty T := hn.to_subtype
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := T)) with h0 | hd
  · have hw := signedWidth_nonneg hT hn
    have hc := diameter_factor
    have hp := pairScale_pos h.pos
    have hge : 0 ≤ oscThreshold K T u := by
      rw [oscThreshold,← h0]
      positivity
    have he : badPairs A T (oscThreshold K T u) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ω ⟨x,hx,y,hy,hh⟩
      have hx' : x = y :=
        dist_eq_zero.mp (le_antisymm ((Metric.dist_le_diam_of_mem hT hx hy).trans h0.ge)
          dist_nonneg)
      rw [hx',sub_self,abs_zero,max_self] at hh
      exact hh.not_ge (mul_nonneg hge (by unfold endpoint; positivity))
    simp [he]
  have hmono : Monotone (fun k => badPairs A (net T k : Set (Vec n)) (oscThreshold K T u)) :=
    fun i j hij => badPairs_mono A (net_mono T hij) _
  rw [badPairs_dense, hmono.measure_iUnion]
  apply iSup_le
  intro i
  have hw := (Fcost_le (net_ne T i)).trans
    (mul_le_mul_of_nonneg_left (width_le_signed hT (net_ne T i) (net_sub T i)) diameter_factor.le)
  exact h.pair_tail_finite (net_ne T i) hw hd (Metric.diam_mono (net_sub T i) hT) hu

/-- Actual psi-two hypothesis, including the endpoint K=0. -/
theorem normalized_oscillation (hK : 0 ≤ K) (hm : ∀ i, Measurable (A i))
    (hi : iIndepFun A μ)
    (hc : ∀ i, (∫ ω, A i ω ∂μ) = 0)
    (hp : ∀ i, ∀ v : Vec m, ‖v‖ = 1 → PsiTwoLE μ (fun ω => ⟪A i ω,v⟫) K)
    (hT : Bornology.IsBounded T) (hn : T.Nonempty) (hu : 0 ≤ u) :
    MeasurableSet (badPairs A T (oscThreshold K T u)) ∧
      μ (badPairs A T (oscThreshold K T u)) ≤ ENNReal.ofReal (64/Real.exp (u^2)) := by
  have hcol (r : ℝ) (hr : K < r) : Columns μ r A := by
    refine ⟨lt_of_le_of_lt hK hr,hm,hi,fun i => integrable_of_psiTwo (hm i) (hp i),hc,?_⟩
    intro i v hv
    exact (hp i v hv).above (by have := hm i; fun_prop) hr
  refine ⟨(hcol (K+1) (by linarith)).badPairs_meas T _, ?_⟩
  let a (j : ℕ) := K + 1/((j:ℝ)+1)
  have ha (j : ℕ) : K < a j := lt_add_of_pos_right K (by positivity)
  have hl : Tendsto a atTop (𝓝 K) := by
    simpa [a] using (tendsto_const_nhds (x := K)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr : Antitone a := by
    intro i j hij
    exact add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (add_le_add (Nat.cast_le.mpr hij) le_rfl))
  let B (j : ℕ) := badPairs A T (oscThreshold (a j) T u)
  have hB : Monotone B := by
    intro i j hij
    rintro ω ⟨x,hx,y,hy,hbad⟩
    refine ⟨x,hx,y,hy,lt_of_le_of_lt ?_ hbad⟩
    apply mul_le_mul_of_nonneg_right _ (by unfold endpoint; positivity)
    have hw := signedWidth_nonneg hT hn
    have hd := Metric.diam_nonneg (s := T)
    have hp' := diameter_factor
    unfold oscThreshold
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold pairScale
    linarith [hr hij]
  have hs : badPairs A T (oscThreshold K T u) ⊆ ⋃ j, B j := by
    rintro ω ⟨x,hx,y,hy,hbad⟩
    let f (r : ℝ) := oscThreshold r T u * max (endpoint A x ω) (endpoint A y ω)
    have hf : Continuous f := by unfold f oscThreshold pairScale; fun_prop
    have he : ∀ᶠ j in atTop, f (a j) < |qValue A x ω - qValue A y ω| :=
      ((hf.tendsto K).comp hl).eventually (gt_mem_nhds hbad)
    obtain ⟨j,hj⟩ := he.exists
    exact Set.mem_iUnion.mpr ⟨j,x,hx,y,hy,hj⟩
  apply (measure_mono hs).trans
  rw [hB.measure_iUnion]
  exact iSup_le (fun j => (hcol (a j) (ha j)).pair_tail hT hn hu)

end HD001
