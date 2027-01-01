import HD001.Main
import HD001.PairAlgebra

/-! A diameter-sensitive simultaneous deviation inequality for all
normalized off-diagonal increments, via a single exponential budget. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace Classical

namespace HD001
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {K W D u : ℝ} {A : Fin n → Ω → Vec m}
  {S : Finset (Vec n)} {s t : Finset (Fin n)}

def pairScale (K : ℝ) := 2 * 140000 * (9*K)

theorem pairScale_pos (hk : 0 < K) : 0 < pairScale K := by unfold pairScale; positivity

def qValue (A : Fin n → Ω → Vec m) (x : Vec n) (ω : Ω) :=
  ‖imageSum A univ x ω‖^2 - ‖dx A x ω‖^2

def endpoint (A : Fin n → Ω → Vec m) (x : Vec n) (ω : Ω) :=
  ‖imageSum A univ x ω‖ + ‖dx A x ω‖

def badPairs (A : Fin n → Ω → Vec m) (T : Set (Vec n)) (r : ℝ) : Set Ω :=
  {ω | ∃ x ∈ T, ∃ y ∈ T,
    r * max (endpoint A x ω) (endpoint A y ω) < |qValue A x ω - qValue A y ω|}

private def block (s : Finset (Fin n)) (x : Vec n) (p : s → Vec m) :=
  ∑ i : s, x i • p i

omit [MeasurableSpace Ω] in
private theorem block_eq (A : Fin n → Ω → Vec m) (s : Finset (Fin n)) (x : Vec n) (a : Ω) :
    block s x (restrictCols A s a) = imageSum A s x a :=
  sum_attach s fun i => x i • A i a

private def testPair (K W D : ℝ) (s t : Finset (Fin n)) (z : Vec n × Vec n)
    (p : (s → Vec m) × (t → Vec m)) :=
  testExp (pairScale K) W D (productRatio
    (block s z.1 p.1) (block t z.1 p.2) (block s z.2 p.1) (block t z.2 p.2))

private theorem testPair_meas (K W D : ℝ) (s t : Finset (Fin n)) (z : Vec n × Vec n) :
    Measurable (testPair (m := m) K W D s t z) := by
  unfold testPair testExp productRatio block
  fun_prop

private def testMax (K W D : ℝ) (s t : Finset (Fin n)) (hn : S.Nonempty) :
    (s → Vec m) × (t → Vec m) → ℝ :=
  (S ×ˢ S).sup' (hn.product hn) (testPair K W D s t)

private theorem testMax_meas (K W D : ℝ) (s t : Finset (Fin n)) (hn : S.Nonempty) :
    Measurable (testMax (m := m) K W D s t hn) :=
  Finset.measurable_sup' _ fun z _ => testPair_meas _ _ _ _ _ z

private theorem testMax_pos (K W D : ℝ) (s t : Finset (Fin n)) (hn : S.Nonempty)
    (p : (s → Vec m) × (t → Vec m)) : 0 < testMax K W D s t hn p := by
  rw [testMax,Finset.sup'_apply]
  obtain ⟨z,hz⟩ := hn.product hn
  apply lt_of_lt_of_le _ (Finset.le_sup' (fun z => testPair K W D s t z p) hz)
  exact Real.exp_pos _

private theorem product_test (h : Columns μ K A) (hn : S.Nonempty)
    (hw : Fcost S ≤ W) (hd : 0 < D) (hD : diamF S ≤ D) (s t : Finset (Fin n)) :
    Bound (μ.prod μ) (fun p =>
      testMax K W D s t hn (restrictCols A s p.1, restrictCols A t p.2)) 64 := by
  obtain ⟨b,hb⟩ := pair_budget (h.process s) (h.process t) hn
  have hm := (testMax_meas K W D s t hn).comp
    (((restricted_meas h s).comp measurable_fst).prodMk
      ((restricted_meas h t).comp measurable_snd))
  apply b.avg.subfn hm (fun _ => (testMax_pos _ _ _ _ _ _ _).le)
  intro p
  simp only [Function.comp_apply,testMax,Finset.sup'_apply]
  apply Finset.sup'_le
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  simp only [testPair,block_eq]
  rw [← b.exp_cost_sq p]
  apply testExp_le (pairScale_pos h.pos) hd (productRatio_nonneg _ _ _ _)
  have hk := h.pos
  have h1 := b.nonneg p
  have h2 := (Fcost_nonneg hn).trans hw
  let e := (‖imageSum A s x p.1‖+‖imageSum A t x p.2‖) +
    (‖imageSum A s y p.1‖+‖imageSum A t y p.2‖)
  rcases eq_or_lt_of_le (show 0 ≤ e by unfold e; positivity) with he | he
  · unfold productRatio
    unfold e at he
    rw [← he,div_zero]
    have := pairScale_pos hk
    positivity
  unfold productRatio
  rw [div_le_iff₀ he]
  apply (hb x hx y hy p).trans
  apply mul_le_mul_of_nonneg_right _ he.le
  rw [pairScale,show 2*140000*(9*K)/2 = 140000*(9*K) by ring]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hw (mul_le_mul_of_nonneg_right hD h1)) (by positivity)

private def packed (A : Fin n → Ω → Vec m) (K W D : ℝ) (hn : S.Nonempty)
    (s : Finset (Fin n)) (ω : Ω) :=
  testMax K W D s (univ \ s) hn
    (restrictCols A s ω, restrictCols A (univ \ s) ω)

private theorem packed_bound (h : Columns μ K A) (hn : S.Nonempty)
    (hw : Fcost S ≤ W) (hd : 0 < D) (hD : diamF S ≤ D) (s : Finset (Fin n)) :
    Bound μ (packed A K W D hn s) 64 := by
  let t := univ \ s
  have hi : IndepFun (restrictCols A s) (restrictCols A t) μ :=
    h.indep.indepFun_finset s t disjoint_sdiff_self_right h.meas
  exact Bound.transfer (restricted_meas h s) (restricted_meas h t) hi
    (testMax_meas _ _ _ _ _ _) (product_test h hn hw hd hD s t)

omit [MeasurableSpace Ω] in
private theorem packed_le (A : Fin n → Ω → Vec m) (K W D : ℝ) (hn : S.Nonempty)
    (s : Finset (Fin n)) (ω : Ω) {x y : Vec n} (hx : x ∈ S) (hy : y ∈ S) :
    testExp (pairScale K) W D (twoCuts (fun i => x i • A i ω)
      (fun i => y i • A i ω) univ s) ≤ packed A K W D hn s ω := by
  rw [packed,testMax,Finset.sup'_apply]
  let p := (restrictCols A s ω,restrictCols A (univ \ s) ω)
  apply le_trans _ (Finset.le_sup' (fun z => testPair K W D s (univ \ s) z p)
    (show (x,y) ∈ S ×ˢ S from mem_product.mpr ⟨hx,hy⟩))
  unfold p
  simp only [testPair,block_eq]
  exact le_rfl

omit [MeasurableSpace Ω] in
private theorem q_eq (A : Fin n → Ω → Vec m) (x : Vec n) (ω : Ω) :
    qValue A x ω = discrepancy (fun i => x i • A i ω) univ := by
  rw [qValue,dx_norm,realizedEnergy_sq]
  rfl

omit [MeasurableSpace Ω] in
private theorem endpoint_eq (A : Fin n → Ω → Vec m) (x : Vec n) (ω : Ω) :
    endpoint A x ω = total (fun i => x i • A i ω) univ := by
  rw [endpoint,dx_norm]
  rfl

private theorem bound_prob {f : Ω → ℝ} {N : ℝ} (hn : 0 < N)
    (hf : ∀ ω, 0 ≤ f ω) (h : Bound μ f (N*64)) (u : ℝ) :
    μ {ω | N*Real.exp (u^2) ≤ f ω} ≤ ENNReal.ofReal (64/Real.exp (u^2)) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr
  have hh := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf) h.integ
    (N * Real.exp (u^2))).trans h.le
  rw [le_div_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ hn
  rw [measureReal_def] at hh
  linarith

/-- Every pair in the same deterministic finite set is covered
simultaneously. No assumption that the set contains zero. -/
theorem Columns.pair_tail_finite (h : Columns μ K A) (hn : S.Nonempty)
    (hw : Fcost S ≤ W) (hd : 0 < D) (hD : diamF S ≤ D) (hu : 0 ≤ u) :
    μ (badPairs A (S : Set (Vec n)) (8*(pairScale K*(W+D*u)))) ≤
      ENNReal.ofReal (64/Real.exp (u^2)) := by
  let I := (univ : Finset (Fin n)).powerset
  let f (ω : Ω) := ∑ s ∈ I, packed A K W D hn s ω
  have hf : Bound μ f (I.card * 64) :=
    Bound.sum I (fun s _ => packed_bound h hn hw hd hD s)
  have h0 (ω : Ω) : 0 ≤ f ω :=
    sum_nonneg fun _ _ => (testMax_pos _ _ _ _ _ _ _).le
  have hI : 0 < (I.card:ℝ) := by
    unfold I
    rw [card_powerset]
    positivity
  apply le_trans _ (bound_prob hI h0 hf u)
  apply measure_mono
  rintro ω ⟨x,hx,y,hy,hbad⟩
  change (I.card:ℝ)*Real.exp (u^2) ≤ f ω
  apply le_of_not_gt
  intro hlt
  have hh := twoCuts_imp (fun i => x i • A i ω) (fun i => y i • A i ω) univ
    (pairScale_pos h.pos) ((Fcost_nonneg hn).trans hw) hd hu (fun s => packed A K W D hn s ω)
    (fun s _ => packed_le A K W D hn s ω hx hy) hlt.le
  rw [q_eq,q_eq,endpoint_eq,endpoint_eq] at hbad
  exact hbad.not_ge hh

end HD001
