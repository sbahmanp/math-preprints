import HD001.Application

/-!
The true uncountable supremum and the absolute Gaussian complexity.
The set need not be Borel. Each sample function is continuous on the
whole finite-dimensional coefficient space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter TopologicalSpace FoML.ToMathlib
open scoped Topology RealInnerProductSpace Classical

namespace HD001

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m n : ℕ} {K : ℝ} {A : Fin n → Ω → Vec m} {T : Set (Vec n)}

def supT (T : Set (Vec n)) (f : Vec n → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ x : T, f x.1 ω

def gaussianSup (T : Set (Vec n)) := supT T (fun x g => |lin x g|)

def gamma (T : Set (Vec n)) := ∫ g, gaussianSup T g ∂stdGaussianPi n

def uniformError (A : Fin n → Ω → Vec m) (T : Set (Vec n)) := supT T (errorNorm A)

private def piece (T : Set (Vec n)) [Nonempty T] (k : ℕ) :=
  insert (0 : Vec n) ((range k).image (fun j => (denseSeq T j).1))

private theorem zero_piece (T : Set (Vec n)) [Nonempty T] (k : ℕ) : 0 ∈ piece T k :=
  mem_insert_self _ _

private theorem piece_ne (T : Set (Vec n)) [Nonempty T] (k : ℕ) : (piece T k).Nonempty :=
  ⟨0,zero_piece T k⟩

private theorem piece_sub [Nonempty T] {k : ℕ} {x : Vec n} (hx : x ∈ piece T k) :
    x = 0 ∨ x ∈ T := by
  rcases mem_insert.mp hx with he | he
  · exact Or.inl he
  obtain ⟨j,_,hj⟩ := mem_image.mp he
  exact Or.inr (hj ▸ (denseSeq T j).2)

private theorem piece_mono (T : Set (Vec n)) [Nonempty T] : Monotone (piece T) := by
  intro k l h
  unfold piece
  exact insert_subset_insert _ (image_subset_image (range_mono h))

private def partialSup (T : Set (Vec n)) [Nonempty T] (f : Vec n → Ω → ℝ) (k : ℕ) :=
  (piece T k).sup' (piece_ne T k) f

omit [MeasurableSpace Ω] in
private theorem partialSup_mono (T : Set (Vec n)) [Nonempty T] (f : Vec n → Ω → ℝ)
    (ω : Ω) : Monotone (fun k => partialSup T f k ω) := by
  intro k l h
  simp only [partialSup,Finset.sup'_apply]
  apply Finset.sup'_le
  intro x hx
  exact Finset.le_sup' (fun x => f x ω) (piece_mono T h hx)

omit [MeasurableSpace Ω] in
private theorem partialSup_le [Nonempty T] {f : Vec n → Ω → ℝ}
    (h0 : ∀ ω, f 0 ω = 0) {B : ℝ} (hb : 0 ≤ B) {ω : Ω}
    (h : ∀ x ∈ T, f x ω ≤ B) (k : ℕ) : partialSup T f k ω ≤ B := by
  rw [partialSup, Finset.sup'_apply]
  apply Finset.sup'_le
  intro x hx
  rcases piece_sub hx with rfl | hx'
  · rw [h0]; exact hb
  · exact h _ hx'

private structure Envelope (μ : Measure Ω) (T : Set (Vec n)) (f : Vec n → Ω → ℝ)
    (b : Ω → ℝ) : Prop where
  zero : ∀ ω, f 0 ω = 0
  nonneg : ∀ x ω, 0 ≤ f x ω
  cont : ∀ ω, Continuous fun x => f x ω
  meas : ∀ x, Measurable (f x)
  integ : Integrable b μ
  bound : ∀ ω, ∀ x ∈ T, f x ω ≤ b ω

namespace Envelope

variable [Nonempty T] {b : Ω → ℝ} {f : Vec n → Ω → ℝ}

omit [Nonempty T] in
private theorem above (h : Envelope μ T f b) (ω : Ω) :
    BddAbove (Set.range (fun x : T => f x.1 ω)) :=
  ⟨b ω,fun _ ⟨x,hx⟩ => hx ▸ h.bound ω _ x.2⟩

omit [Nonempty T] in
private theorem le_supT (h : Envelope μ T f b) (ω : Ω) (x : Vec n) (hx : x ∈ T) :
    f x ω ≤ supT T f ω := le_ciSup (h.above ω) ⟨x,hx⟩

private theorem pos (h : Envelope μ T f b) (ω : Ω) : 0 ≤ supT T f ω := by
  obtain ⟨x⟩ := (inferInstance : Nonempty T)
  exact (h.nonneg x.1 ω).trans (h.le_supT ω _ x.2)

private theorem piece_le (h : Envelope μ T f b) (ω : Ω) (k : ℕ) :
    partialSup T f k ω ≤ supT T f ω :=
  partialSup_le h.zero (h.pos ω) (h.le_supT ω) k

private theorem partial_bdd (h : Envelope μ T f b) (ω : Ω) :
    BddAbove (Set.range (fun k => partialSup T f k ω)) :=
  ⟨supT T f ω,fun _ ⟨k,hk⟩ => hk ▸ h.piece_le ω k⟩

private theorem exact_sup (h : Envelope μ T f b) (ω : Ω) :
    supT T f ω = ⨆ k, partialSup T f k ω := by
  apply le_antisymm _ (ciSup_le (h.piece_le ω))
  apply ciSup_le
  intro x
  have hc : Continuous fun y : T => f y.1 ω := (h.cont ω).comp continuous_subtype_val
  apply (denseRange_denseSeq T).induction_on x
    (p := fun y => f y.1 ω ≤ ⨆ k, partialSup T f k ω) (isClosed_le hc continuous_const)
  intro j
  apply le_trans _ (le_ciSup (h.partial_bdd ω) (j+1))
  rw [partialSup,Finset.sup'_apply]
  have hj : (denseSeq T j).1 ∈ piece T (j+1) :=
    mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_self j),rfl⟩)
  exact Finset.le_sup' (fun y => f y ω) hj

private theorem measurable (h : Envelope μ T f b) : Measurable (supT T f) := by
  rw [show supT T f = fun ω => ⨆ k, partialSup T f k ω from funext h.exact_sup]
  exact Measurable.iSup fun k => Finset.measurable_sup' _ (fun x _ => h.meas x)

private theorem integrable (h : Envelope μ T f b) : Integrable (supT T f) μ := by
  apply h.integ.mono' h.measurable.aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (h.pos ω)]
  exact ciSup_le (fun x : T => h.bound ω _ x.2)

private theorem lift (h : Envelope μ T f b) {a : ℝ}
    (hp : ∀ k, Bound μ (partialSup T f k) a) : Bound μ (supT T f) a := by
  have ht (ω : Ω) : Tendsto (fun k => partialSup T f k ω) atTop (𝓝 (supT T f ω)) := by
    rw [h.exact_sup ω]
    exact tendsto_atTop_ciSup (partialSup_mono T f ω) (h.partial_bdd ω)
  have hi := h.integrable
  have hh := integral_tendsto_of_tendsto_of_monotone
    (fun k => (hp k).integ) hi (ae_of_all _ (partialSup_mono T f)) (ae_of_all _ ht)
  exact ⟨hi,le_of_tendsto hh (Eventually.of_forall fun k => (hp k).le)⟩

end Envelope

private theorem coord_le {R : ℝ} {x : Vec n} (hx : ‖x‖ ≤ R) (i : Fin n) : |x i| ≤ R := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans hx

private theorem gauss_env (hT : Bornology.IsBounded T) :
    ∃ b, Envelope (stdGaussianPi n) T (fun x g => |lin x g|) b := by
  obtain ⟨R,hR,hr⟩ := hT.exists_pos_norm_le
  refine ⟨fun g => R * ∑ i, |g i|, fun g => by simp [lin], fun _ _ => abs_nonneg _,
    fun g => (lin_continuous g).abs, fun x => (lin_measurable x).abs,
    (integrable_finsetSum _ fun i _ => (integrable_eval_stdGaussianPi i).abs).const_mul R,?_⟩
  intro g x hx
  rw [lin,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (coord_le (hr x hx) i) (abs_nonneg _)

theorem abs_lin_le_gaussianSup (hT : Bornology.IsBounded T) (g : Fin n → ℝ)
    {x : Vec n} (hx : x ∈ T) : |lin x g| ≤ gaussianSup T g := by
  haveI : Nonempty T := ⟨⟨x,hx⟩⟩
  obtain ⟨b,hb⟩ := gauss_env hT
  exact hb.le_supT g x hx

theorem gaussianSup_integrable (hT : Bornology.IsBounded T) (hn : T.Nonempty) :
    Integrable (gaussianSup T) (stdGaussianPi n) := by
  haveI : Nonempty T := hn.to_subtype
  obtain ⟨b,hb⟩ := gauss_env hT
  exact hb.integrable

theorem gamma_nonneg (hT : Bornology.IsBounded T) (hn : T.Nonempty) : 0 ≤ gamma T := by
  haveI : Nonempty T := hn.to_subtype
  obtain ⟨b,hb⟩ := gauss_env hT
  exact integral_nonneg hb.pos

private theorem piece_width [Nonempty T] (hT : Bornology.IsBounded T) (k : ℕ) :
    width (piece T k) ≤ gamma T := by
  obtain ⟨b,hb⟩ := gauss_env hT
  apply integral_mono (supportF_integrable (piece_ne T k)) hb.integrable
  intro g
  haveI : Nonempty (piece T k) := Finset.nonempty_coe_sort.mpr (piece_ne _ _)
  apply ciSup_le
  intro x
  rcases piece_sub x.2 with he | hx
  · rw [he,show lin (0 : Vec n) g = 0 by simp [lin]]
    exact hb.pos g
  exact (le_abs_self _).trans (hb.le_supT _ _ hx)

private theorem error_env (hT : Bornology.IsBounded T) (h : Columns μ K A) :
    ∃ b, Envelope μ T (errorNorm A) b := by
  obtain ⟨R,hR,hr⟩ := hT.exists_pos_norm_le
  refine ⟨fun ω => R * ∑ i, ‖A i ω‖, errorNorm_zero A,fun _ _ => abs_nonneg _,
    errorNorm_continuous A,h.errorMeas,
    (integrable_finsetSum _ fun i _ => (h.integ i).norm).const_mul R,?_⟩
  intro ω x hx
  let v (i : Fin n) := x i • A i ω
  have hsum : (∑ i, ‖v i‖) ≤ R*∑ i, ‖A i ω‖ := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    unfold v
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (coord_le (hr x hx) i) (norm_nonneg _)
  have h1 : ‖imageSum A univ x ω‖ ≤ R * ∑ i, ‖A i ω‖ := (norm_sum_le _ v).trans hsum
  have h2 : ‖dx A x ω‖ ≤ R * ∑ i, ‖A i ω‖ := by
    rw [dx_norm]
    apply le_trans _ hsum
    have hs : 0 ≤ ∑ i, ‖v i‖ := by positivity
    have he : realizedEnergy v univ ^ 2 ≤ (∑ i, ‖v i‖)^2 := by
      rw [realizedEnergy_sq]
      exact sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)
    change realizedEnergy v univ ≤ _
    nlinarith
  rw [errorNorm,abs_le]
  constructor <;> linarith [norm_nonneg (imageSum A univ x ω),norm_nonneg (dx A x ω)]

/-- Actual measurability, including non-Borel input sets and the empty set. -/
theorem Columns.suprema_measurable (h : Columns μ K A) (hT : Bornology.IsBounded T) :
    Measurable (gaussianSup T) ∧ Measurable (uniformError A T) := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · have hg : gaussianSup (∅ : Set (Vec n)) = fun _ => 0 := by
      funext g
      rw [gaussianSup,supT,iSup_of_empty',Real.sSup_empty]
    have he : uniformError A ∅ = fun _ => 0 := by
      funext ω
      rw [uniformError,supT,iSup_of_empty',Real.sSup_empty]
    rw [hg,he]
    exact ⟨measurable_const,measurable_const⟩
  haveI : Nonempty T := hn.to_subtype
  obtain ⟨_,hg⟩ := gauss_env hT
  obtain ⟨_,he⟩ := error_env hT h
  exact ⟨hg.measurable,he.measurable⟩

variable [IsProbabilityMeasure μ]

/-- The positive-scale result for an arbitrary nonempty bounded set, with
the absolute Gaussian supremum and the original realized diagonal. -/
theorem Columns.arbitrary (h : Columns μ K A) (hT : Bornology.IsBounded T)
    (hn : T.Nonempty) :
    Bound μ (uniformError A T) (universal*K*gamma T) := by
  haveI : Nonempty T := hn.to_subtype
  have hk := h.pos
  have hu := universal_pos
  obtain ⟨b,hb⟩ := error_env hT h
  apply hb.lift
  intro k
  exact (h.finite (zero_piece T k)).mono
    (mul_le_mul_of_nonneg_left (piece_width hT k) (by positivity))

end HD001
