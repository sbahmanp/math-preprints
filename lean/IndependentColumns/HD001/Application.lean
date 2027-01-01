import HD001.Column
import HD001.Bilinear

/-! Fair-cut transfer back to the original probability space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace Classical

namespace HD001

variable {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {K : ℝ} {A : Fin n → Ω → Vec m}
  {S : Finset (Vec n)} {s t : Finset (Fin n)}

theorem Bound.transfer {u : Ω → Z} {v : Ω → Y}
    (hu : Measurable u) (hv : Measurable v) (hi : IndepFun u v μ)
    {F : Z × Y → ℝ} (hF : Measurable F) {c : ℝ}
    (h : Bound (μ.prod μ) (fun p => F (u p.1,v p.2)) c) :
    Bound μ (fun ω => F (u ω,v ω)) c := by
  have he : μ.map (fun ω => (u ω,v ω)) = (μ.prod μ).map (Prod.map u v) :=
    (hi.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).trans
      (Measure.map_prod_map μ μ hu hv)
  have h1 := (hu.prodMk hv).aemeasurable (μ := μ)
  have h2 := (hu.prodMap hv).aemeasurable (μ := μ.prod μ)
  have hf := hF.aestronglyMeasurable (μ := μ.map (fun ω => (u ω,v ω)))
  constructor
  · apply (integrable_map_measure hf h1).mp
    rw [he]
    exact (integrable_map_measure hF.aestronglyMeasurable h2).mpr h.integ
  · rw [← integral_map h1 hf, he, integral_map h2 hF.aestronglyMeasurable]
    exact h.le

omit [IsProbabilityMeasure μ] in
theorem Bound.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, Bound μ (f i) c) :
    Bound μ (fun ω => ∑ i ∈ s, f i ω) (s.card * c) := by
  have hi := fun i h' => (h i h').integ
  refine ⟨integrable_finsetSum s hi,?_⟩
  rw [integral_finsetSum s hi]
  apply (Finset.sum_le_sum (fun i hi => (h i hi).le)).trans
  rw [sum_const,nsmul_eq_mul]

theorem Bound.mean_of_sq {f : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) (hm : Measurable f)
    (hn : ∀ ω, 0 ≤ f ω) (h : Bound μ (fun ω => f ω ^ 2) (a^2)) :
    Bound μ f a := by
  have hh := ((Bound.const μ 1).add h).subfn hm hn
    (fun ω => by nlinarith [sq_nonneg (f ω-1)])
  let b := ∫ ω, f ω ∂μ
  have hm' : (∫ ω, 2*b*f ω ∂μ) ≤ ∫ ω, b^2 + f ω ^ 2 ∂μ :=
    integral_mono (hh.integ.const_mul _) ((integrable_const _).add h.integ)
      (fun ω => by nlinarith [sq_nonneg (b-f ω)])
  rw [integral_const_mul, integral_add (integrable_const _) h.integ, integral_const] at hm'
  simp only [probReal_univ,one_smul] at hm'
  refine ⟨hh.integ, ?_⟩
  unfold b at hm'
  nlinarith [h.le]

def dx (A : Fin n → Ω → Vec m) (x : Vec n) (ω : Ω) : Vec n :=
  WithLp.toLp 2 fun i => x i * ‖A i ω‖

def errorNorm (A : Fin n → Ω → Vec m) (x : Vec n) (ω : Ω) :=
  |‖imageSum A univ x ω‖ - ‖dx A x ω‖|

omit [MeasurableSpace Ω] in
theorem dx_norm (A : Fin n → Ω → Vec m) (x : Vec n) (ω : Ω) :
    ‖dx A x ω‖ = realizedEnergy (fun i => x i • A i ω) univ := by
  rw [EuclideanSpace.norm_eq,realizedEnergy]
  simp [dx,norm_smul,Real.norm_eq_abs]

omit [MeasurableSpace Ω] in
@[simp] theorem errorNorm_zero (A : Fin n → Ω → Vec m) (ω : Ω) :
    errorNorm A 0 ω = 0 := by simp [errorNorm,dx_norm,realizedEnergy]

omit [MeasurableSpace Ω] in
theorem errorNorm_continuous (A : Fin n → Ω → Vec m) (ω : Ω) :
    Continuous (fun x => errorNorm A x ω) := by
  simp_rw [errorNorm,dx_norm,realizedEnergy,imageSum]
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem Columns.errorMeas (h : Columns μ K A) (x : Vec n) : Measurable (errorNorm A x) := by
  have hh : Measurable fun ω => ‖dx A x ω‖ := by
    simp_rw [dx_norm,realizedEnergy]
    have hm := h.meas
    fun_prop
  exact ((h.imageMeas _ x).norm.sub hh).abs

def restrictCols (A : Fin n → Ω → Vec m) (s : Finset (Fin n)) (ω : Ω) :
    s → Vec m := fun i => A i ω

omit [IsProbabilityMeasure μ] in
theorem restricted_meas (h : Columns μ K A) (s : Finset (Fin n)) :
    Measurable (restrictCols A s) := measurable_pi_lambda _ fun i => h.meas i

private def cutValue (s t : Finset (Fin n)) (x : Vec n)
    (p : (s → Vec m) × (t → Vec m)) :=
  cross (∑ i : s, x i • p.1 i) (∑ i : t, x i • p.2 i)

private theorem cutValue_meas (s t : Finset (Fin n)) (x : Vec n) :
    Measurable (cutValue (m := m) s t x) := by
  unfold cutValue cross
  fun_prop

omit [MeasurableSpace Ω] in
private theorem cutValue_eq (A : Fin n → Ω → Vec m) (s t : Finset (Fin n))
    (x : Vec n) (a b : Ω) :
    cutValue s t x (restrictCols A s a,restrictCols A t b) =
      cross (imageSum A s x a) (imageSum A t x b) := by
  unfold cutValue restrictCols imageSum
  congr 1
  · exact sum_attach s fun i => x i • A i a
  · exact sum_attach t fun i => x i • A i b

def cutMax (A : Fin n → Ω → Vec m) (s t : Finset (Fin n))
    (hS : S.Nonempty) (ω : Ω) :=
  S.sup' hS (fun x => cross (imageSum A s x ω) (imageSum A t x ω))

theorem Columns.cutMax_sq (h : Columns μ K A) (hd : Disjoint s t) (h0 : 0 ∈ S) :
    Bound μ (fun ω => (cutMax A s t ⟨0,h0⟩ ω)^2)
      (130 * (140000*(9*K)*Fcost S)^2) := by
  have hn : S.Nonempty := ⟨0,h0⟩
  let F : (s → Vec m) × (t → Vec m) → ℝ := S.sup' hn (cutValue s t)
  have hm : Measurable F := Finset.measurable_sup' hn (fun x _ => cutValue_meas _ _ x)
  have he (a b : Ω) :
      F (restrictCols A s a, restrictCols A t b) =
        S.sup' hn (fun x => cross (imageSum A s x a) (imageSum A t x b)) := by
    unfold F
    rw [Finset.sup'_apply]
    simp_rw [cutValue_eq]
  have hu := restricted_meas h s
  have hv := restricted_meas h t
  have hi : IndepFun (restrictCols A s) (restrictCols A t) μ :=
    h.indep.indepFun_finset s t hd h.meas
  have hh : Bound (μ.prod μ)
      (fun p => (F (restrictCols A s p.1,restrictCols A t p.2))^2)
      (130 * (140000*(9*K)*Fcost S)^2) := by
    apply cross_square (h.process s) (h.process t) (imageSum_zero _ _) (imageSum_zero _ _)
      h0 (hm.comp ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd)))
    intro p
    simp only [Function.comp_apply,he]
    exact Finset.exists_mem_eq_sup' hn (fun x => cross (imageSum A s x p.1) (imageSum A t x p.2))
  have hx := Bound.transfer hu hv hi (F := fun p => (F p)^2) (by fun_prop) hh
  simp_rw [he] at hx
  exact hx

def errorMax (A : Fin n → Ω → Vec m) (hS : S.Nonempty) : Ω → ℝ :=
  S.sup' hS (errorNorm A)

omit [MeasurableSpace Ω] in
theorem errorMax_nonneg (A : Fin n → Ω → Vec m) (hS : S.Nonempty) (ω : Ω) :
    0 ≤ errorMax A hS ω := by
  rw [errorMax,Finset.sup'_apply]
  obtain ⟨x,hx⟩ := hS
  exact le_trans (show 0 ≤ errorNorm A x ω from abs_nonneg _)
    (Finset.le_sup' (fun a => errorNorm A a ω) hx)

theorem Columns.finite_square (h : Columns μ K A) (h0 : 0 ∈ S) :
    Bound μ (fun ω => errorMax A (S := S) ⟨0,h0⟩ ω ^ 2)
      (16*130*(140000*(9*K)*Fcost S)^2) := by
  have hn : S.Nonempty := ⟨0,h0⟩
  let all : Finset (Fin n) := univ
  let f (s : Finset (Fin n)) (ω : Ω) := cutMax A s (all \ s) hn ω ^ 2
  have hh : ∀ s ∈ all.powerset, Bound μ (f s) (130*(140000*(9*K)*Fcost S)^2) := by
    intro s _
    exact h.cutMax_sq disjoint_sdiff_self_right h0
  have hb := (Bound.sum _ hh).mul (show 0 ≤ 16/(2:ℝ)^all.card by positivity)
  have hc : 16/(2:ℝ)^all.card *
      ((all.powerset.card:ℝ)*(130*(140000*(9*K)*Fcost S)^2)) ≤
      16*130*(140000*(9*K)*Fcost S)^2 := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by field_simp)
  have hm : Measurable (errorMax A hn) := Finset.measurable_sup' hn fun x _ => h.errorMeas x
  apply (hb.mono hc).subfn (by fun_prop) (fun _ => sq_nonneg _)
  intro ω
  rw [errorMax,Finset.sup'_apply]
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hn (fun x => errorNorm A x ω)
  rw [he,errorNorm,dx_norm]
  apply realized_error_sq_le _ all (fun s => cutMax A s (all \ s) hn ω)
  intro s _
  exact Finset.le_sup' (fun z => cross (imageSum A s z ω) (imageSum A (all \ s) z ω)) hx

/-- A fully explicit universal constant, chosen for proof simplicity. -/
def universal : ℝ := 46*140000*9*(32768+64*diamCoeff)

theorem universal_pos : 0 < universal := by
  unfold universal diamCoeff
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem Columns.finite (h : Columns μ K A) (h0 : 0 ∈ S) :
    Bound μ (errorMax A (S := S) ⟨0,h0⟩) (universal*K*width S) := by
  have hn : S.Nonempty := ⟨0,h0⟩
  have hk := h.pos
  have hw := width_nonneg hn
  have hu := universal_pos
  apply Bound.mean_of_sq (by positivity)
    (Finset.measurable_sup' hn fun x _ => h.errorMeas x) (errorMax_nonneg _ hn)
  apply (h.finite_square h0).mono
  have hf := Fcost_nonneg hn
  have he : 46*140000*(9*K)*Fcost S ≤ universal*K*width S := by
    unfold universal
    linarith [mul_le_mul_of_nonneg_left (Fcost_le hn) hk.le]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) he 2)
  linarith [sq_nonneg (K*Fcost S)]

end HD001
