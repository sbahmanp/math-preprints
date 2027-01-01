import FoML.ToMathlib.GaussianSudakov

/-!
A two-level Gaussian comparison. We give every separated cluster an
independent Gaussian offset and use the same Gaussian vector for all the
within-cluster increments. This gives the growth inequality for the
tree directly from Sudakov--Fernique.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset FoML.ToMathlib
open scoped RealInnerProductSpace

namespace HD001

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ}

def diamF (S : Finset (Vec n)) := Metric.diam (S : Set (Vec n))

theorem diamF_nonneg (S : Finset (Vec n)) : 0 ≤ diamF S := Metric.diam_nonneg

theorem dist_diam {S : Finset (Vec n)} {x y : Vec n} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ diamF S := Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy

@[simp] theorem diamF_singleton (x : Vec n) : diamF {x} = 0 := by simp [diamF]

theorem diamF_le {S : Finset (Vec n)} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ s) : diamF S ≤ s :=
  Metric.diam_le_of_forall_dist_le hs h

theorem sq_dist (x y : Vec n) : ∑ i, (x i-y i)^2 = dist x y ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  rfl

def lin (x : Vec n) (g : Fin n → ℝ) : ℝ := ∑ i, x i * g i

theorem lin_integrable (x : Vec n) : Integrable (lin x) (stdGaussianPi n) :=
  integrable_linear_stdGaussianPi _

theorem lin_mean (x : Vec n) : ∫ g, lin x g ∂stdGaussianPi n = 0 :=
  integral_linear_stdGaussianPi _

theorem lin_sub (x y : Vec n) (g : Fin n → ℝ) :
    lin (x-y) g = lin x g - lin y g := by
  simp [lin, sub_mul, sum_sub_distrib]

theorem lin_continuous (g : Fin n → ℝ) : Continuous fun x : Vec n => lin x g := by
  unfold lin
  fun_prop

theorem lin_measurable (x : Vec n) : Measurable (lin x) := by unfold lin; fun_prop

def rowsMax {I : Type*} (u : I → Fin n → ℝ) (g : Fin n → ℝ) : ℝ :=
  ⨆ i, ∑ k, u i k * g k

theorem rowsMax_eq {I : Type*} [Fintype I] (u : I → Fin n → ℝ) (g : Fin n → ℝ) :
    rowsMax u g = ⨆ i, ∑ k, u ((Fintype.equivFin I).symm i) k * g k :=
  ((Fintype.equivFin I).symm.surjective.iSup_comp (fun i => ∑ k, u i k * g k)).symm

theorem rowsMax_integrable {I : Type*} [Fintype I] [Nonempty I] (u : I → Fin n → ℝ) :
    Integrable (rowsMax u) (stdGaussianPi n) := by
  haveI : NeZero (Fintype.card I) := ⟨Fintype.card_pos.ne'⟩
  have he : rowsMax u = fun g => ⨆ i, ∑ k, u ((Fintype.equivFin I).symm i) k * g k :=
    funext (rowsMax_eq u)
  rw [he]
  exact integrable_iSup_linear _

theorem rowsMax_compare {I : Type*} [Fintype I] [Nonempty I]
    (u : I → Fin n → ℝ) (v : I → Fin m → ℝ)
    (h : ∀ i j, ∑ k, (v i k - v j k)^2 ≤ ∑ k, (u i k - u j k)^2) :
    (∫ g, rowsMax v g ∂stdGaussianPi m) ≤ ∫ g, rowsMax u g ∂stdGaussianPi n := by
  haveI : NeZero (Fintype.card I) := ⟨Fintype.card_pos.ne'⟩
  simp_rw [rowsMax_eq]
  exact integral_iSup_linear_le (fun i => u ((Fintype.equivFin I).symm i))
    (fun i => v ((Fintype.equivFin I).symm i)) (fun _ _ => h _ _)

def supportF (S : Finset (Vec n)) (g : Fin n → ℝ) := ⨆ x : S, lin x.1 g

/-- Signed Gaussian width, used only for the internal growth calculation. -/
def width (S : Finset (Vec n)) := ∫ g, supportF S g ∂stdGaussianPi n

theorem supportF_integrable {S : Finset (Vec n)} (hS : S.Nonempty) :
    Integrable (supportF S) (stdGaussianPi n) := by
  haveI : Nonempty S := nonempty_coe_sort.mpr hS
  exact rowsMax_integrable (fun x : S => fun i => (x.1 : Vec n) i)

theorem lin_le_supportF {S : Finset (Vec n)} {x : Vec n} (hx : x ∈ S) (g : Fin n → ℝ) :
    lin x g ≤ supportF S g :=
  le_ciSup (Finite.bddAbove_range (fun y : S => lin y.1 g)) ⟨x,hx⟩

theorem width_nonneg {S : Finset (Vec n)} (hS : S.Nonempty) : 0 ≤ width S := by
  obtain ⟨x,hx⟩ := hS
  rw [← lin_mean x]
  exact integral_mono (lin_integrable x) (supportF_integrable ⟨_,hx⟩) (lin_le_supportF hx)

theorem width_mono {A S : Finset (Vec n)} (hA : A.Nonempty) (h : A ⊆ S) :
    width A ≤ width S := by
  haveI : Nonempty A := nonempty_coe_sort.mpr hA
  apply integral_mono (supportF_integrable hA) (supportF_integrable (hA.mono h))
  exact fun g => ciSup_le (fun x : A => lin_le_supportF (h x.2) g)

private def splitGauss (m n : ℕ) (g : Fin (m+n) → ℝ) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (fun i => g (Fin.castAdd n i), fun i => g (Fin.natAdd m i))

private theorem splitGauss_mp (m n : ℕ) :
    MeasurePreserving (splitGauss m n) (stdGaussianPi (m+n))
      ((stdGaussianPi m).prod (stdGaussianPi n)) := by
  have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin (m+n) => gaussianReal 0 1)
    finSumFinEquiv).symm _
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => gaussianReal 0 1)
  exact h₂.comp h₁

section Clusters
variable (A : Fin m → Finset (Vec n)) (c : Fin m → Vec n) (a : ℝ)

private abbrev Point := Σ j, ↥(A j)

private def releasedRow (p : Point A) : Fin (m+n) → ℝ :=
  Fin.append ((a • (1 : Matrix (Fin m) (Fin m) ℝ)) p.1)
    (fun i => (p.2.1 - c p.1) i)

private def releasedMax (w : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  ⨆ p : Point A, a * w.1 p.1 + lin (p.2.1 - c p.1) w.2

private theorem releasedMax_meas : Measurable (releasedMax A c a) :=
  Measurable.iSup fun _ => (measurable_const.mul
    ((measurable_pi_apply _).comp measurable_fst)).add ((lin_measurable _).comp measurable_snd)

private theorem releasedMax_split :
    releasedMax A c a ∘ splitGauss m n = rowsMax (releasedRow A c a) := by
  funext g
  unfold Function.comp releasedMax rowsMax
  apply iSup_congr
  intro p
  simp [releasedRow, splitGauss, lin, Fin.sum_univ_add, Matrix.one_apply]

private theorem release_lower (hm : 2 ≤ m)
    (hA : ∀ j, (A j).Nonempty) (ha : 0 ≤ a) {b : ℝ} (hb : ∀ j, b ≤ width (A j)) :
    b + a * (1/6 * √(Real.log m)) ≤
      ∫ g, rowsMax (releasedRow A c a) g ∂stdGaussianPi (m+n) := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  haveI (j : Fin m) : Nonempty (A j) := nonempty_coe_sort.mpr (hA j)
  haveI : Nonempty (Point A) := by
    obtain ⟨j⟩ := ‹Nonempty (Fin m)›
    exact ⟨⟨j,Classical.choice (inferInstance : Nonempty (A j))⟩⟩
  have hp := splitGauss_mp m n
  have hf := releasedMax_meas A c a
  have hi : Integrable (releasedMax A c a) ((stdGaussianPi m).prod (stdGaussianPi n)) := by
    rw [← hp.integrable_comp hf.aestronglyMeasurable, releasedMax_split]
    exact rowsMax_integrable _
  have he : (∫ g, rowsMax (releasedRow A c a) g ∂stdGaussianPi (m+n)) =
      ∫ w, releasedMax A c a w ∂(stdGaussianPi m).prod (stdGaussianPi n) := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
    rw [← releasedMax_split]
    rfl
  rw [he, integral_prod _ hi]
  have hmpos : 0 < m := by omega
  have hv := integrable_iSup_eval hmpos
  calc
    _ ≤ b + a * (∫ h, ⨆ j, h j ∂stdGaussianPi m) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (gaussian_max_lower_explicit hm) ha)
    _ = ∫ h, b + a * (⨆ j, h j) ∂stdGaussianPi m := by
      rw [integral_add (integrable_const _) (hv.const_mul a), integral_const_mul]
      simp
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_const b).add (hv.const_mul a)) hi.integral_prod_left
      filter_upwards [hi.prod_right_ae] with h hhi
      obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := h)
      change b + a * (⨆ j, h j) ≤ _
      rw [← hj]
      have hAj := supportF_integrable (hA j)
      have hci := lin_integrable (c j)
      calc
        _ ≤ width (A j) + a * h j := add_le_add (hb j) le_rfl
        _ = ∫ g, supportF (A j) g - lin (c j) g + a*h j ∂stdGaussianPi n := by
          have hic : Integrable (fun g => supportF (A j) g - lin (c j) g) (stdGaussianPi n) :=
            hAj.sub hci
          rw [integral_add hic (integrable_const _), integral_sub hAj hci, lin_mean]
          simp [width]
        _ ≤ _ := by
          apply integral_mono ((hAj.sub hci).add (integrable_const _)) hhi
          intro g
          obtain ⟨x,hx⟩ := exists_eq_ciSup_of_finite (f := fun x : A j => lin x.1 g)
          change supportF (A j) g - lin (c j) g + a*h j ≤ releasedMax A c a (h,g)
          rw [supportF, ← hx, ← lin_sub, add_comm]
          exact le_ciSup (Finite.bddAbove_range
            (fun p : Point A => a * h p.1 + lin (p.2.1-c p.1) g)) ⟨j,x⟩

private theorem release_contraction {s : ℝ} (hs : 0 ≤ s)
    (hc : ∀ i, c i ∈ A i) (hdiam : ∀ i, diamF (A i) ≤ s/256)
    (hsep : ∀ i j, i ≠ j → s/32 < dist (c i) (c j)) (p q : Point A) :
    ∑ k, (releasedRow A c (s/128) p k - releasedRow A c (s/128) q k)^2 ≤
      ∑ k, (p.2.1 k - q.2.1 k)^2 := by
  simp only [releasedRow, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [sq_dist p.2.1 q.2.1, sq_dist (p.2.1-c p.1) (q.2.1-c q.1)]
  by_cases hij : p.1 = q.1
  · simp [hij,dist_eq_norm, sub_sub_sub_cancel_right]
  have hx := (dist_diam p.2.2 (hc p.1)).trans (hdiam p.1)
  have hy := (dist_diam q.2.2 (hc q.1)).trans (hdiam q.1)
  have hfar : s/64 ≤ dist p.2.1 q.2.1 := by
    have ha := dist_triangle (c p.1) p.2.1 (c q.1)
    rw [dist_comm (c p.1) p.2.1] at ha
    linarith [dist_triangle p.2.1 q.2.1 (c q.1), hsep _ _ hij]
  have hnear : dist (p.2.1-c p.1) (q.2.1-c q.1) ≤ s/128 := by
    rw [dist_eq_norm] at hx hy ⊢
    exact (norm_sub_le _ _).trans (by linarith)
  apply (add_le_add (sum_sq_sub_smul_one_le (s/128) p.1 q.1)
    (pow_le_pow_left₀ dist_nonneg hnear 2)).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hfar 2)
  nlinarith [sq_nonneg s]

theorem gaussian_growth {S : Finset (Vec n)} {s b : ℝ} (hm : 2 ≤ m) (hs : 0 ≤ s)
    (hc : ∀ j, c j ∈ A j) (hsub : ∀ j, A j ⊆ S)
    (hdiam : ∀ i, diamF (A i) ≤ s/256)
    (hsep : ∀ i j, i ≠ j → s/32 < dist (c i) (c j))
    (hb : ∀ j, b ≤ width (A j)) :
    b + s/768 * √(Real.log m) ≤ width S := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have hA (j : Fin m) : (A j).Nonempty := ⟨c j,hc j⟩
  haveI (j : Fin m) : Nonempty (A j) := nonempty_coe_sort.mpr (hA j)
  let j₀ : Fin m := ⟨0, by omega⟩
  haveI : Nonempty (Point A) := ⟨⟨j₀, ⟨c j₀,hc j₀⟩⟩⟩
  let u (p : Point A) (k : Fin n) := p.2.1 k
  have hS := (hA j₀).mono (hsub j₀)
  calc
    _ = b + s/128 * (1/6 * √(Real.log m)) := by ring
    _ ≤ _ := release_lower A c (s/128) hm hA (by positivity) hb
    _ ≤ (∫ g, rowsMax u g ∂stdGaussianPi n) :=
      rowsMax_compare u _ (release_contraction A c hs hc hdiam hsep)
    _ ≤ width S := by
      apply integral_mono (rowsMax_integrable u) (supportF_integrable hS)
      intro g
      exact ciSup_le fun p : Point A => lin_le_supportF (hsub p.1 p.2.2) g

end Clusters

def diamCoeff := 768 / √(Real.log 2)

theorem diamCoeff_pos : 0 < diamCoeff := by unfold diamCoeff; positivity

theorem diamF_le_width {S : Finset (Vec n)} (hS : S.Nonempty) :
    diamF S ≤ diamCoeff * width S := by
  have hw := width_nonneg hS
  have hd := diamCoeff_pos
  apply diamF_le (by positivity)
  intro x hx y hy
  by_cases hxy : x = y
  · rw [hxy,dist_self]; positivity
  let c : Fin 2 → Vec n := fun i => if i = 0 then x else y
  let A : Fin 2 → Finset (Vec n) := fun i => {c i}
  have hs : ∀ i j, i ≠ j → dist x y / 32 < dist (c i) (c j) := by
    intro i j hij
    have hp := dist_pos.mpr hxy
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢ <;>
      linarith [dist_comm x y]
  have hg := gaussian_growth A c (S := S) (s := dist x y) (b := 0)
    le_rfl dist_nonneg (fun i => mem_singleton_self _) (by
      intro i
      rw [show A i = {c i} from rfl, singleton_subset_iff]
      simp only [c]
      split <;> assumption) (fun i => by simp [A]; positivity) hs
    (fun i => width_nonneg (singleton_nonempty _))
  simp only [Nat.cast_ofNat, zero_add] at hg
  rw [diamCoeff, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end HD001
