import HD001.Tree
import HD001.Square

/-!
An adaptive minimum of the output norm may have large directional bias.
The corrected vector is defined on the same side alone. It is close to
every member in the weak metric; its norm is controlled by each realized
norm plus a single width-sized random quantity.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace Classical

namespace HD001

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {n : ℕ} {K : ℝ} {U : Vec n → Ω → H} {S : Finset (Vec n)}

structure Process (μ : Measure Ω) (K : ℝ) (U : Vec n → Ω → H) (S : Finset (Vec n)) : Prop where
  pos : 0 < K
  meas : ∀ x ∈ S, Measurable (U x)
  inc : ∀ x ∈ S, ∀ y ∈ S, Weak μ (fun ω => U x ω - U y ω) (K * dist x y)

namespace Process

omit [IsProbabilityMeasure μ] [BorelSpace H] [SecondCountableTopology H] in
theorem restrict (h : Process μ K U S) {A : Finset (Vec n)} (ha : A ⊆ S) :
    Process μ K U A :=
  ⟨h.pos, fun x hx => h.meas x (ha hx), fun x hx y hy => h.inc x (ha hx) y (ha hy)⟩

omit [BorelSpace H] [SecondCountableTopology H] in
/-- Chaining one deterministic scalar projection. -/
theorem scalar (h : Process μ K U S) (v : H) :
    ∀ t ∈ S, ∃ b : Budget μ, ∀ x ∈ S, ∀ ω,
      |⟪U x ω-U t ω,v⟫| ≤ 2*K*Gcost S (b.cost ω)*‖v‖ := by
  have hk := h.pos
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro t ht
    have hS : S.Nonempty := ⟨t,ht⟩
    rcases eq_or_lt_of_le (diamF_nonneg S) with hd | hd
    · refine ⟨Budget.basic μ, fun x hx ω => ?_⟩
      rw [zero_dim_eq hd.symm hx ht, sub_self,inner_zero_left,abs_zero]
      have hp := Gcost_nonneg hS ((Budget.basic μ).nonneg ω)
      positivity
    obtain ⟨N,C,hc⟩ := split_exists hd
    have hchild (i : ℕ) : ∃ b : Budget μ, i < N → ∀ x ∈ C i, ∀ ω,
        |⟪U x ω-U t ω,v⟫| ≤
          2*K*(Gcost (C i) (b.cost ω + 1) + diamF S * (1+(b.cost ω + 1))/2)*‖v‖ := by
      by_cases hi : i < N
      · obtain ⟨a,ha⟩ := hc.nonempty i hi
        obtain ⟨b,hb⟩ := ih _ (hc.strict i hi) (h.restrict (hc.strict i hi).1) a ha
        have hle := (h.inc a ((hc.strict i hi).1 ha) t ht).mono
          (mul_le_mul_of_nonneg_left (dist_diam ((hc.strict i hi).1 ha) ht) hk.le)
        obtain ⟨e,he⟩ := hle.dir v
        refine ⟨b.pair e, fun _ x hx ω => ?_⟩
        have hsplit : U x ω - U t ω = U x ω - U a ω + (U a ω - U t ω) := by abel
        rw [hsplit,inner_add_left]
        apply (abs_add_le _ _).trans
        apply (add_le_add (hb x hx ω) (he ω)).trans
        obtain ⟨h1,h2⟩ := Budget.pair_cost b e ω
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Gcost_mono (S := C i) h1) (by positivity : 0 ≤ 2*K))
          (norm_nonneg v)
        have h4 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add_right h2 (1:ℝ)) (by positivity : 0 ≤ K*diamF S))
          (norm_nonneg v)
        linarith
      · exact ⟨Budget.basic μ,fun h => False.elim (hi h)⟩
    let b := fun i => (hchild i).choose
    let z := Budget.pool b N 0
    refine ⟨z, fun x hx ω => ?_⟩
    obtain ⟨i,hi,hx'⟩ := hc.cover x hx
    apply ((hchild i).choose_spec hi x hx' ω).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hc.step i hi _ _ (z.nonneg ω) (by linarith [(b i).nonneg ω])
    have hpool := Budget.pool_cost b N i hi ω
    change (b i).cost ω + 1 ≤ z.cost ω + 8 + 2 * logIndex i
    unfold z logIndex
    linarith

omit [IsProbabilityMeasure μ] [SecondCountableTopology H] in
theorem minimum (h : Process μ K U S) (hS : S.Nonempty) :
    ∃ Y : Ω → H, Measurable Y ∧ (∀ ω, ∃ x ∈ S, Y ω = U x ω) ∧
      ∀ x ∈ S, ∀ ω, ‖Y ω‖ ≤ ‖U x ω‖ := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (not_nonempty_empty hS)
  | @insert t S ht ih =>
    rcases S.eq_empty_or_nonempty with he | hn
    · subst S
      refine ⟨U t,h.meas t (mem_insert_self _ _),fun ω => ⟨t,mem_insert_self _ _,rfl⟩,?_⟩
      simp
    obtain ⟨Y,hm,hy,hle⟩ := ih (h.restrict (subset_insert _ _)) hn
    have hmt := h.meas t (mem_insert_self _ _)
    let F (ω : Ω) := if ‖U t ω‖ ≤ ‖Y ω‖ then U t ω else Y ω
    have hF : Measurable F :=
      Measurable.ite (measurableSet_le hmt.norm hm.norm) hmt hm
    refine ⟨F,hF,?_,?_⟩
    · intro ω
      unfold F
      split
      · exact ⟨t,mem_insert_self _ _,rfl⟩
      · obtain ⟨x,hx,hx'⟩ := hy ω
        exact ⟨x,mem_insert_of_mem hx,hx'⟩
    · intro x hx ω
      unfold F
      rcases mem_insert.mp hx with rfl | hx
      · split <;> linarith
      · split <;> linarith [hle x hx ω]

theorem selected_offset (h : Process μ K U S) (hs : 0 < diamF S)
    {t : Vec n} (ht : t ∈ S) {Y : Ω → H} (hm : Measurable Y)
    (hy : ∀ ω, ∃ x ∈ S, Y ω = U x ω) :
    Offset μ (fun ω => (4*K*diamF S)⁻¹ • (Y ω-U t ω))
      (64 * Real.exp ((Fcost S / diamF S)^2)) := by
  intro v
  have hk := h.pos
  obtain ⟨b,hb⟩ := h.scalar v t ht
  rw [mul_comm (64:ℝ)]
  apply (b.avg.mul (Real.exp_pos _).le).subfn
    (by have := h.meas t ht; fun_prop) (fun _ => (Real.exp_pos _).le)
  intro ω
  obtain ⟨x,hx,he⟩ := hy ω
  dsimp only
  rw [he, real_inner_smul_left, ← b.exp_cost_sq ω, ← Real.exp_add, Real.exp_le_exp]
  have hlin : 2 * ((4*K*diamF S)⁻¹ * ⟪U x ω-U t ω,v⟫) ≤
      (Fcost S/diamF S + b.cost ω) * ‖v‖ := by
    calc
      _ ≤ 2*((4*K*diamF S)⁻¹ * (2*K*Gcost S (b.cost ω)*‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb x hx ω)) (by positivity))
          (by norm_num)
      _ = _ := by unfold Gcost; field_simp; ring
  nlinarith [sq_nonneg (Fcost S / diamF S - ‖v‖), sq_nonneg (b.cost ω - ‖v‖),
    sq_nonneg (Fcost S / diamF S), sq_nonneg (b.cost ω)]

end Process

omit [InnerProductSpace ℝ H] [SecondCountableTopology H] in
private theorem euclidean_cost {B : Ω → H} (hB : Measurable B)
    {a : ℝ} (ha : 0 ≤ a)
    (h : Bound μ (fun ω => Real.exp (‖B ω‖^2 / 2)) (1+64*Real.exp (a^2))) :
    ∃ b : Budget μ, ∀ ω, ‖B ω‖ ≤ 2 * (1 + a + b.cost ω) := by
  let r := 2*Real.exp (a^2)
  have hr : 0 < r := by unfold r; positivity
  have h1 : 1 ≤ Real.exp (a^2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hh : 1 + r⁻¹ * (1 + 64 * Real.exp (a^2)) ≤ 64 := by
    rw [← le_sub_iff_add_le', inv_mul_le_iff₀ hr]
    unfold r
    linarith
  let Z (ω : Ω) := 1 + r⁻¹ * Real.exp (‖B ω‖^2 / 2)
  have hZ (ω : Ω) : 1 ≤ Z ω := le_add_of_nonneg_right (by positivity)
  let b : Budget μ :=
    ⟨Z,hZ,by unfold Z; fun_prop,((Bound.const μ 1).add (h.mul (inv_pos.mpr hr).le)).mono hh⟩
  refine ⟨b,fun ω => ?_⟩
  have he : Real.exp (‖B ω‖^2/2) ≤ r*b.raw ω := by
    rw [← inv_mul_le_iff₀ hr]
    exact le_add_of_nonneg_left zero_le_one
  rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos hr (b.pos ω)),
    Real.log_exp, Real.log_mul hr.ne' (b.pos ω).ne', ← b.cost_sq] at he
  unfold r at he
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at he
  have hz := b.nonneg ω
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_nonneg ha hz, sq_nonneg a, sq_nonneg (b.cost ω), norm_nonneg (B ω)]

structure IsProxy (μ : Measure Ω) (K : ℝ) (U : Vec n → Ω → H) (S : Finset (Vec n))
    (P : Ω → H) : Prop where
  meas : Measurable P
  size : ∃ b : Budget μ, ∀ x ∈ S, ∀ ω,
    ‖P ω‖ ≤ ‖U x ω‖ + 32*K*Gcost S (b.cost ω)
  dir : ∀ x ∈ S, Weak μ (fun ω => P ω-U x ω) (32*K*diamF S)
  rigid : diamF S = 0 → ∀ x ∈ S, ∀ ω, P ω = U x ω

theorem Process.proxy (h : Process μ K U S) (hS : S.Nonempty) :
    ∃ P, IsProxy μ K U S P := by
  have hk := h.pos
  obtain ⟨t,ht⟩ := hS
  have hn : S.Nonempty := ⟨_,ht⟩
  rcases eq_or_lt_of_le (diamF_nonneg S) with h0 | hs
  · refine ⟨U t,h.meas t ht,⟨Budget.basic μ,?_⟩,?_,?_⟩
    · intro x hx ω
      rw [zero_dim_eq h0.symm hx ht]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Gcost_nonneg hn ((Budget.basic μ).nonneg ω)))
    · intro x hx
      rw [zero_dim_eq h0.symm hx ht]
      simp only [sub_self]
      exact Weak.zero (by positivity)
    · intro _ x hx ω
      rw [zero_dim_eq h0.symm hx ht]
  obtain ⟨Y,hm,hy,hmin⟩ := h.minimum hn
  let r := 4*K*diamF S
  have hr : 0 < r := by unfold r; positivity
  let Z (ω : Ω) := r⁻¹ • (Y ω - U t ω)
  have hZ : Measurable Z := by have := h.meas t ht; unfold Z; fun_prop
  have hz := h.selected_offset hs ht hm hy
  have hM : 1 ≤ 64*Real.exp ((Fcost S / diamF S)^2) := by
    linarith [Real.one_le_exp_iff.mpr (sq_nonneg (Fcost S / diamF S))]
  obtain ⟨B,hB,hstr,hweak⟩ := repair_offset hZ hM hz
  obtain ⟨b,hb⟩ := euclidean_cost hB (div_nonneg (Fcost_nonneg hn) hs.le) hstr
  let P (ω : Ω) := Y ω - (2*r) • B ω
  refine ⟨P, by unfold P; fun_prop, ⟨b,?_⟩, ?_, fun he => False.elim (hs.ne' he)⟩
  · intro x hx ω
    apply (norm_sub_le _ _).trans
    apply add_le_add (hmin x hx ω)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*r)]
    apply (mul_le_mul_of_nonneg_left (hb ω) (by positivity : 0 ≤ 2*r)).trans
    have hge : diamF S ≤ Gcost S (b.cost ω) := by
      unfold Gcost
      linarith [Fcost_ge hn,mul_nonneg hs.le (b.nonneg ω)]
    calc
      _ = 16*K*(diamF S+Gcost S (b.cost ω)) := by unfold Gcost r; field_simp; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hge hk.le]
  · intro x hx
    have he : (fun ω => P ω - U t ω) = fun ω => r • (Z ω - (2:ℝ) • B ω) := by
      funext ω
      dsimp [P,Z]
      rw [smul_sub, smul_inv_smul₀ hr.ne', smul_smul, mul_comm r (2:ℝ)]
      abel
    have he' : (fun ω => P ω-U x ω) = fun ω => P ω-U t ω + (U t ω-U x ω) := by
      funext ω
      abel
    rw [he']
    have hpt : Weak μ (fun ω => P ω - U t ω) (r*3) := by rw [he]; exact hweak.smul hr.le
    apply (hpt.add (h.inc t ht x hx) (by positivity) (by positivity)).mono
    unfold r
    nlinarith [mul_le_mul_of_nonneg_left (dist_diam ht hx) hk.le]

end HD001
