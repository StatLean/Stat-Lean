import StatLean.ExperimentalDesign.SurveySampling.OddOmission

/-!
# Tied sign populations and their neighbors

For even populations from size four, the prior uses the sign populations
with zero total. Constancy of the risk on the prior support alone does
not guarantee sharpness. Changing one sign detects a threshold on the
exceptional omission probability. The comparison covers nonlinear rules
that are unbiased throughout the bounded response space.
-/

/-!
## The projection for an even population

The prior has total zero. Compare the weighted reports with an elementary
unbiased sum based on all observed labels. The layer identity determines
the mixed product for arbitrary observable reports.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Response average using the omission probabilities as weights. -/
def averageValue (w y : U → ℝ) : ℝ := ∑ i, w i * y i

/-- Reciprocal of the probability of distinct labels in two independent
draws from the omission law. -/
def factor (w : U → ℝ) : ℝ := 1 / (1 - ∑ i, w i ^ 2)

/-- A candidate based on the observed units, one rule per omitted label. -/
def evenRule (w : U → ℝ) : Rule U := fun y i =>
  factor w * (averageValue w y + (1 - w i) * populationTotal y - y i)

/-- Mean risk of the reference rule on balanced sign vectors. -/
def evenBound (w : U → ℝ) : ℝ :=
  (Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 1) * factor w

variable {w : U → ℝ}

omit [DecidableEq U] in
lemma Interior.factor_eq (h : Interior w) :
    factor w * (1 - ∑ i, w i ^ 2) = 1 ∧ 0 < factor w := by
  have hn : Nonempty U := Fintype.card_pos_iff.mp (by exact_mod_cast h.size_pos)
  have hs : ∑ i, w i ^ 2 < 1 := by
    rw [← h.total]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    rw [sq]
    exact mul_lt_of_lt_one_right (h.pos i) (h.small i)
  exact ⟨div_mul_cancel₀ _ (sub_pos.mpr hs).ne', div_pos one_pos (sub_pos.mpr hs)⟩

lemma even_expand (w y : U → ℝ) (i : U) :
    evenRule w y i =
      ∑ j, (factor w * (w j + (1 - w i)) - if j = i then factor w else 0) * y j := by
  simp only [sub_mul, add_mul, mul_assoc, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true, ← mul_sum, sum_add_distrib, populationTotal, evenRule, averageValue]
  ring

omit [DecidableEq U] in
lemma even_visible (w : U → ℝ) : Visible (evenRule w) := by
  classical
  intro i y z he
  rw [even_expand, even_expand]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · subst j
    simp
  rw [he j e]

omit [DecidableEq U] in
lemma even_affine (w : U → ℝ) : Affine (evenRule w) := by
  classical
  intro i
  exact ⟨0, fun j => factor w * (w j + (1 - w i)) - if j = i then factor w else 0,
    fun y _ => (even_expand w y i).trans (zero_add _).symm⟩

omit [DecidableEq U] in
lemma even_mixes (w : U → ℝ) : Mixes (evenRule w) := by
  classical
  intro y z t i
  rw [even_expand, even_expand, even_expand, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq U] in
lemma even_mean_normalized (ht : ∑ j, w j = 1)
    (hf : factor w * (1 - ∑ j, w j ^ 2) = 1) (y : U → ℝ) :
    ∑ i, w i * evenRule w y i = populationTotal y := by
  have e (i) : w i * evenRule w y i = factor w * (w i * averageValue w y +
      (w i - w i ^ 2) * populationTotal y - w i * y i) := by unfold evenRule; ring
  simp only [e, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, ht,
    one_mul, averageValue]
  linear_combination populationTotal y * hf

omit [DecidableEq U] in
lemma Interior.even_mean (h : Interior w) (y : U → ℝ) :
    ∑ i, w i * evenRule w y i = populationTotal y :=
  even_mean_normalized h.total h.factor_eq.1 y

lemma Interior.even_correct (h : Interior w) : Correct w (evenRule w) :=
  fun X => h.even_mean (bit X)

private lemma even_cross {k : ℕ} (hk : Fintype.card U = 2 * k) (hn : 1 < Fintype.card U)
    {T : Rule U} (hv : Visible T) (hc : Correct w T) :
    ∑ X ∈ band 0, mixed w (evenRule w) T X = (band (U := U) 0).card * evenBound w := by
  let n : ℝ := Fintype.card U
  have hp : 0 < n - 1 := sub_pos.mpr (by unfold n; exact_mod_cast hn)
  let d := fun (X : Finset U) i =>
    w i * T (bit X) i - (level X - bit X i) / (n - 1)
  have hz (X) : ∑ i, d X i = 0 := by
    unfold d
    rw [sum_sub_distrib, hc X, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
    change level X - (n * level X - level X) / (n - 1) = 0
    field_simp
    ring
  have hd (X i) : d (flipAt i X) i = d X i := by
    unfold d
    rw [flip_total, flip_at_self, hidden_flip hv]
    ring
  have he (X : Finset U) (hx : X ∈ band 0) :
      mixed w (evenRule w) T X = evenBound w - factor w * ∑ i, bit X i * d X i := by
    have h₀ := abs_eq_zero.mp (in_band.mp hx)
    have h₁ : ∑ i, w i * T (bit X) i = 0 := (hc X).trans h₀
    have eq (i) : w i * (evenRule w (bit X) i - level X) * T (bit X) i =
        factor w * averageValue w (bit X) * (w i * T (bit X) i) +
        1 / (n - 1) * factor w - factor w * (bit X i * d X i) := by
      unfold evenRule d
      rw [show populationTotal (bit X) = 0 from h₀, h₀]
      linear_combination factor w / (n - 1) * level_sq X i
    simp only [mixed, eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, h₁,
      mul_zero, zero_add, sum_const, card_univ, nsmul_eq_mul]
    unfold evenBound
    dsimp only [n]
    ring
  rw [sum_congr rfl he, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    balance_zero hk d hz hd, mul_zero, sub_zero]

/-- The projection identity does not require all weights to be positive. -/
lemma tied_projection {k : ℕ} (hk : Fintype.card U = 2 * k) (hn : 1 < Fintype.card U)
    (ht : ∑ j, w j = 1) (hf : factor w * (1 - ∑ j, w j ^ 2) = 1) :
    Projection w (band 0) (evenRule w) (evenBound w) :=
  Projection.of_mixed ht (even_visible w) (fun X => even_mean_normalized ht hf (bit X))
    (fun _ hv hc => even_cross hk hn hv hc)

/-- A complete squared-distance identity for the uniform prior on ties. -/
lemma Interior.even_projection (h : Interior w) {k : ℕ}
    (hk : Fintype.card U = 2 * k) (hn : 1 < Fintype.card U) :
    Projection w (band 0) (evenRule w) (evenBound w) :=
  tied_projection hk hn h.total h.factor_eq.1

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## The reference risk in even populations

In a two-rate experiment with just one exceptional label, the excess
over the risk on ties splits into a size term and an alignment term.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

variable {w : U → ℝ}

private lemma centering (h : Interior w) (X : Finset U) (a : ℝ) :
    riskAt w (evenRule w) X = factor w ^ 2 *
      ((∑ j, w j * (bit X j + (w j - a) * level X) ^ 2) -
      (signSum w X + ((∑ j, w j ^ 2) - a) * level X) ^ 2) := by
  let m := signSum w X + ((∑ j, w j ^ 2) - a) * level X
  let f := fun j => bit X j + (w j - a) * level X
  have e (j : U) : evenRule w (bit X) j - level X = factor w * (m - f j) := by
    unfold evenRule m f
    change factor w * (signSum w X + (1 - w j) * level X - bit X j) - _ = _
    linear_combination level X * h.factor_eq.1
  have ef : ∑ j, w j * f j = m := by
    have eq (j : U) : w j * f j = w j * bit X j + (w j ^ 2 - w j * a) * level X := by
      unfold f
      ring
    simp only [eq, sum_add_distrib, ← sum_mul, sum_sub_distrib, h.total, one_mul]
    rfl
  have ee (j : U) : w j * (evenRule w (bit X) j - level X) ^ 2 =
      factor w ^ 2 * (w j * f j ^ 2 + w j * m ^ 2 - w j * f j * (2 * m)) := by
    rw [e]
    ring
  change _ = factor w ^ 2 * ((∑ j, w j * f j ^ 2) - m ^ 2)
  simp only [riskAt, ee, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    h.total, one_mul, ef]
  ring

lemma Interior.even_loss_tie (h : Interior w) {X : Finset U} (hx : level X = 0) :
    riskAt w (evenRule w) X = factor w ^ 2 * (1 - (signSum w X) ^ 2) := by
  rw [centering h X 0]
  simp only [hx, mul_zero, add_zero, level_sq, mul_one, h.total]

lemma Interior.tie_score (h : Interior w) {X : Finset U} (hx : level X = 0) :
    riskAt w (evenRule w) X = 4 * factor w ^ 2 * panelScore w w X := by
  rw [h.even_loss_tie hx, signs_eq, h.total, panelScore]
  ring

omit [DecidableEq U] in
lemma weight_moment (h : Interior w) (i : U) (a : ℝ) (ha : ∀ j, j ≠ i → w j = a) :
    ∑ j, w j ^ 2 = a + w i * (w i - a) := by
  have e : ∑ j, (w j ^ 2 - w j * a) = w i ^ 2 - w i * a := by
    classical
    rw [sum_eq_single_of_mem i (mem_univ i)]
    intro j _ he
    rw [ha j he]
    ring
  rw [sum_sub_distrib, ← sum_mul, h.total] at e
  linarith only [e]

private lemma second_shift (h : Interior w) (i : U) (a : ℝ)
    (ha : ∀ j, j ≠ i → w j = a) (X : Finset U) :
    ∑ j, w j * (bit X j + (w j - a) * level X) ^ 2 =
      1 + w i * (2 * (w i - a) * bit X i * level X + (w i - a) ^ 2 * level X ^ 2) := by
  let f := fun j => w j * (bit X j + (w j - a) * level X) ^ 2
  have e : ∑ j, (f j - w j) = f i - w i := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    intro j _ he
    simp only [f, ha j he, sub_self, zero_mul, add_zero, level_sq, mul_one]
  rw [sum_sub_distrib, h.total] at e
  change ∑ j, f j = _
  rw [sub_eq_iff_eq_add.mp e]
  unfold f
  linear_combination w i * level_sq X i

lemma Interior.even_loss (h : Interior w) (i : U) (a : ℝ)
    (ha : ∀ j, j ≠ i → w j = a) (X : Finset U) :
    riskAt w (evenRule w) X = factor w ^ 2 *
      (1 - (w i - a) ^ 2 +
        ((w i - a) ^ 2 - (a + w i * (w i - a)) ^ 2) * level X ^ 2 -
        (1 - w i) * (w i - a) ^ 2 * (level X * (level X - 2 * bit X i))) := by
  rw [centering h X a, second_shift h i a ha, weight_moment h i a ha, sign_exception w i a ha]
  congr 1
  linear_combination -(w i - a) ^ 2 * level_sq X i

omit [DecidableEq U] in
/-- At a tie the average squared error is also the pointwise
reference risk for any profile with at most one exceptional entry. -/
lemma Interior.even_value (h : Interior w) {k : ℕ} (hk : Fintype.card U = 2 * k)
    (hn : 1 < Fintype.card U) (i : U) (a : ℝ) (ha : ∀ j, j ≠ i → w j = a) :
    evenBound w = factor w ^ 2 * (1 - (w i - a) ^ 2) := by
  classical
  have he (X : Finset U) (hx : X ∈ band 0) :
      riskAt w (evenRule w) X = factor w ^ 2 * (1 - (w i - a) ^ 2) := by
    rw [h.even_loss i a ha, abs_eq_zero.mp (in_band.mp hx)]
    ring
  have hp := (h.even_projection hk hn).average (even_visible w) h.even_correct
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul] at hp
  have hc : (0 : ℝ) < (band (U := U) 0).card := by
    obtain ⟨X, _, hx⟩ := exists_subset_card_eq
      (by rw [card_univ]; omega : k ≤ (univ : Finset U).card)
    exact_mod_cast card_pos.mpr ⟨X, (in_zero_band hk X).mpr hx⟩
  exact mul_left_cancel₀ hc.ne' hp.symm

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Testing an observation one flip away from a tie

At equality the full rule agrees with the projection on every tied
population. Flip one negative entry. All positive omissions on the new
population then have forced reports, while the reference reports for the
remaining omissions coincide.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

variable {w : U → ℝ}

private lemma threshold_aux {n p a : ℝ} (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (he : (n - 1) * a + p = 1) :
    (p - a)^2 ≤ (a + p * (p - a))^2 ↔ n * p ≤ 2 := by
  have ha : 0 < a := pos_of_mul_pos_right (by linarith only [he, hp'] :
    0 < (n - 1) * a) (by linarith only [hn])
  have h₁ : (a + p * (p - a)) + (p - a) > 0 := by
    have h₂ : a < 1 + p → 0 < p * (1 + p - a) := fun h => mul_pos hp (by linarith only [h])
    have h₃ : a < 1 + p := by
      have h := mul_nonneg (by linarith only [hn] : 0 ≤ n - 2) ha.le
      linarith only [h, hp, he]
    linarith only [h₂ h₃]
  have h₂ : a + p * (p - a) - (p - a) = a * (2 - n * p) := by linear_combination p * he
  have h₃ : (a + p * (p - a))^2 - (p - a)^2 =
      ((a + p * (p - a)) + (p - a)) * (a * (2 - n * p)) := by rw [← h₂]; ring
  rw [← sub_nonneg, h₃, mul_nonneg_iff_of_pos_left h₁,
    mul_nonneg_iff_of_pos_left ha, sub_nonneg]

omit [DecidableEq U] in
lemma threshold (h : Interior w) (hn : 1 < Fintype.card U)
    (i : U) (a : ℝ) (ha : ∀ j, j ≠ i → w j = a) :
    (w i - a)^2 ≤ (a + w i * (w i - a))^2 ↔ (Fintype.card U : ℝ) * w i ≤ 2 := by
  exact threshold_aux (by exact_mod_cast (show 2 ≤ Fintype.card U from hn)) (h.pos i) (h.small i)
    ((sum_exception w i a ha).symm.trans h.total)

lemma positive_gap {k : ℕ} (hk : Fintype.card U = 2 * k)
    (X : Finset U) (i : U) : 0 ≤ level X * (level X - 2 * bit X i) := by
  rw [level_eq, hk]
  push_cast
  rcases lt_trichotomy X.card k with hs | hs | hs
  · have he : (X.card : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hs
    apply mul_nonneg_of_nonpos_of_nonpos
    · linarith only [he]
    by_cases hi : i ∈ X <;> simp only [bit, hi, ite_true, ite_false] <;> linarith only [he]
  · rw [hs, sub_self, zero_mul]
  have he : (k : ℝ) + 1 ≤ X.card := by exact_mod_cast Nat.succ_le_of_lt hs
  apply mul_nonneg
  · linarith only [he]
  by_cases hi : i ∈ X <;> simp only [bit, hi, ite_true, ite_false] <;> linarith only [he]

lemma even_control (h : Interior w) {k : ℕ} (hk : Fintype.card U = 2 * k)
    (hn : 1 < Fintype.card U) (i : U) (a : ℝ) (ha : ∀ j, j ≠ i → w j = a)
    (hp : (Fintype.card U : ℝ) * w i ≤ 2) (X : Finset U) :
    riskAt w (evenRule w) X ≤ evenBound w := by
  rw [h.even_loss i a ha, h.even_value hk hn i a ha]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h₁ := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((threshold h hn i a ha).mpr hp)) (sq_nonneg (level X))
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr (h.small i).le)
    (sq_nonneg (w i - a))) (positive_gap hk X i)
  linarith only [h₁, h₂]

private lemma neighboring {k : ℕ} (hk : Fintype.card U = 2 * k) (i : U) :
    ∃ X : Finset U, level X = 2 ∧ i ∈ X := by
  have hU : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨Y, hs, hy⟩ := exists_subset_card_eq
    (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega : k ≤ (univ.erase i).card)
  have hi : i ∉ Y := fun h => (mem_erase.mp (hs h)).1 rfl
  refine ⟨insert i Y, ?_, mem_insert_self _ _⟩
  rw [level_eq, card_insert_of_notMem hi, hy, hk]
  push_cast
  ring

private lemma one_flip (h : Interior w) {R : Rule U} (hv : Visible R)
    (hm : Correct w R) (ht : ∀ Y, Y ∈ band 0 → R (bit Y) = evenRule w (bit Y))
    (i : U) (a : ℝ) (ha : ∀ j, j ≠ i → w j = a)
    {X : Finset U} (hx : level X = 2) (hi : i ∈ X) :
    riskAt w (evenRule w) X ≤ riskAt w R X := by
  let e := fun j => R (bit X) j - evenRule w (bit X) j
  let c := factor w * (averageValue w (bit X) + (1 - a) * level X - (-1)) - level X
  have he (j : U) : (evenRule w (bit X) j - level X) * e j = c * e j := by
    by_cases hj : j ∈ X
    · have htie : flipAt j X ∈ band 0 := by
        rw [in_band, flip_total, hx]
        norm_num [bit, hj]
      have er := congrFun (ht _ htie) j
      rw [hidden_flip hv, hidden_flip (even_visible _)] at er
      simp only [e, er, sub_self, mul_zero]
    · have hji : j ≠ i := fun p => hj (p.symm ▸ hi)
      simp only [evenRule, ha j hji, bit, hj, ite_false, c, level]
  have hz : ∑ j, w j * e j = 0 := by
    simp only [e, mul_sub, sum_sub_distrib, hm X, h.even_correct X, sub_self]
  have hl : riskAt w (evenRule w) X + 2 * c * (∑ j, w j * e j) ≤ riskAt w R X := by
    unfold riskAt
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hf := mul_nonneg (h.pos j).le (sq_nonneg (e j))
    have he' := congrArg (fun a => 2 * w j * a) (he j)
    unfold e at he' hf ⊢
    linarith only [he', hf]
  simpa only [hz, mul_zero, add_zero] using hl

/-- Excluding a too-large exceptional omission using adjacent observations. -/
lemma one_flip_threshold (h : Interior w) {k : ℕ} (hk : Fintype.card U = 2 * k)
    (hn : 1 < Fintype.card U) (i : U) (a : ℝ) (ha : ∀ j, j ≠ i → w j = a)
    {R : Rule U} (hv : Visible R) (hm : Correct w R)
    (hr : ∀ X, riskAt w R X ≤ evenBound w) : (Fintype.card U : ℝ) * w i ≤ 2 := by
  have ht (Y) (hy : Y ∈ band 0) := (h.even_projection hk hn).rigid h.pos hv hm hr hy
  obtain ⟨X, hx, hi⟩ := neighboring hk i
  have he := (one_flip h hv hm ht i a ha hx hi).trans (hr X)
  rw [h.even_loss i a ha, h.even_value hk hn i a ha, hx,
    show bit X i = 1 by simp [bit, hi]] at he
  apply (threshold h hn i a ha).mp
  linarith only [le_of_mul_le_mul_left he (pow_pos h.factor_eq.2 2)]

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## When the central-layer risk bound is attainable

The threshold applies to the omission probability.
The remaining labels must all have the same omission probability.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The exceptional omission probability may be no larger than twice
the uniform probability. -/
def EvenShape (w : U → ℝ) : Prop :=
  ∃ i d, (∀ j, j ≠ i → w j = d) ∧ (Fintype.card U : ℝ) * w i ≤ 2

lemma even_nonempty {k : ℕ} (hk : Fintype.card U = 2 * k) :
    (band (U := U) 0).Nonempty := by
  obtain ⟨X, _, hx⟩ := exists_subset_card_eq
    (by rw [card_univ]; omega : k ≤ (univ : Finset U).card)
  exact ⟨X, (in_zero_band hk X).mpr hx⟩

open RootRisk

variable {D : PMF U}

/-- All unbiased rules on the response box satisfy the bound from ties. -/
theorem even_budget (h : Interior (fun i => (D i).toReal))
    (hn : Even (Fintype.card U)) (hu : 1 < Fintype.card U)
    {B : ℝ} (hb : BoxBudget (experiment D) 0 1 B) :
    evenBound (fun i => (D i).toReal) ≤ B := by
  obtain ⟨k, hk⟩ := hn
  rw [← two_mul] at hk
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T, ht⟩ := (box_iff (support_of_pos h)).mp hb
  exact (h.even_projection hk hu).lower (fun i => (h.pos i).le)
    (even_nonempty hk) ht.1 (test_signs ht).1 (test_signs ht).2

/-- A linear rule attains the bound for the indicated rates below or at threshold. -/
theorem even_affine_budget (h : Interior (fun i => (D i).toReal))
    (hn : Even (Fintype.card U)) (hu : 1 < Fintype.card U)
    (hs : EvenShape (fun i => (D i).toReal)) :
    AffineBox (experiment D) (evenBound (fun i => (D i).toReal)) := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k, hk⟩ := hn
  rw [← two_mul] at hk
  obtain ⟨i, a, ha, hp⟩ := hs
  apply (affine_iff (support_of_pos h)).mpr
  exact ⟨_, feasible_of_mix (even_visible _) (even_mixes _) h.even_mean
    (even_control h hk hu i a ha hp), even_affine _⟩

/-- For even populations from size four, the central-layer bound is exact
if and only if the rates have the indicated profile and threshold. -/
theorem even_sharp_iff (h : Interior (fun i => (D i).toReal))
    (hn : Even (Fintype.card U)) (hu : 4 ≤ Fintype.card U) :
    BoxBudget (experiment D) 0 1 (evenBound (fun i => (D i).toReal)) ↔
      EvenShape (fun i => (D i).toReal) := by
  have hn' : 1 < Fintype.card U := by omega
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  let w := fun i => (D i).toReal
  constructor
  · intro hb
    obtain ⟨k, hk⟩ := hn
    rw [← two_mul] at hk
    obtain ⟨T, ht⟩ := (box_iff (support_of_pos h)).mp hb
    obtain ⟨hc, hr⟩ := test_signs ht
    have e (X : Finset U) (hx : X.card = k) :
        4 * factor w ^ 2 * panelScore w w X = evenBound w := by
      have hy := (in_zero_band hk X).mpr hx
      rw [← h.tie_score (abs_eq_zero.mp (in_band.mp hy))]
      exact (h.even_projection hk hn').flat h.pos ht.1 hc hr hy
    have hf : Flat k w w := by
      intro X Y hx hy
      have hp : 0 < factor w := h.factor_eq.2
      exact mul_left_cancel₀ (by positivity : 4 * factor w ^ 2 ≠ 0) ((e X hx).trans (e Y hy).symm)
    obtain ⟨i, a, ha⟩ := hf.rigid (by omega) (by omega)
    exact ⟨i, a, ha, one_flip_threshold h hk hn' i a ha ht.1 hc hr⟩
  intro hs
  obtain ⟨T, ht, hr, _⟩ := even_affine_budget h hn hn' hs
  exact ⟨T, ht, fun y hy => hr y ((bounded_iff y).mp hy)⟩

end

end StatLean.ExperimentalDesign.Omission.Center
