import StatLean.ExperimentalDesign.SurveySampling.RiskRows

/-!
# Quantitative certificates for a failure of equality

Choose a compatible endpoint separately for every observable record.
Completing squares then tests the mean and risk constraints and gives a
positive lower bound on the excess in case of failure. All comparisons
use the same design and allow arbitrary observable functions.
-/

/-!
## Selecting one endpoint extension for each observed record

An extension is chosen once per record, independently of which full endpoint
produced it. A positive reference risk is preferred whenever possible.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- An admissible selection depends only on the observed responses,
reproduces them and uses a positive extension if one exists. -/
def IsSelection (D : SamplingDesign U) (c r : U → ℝ)
    (Z : (U → Bool) → Finset U → U → Bool) : Prop :=
  (∀ x s, ∀ i ∈ s, surveyVertex c r x i = surveyVertex c r (Z x s) i) ∧
  (∀ x s, HasPositive D c r (surveyVertex c r x) s → 0 < vertexRoot D c r (Z x s)) ∧
  ∀ s x y, (∀ i ∈ s, surveyVertex c r x i = surveyVertex c r y i) → Z x s = Z y s

/-- An extension with positive reference risk whenever one is available. -/
private def eligible (D : SamplingDesign U) (c r : U → ℝ) (x : U → Bool)
    (s : Finset U) (z : U → Bool) : Prop :=
  (∀ i ∈ s, surveyVertex c r x i = surveyVertex c r z i) ∧
    (HasPositive D c r (surveyVertex c r x) s → 0 < vertexRoot D c r z)

private lemma eligible_exists (D : SamplingDesign U) (c r : U → ℝ) (x : U → Bool)
    (s : Finset U) : ∃ z, eligible D c r x s z := by
  by_cases h : HasPositive D c r (surveyVertex c r x) s
  · obtain ⟨z, hz, he⟩ := h
    exact ⟨z, he, fun _ => hz⟩
  exact ⟨x, fun _ _ => rfl, fun hh => (h hh).elim⟩

private lemma choose_eq_of_eq {α : Type*} {P Q : α → Prop}
    (h : P = Q) (hp : ∃ x, P x) (hq : ∃ x, Q x) :
    Classical.choose hp = Classical.choose hq := by
  subst Q
  rfl

/-- A valid choice always exists, even if some endpoint labels coincide. -/
lemma exists_selection (D : SamplingDesign U) (c r : U → ℝ) :
    ∃ Z, IsSelection D c r Z := by
  refine ⟨fun x s => Classical.choose (eligible_exists D c r x s), ?_, ?_, ?_⟩
  · exact fun x s => (Classical.choose_spec (eligible_exists D c r x s)).1
  · exact fun x s => (Classical.choose_spec (eligible_exists D c r x s)).2
  intro s x y ha
  have same (z : U → Bool) :
      (∀ i ∈ s, surveyVertex c r x i = surveyVertex c r z i) ↔
        ∀ i ∈ s, surveyVertex c r y i = surveyVertex c r z i :=
    ⟨fun h i hi => (ha i hi).symm.trans (h i hi),
     fun h i hi => (ha i hi).trans (h i hi)⟩
  apply choose_eq_of_eq
  funext z
  simp only [eligible, HasPositive, same]

/-- Weights of the selected extensions. -/
def selectedWeight (D : SamplingDesign U) (c r : U → ℝ)
    (Z : (U → Bool) → Finset U → U → Bool) (x : U → Bool) (s : Finset U) : ℝ :=
  rootWeight D c r (Z x s)

/-- Report prescribed by the selected extension. It is ignored when the
extension has zero weight. -/
def selectedValue (D : SamplingDesign U) (c r : U → ℝ) (t : ℝ)
    (Z : (U → Bool) → Finset U → U → Bool) (x : U → Bool) (s : Finset U) : ℝ :=
  rootTarget D c r t (Z x s) s

/-- The selected report minus the total *at the row being tested*. -/
def selectedError (D : SamplingDesign U) (c r : U → ℝ) (t : ℝ)
    (Z : (U → Bool) → Finset U → U → Bool) (x : U → Bool) (s : Finset U) : ℝ :=
  selectedValue D c r t Z x s - populationTotal (surveyVertex c r x)

/-- Selected weights are nonnegative without an assumption on the selector. -/
lemma selectedWeight_nonneg (D : SamplingDesign U) (c r : U → ℝ)
    (Z : (U → Bool) → Finset U → U → Bool) (x : U → Bool) (s : Finset U) :
    0 ≤ selectedWeight D c r Z x s := mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)

/-- The selected atom has positive weight exactly on a forced record. -/
lemma positive_iff_selected (D : SamplingDesign U) (c r : U → ℝ)
    {Z : (U → Bool) → Finset U → U → Bool} (hZ : IsSelection D c r Z)
    (x : U → Bool) (s : Finset U) :
    HasPositive D c r (surveyVertex c r x) s ↔ selectedWeight D c r Z x s ≠ 0 := by
  let p := PMF.uniform (U → Bool)
  have hm : Z x s ∈ p.support := by simp [p]
  have ha := ENNReal.toReal_pos ((p.mem_support_iff _).mp hm) (p.apply_ne_top _)
  constructor
  · exact fun h => (mul_pos ha (hZ.2.1 x s h)).ne'
  · intro h
    have hv : vertexRoot D c r (Z x s) ≠ 0 :=
      fun hh => h (by rw [selectedWeight, rootWeight, hh, mul_zero])
    exact ⟨Z x s, lt_of_le_of_ne (Real.sqrt_nonneg _) hv.symm, hZ.1 x s⟩

/-- Fill the records not prescribed by the selection by one common value. -/
def selectedRow (D : SamplingDesign U) (c r : U → ℝ) (t : ℝ)
    (Z : (U → Bool) → Finset U → U → Bool) (x : U → Bool) : Finset U → ℝ :=
  fillRow D (HasPositive D c r (surveyVertex c r x)) (selectedValue D c r t Z x)
    (populationTotal (surveyVertex c r x))

/-- Each possible sample sees only its own record. In particular, this holds
even before feasibility of the separately completed rows is checked. -/
lemma selectedRow_observable (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (t : ℝ)
    {Z : (U → Bool) → Finset U → U → Bool} (hZ : IsSelection D c r Z) :
    EndpointObservable D c r (selectedRow D c r t Z) := by
  classical
  intro s hs x y ha
  by_cases hx : HasPositive D c r (surveyVertex c r x) s
  · have hy : HasPositive D c r (surveyVertex c r y) s := by
      obtain ⟨z, hz, he⟩ := hx
      exact ⟨z, hz, fun i hi => (ha i hi).symm.trans (he i hi)⟩
    simp only [selectedRow, fillRow, ite_eq_left hx, ite_eq_left hy,
      selectedValue, hZ.2.2 s x y ha]
  · have he := no_positive_determines D c r hp hs hx ha
    have hsame : selectedValue D c r t Z x = selectedValue D c r t Z y := by
      funext u
      simp only [selectedValue, hZ.2.2 u x y (fun i _ => congrFun he i)]
    simp only [selectedRow, hsame, he]

end

end StatLean.ExperimentalDesign.RootRisk

/-!
## A row certificate for constrained quadratic risks

Each sample carries one weight q, possibly zero, and one proposed error d.
An auxiliary sample function and a scalar give a lower bound by completing
two squares. The argument is finite and does not assume a minimizer exists.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Score of a certificate. Only observations with positive weight use d. -/
def rowScore (p : PMF Ω) (q d a : Ω → ℝ) (h : ℝ) : ℝ :=
  pmfExpect p fun s => 2 * q s * a s * d s - (q s * a s + h) ^ 2

/-- Cost of using the auxiliary sample function. -/
def rowCost (p : PMF Ω) (q a : Ω → ℝ) : ℝ :=
  pmfExpect p fun s => q s * a s ^ 2

private lemma plane_atom (q d a h f w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) :
    w * (2 * q * a * d - (q * a + h) ^ 2) + 2 * w * h * f - w ^ 2 * (q * a ^ 2) ≤
      q * (f - d) ^ 2 + w * f ^ 2 := by
  linear_combination mul_nonneg hq (sq_nonneg (f - d + w * a)) +
    mul_nonneg hw (sq_nonneg (f - q * a - h))

/-- A supporting inequality valid for every unbiased row compatible with
the two quadratic upper bounds. The sign of d is the proposed report minus
the total at the row being tested. -/
theorem row_plane (p : PMF Ω) (q d a f : Ω → ℝ) (h : ℝ)
    (hq : ∀ s, 0 ≤ q s) {w B R A : ℝ} (hw : 0 ≤ w)
    (he : pmfExpect p f = 0) (hb : pmfExpect p (fun s => f s ^ 2) ≤ B)
    (hg : pmfExpect p (fun s => q s * (f s - d s) ^ 2) ≤ A * (B - R)) :
    w * (rowScore p q d a h - R) - w ^ 2 * rowCost p q a ≤ (A + w) * (B - R) := by
  have hh := pmfExpect_mono p (fun s => plane_atom (q s) (d s) (a s) h (f s) w (hq s) hw)
  rw [pmfExpect_sub, pmfExpect_add, pmfExpect_add, pmfExpect_smul,
    pmfExpect_smul, pmfExpect_smul, pmfExpect_smul, he, mul_zero, add_zero] at hh
  unfold rowScore rowCost
  linear_combination hh + hg + w * hb

/-- A score strictly above R gives an explicit uniform positive increment. -/
def rowIncrement (A R K C : ℝ) : ℝ :=
  let w := (K - R) / (2 * (C + 1))
  w * (K - R) / (2 * (A + w))

private lemma step_pos {R K C : ℝ} (h : R < K) (hc : 0 ≤ C) :
    0 < (K - R) / (2 * (C + 1)) :=
  div_pos (sub_pos.mpr h) (by positivity)

/-- Positivity does not require a positive lower bound on A. -/
lemma rowIncrement_pos {A R K C : ℝ} (ha : 0 ≤ A) (h : R < K) (hc : 0 ≤ C) :
    0 < rowIncrement A R K C := by
  have hw := step_pos h hc
  exact div_pos (mul_pos hw (sub_pos.mpr h))
    (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos ha hw))

/-- A convenient explicit choice of step. A better step can be used directly
in the supporting inequality. -/
lemma rowIncrement_le {A B R K C : ℝ} (ha : 0 ≤ A) (h : R < K) (hc : 0 ≤ C)
    (hw : ∀ w : ℝ, 0 ≤ w → w * (K - R) - w ^ 2 * C ≤ (A + w) * (B - R)) :
    R + rowIncrement A R K C ≤ B := by
  let v := (K - R) / (2 * (C + 1))
  have hv : 0 < v := step_pos h hc
  have he : v * (2 * (C + 1)) = K - R :=
    div_mul_cancel₀ _ (by positivity)
  rw [add_comm, ← le_sub_iff_add_le]
  change v * (K - R) / (2 * (A + v)) ≤ B - R
  rw [div_le_iff₀ (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos ha hv))]
  linear_combination 2 * hw v hv.le + v * he + 2 * sq_nonneg v

end

end StatLean.ExperimentalDesign.RootRisk

/-!
## Completeness of the score for one row

Zero weights represent unprescribed records. The free values can be chosen
equal. If none occur on the support and the mean is wrong, the constant
dual parameter drives the score arbitrarily high.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section


variable {Ω : Type*} [Fintype Ω]

private lemma score_identity (p : PMF Ω) (q d u : Ω → ℝ)
    (h : ℝ) (hfixed : ∀ s ∈ p.support, q s ≠ 0 → u s = d s)
    (hfree : ∀ s ∈ p.support, q s = 0 → u s = h) :
    rowScore p q d (fun s => (u s - h) / q s) h =
      pmfExpect p (fun s => u s ^ 2) - (2 * h) * pmfExpect p u := by
  rw [rowScore, ← pmfExpect_smul, ← pmfExpect_sub]
  refine pmfExpect_congr_on_support p fun s hs => ?_
  by_cases hq : q s = 0
  · rw [hfree s hs hq, hq]
    ring
  have hx : q s * ((u s - h) / q s) = u s - h := mul_div_cancel₀ _ hq
  rw [mul_assoc 2, hx, ← hfixed s hs hq]
  ring

variable {U : Type*} [Fintype U]

private lemma mean_fill_of_pos (D : SamplingDesign U) (P : Finset U → Prop)
    (f : Finset U → ℝ) (y : ℝ) (s : Finset U) (hs : s ∈ D.support)
    (h : ¬P s) : pmfExpect D (fillRow D P f y) = y := by
  classical
  have hp : 0 < unlockedMass D P := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun j => (D j).toReal * (if P j then 0 else 1 : ℝ))
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split <;> norm_num))
      (Finset.mem_univ s))
    rw [ite_eq_right h, mul_one]
    exact ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s)
  have hi : fillRow D P f y =
      fun j => (if P j then f j else 0) + commonValue D P f y * (if P j then 0 else 1) := by
    funext j
    by_cases hh : P j <;> simp [fillRow, hh]
  rw [hi, pmfExpect_add, pmfExpect_smul, commonValue]
  change pmfExpect D _ + (_ / unlockedMass D P) * unlockedMass D P = y
  rw [div_mul_cancel₀ _ hp.ne']
  ring

/-- If no score exceeds R, the common-value completion has the required
mean and second moment. The proof uses at most one score in each case. -/
lemma fill_of_scores (D : SamplingDesign U) (P : Finset U → Prop)
    (q f : Finset U → ℝ) (y R : ℝ)
    (hp : ∀ s ∈ D.support, P s ↔ q s ≠ 0)
    (h : ∀ a h, rowScore D q (fun s => f s - y) a h ≤ R) :
    Meets D (fillRow D P f y) y R := by
  classical
  let u := fun s => fillRow D P f y s - y
  let m := pmfExpect D u
  have hfixed (s : Finset U) (hs : s ∈ D.support) (hq : q s ≠ 0) :
      u s = f s - y := by simp only [u, fillRow, ite_eq_left ((hp s hs).mpr hq)]
  have hscores (b : ℝ) (hf : ∀ s ∈ D.support, q s = 0 → u s = b) :
      pmfExpect D (fun s => u s ^ 2) - (2 * b) * m ≤ R := by
    unfold m
    rw [← score_identity D q (fun s => f s - y) u b hfixed hf]
    apply h
  have hmean : m = pmfExpect D (fillRow D P f y) - y := by
    unfold m u
    rw [pmfExpect_sub, pmfExpect_const]
  have hm : m = 0 := by
    by_contra hn
    have hall (s : Finset U) (hs : s ∈ D.support) : q s ≠ 0 := by
      intro hzero
      have h' : ¬P s := fun h' => ((hp s hs).mp h') hzero
      exact hn (hmean.trans (sub_eq_zero.mpr (mean_fill_of_pos D P f y s hs h')))
    let b := -(R + 1) / (2 * m)
    have hb : 2 * b * m = -(R + 1) := by
      rw [mul_right_comm, mul_comm (2 * m)]
      exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
    have h' := hscores b (fun s hs hq => (hall s hs hq).elim)
    rw [hb] at h'
    linarith only [h', pmfExpect_nonneg D (fun s => sq_nonneg (u s))]
  refine ⟨sub_eq_zero.mp (hmean.symm.trans hm), ?_⟩
  have hb := hscores (commonValue D P f y - y) (by
    intro s hs hq
    have h' : ¬P s := fun h' => ((hp s hs).mp h') hq
    simp only [u, fillRow, ite_eq_right h'])
  rw [hm, mul_zero, sub_zero] at hb
  exact hb

end

end StatLean.ExperimentalDesign.RootRisk

/-!
## Uniform strict gaps for the average-root bound

There is a dichotomy for every fixed finite design with positive inclusion
probabilities. Select one extension of each observation, preferring positive
reference risk. Either the resulting completed table attains the full-box
bound, or one row provides an explicit positive increment for all unbiased
competitors. This result does not require a classification of the designs.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section

private lemma switched {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : PMF Ω) (v : PMF Ξ) (g : Ω → Ξ → ℝ) :
    pmfExpect p (fun s => pmfExpect v (g s)) =
      pmfExpect v (fun x => pmfExpect p (fun s => g s x)) := by
  simp only [pmfExpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma selected_atom {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : PMF Ω) (v : PMF Ξ) (g : Ω → Ξ → ℝ) (z : Ω → Ξ)
    (hg : ∀ s x, 0 ≤ g s x) :
    pmfExpect p (fun s => (v (z s)).toReal * g s (z s)) ≤
      pmfExpect v (fun x => pmfExpect p (fun s => g s x)) := by
  rw [← switched p v g]
  refine pmfExpect_mono p fun s => ?_
  exact Finset.single_le_sum (f := fun x => (v x).toReal * g s x)
    (fun x _ => mul_nonneg ENNReal.toReal_nonneg (hg s x)) (Finset.mem_univ (z s))

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Charge just one term of the global remainder per sample. The full
double sum is not counted once for each endpoint row. -/
lemma selected_residual_le (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {T : (U → ℝ) → Finset U → ℝ} (hT : IsUnbiasedSurveyTotal D c r T)
    {B : ℝ} (hB : ∀ y, surveyRisk D T (surveyVertex c r y) ≤ B)
    {Z : (U → Bool) → Finset U → U → Bool} (hZ : IsSelection D c r Z)
    (x : U → Bool) :
    pmfExpect D (fun s => selectedWeight D c r Z x s *
      (T (surveyVertex c r x) s - populationTotal (surveyVertex c r x) -
        selectedError D c r t Z x s) ^ 2) ≤ surveyRootMean D c r * (B - t ^ 2) := by
  let v := PMF.uniform (U → Bool)
  let g := fun s y => vertexRoot D c r y *
    (T (surveyVertex c r y) s - rootTarget D c r t y s) ^ 2
  have h := selected_atom D v g (Z x)
    (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  have heq : (fun y => pmfExpect D (fun s => g s y)) = alignmentLoss D c r T t := by
    funext y
    simp only [g, alignmentLoss, pmfExpect_smul]
  rw [heq] at h
  rw [mul_comm (surveyRootMean D c r)]
  refine le_trans (le_of_eq ?_) (h.trans (alignmentLoss_le D c r T hp hr hT he hB))
  refine pmfExpect_congr_on_support D fun s hs => ?_
  have ho := hT.1 s hs _ _ (hZ.1 x s)
  simp only [selectedWeight, rootWeight, selectedError, selectedValue, sub_sub_sub_cancel_right,
    ho, v, g, mul_assoc]

private lemma mean_nonneg (D : SamplingDesign U) (c r : U → ℝ) :
    0 ≤ surveyRootMean D c r := pmfExpect_nonneg _ fun _ => Real.sqrt_nonneg _

/-- Any one row and any score with that row give a bound on the entire
estimation problem. The same statement applies at singular vertices. -/
lemma selection_plane (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {Z : (U → Bool) → Finset U → U → Bool} (hZ : IsSelection D c r Z)
    (x : U → Bool) (a : Finset U → ℝ) (b : ℝ)
    {B w : ℝ} (hB : BoxBudget D c r B) (hw : 0 ≤ w) :
    w * (rowScore D (selectedWeight D c r Z x) (selectedError D c r t Z x) a b - t ^ 2) -
      w ^ 2 * rowCost D (selectedWeight D c r Z x) a ≤
      (surveyRootMean D c r + w) * (B - t ^ 2) := by
  obtain ⟨T, hT, hB⟩ := hB
  let y := surveyVertex c r x
  have hy := feasible_vertex c r hr x
  refine row_plane D _ _ a (fun s => T y s - populationTotal y) b
    (selectedWeight_nonneg D c r Z x) hw ?_ (hB y hy)
    (selected_residual_le D c r hp hr he hT (fun z => hB _ (feasible_vertex c r hr z)) hZ x)
  rw [pmfExpect_sub, pmfExpect_const, hT.2 y hy, sub_self]

/-- The score condition is complete. For each fixed admissible selection,
one resulting table either works or some score must violate the bound. -/
lemma selected_iff_scores (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {Z : (U → Bool) → Finset U → U → Bool} (hZ : IsSelection D c r Z) :
    BoxBudget D c r (t ^ 2) ↔ ∀ x a b,
      rowScore D (selectedWeight D c r Z x) (selectedError D c r t Z x) a b ≤ t ^ 2 := by
  constructor
  · intro hB x a b
    let K := rowScore D (selectedWeight D c r Z x) (selectedError D c r t Z x) a b
    let C := rowCost D (selectedWeight D c r Z x) a
    have hc : 0 ≤ C := pmfExpect_nonneg D (fun s =>
      mul_nonneg (selectedWeight_nonneg D c r Z x s) (sq_nonneg _))
    by_contra! h
    have hup := rowIncrement_le (mean_nonneg D c r) h hc
      (fun _ hw => selection_plane D c r hp hr he hZ x a b hB hw)
    have hpos : 0 < rowIncrement (surveyRootMean D c r) (t ^ 2) K C :=
      rowIncrement_pos (mean_nonneg D c r) h hc
    exact (lt_add_of_pos_right _ hpos).not_ge hup
  · intro h
    refine (box_iff_table D c r hr _).mpr
      ⟨selectedRow D c r t Z, selectedRow_observable D c r hp t hZ, ?_⟩
    intro x
    exact fill_of_scores D _ (selectedWeight D c r Z x) (selectedValue D c r t Z x)
      _ _ (fun s _ => positive_iff_selected D c r hZ x s) (h x)

/-- The actual completed values are a finite decision test: no pairwise
consistency test or optimization over estimators remains. -/
theorem box_iff_selectedRow (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {Z : (U → Bool) → Finset U → U → Bool} (hZ : IsSelection D c r Z) :
    BoxBudget D c r (t ^ 2) ↔ ∀ x,
      Meets D (selectedRow D c r t Z x) (populationTotal (surveyVertex c r x)) (t ^ 2) := by
  constructor
  · intro hB x
    have h := (selected_iff_scores D c r hp hr he hZ).mp hB x
    exact fill_of_scores D _ (selectedWeight D c r Z x) (selectedValue D c r t Z x)
      _ _ (fun s _ => positive_iff_selected D c r hZ x s) h
  · exact fun h => (box_iff_table D c r hr _).mpr
      ⟨selectedRow D c r t Z, selectedRow_observable D c r hp t hZ, h⟩

/-- Failing the equality test gives a positive excess that applies uniformly
to all competitors, without assuming a minimax rule exists. -/
theorem strict_excess_of_failure (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {Z : (U → Bool) → Finset U → U → Bool} (hZ : IsSelection D c r Z)
    (h : ¬BoxBudget D c r (t ^ 2)) :
    ∃ x a b,
      let K := rowScore D (selectedWeight D c r Z x) (selectedError D c r t Z x) a b
      let C := rowCost D (selectedWeight D c r Z x) a
      let δ := rowIncrement (surveyRootMean D c r) (t ^ 2) K C
      t ^ 2 < K ∧ 0 < δ ∧ ∀ B, BoxBudget D c r B → t ^ 2 + δ ≤ B := by
  rw [selected_iff_scores D c r hp hr he hZ] at h
  push Not at h
  obtain ⟨x, a, b, h⟩ := h
  have hc : 0 ≤ rowCost D (selectedWeight D c r Z x) a :=
    pmfExpect_nonneg D (fun s =>
      mul_nonneg (selectedWeight_nonneg D c r Z x s) (sq_nonneg _))
  exact ⟨x, a, b, h, rowIncrement_pos (mean_nonneg D c r) h hc, fun _ hB =>
    rowIncrement_le (mean_nonneg D c r) h hc
      (fun _ hw => selection_plane D c r hp hr he hZ x a b hB hw)⟩

end

end StatLean.ExperimentalDesign.RootRisk
