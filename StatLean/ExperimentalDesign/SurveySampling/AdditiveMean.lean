import StatLean.ExperimentalDesign.SurveySampling.MeanRuleUniqueness

/-!
# Coordinate corrections for finite-population means

These calculations use the binary risk identity of `MeanDesign`
and the slack formulae of `MeanRuleUniqueness`. Corrections are in
the numerator and may have either sign.
-/

/-!
## Coordinate tests for additive changes to a finite-population estimate

The functions below act on an algebraic excess risk. The connection to the
sampling PMF, including the factor by which the risk is scaled, is separate.
No assumption of independence of the inclusion indicators is used.
-/

open Finset

namespace StatLean.ExperimentalDesign.AdditiveMean

/-- The excess for an individual response x and a scaled change z, with all
other responses and all other changes zero. -/
noncomputable def axis (p w d c x z : ℝ) : ℝ :=
  p * (z ^ 2 + (d + c * x) * z) - w * (x * (1 - x))

/-- The two tests point in opposite directions. -/
def Fits (p w d c x z : ℝ) : Prop :=
  axis p w d c x z ≤ 0 ∧ axis p w d c (1 - x) (-z) ≤ 0

private lemma fits_flip {p w d c x z : ℝ} (h : Fits p w d c x z) :
    Fits p w d c (1 - x) (-z) :=
  ⟨h.2, by simpa only [sub_sub_cancel, neg_neg] using h.1⟩

private lemma interval_flip {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

private lemma interaction_nonpos {p k b w d c x z : ℝ}
    (hk : 0 ≤ k) (hkp : k ≤ p) (hb : 0 ≤ b) (hw : k * w ≤ b * p * d)
    (hd : 0 < d) (hc : 0 ≤ c) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : axis p w d c x z ≤ 0) :
    k * z - 2 * b * x ≤ 0 := by
  have hx0 := hx.1
  have hq := sub_nonneg.mpr hx.2
  have hbx : 0 ≤ 2 * b * x := by positivity
  rcases eq_or_lt_of_le (hk.trans hkp) with hp | hp
  · have hk0 : k = 0 := le_antisymm (hkp.trans_eq hp.symm) hk
    rw [hk0, zero_mul]
    exact sub_nonpos.mpr hbx
  rcases le_total z 0 with hz0 | hz0
  · exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hk hz0).trans hbx)
  have hlin : p * d * z ≤ w * (x * (1 - x)) := by
    unfold axis at hz
    nlinarith only [hz, mul_nonneg hp.le (sq_nonneg z),
      mul_nonneg (mul_nonneg (mul_nonneg hp.le hc) hx0) hz0]
  have hu : k * z ≤ b * (x * (1 - x)) := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hd)
    calc
      p * d * (k * z) = k * (p * d * z) := by ring
      _ ≤ k * (w * (x * (1 - x))) := mul_le_mul_of_nonneg_left hlin hk
      _ = k * w * (x * (1 - x)) := by ring
      _ ≤ b * p * d * (x * (1 - x)) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg hx0 hq)
      _ = p * d * (b * (x * (1 - x))) := by ring
  nlinarith only [hu, mul_nonneg hb hx0, mul_nonneg hb (sq_nonneg x)]

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Only off-diagonal pairs are tested. The zero-marginal case is included. -/
def Compatible (p : U → ℝ) (k b : U → U → ℝ) (w : U → ℝ) (d c : ℝ) : Prop :=
  0 < d ∧ 0 ≤ c ∧
    (∀ i, (∑ j ∈ univ.erase i, 2 * b i j) = (2 * d + c) * p i) ∧
    ∀ i j, i ≠ j → 0 ≤ k i j ∧ k i j ≤ p j ∧ 0 ≤ b i j ∧
      k i j * w j ≤ b i j * p j * d

/-- A row of the ordered-pair expansion of scaled excess risk. The diagonal
has already been included in the single-coordinate expression. -/
noncomputable def row (p : U → ℝ) (k b : U → U → ℝ) (w : U → ℝ) (d c : ℝ)
    (y u : U → ℝ) (i : U) : ℝ :=
  axis (p i) (w i) d c (y i) (u i) +
    u i * ∑ j ∈ univ.erase i, (k i j * u j - 2 * b i j * y j)

variable {p : U → ℝ} {k b : U → U → ℝ} {w : U → ℝ} {d c : ℝ}

private lemma row_flip (h : Compatible p k b w d c) (y u : U → ℝ) (i : U) :
    row p k b w d c y u i =
      row p k b w d c (fun j => 1 - y j) (fun j => -u j) i := by
  have he : (∑ j ∈ univ.erase i, (k i j * -u j - 2 * b i j * (1 - y j))) =
      -(∑ j ∈ univ.erase i, (k i j * u j - 2 * b i j * y j)) - (2 * d + c) * p i := by
    rw [← h.2.2.1 i, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  unfold row axis
  rw [he]
  ring

private lemma row_nonpos_of_nonneg (h : Compatible p k b w d c)
    (y u : U → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ j, Fits (p j) (w j) d c (y j) (u j)) (i : U) (hi : 0 ≤ u i) :
    row p k b w d c y u i ≤ 0 := by
  refine add_nonpos (hu i).1 (mul_nonpos_of_nonneg_of_nonpos hi (sum_nonpos ?_))
  intro j hj
  obtain ⟨hk, hkp, hb, hw⟩ := h.2.2.2 i j (mem_erase.mp hj).1.symm
  exact interaction_nonpos hk hkp hb hw h.1 h.2.1 (hy j) (hu j).1

/-- The two marginal constraints imply the full risk inequality at y.
They can be applied simultaneously, even if the changes have mixed signs. -/
lemma sum_row_nonpos (h : Compatible p k b w d c)
    (y u : U → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ j, Fits (p j) (w j) d c (y j) (u j)) :
    (∑ i, row p k b w d c y u i) ≤ 0 := by
  apply sum_nonpos
  intro i _
  rcases le_total 0 (u i) with hi | hi
  · exact row_nonpos_of_nonneg h y u hy hu i hi
  rw [row_flip h y u i]
  exact row_nonpos_of_nonneg h _ _ (fun j => interval_flip (hy j))
    (fun j => fits_flip (hu j)) i (neg_nonneg.mpr hi)

private lemma isolate (p : U → ℝ) (k b : U → U → ℝ) (w : U → ℝ) (d c : ℝ)
    (y u : U → ℝ) (i : U) (hy : ∀ j, j ≠ i → y j = 0)
    (hu : ∀ j, j ≠ i → u j = 0) :
    (∑ j, row p k b w d c y u j) = axis (p i) (w i) d c (y i) (u i) := by
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have hz : (∑ j ∈ univ.erase i, (k i j * u j - 2 * b i j * y j)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have h := (mem_erase.mp hj).1
      simp [hy j h, hu j h]
    rw [row, hz, mul_zero, add_zero]
  intro j _ hj
  simp [row, axis, hy j hj, hu j hj]

/-- Vanishing on binary responses makes the two marginal tests necessary too.
All other responses can be chosen equal to one another at either endpoint. -/
lemma sum_row_nonpos_iff (h : Compatible p k b w d c)
    (F : U → ℝ → ℝ) (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 0) :
    (∀ y : U → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      (∑ i, row p k b w d c y (fun j => F j (y j)) i) ≤ 0) ↔
    ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → Fits (p i) (w i) d c x (F i x) := by
  constructor
  · intro hall i x hx
    constructor
    · let y : U → ℝ := fun j => if j = i then x else 0
      have hy (j : U) (hj : j ≠ i) : y j = 0 := ite_eq_right hj
      have hu (j : U) (hj : j ≠ i) : F j (y j) = 0 := by rw [hy j hj, h0]
      have hb (j : U) : y j ∈ Set.Icc (0 : ℝ) 1 := by
        by_cases hj : j = i
        · simpa [y, hj] using hx
        rw [hy j hj]
        exact ⟨le_rfl, zero_le_one⟩
      have hr := hall y hb
      rw [isolate p k b w d c y (fun j => F j (y j)) i hy hu] at hr
      simpa [y] using hr
    · let y : U → ℝ := fun j => if j = i then x else 1
      have hy (j : U) (hj : j ≠ i) : y j = 1 := ite_eq_right hj
      have hb (j : U) : y j ∈ Set.Icc (0 : ℝ) 1 := by
        by_cases hj : j = i
        · simpa [y, hj] using hx
        rw [hy j hj]
        exact ⟨zero_le_one, le_rfl⟩
      have hr := hall y hb
      have he (j : U) (_ : j ∈ (univ : Finset U)) :=
        row_flip h y (fun l => F l (y l)) j
      rw [sum_congr rfl he, isolate p k b w d c (fun j => 1 - y j)
        (fun j => -F j (y j)) i (fun j hj => by rw [hy j hj, sub_self])
        (fun j hj => by rw [hy j hj, h1, neg_zero])] at hr
      simpa [y] using hr
  intro hall y hy
  exact sum_row_nonpos h y _ hy (fun i => hall i _ (hy i))

end StatLean.ExperimentalDesign.AdditiveMean

/-!
## Exact risk of coordinatewise perturbations of the shrunken sample mean

Here the scale is the denominator n + d of the original estimator. The slack
weights in this file are multiplied by its square. A coordinate function
uses only its own label and response, regardless of which other labels occur.
-/

open Finset

namespace StatLean.ExperimentalDesign.AdditiveMean

variable {U : Type*} [Fintype U]

/-- A signed correction, divided by the same number as the original sample total. -/
noncomputable def estimate (n : ℕ) (F : U → ℝ → ℝ) (y : U → ℝ) (s : Finset U) : ℝ :=
  shrunkenSampleMean n y s +
    (∑ i ∈ s, F i (y i)) / (n + meanShrinkage (Fintype.card U) n)

/-- The correction does not require any unobserved response. -/
lemma uses_estimate (D : SamplingDesign U) (n : ℕ) (F : U → ℝ → ℝ) :
    UsesSampleResponses D (estimate n F) := by
  intro s hs y z he
  unfold estimate
  rw [usesSampleResponses_shrunkenSampleMean D n s hs y z he,
    sum_congr rfl (fun i hi => by rw [he i hi])]

variable [DecidableEq U]

/-- The interaction of the selection of i with the coefficient of response j
in the scaled error of the original rule, taken with a minus sign. -/
noncomputable def interaction (D : SamplingDesign U) (a : ℝ) (i j : U) : ℝ :=
  a / Fintype.card U * inclusionProb D i - pairInclusionProb D i j

private lemma pair_row (D : SamplingDesign U) (n : ℕ)
    (hf : ∀ s ∈ D.support, s.card = n) (i : U) :
    (∑ j, pairInclusionProb D i j) = (n : ℝ) * inclusionProb D i := by
  unfold pairInclusionProb inclusionProb
  rw [← pmfExpect_sum D univ (fun j s => inclusionIndicator i s * inclusionIndicator j s),
    ← pmfExpect_smul]
  apply pmfExpect_congr_on_support
  intro s hs
  have he := sum_sample_eq_sum_indicator (fun _ : U => (1 : ℝ)) s
  simp only [sum_const, nsmul_eq_mul, mul_one, hf s hs] at he
  rw [← mul_sum, ← he, mul_comm]

/-- The negative and positive versions of the coordinate test are reflections
of each other because the sample size is fixed on the support. -/
lemma interaction_sum (D : SamplingDesign U) (n : ℕ)
    (hf : ∀ s ∈ D.support, s.card = n) (hN : (Fintype.card U : ℝ) ≠ 0)
    (a d : ℝ) (ha : a = n + d) (i : U) :
    (∑ j ∈ univ.erase i, 2 * interaction D a i j) =
      (2 * d + 2 * (1 - a / Fintype.card U)) * inclusionProb D i := by
  let f (j : U) := 2 * interaction D a i j
  have he := sum_erase_add univ f (mem_univ i)
  change (∑ j ∈ univ.erase i, f j) = _
  rw [eq_sub_of_add_eq he]
  simp only [f, interaction, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_univ, pair_row D n hf i, pairInclusionProb_self, ha]
  field_simp
  ring

private lemma expanded_row (D : SamplingDesign U) (w y u : U → ℝ)
    (a d : ℝ) (i : U) :
    u i * d * inclusionProb D i +
        (∑ j, (u i * (2 * y j + u j) * pairInclusionProb D i j -
          u i * (2 * (a / Fintype.card U) * y j) * inclusionProb D i)) -
          w i * (y i * (1 - y i)) =
      row (inclusionProb D) (pairInclusionProb D) (interaction D a) w d
        (2 * (1 - a / Fintype.card U)) y u i := by
  let f (j : U) := u i * (2 * y j + u j) * pairInclusionProb D i j -
    u i * (2 * (a / Fintype.card U) * y j) * inclusionProb D i
  have he : (∑ j ∈ univ.erase i, f j) =
      u i * ∑ j ∈ univ.erase i,
        (pairInclusionProb D i j * u j - 2 * interaction D a i j * y j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold f interaction
    ring
  rw [← sum_erase_add univ f (mem_univ i), he, row, axis]
  dsimp only [f]
  rw [pairInclusionProb_self]
  ring

private lemma sample_product (n : ℕ) (F : U → ℝ → ℝ) (y : U → ℝ)
    (a d : ℝ) (ha : a = n + d) (hd : d = meanShrinkage (Fintype.card U) n)
    (hp : 0 < a) (s : Finset U) :
    a ^ 2 * ((estimate n F y s - populationMean y) ^ 2 -
      (shrunkenSampleMean n y s - populationMean y) ^ 2) =
    ∑ i, (F i (y i) * d * inclusionIndicator i s +
      ∑ j, (F i (y i) * (2 * y j + F j (y j)) *
        (inclusionIndicator i s * inclusionIndicator j s) -
        F i (y i) * (2 * (a / Fintype.card U) * y j) * inclusionIndicator i s)) := by
  let u (i : U) := F i (y i)
  let z (j : U) := (2 * y j + u j) * inclusionIndicator j s -
    2 * (a / Fintype.card U) * y j
  have he : (∑ j, z j) = 2 * (∑ j ∈ s, y j) + (∑ j ∈ s, u j) -
      2 * a * populationMean y := by
    rw [sum_sample_eq_sum_indicator y, sum_sample_eq_sum_indicator u, populationMean]
    rw [mul_sum, ← sum_add_distrib, ← mul_assoc (2 * a) (Fintype.card U : ℝ)⁻¹,
      mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold z
    ring
  have halg : a ^ 2 * ((estimate n F y s - populationMean y) ^ 2 -
      (shrunkenSampleMean n y s - populationMean y) ^ 2) =
      (∑ j ∈ s, u j) * (d + ∑ j, z j) := by
    rw [he]
    simp only [estimate, shrunkenSampleMean, ← hd, ← ha, u]
    field_simp
    ring
  rw [halg, sum_sample_eq_sum_indicator u, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_add, mul_sum]
  congr 1
  · dsimp only [u]
    ring
  apply sum_congr rfl
  intro j _
  dsimp only [z, u]
  ring

/-- Ordered-pair expansion of the exact scaled excess. A note on the units
of the slack is essential here. The weights in MeanSlack are w divided by a². -/
lemma risk_eq_sum_row (D : SamplingDesign U) (n : ℕ) (F : U → ℝ → ℝ)
    (a d : ℝ) (ha : a = n + d) (hd : d = meanShrinkage (Fintype.card U) n)
    (hp : 0 < a) (w : U → ℝ) (hs : MeanSlack D n (fun i => w i / a ^ 2))
    (y : U → ℝ) :
    a ^ 2 * (surveyMeanRisk D (estimate n F) y -
        minimaxMeanValue (Fintype.card U) n) =
      ∑ i, row (inclusionProb D) (pairInclusionProb D) (interaction D a) w d
        (2 * (1 - a / Fintype.card U)) y (fun j => F j (y j)) i := by
  let u (i : U) := F i (y i)
  let g (i j : U) (s : Finset U) :=
    u i * (2 * y j + u j) * (inclusionIndicator i s * inclusionIndicator j s) -
      u i * (2 * (a / Fintype.card U) * y j) * inclusionIndicator i s
  let f (i : U) (s : Finset U) := u i * d * inclusionIndicator i s + ∑ j, g i j s
  have hq : (∑ i, w i * (y i * (1 - y i))) =
      a ^ 2 * ∑ i, w i / a ^ 2 * (y i * (1 - y i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc (a ^ 2), mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]
  have he : (fun s => a ^ 2 * ((estimate n F y s - populationMean y) ^ 2 -
      (shrunkenSampleMean n y s - populationMean y) ^ 2)) = fun s => ∑ i, f i s :=
    funext (sample_product n F y a d ha hd hp)
  calc
    _ = pmfExpect D (fun s => a ^ 2 * ((estimate n F y s - populationMean y) ^ 2 -
        (shrunkenSampleMean n y s - populationMean y) ^ 2)) -
        ∑ i, w i * (y i * (1 - y i)) := by
      rw [← hs y, pmfExpect_smul, pmfExpect_sub, hq]
      unfold surveyMeanRisk
      ring
    _ = ∑ i, (pmfExpect D (f i) - w i * (y i * (1 - y i))) := by
      rw [he, pmfExpect_sum D univ f, sum_sub_distrib]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      dsimp only [f]
      rw [pmfExpect_add, pmfExpect_sum D univ (g i)]
      simp only [g, pmfExpect_sub, pmfExpect_smul]
      exact expanded_row D w y u a d i

/-- Reduction from a simultaneous bound on the full cube to two scalar tests
per response, given the exact slack and the design interaction inequalities. -/
lemma estimate_iff (D : SamplingDesign U) (n : ℕ) (F : U → ℝ → ℝ)
    (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 0)
    (a d : ℝ) (ha : a = n + d) (hd : d = meanShrinkage (Fintype.card U) n)
    (hp : 0 < a) (w : U → ℝ) (hs : MeanSlack D n (fun i => w i / a ^ 2))
    (hc : Compatible (inclusionProb D) (pairInclusionProb D) (interaction D a) w
      d (2 * (1 - a / Fintype.card U))) :
    AttainsMeanBound D n (estimate n F) ↔ ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 →
      Fits (inclusionProb D i) (w i) d (2 * (1 - a / Fintype.card U)) x (F i x) := by
  rw [← sum_row_nonpos_iff hc F h0 h1]
  constructor
  · intro h y hy
    rw [← risk_eq_sum_row D n F a d ha hd hp w hs]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (h.2 y hy))
  intro h
  refine ⟨uses_estimate D n F, fun y hy => ?_⟩
  have he := h y hy
  rw [← risk_eq_sum_row D n F a d ha hd hp w hs] at he
  apply sub_nonpos.mp
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_zero]
  exact he

omit [Fintype U] [DecidableEq U] in
private lemma shrink_bounds {N n : ℕ} (hn : 0 < n) (h : n < N) :
    0 < meanShrinkage N n ∧ (n : ℝ) + meanShrinkage N n ≤ N := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h2 : (n : ℝ) + 1 ≤ N := by exact_mod_cast h
  have h3 : 0 < (n : ℝ) := by exact_mod_cast hn
  have h4 : (n : ℝ) < N := by linarith
  have hp : 0 < (n : ℝ) * ((N : ℝ) - n) / (N - 1 : ℝ) :=
    div_pos (mul_pos h3 (sub_pos.mpr h4)) (sub_pos.mpr h1)
  refine ⟨Real.sqrt_pos.mpr hp, ?_⟩
  rw [add_comm, ← le_sub_iff_add_le, meanShrinkage]
  apply Real.sqrt_le_iff.mpr
  refine ⟨(sub_pos.mpr h4).le, (div_le_iff₀ (sub_pos.mpr h1)).mpr ?_⟩
  have hs : (n : ℝ) ≤ (N - n : ℝ) * (N - 1 : ℝ) := by
    nlinarith only [h2, mul_nonneg (show 0 ≤ (N : ℝ) - n - 1 by linarith)
      (sub_pos.mpr h1).le]
  nlinarith only [mul_le_mul_of_nonneg_left hs (sub_pos.mpr h4).le]

private lemma pair_le_marginal (D : SamplingDesign U) (i j : U) :
    pairInclusionProb D i j ≤ inclusionProb D j := by
  rw [pairInclusionProb_comm]
  exact pairInclusionProb_le_left D j i

private lemma pair_le_product (D : SamplingDesign U) (n : ℕ) (hn : 0 < n)
    (h : n < Fintype.card U) (hm : MatchesSRSInclusions D n) (i j : U) (hij : i ≠ j) :
    pairInclusionProb D i j ≤ inclusionProb D i * inclusionProb D j := by
  have hN : (1 : ℝ) < Fintype.card U := by
    exact_mod_cast (show 1 < Fintype.card U by omega)
  have hN0 : 0 < (Fintype.card U : ℝ) := by linarith
  have h' : (n : ℝ) ≤ Fintype.card U := by exact_mod_cast h.le
  rw [hm.2 i j hij, hm.1 i, hm.1 j, ← div_mul_div_comm]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg n) hN0.le)
  rw [div_le_div_iff₀ (sub_pos.mpr hN) hN0]
  linarith

/-- For matched inclusions, negative pair covariances already supply the
interaction inequality needed for the full risk bound. -/
lemma compatible_of_matches (D : SamplingDesign U) (n : ℕ) (hn : 0 < n)
    (h : n < Fintype.card U) (hf : ∀ s ∈ D.support, s.card = n)
    (hm : MatchesSRSInclusions D n) (a d : ℝ)
    (ha : a = n + d) (hd : d = meanShrinkage (Fintype.card U) n) :
    Compatible (inclusionProb D) (pairInclusionProb D) (interaction D a)
      (fun _ => d ^ 2 / Fintype.card U) d (2 * (1 - a / Fintype.card U)) := by
  have hN : 0 < (Fintype.card U : ℝ) := by exact_mod_cast lt_trans hn h
  obtain ⟨hpos, hle⟩ := shrink_bounds hn h
  rw [← hd] at hpos hle
  have hab : a / Fintype.card U ≤ 1 := (div_le_one hN).mpr (le_trans ha.le hle)
  refine ⟨hpos, mul_nonneg (by norm_num) (sub_nonneg.mpr hab),
    interaction_sum D n hf hN.ne' a d ha, ?_⟩
  intro i j hij
  have hh := pair_le_product D n hn h hm i j hij
  have hi := inclusionProb_nonneg D i
  have hj := inclusionProb_nonneg D j
  have hb : d / Fintype.card U * inclusionProb D i ≤ interaction D a i j := by
    unfold interaction
    rw [ha, add_div]
    rw [hm.1 j] at hh
    nlinarith only [hh]
  refine ⟨pairInclusionProb_nonneg D i j, pair_le_marginal D i j,
    (mul_nonneg (div_nonneg hpos.le hN.le) hi).trans hb, ?_⟩
  calc
    _ ≤ inclusionProb D i * inclusionProb D j * (d ^ 2 / Fintype.card U) :=
      mul_le_mul_of_nonneg_right hh (div_nonneg (sq_nonneg _) hN.le)
    _ = d / Fintype.card U * inclusionProb D i * inclusionProb D j * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hj) hpos.le

/-- All signed profile changes that attain the minimax bound for any
fixed-size design with the first two inclusion probabilities of SRS. -/
theorem estimate_iff_of_matches (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (h : n < Fintype.card U) (hf : ∀ s ∈ D.support, s.card = n)
    (hm : MatchesSRSInclusions D n) (F : U → ℝ → ℝ)
    (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 0) :
    let d := meanShrinkage (Fintype.card U) n
    AttainsMeanBound D n (estimate n F) ↔ ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 →
      Fits ((n : ℝ) / Fintype.card U) (d ^ 2 / Fintype.card U)
        d (2 * (1 - (n + d) / Fintype.card U)) x (F i x) := by
  let d := meanShrinkage (Fintype.card U) n
  have hp : 0 < (n : ℝ) + d := add_pos (by positivity) (shrink_bounds hn h).1
  have hs : MeanSlack D n (fun _ => d ^ 2 / Fintype.card U / (n + d) ^ 2) := by
    have he : d ^ 2 / Fintype.card U / (n + d) ^ 2 =
        4 * minimaxMeanValue (Fintype.card U) n / Fintype.card U := by
      unfold minimaxMeanValue
      dsimp only [d]
      rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0),
        div_right_comm]
    rw [he]
    exact meanSlack_of_matches D n hn h hm
  have hh := estimate_iff D n F h0 h1 _ d rfl rfl hp _ hs
    (compatible_of_matches D n hn h hf hm _ d rfl rfl)
  simpa only [hm.1, d] using hh

private lemma pair_omission (D : SamplingDesign U) (n : ℕ)
    (hc : n + 1 = Fintype.card U) (hf : ∀ s ∈ D.support, s.card = n)
    (i j : U) (hij : i ≠ j) :
    pairInclusionProb D i j = inclusionProb D i + inclusionProb D j - 1 := by
  have he : pmfExpect D (fun s => inclusionIndicator i s * inclusionIndicator j s) =
      pmfExpect D (fun s => inclusionIndicator i s + inclusionIndicator j s - 1) := by
    apply pmfExpect_congr_on_support
    intro s hs
    by_cases hi : i ∈ s
    · simp [inclusionIndicator, hi]
    have hj : j ∈ s := by
      have hcard : sᶜ.card = 1 := by rw [card_compl, hf s hs]; omega
      obtain ⟨a, ha⟩ := card_eq_one.mp hcard
      by_contra h
      have ia : i = a := mem_singleton.mp (ha ▸ (mem_compl.mpr hi))
      have ja : j = a := mem_singleton.mp (ha ▸ (mem_compl.mpr h))
      exact hij (ia.trans ja.symm)
    simp [inclusionIndicator, hi, hj]
  rw [pmfExpect_sub, pmfExpect_add, pmfExpect_const] at he
  exact he

/-- If exactly one label is missed on every possible draw, the interaction for
i and j is the omission probability of j. The omissions need not be uniform. -/
lemma compatible_of_one_omission (D : SamplingDesign U) (n : ℕ)
    (hc : n + 1 = Fintype.card U) (hf : ∀ s ∈ D.support, s.card = n) :
    Compatible (inclusionProb D) (pairInclusionProb D)
      (interaction D (Fintype.card U)) (fun i => 1 - inclusionProb D i)
      1 (2 * (1 - (Fintype.card U : ℝ) / Fintype.card U)) := by
  have hN : (Fintype.card U : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card U ≠ 0 by omega)
  have ha : (Fintype.card U : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hc.symm
  refine ⟨zero_lt_one, by simp [hN],
    interaction_sum D n hf hN _ _ ha, ?_⟩
  intro i j hij
  have he : interaction D (Fintype.card U) i j = 1 - inclusionProb D j := by
    rw [interaction, div_self hN, one_mul, pair_omission D n hc hf i j hij]
    ring
  have hp := sub_nonneg.mpr (inclusionProb_le_one D j)
  have hl := pair_le_marginal D i j
  refine ⟨pairInclusionProb_nonneg D i j, hl, he.symm ▸ hp, ?_⟩
  rw [he, mul_one, mul_comm (pairInclusionProb D i j)]
  exact mul_le_mul_of_nonneg_left hl hp

/-- Sharp per-label conditions when one unit is missed. A never observed
label imposes no constraint. A label always included must have zero change. -/
theorem estimate_iff_of_one_omission (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (hc : n + 1 = Fintype.card U)
    (hf : ∀ s ∈ D.support, s.card = n) (F : U → ℝ → ℝ)
    (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 0) :
    AttainsMeanBound D n (estimate n F) ↔ ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 →
      inclusionProb D i * ((F i x) ^ 2 + |F i x|) ≤
        (1 - inclusionProb D i) * (x * (1 - x)) := by
  have hN : 0 < (Fintype.card U : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card U by omega)
  have ha : (Fintype.card U : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hc.symm
  have hd : meanShrinkage (Fintype.card U) n = 1 := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [← hc, meanShrinkage]
    push_cast
    rw [show (n : ℝ) * ((n + 1 : ℝ) - n) / (n + 1 - 1 : ℝ) = 1 by
      rw [add_sub_cancel_left, add_sub_cancel_right, mul_one, div_self hn'], Real.sqrt_one]
  rw [estimate_iff D n F h0 h1 _ 1 ha hd.symm hN _
    (meanSlack_of_one_omission D n hn hc hf) (compatible_of_one_omission D n hc hf)]
  simp only [div_self hN.ne', sub_self, mul_zero]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  have hi := inclusionProb_nonneg D i
  unfold Fits axis
  rcases le_total 0 (F i x) with hu | hu
  · rw [abs_of_nonneg hu]
    constructor
    · exact fun h => by linarith only [h.1]
    intro h
    exact ⟨by linarith only [h], by nlinarith only [h, mul_nonneg hi hu]⟩
  rw [abs_of_nonpos hu]
  constructor
  · exact fun h => by linarith only [h.2]
  intro h
  exact ⟨by nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos hi hu], by linarith only [h]⟩

end StatLean.ExperimentalDesign.AdditiveMean

/-!
## Exact coefficients for quadratic perturbations of the sample mean

The argument of `estimate` is a change to the numerator, so the actual
coefficient in a report is the number below divided by the denominator n+d.
The coordinate test is first reduced on the open interval. Its residual
polynomial is then compared on the closure, including both endpoints.
-/

namespace StatLean.ExperimentalDesign.AdditiveMean

/-- A signed quadratic change passes both single-response tests. -/
def QuadraticOK (p w d c v : ℝ) : Prop :=
  ∀ x, x ∈ Set.Icc (0 : ℝ) 1 → Fits p w d c x (v * (x * (1 - x)))

/-- The maximum of the test polynomial over the unit interval. -/
noncomputable def peak (d c u : ℝ) : ℝ :=
  if u ≤ c then u * (d + c) else d * u + (u + c) ^ 2 / 4

/-- Largest allowed absolute numerator coefficient. Here r is the scaled
slack divided by the inclusion probability, assumed positive in the denominator. -/
noncomputable def radius (d c r : ℝ) : ℝ :=
  if r ≤ c * (d + c) then r / (d + c) else
    2 * (Real.sqrt (d ^ 2 + d * c + r) - d) - c

private noncomputable def poly (d c u x : ℝ) : ℝ :=
  d * u + u ^ 2 * (x * (1 - x)) + c * u * x

private lemma quad_neg {p w d c v : ℝ} (h : QuadraticOK p w d c v) :
    QuadraticOK p w d c (-v) := by
  intro x hx
  have h' := h (1 - x) ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have he : 1 - (1 - x) = x := by ring
  rw [he, mul_comm (1 - x) x] at h'
  rw [neg_mul]
  exact ⟨by simpa only [he] using h'.2, by simpa only [neg_neg] using h'.1⟩

private lemma quad_abs (p w d c v : ℝ) :
    QuadraticOK p w d c v ↔ QuadraticOK p w d c |v| := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
  rw [abs_of_nonpos hv]
  exact ⟨quad_neg, fun h => by simpa only [neg_neg] using quad_neg h⟩

private lemma axis_factor (p w d c u x : ℝ) :
    axis p w d c x (u * (x * (1 - x))) =
      (p * poly d c u x - w) * (x * (1 - x)) := by
  unfold axis poly
  ring

private lemma quad_poly {p d c u : ℝ} (hp : 0 < p) (w : ℝ)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hu : 0 ≤ u) :
    QuadraticOK p w d c u ↔ ∀ x, x ∈ Set.Icc (0 : ℝ) 1 → poly d c u x ≤ w / p := by
  constructor
  · intro h
    have he : Set.Ioo (0 : ℝ) 1 ⊆ {x | poly d c u x ≤ w / p} := by
      intro x hx
      have ha := (h x ⟨hx.1.le, hx.2.le⟩).1
      rw [axis_factor] at ha
      change poly d c u x ≤ w / p
      apply (le_div_iff₀' hp).mpr
      apply sub_nonpos.mp
      apply le_of_mul_le_mul_right _ (mul_pos hx.1 (sub_pos.mpr hx.2))
      rw [zero_mul]
      exact ha
    have hs : IsClosed {x | poly d c u x ≤ w / p} :=
      isClosed_le (by unfold poly; fun_prop) continuous_const
    have hh := closure_minimal he hs
    rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)] at hh
    exact fun _ hx => hh hx
  intro h x hx
  have hq := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have he : axis p w d c x (u * (x * (1 - x))) ≤ 0 := by
    rw [axis_factor]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((le_div_iff₀' hp).mp (h x hx))) hq
  refine ⟨he, le_trans ?_ he⟩
  have hh := mul_nonneg (mul_nonneg hp.le (add_nonneg (add_nonneg hd hd) hc))
    (mul_nonneg hu hq)
  unfold axis
  nlinarith only [hh]

private lemma poly_vertex (d c u x : ℝ) :
    d * u + (u + c) ^ 2 / 4 - poly d c u x = (u * x - (u + c) / 2) ^ 2 := by
  unfold poly
  ring

private lemma poly_peak (d r : ℝ) {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) :
    (∀ x, x ∈ Set.Icc (0 : ℝ) 1 → poly d c u x ≤ r) ↔ peak d c u ≤ r := by
  unfold peak
  split_ifs with h
  · constructor
    · intro h'
      have h1 := h' 1 ⟨zero_le_one, le_rfl⟩
      unfold poly at h1
      linarith
    intro h' x hx
    have he : u * (d + c) - poly d c u x = u * (1 - x) * (c - u * x) := by
      unfold poly
      ring
    have hp := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hx.2))
      (sub_nonneg.mpr ((mul_le_of_le_one_right hu hx.2).trans h))
    apply le_trans _ h'
    rw [← sub_nonneg, he]
    exact hp
  have hpos : 0 < u := hc.trans_lt (lt_of_not_ge h)
  constructor
  · intro h'
    let x := (u + c) / (2 * u)
    have h2 : 0 < 2 * u := by positivity
    have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (add_nonneg hu hc) h2.le, (div_le_one h2).mpr (by linarith)⟩
    have hv : u * x = (u + c) / 2 := by
      dsimp only [x]
      field_simp
    have he := poly_vertex d c u x
    rw [hv, sub_self, zero_pow (by norm_num : 2 ≠ 0), sub_eq_zero] at he
    exact le_trans he.le (h' x hx)
  intro h' x _
  apply le_trans _ h'
  rw [← sub_nonneg, poly_vertex]
  exact sq_nonneg _

private lemma peak_radius {d c r u : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hu : 0 ≤ u) :
    peak d c u ≤ r ↔ u ≤ radius d c r := by
  have hp := add_pos_of_pos_of_nonneg hd hc
  have hroot : d * u + (u + c) ^ 2 / 4 ≤ r ↔
      u ≤ 2 * (Real.sqrt (d ^ 2 + d * c + r) - d) - c := by
    have he : u ≤ 2 * (Real.sqrt (d ^ 2 + d * c + r) - d) - c ↔
        d + (u + c) / 2 ≤ Real.sqrt (d ^ 2 + d * c + r) := by
      constructor <;> intro h <;> linarith
    have hl : 0 ≤ d + (u + c) / 2 := by positivity
    have hr' : 0 ≤ d ^ 2 + d * c + r := by positivity
    rw [he, Real.le_sqrt hl hr']
    constructor <;> intro h <;> nlinarith only [h]
  unfold peak radius
  by_cases h : r ≤ c * (d + c)
  · rw [ite_eq_left h, le_div_iff₀ hp]
    by_cases h' : u ≤ c
    · rw [ite_eq_left h']
    rw [ite_eq_right h']
    have hl : r < u * (d + c) := h.trans_lt
      (mul_lt_mul_of_pos_right (lt_of_not_ge h') hp)
    have he : r < d * u + (u + c) ^ 2 / 4 := by nlinarith only [hl, sq_nonneg (u - c)]
    exact iff_of_false (not_le.mpr he) (not_le.mpr hl)
  rw [ite_eq_right h, ← hroot]
  by_cases h' : u ≤ c
  · rw [ite_eq_left h']
    have hl := le_trans (mul_le_mul_of_nonneg_right h' hp.le) (lt_of_not_ge h).le
    have he : d * u + (u + c) ^ 2 / 4 ≤ c * (d + c) := by
      nlinarith only [mul_le_mul_of_nonneg_left h' hd.le,
        pow_le_pow_left₀ (add_nonneg hu hc) (show u + c ≤ c + c by linarith) 2]
    exact iff_of_true hl (he.trans (lt_of_not_ge h).le)
  rw [ite_eq_right h']

/-- Exact scalar test for positive inclusion, allowing coefficients of either sign.
No division by the response slack is made at an endpoint. -/
lemma quadraticOK_iff {p w d c : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hd : 0 < d)
    (hc : 0 ≤ c) (v : ℝ) :
    QuadraticOK p w d c v ↔ |v| ≤ radius d c (w / p) := by
  rw [quad_abs p w d c v, quad_poly hp w hd.le hc (abs_nonneg v),
    poly_peak d (w / p) hc (abs_nonneg v),
    peak_radius hd hc (div_nonneg hw hp.le) (abs_nonneg v)]

/-- A correction specified by its signed numerator coefficient for each label. -/
noncomputable def quadratic {U : Type*} (v : U → ℝ) (i : U) (x : ℝ) : ℝ :=
  v i * (x * (1 - x))

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- All simultaneous quadratic corrections for a design matching SRS. -/
theorem quadratic_estimate_iff (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (h : n < Fintype.card U) (hf : ∀ s ∈ D.support, s.card = n)
    (hm : MatchesSRSInclusions D n) (v : U → ℝ) :
    let d := meanShrinkage (Fintype.card U) n
    let c := 2 * (1 - (n + d) / Fintype.card U)
    AttainsMeanBound D n (estimate n (quadratic v)) ↔
      ∀ i, |v i| ≤ radius d c (d ^ 2 / n) := by
  let d := meanShrinkage (Fintype.card U) n
  have hN : 0 < (Fintype.card U : ℝ) := by exact_mod_cast lt_trans hn h
  have hh := estimate_iff_of_matches D n hn h hf hm (quadratic v)
    (fun i => by simp [quadratic]) (fun i => by simp [quadratic])
  have hd : 0 < d := by
    have ht : (1 : ℝ) < Fintype.card U := by
      exact_mod_cast (show 1 < Fintype.card U by omega)
    have h' : (n : ℝ) < Fintype.card U := by exact_mod_cast h
    exact Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) (sub_pos.mpr h')) (sub_pos.mpr ht))
  have hc := (compatible_of_matches D n hn h hf hm _ d rfl rfl).2.1
  have hr : d ^ 2 / Fintype.card U / ((n : ℝ) / Fintype.card U) = d ^ 2 / n := by
    rw [div_div_div_cancel_right₀ hN.ne']
  refine hh.trans ?_
  apply forall_congr'
  intro i
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← hr]
  exact quadraticOK_iff (div_pos hn' hN)
    (div_nonneg (sq_nonneg d) hN.le) hd hc (v i)

omit [Fintype U] [DecidableEq U] in
private lemma half_test {p w : ℝ} (hp : 0 ≤ p) (v : ℝ) :
    (∀ x, x ∈ Set.Icc (0 : ℝ) 1 →
      p * ((v * (x * (1 - x))) ^ 2 + |v * (x * (1 - x))|) ≤ w * (x * (1 - x))) ↔
      p * (|v| + v ^ 2 / 4) ≤ w := by
  constructor
  · intro h
    have hh := h (1 / 2) (by constructor <;> norm_num)
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 * (1 - 1 / 2) by norm_num)] at hh
    nlinarith only [hh]
  intro h x hx
  have hq := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hm : x * (1 - x) ≤ 1 / 4 := by nlinarith only [sq_nonneg (x - 1 / 2)]
  rw [abs_mul, abs_of_nonneg hq]
  calc
    _ = p * (|v| + v ^ 2 * (x * (1 - x))) * (x * (1 - x)) := by ring
    _ ≤ w * (x * (1 - x)) := by
      apply mul_le_mul_of_nonneg_right _ hq
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hp) h
      nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg v)]

/-- With a single random omission, testing the midpoint is sufficient, even
when labels have inclusion probability zero or one. -/
theorem quadratic_estimate_iff_of_one_omission (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (hc : n + 1 = Fintype.card U)
    (hf : ∀ s ∈ D.support, s.card = n) (v : U → ℝ) :
    AttainsMeanBound D n (estimate n (quadratic v)) ↔
      ∀ i, inclusionProb D i * (|v i| + v i ^ 2 / 4) ≤ 1 - inclusionProb D i := by
  rw [estimate_iff_of_one_omission D n hn hc hf (quadratic v)
    (fun i => by simp [quadratic]) (fun i => by simp [quadratic])]
  apply forall_congr'
  intro i
  exact half_test (inclusionProb_nonneg D i) (v i)

end StatLean.ExperimentalDesign.AdditiveMean
