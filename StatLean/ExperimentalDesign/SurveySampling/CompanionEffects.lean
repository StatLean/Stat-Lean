import StatLean.ExperimentalDesign.SurveySampling.MeanRuleUniqueness

/-!
# A counterexample to checking one response at a time

This five-unit calculation uses `MeanRuleUniqueness` to illustrate
the role of the fixed-coordinate hypothesis in `AdditiveMean`.

## Why additive changes must use the same functions in every sample

On the uniform three-subsets of five labels the change below is observable.
It changes sign with the other selected labels. Every population with at most
one nonbinary response passes the risk test, but one with two such responses
does not. The two coordinate factors have zero joint moment with every
inclusion indicator and have a positive moment with one another.
-/

open Finset

namespace StatLean.ExperimentalDesign.AdditiveExample

/-- All ten three-subsets receive the same probability. -/
noncomputable def design : SamplingDesign (Fin 5) :=
  simpleRandomSampling 3 (by simp)

/-- Denominator of the three-draw shrunken mean. -/
noncomputable def scale : ℝ := 3 + meanShrinkage 5 3

private lemma scale_pos : 0 < scale := by
  have h : 0 ≤ meanShrinkage 5 3 := Real.sqrt_nonneg _
  unfold scale
  positivity

private noncomputable def q (x : ℝ) : ℝ := x * (1 - x)

private noncomputable def sign (i j : Fin 5) (s : Finset (Fin 5)) : ℝ :=
  inclusionIndicator i s * (inclusionIndicator j s - inclusionIndicator 4 s) *
    (inclusionIndicator 2 s - inclusionIndicator 3 s)

/-- The changes for labels zero and one use the identities of their companions. -/
noncomputable def report (y : Fin 5 → ℝ) (s : Finset (Fin 5)) : ℝ :=
  shrunkenSampleMean 3 y s +
    (8 / 5 * q (y 0) * sign 0 1 s + 8 / 5 * q (y 1) * sign 1 0 s) / scale

/-- Companion identities are always known, and only included responses are used. -/
lemma uses_report : UsesSampleResponses design report := by
  intro s hs y z he
  have h (i j : Fin 5) : 8 / 5 * q (y i) * sign i j s = 8 / 5 * q (z i) * sign i j s := by
    by_cases hi : i ∈ s
    · rw [he i hi]
    simp [sign, inclusionIndicator, hi]
  rw [report, report, usesSampleResponses_shrunkenSampleMean design 3 s hs y z he,
    h 0 1, h 1 0]

private lemma average (f : Finset (Fin 5) → ℝ) :
    pmfExpect design f =
      (f {0, 1, 2} + f {0, 1, 3} + f {0, 1, 4} + f {0, 2, 3} + f {0, 2, 4} +
        f {0, 3, 4} + f {1, 2, 3} + f {1, 2, 4} + f {1, 3, 4} + f {2, 3, 4}) / 10 := by
  have ht : powersetCard 3 (univ : Finset (Fin 5)) =
      {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
        {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}} := by decide
  rw [design, simpleRandomSampling, pmfExpect_uniformOfFinset, ht]
  simp +decide [sum_insert, card_insert_of_notMem]
  ring

private lemma moment (y : Fin 5 → ℝ) (b u v : ℝ) :
    pmfExpect design (fun s =>
      ((∑ i ∈ s, y i) + b + (u * sign 0 1 s + v * sign 1 0 s)) ^ 2 -
        ((∑ i ∈ s, y i) + b) ^ 2) = 2 / 5 * (u ^ 2 + u * v + v ^ 2) := by
  rw [average]
  simp +decide [sum_insert, sign, inclusionIndicator]
  ring

private lemma baseline (y : Fin 5 → ℝ) :
    scale ^ 2 * (surveyMeanRisk design (shrunkenSampleMean 3) y - minimaxMeanValue 5 3) =
      -(3 / 10) * ∑ i, q (y i) := by
  have hm : MatchesSRSInclusions design 3 :=
    ⟨fun i => srs_inclusionProb 3 (by simp) i,
      fun _ _ he => srs_pairInclusionProb 3 (by simp) he⟩
  have he := meanSlack_of_matches design 3 (by decide) (by simp) hm y
  rw [Fintype.card_fin, ← mul_sum] at he
  have hd : meanShrinkage 5 3 ^ 2 = 3 / 2 := by
    rw [meanShrinkage, Real.sq_sqrt (by norm_num)]
    norm_num
  have hv : scale ^ 2 * (4 * minimaxMeanValue 5 3 / (5 : ℝ)) = 3 / 10 := by
    have he' : minimaxMeanValue 5 3 = meanShrinkage 5 3 ^ 2 / (4 * scale ^ 2) := by
      norm_num [minimaxMeanValue, scale]
    rw [he', hd]
    rw [← mul_div_assoc (4 : ℝ), mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0),
      ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 scale_pos.ne')]
    norm_num
  norm_num only [Nat.cast_ofNat] at he
  have hh : surveyMeanRisk design (shrunkenSampleMean 3) y - minimaxMeanValue 5 3 =
      -(4 * minimaxMeanValue 5 3 / 5) * ∑ i, q (y i) := by
    unfold q
    linarith only [he]
  rw [hh, ← mul_assoc, mul_neg, hv]

/-- The exact scaled excess over the minimax value, including the interaction of
the two sample-dependent terms. -/
lemma risk_report (y : Fin 5 → ℝ) :
    scale ^ 2 * (surveyMeanRisk design report y - minimaxMeanValue 5 3) =
      128 / 125 * ((y 0 * (1 - y 0)) ^ 2 + (y 0 * (1 - y 0)) * (y 1 * (1 - y 1)) +
        (y 1 * (1 - y 1)) ^ 2) - 3 / 10 * ∑ i, y i * (1 - y i) := by
  let b := meanShrinkage 5 3 / 2 - scale * populationMean y
  let u := 8 / 5 * q (y 0)
  let v := 8 / 5 * q (y 1)
  have hm (s : Finset (Fin 5)) :
      scale * (shrunkenSampleMean 3 y s - populationMean y) = (∑ i ∈ s, y i) + b := by
    have hg : shrunkenSampleMean 3 y s = ((∑ i ∈ s, y i) + meanShrinkage 5 3 / 2) / scale := by
      norm_num [shrunkenSampleMean, scale]
    rw [hg, mul_sub, mul_div_cancel₀ _ scale_pos.ne']
    unfold b
    ring
  have hr (s : Finset (Fin 5)) :
      scale * (report y s - populationMean y) =
        (∑ i ∈ s, y i) + b + (u * sign 0 1 s + v * sign 1 0 s) := by
    rw [report, add_sub_right_comm, mul_add, hm, mul_div_cancel₀ _ scale_pos.ne']
  have hdelta : scale ^ 2 * (surveyMeanRisk design report y -
      surveyMeanRisk design (shrunkenSampleMean 3) y) =
      2 / 5 * (u ^ 2 + u * v + v ^ 2) := by
    rw [surveyMeanRisk, surveyMeanRisk, ← pmfExpect_sub, ← pmfExpect_smul,
      ← moment y b u v]
    apply pmfExpect_congr_on_support
    intro s _
    rw [mul_sub, ← mul_pow, ← mul_pow, hr, hm]
  have he := baseline y
  dsimp only [u, v, q] at hdelta he
  linear_combination hdelta + he

/-- As soon as either of the first two labels has a binary value, the bound
holds. In particular every test with at most one interior response passes. -/
theorem risk_report_le (y : Fin 5 → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hb : y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1) :
    surveyMeanRisk design report y ≤ minimaxMeanValue 5 3 := by
  let z (i : Fin 5) := y i * (1 - y i)
  have hz (i : Fin 5) : 0 ≤ z i := mul_nonneg (hy i).1 (sub_nonneg.mpr (hy i).2)
  have ht (i : Fin 5) : 128 / 125 * z i ^ 2 ≤ 3 / 10 * ∑ j, z j := by
    have hh : z i ≤ 1 / 4 := by
      unfold z
      nlinarith only [sq_nonneg (y i - 1 / 2)]
    have hs : z i ≤ ∑ j, z j :=
      single_le_sum (f := z) (fun j _ => hz j) (mem_univ _)
    nlinarith only [mul_le_mul_of_nonneg_left hh (hz i), hz i, hs]
  have hv : z 0 = 0 ∨ z 1 = 0 := by
    rcases hb with h | h | h | h
    · left; simp [z, h]
    · left; simp [z, h]
    · right; simp [z, h]
    · right; simp [z, h]
  apply sub_nonpos.mp
  apply le_of_mul_le_mul_left _ (pow_pos scale_pos 2)
  rw [mul_zero, risk_report]
  change 128 / 125 * (z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2) - 3 / 10 * ∑ j, z j ≤ 0
  rcases hv with h | h
  · simpa [h, sub_nonpos] using ht 1
  simpa [h, sub_nonpos] using ht 0

/-- The first two responses are both interior in this witness. -/
noncomputable def witness (i : Fin 5) : ℝ := if i = 0 ∨ i = 1 then 1 / 2 else 0

/-- The exact excess for the witness, with the same scaling as the identity. -/
theorem witness_excess :
    scale ^ 2 * (surveyMeanRisk design report witness - minimaxMeanValue 5 3) =
      21 / 500 := by
  rw [risk_report]
  norm_num [Fin.sum_univ_succ, witness]

/-- A sample-dependent signed change can pass every one-coordinate test
without attaining the minimax bound. -/
theorem report_not_optimal : ¬ AttainsMeanBound design 3 report := by
  intro h
  have hb (i : Fin 5) : witness i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold witness
    split <;> constructor <;> norm_num
  have hr := h.2 witness hb
  rw [Fintype.card_fin] at hr
  have he := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg scale) (sub_nonpos.mpr hr)
  rw [witness_excess] at he
  norm_num at he

end StatLean.ExperimentalDesign.AdditiveExample
