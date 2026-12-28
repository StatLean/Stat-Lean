import StatLean.ExperimentalDesign.ForMathlib.PMFSupport
import StatLean.ExperimentalDesign.SurveySampling.SampleSize
import StatLean.ExperimentalDesign.SurveySampling.SimpleRandomSampling

/-!
# Sample mean precision and joint inclusion probabilities

Under a positive fixed sample size, requiring unbiasedness and no larger variance
than simple random sampling for every response vector forces all pair inclusion
probabilities to agree, including the diagonal. This is also sufficient.
For background on controlled sampling, see Lahiri and Mukerjee (2000), Theorem 1.
The proof below tests the guarantee on individual units and pairs of units.
-/

namespace StatLean.ExperimentalDesign

open Finset
open scoped ENNReal

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- For every population, the ordinary sample mean is unbiased and
its variance is at most that under simple random sampling. -/
def PreservesSRS (D : SamplingDesign U) (m : ℕ) (hm : m ≤ Fintype.card U) : Prop :=
  ∀ y : U → ℝ,
    pmfExpect D (sampleMean y) = populationMean y ∧
      pmfVar D (sampleMean y) ≤ pmfVar (simpleRandomSampling m hm) (sampleMean y)

/-! ## Population-uniform precision and inclusion probabilities -/

section Precision

variable {D : SamplingDesign U} {m : ℕ}

private lemma simple_fixed (hm : m ≤ Fintype.card U) :
    HasSampleSize (simpleRandomSampling m hm) m :=
  fun _ hs => mem_support_simpleRandomSampling.mp hs

private lemma expand_mean (hD : HasSampleSize D m) (hp : 0 < m) (y : U → ℝ)
    (s : Finset U) (hs : s ∈ D.support) :
    (m : ℝ) * sampleMean y s = ∑ i, y i * inclusionIndicator i s := by
  rw [sampleMean, hD s hs, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    sum_sample_eq_sum_indicator]
  exact sum_congr rfl fun i _ => mul_comm _ _

private lemma first_moment (hD : HasSampleSize D m) (hp : 0 < m) (y : U → ℝ) :
    (m : ℝ) * pmfExpect D (sampleMean y) = ∑ i, y i * inclusionProb D i := by
  rw [← pmfExpect_smul, ← show pmfExpect D (fun s => ∑ i, y i * inclusionIndicator i s) =
      ∑ i, y i * inclusionProb D i from by
        rw [pmfExpect_sum D univ (fun i s => y i * inclusionIndicator i s)]
        simp only [pmfExpect_smul, inclusionProb]]
  exact pmfExpect_congr_on_support D (expand_mean hD hp y)

private lemma second_moment (hD : HasSampleSize D m) (hp : 0 < m) (y : U → ℝ) :
    (m : ℝ) ^ 2 * pmfExpect D (fun s => sampleMean y s ^ 2) =
      ∑ i, y i * ∑ j, y j * pairInclusionProb D i j := by
  let f (i j : U) (s : Finset U) :=
    y j * (inclusionIndicator i s * inclusionIndicator j s)
  rw [← pmfExpect_smul]
  trans pmfExpect D (fun s => ∑ i, y i * ∑ j, f i j s)
  · apply pmfExpect_congr_on_support
    intro s hs
    rw [← mul_pow, expand_mean hD hp y s hs, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    ring
  · rw [pmfExpect_sum D univ (fun i s => y i * ∑ j, f i j s)]
    apply sum_congr rfl
    intro i _
    rw [pmfExpect_smul, pmfExpect_sum D univ (f i)]
    simp only [f, pmfExpect_smul, pairInclusionProb]

/-- A response supported on two units, with a signed coefficient on the second. -/
private def testPair (i j : U) (c : ℝ) (v : U) : ℝ :=
  (if i = v then 1 else 0) + (if j = v then c else 0)

private lemma test_sum (i j : U) (c : ℝ) (f : U → ℝ) :
    ∑ v, testPair i j c v * f v = f i + c * f j := by
  simp [testPair, add_mul, ite_mul, sum_add_distrib]

private lemma test_second (D : SamplingDesign U) (i j : U) (c : ℝ) :
    (∑ u, testPair i j c u * ∑ v, testPair i j c v * pairInclusionProb D u v) =
      inclusionProb D i + c * (2 * pairInclusionProb D i j + c * inclusionProb D j) := by
  simp only [test_sum, pairInclusionProb_self, pairInclusionProb_comm D j i]
  ring

private lemma match_pairs (hD : HasSampleSize D m) (hp : 0 < m)
    {hm : m ≤ Fintype.card U} (h : PreservesSRS D m hm) (i j : U) :
    pairInclusionProb D i j = pairInclusionProb (simpleRandomSampling m hm) i j := by
  let E := simpleRandomSampling m hm
  have hE : HasSampleSize E m := simple_fixed hm
  have hav (y : U → ℝ) : pmfExpect D (sampleMean y) = pmfExpect E (sampleMean y) :=
    (h y).1.trans (srs_sampleMean_unbiased m hm hp.ne' y).symm
  have hfirst (u : U) : inclusionProb D u = inclusionProb E u := by
    have he := congrArg (fun x => (m : ℝ) * x) (hav (testPair u u 0))
    simp only [first_moment hD hp, first_moment hE hp, test_sum, zero_mul, add_zero] at he
    exact he
  have bound (c : ℝ) :
      inclusionProb D i + c * (2 * pairInclusionProb D i j + c * inclusionProb D j) ≤
      inclusionProb E i + c * (2 * pairInclusionProb E i j + c * inclusionProb E j) := by
    let y := testPair i j c
    have hv := (h y).2
    rw [pmfVar_eq_expect_sq_sub_sq, pmfVar_eq_expect_sq_sub_sq, hav, sub_le_sub_iff_right] at hv
    rw [← test_second, ← test_second, ← second_moment hD hp, ← second_moment hE hp]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  change pairInclusionProb D i j = pairInclusionProb E i j
  have h₁ := bound 1
  have h₂ := bound (-1)
  rw [hfirst i, hfirst j] at h₁ h₂
  linarith

private lemma matched_moments {E : SamplingDesign U}
    (hD : HasSampleSize D m) (hE : HasSampleSize E m) (hp : 0 < m)
    (h : ∀ i j, pairInclusionProb D i j = pairInclusionProb E i j) (y : U → ℝ) :
    pmfExpect D (sampleMean y) = pmfExpect E (sampleMean y) ∧
    pmfVar D (sampleMean y) = pmfVar E (sampleMean y) := by
  have hf (i : U) : inclusionProb D i = inclusionProb E i := by
    simpa only [pairInclusionProb_self] using h i i
  have hav : pmfExpect D (sampleMean y) = pmfExpect E (sampleMean y) := by
    apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by positivity)
    rw [first_moment hD hp, first_moment hE hp]
    simp only [hf]
  refine ⟨hav, ?_⟩
  rw [pmfVar_eq_expect_sq_sub_sq, pmfVar_eq_expect_sq_sub_sq, hav]
  congr 1
  apply mul_left_cancel₀ (show (m : ℝ) ^ 2 ≠ 0 by positivity)
  rw [second_moment hD hp, second_moment hE hp]
  simp only [h]

/-- Uniform unbiasedness and variance no larger than under a simple
random sample force equality of every pair inclusion probability,
including the diagonal. These probabilities also suffice. -/
lemma preservesSRS_iff_pairs
    (D : SamplingDesign U) (m : ℕ)
    -- LEAN-ONLY: The reference sample exists.
    (hm : m ≤ Fintype.card U)
    -- USER-INPUT: Measure at least one unit.
    (hp : 0 < m)
    -- USER-INPUT: The measurement count is fixed.
    (hD : HasSampleSize D m) :
    PreservesSRS D m hm ↔ ∀ i j,
      pairInclusionProb D i j =
        pairInclusionProb (simpleRandomSampling m hm) i j := by
  refine ⟨match_pairs hD hp, ?_⟩
  intro h y
  obtain ⟨ha, hv⟩ := matched_moments hD (simple_fixed hm) hp h y
  exact ⟨ha.trans (srs_sampleMean_unbiased m hm hp.ne' y), hv.le⟩

end Precision

end StatLean.ExperimentalDesign
