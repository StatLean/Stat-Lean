import StatLean.ComputationalStatistics.Resampling.MultinomialMoments

/-!
# Squared error risk of multinomial frequency estimates

Given counts from `n` independent draws on `m` categories, add a total pseudocount `c`
spread uniformly among the categories. The risk splits into a sum of variances and a sum
of squared biases. Taking `c = 0` gives the risk of empirical frequencies. Taking `c = √n`
makes the risk constant on the probability simplex.

**Reference.** P. Kairouz, K. Bonawitz and D. Ramage, *Discrete Distribution Estimation
under Local Privacy*, ICML 2016, supplementary material, Appendix E, pp. 4–5.
The display before (22) gives the empirical risk. Equations (25) and (26) give the
shrinkage rule and the minimax risk value. We derive the formula for general `c` from the
count moments and verify the pointwise risk of the rule in (25). The minimax lower bound
is outside the scope of this file.
-/

open MeasureTheory ProbabilityTheory

namespace StatLean.ComputationalStatistics

variable {m n : ℕ} {q : Fin m → ℝ}

/-- Exact total squared error risk of adding `c / m` to each of the `m` counts. -/
theorem integral_sq_error_smoothedFrequency [NeZero m] [NeZero n]
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) {c : ℝ} (hc : 0 ≤ c) :
    ∫ a, ∑ j, (((categoricalCounts a j : ℝ) + c / m) / (n + c) - q j) ^ 2
        ∂(Measure.pi fun _ : Fin n => categorical q)
      = (n * (1 - ∑ j, q j ^ 2) + c ^ 2 * ((∑ j, q j ^ 2) - 1 / m)) / (n + c) ^ 2 := by
  have : IsProbabilityMeasure (categorical q) := isProbabilityMeasure_categorical hq0 hq1
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : (n : ℝ) + c ≠ 0 := by positivity
  -- Translate each count before scaling. Translation preserves its variance.
  have hcoord (j : Fin m) :
      ∫ a, (((categoricalCounts a j : ℝ) + c / m) / (n + c) - q j) ^ 2
          ∂(Measure.pi fun _ : Fin n => categorical q)
        = (n * (q j * (1 - q j)) + c ^ 2 * (1 / m - q j) ^ 2) / (n + c) ^ 2 := by
    let P := Measure.pi fun _ : Fin n => categorical q
    let X := fun a : Fin n → Fin m => (categoricalCounts a j : ℝ)
    let b := c / m - (n + c) * q j
    have hX : Integrable X P := Integrable.of_finite
    have hXb : MemLp (fun a => X a + b) 2 P :=
      (memLp_two_iff_integrable_sq
        (hX.add (integrable_const b)).aestronglyMeasurable).mpr Integrable.of_finite
    have hvar := variance_eq_sub hXb
    have hmean : ∫ a, X a ∂P = n * q j := integral_categoricalCount hq0 hq1 j
    have hv : variance X P = n * q j * (1 - q j) := variance_categoricalCount hq0 hq1 j
    rw [variance_add_const hX.aestronglyMeasurable, hv,
      integral_add hX (integrable_const b), hmean, integral_const] at hvar
    simp only [Pi.pow_apply, probReal_univ, one_smul] at hvar
    have hshift (a : Fin n → Fin m) :
        ((categoricalCounts a j : ℝ) + c / m) / (n + c) - q j = (X a + b) / (n + c) := by
      rw [div_sub' hd, add_sub_assoc]
    simp_rw [hshift, div_pow]
    rw [integral_div, sub_eq_iff_eq_add.mp hvar.symm]
    unfold b
    ring
  have hsum : ∑ j, q j * (1 - q j) = 1 - ∑ j, q j ^ 2 := by
    simp_rw [mul_sub, mul_one, ← sq]
    rw [Finset.sum_sub_distrib, hq1]
  have hbias : ∑ j, (1 / (m : ℝ) - q j) ^ 2 = (∑ j, q j ^ 2) - 1 / m := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hq1]
    field_simp
    ring
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite,
    Finset.sum_congr rfl fun j _ => hcoord j, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hbias]

/-- The expected total squared error of the empirical frequencies. -/
theorem integral_sq_error_empiricalFrequency [NeZero m] [NeZero n]
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    ∫ a, ∑ j, ((categoricalCounts a j : ℝ) / n - q j) ^ 2
        ∂(Measure.pi fun _ : Fin n => categorical q)
      = (1 - ∑ j, q j ^ 2) / n := by
  have h := integral_sq_error_smoothedFrequency (n := n) hq0 hq1 (le_refl 0)
  simp only [zero_div, add_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  rw [h]
  field_simp

/-- Adding `√n / m` to each count yields the same risk for every probability vector. -/
theorem integral_sq_error_sqrt_smoothedFrequency [NeZero m] [NeZero n]
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    ∫ a, ∑ j, (((categoricalCounts a j : ℝ) + √n / m) / (n + √n) - q j) ^ 2
        ∂(Measure.pi fun _ : Fin n => categorical q)
      = (1 - 1 / (m : ℝ)) / (1 + √n) ^ 2 := by
  rw [integral_sq_error_smoothedFrequency hq0 hq1 (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have hden : ((n : ℝ) + √n) ^ 2 = n * (1 + √n) ^ 2 := by
    rw [show (n : ℝ) + √n = √n * (1 + √n) by
      rw [mul_add, mul_one, ← sq, Real.sq_sqrt (Nat.cast_nonneg _), add_comm],
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [hden, ← mul_add, mul_div_mul_left _ _ hn]
  congr 1
  ring

end StatLean.ComputationalStatistics
