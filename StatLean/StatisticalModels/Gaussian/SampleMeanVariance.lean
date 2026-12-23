import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Sampling from the normal distribution: the sample mean and the residuals

Let `X₁, …, Xₙ` be independent real observations, `Xᵢ ∼ N(μᵢ, σ²)` with a common variance, and
write `X̄ = (∑ᵢ Xᵢ)/n`. This file proves two finite-sample facts of exact normal theory:

* **`gaussianSample_hasLaw_mean`** — `X̄ ∼ N((∑ᵢ μᵢ)/n, σ²/n)`; for a random sample
  (`μᵢ = μ` for all `i`) this is `X̄ ∼ N(μ, σ²/n)`, **`gaussianSample_hasLaw_mean_of_const`**;
* **`gaussianSample_indepFun_mean_resid`** — `X̄` is independent of the vector of residuals
  `(X₁ − X̄, …, Xₙ − X̄)`;
* `gaussianSample_indepFun_mean_comp_resid` — hence of every measurable function of the
  residuals;
* `gaussianSample_indepFun_mean_sumSq_div` — in particular of `∑ⱼ (Xⱼ − X̄)² / c` for every
  constant `c`;
* **`gaussianSample_indepFun_mean_unbiasedVar`** — the case `c = n − 1`: `X̄` and the sample
  variance `S² = ∑ⱼ (Xⱼ − X̄)² / (n − 1)` are independent.

Also public, as the starting point for the laws of `S²` and of the `t` statistic:
`gaussianSample_hasGaussianLaw_mean_resid` (the mean and the residuals are jointly Gaussian),
`gaussianSample_covariance`, `gaussianSample_covariance_mean_apply`,
`gaussianSample_variance_mean` and `gaussianSample_covariance_mean_resid`.

**Vocabulary.** The observations are given in Mathlib's terms, `iIndepFun X P` together with
`∀ i, HasLaw (X i) (gaussianReal (μ i) v) P`, where `v` is the variance. A sample given as a
sequence `Y : ℕ → Ω → ℝ` is restricted to its first `n` terms by
`hindep.precomp Fin.val_injective`. The mean is written out as `(∑ i, X i ω) / n`. This is the
body of `StatLean.Bayesian.sampleMean` and of `StatLean.RobustStatistics.sampleMean`, and
`c = n` gives the body of `StatLean.Bayesian.sampleVar`, so the statements apply to those
definitions as they stand. Definitions written with `(n)⁻¹ * ∑` (for example
`StatLean.HypothesisTesting.sampleVariance`, and `StatLean.CausalInference.popVar`, which
divides by `n − 1`) need a rewrite by `div_eq_inv_mul` first.

**Generality.** The means `μ i` may differ between observations: only the corollary
`gaussianSample_hasLaw_mean_of_const` assumes equal means, and the independence statements need
the common variance but not equal means. The textbook case is the random sample `μ i = μ`. The
law of the mean does not need the common variance either (for variances `σᵢ²` it is
`N((∑ᵢ μᵢ)/n, (∑ᵢ σᵢ²)/n²)`); it is stated here with a common variance to match the
independence statements. The chi-squared law of `(n − 1) S² / σ²` holds only for equal means
(for unequal means the sum of squares is noncentral) and is not proved here.

**Degenerate cases.** The hypotheses allow the following, in which the statements are true and
say nothing of interest:

* `v = 0` (point masses), which the textbook excludes;
* `n ≤ 1` in the independence statements, where every residual vanishes identically;
* `c = 0`, where `∑ⱼ (Xⱼ − X̄)² / c` is the constant `0` by the convention `x / 0 = 0`; this
  includes `n = 1` in `gaussianSample_indepFun_mean_unbiasedVar`;
* `n = 0` in `gaussianSample_hasLaw_mean` and `gaussianSample_variance_mean`, where both sides
  degenerate by the same convention (`X̄ = 0` and `N(0, 0)` is the point mass at `0`).
  `gaussianSample_hasLaw_mean_of_const` does need `n ≠ 0`: it is false for `n = 0`, `μ ≠ 0`.

**Reference.** G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002,
§5.3, Theorem 5.3.1, parts (a) (independence of `X̄` and `S²`) and (b) (law of `X̄`), stated
there for a random sample from `N(μ, σ²)` (verify §).

**Proof formalization notes.** Independent Gaussian variables are jointly Gaussian
(`iIndepFun.hasGaussianLaw`). The map `x ↦ (x̄, x₁ − x̄, …, xₙ − x̄)` is linear, so the mean and
the residuals are jointly Gaussian. Their covariances vanish because
`Cov(X̄, Xⱼ) = σ²/n = Var X̄`, and jointly Gaussian uncorrelated vectors are independent
(`HasGaussianLaw.indepFun_of_covariance_eval`). Other classical routes are Helmert's orthogonal
transformation and Basu's theorem
(`StatLean.PointEstimation.indepFun_of_boundedlyComplete_sufficient`). Independence from the
*vector* of residuals is stronger than part (a) of the theorem as stated.

**Related.** `StatLean.NonparametricStatistics.hasLaw_sum_mul_gaussianReal` gives the law of a
weighted sum `∑ᵢ cᵢ ξᵢ` of independent *centered* normal variables; with `cᵢ = 1/n` it is the
centered case of `gaussianSample_hasLaw_mean`. Neither statement contains the other.
Private lemmas elsewhere in the library prove the law of a sum of independent normal variables:
`map_sum_gaussianReal`
(`StatLean/HighDimensionalStatistics/CompressedSensing/GaussianChiSquared.lean`, unequal means
and variances) and `gaussian_sum_law`, `gaussian_standardized_sample_mean_law`
(`StatLean/AsymptoticStatistics/Examples/ScoreOperatorDenseRange.lean`, product of `N(μ, 1)`).
Being private, they cannot be used here.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace StatLean.StatisticalModels

section GaussianSample

variable {n : ℕ}

/-- LEAN-ONLY: the mean of a vector as a continuous linear map. -/
private noncomputable def meanCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (n : ℝ)⁻¹ • ∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

/-- LEAN-ONLY: `meanCLM` evaluates to the mean. -/
private theorem meanCLM_apply (x : Fin n → ℝ) : meanCLM n x = (∑ i, x i) / (n : ℝ) := by
  simp [meanCLM, div_eq_inv_mul]

/-- LEAN-ONLY: the continuous linear map `x ↦ (x̄, (x₁ − x̄, …, xₙ − x̄))`, the mean being stored
as a vector with one coordinate. -/
private noncomputable def meanResidCLM (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun _ : Fin 1 => meanCLM n).prod
    (ContinuousLinearMap.pi fun j : Fin n =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j - meanCLM n)

/-- LEAN-ONLY: `meanResidCLM` evaluates to the mean and the residuals. -/
private theorem meanResidCLM_apply (x : Fin n → ℝ) :
    meanResidCLM n x
      = (fun _ => (∑ i, x i) / (n : ℝ), fun j => x j - (∑ i, x i) / (n : ℝ)) := by
  refine Prod.ext (funext fun _ => ?_) (funext fun j => ?_)
  · simp [meanResidCLM, meanCLM_apply]
  · simp [meanResidCLM, meanCLM_apply]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Fin n → Ω → ℝ}
  {μ : Fin n → ℝ} {v : ℝ≥0}

/-- LEAN-ONLY: independent normal observations are jointly Gaussian (Mathlib's
`iIndepFun.hasGaussianLaw` in the vocabulary of this file). -/
private theorem gaussianSample_hasGaussianLaw (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) :
    HasGaussianLaw (fun ω => (X · ω)) P :=
  hindep.hasGaussianLaw fun i => (hlaw i).hasGaussianLaw

/-- LEAN-ONLY: each normal observation is square-integrable. -/
private theorem gaussianSample_memLp_two (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P)
    (i : Fin n) : MemLp (X i) 2 P :=
  (hlaw i).hasGaussianLaw.memLp_two

/-- LEAN-ONLY: the sample mean of independent normal observations is Gaussian. -/
private theorem gaussianSample_hasGaussianLaw_mean (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) :
    HasGaussianLaw (fun ω => (∑ i, X i ω) / (n : ℝ)) P := by
  have h := (gaussianSample_hasGaussianLaw hindep hlaw).map_fun (meanCLM n)
  simpa only [meanCLM_apply] using h

/-- **The sample mean and the residuals are jointly Gaussian**, for independent normal
observations: the pair `(X̄, (X₁ − X̄, …, Xₙ − X̄))` has a Gaussian law. The mean is stored as a
vector with one coordinate, the form that `HasGaussianLaw.indepFun_of_covariance_eval` takes. -/
theorem gaussianSample_hasGaussianLaw_mean_resid
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) :
    HasGaussianLaw (fun ω => ((fun _ : Fin 1 => (∑ i, X i ω) / (n : ℝ)),
      (fun j : Fin n => X j ω - (∑ i, X i ω) / (n : ℝ)))) P := by
  have h := (gaussianSample_hasGaussianLaw hindep hlaw).map_fun (meanResidCLM n)
  simpa only [meanResidCLM_apply] using h

/-- **Covariances of independent normal observations with a common variance**: `σ²` on the
diagonal and `0` off it. -/
theorem gaussianSample_covariance
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) (i j : Fin n) :
    cov[X i, X j; P] = if i = j then (v : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (hlaw i).aemeasurable, (hlaw i).variance_eq, variance_id_gaussianReal]
  · exact (hindep.indepFun h).covariance_eq_zero (gaussianSample_memLp_two hlaw i)
      (gaussianSample_memLp_two hlaw j)

/-- `Cov(X̄, Xⱼ) = σ²/n` for independent normal observations with a common variance. -/
theorem gaussianSample_covariance_mean_apply
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) (j : Fin n) :
    cov[fun ω => (∑ i, X i ω) / (n : ℝ), X j; P] = (v : ℝ) / n := by
  have := hindep.isProbabilityMeasure
  have hmem := gaussianSample_memLp_two hlaw
  have h1 : cov[fun ω => (∑ i, X i ω) / (n : ℝ), X j; P]
      = cov[fun ω => ∑ i, X i ω, X j; P] / (n : ℝ) := covariance_fun_div_left _
  have h2 : cov[fun ω => ∑ i, X i ω, X j; P] = ∑ i, cov[X i, X j; P] :=
    covariance_fun_sum_left hmem (hmem j)
  rw [h1, h2]
  simp [gaussianSample_covariance hindep hlaw]

/-- `Var X̄ = σ²/n` for independent normal observations with a common variance. For `n = 0`
both sides are `0`. -/
theorem gaussianSample_variance_mean
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) :
    Var[fun ω => (∑ i, X i ω) / (n : ℝ); P] = (v : ℝ) / n := by
  have := hindep.isProbabilityMeasure
  have hmem := gaussianSample_memLp_two hlaw
  have hM : MemLp (fun ω => (∑ i, X i ω) / (n : ℝ)) 2 P :=
    (gaussianSample_hasGaussianLaw_mean hindep hlaw).memLp_two
  have h1 : cov[fun ω => (∑ i, X i ω) / (n : ℝ), fun ω => (∑ j, X j ω) / (n : ℝ); P]
      = cov[fun ω => (∑ i, X i ω) / (n : ℝ), fun ω => ∑ j, X j ω; P] / (n : ℝ) :=
    covariance_fun_div_right _
  have h2 : cov[fun ω => (∑ i, X i ω) / (n : ℝ), fun ω => ∑ j, X j ω; P]
      = ∑ j, cov[fun ω => (∑ i, X i ω) / (n : ℝ), X j; P] :=
    covariance_fun_sum_right hmem hM
  rw [← covariance_self hM.aemeasurable, h1, h2]
  simp only [gaussianSample_covariance_mean_apply hindep hlaw, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne (n : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **The sample mean of independent normal observations with a common variance is normal**:
if `Xᵢ ∼ N(μᵢ, σ²)` are independent then `X̄ ∼ N((∑ᵢ μᵢ)/n, σ²/n)`. For `n = 0` both sides are
the point mass at `0`. -/
theorem gaussianSample_hasLaw_mean
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) :
    HasLaw (fun ω => (∑ i, X i ω) / (n : ℝ))
      (gaussianReal ((∑ i, μ i) / (n : ℝ)) (v / (n : ℝ≥0))) P := by
  have := hindep.isProbabilityMeasure
  have hG := gaussianSample_hasGaussianLaw_mean hindep hlaw
  have hmean : ∫ ω, (∑ i, X i ω) / (n : ℝ) ∂P = (∑ i, μ i) / (n : ℝ) := by
    rw [integral_div, integral_finsetSum _ fun i _ =>
      (gaussianSample_memLp_two hlaw i).integrable one_le_two]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hlaw i).integral_eq, integral_id_gaussianReal]
  have hcoe : ((v / (n : ℝ≥0) : ℝ≥0) : ℝ) = (v : ℝ) / n := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hmean, gaussianSample_variance_mean hindep hlaw, ← hcoe,
    Real.toNNReal_coe]

/-- **The sample mean of a normal sample is normal** (Casella–Berger, Theorem 5.3.1(b)
(verify §)): if `X₁, …, Xₙ` are independent with common law `N(μ, σ²)` then `X̄ ∼ N(μ, σ²/n)`. -/
theorem gaussianSample_hasLaw_mean_of_const {m : ℝ}
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: every observation has the law `N(m, v)`; CB Thm 5.3.1
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal m v) P)
    -- USER-INPUT: the sample is not empty; false for `n = 0`, `m ≠ 0`
    (hn : n ≠ 0) :
    HasLaw (fun ω => (∑ i, X i ω) / (n : ℝ)) (gaussianReal m (v / (n : ℝ≥0))) P := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := gaussianSample_hasLaw_mean (μ := fun _ => m) hindep hlaw
  have hm : (∑ _i : Fin n, m) / (n : ℝ) = m := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rwa [hm] at h

/-- The sample mean of independent normal observations with a common variance is uncorrelated
with each residual `Xⱼ − X̄`. -/
theorem gaussianSample_covariance_mean_resid
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) (j : Fin n) :
    cov[fun ω => (∑ i, X i ω) / (n : ℝ), fun ω => X j ω - (∑ i, X i ω) / (n : ℝ); P] = 0 := by
  have := hindep.isProbabilityMeasure
  have hM : MemLp (fun ω => (∑ i, X i ω) / (n : ℝ)) 2 P :=
    (gaussianSample_hasGaussianLaw_mean hindep hlaw).memLp_two
  rw [covariance_fun_sub_right hM (gaussianSample_memLp_two hlaw j) hM,
    gaussianSample_covariance_mean_apply hindep hlaw j, covariance_self hM.aemeasurable,
    gaussianSample_variance_mean hindep hlaw, sub_self]

/-- **The sample mean is independent of the vector of residuals** `(X₁ − X̄, …, Xₙ − X̄)`, for
independent normal observations with a common variance (the means may differ). For `n ≤ 1` the
residual vector is constant and the statement is degenerate. -/
theorem gaussianSample_indepFun_mean_resid
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) :
    IndepFun (fun ω => (∑ i, X i ω) / (n : ℝ))
      (fun ω (j : Fin n) => X j ω - (∑ i, X i ω) / (n : ℝ)) P := by
  have h := (gaussianSample_hasGaussianLaw_mean_resid hindep hlaw).indepFun_of_covariance_eval
    (X := fun (_ : Fin 1) ω => (∑ i, X i ω) / (n : ℝ))
    (Y := fun (j : Fin n) ω => X j ω - (∑ i, X i ω) / (n : ℝ))
    (fun _ j => gaussianSample_covariance_mean_resid hindep hlaw j)
  exact h.comp (φ := fun y : Fin 1 → ℝ => y 0) (ψ := id) (measurable_pi_apply 0) measurable_id

/-- The sample mean of independent normal observations with a common variance is independent of
every measurable function of the residuals. -/
theorem gaussianSample_indepFun_mean_comp_resid {β : Type*} [MeasurableSpace β]
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P)
    -- LEAN-ONLY: measurability of the statistic of the residuals; standard regularity
    {g : (Fin n → ℝ) → β} (hg : Measurable g) :
    IndepFun (fun ω => (∑ i, X i ω) / (n : ℝ))
      (fun ω => g (fun j => X j ω - (∑ i, X i ω) / (n : ℝ))) P :=
  (gaussianSample_indepFun_mean_resid hindep hlaw).comp (φ := id) measurable_id hg

/-- The sample mean is independent of the normalized sum of squares `∑ⱼ (Xⱼ − X̄)² / c`, for
independent normal observations with a common variance (the means may differ) and every
constant `c`: `c = n − 1` gives the sample variance `S²`, `c = n` the divide-by-`n` variance
(`StatLean.Bayesian.sampleVar`), `c = 1` the sum of squares. For `c = 0` or `n ≤ 1` the second
variable is the constant `0`. -/
theorem gaussianSample_indepFun_mean_sumSq_div
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) (c : ℝ) :
    IndepFun (fun ω => (∑ i, X i ω) / (n : ℝ))
      (fun ω => (∑ j, (X j ω - (∑ i, X i ω) / (n : ℝ)) ^ 2) / c) P :=
  gaussianSample_indepFun_mean_comp_resid hindep hlaw
    (g := fun r : Fin n → ℝ => (∑ j, r j ^ 2) / c) (by fun_prop)

/-- **Independence of the sample mean and the sample variance** of a normal sample
(Casella–Berger, Theorem 5.3.1(a) (verify §)): `X̄` and `S² = ∑ⱼ (Xⱼ − X̄)² / (n − 1)` are
independent. Proved for independent normal observations with a common variance, whose means may
differ. The content is for `n ≥ 2`; for `n ≤ 1` the second variable is the constant `0`. -/
theorem gaussianSample_indepFun_mean_unbiasedVar
    -- USER-INPUT: the observations are mutually independent; random sample, CB Thm 5.3.1
    (hindep : iIndepFun X P)
    -- USER-INPUT: observation `i` is `N(μ i, v)`, common variance; CB Thm 5.3.1 has `μ i = μ`
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) v) P) :
    IndepFun (fun ω => (∑ i, X i ω) / (n : ℝ))
      (fun ω => (∑ j, (X j ω - (∑ i, X i ω) / (n : ℝ)) ^ 2) / ((n : ℝ) - 1)) P :=
  gaussianSample_indepFun_mean_sumSq_div hindep hlaw _

end GaussianSample

end StatLean.StatisticalModels
