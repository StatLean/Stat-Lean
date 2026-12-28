import StatLean.NonparametricStatistics.KernelMean.TwoSample
import StatLean.NonparametricStatistics.RKHS.InnerKernel

/-!
# A scalar check of the squared discrepancy variance

For the linear kernel the covariance operators reduce to scalar variances.
This gives a check of the expression in Wei, Jalali and Sutherland,
*Maximum Mean Discrepancy with Unequal Sample Sizes via Generalized U-Statistics*
(arXiv:2512.13997v2, Theorem 3.4, p. 9) for their equation (1).
The comparison is specific to that version and to the all-cross-pairs statistic.
The actual sampling variance is derived from the observations.
-/

open ProbabilityTheory MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace StatLean.NonparametricStatistics

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {Z : TwoSampleIndex m n → Ω → ℝ}
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The all-pairs estimator for the linear kernel on the real line. -/
noncomputable def linearMmdSqEstimator (Z : TwoSampleIndex m n → Ω → ℝ) : Ω → ℝ :=
  letI := dualRKHS ℝ ℝ
  mmdSqEstimator ℝ Z

private lemma real_projection (P : Measure ℝ) (d : ℝ) :
    projectionMoment id P d = Var[id; P] * d ^ 2 := by
  rw [variance_eq_integral aemeasurable_id]
  simp only [projectionMoment, centeredFeature, Real.inner_apply, mul_pow, integral_mul_const]

private lemma real_interaction :
    interactionMoment id P Q = Var[id; P] * Var[id; Q] := by
  rw [variance_eq_integral aemeasurable_id, variance_eq_integral aemeasurable_id]
  simp only [interactionMoment, centeredFeature, Real.inner_apply, mul_pow]
  exact integral_prod_mul
    (fun x => (x - ∫ y, y ∂P) ^ 2) (fun x => (x - ∫ y, y ∂Q) ^ 2)

/-- For the real linear kernel the variance involves only means, variances, and sample sizes. -/
theorem variance_linearMmdSqEstimator
    -- USER-INPUT: first sample has at least two observations
    (hm : 2 ≤ m)
    -- USER-INPUT: second sample has at least two observations
    (hn : 2 ≤ n)
    -- USER-INPUT: both samples jointly independent
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: two groups with the indicated marginal laws
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: finite second moment for the first law
    (hP : Integrable (fun x => x ^ 2) P)
    -- USER-INPUT: finite second moment for the second law
    (hQ : Integrable (fun x => x ^ 2) Q) :
    let d := (∫ x, x ∂P) - ∫ x, x ∂Q
    let v := Var[id; P]
    let w := Var[id; Q]
    Var[linearMmdSqEstimator Z; ν] =
      4 * v * d ^ 2 / m + 4 * w * d ^ 2 / n +
      2 * v ^ 2 / (m * ((m : ℝ) - 1)) +
      2 * w ^ 2 / (n * ((n : ℝ) - 1)) +
      4 * v * w / (m * (n : ℝ)) := by
  let := dualRKHS ℝ ℝ
  have hk : kernelFun ℝ (X := ℝ) = id := funext (dualRKHS_kernelFun ℝ ℝ)
  have hd (x : ℝ) : scalarKernel ℝ x x = x ^ 2 := by
    rw [dualRKHS_scalarKernel, Real.inner_apply, sq]
  have h := variance_mmdSqEstimator (H := ℝ) hm hn hi hz hlaw (hk.symm ▸ measurable_id)
    (by simpa only [hd] using hP) (by simpa only [hd] using hQ)
  dsimp only at h ⊢
  simp only [kernelMean, hk, real_projection, real_interaction, id_eq] at h
  unfold linearMmdSqEstimator
  rw [h]
  ring

/-- Specialization of the right-hand side of arXiv:2512.13997v2, Theorem 3.4,
to the scalar linear kernel. This is the expression being tested. -/
noncomputable def linearMmdVarianceCandidate (m n : ℕ) (P Q : Measure ℝ) : ℝ :=
  let a := ∫ x, x ∂P
  let b := ∫ x, x ∂Q
  let v := Var[id; P]
  let w := Var[id; Q]
  let r := ((m : ℝ) - 2) / ((m : ℝ) - 1) * (((n : ℝ) - 2) / ((n : ℝ) - 1))
  4 / (m : ℝ) * (1 - 4 / (n : ℝ) * r) * ((a - b) ^ 2 * v) +
  4 / (n : ℝ) * (1 - 4 / (m : ℝ) * r) * ((a - b) ^ 2 * w) +
  2 / (m * ((m : ℝ) - 1)) * v ^ 2 + 2 / (n * ((n : ℝ) - 1)) * w ^ 2 +
  4 / (m * (n : ℝ)) * (v * w) + 16 / (m * (n : ℝ)) * r * (a ^ 2 * v + b ^ 2 * w)

/-- Exact difference between the scalar expression on p. 9 and the sampling variance. -/
theorem linearMmdVarianceCandidate_sub_variance
    -- USER-INPUT: first sample has at least two observations
    (hm : 2 ≤ m)
    -- USER-INPUT: second sample has at least two observations
    (hn : 2 ≤ n)
    -- USER-INPUT: both samples jointly independent
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: two groups with the indicated marginal laws
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: finite second moment for the first law
    (hP : Integrable (fun x => x ^ 2) P)
    -- USER-INPUT: finite second moment for the second law
    (hQ : Integrable (fun x => x ^ 2) Q) :
    let a := ∫ x, x ∂P
    let b := ∫ x, x ∂Q
    let v := Var[id; P]
    let w := Var[id; Q]
    let r :=
      ((m : ℝ) - 2) / ((m : ℝ) - 1) *
        (((n : ℝ) - 2) / ((n : ℝ) - 1))
    linearMmdVarianceCandidate m n P Q -
        Var[linearMmdSqEstimator Z; ν] =
      16 / (m * (n : ℝ)) * r *
        (a ^ 2 * v + b ^ 2 * w - (a - b) ^ 2 * (v + w)) := by
  have h := variance_linearMmdSqEstimator hm hn hi hz hlaw hP hQ
  dsimp only at h ⊢
  rw [h]
  simp only [linearMmdVarianceCandidate, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Three independent fair signs compared with four constant ones.
For the linear kernel, the actual variance is larger than the expression on p. 9.
The product measure fixes all seven joint observations explicitly. -/
theorem linearMmdSqEstimator_sign_dirac :
    let P := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)
    let Q := Measure.dirac (1 : ℝ)
    let R := sampleGroup (m := 3) (n := 4) P Q
    let Z := fun i (z : TwoSampleIndex 3 4 → ℝ) => z i
    Var[linearMmdSqEstimator Z; Measure.pi R] = 5 / 3 ∧
      linearMmdVarianceCandidate 3 4 P Q = 11 / 9 ∧
      linearMmdVarianceCandidate 3 4 P Q <
        Var[linearMmdSqEstimator Z; Measure.pi R] := by
  intro P Q R Z
  have hp : IsProbabilityMeasure P := by
    constructor
    simp [P, Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]
  have hq : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hr (i) : IsProbabilityMeasure (R i) := by
    cases i
    · exact hp
    · exact hq
  have hi : iIndepFun Z (Measure.pi R) :=
    iIndepFun_pi (X := fun _ => id) (μ := R) fun _ => aemeasurable_id
  have hz (i) : Measurable (Z i) := measurable_pi_apply i
  have hlaw (i) : (Measure.pi R).map (Z i) = sampleGroup P Q i :=
    (measurePreserving_eval R i).map_eq
  have hint (f : ℝ → ℝ) (x : ℝ) : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x) :=
    (integrable_dirac (enorm_lt_top)).smul_measure (by norm_num)
  have hP : Integrable (fun x => x ^ 2) P := (hint _ _).add_measure (hint _ _)
  have hQ : Integrable (fun x => x ^ 2) Q := integrable_dirac enorm_lt_top
  have hpint (f : ℝ → ℝ) : (∫ x, f x ∂P) = (f (-1) + f 1) / 2 := by
    unfold P
    rw [integral_add_measure (hint f _) (hint f _), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
    ring
  have hv := variance_linearMmdSqEstimator (by decide) (by decide) hi hz hlaw hP hQ
  have hmean : (∫ x, x ∂P) = 0 := by rw [hpint]; norm_num
  have hvar : Var[id; P] = 1 := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq, hmean]
    rw [hpint]
    norm_num
  have hvq : Var[id; Q] = 0 := by
    rw [variance_eq_integral aemeasurable_id]
    simp [Q]
  dsimp only at hv
  rw [hv]
  norm_num [linearMmdVarianceCandidate, hvar, hvq, hmean, Q]

end StatLean.NonparametricStatistics
