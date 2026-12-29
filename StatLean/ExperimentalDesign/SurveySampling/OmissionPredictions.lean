import StatLean.ExperimentalDesign.SurveySampling.MeanDesign

/-!
# Conditional prediction when one of two units is missed

We isolate the two-coordinate problem arising in the one-omission
case of `MeanDesign`. All losses below are on the prediction scale.

## All optimal reports in a two-omission experiment

Only two omissions have positive probabilities p and q. Hold all common
observations fixed. When x is missing, predict x by 1/2 + a(y) with variance
v(y), and when y is missing, predict y by 1/2 + b(x) with variance w(x).
The squared error of the population mean is the prediction error divided by
the square of the population size. The weights need not sum to one here.

The theorem is about conditional means and variances. It does not require
unbiasedness, continuity in the observations, or a range restriction on the
prediction. The zero variance specialization covers deterministic reports.
-/

namespace StatLean.ExperimentalDesign.TwoOmissions

noncomputable section

/-- Prediction loss including the conditional variance of the report. -/
def loss (a v : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2 + a y - x) ^ 2 + v y

/-- All available pairs of responses satisfy the risk bound. -/
def Optimal (p q : ℝ) (a v b w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    p * loss a v x y + q * loss b w y x ≤ (p + q) / 4

/-- Exactly the tradeoff between squared shift, variance, and absolute shift
allowed when predicting the first missing response from the second one. -/
def LocalBound (p q : ℝ) (a v : ℝ → ℝ) : Prop :=
  ∀ y ∈ Set.Icc (0 : ℝ) 1, p * (a y ^ 2 + v y + |a y|) ≤ q * (y * (1 - y))

variable {p q : ℝ} {a v b w : ℝ → ℝ}

private lemma optimal_symm (h : Optimal p q a v b w) : Optimal q p b w a v := by
  intro x hx y hy
  rw [add_comm (q * loss b w x y), add_comm q p]
  exact h y hy x hx

private lemma zero_pair {z r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (h : p * (z ^ 2 + r) ≤ 0) : z = 0 ∧ r = 0 := by
  have he : z ^ 2 + r ≤ 0 := nonpos_of_mul_nonpos_right h hp
  have hz : z ^ 2 = 0 := by linarith only [he, hr, sq_nonneg z]
  exact ⟨sq_eq_zero_iff.mp hz, by linarith only [he, hr, hz]⟩

private lemma endpoints (hp : 0 < p) (hq : 0 < q)
    (hv : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v y)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x)
    (h : Optimal p q a v b w) : (b 0 = 0 ∧ w 0 = 0) ∧ (b 1 = 0 ∧ w 1 = 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have s : p * (a 0 ^ 2 + v 0) + p * (a 1 ^ 2 + v 1) +
      q * (b 0 ^ 2 + w 0) + q * (b 1 ^ 2 + w 1) ≤ 0 := by
    have h00 := h 0 h0 0 h0
    have h01 := h 0 h0 1 h1
    have h10 := h 1 h1 0 h0
    have h11 := h 1 h1 1 h1
    unfold loss at h00 h01 h10 h11
    linear_combination (1 / 2) * (h00 + h01 + h10 + h11)
  have a0 := mul_nonneg hp.le (add_nonneg (sq_nonneg (a 0)) (hv 0 h0))
  have a1 := mul_nonneg hp.le (add_nonneg (sq_nonneg (a 1)) (hv 1 h1))
  have b0 := mul_nonneg hq.le (add_nonneg (sq_nonneg (b 0)) (hw 0 h0))
  have b1 := mul_nonneg hq.le (add_nonneg (sq_nonneg (b 1)) (hw 1 h1))
  exact ⟨zero_pair hq (hw 0 h0) (by linarith only [s, a0, a1, b1]),
    zero_pair hq (hw 1 h1) (by linarith only [s, a0, a1, b0])⟩

private lemma local_of_optimal (hp : 0 < p) (hq : 0 < q)
    (hv : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v y)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x)
    (h : Optimal p q a v b w) : LocalBound p q a v := by
  obtain ⟨⟨b0, w0⟩, ⟨b1, w1⟩⟩ := endpoints hp hq hv hw h
  intro y hy
  rcases le_total 0 (a y) with ha | ha
  · have hh := h 0 (by simp) y hy
    rw [abs_of_nonneg ha]
    simp only [loss, b0, w0] at hh
    linear_combination hh
  have hh := h 1 (by simp) y hy
  rw [abs_of_nonpos ha]
  simp only [loss, b1, w1] at hh
  linear_combination hh

private lemma allocate (hp : 0 < p) (h : LocalBound p q a v)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    p * loss a v x y ≤ p / 4 - p * (x * (1 - x)) + q * (y * (1 - y)) := by
  have hx' : |1 - 2 * x| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1, hx.2])
  have e : (1 - 2 * x) * a y ≤ |a y| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx'
  have r := mul_le_mul_of_nonneg_left e hp.le
  unfold loss
  linear_combination h y hy + r

/-- The two report functions may be chosen independently subject only to their
respective local restrictions. The common observations may index both choices. -/
theorem optimal_iff_local (hp : 0 < p) (hq : 0 < q)
    (hv : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v y)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x) :
    Optimal p q a v b w ↔ LocalBound p q a v ∧ LocalBound q p b w := by
  constructor
  · intro h
    exact ⟨local_of_optimal hp hq hv hw h, local_of_optimal hq hp hw hv (optimal_symm h)⟩
  rintro ⟨ha, hb⟩ x hx y hy
  linear_combination allocate hp ha hx hy + allocate hq hb hy hx

/-- A deterministic choice and independent random noise are measured on the
same scale. This equivalent pointwise bound uses no absolute value. -/
theorem localBound_iff_endpoints (hp : 0 < p) :
    LocalBound p q a v ↔ ∀ y ∈ Set.Icc (0 : ℝ) 1,
      p * loss a v 0 y ≤ p / 4 + q * (y * (1 - y)) ∧
      p * loss a v 1 y ≤ p / 4 + q * (y * (1 - y)) := by
  constructor
  · intro h y hy
    constructor
    · simpa using allocate hp h (x := 0) (by simp) hy
    simpa using allocate hp h (x := 1) (by simp) hy
  intro h y hy
  obtain ⟨h0, h1⟩ := h y hy
  unfold loss at h0 h1
  rcases le_total 0 (a y) with ha | ha
  · rw [abs_of_nonneg ha]
    linear_combination h0
  rw [abs_of_nonpos ha]
  linear_combination h1

end

end StatLean.ExperimentalDesign.TwoOmissions
