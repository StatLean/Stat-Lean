import StatLean.ExperimentalDesign.ForMathlib.PMFSupport

/-!
# Clipping under extended squared loss

This auxiliary calculation supports the survey decision problem in
`MeanComparison`. It uses the projection onto the unit interval.

## Strict improvement on replacing a real report by its clipped mean

The original law can have infinite first or second moment. The additional
penalty is bounded and vanishes precisely for a point report in the unit
interval. Both a scalar survey mean and a coordinate of a randomized
multinomial decision can use this result.
-/

open MeasureTheory

noncomputable section

namespace StatLean.ClippedSquare

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The clipped conditional mean of one reported scalar. -/
def center (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, min 1 (max 0 (f x)) ∂μ

private def residual (a x : ℝ) : ℝ := min 1 ((x - a) ^ 2 / 2)

/-- A nonnegative bounded cost detecting spread or actions outside the box. -/
def gap (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, residual (center μ f) (f x) ∂μ

private lemma residual_nonneg (a x : ℝ) : 0 ≤ residual a x :=
  le_min zero_le_one (by positivity)

private lemma residual_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℝ) {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun x => residual a (f x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold residual
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (residual_nonneg _ _)]
    exact min_le_left _ _

/-- Nonnegativity uses no integrability of raw reports. -/
lemma gap_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ gap μ f :=
  integral_nonneg fun _ => residual_nonneg _ _

/-- Zero residual makes the original, unclipped report constant almost surely. -/
lemma ae_center (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (h : gap μ f = 0) :
    ∀ᵐ x ∂μ, f x = center μ f := by
  have he := (integral_eq_zero_iff_of_nonneg
    (fun x => residual_nonneg (center μ f) (f x)) (residual_integrable μ _ hf)).mp h
  filter_upwards [he] with x hx
  by_contra hn
  have hp : 0 < (f x - center μ f) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  exact (lt_min zero_lt_one (half_pos hp)).ne' hx

private lemma tangent {z r : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (a : ℝ) :
    (a - z) ^ 2 + 2 * (a - z) * (min 1 (max 0 r) - a) +
      residual a r ≤ (r - z) ^ 2 := by
  let u := min 1 (max 0 r)
  have e : (r - u) * (u - z) ≥ 0 := by
    dsimp only [u]
    rcases le_total r 0 with h | h
    · rw [max_eq_left h, min_eq_right zero_le_one]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hz)
    rw [max_eq_right h]
    rcases le_total r 1 with h' | h'
    · simp [min_eq_right h']
    · rw [min_eq_left h']
      exact mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hz')
  have g : residual a r ≤ (r - a) ^ 2 / 2 := min_le_right _ _
  change (a - z) ^ 2 + 2 * (a - z) * (u - a) + residual a r ≤ _
  linarith only [sq_nonneg (r - 2 * u + a), e, g]

/-- A quantitative lower bound with extended expected loss and a bounded,
parameter-independent penalty. The bound applies at both endpoints. -/
lemma le_loss (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ENNReal.ofReal ((center μ f - z) ^ 2 + gap μ f) ≤
      ∫⁻ x, ENNReal.ofReal ((f x - z) ^ 2) ∂μ := by
  let a := center μ f
  let u := fun x => min 1 (max 0 (f x))
  let g := fun x => (a - z) ^ 2 + 2 * (a - z) * (u x - a) + residual a (f x)
  have hu : Integrable u μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold u
      fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _
  have hc : Integrable (fun x => u x - a) μ := hu.sub (integrable_const a)
  have ht : Integrable (fun x => (a - z) ^ 2 + 2 * (a - z) * (u x - a)) μ :=
    (integrable_const _).add (hc.const_mul _)
  have hq := residual_integrable μ a hf
  have hg : Integrable g μ := ht.add hq
  have eval_g : (∫ x, g x ∂μ) = (center μ f - z) ^ 2 + gap μ f := by
    unfold g
    rw [integral_add ht hq, integral_add (integrable_const _) (hc.const_mul _),
      integral_const_mul, integral_sub hu (integrable_const _), integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
    change (a - z) ^ 2 + 2 * (a - z) * (a - a) + gap μ f = _
    rw [sub_self, mul_zero, add_zero]
  rw [← eval_g]
  refine le_trans (ENNReal.ofReal_le_ofReal
    (integral_mono hg hg.pos_part (fun x => le_max_left _ _))) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg.pos_part
    (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
    (max_le (tangent hz hz' _) (sq_nonneg _))

end StatLean.ClippedSquare

end
