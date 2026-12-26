import StatLean.ComputationalStatistics.Resampling.MultinomialMoments
import StatLean.Bayesian.ForMathlib.DirichletDist
import StatLean.Minimaxity.Defs

/-!
# Exact minimax estimation of multinomial probabilities under weighted squared loss

For independent categorical draws we minimize the worst expected weighted squared error.
The weights are strictly positive. True probabilities may vanish.

* `multinomial_minimax` gives a probability-valued rule and the exact value among all
  deterministic rules. `minimaxRisk_multinomial` gives the same value for Markov kernels.
* `multinomial_minimax_iff` and `exists_ne_multinomialShrink_minimax` distinguish a tie
  at the threshold from a strictly smaller weight. Only the latter destroys uniqueness
  among deterministic rules.
* `integral_multinomialRisk` decomposes the Dirichlet average into a lower bound and a
  sum of squared deviations over ordered samples. Approximating boundary centers from
  the interior also gives `eq_multinomialShrink_of_risk_le`, a pointwise admissibility
  result for every center.

Dykstra (1990), Theorem 2.1 and §3, example (1), p. 177, gives the weighted multinomial
problem and the solution when its coordinates are nonnegative. Here a scalar threshold
and truncation also cover negative coordinates of the unconstrained solution.
For the equal-weight rule see Kairouz, Bonawitz and Ramage (2016), supplement, Appendix E,
equations (25)–(26).
-/

open MeasureTheory ProbabilityTheory Finset
open StatLean.Bayesian StatLean.ComputationalStatistics
open scoped ENNReal

namespace StatLean.Minimaxity

variable {k m n : ℕ}

/-- Weighted squared error of a reported vector `d` at a probability vector `q`. -/
noncomputable def weightedSqLoss (w d q : Fin m → ℝ) : ℝ :=
  ∑ i, w i * (d i - q i) ^ 2

/-- Risk of a decision on an ordered sample of independent categorical draws. -/
noncomputable def multinomialRisk (w q : Fin m → ℝ)
    (d : (Fin n → Fin m) → Fin m → ℝ) : ℝ :=
  ∫ x, weightedSqLoss w (d x) q ∂(Measure.pi fun _ : Fin n => categorical q)

/-- Add a total pseudocount of `√n`, allocated according to the center `p`. -/
noncomputable def multinomialShrink (p : Fin m → ℝ) (x : Fin n → Fin m) (i : Fin m) : ℝ :=
  (categoricalCounts x i + Real.sqrt n * p i) / (n + Real.sqrt n)

/-- Thresholded center for the weighted problem. Choose `t` to make its coordinates sum to one. -/
noncomputable def multinomialCenter (w : Fin m → ℝ) (t : ℝ) (i : Fin m) : ℝ :=
  max 0 ((w i - t) / (2 * w i))

/-- Weighted sum of single-draw indicator variances, scaled by `(1 + √n)⁻²`. -/
noncomputable def multinomialBound (w p : Fin m → ℝ) (n : ℕ) : ℝ :=
  (∑ i, w i * (p i * (1 - p i))) / (1 + Real.sqrt n) ^ 2

/-! ### Integrating likelihoods on the open simplex -/

section Moments

variable {α β : Fin (k + 1) → ℝ} {L : (Fin k → ℝ) → ℝ}

/-- The last coordinate is the residual probability. -/
private lemma corner_prob {θ : Fin k → ℝ} (h : θ ∈ simplexCorner k) :
    (∀ i, 0 < simplexExtend θ i) ∧ ∑ i, simplexExtend θ i = 1 := by
  constructor
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [simplexExtend, Fin.snoc_last]
      exact sub_pos.mpr h.2
    · intro j
      simpa only [simplexExtend, Fin.snoc_castSucc] using h.1 j
  · simp [Fin.sum_univ_castSucc, simplexExtend]

/-- The prior is carried by the open corner. -/
private lemma corner_ae (α : Fin (k + 1) → ℝ) :
    ∀ᵐ θ ∂dirichletMeasure α, θ ∈ simplexCorner k := by
  apply Measure.ae_smul_measure
  rw [ae_withDensity_iff (measurable_dirichletWeight α)]
  exact Filter.Eventually.of_forall fun θ h => by
    by_contra hc
    exact h (by simp [dirichletWeight, hc])

/-- The weight takes finite values even when the density is unbounded. -/
private lemma weight_finite (α : Fin (k + 1) → ℝ) :
    ∀ᵐ θ ∂volume, dirichletWeight α θ < ∞ := by
  apply Filter.Eventually.of_forall
  intro θ
  unfold dirichletWeight
  split <;> simp

/-- A likelihood that changes one Dirichlet weight into another integrates to a ratio. -/
private lemma tilt_integral (ha : ∀ i, 0 < α i) (hb : ∀ i, 0 < β i)
    (h : ∀ θ, (dirichletWeight α θ).toReal * L θ = (dirichletWeight β θ).toReal) :
    Integrable L (dirichletMeasure α) ∧
      (∫ θ, L θ ∂dirichletMeasure α) = (dirichletZ β).toReal / (dirichletZ α).toReal := by
  have he : (fun θ => (dirichletWeight α θ).toReal • L θ) =
      fun θ => (dirichletWeight β θ).toReal := funext h
  unfold dirichletMeasure
  constructor
  · apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (dirichletZ_pos ha).ne')
    rw [integrable_withDensity_iff_integrable_smul' (measurable_dirichletWeight α)
      (weight_finite α), he]
    exact integrable_toReal_of_lintegral_ne_top (measurable_dirichletWeight β).aemeasurable
      (dirichletZ_lt_top hb).ne
  · rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
      (measurable_dirichletWeight α) (weight_finite α), he,
      integral_toReal (measurable_dirichletWeight β).aemeasurable (weight_finite β),
      ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
    rfl

/-- The normalizing constant is strictly positive as a real number. -/
private lemma z_pos (ha : ∀ i, 0 < α i) : 0 < (dirichletZ α).toReal :=
  ENNReal.toReal_pos (dirichletZ_pos ha).ne' (dirichletZ_lt_top ha).ne

/-- Write the normalizer as a ratio of positive real Gamma functions. -/
private lemma z_real (ha : ∀ i, 0 < α i) :
    (dirichletZ α).toReal = (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  rw [dirichletZ_eq_prod_Gamma_div ha, ENNReal.toReal_ofReal]
  exact (div_pos (prod_pos fun i _ => Real.Gamma_pos_of_pos (ha i))
    (Real.Gamma_pos_of_pos (sum_pos (fun i _ => ha i) univ_nonempty))).le

/-- Increasing a single concentration computes the corresponding first moment. -/
private lemma tilt_first (ha : ∀ i, 0 < α i) (hb : ∀ i, 0 < β i)
    (h : ∀ θ, (dirichletWeight α θ).toReal * L θ = (dirichletWeight β θ).toReal)
    (j : Fin (k + 1)) :
    Integrable (fun θ => L θ * simplexExtend θ j) (dirichletMeasure α) ∧
      (∫ θ, L θ * simplexExtend θ j ∂dirichletMeasure α) =
        (dirichletZ β).toReal / (dirichletZ α).toReal * (β j / ∑ i, β i) := by
  let b := fun i => β i + if j = i then 1 else 0
  have hb' (i) : 0 < b i := by
    unfold b
    split <;> linarith [hb i]
  have hw (θ) : (dirichletWeight α θ).toReal * (L θ * simplexExtend θ j) =
      (dirichletWeight b θ).toReal := by
    rw [← mul_assoc, h]
    by_cases hc : θ ∈ simplexCorner k
    · have hp := (corner_prob hc).1
      have hn (u : Fin (k + 1) → ℝ) : 0 ≤ ∏ i, simplexExtend θ i ^ (u i - 1) :=
        prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hp i) _).le
      rw [dirichletWeight, ite_eq_left hc, ENNReal.toReal_ofReal (hn β),
        dirichletWeight, ite_eq_left hc, ENNReal.toReal_ofReal (hn b)]
      have e (i) : simplexExtend θ i ^ (b i - 1) =
          simplexExtend θ i ^ (β i - 1) * (if j = i then simplexExtend θ i else 1) := by
        by_cases he : j = i
        · rw [show b i - 1 = β i - 1 + 1 by simp [b, he], Real.rpow_add (hp i)]
          simp [he]
        · simp [b, he]
      simp_rw [e]
      rw [prod_mul_distrib, prod_ite_eq, ite_eq_left (mem_univ _)]
    · simp [dirichletWeight, hc]
  obtain ⟨hi, hm⟩ := tilt_integral ha hb' (L := fun θ => L θ * simplexExtend θ j) hw
  refine ⟨hi, hm.trans ?_⟩
  have hg (i) : Real.Gamma (b i) =
      Real.Gamma (β i) * (if j = i then β i else 1) := by
    by_cases he : j = i
    · simp [b, he, Real.Gamma_add_one (hb i).ne', mul_comm]
    · simp [b, he]
  have hs : ∑ i, b i = (∑ i, β i) + 1 := by simp [b, sum_add_distrib]
  rw [z_real hb', z_real hb, hs, Real.Gamma_add_one
    (sum_pos (fun i _ => hb i) univ_nonempty).ne']
  simp_rw [hg]
  rw [prod_mul_distrib, prod_ite_eq, ite_eq_left (mem_univ _)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A particular ordered sample has no multinomial coefficient in its likelihood. -/
private noncomputable def likelihood (x : Fin n → Fin m) (q : Fin m → ℝ) : ℝ :=
  ∏ i, q i ^ categoricalCounts x i

/-- Product-measure mass of an ordered sample, grouped by the observed labels. -/
private lemma sample_mass {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (x : Fin n → Fin m) :
    (Measure.pi fun _ : Fin n => categorical q).real {x} = likelihood x q := by
  have := isProbabilityMeasure_categorical hq hs
  rw [measureReal_def, ← Set.univ_pi_singleton x, Measure.pi_pi, ENNReal.toReal_prod]
  have hm (i : Fin m) : (categorical q {i}).toReal = q i := by
    simp [categorical, Pi.single_apply, mul_ite, ENNReal.toReal_ofReal (hq i)]
  simp_rw [hm]
  rw [← prod_fiberwise_of_maps_to (g := x) (t := univ) (fun j _ => mem_univ (x j))
    (fun j => q (x j))]
  refine prod_congr rfl fun i _ => ?_
  have h : ∀ j ∈ univ.filter (fun j => x j = i), q (x j) = q i :=
    fun j hj => congrArg q (mem_filter.mp hj).2
  rw [prod_congr rfl h, prod_const]
  rfl

/-- Multiplication by the sample likelihood adds the counts to the concentration vector. -/
private lemma weight_sample (α : Fin (k + 1) → ℝ) (x : Fin n → Fin (k + 1))
    (θ : Fin k → ℝ) :
    (dirichletWeight α θ).toReal * likelihood x (simplexExtend θ) =
      (dirichletWeight (fun i => α i + categoricalCounts x i) θ).toReal := by
  by_cases hc : θ ∈ simplexCorner k
  · have hp := (corner_prob hc).1
    have h0 (u : Fin (k + 1) → ℝ) : 0 ≤ ∏ i, simplexExtend θ i ^ (u i - 1) :=
      prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hp i) _).le
    rw [dirichletWeight, ite_eq_left hc, ENNReal.toReal_ofReal (h0 α),
      dirichletWeight, ite_eq_left hc, ENNReal.toReal_ofReal (h0 _), likelihood,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (hp i)]
    congr 1
    ring
  · simp [dirichletWeight, hc]

/-- Dirichlet expectation of the likelihood times an affine function of one coordinate. -/
private lemma tilt_affine (ha : ∀ i, 0 < α i) (hb : ∀ i, 0 < β i)
    (h : ∀ θ, (dirichletWeight α θ).toReal * L θ = (dirichletWeight β θ).toReal)
    (j : Fin (k + 1)) (u v : ℝ) :
    Integrable (fun θ => L θ * (u + v * simplexExtend θ j)) (dirichletMeasure α) ∧
      (∫ θ, L θ * (u + v * simplexExtend θ j) ∂dirichletMeasure α) =
        (dirichletZ β).toReal / (dirichletZ α).toReal * (u + v * (β j / ∑ i, β i)) := by
  obtain ⟨hi, hm⟩ := tilt_integral ha hb h
  obtain ⟨hi', hm'⟩ := tilt_first ha hb h j
  have he (θ) : L θ * (u + v * simplexExtend θ j) =
      u * L θ + v * (L θ * simplexExtend θ j) := by ring
  simp_rw [he]
  refine ⟨(hi.const_mul u).add (hi'.const_mul v), ?_⟩
  rw [integral_add (hi.const_mul u) (hi'.const_mul v),
    integral_const_mul, integral_const_mul, hm, hm']
  ring

end Moments

/-! ### Risk as an affine function of the true probabilities -/

section Risk

variable {p q w : Fin m → ℝ}

/-- Squaring the centered count error cancels its mean cross term. -/
private lemma shrink_coordinate (hn : 0 < n) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (p : Fin m → ℝ) (j : Fin m) :
    (∫ x, (multinomialShrink p x j - q j) ^ 2
      ∂(Measure.pi fun _ : Fin n => categorical q)) =
      (p j ^ 2 + (1 - 2 * p j) * q j) / (1 + Real.sqrt n) ^ 2 := by
  have := isProbabilityMeasure_categorical hq hs
  let P := Measure.pi fun _ : Fin n => categorical q
  let X := fun x : Fin n → Fin m => (categoricalCounts x j : ℝ)
  have hi : Integrable X P := Integrable.of_finite
  have hm : ∫ x, X x ∂P = n * q j := integral_categoricalCount hq hs j
  have hv : variance X P = n * q j * (1 - q j) := variance_categoricalCount hq hs j
  rw [variance_eq_integral hi.aemeasurable, hm] at hv
  let b := Real.sqrt n * (p j - q j)
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (n : ℝ) + Real.sqrt n ≠ 0 := by positivity
  have he (x : Fin n → Fin m) : (multinomialShrink p x j - q j) ^ 2 =
      ((X x - n * q j) ^ 2 + (2 * b * X x + (b ^ 2 - 2 * b * (n * q j)))) /
        (n + Real.sqrt n) ^ 2 := by
    unfold multinomialShrink
    change ((X x + Real.sqrt n * p j) / (n + Real.sqrt n) - q j) ^ 2 = _
    rw [div_sub' hd, div_pow]
    unfold b
    ring
  have hd2 : ((n : ℝ) + Real.sqrt n) ^ 2 = n * (1 + Real.sqrt n) ^ 2 := by
    rw [show (n : ℝ) + Real.sqrt n = Real.sqrt n * (1 + Real.sqrt n) by
      rw [mul_add, mul_one, ← sq, Real.sq_sqrt hpos.le, add_comm],
      mul_pow, Real.sq_sqrt hpos.le]
  simp_rw [he]
  rw [integral_div, integral_add Integrable.of_finite Integrable.of_finite, hv,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hm,
    integral_const, probReal_univ, one_smul, hd2, show b ^ 2 = n * (p j - q j) ^ 2 by
      unfold b; rw [mul_pow, Real.sq_sqrt hpos.le]]
  field_simp
  ring

/-- The choice of total pseudocount cancels the quadratic dependence on `q`. -/
private lemma shrink_risk (hn : 0 < n) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (w p : Fin m → ℝ) :
    multinomialRisk w q (multinomialShrink (n := n) p) =
      (∑ i, w i * (p i ^ 2 + (1 - 2 * p i) * q i)) / (1 + Real.sqrt n) ^ 2 := by
  have := isProbabilityMeasure_categorical hq hs
  unfold multinomialRisk weightedSqLoss
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, shrink_coordinate hn hq hs, mul_div_assoc]

end Risk

/-! ### A Bayes risk identity for arbitrary decisions on the ordered data -/

section Bayes

variable {w p : Fin (k + 1) → ℝ}

/-- Integrate a finite family termwise, keeping the integrability assertion. -/
private lemma integrate_sum {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ι → Ω → ℝ} {r : ι → ℝ}
    (h : ∀ i, Integrable (f i) μ ∧ (∫ y, f i y ∂μ) = r i) :
    Integrable (fun y => ∑ i, f i y) μ ∧ (∫ y, ∑ i, f i y ∂μ) = ∑ i, r i := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact sum_congr rfl fun i _ => (h i).2

/-- The prior expectation of the affine risk is its value at the center. -/
private lemma average_shrink (hn : 0 < n) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (w : Fin (k + 1) → ℝ) :
    let μ := dirichletMeasure (fun i => Real.sqrt n * p i)
    let f := fun θ => multinomialRisk w (simplexExtend θ) (multinomialShrink (n := n) p)
    Integrable f μ ∧ (∫ θ, f θ ∂μ) = multinomialBound w p n := by
  let α := fun i => Real.sqrt n * p i
  let μ := dirichletMeasure α
  have hr : 0 < Real.sqrt n := by positivity
  have ha (i) : 0 < α i := mul_pos hr (hp i)
  let g := fun i (θ : Fin k → ℝ) => w i * (p i ^ 2 + (1 - 2 * p i) * simplexExtend θ i)
  have hi (i) : Integrable (g i) μ ∧ (∫ θ, g i θ ∂μ) = w i * (p i * (1 - p i)) := by
    have hsum : ∑ j, α j = Real.sqrt n := by simp [α, ← mul_sum, hs]
    have hratio : α i / ∑ j, α j = p i := by
      rw [hsum]
      exact mul_div_cancel_left₀ _ hr.ne'
    have hh := tilt_affine (L := fun _ => 1) ha ha (fun θ => mul_one _) i
      (p i ^ 2) (1 - 2 * p i)
    simp only [one_mul, div_self (z_pos ha).ne', hratio] at hh
    refine ⟨hh.1.const_mul _, ?_⟩
    unfold g μ
    rw [integral_const_mul, hh.2]
    ring
  obtain ⟨hint, hmean⟩ := integrate_sum hi
  let f := fun θ => multinomialRisk w (simplexExtend θ) (multinomialShrink (n := n) p)
  have he : f =ᵐ[μ] fun θ => (∑ i, g i θ) / (1 + Real.sqrt n) ^ 2 := by
    filter_upwards [corner_ae α] with θ hθ
    obtain ⟨hq, h1⟩ := corner_prob hθ
    exact shrink_risk hn (fun i => (hq i).le) h1 w p
  refine ⟨(hint.div_const _).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_div, hmean]
  rfl

/-- Predictive probability of one ordered sample for concentrations `√n · p`. -/
noncomputable def multinomialPredictive (p : Fin (k + 1) → ℝ) (x : Fin n → Fin (k + 1)) : ℝ :=
  (dirichletZ (fun i => Real.sqrt n * p i + categoricalCounts x i)).toReal /
    (dirichletZ (fun i => Real.sqrt n * p i)).toReal

/-- All data strings have positive prior predictive mass for a positive center. -/
private lemma predictive_pos (hn : 0 < n) (hp : ∀ i, 0 < p i) (x : Fin n → Fin (k + 1)) :
    0 < multinomialPredictive p x := by
  have ha (i) := mul_pos (show 0 < Real.sqrt n by positivity) (hp i)
  exact div_pos (z_pos fun i => add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)) (z_pos ha)

/-- The difference of two squared losses is affine in each target coordinate. -/
private lemma sample_gap (hn : 0 < n) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (w d : Fin (k + 1) → ℝ) (x : Fin n → Fin (k + 1)) :
    let μ := dirichletMeasure (fun i => Real.sqrt n * p i)
    let f := fun θ => likelihood x (simplexExtend θ) *
      (weightedSqLoss w d (simplexExtend θ) -
        weightedSqLoss w (multinomialShrink p x) (simplexExtend θ))
    Integrable f μ ∧ (∫ θ, f θ ∂μ) =
      multinomialPredictive p x * weightedSqLoss w d (multinomialShrink p x) := by
  let α := fun i => Real.sqrt n * p i
  let β := fun i => α i + categoricalCounts x i
  let a := multinomialShrink p x
  have ha (i) : 0 < α i := mul_pos (by positivity) (hp i)
  have hb (i) : 0 < β i := add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  have hsum : ∑ i, β i = n + Real.sqrt n := by
    simp only [β, α, sum_add_distrib, ← mul_sum, hs, mul_one, ← Nat.cast_sum,
      sum_categoricalCounts, add_comm]
  have hratio (i) : β i / ∑ j, β j = a i := by
    rw [hsum]
    simp only [a, multinomialShrink, β, α, add_comm]
  dsimp only [weightedSqLoss]
  simp_rw [← sum_sub_distrib, mul_sum]
  apply integrate_sum
  intro i
  have e (y : ℝ) : w i * (d i - y) ^ 2 - w i * (multinomialShrink p x i - y) ^ 2 =
      w i * (d i ^ 2 - a i ^ 2) + (2 * w i * (a i - d i)) * y := by unfold a; ring
  have h := tilt_affine (L := fun θ => likelihood x (simplexExtend θ)) ha hb
    (weight_sample α x) i (w i * (d i ^ 2 - a i ^ 2)) (2 * w i * (a i - d i))
  rw [hratio] at h
  simp_rw [e]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  congr 1
  unfold a
  ring

/-- The Dirichlet average of any rule's risk equals a fixed term plus the predictive
mean squared distance from the shrinkage rule. The decision may use the sample order. -/
theorem integral_multinomialRisk (w : Fin (k + 1) → ℝ)
    (d : (Fin n → Fin (k + 1)) → Fin (k + 1) → ℝ)
    -- USER-INPUT: positive sample size.
    (hn : 0 < n)
    -- USER-INPUT: positive Dirichlet center.
    (hp : ∀ i, 0 < p i)
    -- USER-INPUT: the center has unit mass.
    (hs : ∑ i, p i = 1) :
    Integrable
      (fun θ => multinomialRisk w (simplexExtend θ) d)
        (dirichletMeasure (fun i => Real.sqrt n * p i)) ∧
      (∫ θ, multinomialRisk w (simplexExtend θ) d
      ∂dirichletMeasure (fun i => Real.sqrt n * p i)) =
      multinomialBound w p n +
        ∑ x, multinomialPredictive p x *
          weightedSqLoss w (d x) (multinomialShrink p x) := by
  let α := fun i => Real.sqrt n * p i
  let μ := dirichletMeasure α
  let g := fun θ => multinomialRisk w (simplexExtend θ) (multinomialShrink (n := n) p)
  let f := fun x (θ : Fin k → ℝ) => likelihood x (simplexExtend θ) *
    (weightedSqLoss w (d x) (simplexExtend θ) -
      weightedSqLoss w (multinomialShrink p x) (simplexExtend θ))
  have he : (fun θ => multinomialRisk w (simplexExtend θ) d) =ᵐ[μ]
      fun θ => g θ + ∑ x, f x θ := by
    filter_upwards [corner_ae α] with θ hθ
    obtain ⟨hq, h1⟩ := corner_prob hθ
    have h0 := fun i => (hq i).le
    have := isProbabilityMeasure_categorical h0 h1
    unfold g f multinomialRisk
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp only [sample_mass h0 h1, smul_eq_mul, mul_sub, sum_sub_distrib]
    ring
  obtain ⟨hg, hg'⟩ := average_shrink hn hp hs w
  obtain ⟨hf, hf'⟩ := integrate_sum (f := f) (fun x => sample_gap hn hp hs w (d x) x)
  refine ⟨(hg.add hf).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hg hf, hg', hf']

end Bayes

/-! ### Lower bound on the closed simplex -/

section Lower

variable {p w : Fin (k + 1) → ℝ} {b : ℝ} {d : (Fin n → Fin (k + 1)) → Fin (k + 1) → ℝ}

/-- The predictive penalty for a single data string cannot be negative. -/
private lemma gap_nonneg (hn : 0 < n) (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 < p i)
    (d : (Fin n → Fin (k + 1)) → Fin (k + 1) → ℝ) (x : Fin n → Fin (k + 1)) :
    0 ≤ multinomialPredictive p x * weightedSqLoss w (d x) (multinomialShrink p x) :=
  mul_nonneg (predictive_pos hn hp x).le
    (sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _))

/-- An upper bound just on the interior bounds the Bayes average including its penalty. -/
private lemma bound_add_gap_le (hn : 0 < n) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hd : ∀ q, (∀ i, 0 < q i) → ∑ i, q i = 1 → multinomialRisk w q d ≤ b) :
    multinomialBound w p n +
      ∑ x, multinomialPredictive p x * weightedSqLoss w (d x) (multinomialShrink p x) ≤ b := by
  let α := fun i => Real.sqrt n * p i
  have ha (i) : 0 < α i := mul_pos (by positivity) (hp i)
  have := isProbabilityMeasure_dirichletMeasure ha
  obtain ⟨hi, hm⟩ := integral_multinomialRisk w d hn hp hs
  rw [← hm]
  calc
    _ ≤ ∫ _θ, b ∂dirichletMeasure α := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [corner_ae α] with θ hθ
      exact hd _ (corner_prob hθ).1 (corner_prob hθ).2
    _ = b := by simp

/-- Approach a possibly singular center by strictly positive probability vectors. -/
private lemma interior_approx (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ r : ℝ → Fin (k + 1) → ℝ, r 0 = p ∧ ContinuousAt r 0 ∧
      ∀ t, 0 < t → (∀ i, 0 < r t i) ∧ ∑ i, r t i = 1 := by
  let r := fun (t : ℝ) (i : Fin (k + 1)) => (p i + t) / (1 + (k + 1 : ℕ) * t)
  refine ⟨r, by ext i; simp [r], ?_, ?_⟩
  · unfold r
    fun_prop (disch := norm_num)
  · intro t ht
    refine ⟨fun i => div_pos (add_pos_of_nonneg_of_pos (hp i) ht) (by positivity), ?_⟩
    unfold r
    rw [← sum_div, sum_add_distrib, hs, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_self (by positivity)]

/-- Every uniform risk bound, even on the open simplex, dominates the scaled weighted
variance at each point of the closed simplex. Approximation avoids zero concentrations. -/
theorem multinomialBound_le_of_risk_le
    -- USER-INPUT: positive sample size.
    (hn : 0 < n)
    -- USER-INPUT: positive loss weights.
    (hw : ∀ i, 0 < w i)
    -- USER-INPUT: nonnegative center, possibly on a face.
    (hp : ∀ i, 0 ≤ p i)
    -- USER-INPUT: unit mass.
    (hs : ∑ i, p i = 1)
    -- USER-INPUT: uniform bound on the open simplex.
    (hd : ∀ q, (∀ i, 0 < q i) → ∑ i, q i = 1 →
      multinomialRisk w q d ≤ b) :
    multinomialBound w p n ≤ b := by
  obtain ⟨r, h0, hc, hi⟩ := interior_approx hp hs
  have hc' : Continuous fun u => multinomialBound w u n := by
    unfold multinomialBound
    fun_prop
  rw [← h0]
  apply le_of_tendsto ((hc'.continuousAt.comp hc).continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨hr, h1⟩ := hi t ht
  exact le_trans (le_add_of_nonneg_right (sum_nonneg fun x _ => gap_nonneg hn hw hr d x))
    (bound_add_gap_le hn hr h1 hd)

end Lower

/-! ### Admissibility, including centers on a face -/

section Admissibility

variable {p w : Fin (k + 1) → ℝ} {d : (Fin n → Fin (k + 1)) → Fin (k + 1) → ℝ}

/-- A single positive center separates two rules at every sample on which they differ.
Taking a common neighborhood uses finiteness of the ordered sample space. -/
private lemma separating_center (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (d : (Fin n → Fin (k + 1)) → Fin (k + 1) → ℝ) :
    ∃ u, (∀ i, 0 < u i) ∧ (∑ i, u i = 1) ∧ ∀ x, d x ≠ multinomialShrink p x →
      weightedSqLoss w (multinomialShrink p x) (multinomialShrink u x) <
        weightedSqLoss w (d x) (multinomialShrink u x) := by
  obtain ⟨r, h0, hc, hi⟩ := interior_approx hp hs
  let a := multinomialShrink (n := n) p
  let f := fun x u => weightedSqLoss w (d x) (multinomialShrink u x) -
    weightedSqLoss w (a x) (multinomialShrink u x)
  have he : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x, d x ≠ a x → 0 < f x (r t) := by
    apply Filter.eventually_all.mpr
    intro x
    by_cases hx : d x = a x
    · exact Filter.Eventually.of_forall fun _ h => (h hx).elim
    have hpos : 0 < f x (r 0) := by
      rw [h0]
      change 0 < weightedSqLoss w (d x) (a x) - weightedSqLoss w (a x) (a x)
      rw [show weightedSqLoss w (a x) (a x) = 0 by simp [weightedSqLoss], sub_zero]
      obtain ⟨i, hne⟩ := Function.ne_iff.mp hx
      exact sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
        ⟨i, mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩
    have hcont : Continuous (f x) := by
      unfold f weightedSqLoss multinomialShrink
      fun_prop
    have ht := (hcont.continuousAt.comp hc).continuousWithinAt (s := Set.Ioi 0)
    exact (ht.tendsto.eventually (eventually_gt_nhds hpos)).mono fun _ h _ => h
  obtain ⟨t, hf, ht⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨r t, (hi t ht).1, (hi t ht).2, fun x hx => sub_pos.mp (hf x hx)⟩

/-- A rule with no larger risk at every strictly positive law is identical to the
shrinkage rule. The shrinkage center itself may have zero entries. -/
theorem eq_multinomialShrink_of_risk_le
    -- USER-INPUT: positive sample size.
    (hn : 0 < n)
    -- USER-INPUT: positive loss weights.
    (hw : ∀ i, 0 < w i)
    -- USER-INPUT: nonnegative center.
    (hp : ∀ i, 0 ≤ p i)
    -- USER-INPUT: normalized center.
    (hs : ∑ i, p i = 1)
    -- USER-INPUT: comparison at every interior law.
    (hd : ∀ q, (∀ i, 0 < q i) → ∑ i, q i = 1 →
      multinomialRisk w q d ≤
        multinomialRisk w q (multinomialShrink (n := n) p)) :
    d = multinomialShrink p := by
  by_contra hne
  let a := multinomialShrink (n := n) p
  obtain ⟨u, hu, h1, hsep⟩ := separating_center hw hp hs d
  obtain ⟨hi, hm⟩ := integral_multinomialRisk w d hn hu h1
  obtain ⟨hi', hm'⟩ := integral_multinomialRisk w a hn hu h1
  have hcmp := integral_mono_ae hi hi' (by
    filter_upwards [corner_ae (fun i => Real.sqrt n * u i)] with θ hθ
    exact hd _ (corner_prob hθ).1 (corner_prob hθ).2)
  rw [hm, hm', add_le_add_iff_left] at hcmp
  apply not_lt_of_ge hcmp
  apply sum_lt_sum
  · intro x _
    apply mul_le_mul_of_nonneg_left _ (predictive_pos hn hu x).le
    by_cases hx : d x = a x
    · rw [hx]
    · exact (hsep x hx).le
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    exact ⟨x, mem_univ _, mul_lt_mul_of_pos_left (hsep x hx) (predictive_pos hn hu x)⟩

end Admissibility

/-! ### Solving the weighted problem, including boundary centers -/

section Upper

variable {w p : Fin (k + 1) → ℝ} {t : ℝ}

/-- Some threshold makes the truncated coordinates sum to one, even for a single category. -/
theorem exists_sum_multinomialCenter_eq_one
    -- USER-INPUT: positive loss weights.
    (hw : ∀ i, 0 < w i) :
    ∃ t, ∑ i, multinomialCenter w t i = 1 := by
  obtain ⟨j, hj, hmax⟩ := univ.exists_max_image w univ_nonempty
  let f := fun r => ∑ i, multinomialCenter w r i
  have hc : Continuous f := by
    unfold f multinomialCenter
    fun_prop
  have hu : f (w j) ≤ 1 := by
    have hz (i : Fin (k + 1)) : multinomialCenter w (w j) i = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmax i (mem_univ _))) (by have := hw i; positivity))
    simp [f, hz]
  have hl : 1 ≤ f (-w j) := by
    calc
      _ ≤ multinomialCenter w (-w j) j := by
        apply le_max_of_le_right
        rw [le_div_iff₀ (by have := hw j; positivity)]
        linarith
      _ ≤ f (-w j) := single_le_sum (f := multinomialCenter w (-w j))
        (fun i _ => le_max_left _ _) hj
  obtain ⟨t, _, he⟩ := intermediate_value_Icc' (neg_le_self (hw j).le) hc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (f (w j)) (f (-w j)) from ⟨hu, hl⟩)
  exact ⟨t, he⟩

/-- On an active coordinate the slope is `t`. On an inactive one it is the weight. -/
private lemma center_term {v : ℝ} (hv : 0 < v) (t q : ℝ) :
    let a := max 0 ((v - t) / (2 * v))
    v * (a ^ 2 + (1 - 2 * a) * q) =
      v * (a * (1 - a)) + t * (q - a) - max 0 (t - v) * q := by
  dsimp only
  rcases le_total t v with h | h
  · rw [max_eq_right (div_nonneg (sub_nonneg.mpr h) (by positivity)),
      max_eq_left (sub_nonpos.mpr h)]
    field_simp
    ring
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)),
      max_eq_right (sub_nonneg.mpr h)]
    ring

/-- The exact shortfall from the worst risk comes from labels with weight below the
threshold. This also treats a zero coordinate whose weight equals the threshold. -/
theorem multinomialRisk_shrink {q : Fin (k + 1) → ℝ}
    -- USER-INPUT: positive sample size.
    (hn : 0 < n)
    -- USER-INPUT: positive loss weights.
    (hw : ∀ i, 0 < w i)
    -- USER-INPUT: a threshold that normalizes the center.
    (ht : ∑ i, multinomialCenter w t i = 1)
    -- USER-INPUT: nonnegative true probabilities.
    (hq : ∀ i, 0 ≤ q i)
    -- USER-INPUT: the true probabilities sum to one.
    (hs : ∑ i, q i = 1) :
    multinomialRisk w q
      (multinomialShrink (n := n) (multinomialCenter w t)) =
      multinomialBound w (multinomialCenter w t) n -
        (∑ i, max 0 (t - w i) * q i) / (1 + Real.sqrt n) ^ 2 := by
  rw [shrink_risk hn hq hs, multinomialBound, ← sub_div]
  congr 1
  let p := multinomialCenter w t
  have e (i) : w i * (p i ^ 2 + (1 - 2 * p i) * q i) =
      w i * (p i * (1 - p i)) + t * (q i - p i) - max 0 (t - w i) * q i :=
    center_term (hw i) t (q i)
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, hs, show ∑ i, p i = 1 from ht, sub_self, mul_zero, add_zero]

/-- The shrinkage rule outputs probabilities whenever its center is a probability vector. -/
private lemma shrink_prob (hn : 0 < n) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (x : Fin n → Fin (k + 1)) :
    (∀ i, 0 ≤ multinomialShrink p x i) ∧ ∑ i, multinomialShrink p x i = 1 := by
  constructor
  · intro i
    have := hp i
    unfold multinomialShrink
    positivity
  · unfold multinomialShrink
    rw [← sum_div, sum_add_distrib, ← Nat.cast_sum, sum_categoricalCounts,
      ← mul_sum, hs, mul_one, div_self (by positivity)]

/-- Uniform upper bounds attainable by deterministic decisions on ordered samples.
No simplex constraint is imposed on the output of a competing decision. -/
def multinomialBounds (w : Fin m → ℝ) (n : ℕ) : Set ℝ :=
  {b | ∃ d : (Fin n → Fin m) → Fin m → ℝ,
    ∀ q, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → multinomialRisk w q d ≤ b}

/-- The threshold rule attains the exact minimax value over the full probability simplex,
even when some entries of its center vanish. See Dykstra (1990), §3, example (1). -/
theorem multinomial_minimax
    -- USER-INPUT: positive sample size.
    (hn : 0 < n)
    -- USER-INPUT: positive loss weights.
    (hw : ∀ i, 0 < w i)
    -- USER-INPUT: threshold chosen to give unit mass.
    (ht : ∑ i, multinomialCenter w t i = 1) :
    let p := multinomialCenter w t
    let d := multinomialShrink (n := n) p
    (∀ x, (∀ i, 0 ≤ d x i) ∧ ∑ i, d x i = 1) ∧
      (∀ q, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
        multinomialRisk w q d ≤ multinomialBound w p n) ∧
      multinomialRisk w p d = multinomialBound w p n ∧
      IsLeast (multinomialBounds w n) (multinomialBound w p n) := by
  let p := multinomialCenter w t
  let d := multinomialShrink (n := n) p
  have hp (i) : 0 ≤ p i := le_max_left _ _
  have hbound (q) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
      multinomialRisk w q d ≤ multinomialBound w p n := by
    rw [multinomialRisk_shrink hn hw ht hq hs]
    exact sub_le_self _ (div_nonneg
      (sum_nonneg fun i _ => mul_nonneg (le_max_left _ _) (hq i)) (sq_nonneg _))
  refine ⟨shrink_prob hn hp ht, hbound, ?_, ⟨d, hbound⟩, ?_⟩
  · rw [multinomialRisk_shrink hn hw ht hp ht]
    have hzero (i) : max 0 (t - w i) * p i = 0 := by
      rcases le_total t (w i) with h | h
      · rw [max_eq_left (sub_nonpos.mpr h), zero_mul]
      · have := hw i
        rw [show p i = 0 from max_eq_left
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)), mul_zero]
    rw [sum_eq_zero fun i _ => hzero i, zero_div, sub_zero]
  · rintro b ⟨D, hD⟩
    exact multinomialBound_le_of_risk_le hn hw hp ht (d := D)
      (fun q hq hs => hD q (fun i => (hq i).le) hs)

/-- If no weight is strictly below the threshold, minimaxity identifies the rule on
every ordered sample. This includes ties at the threshold. -/
theorem multinomial_minimax_iff
    (d : (Fin n → Fin (k + 1)) → Fin (k + 1) → ℝ)
    -- USER-INPUT: positive sample size.
    (hn : 0 < n)
    -- USER-INPUT: positive loss weights.
    (hw : ∀ i, 0 < w i)
    -- USER-INPUT: a normalized threshold center.
    (ht : ∑ i, multinomialCenter w t i = 1)
    -- USER-INPUT: no weight is below the threshold.
    (hmin : ∀ i, t ≤ w i) :
    (∀ q, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      multinomialRisk w q d ≤
        multinomialBound w (multinomialCenter w t) n) ↔
        d = multinomialShrink (multinomialCenter w t) := by
  constructor
  · intro hd
    apply eq_multinomialShrink_of_risk_le hn hw
      (fun i => show 0 ≤ multinomialCenter w t i from le_max_left _ _) ht
    intro q hq hs
    have h0 (i) := (hq i).le
    have he (i) : max 0 (t - w i) = 0 := max_eq_left (sub_nonpos.mpr (hmin i))
    rw [multinomialRisk_shrink hn hw ht h0 hs]
    simpa only [he, zero_mul, sum_const_zero, zero_div, sub_zero] using hd q h0 hs
  · rintro rfl
    exact (multinomial_minimax hn hw ht).2.1

end Upper

/-! ### Ordinary squared loss -/

/-- The equal-weight specialization gives the classical minimax value and identifies
the unique deterministic minimax rule. See Kairouz et al. (2016), Appendix E, (25)–(26). -/
theorem multinomial_minimax_unit (k : ℕ)
    -- USER-INPUT: positive sample size.
    (hn : 0 < n) :
    let w : Fin (k + 1) → ℝ := fun _ => 1
    let p : Fin (k + 1) → ℝ := fun _ => 1 / ((k : ℝ) + 1)
    let b := (1 - 1 / ((k : ℝ) + 1)) / (1 + Real.sqrt n) ^ 2
    IsLeast (multinomialBounds w n) b ∧
      ∀ d : (Fin n → Fin (k + 1)) → Fin (k + 1) → ℝ,
        (∀ q, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
          multinomialRisk w q d ≤ b) ↔
          d = multinomialShrink p := by
  let w : Fin (k + 1) → ℝ := fun _ => 1
  let p : Fin (k + 1) → ℝ := fun _ => 1 / ((k : ℝ) + 1)
  let t := 1 - 2 / ((k : ℝ) + 1)
  have hw (i) : 0 < w i := one_pos
  have hp (i) : 0 < p i := by unfold p; positivity
  have he : multinomialCenter w t = p := by
    ext i
    have h : (w i - t) / (2 * w i) = p i := by unfold w t p; ring
    exact (congrArg (max 0) h).trans (max_eq_right (hp i).le)
  have ht : ∑ i, multinomialCenter w t i = 1 := by
    rw [he]
    simp only [p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp
  have hb : multinomialBound w (multinomialCenter w t) n =
      (1 - 1 / ((k : ℝ) + 1)) / (1 + Real.sqrt n) ^ 2 := by
    rw [he, multinomialBound]
    simp only [p, w, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  have hmin := (multinomial_minimax hn hw ht).2.2.2
  rw [hb] at hmin
  refine ⟨hmin, fun d => ?_⟩
  have hu := multinomial_minimax_iff d hn hw ht (by
    intro i
    unfold w t
    exact sub_le_self _ (by positivity))
  rw [hb, he] at hu
  exact hu

/-! ### Strict clipping admits other minimax rules -/

section Alternatives

variable {w p : Fin (k + 1) → ℝ} {t : ℝ}

/-- Mixing a decision with a probability vector can cost at most the mixing fraction
times the sum of the weights. -/
private lemma mix_loss_le (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {q : Fin (k + 1) → ℝ} (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    (d : Fin (k + 1) → ℝ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    weightedSqLoss w (fun i => (1 - u) * d i + u * p i) q ≤
      weightedSqLoss w d q + u * ∑ i, w i := by
  unfold weightedSqLoss
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hpi := (single_le_sum (fun j _ => hp j) (mem_univ i)).trans_eq hs
  have hqi := (single_le_sum (fun j _ => hq j) (mem_univ i)).trans_eq h1
  have hsquare : (p i - q i) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + (p i - q i) by linarith [hp i])
      (show 0 ≤ 1 - (p i - q i) by linarith [hq i])]
  have hmix : ((1 - u) * d i + u * p i - q i) ^ 2 ≤ (d i - q i) ^ 2 + u := by
    nlinarith only [mul_le_mul_of_nonneg_left hsquare hu, mul_nonneg hu (sq_nonneg (d i - q i)),
      mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu')) (sq_nonneg (d i - p i))]
  simpa only [mul_add, mul_comm (w i) u] using mul_le_mul_of_nonneg_left hmix (hw i).le

/-- If a weight is strictly below the threshold, a second probability-valued rule is
minimax. Its additional shrinkage is proportional to that label's empirical frequency. -/
theorem exists_ne_multinomialShrink_minimax {j : Fin (k + 1)}
    -- USER-INPUT: positive sample size.
    (hn : 0 < n)
    -- USER-INPUT: positive loss weights.
    (hw : ∀ i, 0 < w i)
    -- USER-INPUT: threshold chosen to give unit mass.
    (ht : ∑ i, multinomialCenter w t i = 1)
    -- USER-INPUT: a strictly clipped label.
    (hj : w j < t) :
    let p := multinomialCenter w t
    ∃ d : (Fin n → Fin (k + 1)) → Fin (k + 1) → ℝ,
      d ≠ multinomialShrink p ∧
        (∀ x, (∀ i, 0 ≤ d x i) ∧ ∑ i, d x i = 1) ∧
        ∀ q, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
          multinomialRisk w q d ≤ multinomialBound w p n := by
  let p := multinomialCenter w t
  let a := multinomialShrink (n := n) p
  let W := ∑ i, w i
  let D := (1 + Real.sqrt n) ^ 2
  have hW : 0 < W := sum_pos (fun i _ => hw i) univ_nonempty
  have hD : 0 < D := by unfold D; positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  let ε := min 1 ((t - w j) / D / W)
  have he : 0 < ε := lt_min one_pos (div_pos (div_pos (sub_pos.mpr hj) hD) hW)
  have he' : ε * W ≤ (t - w j) / D := (le_div_iff₀ hW).mp (min_le_right _ _)
  let u := fun x : Fin n → Fin (k + 1) => ε * ((categoricalCounts x j : ℝ) / n)
  have hu (x) : 0 ≤ u x := by unfold u; positivity
  have hu' (x) : u x ≤ 1 := by
    have hc : categoricalCounts x j ≤ n :=
      (single_le_sum (fun i _ => Nat.zero_le (categoricalCounts x i)) (mem_univ j)).trans_eq
        (sum_categoricalCounts x)
    have hf : (categoricalCounts x j : ℝ) / n ≤ 1 :=
      (div_le_one hN).mpr (by exact_mod_cast hc)
    exact (mul_le_of_le_one_right he.le hf).trans (min_le_left _ _)
  have hp (i) : 0 ≤ p i := le_max_left _ _
  let d := fun x i => (1 - u x) * a x i + u x * p i
  refine ⟨d, ?_, ?_, ?_⟩
  · let x := fun _ : Fin n => j
    have hx : categoricalCounts x j = n := by simp [categoricalCounts, x]
    have hj0 : p j = 0 := max_eq_left
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj.le) (by have := hw j; positivity))
    have ha : 0 < a x j := by
      unfold a multinomialShrink
      rw [hx, hj0]
      positivity
    have hux : 0 < u x := by unfold u; rw [hx]; positivity
    intro hd
    have heq : (1 - u x) * a x j + u x * p j = a x j := congrFun (congrFun hd x) j
    rw [hj0] at heq
    nlinarith [mul_pos hux ha]
  · intro x
    obtain ⟨ha, has⟩ := shrink_prob hn hp ht x
    constructor
    · exact fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr (hu' x)) (ha i))
        (mul_nonneg (hu x) (hp i))
    · unfold d a p
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, has, ht]
      ring
  · intro q hq hs
    have := isProbabilityMeasure_categorical hq hs
    let P := Measure.pi fun _ : Fin n => categorical q
    have hmean : (∫ x, u x * W ∂P) = ε * W * q j := by
      unfold u P
      rw [integral_mul_const, integral_const_mul, integral_div, integral_categoricalCount hq hs]
      field_simp
    have hslack : (t - w j) * q j ≤ ∑ i, max 0 (t - w i) * q i := by
      have hj' := single_le_sum (s := univ) (f := fun i => max 0 (t - w i) * q i)
        (fun i _ => mul_nonneg (le_max_left _ _) (hq i)) (mem_univ j)
      rwa [max_eq_right (sub_nonneg.mpr hj.le)] at hj'
    calc
      _ ≤ ∫ x, weightedSqLoss w (a x) q + u x * W ∂P :=
        integral_mono Integrable.of_finite Integrable.of_finite
          (fun x => mix_loss_le hw hp ht hq hs (a x) (hu x) (hu' x))
      _ = multinomialRisk w q a + ε * W * q j := by
        rw [integral_add Integrable.of_finite Integrable.of_finite, hmean]
        rfl
      _ ≤ _ := by
        rw [multinomialRisk_shrink hn hw ht hq hs]
        rw [sub_add_eq_add_sub, sub_le_iff_le_add, add_le_add_iff_left]
        exact (mul_le_mul_of_nonneg_right he' (hq j)).trans
          (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hslack hD.le)

end Alternatives

/-! ### Randomized estimators

Clipping a reported coordinate to the unit interval never increases its squared error.
Taking the mean after clipping therefore gives a deterministic competitor even when a
kernel has no finite moments. This puts the same value in Mathlib's minimax framework.
-/

/-- The parameter space includes the boundary of the probability simplex. -/
abbrev MultinomialParam (m : ℕ) := {q : Fin m → ℝ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

/-- The experiment returns the whole ordered sample, before any reduction to counts. -/
noncomputable def multinomialExperiment (m n : ℕ) :
    Kernel (MultinomialParam m) (Fin n → Fin m) where
  toFun q := Measure.pi fun _ => categorical q.val
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    let P := fun q : MultinomialParam m => Measure.pi fun _ : Fin n => categorical q.val
    have h (q : MultinomialParam m) : P q s =
        ∑ x, ENNReal.ofReal (likelihood x q.val) * Measure.dirac x s := by
      have := isProbabilityMeasure_categorical q.property.1 q.property.2
      calc
        _ = (Measure.sum fun x => P q {x} • Measure.dirac x) s := by
          rw [Measure.sum_smul_dirac]
        _ = _ := by
          rw [Measure.sum_apply _ hs, tsum_fintype]
          refine sum_congr rfl fun x _ => ?_
          rw [Measure.smul_apply, smul_eq_mul, ← sample_mass q.property.1 q.property.2,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change Measurable fun q => P q s
    simp_rw [h]
    apply Finset.measurable_sum
    intro x _
    apply Measurable.mul _ measurable_const
    apply Measurable.ennreal_ofReal
    unfold likelihood
    exact univ.measurable_prod fun i _ =>
      ((measurable_pi_apply i).comp measurable_subtype_coe).pow_const (categoricalCounts x i)

/-- The ordered sampling experiment is a probability kernel. -/
instance isMarkovKernel_multinomialExperiment :
    IsMarkovKernel (multinomialExperiment m n) where
  isProbabilityMeasure q := by
    have := isProbabilityMeasure_categorical q.property.1 q.property.2
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => categorical q.val)
    infer_instance

/-- Clip the coordinates of an action, not the parameter. -/
private noncomputable def clip (y : Fin m → ℝ) (i : Fin m) : ℝ := min 1 (max 0 (y i))

/-- Coordinate of a deterministic decision obtained from a conditional output law. -/
private noncomputable def meanClip (μ : Measure (Fin m → ℝ)) (i : Fin m) : ℝ :=
  ∫ y, clip y i ∂μ

/-- A clipped coordinate is integrable for every probability law. -/
private lemma clip_integrable (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] (i : Fin m) :
    Integrable (fun y => clip y i) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold clip
    fun_prop
  · unfold clip
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _

/-- A supporting line at the clipped mean lies below the original, unbounded loss. -/
private lemma support_le_sq {z r : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (a : ℝ) :
    (a - z) ^ 2 + 2 * (a - z) * (min 1 (max 0 r) - a) ≤ (r - z) ^ 2 := by
  have hs (b : ℝ) : (a - z) ^ 2 + 2 * (a - z) * (b - a) ≤ (b - z) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  apply le_trans (hs _)
  rcases le_total r 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hz]
  · rw [max_eq_right h]
    rcases le_total r 1 with h' | h'
    · rw [min_eq_right h']
    · rw [min_eq_left h']
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hz')]

/-- Expected loss cannot increase on replacing a randomized output by its clipped mean.
The original action law need not have a finite first or second moment. -/
private lemma meanClip_loss {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (q : MultinomialParam m) (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (weightedSqLoss w (meanClip μ) q.val) ≤
      ∫⁻ y, ENNReal.ofReal (weightedSqLoss w y q.val) ∂μ := by
  let a := meanClip μ
  let f := fun i (y : Fin m → ℝ) => w i *
    ((a i - q.val i) ^ 2 + 2 * (a i - q.val i) * (clip y i - a i))
  have hi (i) : Integrable (f i) μ ∧
      (∫ y, f i y ∂μ) = w i * (a i - q.val i) ^ 2 := by
    have h := clip_integrable μ i
    have hc : Integrable (fun y => clip y i - a i) μ := h.sub (integrable_const _)
    refine ⟨((integrable_const _).add (hc.const_mul _)).const_mul _, ?_⟩
    unfold f
    rw [integral_const_mul, integral_add (integrable_const _) (hc.const_mul _),
      integral_const_mul, integral_sub h (integrable_const _), integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
    change w i * (_ + _ * (a i - a i)) = _
    ring
  obtain ⟨hf, he⟩ := integrate_sum hi
  unfold weightedSqLoss
  change ENNReal.ofReal (∑ i, w i * (a i - q.val i) ^ 2) ≤ _
  rw [← he]
  refine le_trans (ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part
    (fun y => le_max_left _ _))) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part
    (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  refine max_le (sum_le_sum fun i _ => ?_) (sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (sq_nonneg _))
  have hqi : q.val i ≤ 1 :=
    (single_le_sum (fun j _ => q.property.1 j) (mem_univ i)).trans_eq q.property.2
  exact mul_le_mul_of_nonneg_left (support_le_sq (q.property.1 i) hqi (a i)) (hw i).le

/-- Extended nonnegative loss used by Mathlib's kernel risk. -/
noncomputable def multinomialLoss (w : Fin m → ℝ) (q : MultinomialParam m)
    (y : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (weightedSqLoss w y q.val)

/-- The loss is measurable in the reported vector. -/
private lemma loss_measurable (w : Fin m → ℝ) (q : MultinomialParam m) :
    Measurable (multinomialLoss w q) := by
  unfold multinomialLoss weightedSqLoss
  apply Measurable.ennreal_ofReal
  refine univ.measurable_sum fun i _ => ?_
  fun_prop

/-- Convert the finite decision risk to a nonnegative integral. -/
private lemma ofReal_multinomialRisk {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (q : MultinomialParam m) (d : (Fin n → Fin m) → Fin m → ℝ) :
    ENNReal.ofReal (multinomialRisk w q.val d) =
      ∫⁻ x, multinomialLoss w q (d x) ∂(multinomialExperiment m n q) := by
  have := isProbabilityMeasure_categorical q.property.1 q.property.2
  unfold multinomialRisk
  exact ofReal_integral_eq_lintegral_ofReal
    (f := fun x => weightedSqLoss w (d x) q.val)
    (μ := Measure.pi fun _ : Fin n => categorical q.val) Integrable.of_finite
    (Filter.Eventually.of_forall fun _ =>
      sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _))

/-- A lower bound for all deterministic rules also applies after randomization. -/
private lemma le_randomized_risk {w : Fin (k + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (κ : Kernel (Fin n → Fin (k + 1)) (Fin (k + 1) → ℝ)) [IsMarkovKernel κ]
    {b : ℝ} (hl : b ∈ lowerBounds (multinomialBounds w n)) :
    ENNReal.ofReal b ≤
      ⨆ q, ∫⁻ y, multinomialLoss w q y ∂(κ ∘ₖ multinomialExperiment (k + 1) n) q := by
  let P := multinomialExperiment (k + 1) n
  let r := ⨆ q, ∫⁻ y, multinomialLoss w q y ∂(κ ∘ₖ P) q
  by_cases htop : r = ∞
  · change _ ≤ r
    rw [htop]
    exact le_top
  refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr (hl ⟨fun x => meanClip (κ x), ?_⟩)
  intro v hv hs
  let q : MultinomialParam (k + 1) := ⟨v, hv, hs⟩
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mp
  rw [ofReal_multinomialRisk hw q]
  refine le_trans ?_ (le_iSup (fun u => ∫⁻ y, multinomialLoss w u y ∂(κ ∘ₖ P) u) q)
  rw [Kernel.lintegral_comp _ _ _ (loss_measurable w q)]
  exact lintegral_mono fun x => meanClip_loss hw q (κ x)

/-- The minimax value is unchanged when the competitors include every Markov kernel
from ordered samples to real vectors, with no moment condition on the actions. -/
theorem minimaxRisk_multinomial {w : Fin (k + 1) → ℝ} {t : ℝ}
    -- USER-INPUT: positive sample size.
    (hn : 0 < n)
    -- USER-INPUT: positive loss weights.
    (hw : ∀ i, 0 < w i)
    -- USER-INPUT: threshold chosen to give unit mass.
    (ht : ∑ i, multinomialCenter w t i = 1) :
    minimaxRisk (multinomialLoss w)
      (multinomialExperiment (k + 1) n) =
      ENNReal.ofReal
        (multinomialBound w (multinomialCenter w t) n) := by
  obtain ⟨_, hu, _, hl⟩ := multinomial_minimax hn hw ht
  let d := multinomialShrink (n := n) (multinomialCenter w t)
  have hd : Measurable d := Measurable.of_discrete
  unfold minimaxRisk
  apply le_antisymm
  · refine le_trans (iInf₂_le _ (Kernel.isMarkovKernel_deterministic hd)) ?_
    apply iSup_le
    intro q
    rw [Kernel.lintegral_comp _ _ _ (loss_measurable w q)]
    simp_rw [Kernel.deterministic_apply hd, lintegral_dirac]
    rw [← ofReal_multinomialRisk hw q]
    exact ENNReal.ofReal_le_ofReal (hu _ q.property.1 q.property.2)
  · exact le_iInf₂ fun κ _ => le_randomized_risk hw κ hl.2

end StatLean.Minimaxity
