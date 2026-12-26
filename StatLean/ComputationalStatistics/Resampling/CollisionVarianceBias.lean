import StatLean.ComputationalStatistics.Resampling.MultinomialMoments

/-!
# Estimating the sampling variance of the collision probability estimator

Take two or three i.i.d. observations from an alphabet of at least two labels.
For every real statistic estimating the sampling variance of the matching-pair
fraction, the absolute bias is at least `1/32` at some distribution on this alphabet.
The bound is sharp on a binary alphabet.

Tiffeau-Mayer (2024), Eqs. (2), (4)–(6), gives the matching-pair statistic and a
variance estimator using four or more observations. For the polynomial criterion for
unbiased estimability, see Hoeffding (1984), abstract. We derive the quantitative
bound directly by combining expectations at five points of a binary submodel.
-/

open MeasureTheory ProbabilityTheory Finset

namespace StatLean.ComputationalStatistics

variable {m n : ℕ} {q : Fin m → ℝ}

/-- For a sample of size at least two, the fraction of ordered pairs of distinct
positions whose labels agree. -/
private noncomputable def matchRate (x : Fin n → Fin m) : ℝ :=
  (∑ a, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ)) /
    (n * (n - 1 : ℝ))

/-- Signed bias of a statistic of the ordered sample for the variance of the fraction
of distinct-index pairs with equal labels. The law is the i.i.d. product of `q`. -/
noncomputable def collisionVarianceBias (q : Fin m → ℝ) (T : (Fin n → Fin m) → ℝ) : ℝ :=
  (∫ x, T x ∂(Measure.pi fun _ : Fin n => categorical q)) -
    variance (fun x =>
      (∑ a, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ)) /
        (n * (n - 1 : ℝ))) (Measure.pi fun _ : Fin n => categorical q)

private lemma mean_matchRate (hn : 2 ≤ n) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    (∫ x, matchRate x ∂(Measure.pi fun _ : Fin n => categorical q)) = ∑ a, q a ^ 2 := by
  have := isProbabilityMeasure_categorical hq0 hq1
  have hcount (a : Fin m) :
      (∫ x, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ)
        ∂(Measure.pi fun _ : Fin n => categorical q)) = n * (n - 1 : ℝ) * q a ^ 2 := by
    have hv := variance_categoricalCount (n := n) hq0 hq1 a
    have h₂ : MemLp (fun x : Fin n → Fin m => (categoricalCounts x a : ℝ)) 2
        (Measure.pi fun _ : Fin n => categorical q) :=
      (memLp_two_iff_integrable_sq Integrable.of_finite.aestronglyMeasurable).mpr
        Integrable.of_finite
    rw [variance_eq_sub h₂, integral_categoricalCount hq0 hq1] at hv
    simp only [Pi.pow_apply] at hv
    simp_rw [mul_sub, mul_one, ← sq]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_categoricalCount hq0 hq1]
    linear_combination hv
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n : ℝ) * (n - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  unfold matchRate
  rw [integral_div, integral_finsetSum _ fun _ _ => Integrable.of_finite,
    sum_congr rfl fun a _ => hcount a, ← mul_sum, mul_div_cancel_left₀ _ hd]

-- Separate the quartic term from the expectation of a fixed sample statistic.
private lemma bias_split (hn : 2 ≤ n) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (T : (Fin n → Fin m) → ℝ) :
    collisionVarianceBias q T =
      (∫ x, T x - matchRate x ^ 2 ∂(Measure.pi fun _ : Fin n => categorical q)) +
        (∑ a, q a ^ 2) ^ 2 := by
  have := isProbabilityMeasure_categorical hq0 hq1
  have h₂ : MemLp matchRate 2 (Measure.pi fun _ : Fin n => categorical q) :=
    (memLp_two_iff_integrable_sq Integrable.of_finite.aestronglyMeasurable).mpr
      Integrable.of_finite
  change _ - variance matchRate (Measure.pi fun _ : Fin n => categorical q) = _
  rw [variance_eq_sub h₂, mean_matchRate hn hq0 hq1,
    integral_sub Integrable.of_finite Integrable.of_finite]
  simp only [Pi.pow_apply]
  ring

private lemma mean_eq_sum (hq0 : ∀ a, 0 ≤ q a)
    (f : (Fin n → Fin m) → ℝ) :
    (∫ x, f x ∂(Measure.pi fun _ : Fin n => categorical q)) =
      ∑ x, (∏ i, q (x i)) * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun x _ => ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have h : categorical q {x i} = ENNReal.ofReal (q (x i)) := by
    simp [categorical, Pi.single_apply, mul_ite]
  rw [h, ENNReal.toReal_ofReal (hq0 _)]

-- The symmetric five-point contrast vanishes on every product of two or three
-- affine factors, hence on every sample likelihood along an affine path.
private lemma prod_contrast (hn : 2 ≤ n) (hn' : n ≤ 3) {s : ℝ} (hs : s ^ 2 = 1 / 2)
    (u v : Fin n → ℝ) :
    (∏ i, (u i + 1 * v i)) + (∏ i, (u i + -1 * v i)) + 2 * (∏ i, (u i + 0 * v i)) =
      2 * ((∏ i, (u i + s * v i)) + (∏ i, (u i + -s * v i))) := by
  have h : n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl
  · simp only [Fin.prod_univ_two]
    linear_combination -4 * v 0 * v 1 * hs
  · simp only [Fin.prod_univ_three]
    linear_combination -4 * (u 0 * v 1 * v 2 + v 0 * u 1 * v 2 + v 0 * v 1 * u 2) * hs

/-- The affine path assigning weights `(1 + t) / 2` and `(1 - t) / 2` to labels
`a` and `b`, adding the weights if the labels coincide. -/
private noncomputable def binaryPath (a b : Fin m) (t : ℝ) (i : Fin m) : ℝ :=
  (if i = a then (1 + t) / 2 else 0) + (if i = b then (1 - t) / 2 else 0)

private lemma binaryPath_simplex (a b : Fin m) {t : ℝ} (ht : |t| ≤ 1) :
    (∀ i, 0 ≤ binaryPath a b t i) ∧ ∑ i, binaryPath a b t i = 1 := by
  constructor
  · intro i
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    unfold binaryPath
    split_ifs <;> linarith
  · simp [binaryPath, sum_add_distrib]
    ring

private lemma binaryPath_collision {a b : Fin m} (hab : a ≠ b) (t : ℝ) :
    ∑ i, binaryPath a b t i ^ 2 = (1 + t ^ 2) / 2 := by
  have e (i : Fin m) : binaryPath a b t i ^ 2 =
      (if i = a then ((1 + t) / 2) ^ 2 else 0) +
        (if i = b then ((1 - t) / 2) ^ 2 else 0) := by
    by_cases h : i = a
    · simp [binaryPath, h, hab]
    · simp [binaryPath, h, ite_pow]
  simp_rw [e]
  rw [sum_add_distrib]
  simp
  ring

/-- The sum of `f` over ordered samples weighted by products of `binaryPath` weights.
For `|t| ≤ 1` this is the expectation under the corresponding i.i.d. law. -/
private noncomputable def pathMean (a b : Fin m) (f : (Fin n → Fin m) → ℝ) (t : ℝ) : ℝ :=
  ∑ x, (∏ i, binaryPath a b t (x i)) * f x

private lemma pathMean_contrast (hn : 2 ≤ n) (hn' : n ≤ 3) {s : ℝ} (hs : s ^ 2 = 1 / 2)
    (a b : Fin m) (f : (Fin n → Fin m) → ℝ) :
    pathMean a b f 1 + pathMean a b f (-1) + 2 * pathMean a b f 0 =
      2 * (pathMean a b f s + pathMean a b f (-s)) := by
  have aff (t : ℝ) (j : Fin m) :
      binaryPath a b 0 j + t * (binaryPath a b 1 j - binaryPath a b 0 j) =
        binaryPath a b t j := by
    unfold binaryPath
    split_ifs <;> ring
  simp only [pathMean, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e := prod_contrast hn hn' hs (fun i => binaryPath a b 0 (x i))
    (fun i => binaryPath a b 1 (x i) - binaryPath a b 0 (x i))
  simp only [aff] at e
  linear_combination f x * e

/-- With at least two labels and two or three i.i.d. observations, every statistic
estimating the sampling variance of the matching-pair fraction has absolute bias
at least `1/32` at some law. -/
theorem exists_large_collisionVarianceBias
    -- USER-INPUT: two distinct labels are available
    (hm : 2 ≤ m)
    -- USER-INPUT: the sample contains a pair
    (hn : 2 ≤ n)
    -- USER-INPUT: fewer than four observations
    (hn' : n ≤ 3) (T : (Fin n → Fin m) → ℝ) :
    ∃ q : Fin m → ℝ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a) = 1 ∧
      1 / 32 ≤ |collisionVarianceBias q T| := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  let f := fun x => T x - matchRate x ^ 2
  by_contra h
  have small (t : ℝ) (ht : |t| ≤ 1) :
      |pathMean a b f t + ((1 + t ^ 2) / 2) ^ 2| < 1 / 32 := by
    obtain ⟨h0, h1⟩ := binaryPath_simplex a b ht
    have e := bias_split hn h0 h1 T
    rw [mean_eq_sum h0, binaryPath_collision hab] at e
    have hlt : |collisionVarianceBias (binaryPath a b t) T| < 1 / 32 :=
      lt_of_not_ge fun hg => h ⟨_, h0, h1, hg⟩
    rw [e] at hlt
    exact hlt
  let s := Real.sqrt (1 / 2)
  have hs : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hle : |s| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hu := (abs_lt.mp (small 1 (by norm_num))).2
  have hv := (abs_lt.mp (small (-1) (by norm_num))).2
  have hw := (abs_lt.mp (small 0 (by norm_num))).2
  have hl := (abs_lt.mp (small s hle)).1
  have hr := (abs_lt.mp (small (-s) (by rwa [abs_neg]))).1
  rw [hs] at hl
  rw [neg_sq, hs] at hr
  linarith only [hu, hv, hw, hl, hr, pathMean_contrast hn hn' hs a b f]

/-- On an alphabet of at least two labels, no real statistic of two or three ordered
i.i.d. draws is unbiased for the sampling variance of the matching-pair fraction
over the whole probability simplex. -/
theorem not_exists_unbiased_collisionVariance
    -- USER-INPUT: two distinct labels are available
    (hm : 2 ≤ m)
    -- USER-INPUT: the sample contains a pair
    (hn : 2 ≤ n)
    -- USER-INPUT: fewer than four observations
    (hn' : n ≤ 3) :
    ¬ ∃ T : (Fin n → Fin m) → ℝ, ∀ q : Fin m → ℝ, (∀ a, 0 ≤ q a) →
      (∑ a, q a) = 1 → collisionVarianceBias q T = 0 := by
  rintro ⟨T, hT⟩
  obtain ⟨q, h0, h1, h⟩ := exists_large_collisionVarianceBias hm hn hn' T
  rw [hT q h0 h1] at h
  norm_num at h

/-- On a binary alphabet, the statistic `U² - 3U/2 + 17/32` for matching-pair
fraction `U` achieves uniform absolute bias at most `1/32` for every sample size ≥ 2. -/
theorem exists_binary_collisionVarianceBias_le
    -- USER-INPUT: the sample contains a pair
    (hn : 2 ≤ n) :
    ∃ T : (Fin n → Fin 2) → ℝ, ∀ q : Fin 2 → ℝ, (∀ a, 0 ≤ q a) →
      (∑ a, q a) = 1 → |collisionVarianceBias q T| ≤ 1 / 32 := by
  refine ⟨fun x => matchRate x ^ 2 - 3 / 2 * matchRate x + 17 / 32, ?_⟩
  intro q h0 h1
  have := isProbabilityMeasure_categorical h0 h1
  have he (x : Fin n → Fin 2) :
      matchRate x ^ 2 - 3 / 2 * matchRate x + 17 / 32 - matchRate x ^ 2 =
        17 / 32 - 3 / 2 * matchRate x := by ring
  rw [bias_split hn h0 h1]
  simp_rw [he]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    mean_matchRate hn h0 h1, integral_const, probReal_univ, one_smul]
  let Q := ∑ a, q a ^ 2
  have hQ : 1 / 2 ≤ Q ∧ Q ≤ 1 := by
    unfold Q
    rw [Fin.sum_univ_two] at h1 ⊢
    have hsq := congrArg (fun z : ℝ => z ^ 2) h1
    constructor
    · nlinarith [sq_nonneg (q 0 - q 1)]
    · nlinarith [mul_nonneg (h0 0) (h0 1)]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (Q - 3 / 4)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hQ.1) (sub_nonneg.mpr hQ.2)]

end StatLean.ComputationalStatistics
