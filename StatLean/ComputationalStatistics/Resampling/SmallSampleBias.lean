import StatLean.ComputationalStatistics.Resampling.CollisionBiasTarget

/-!
# Sharp absolute bias with two or three categorical draws

The target is the sampling variance of the matching-pair estimator. The
class of reports consists of arbitrary real functions of the ordered sample.
The optimality statements below concern absolute bias.

## Sharp bias for estimating the variance of the matching-pair statistic

This module uses the shared count statistic and its categorical expectation.
The two integration steps are adapted from the small-sample obstruction proof.
The public conclusions quantify
over arbitrary real functions of the ordered sample. In particular the lower bounds
do not assume invariance under permutations of positions or labels. Zero masses
are permitted throughout.

Tiffeau-Mayer (2024), equations (2)–(9), gives the classical variance calculation.
For the fixed second moment extremum of the third power sum see also Sakai and
Iwata, arXiv:1605.00019, Theorem 1 (244), (246). We use an elementary square
certificate and product-mixture identities specific to two and three draws.
-/

open MeasureTheory ProbabilityTheory Finset
open StatLean.ComputationalStatistics

namespace StatLean.ComputationalStatistics.SmallSample

variable {m n : ℕ}

section

variable {q : Fin m → ℝ}

/-- Express variance bias through a centered expectation of the report. -/
lemma bias_as_centered_mean (hn : 2 ≤ n) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (T : (Fin n → Fin m) → ℝ) :
    collisionVarianceBias q T =
      (∫ x, T x - simpsonEstimate x ^ 2 ∂(Measure.pi fun _ : Fin n => categorical q)) +
        (∑ a, q a ^ 2) ^ 2 := by
  have := isProbabilityMeasure_categorical hq0 hq1
  have h₂ : MemLp simpsonEstimate 2 (Measure.pi fun _ : Fin n => categorical q) :=
    (memLp_two_iff_integrable_sq Integrable.of_finite.aestronglyMeasurable).mpr
      Integrable.of_finite
  change _ - variance simpsonEstimate (Measure.pi fun _ : Fin n => categorical q) = _
  rw [variance_eq_sub h₂, Collision.integral_simpson_pi hn hq0 hq1,
    integral_sub Integrable.of_finite Integrable.of_finite]
  simp only [Pi.pow_apply]
  ring

/-- Expand a finite categorical product expectation on ordered samples. -/
lemma categorical_product_mean (hq0 : ∀ a, 0 ≤ q a)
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

end

/-- A mass vector indexed by the labels. -/
abbrev Law (m : ℕ) := Fin m → ℝ
/-- A real report on the ordered observations. -/
abbrev Rule (m n : ℕ) := (Fin n → Fin m) → ℝ

/-- Nonnegative masses of total weight one. -/
def Valid (q : Law m) : Prop := (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1

/-- Common mass of one label at the uniform law. -/
noncomputable def freq (m : ℕ) := (m : ℝ)⁻¹
/-- The uniform mass vector. -/
noncomputable def center (m : ℕ) : Law m := fun _ => freq m
/-- The mass concentrated on a single label. -/
noncomputable def point (i : Fin m) : Law m := fun j => if i = j then 1 else 0
/-- Interpolate between the uniform law and a chosen label. -/
noncomputable def spike (t : ℝ) (i : Fin m) : Law m :=
  fun j => (1 - t) * freq m + t * point i j
/-- The equally weighted mixture of two point masses, allowing ties. -/
noncomputable def pair (i j : Fin m) : Law m :=
  fun k => (point i k + point j k) / 2
/-- Second power sum of the mass vector. -/
noncomputable def sqsum (q : Law m) := ∑ j, q j ^ 2
/-- Third power sum of the mass vector. -/
noncomputable def cubes (q : Law m) := ∑ j, q j ^ 3
/-- Variance of the mass of a randomly sampled label. -/
noncomputable def dispersion (q : Law m) := cubes q - sqsum q ^ 2
/-- Dispersion of a distribution with one exceptional label. -/
noncomputable def profile (a t : ℝ) :=
  (1 - a) * t ^ 2 * (1 - t) * (a + (1 - a) * t)

/-- Bounds and normalization for a uniform mass. -/
lemma basic (hm : 2 ≤ m) :
    0 < freq m ∧ freq m ≤ 1 / 2 ∧ (m : ℝ) * freq m = 1 := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  unfold freq
  exact ⟨by positivity, by rw [← one_div]; gcongr, mul_inv_cancel₀ hp.ne'⟩

/-- The uniform vector gives a law on the full alphabet. -/
lemma center_valid (hm : 2 ≤ m) : Valid (center m) := by
  exact ⟨fun _ => (basic hm).1.le, by simp [center, (basic hm).2.2]⟩

/-- Each point mass gives a law. -/
lemma point_valid (i : Fin m) : Valid (point i) := by
  constructor
  · intro j
    unfold point
    split <;> norm_num
  simp [point]

/-- The one-label perturbation stays on the simplex. -/
lemma spike_valid (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin m) : Valid (spike t i) := by
  constructor
  · intro j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (basic hm).1.le)
      (mul_nonneg ht.1 ((point_valid i).1 j))
  change ∑ j, ((1 - t) * center m j + t * point i j) = 1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, (center_valid hm).2, (point_valid i).2]
  ring

/-- The equal mixture of two point masses is a law. -/
lemma pair_valid (i j : Fin m) : Valid (pair i j) := by
  constructor
  · intro k
    exact div_nonneg (add_nonneg ((point_valid i).1 k) ((point_valid j).1 k)) (by norm_num)
  simp only [pair, ← sum_div, sum_add_distrib, (point_valid i).2, (point_valid j).2]
  norm_num

/-- Second power sum at the uniform law. -/
lemma sq_center (hm : 2 ≤ m) : sqsum (center m) = freq m := by
  simp [sqsum, center, sq, ← mul_assoc, (basic hm).2.2]

/-- Second power sum at a point mass. -/
lemma sq_point (i : Fin m) : sqsum (point i) = 1 := by
  simp [sqsum, point, ite_pow]

/-- Lower and upper endpoints for the second power sum. -/
lemma sq_range (hm : 2 ≤ m) {q : Law m} (hq : Valid q) :
    freq m ≤ sqsum q ∧ sqsum q ≤ 1 := by
  constructor
  · have he : sqsum q - freq m = ∑ j, (q j - freq m) ^ 2 := by
      simp only [sqsum, sub_sq, sum_add_distrib, sum_sub_distrib,
        ← sum_mul, ← mul_sum, hq.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linear_combination -(freq m) * (basic hm).2.2
    exact sub_nonneg.mp (he.symm ▸ sum_nonneg (fun j _ => sq_nonneg (q j - freq m)))
  · rw [← hq.2]
    refine sum_le_sum fun j _ => ?_
    rw [sq]
    apply mul_le_of_le_one_right (hq.1 j)
    exact (single_le_sum (fun k _ => hq.1 k) (mem_univ j)).trans hq.2.le

/-- Second power sum along the one-label segment. -/
lemma sq_spike (hm : 2 ≤ m) (t : ℝ) (i : Fin m) :
    sqsum (spike t i) = freq m + (1 - freq m) * t ^ 2 := by
  have pt : ∑ j, point i j ^ 2 = 1 := sq_point i
  simp only [sqsum, spike, add_sq, mul_pow, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_sum, (point_valid i).2, pt]
  linear_combination (1 - t) ^ 2 * freq m * (basic hm).2.2

private lemma central_sq {q : Law m} (hq : Valid q) (l : ℝ) :
    ∑ j, (q j - l) ^ 2 = sqsum q - 2 * l + m * l ^ 2 := by
  simp only [sub_sq, sqsum, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, hq.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The variance of a sampled mass is nonnegative. -/
lemma dispersion_nonneg {q : Law m} (hq : Valid q) : 0 ≤ dispersion q := by
  have he : dispersion q = ∑ j, q j * (q j - sqsum q) ^ 2 := by
    have hi (j) : q j * (q j - sqsum q) ^ 2 =
        q j ^ 3 - 2 * sqsum q * q j ^ 2 + sqsum q ^ 2 * q j := by ring
    simp only [hi, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq.2, dispersion, cubes]
    unfold sqsum
    ring
  rw [he]
  exact sum_nonneg fun j _ => mul_nonneg (hq.1 j) (sq_nonneg _)

/-- A vector uniform on its support has no dispersion. -/
lemma flat_dispersion {q : Law m} (hq : Valid q) (a : ℝ)
    (ha : ∀ j, q j = 0 ∨ q j = a) : dispersion q = 0 := by
  have he (j) : q j ^ 2 = a * q j := by rcases ha j with e | e <;> rw [e] <;> ring
  have hf (j) : q j ^ 3 = a ^ 2 * q j := by rcases ha j with e | e <;> rw [e] <;> ring
  simp only [dispersion, cubes, sqsum, he, hf, ← mul_sum, hq.2]
  ring

private lemma pair_flat (i j : Fin m) : dispersion (pair i j) = 0 := by
  by_cases e : i = j
  · subst j
    apply flat_dispersion (pair_valid i i) 1
    intro k
    by_cases hk : i = k <;> norm_num [pair, point, hk]
  apply flat_dispersion (pair_valid i j) (1 / 2)
  intro k
  by_cases h : i = k
  · subst k
    norm_num [pair, point, Ne.symm e]
  by_cases h' : j = k <;> norm_num [pair, point, h, h']

private lemma cubic_certificate (hm : 2 ≤ m) {q : Law m} (hq : Valid q)
    (t : ℝ) (he : sqsum q = freq m + (1 - freq m) * t ^ 2) :
    let l := (1 - t) * freq m
    dispersion q + (∑ j, (l + t - q j) * (q j - l) ^ 2) = profile (freq m) t := by
  let l := (1 - t) * freq m
  have hi (j) : (l + t - q j) * (q j - l) ^ 2 =
      (3 * l + t) * q j ^ 2 - q j ^ 3 - (3 * l ^ 2 + 2 * l * t) * q j +
        (l + t) * l ^ 2 := by ring
  have hs : ∑ j, (l + t - q j) * (q j - l) ^ 2 =
      (3 * l + t) * sqsum q - cubes q - (3 * l ^ 2 + 2 * l * t) +
        m * ((l + t) * l ^ 2) := by
    simp only [hi, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq.2, mul_one, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, sqsum, cubes]
    ring
  change dispersion q + (∑ j, (l + t - q j) * (q j - l) ^ 2) = _
  rw [hs, dispersion, he]
  unfold l profile
  linear_combination
    ((1 - t) * freq m + t) * (1 - t) ^ 2 * freq m * (basic hm).2.2

/-- Dispersion on the full one-label segment. -/
lemma dispersion_spike (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin m) : dispersion (spike t i) = profile (freq m) t := by
  have he := cubic_certificate hm (spike_valid hm ht i) t (sq_spike hm t i)
  let l := (1 - t) * freq m
  have hs (j) : (l + t - spike t i j) * (spike t i j - l) ^ 2 = 0 := by
    by_cases e : i = j <;> simp [l, spike, point, e]
  change dispersion (spike t i) +
    (∑ j, (l + t - spike t i j) * (spike t i j - l) ^ 2) = _ at he
  simpa only [hs, sum_const_zero, add_zero] using he

/-- The one-label law at the same second power sum also maximizes dispersion. -/
lemma dispersion_at_fixed_sq (hm : 2 ≤ m) {q : Law m} (hq : Valid q) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, sqsum q = freq m + (1 - freq m) * t ^ 2 ∧
      dispersion q ≤ profile (freq m) t := by
  have hd : 0 < 1 - freq m := by linarith [(basic hm).2.1]
  let t := Real.sqrt ((sqsum q - freq m) / (1 - freq m))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : sqsum q = freq m + (1 - freq m) * t ^ 2 := by
    have hs := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (sq_range hm hq).1) hd.le)
    change t ^ 2 = _ at hs
    rw [hs, mul_div_cancel₀ _ hd.ne']
    ring
  let l := (1 - t) * freq m
  have hc : ∑ j, (q j - l) ^ 2 = t ^ 2 := by
    rw [central_sq hq, he]
    unfold l
    linear_combination (1 - t) ^ 2 * freq m * (basic hm).2.2
  have ht1 : t ≤ 1 := by
    have hq1 := (sq_range hm hq).2
    by_contra! hh
    have hgt : 0 < t ^ 2 - 1 := by nlinarith
    linarith only [he, hq1, mul_pos hd hgt]
  refine ⟨t, ⟨ht, ht1⟩, he, ?_⟩
  have hv := cubic_certificate hm hq t he
  change dispersion q + (∑ j, (l + t - q j) * (q j - l) ^ 2) = _ at hv
  rw [← hv]
  refine le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _))
  have hj : (q j - l) ^ 2 ≤ t ^ 2 :=
    (single_le_sum (s := univ) (f := fun k => (q k - l) ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ j)).trans hc.le
  by_contra! h
  nlinarith only [hj, mul_pos (show 0 < q j - l - t by linarith)
    (show 0 < q j - l + t by linarith)]

private lemma dispersion_le_profile (hm : 2 ≤ m) {q : Law m} (hq : Valid q) :
    ∃ t : ℝ, 0 ≤ t ∧ dispersion q ≤ profile (freq m) t := by
  obtain ⟨t, ht, -, h⟩ := dispersion_at_fixed_sq hm hq
  exact ⟨t, ht.1, h⟩

/-- Contrast of the least favourable one-heavy distribution for three draws.
Its large mass is this contrast plus the common mass on each of the other labels. -/
noncomputable def criticalContrast (m : ℕ) : ℝ :=
  let a := (m : ℝ)⁻¹
  (3 * (1 - 2 * a) + Real.sqrt (9 * (1 - 2 * a) ^ 2 + 32 * a * (1 - a))) /
    (8 * (1 - a))

/-- The critical contrast maximizes the dispersion profile. -/
lemma peak (hm : 2 ≤ m) :
    criticalContrast m ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      ∀ t : ℝ, 0 ≤ t → profile (freq m) t ≤ profile (freq m) (criticalContrast m) := by
  let a := freq m
  let b := 1 - 2 * a
  let d := 1 - a
  let z := criticalContrast m
  have ha : 0 < a := (basic hm).1
  have hb : 0 ≤ b := by unfold b a; linarith [(basic hm).2.1]
  have hd : 0 < d := by unfold d a; linarith [(basic hm).2.1]
  have hz : z = (3 * b + Real.sqrt (9 * b ^ 2 + 32 * a * d)) / (8 * d) := rfl
  have hp : 0 < z := by rw [hz]; positivity
  have he : 4 * d * z ^ 2 = 3 * b * z + 2 * a := by
    have hs : (8 * d * z - 3 * b) ^ 2 = 9 * b ^ 2 + 32 * a * d := by
      rw [hz, mul_div_cancel₀ _ (by positivity : (8 : ℝ) * d ≠ 0), add_sub_cancel_left]
      exact Real.sq_sqrt (by positivity)
    apply mul_left_cancel₀ (by positivity : (16 : ℝ) * d ≠ 0)
    linear_combination hs
  have hzlo : 1 / 2 ≤ z := by
    by_contra! hh
    have h1 := mul_lt_mul_of_pos_left hh (mul_pos hd hp)
    have h2 := mul_lt_mul_of_pos_left hh ha
    unfold b d at he
    unfold d at h1
    nlinarith only [he, h1, h2, hp]
  have hzhi : z ≤ 1 := by
    by_contra! hh
    have h1 := mul_lt_mul_of_pos_left hh (mul_pos hd hp)
    have h2 := mul_lt_mul_of_pos_left hh ha
    unfold b d at he
    unfold d at h1
    nlinarith only [he, h1, h2, hp]
  refine ⟨⟨hzlo, hzhi⟩, fun t ht => ?_⟩
  have hb' : 0 ≤ 2 * d * z - b := by
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [he, ha, mul_nonneg hb hp.le]
  have hc : 0 ≤ 3 * d * z ^ 2 - 2 * b * z - a := by
    nlinarith only [he, ha, mul_nonneg hb hp.le]
  have hfac : profile a z - profile a t = d * (t - z) ^ 2 *
      (d * t ^ 2 + (2 * d * z - b) * t + (3 * d * z ^ 2 - 2 * b * z - a)) := by
    have rel (r : ℝ) : profile a r = d * (a * r ^ 2 + b * r ^ 3 - d * r ^ 4) := by
      unfold profile d b
      ring
    rw [rel, rel]
    linear_combination d * z * (t - z) * he
  apply sub_nonneg.mp
  rw [hfac]
  positivity

/-- Uniform average over label choices. -/
noncomputable def avg (f : Fin m → ℝ) := freq m * ∑ j, f j

private lemma avg_add (f g : Fin m → ℝ) :
    avg (fun j => f j + g j) = avg f + avg g := by
  simp only [avg, sum_add_distrib, mul_add]

private lemma avg_left (a : ℝ) (f : Fin m → ℝ) :
    avg (fun j => a * f j) = a * avg f := by
  simp only [avg, ← mul_sum]
  ring

private lemma avg_right (a : ℝ) (f : Fin m → ℝ) :
    avg (fun j => f j * a) = avg f * a := by
  simp only [avg, ← sum_mul, mul_assoc]

private lemma avg_const (hm : 2 ≤ m) (a : ℝ) : avg (fun _ : Fin m => a) = a := by
  simp only [avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination a * (basic hm).2.2

private lemma avg_point (j : Fin m) : avg (fun i => point i j) = freq m := by
  simp [avg, point]

private lemma avg_strict (hm : 2 ≤ m) {f : Fin m → ℝ} (hf : ∀ i, f i < 0) : avg f < 0 := by
  have : NeZero m := ⟨by omega⟩
  exact mul_neg_of_pos_of_neg (basic hm).1
    (sum_neg (fun i _ => hf i) univ_nonempty)

/-- A finite average of strictly positive entries is positive. -/
lemma avg_positive (hm : 2 ≤ m) {f : Fin m → ℝ} (hf : ∀ i, 0 < f i) : 0 < avg f := by
  have : NeZero m := ⟨by omega⟩
  exact mul_pos (basic hm).1 (sum_pos (fun i _ => hf i) univ_nonempty)

private lemma mix_two (hm : 2 ≤ m) (t : ℝ) (x : Fin 2 → Fin m) :
    avg (fun i => ∏ k, spike t i (x k)) =
      (1 - t ^ 2) * (∏ k, center m (x k)) + t ^ 2 * avg (fun i => ∏ k, point i (x k)) := by
  let a := freq m
  let f (i) := point i (x 0)
  let g (i) := point i (x 1)
  have h (i) : (∏ k, spike t i (x k)) =
      (1 - t) ^ 2 * a ^ 2 + ((1 - t) * t * a) * (f i + g i) +
        t ^ 2 * (f i * g i) := by
    simp only [Fin.prod_univ_two, spike, a, f, g]
    ring
  simp only [h, avg_add, avg_const hm, avg_left, f, g, avg_point, Fin.prod_univ_two,
    center, a]
  ring

private lemma pair_third (hm : 2 ≤ m) (f g h : Fin m → ℝ) :
    avg (fun i => avg (fun j =>
      (f i + f j) / 2 * ((g i + g j) / 2) * ((h i + h j) / 2))) =
    (1 / 4 : ℝ) * (avg (fun i => f i * g i * h i) +
      avg f * avg (fun i => g i * h i) + avg g * avg (fun i => f i * h i) +
      avg h * avg (fun i => f i * g i)) := by
  have he (i j) : (f i + f j) / 2 * ((g i + g j) / 2) * ((h i + h j) / 2) =
      (1 / 8 : ℝ) * (f i * g i * h i + f j * g j * h j +
        f i * (g j * h j) + g i * (f j * h j) + h i * (f j * g j) +
        f j * (g i * h i) + g j * (f i * h i) + h j * (f i * g i)) := by ring
  simp only [he, avg_add, avg_const hm, avg_left, avg_right]
  ring

private lemma mix_three (hm : 2 ≤ m) (t : ℝ) (x : Fin 3 → Fin m) :
    avg (fun i => ∏ k, spike t i (x k)) =
      ((1 - t) ^ 2 * (1 + 2 * t)) * (∏ k, center m (x k)) +
      (4 * t ^ 2 * (1 - t)) * avg (fun i => avg (fun j => ∏ k, pair i j (x k))) +
      (t ^ 2 * (2 * t - 1)) * avg (fun i => ∏ k, point i (x k)) := by
  let a := freq m
  let f (i) := point i (x 0)
  let g (i) := point i (x 1)
  let h (i) := point i (x 2)
  have he (i) : (∏ k, spike t i (x k)) =
      (1 - t) ^ 3 * a ^ 3 + ((1 - t) ^ 2 * t * a ^ 2) * (f i + g i + h i) +
        ((1 - t) * t ^ 2 * a) * (f i * g i + f i * h i + g i * h i) +
        t ^ 3 * (f i * g i * h i) := by
    simp only [Fin.prod_univ_three, spike, a, f, g, h]
    ring
  have ep : avg (fun i => avg (fun j => ∏ k, pair i j (x k))) =
      (1 / 4 : ℝ) * (avg (fun i => f i * g i * h i) +
      avg f * avg (fun i => g i * h i) + avg g * avg (fun i => f i * h i) +
      avg h * avg (fun i => f i * g i)) := by
    simp only [Fin.prod_univ_three, pair]
    exact pair_third hm f g h
  rw [ep]
  simp only [he, avg_add, avg_const hm, avg_left, f, g, h, avg_point, Fin.prod_univ_three,
    center, a]
  ring

/-- Product expectation as an ordered finite sum. -/
noncomputable def expected (q : Law m) (T : Rule m n) :=
  ∑ x, (∏ k, q (x k)) * T x

private lemma avg_sum {α : Type*} [Fintype α] (f : Fin m → α → ℝ) :
    avg (fun j => ∑ x, f j x) = ∑ x, avg (fun j => f j x) := by
  unfold avg
  rw [sum_comm, mul_sum]

private lemma mix_two_stat (hm : 2 ≤ m) (t : ℝ) (T : Rule m 2) :
    avg (fun i => expected (spike t i) T) =
      (1 - t ^ 2) * expected (center m) T + t ^ 2 * avg (fun i => expected (point i) T) := by
  unfold expected
  rw [avg_sum, avg_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [avg_right, avg_right]
  linear_combination T x * mix_two hm t x

/-- Three-draw product mixture identity for an arbitrary real report. -/
lemma mix_three_stat (hm : 2 ≤ m) (t : ℝ) (T : Rule m 3) :
    avg (fun i => expected (spike t i) T) =
      ((1 - t) ^ 2 * (1 + 2 * t)) * expected (center m) T +
      (4 * t ^ 2 * (1 - t)) * avg (fun i => avg (fun j => expected (pair i j) T)) +
      (t ^ 2 * (2 * t - 1)) * avg (fun i => expected (point i) T) := by
  simp only [expected, avg_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [avg_right]
  linear_combination T x * mix_three hm t x

/-- The variance target cancels when two biases are subtracted. -/
lemma change_bias {q : Law m} (hq : Valid q) (T S : Rule m n) :
    expected q (fun x => T x - S x) = collisionVarianceBias q T - collisionVarianceBias q S := by
  rw [collisionVarianceBias, collisionVarianceBias, sub_sub_sub_cancel_right,
      ← integral_sub Integrable.of_finite Integrable.of_finite, categorical_product_mean hq.1]
  rfl

/-- Sharp absolute bias for two draws. -/
noncomputable def twoDrawBias (m : ℕ) : ℝ :=
  (1 - (m : ℝ)⁻¹) ^ 2 / 8

/-- Half the maximal dispersion of a mass picked according to its own law. -/
noncomputable def threeDrawBias (m : ℕ) : ℝ :=
  let a := (m : ℝ)⁻¹
  let z := criticalContrast m
  (1 - a) * z ^ 2 * (1 - z) * (a + (1 - a) * z) / 2

/-- Indicator of a constant three-draw record. -/
noncomputable def constantDraw (x : Fin 3 → Fin m) : ℝ :=
  ∑ i : Fin m, if x = (fun _ => i) then (1 : ℝ) else 0

/-- The probability that all three labels agree is the third power sum. -/
lemma constant_mean {q : Law m} (hq : Valid q) :
    (∫ x, constantDraw x ∂(Measure.pi fun _ : Fin 3 => categorical q)) = cubes q := by
  rw [categorical_product_mean hq.1]
  simp only [constantDraw, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp [cubes, Fin.prod_univ_three, pow_succ]

/-- A position-invariant report attaining the two-observation threshold. -/
noncomputable def twoDrawReport (m : ℕ) (x : Fin 2 → Fin m) : ℝ :=
  simpsonEstimate x ^ 2 - (1 + freq m) * simpsonEstimate x + (freq m + twoDrawBias m)

/-- A position-invariant report attaining the three-observation threshold. -/
noncomputable def threeDrawReport (m : ℕ) (x : Fin 3 → Fin m) : ℝ :=
  simpsonEstimate x ^ 2 - constantDraw x + threeDrawBias m

private lemma bias_two {q : Law m} (hq : Valid q) :
    collisionVarianceBias q (twoDrawReport m) =
      twoDrawBias m - (sqsum q - freq m) * (1 - sqsum q) := by
  have := isProbabilityMeasure_categorical hq.1 hq.2
  have he (x : Fin 2 → Fin m) : twoDrawReport m x - simpsonEstimate x ^ 2 =
      (freq m + twoDrawBias m) - (1 + freq m) * simpsonEstimate x := by
    unfold twoDrawReport
    ring
  rw [bias_as_centered_mean le_rfl hq.1 hq.2]
  simp_rw [he]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    Collision.integral_simpson_pi le_rfl hq.1 hq.2, integral_const, probReal_univ, one_smul]
  unfold sqsum
  ring

private lemma bias_three {q : Law m} (hq : Valid q) :
    collisionVarianceBias q (threeDrawReport m) = threeDrawBias m - dispersion q := by
  have := isProbabilityMeasure_categorical hq.1 hq.2
  have he (x : Fin 3 → Fin m) :
      threeDrawReport m x - simpsonEstimate x ^ 2 = threeDrawBias m - constantDraw x := by
    unfold threeDrawReport
    ring
  rw [bias_as_centered_mean (by decide : 2 ≤ 3) hq.1 hq.2]
  simp_rw [he]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, constant_mean hq,
    integral_const, probReal_univ, one_smul]
  unfold dispersion sqsum
  ring

/-- Uniform absolute bias guarantee for the explicit two-draw report. -/
lemma upper_two (hm : 2 ≤ m) {q : Law m} (hq : Valid q) :
    |collisionVarianceBias q (twoDrawReport m)| ≤ twoDrawBias m := by
  rw [bias_two hq, abs_le]
  have hr := sq_range hm hq
  constructor
  · change -((1 - freq m) ^ 2 / 8) ≤ (1 - freq m) ^ 2 / 8 - _
    nlinarith only [sq_nonneg (2 * sqsum q - (1 + freq m))]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2))

private lemma upper_three (hm : 2 ≤ m) {q : Law m} (hq : Valid q) :
    |collisionVarianceBias q (threeDrawReport m)| ≤ threeDrawBias m := by
  rw [bias_three hq, abs_le]
  obtain ⟨t, ht, hx⟩ := dispersion_le_profile hm hq
  have hu := hx.trans ((peak hm).2 t ht)
  refine ⟨?_, sub_le_self _ (dispersion_nonneg hq)⟩
  change -(profile (freq m) (criticalContrast m) / 2) ≤
    profile (freq m) (criticalContrast m) / 2 - dispersion q
  linarith only [hu]

private lemma lower_two (hm : 2 ≤ m) (T : Rule m 2) :
    ∃ q : Law m, Valid q ∧ twoDrawBias m ≤ |collisionVarianceBias q T| := by
  by_contra! h
  let t := Real.sqrt (1 / 2)
  have ht : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    nlinarith only [ht, sq_nonneg (t - 1)]
  let F (x) := T x - twoDrawReport m x
  have neg {q : Law m} (hq : Valid q) (hQ : sqsum q = freq m ∨ sqsum q = 1) :
      expected q F < 0 := by
    unfold F
    rw [change_bias hq, bias_two hq]
    have hu := (abs_lt.mp (h q hq)).2
    rcases hQ with eq | eq <;> rw [eq] <;> simpa using sub_neg.mpr hu
  have hp (i) : 0 < expected (spike t i) F := by
    have hs := spike_valid hm ht' i
    unfold F
    rw [change_bias hs, bias_two hs, sq_spike hm t i, ht]
    have hl := (abs_lt.mp (h _ hs)).1
    change -((1 - freq m) ^ 2 / 8) < _ at hl
    change 0 < _ - ((1 - freq m) ^ 2 / 8 - _)
    linarith only [hl]
  have hw := avg_positive hm hp
  rw [mix_two_stat hm, ht] at hw
  have hu := neg (center_valid hm) (Or.inl (sq_center hm))
  have hv := avg_strict hm (fun i => neg (point_valid i) (Or.inr (sq_point i)))
  linarith only [hw, hu, hv]

private lemma lower_three (hm : 2 ≤ m) (T : Rule m 3) :
    ∃ q : Law m, Valid q ∧ threeDrawBias m ≤ |collisionVarianceBias q T| := by
  by_contra! h
  let z := criticalContrast m
  have hz : 1 / 2 ≤ z := (peak hm).1.1
  have hz' : z ≤ 1 := (peak hm).1.2
  have hv : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hz'⟩
  let F (x) := T x - threeDrawReport m x
  have neg {q : Law m} (hq : Valid q) (hQ : dispersion q = 0) :
      expected q F < 0 := by
    unfold F
    rw [change_bias hq, bias_three hq, hQ, sub_zero]
    exact sub_neg.mpr (abs_lt.mp (h q hq)).2
  have hp (i) : 0 < expected (spike z i) F := by
    have hs := spike_valid hm hv i
    unfold F
    rw [change_bias hs, bias_three hs, dispersion_spike hm hv i]
    have hl := (abs_lt.mp (h _ hs)).1
    change -(profile (freq m) z / 2) < _ at hl
    change 0 < _ - (profile (freq m) z / 2 - _)
    linarith only [hl]
  have hu := neg (center_valid hm)
    (flat_dispersion (center_valid hm) (freq m) (fun _ => Or.inr rfl))
  have he := avg_strict hm (fun i => neg (point_valid i)
    (flat_dispersion (point_valid i) 1 (fun j => by unfold point; split <;> simp)))
  have hb := avg_strict hm (fun i => avg_strict hm (fun j =>
    neg (pair_valid i j) (pair_flat i j)))
  have hw := avg_positive hm hp
  rw [mix_three_stat hm] at hw
  have h0 : 0 ≤ (1 - z) ^ 2 * (1 + 2 * z) := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : 0 ≤ 4 * z ^ 2 * (1 - z) := mul_nonneg (by positivity) (sub_nonneg.mpr hz')
  have h2 : 0 ≤ z ^ 2 * (2 * z - 1) := mul_nonneg (sq_nonneg _) (by linarith)
  exact hw.not_ge (add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 hu.le)
    (mul_nonpos_of_nonneg_of_nonpos h1 hb.le)) (mul_nonpos_of_nonneg_of_nonpos h2 he.le))

/-- A uniform absolute-bias constraint for the sampling variance of the pair
statistic is feasible for two observations exactly at or above this threshold. -/
theorem twoDrawBias_le_iff (m : ℕ) (hm : 2 ≤ m) (B : ℝ) :
    twoDrawBias m ≤ B ↔
      ∃ T : (Fin 2 → Fin m) → ℝ, ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∑ i, q i) = 1 → |collisionVarianceBias q T| ≤ B := by
  constructor
  · exact fun hb => ⟨twoDrawReport m, fun q h0 h1 => (upper_two hm (q := q) ⟨h0, h1⟩).trans hb⟩
  rintro ⟨T, h⟩
  obtain ⟨q, hq, ht⟩ := lower_two hm T
  exact ht.trans (h q hq.1 hq.2)

/-- Three observations give a different threshold in general. The statistic
may distinguish every ordered outcome. Its absolute bias is compared over all laws. -/
theorem threeDrawBias_le_iff (m : ℕ) (hm : 2 ≤ m) (B : ℝ) :
    threeDrawBias m ≤ B ↔
      ∃ T : (Fin 3 → Fin m) → ℝ, ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∑ i, q i) = 1 → |collisionVarianceBias q T| ≤ B := by
  constructor
  · exact fun hb => ⟨threeDrawReport m, fun q h0 h1 => (upper_three hm (q := q) ⟨h0, h1⟩).trans hb⟩
  rintro ⟨T, h⟩
  obtain ⟨q, hq, ht⟩ := lower_three hm T
  exact ht.trans (h q hq.1 hq.2)

/-! ### Equality in the two product-mixture bounds -/

/-- A finite average of nonpositive entries is nonpositive. -/
lemma avg_nonpos (hm : 2 ≤ m) {f : Fin m → ℝ} (hf : ∀ i, f i ≤ 0) :
    avg f ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (basic hm).1.le (sum_nonpos (fun i _ => hf i))

private lemma avg_nonneg (hm : 2 ≤ m) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ avg f :=
  mul_nonneg (basic hm).1.le (sum_nonneg (fun i _ => hf i))

private lemma avg_vanish (hm : 2 ≤ m) {f : Fin m → ℝ} (hf : ∀ i, f i ≤ 0)
    (h : 0 ≤ avg f) (i : Fin m) : f i = 0 := by
  have he : ∑ j, f j = 0 :=
    (mul_eq_zero.mp (le_antisymm (avg_nonpos hm hf) h)).resolve_left (basic hm).1.ne'
  exact (sum_eq_zero_iff_of_nonpos (fun j _ => hf j)).mp he i (mem_univ i)

private lemma avg_vanish' (hm : 2 ≤ m) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : avg f ≤ 0) (i : Fin m) : f i = 0 := by
  have he : ∑ j, f j = 0 :=
    (mul_eq_zero.mp (le_antisymm h (avg_nonneg hm hf))).resolve_left (basic hm).1.ne'
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).mp he i (mem_univ i)

private lemma tight_two (hm : 2 ≤ m) (F : Rule m 2)
    (hu : ∀ q, Valid q → sqsum q = freq m ∨ sqsum q = 1 → expected q F ≤ 0)
    (hl : ∀ q, Valid q → sqsum q = (1 + freq m) / 2 → 0 ≤ expected q F) :
    expected (center m) F = 0 ∧ ∀ i, expected (point i) F = 0 := by
  let t := Real.sqrt (1 / 2)
  have ht : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    nlinarith only [ht, sq_nonneg (t - 1)]
  have hp (i : Fin m) : 0 ≤ expected (spike t i) F :=
    hl _ (spike_valid hm ht' i) (by rw [sq_spike hm t i, ht]; ring)
  have h0 := hu _ (center_valid hm) (.inl (sq_center hm))
  have h1 (i : Fin m) := hu _ (point_valid i) (.inr (sq_point i))
  have hx := avg_nonneg hm hp
  rw [mix_two_stat hm, ht] at hx
  have hy := avg_nonpos hm h1
  exact ⟨by linarith only [hx, h0, hy], avg_vanish hm h1 (by linarith only [hx, h0])⟩

private lemma tight_three (hm : 2 ≤ m) (F : Rule m 3)
    (hu : ∀ q, Valid q → expected q F ≤ dispersion q)
    (hl : ∀ i, 0 ≤ expected (spike (criticalContrast m) i) F) :
    expected (center m) F = 0 ∧ ∀ i j, expected (pair i j) F = 0 := by
  let z := criticalContrast m
  have hz : 1 / 2 ≤ z := (peak hm).1.1
  have hz₀ : 0 < z := by linarith
  have hz₁ : z < 1 := by
    apply lt_of_le_of_ne (peak hm).1.2
    intro h
    change z = 1 at h
    have hx : profile (freq m) (1 / 2) ≤ profile (freq m) z :=
      (peak hm).2 (1 / 2) (by norm_num)
    rw [h] at hx
    have ha := (basic hm).1
    have hd : 0 < 1 - freq m := by linarith [(basic hm).2.1]
    have hp : 0 < profile (freq m) (1 / 2) := by unfold profile; positivity
    exact hx.not_gt (by simpa [profile] using hp)
  have h0 : expected (center m) F ≤ 0 :=
    (hu _ (center_valid hm)).trans_eq (flat_dispersion (center_valid hm) (freq m)
      (fun _ => Or.inr rfl))
  have h1 (i j : Fin m) : expected (pair i j) F ≤ 0 :=
    (hu _ (pair_valid i j)).trans_eq (pair_flat i j)
  have h2 (i : Fin m) : expected (point i) F ≤ 0 :=
    (hu _ (point_valid i)).trans_eq (flat_dispersion (point_valid i) 1
      (fun j => by unfold point; split <;> simp))
  have hw : 0 ≤ avg (fun i => expected (spike z i) F) := avg_nonneg hm hl
  rw [mix_three_stat hm] at hw
  have hA : 0 < (1 - z) ^ 2 * (1 + 2 * z) := by
    have : 0 < 1 - z := sub_pos.mpr hz₁
    positivity
  have hB : 0 < 4 * z ^ 2 * (1 - z) := mul_pos (by positivity) (sub_pos.mpr hz₁)
  have hc := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ z ^ 2 * (2 * z - 1) from mul_nonneg (sq_nonneg _) (by linarith))
    (avg_nonpos hm h2)
  have ha := mul_nonpos_of_nonneg_of_nonpos hA.le h0
  have hb' (i) := avg_nonpos hm (h1 i)
  have hb := mul_nonpos_of_nonneg_of_nonpos hB.le (avg_nonpos hm hb')
  refine ⟨le_antisymm h0 ?_, fun i => avg_vanish hm (h1 i) ?_⟩
  · by_contra! hn
    linarith only [hw, hb, hc, mul_neg_of_pos_of_neg hA hn]
  have hh : 0 ≤ avg (fun i => avg (fun j => expected (pair i j) F)) := by
    by_contra! hn
    linarith only [hw, ha, hc, mul_neg_of_pos_of_neg hB hn]
  exact (avg_vanish hm hb' hh i).ge

/-! ### Ordered samples and the sums over all positions -/

private noncomputable def applyLaw (q : Law m) (f : Fin m → ℝ) := ∑ i, q i * f i

private lemma applyLaw_add (q : Law m) (f g : Fin m → ℝ) :
    applyLaw q (fun j => f j + g j) = applyLaw q f + applyLaw q g := by
  simp only [applyLaw, mul_add, sum_add_distrib]

private lemma applyLaw_point (i : Fin m) (f : Fin m → ℝ) :
    applyLaw (point i) f = f i := by simp [applyLaw, point]

private lemma applyLaw_center (f : Fin m → ℝ) :
    applyLaw (center m) f = avg f := by simp [applyLaw, center, avg, mul_sum]

private lemma applyLaw_comm (q : Law m) (f : Fin m → Fin m → ℝ) :
    applyLaw q (fun i => applyLaw q (f i)) =
      applyLaw q (fun j => applyLaw q (fun i => f i j)) := by
  simp only [applyLaw, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

private lemma expand_two (q : Law m) (F : Rule m 2) :
    expected q F = applyLaw q fun i => applyLaw q fun j => F ![i, j] := by
  unfold expected
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin m)).symm, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two, applyLaw, mul_sum, ← mul_assoc]
  rfl

private lemma expand_three (q : Law m) (F : Rule m 3) :
    expected q F = applyLaw q fun i => applyLaw q fun j => applyLaw q fun k => F ![i, j, k] := by
  let e : Fin m × (Fin m × Fin m) ≃ (Fin 3 → Fin m) :=
    (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv (Fin m)).symm).trans
      (Fin.consEquiv (fun _ : Fin 3 => Fin m))
  unfold expected
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_three, applyLaw, mul_sum, ← mul_assoc]
  rfl

/-- Sum over the two position orders, counting a repeated label twice. -/
noncomputable def twoOrderSum (F : (Fin 2 → Fin m) → ℝ) (i j : Fin m) :=
  F ![i, j] + F ![j, i]

private noncomputable def mixed (F : Rule m 3) (i j : Fin m) :=
  F ![i, i, j] + F ![i, j, i] + F ![j, i, i]

/-- Sum over the six position orders, including multiplicities. -/
noncomputable def threeOrderSum (F : (Fin 3 → Fin m) → ℝ) (i j k : Fin m) :=
  F ![i, j, k] + F ![i, k, j] + F ![j, i, k] + F ![j, k, i] + F ![k, i, j] + F ![k, j, i]

private lemma twice_expected (q : Law m) (F : Rule m 2) :
    applyLaw q (fun i => applyLaw q (fun j => twoOrderSum F i j)) = 2 * expected q F := by
  simp only [twoOrderSum, applyLaw_add, expand_two, two_mul]
  exact congrArg (_ + ·) (applyLaw_comm q (fun i j => F ![j, i]))

private lemma six_expected (q : Law m) (F : Rule m 3) :
    applyLaw q (fun i => applyLaw q (fun j => applyLaw q (fun k => threeOrderSum F i j k))) =
      6 * expected q F := by
  let A (f : Fin m → Fin m → Fin m → ℝ) :=
    applyLaw q (fun i => applyLaw q (fun j => applyLaw q (fun k => f i j k)))
  have ab (f : Fin m → Fin m → Fin m → ℝ) : A (fun i j k => f j i k) = A f :=
    applyLaw_comm q (fun i j => applyLaw q (f j i))
  have bc (f : Fin m → Fin m → Fin m → ℝ) : A (fun i j k => f i k j) = A f := by
    apply congrArg (applyLaw q)
    exact funext fun i => applyLaw_comm q (fun j k => f i k j)
  let f (i j k : Fin m) := F ![i, j, k]
  have h1 := ab f
  have h2 := bc f
  have h3 := (ab (fun i j k => f i k j)).trans h2
  have h4 := (bc (fun i j k => f j i k)).trans h1
  have h5 := (ab (fun i j k => f k i j)).trans h4
  simp only [threeOrderSum, applyLaw_add, expand_three]
  unfold A f at h1 h2 h3 h4 h5
  linarith only [h1, h2, h3, h4, h5]

private noncomputable def binaryLaw (i j : Fin m) (a b : ℝ) : Law m :=
  fun x => a * point i x + b * point j x

private lemma binary_valid {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (i j : Fin m) : Valid (binaryLaw i j a b) := by
  refine ⟨fun x => add_nonneg (mul_nonneg ha ((point_valid i).1 x))
    (mul_nonneg hb ((point_valid j).1 x)), ?_⟩
  simp only [binaryLaw, sum_add_distrib, ← mul_sum, (point_valid _).2, mul_one, hab]

private lemma binary_apply (i j : Fin m) (a b : ℝ) (f : Fin m → ℝ) :
    applyLaw (binaryLaw i j a b) f = a * f i + b * f j := by
  simp only [applyLaw, binaryLaw, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  rw [show ∑ x, point i x * f x = f i from applyLaw_point i f,
      show ∑ x, point j x * f x = f j from applyLaw_point j f]

private lemma sq_binary {i j : Fin m} (h : i ≠ j) (a b : ℝ) :
    sqsum (binaryLaw i j a b) = a ^ 2 + b ^ 2 := by
  let q := binaryLaw i j a b
  have e : sqsum q = applyLaw q q := by simp [sqsum, applyLaw, sq]
  rw [e, binary_apply]
  simp [q, binaryLaw, point, h, Ne.symm h, sq]

private lemma disp_binary {i j : Fin m} (h : i ≠ j) {a b : ℝ} (hab : a + b = 1) :
    dispersion (binaryLaw i j a b) = a * b * (a - b) ^ 2 := by
  let q := binaryLaw i j a b
  have e : cubes q = applyLaw q (fun u => q u ^ 2) := by
    simp [cubes, applyLaw, pow_succ']
  unfold dispersion
  rw [sq_binary h, e, binary_apply]
  simp [q, binaryLaw, point, h, Ne.symm h]
  linear_combination -(a ^ 3 + b ^ 3) * hab

private lemma two_classification (hm : 2 ≤ m) (F : Rule m 2)
    (hu : ∀ q, Valid q → sqsum q = freq m ∨ sqsum q = 1 → expected q F ≤ 0)
    (hl : ∀ q, Valid q → sqsum q = (1 + freq m) / 2 → 0 ≤ expected q F) :
    ∀ i j, twoOrderSum F i j = 0 := by
  obtain ⟨hc, hv⟩ := tight_two hm F hu hl
  have hd (i : Fin m) : F ![i, i] = 0 := by
    simpa only [expand_two, applyLaw_point] using hv i
  have hs (i j : Fin m) : 0 ≤ twoOrderSum F i j := by
    by_cases he : i = j
    · subst j
      simp [twoOrderSum, hd]
    let x := Real.sqrt (freq m)
    have hx : x ^ 2 = freq m := Real.sq_sqrt (basic hm).1.le
    have h0 : 0 ≤ x := Real.sqrt_nonneg _
    have h1 : x < 1 := by nlinarith only [hx, (basic hm).2.1, sq_nonneg (x - 1)]
    let a := (1 + x) / 2
    let b := (1 - x) / 2
    have ha : 0 < a := by unfold a; linarith
    have hb : 0 < b := by unfold b; linarith
    have hab : a + b = 1 := by unfold a b; ring
    have hsq : sqsum (binaryLaw i j a b) = (1 + freq m) / 2 := by
      rw [sq_binary he, ← hx]
      unfold a b
      ring
    have h := hl _ (binary_valid ha.le hb.le hab i j) hsq
    simp only [expand_two, binary_apply, hd] at h
    apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb)
    unfold twoOrderSum
    linarith only [h]
  have e := twice_expected (center m) F
  simp only [applyLaw_center, hc, mul_zero] at e
  have h := avg_vanish' hm (fun i => avg_nonneg hm (hs i)) e.le
  exact fun i => avg_vanish' hm (hs i) (h i).le

private lemma mixed_terms (F : Rule m 3)
    (hu : ∀ q, Valid q → expected q F ≤ dispersion q)
    (hp : ∀ i j, expected (pair i j) F = 0) :
    (∀ i, F ![i, i, i] = 0) ∧ ∀ i j, mixed F i j = 0 := by
  have h0 (i : Fin m) : F ![i, i, i] = 0 := by
    have e : pair i i = point i := by funext k; unfold pair; ring
    simpa only [e, expand_three, applyLaw_point] using hp i i
  have hb (i j : Fin m) (a b : ℝ) :
      expected (binaryLaw i j a b) F = a * b * (a * mixed F i j + b * mixed F j i) := by
    simp only [expand_three, binary_apply, h0, mixed]
    ring
  have hc (i j : Fin m) : mixed F i j + mixed F j i = 0 := by
    have e : pair i j = binaryLaw i j (1 / 2) (1 / 2) := by
      funext u
      unfold pair binaryLaw
      ring
    have hs := hp i j
    rw [e, hb] at hs
    linarith only [hs]
  have hn (i j : Fin m) : mixed F i j ≤ 0 := by
    by_cases h : i = j
    · subst j
      simp [mixed, h0]
    by_contra! hy
    let t := min (mixed F i j / 2) (1 / 2)
    have ht : 0 < t := lt_min (by linarith) (by norm_num)
    have ht' : t ≤ 1 / 2 := min_le_right _ _
    have ht'' : t ≤ mixed F i j / 2 := min_le_left _ _
    let a := (1 + t) / 2
    let b := (1 - t) / 2
    have ha : 0 < a := by unfold a; linarith
    have hb' : 0 < b := by unfold b; linarith
    have hab : a + b = 1 := by unfold a b; ring
    have ht₀ : a - b = t := by unfold a b; ring
    have hx := hu _ (binary_valid ha.le hb'.le hab i j)
    rw [hb, disp_binary h hab] at hx
    have hs := (mul_le_mul_iff_right₀ (mul_pos ha hb')).mp hx
    have hm' : (a - b) * mixed F i j ≤ (a - b) ^ 2 := by
      linear_combination hs - b * hc i j
    rw [ht₀, sq] at hm'
    linarith only [ht, ht'', (mul_le_mul_iff_right₀ ht).mp hm']
  exact ⟨h0, fun i j => by linarith only [hn i j, hn j i, hc i j]⟩

private noncomputable def onThree (i j k : Fin m) : Law m :=
  binaryLaw i j (1 / 3) (1 / 3) + (1 / 3 : ℝ) • point k

private lemma three_apply (i j k : Fin m) (f : Fin m → ℝ) :
    applyLaw (onThree i j k) f = (f i + f j + f k) / 3 := by
  have ht : applyLaw (onThree i j k) f = applyLaw (binaryLaw i j (1 / 3) (1 / 3)) f +
      (1 / 3) * applyLaw (point k) f := by
    simp only [applyLaw, onThree, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_assoc, sum_add_distrib, mul_sum]
  rw [ht, binary_apply, applyLaw_point]
  ring

private lemma three_flat {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Valid (onThree i j k) ∧ dispersion (onThree i j k) = 0 := by
  have hf (u : Fin m) : onThree i j k u = 0 ∨ onThree i j k u = 1 / 3 := by
    by_cases hi : i = u
    · subst u
      simp [onThree, binaryLaw, point, hij.symm, hik.symm]
    by_cases hj : j = u
    · subst u
      simp [onThree, binaryLaw, point, hi, hjk.symm]
    by_cases hk : k = u <;> simp [onThree, binaryLaw, point, hi, hj, hk]
  have hv : Valid (onThree i j k) := by
    constructor
    · intro u
      rcases hf u with h | h <;> norm_num [h]
    have h := three_apply i j k (fun _ => 1)
    norm_num [applyLaw] at h
    exact h
  exact ⟨hv, flat_dispersion hv (1 / 3) hf⟩

private lemma three_classification (hm : 2 ≤ m) (F : Rule m 3)
    (hu : ∀ q, Valid q → expected q F ≤ dispersion q)
    (hl : ∀ i, 0 ≤ expected (spike (criticalContrast m) i) F) :
    ∀ i j k, threeOrderSum F i j k = 0 := by
  obtain ⟨hc, hp⟩ := tight_three hm F hu hl
  obtain ⟨h0, h1⟩ := mixed_terms F hu hp
  unfold mixed at h1
  have hs (i j k : Fin m) : threeOrderSum F i j k ≤ 0 := by
    by_cases hij : i = j
    · subst j
      unfold threeOrderSum
      linear_combination 2 * (h1 i k).le
    by_cases hik : i = k
    · subst k
      unfold threeOrderSum
      linear_combination 2 * (h1 i j).le
    by_cases hjk : j = k
    · subst k
      unfold threeOrderSum
      linear_combination 2 * (h1 j i).le
    obtain ⟨hv, hd⟩ := three_flat hij hik hjk
    have h := (hu _ hv).trans_eq hd
    simp only [expand_three, three_apply, h0] at h
    unfold threeOrderSum
    have hg := h1
    linear_combination 27 * h - hg i j - hg j i - hg i k - hg k i - hg j k - hg k j
  have he := six_expected (center m) F
  simp only [applyLaw_center, hc, mul_zero] at he
  have h2 (i j) := avg_nonpos hm (hs i j)
  have h3 (i) := avg_nonpos hm (h2 i)
  have h4 := avg_vanish hm h3 he.ge
  have h5 (i) := avg_vanish hm (h2 i) (h4 i).ge
  exact fun i j => avg_vanish hm (hs i j) (h5 i j).ge

private lemma classify_two (hm : 2 ≤ m) (T : Rule m 2)
    (h : ∀ q, Valid q → |collisionVarianceBias q T| ≤ twoDrawBias m) :
    ∀ i j, twoOrderSum (fun x => T x - twoDrawReport m x) i j = 0 := by
  apply two_classification hm
  · intro q hq hQ
    rw [change_bias hq, bias_two hq]
    have hu := (abs_le.mp (h q hq)).2
    rcases hQ with eq | eq <;> rw [eq] <;> simpa using sub_nonpos.mpr hu
  intro q hq hQ
  rw [change_bias hq, bias_two hq, hQ]
  have hl := (abs_le.mp (h q hq)).1
  change -((1 - freq m) ^ 2 / 8) ≤ _ at hl
  change 0 ≤ _ - ((1 - freq m) ^ 2 / 8 - _)
  linarith only [hl]

private lemma classify_three (hm : 2 ≤ m) (T : Rule m 3)
    (h : ∀ q, Valid q → |collisionVarianceBias q T| ≤ threeDrawBias m) :
    ∀ i j k, threeOrderSum (fun x => T x - threeDrawReport m x) i j k = 0 := by
  apply three_classification hm
  · intro q hq
    rw [change_bias hq, bias_three hq]
    linarith only [(abs_le.mp (h q hq)).2]
  intro i
  let z := criticalContrast m
  have hz : z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (by norm_num) (peak hm).1.1, (peak hm).1.2⟩
  have hs := spike_valid hm hz i
  rw [change_bias hs, bias_three hs, dispersion_spike hm hz i]
  have hl := (abs_le.mp (h _ hs)).1
  change -(profile (freq m) z / 2) ≤ _ at hl
  change 0 ≤ _ - (profile (freq m) z / 2 - _)
  linarith only [hl]

private lemma pair_zero {F : Rule m 2} (h : ∀ i j, twoOrderSum F i j = 0)
    (q : Law m) : expected q F = 0 := by
  have e := twice_expected q F
  simp only [h, applyLaw, mul_zero, sum_const_zero] at e
  linarith only [e]

private lemma triple_zero {F : Rule m 3} (h : ∀ i j k, threeOrderSum F i j k = 0)
    (q : Law m) : expected q F = 0 := by
  have e := six_expected q F
  simp only [h, applyLaw, mul_zero, sum_const_zero] at e
  linarith only [e]

/-- Exactly the optimal two-draw reports. For each unordered pair the two deviations
sum to zero, including when both observations carry the same label. -/
theorem optimal_two_iff (m : ℕ) (hm : 2 ≤ m) (T : (Fin 2 → Fin m) → ℝ) :
    (∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      |collisionVarianceBias q T| ≤ twoDrawBias m) ↔
      ∀ i j, twoOrderSum (fun x => T x - twoDrawReport m x) i j = 0 := by
  constructor
  · exact fun h => classify_two hm T (fun q hq => h q hq.1 hq.2)
  intro h q h0 h1
  have hq : Valid q := ⟨h0, h1⟩
  have e := pair_zero h q
  rw [change_bias hq] at e
  rw [sub_eq_zero.mp e]
  exact upper_two hm hq

/-- Exactly the optimal three-draw reports. Each of the six position permutations
is counted even for triples with repeated labels. -/
theorem optimal_three_iff (m : ℕ) (hm : 2 ≤ m) (T : (Fin 3 → Fin m) → ℝ) :
    (∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      |collisionVarianceBias q T| ≤ threeDrawBias m) ↔
      ∀ i j k, threeOrderSum (fun x => T x - threeDrawReport m x) i j k = 0 := by
  constructor
  · exact fun h => classify_three hm T (fun q hq => h q hq.1 hq.2)
  intro h q h0 h1
  have hq : Valid q := ⟨h0, h1⟩
  have e := triple_zero h q
  rw [change_bias hq] at e
  rw [sub_eq_zero.mp e]
  exact upper_three hm hq

/-- Every optimal ordered two-draw report has the same expectation at every law. -/
theorem optimal_two_expectation (m : ℕ) (hm : 2 ≤ m) (T : (Fin 2 → Fin m) → ℝ)
    (ht : ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      |collisionVarianceBias q T| ≤ twoDrawBias m)
    (q : Fin m → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) :
    (∫ x, T x ∂(Measure.pi fun _ : Fin 2 => categorical q)) =
      ∫ x, twoDrawReport m x ∂(Measure.pi fun _ : Fin 2 => categorical q) := by
  have hq : Valid q := ⟨h0, h1⟩
  have e := pair_zero ((optimal_two_iff m hm T).mp ht) q
  rw [change_bias hq, collisionVarianceBias, collisionVarianceBias,
    sub_sub_sub_cancel_right] at e
  exact sub_eq_zero.mp e

/-- Every optimal ordered three-draw report has the same expectation at every law. -/
theorem optimal_three_expectation (m : ℕ) (hm : 2 ≤ m) (T : (Fin 3 → Fin m) → ℝ)
    (ht : ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      |collisionVarianceBias q T| ≤ threeDrawBias m)
    (q : Fin m → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) :
    (∫ x, T x ∂(Measure.pi fun _ : Fin 3 => categorical q)) =
      ∫ x, threeDrawReport m x ∂(Measure.pi fun _ : Fin 3 => categorical q) := by
  have hq : Valid q := ⟨h0, h1⟩
  have e := triple_zero ((optimal_three_iff m hm T).mp ht) q
  rw [change_bias hq, collisionVarianceBias, collisionVarianceBias,
    sub_sub_sub_cancel_right] at e
  exact sub_eq_zero.mp e

/-! ### Uniqueness within the class of reports invariant under position swaps -/

private lemma swap_two (m : ℕ) (i j : Fin m) :
    twoDrawReport m ![i, j] = twoDrawReport m ![j, i] := by
  have h (a : Fin m) :
      (categoricalCounts ![i, j] a : ℝ) = (categoricalCounts ![j, i] a : ℝ) := by
    simp only [categoricalCounts, natCast_card_filter, Fin.sum_univ_two]
    exact add_comm _ _
  simp only [twoDrawReport, simpsonEstimate, h]

private lemma perm_three {u v : Fin 3 → Fin m}
    (hc : ∀ a, (categoricalCounts u a : ℝ) = (categoricalCounts v a : ℝ))
    (ht : ∀ a, u = (fun _ => a) ↔ v = (fun _ => a)) :
    threeDrawReport m u = threeDrawReport m v := by
  have e : constantDraw u = constantDraw v := by
    apply sum_congr rfl
    intro i _
    exact if_congr (ht i) rfl rfl
  simp only [threeDrawReport, e, simpsonEstimate, hc]

private lemma swap_first (m : ℕ) (i j k : Fin m) :
    threeDrawReport m ![i, j, k] = threeDrawReport m ![j, i, k] := by
  apply perm_three
  · intro a
    simp only [categoricalCounts, natCast_card_filter, Fin.sum_univ_three]
    exact congrArg (· + _) (add_comm _ _)
  intro a
  simp [funext_iff, Fin.forall_fin_succ, and_left_comm]

private lemma swap_last (m : ℕ) (i j k : Fin m) :
    threeDrawReport m ![i, j, k] = threeDrawReport m ![i, k, j] := by
  apply perm_three
  · intro a
    simp only [categoricalCounts, natCast_card_filter, Fin.sum_univ_three]
    exact add_right_comm _ _ _
  intro a
  simp [funext_iff, Fin.forall_fin_succ, and_comm]

private lemma count_six (F : Rule m 3)
    (h₁ : ∀ i j k, F ![i, j, k] = F ![j, i, k])
    (h₂ : ∀ i j k, F ![i, j, k] = F ![i, k, j]) (i j k : Fin m) :
    threeOrderSum F i j k = 6 * F ![i, j, k] := by
  unfold threeOrderSum
  rw [← h₁ j k i, ← h₂ j i k, ← h₁ i j k, ← h₁ i k j, ← h₂ i j k]
  ring

/-- Among reports unchanged by a position swap the optimizer is pointwise unique. -/
theorem symmetric_two_optimal_iff (m : ℕ) (hm : 2 ≤ m) (T : (Fin 2 → Fin m) → ℝ)
    (ht : ∀ i j, T ![i, j] = T ![j, i]) :
    (∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      |collisionVarianceBias q T| ≤ twoDrawBias m) ↔ T = twoDrawReport m := by
  constructor
  · intro h
    have hf := (optimal_two_iff m hm T).mp h
    funext x
    let i := x 0
    let j := x 1
    have he : x = ![i, j] := by funext a; fin_cases a <;> rfl
    have hu := hf i j
    unfold twoOrderSum at hu
    rw [he]
    linarith only [hu, ht i j, swap_two m i j]
  rintro rfl q h0 h1
  exact upper_two hm (q := q) ⟨h0, h1⟩

/-- Invariance under both adjacent swaps suffices for pointwise uniqueness for three draws. -/
theorem symmetric_three_optimal_iff (m : ℕ) (hm : 2 ≤ m) (T : (Fin 3 → Fin m) → ℝ)
    (ht : ∀ i j k, T ![i, j, k] = T ![j, i, k])
    (hs : ∀ i j k, T ![i, j, k] = T ![i, k, j]) :
    (∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      |collisionVarianceBias q T| ≤ threeDrawBias m) ↔ T = threeDrawReport m := by
  constructor
  · intro h
    have hf := (optimal_three_iff m hm T).mp h
    funext x
    let i := x 0
    let j := x 1
    let k := x 2
    have he : x = ![i, j, k] := by funext a; fin_cases a <;> rfl
    have hu := hf i j k
    rw [count_six _ (fun a b c => congrArg₂ (· - ·) (ht a b c) (swap_first m a b c))
        (fun a b c => congrArg₂ (· - ·) (hs a b c) (swap_last m a b c))] at hu
    rw [he]
    linarith only [hu]
  rintro rfl q h0 h1
  exact upper_three hm (q := q) ⟨h0, h1⟩

end StatLean.ComputationalStatistics.SmallSample
