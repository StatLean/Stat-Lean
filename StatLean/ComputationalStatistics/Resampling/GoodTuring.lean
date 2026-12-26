import StatLean.ComputationalStatistics.Resampling.CategoricalCounts
import StatLean.ComputationalStatistics.Core.EmpiricalMeasure
import StatLean.ComputationalStatistics.ForMathlib.PiMarginal
import StatLean.ComputationalStatistics.ForMathlib.PiMoments
/-!
# Good–Turing estimation of missing mass

For independent categorical draws, the target is the total probability of all
unobserved labels, a random function of the sample. The Good–Turing estimate
uses only the number of singletons and the sample size. We compute the mean
error and the exact squared-error risk, then show that the largest risk
multiplied by sample size, over all finite laws and positive sizes, is 5/4.

Rajaraman, Thangaraj and Suresh, *Minimax Risk for Missing Mass Estimation*,
arXiv:1705.05006v1, p. 1, (1) and §I-A, give the definitions. Their p. 2, §II-A,
(3) and the ensuing joint occupancy formulas motivate the risk decomposition.
The simplification and sharp uniform bound below are derived here. The bound
concerns this particular estimator and makes no minimax claim.
-/

open MeasureTheory Finset

namespace StatLean.ComputationalStatistics

variable {m n : ℕ} {q : Fin m → ℝ}

/-- Total probability of the labels absent from the sample. -/
noncomputable def missingMass (q : Fin m → ℝ) (x : Fin n → Fin m) : ℝ :=
  ∑ i, q i * (if categoricalCounts x i = 0 then 1 else 0)

/-- Good–Turing estimate of missing mass, the number of singletons divided by sample size. -/
noncomputable def goodTuring (x : Fin n → Fin m) : ℝ :=
  (∑ i, if categoricalCounts x i = 1 then (1 : ℝ) else 0) / n

/-! ### Occupancy probabilities by conditioning on the first draw -/

local notation "𝒫[" q ", " n "]" => Measure.pi (fun _ : Fin n => categorical q)

private lemma counts_cons (c : Fin m) (x : Fin n → Fin m) (i : Fin m) :
    categoricalCounts (Fin.cons c x) i = categoricalCounts x i + if c = i then 1 else 0 := by
  simp only [categoricalCounts, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

section Occupancy

variable (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)

include hq0 hq1

private lemma integral_cons (f : (Fin (n + 1) → Fin m) → ℝ) :
    ∫ x, f x ∂𝒫[q, n + 1] = ∑ c, q c * ∫ x, f (Fin.cons c x) ∂𝒫[q, n] := by
  have := isProbabilityMeasure_categorical hq0 hq1
  let g := fun y : Fin m × (Fin n → Fin m) => f (Fin.cons y.1 y.2)
  rw [← integral_categorical (fun c => ∫ x, f (Fin.cons c x) ∂𝒫[q, n]) hq0]
  change _ = ∫ c, ∫ x, g (c, x) ∂𝒫[q, n] ∂categorical q
  rw [← integral_prod g Integrable.of_finite,
    ← pi_map_deleteSplit (P := categorical q) (n := n) 0,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp only [g, Fin.succAbove_zero]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => congrArg f (Fin.cons_self_tail x).symm

private lemma one_step (i : Fin m) (f : ℕ → ℝ) :
    ∫ x, f (categoricalCounts x i) ∂𝒫[q, n + 1] =
      q i * (∫ x, f (categoricalCounts x i + 1) ∂𝒫[q, n]) +
        (1 - q i) * ∫ x, f (categoricalCounts x i) ∂𝒫[q, n] := by
  rw [integral_cons hq0 hq1]
  let a := ∫ x, f (categoricalCounts x i + 1) ∂𝒫[q, n]
  let b := ∫ x, f (categoricalCounts x i) ∂𝒫[q, n]
  have h (c : Fin m) : ∫ x, f (categoricalCounts (Fin.cons c x) i) ∂𝒫[q, n] =
      (if c = i then a - b else 0) + b := by
    by_cases hc : c = i <;> simp [counts_cons, hc, a, b]
  simp_rw [h, mul_add, mul_ite, mul_zero]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul, hq1]
  unfold a b
  ring

private lemma pair_step {i j : Fin m} (hij : i ≠ j) (f : ℕ → ℕ → ℝ) :
    ∫ x, f (categoricalCounts x i) (categoricalCounts x j) ∂𝒫[q, n + 1] =
      q i * (∫ x, f (categoricalCounts x i + 1) (categoricalCounts x j) ∂𝒫[q, n]) +
      q j * (∫ x, f (categoricalCounts x i) (categoricalCounts x j + 1) ∂𝒫[q, n]) +
      (1 - (q i + q j)) * ∫ x, f (categoricalCounts x i) (categoricalCounts x j) ∂𝒫[q, n] := by
  rw [integral_cons hq0 hq1]
  let a := ∫ x, f (categoricalCounts x i + 1) (categoricalCounts x j) ∂𝒫[q, n]
  let b := ∫ x, f (categoricalCounts x i) (categoricalCounts x j + 1) ∂𝒫[q, n]
  let d := ∫ x, f (categoricalCounts x i) (categoricalCounts x j) ∂𝒫[q, n]
  have h (c : Fin m) :
      ∫ x, f (categoricalCounts (Fin.cons c x) i) (categoricalCounts (Fin.cons c x) j)
        ∂𝒫[q, n] = (if c = i then a - d else 0) + (if c = j then b - d else 0) + d := by
    by_cases hi : c = i
    · subst c
      simp [counts_cons, hij, a, d]
    by_cases hj : c = j <;> simp [counts_cons, hi, hj, b, d, hij.symm]
  simp_rw [h, mul_add, mul_ite, mul_zero]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul, hq1]
  unfold a b d
  ring

private lemma prob_zero (i : Fin m) :
    ∫ x, (if categoricalCounts x i = 0 then (1 : ℝ) else 0) ∂𝒫[q, n] = (1 - q i) ^ n := by
  have := isProbabilityMeasure_categorical hq0 hq1
  induction n with
  | zero => simp [categoricalCounts]
  | succ n ih =>
    rw [one_step hq0 hq1 i (fun a => if a = 0 then (1 : ℝ) else 0)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, integral_zero, ih, pow_succ]
    ring

private lemma prob_one (i : Fin m) :
    ∫ x, (if categoricalCounts x i = 1 then (1 : ℝ) else 0) ∂𝒫[q, n + 1] =
      (n + 1 : ℝ) * q i * (1 - q i) ^ n := by
  have := isProbabilityMeasure_categorical hq0 hq1
  induction n with
  | zero =>
    rw [one_step hq0 hq1 i (fun a => if a = 1 then (1 : ℝ) else 0)]
    simp [categoricalCounts]
  | succ n ih =>
    rw [one_step hq0 hq1 i (fun a => if a = 1 then (1 : ℝ) else 0)]
    simp only [Nat.add_eq_right, prob_zero hq0 hq1, ih, Nat.cast_succ, pow_succ]
    ring

private lemma prob_zero_zero {i j : Fin m} (hij : i ≠ j) :
    ∫ x, (if categoricalCounts x i = 0 then (1 : ℝ) else 0) *
      (if categoricalCounts x j = 0 then 1 else 0) ∂𝒫[q, n] = (1 - (q i + q j)) ^ n := by
  have := isProbabilityMeasure_categorical hq0 hq1
  induction n with
  | zero => simp [categoricalCounts]
  | succ n ih =>
    rw [pair_step hq0 hq1 hij (fun a b =>
      (if a = 0 then (1 : ℝ) else 0) * (if b = 0 then 1 else 0))]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, mul_zero, integral_zero, ih, pow_succ]
    ring

private lemma prob_one_zero {i j : Fin m} (hij : i ≠ j) :
    ∫ x, (if categoricalCounts x i = 1 then (1 : ℝ) else 0) *
      (if categoricalCounts x j = 0 then 1 else 0) ∂𝒫[q, n + 1] =
      (n + 1 : ℝ) * q i * (1 - (q i + q j)) ^ n := by
  have := isProbabilityMeasure_categorical hq0 hq1
  induction n with
  | zero =>
    rw [pair_step hq0 hq1 hij (fun a b =>
      (if a = 1 then (1 : ℝ) else 0) * (if b = 0 then 1 else 0))]
    simp [categoricalCounts]
  | succ n ih =>
    rw [pair_step hq0 hq1 hij (fun a b =>
      (if a = 1 then (1 : ℝ) else 0) * (if b = 0 then 1 else 0))]
    simp only [Nat.add_eq_right, Nat.succ_ne_zero, ↓reduceIte, mul_zero, integral_zero,
      prob_zero_zero hq0 hq1 hij, ih, Nat.cast_succ, pow_succ]
    ring

private lemma prob_zero_one {i j : Fin m} (hij : i ≠ j) :
    ∫ x, (if categoricalCounts x i = 0 then (1 : ℝ) else 0) *
      (if categoricalCounts x j = 1 then 1 else 0) ∂𝒫[q, n + 1] =
      (n + 1 : ℝ) * q j * (1 - (q i + q j)) ^ n := by
  rw [add_comm (q i), ← prob_one_zero hq0 hq1 hij.symm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => mul_comm _ _

private lemma prob_one_one {i j : Fin m} (hij : i ≠ j) :
    ∫ x, (if categoricalCounts x i = 1 then (1 : ℝ) else 0) *
      (if categoricalCounts x j = 1 then 1 else 0) ∂𝒫[q, n + 2] =
      (n + 2 : ℝ) * (n + 1 : ℝ) * q i * q j * (1 - (q i + q j)) ^ n := by
  have := isProbabilityMeasure_categorical hq0 hq1
  induction n with
  | zero =>
    rw [pair_step hq0 hq1 hij (fun a b =>
      (if a = 1 then (1 : ℝ) else 0) * (if b = 1 then 1 else 0))]
    simp only [Nat.add_eq_right, prob_zero_one hq0 hq1 hij, prob_one_zero hq0 hq1 hij]
    rw [pair_step hq0 hq1 hij (fun a b =>
        (if a = 1 then (1 : ℝ) else 0) * (if b = 1 then 1 else 0))]
    simp [categoricalCounts]
    ring
  | succ n ih =>
    rw [pair_step hq0 hq1 hij (fun a b =>
      (if a = 1 then (1 : ℝ) else 0) * (if b = 1 then 1 else 0))]
    simp only [Nat.add_eq_right, prob_zero_one hq0 hq1 hij, prob_one_zero hq0 hq1 hij,
      ih, Nat.cast_succ, pow_succ]
    ring

end Occupancy

/-! ### From joint probabilities to the risk -/

/-- Contribution of a label to the error multiplied by the sample size. -/
private noncomputable def labelError (q : Fin m → ℝ) (i : Fin m) (x : Fin n → Fin m) : ℝ :=
  (if categoricalCounts x i = 1 then 1 else 0) -
    n * q i * (if categoricalCounts x i = 0 then 1 else 0)

private lemma scaled_error (hn : 1 ≤ n) (x : Fin n → Fin m) :
    n * (goodTuring x - missingMass q x) = ∑ i, labelError q i x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [labelError, goodTuring, missingMass, mul_sub, mul_div_cancel₀ _ hn', mul_sum,
    sum_sub_distrib, mul_assoc]

/-- Expected signed error of Good–Turing estimation. The target is the random missing mass.
This follows by subtracting the probabilities of the singleton and empty events with their
respective weights (Rajaraman et al., §I-A). -/
theorem integral_goodTuring_sub_missingMass
    -- USER-INPUT: nonnegative masses (Rajaraman et al., §I).
    (hq0 : ∀ i, 0 ≤ q i)
    -- USER-INPUT: unit mass (Rajaraman et al., §I).
    (hq1 : ∑ i, q i = 1)
    -- USER-INPUT: the sample is nonempty.
    (hn : 1 ≤ n) :
    ∫ x, goodTuring x - missingMass q x
      ∂(Measure.pi fun _ : Fin n => categorical q) =
      ∑ i, q i ^ 2 * (1 - q i) ^ (n - 1) := by
  have := isProbabilityMeasure_categorical hq0 hq1
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  rw [← integral_const_mul, mul_sum]
  simp_rw [scaled_error hn]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold labelError
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    prob_zero hq0 hq1, prob_one hq0 hq1, Nat.add_sub_cancel, pow_succ, Nat.cast_succ]
  ring

private lemma diagonal_term (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hn : 1 ≤ n)
    (i : Fin m) :
    ∫ x, labelError q i x * labelError q i x ∂𝒫[q, n] =
      n * (q i * ((1 - q i) ^ (n - 1) + n * q i * (1 - q i) ^ n)) := by
  have := isProbabilityMeasure_categorical hq0 hq1
  have h (x : Fin n → Fin m) :
      labelError q i x * labelError q i x =
        (if categoricalCounts x i = 1 then (1 : ℝ) else 0) +
        (n * q i) ^ 2 * (if categoricalCounts x i = 0 then 1 else 0) := by
    by_cases h0 : categoricalCounts x i = 0
    · simp [labelError, h0, sq]
    by_cases h1 : categoricalCounts x i = 1 <;> simp [labelError, h0, h1]
  simp_rw [h]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    prob_one hq0 hq1, prob_zero hq0 hq1, Nat.add_sub_cancel, Nat.cast_succ]
  ring

private lemma off_diagonal_term (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hn : 2 ≤ n) {i j : Fin m} (hij : i ≠ j) :
    ∫ x, labelError q i x * labelError q j x ∂𝒫[q, n] =
      n * (q i * q j * (n * (q i + q j) ^ 2 - 1) * (1 - (q i + q j)) ^ (n - 2)) := by
  have := isProbabilityMeasure_categorical hq0 hq1
  have h (x : Fin n → Fin m) :
      labelError q i x * labelError q j x =
        (if categoricalCounts x i = 1 then (1 : ℝ) else 0) *
          (if categoricalCounts x j = 1 then 1 else 0) -
        n * q i * ((if categoricalCounts x i = 0 then 1 else 0) *
          (if categoricalCounts x j = 1 then 1 else 0)) -
        n * q j * ((if categoricalCounts x i = 1 then 1 else 0) *
          (if categoricalCounts x j = 0 then 1 else 0)) +
        n * q i * (n * q j) * ((if categoricalCounts x i = 0 then 1 else 0) *
          (if categoricalCounts x j = 0 then 1 else 0)) := by
    unfold labelError
    ring
  simp_rw [h]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const_mul]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [prob_one_one hq0 hq1 hij, prob_zero_one hq0 hq1 hij, prob_one_zero hq0 hq1 hij,
    prob_zero_zero hq0 hq1 hij, Nat.add_sub_cancel]
  simp only [Nat.cast_succ, pow_succ]
  ring

/-- Exact mean squared error multiplied by sample size. The second sum uses ordered
pairs of distinct labels. This simplifies the joint occupancy expansion of Rajaraman,
Thangaraj and Suresh, §II-A, (3) and the following displays. -/
theorem integral_sq_goodTuring_sub_missingMass
    -- USER-INPUT: nonnegative masses (Rajaraman et al., §I).
    (hq0 : ∀ i, 0 ≤ q i)
    -- USER-INPUT: unit mass (Rajaraman et al., §I).
    (hq1 : ∑ i, q i = 1)
    -- USER-INPUT: at least two draws for paired singletons.
    (hn : 2 ≤ n) :
    n * (∫ x, (goodTuring x - missingMass q x) ^ 2
      ∂(Measure.pi fun _ : Fin n => categorical q)) =
      (∑ i, q i * ((1 - q i) ^ (n - 1) +
        n * q i * (1 - q i) ^ n)) +
        ∑ i, ∑ j ∈ univ.erase i,
          q i * q j * (n * (q i + q j) ^ 2 - 1) *
            (1 - (q i + q j)) ^ (n - 2) := by
  have := isProbabilityMeasure_categorical hq0 hq1
  have hn' : 1 ≤ n := by omega
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  rw [← mul_assoc, ← sq, ← integral_const_mul, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  have hs (x : Fin n → Fin m) :
      (n : ℝ) ^ 2 * (goodTuring x - missingMass q x) ^ 2 =
        ∑ i, ∑ j, labelError q i x * labelError q j x := by
    rw [← mul_pow, scaled_error hn', sq, sum_mul_sum]
  simp_rw [hs]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite,
    ← add_sum_erase _ _ (mem_univ i), diagonal_term hq0 hq1 hn', mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  exact off_diagonal_term hq0 hq1 hn (ne_of_mem_erase hj).symm

/-! ### Bounds for three or more draws -/

private lemma diag_bound (k : ℕ) {x : ℝ} (hx : x ≤ 1) :
    (1 - x) ^ (k + 2) + (k + 3 : ℝ) * x * (1 - x) ^ (k + 3) ≤ 21 / 20 := by
  have hr : 0 ≤ 1 - x := sub_nonneg.mpr hx
  induction k with
  | zero =>
    norm_num
    rcases le_total x (1 / 3) with h | h
    · have h1 := mul_nonneg (sq_nonneg x) (show 0 ≤ 3 - 9 * x by linarith)
      linarith only [h1, sq_nonneg (x ^ 2), sq_nonneg (10 * x - 1)]
    · calc
        _ = (1 - x) ^ 2 * (1 + 3 * x * (1 - x)) := by ring
        _ ≤ 4 / 9 * (7 / 4) := by
          apply mul_le_mul _ _ (by positivity) (by norm_num)
          · nlinarith
          · nlinarith [sq_nonneg (2 * x - 1)]
        _ ≤ _ := by norm_num
  | succ k ih =>
    refine le_trans ?_ ih
    have h := mul_nonneg (mul_nonneg (pow_nonneg hr (k + 2)) (sq_nonneg x))
      (show 0 ≤ 1 + (k + 4 : ℝ) * (1 - x) by positivity)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h ⊢
    linarith only [h]

private lemma pair_bound (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((k + 3 : ℝ) * t ^ 2 - 1) * (1 - t) ^ (k + 1) ≤ 1 / 5 := by
  have hr : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  induction k with
  | zero =>
    norm_num
    have h := mul_nonneg (sq_nonneg (t - 4 / 5)) (show 0 ≤ 3 * t + 9 / 5 by positivity)
    linarith only [h, ht']
  | succ k ih =>
    have h : t * (1 - t) ^ (k + 2) ≤ 1 / 5 := by
      calc
        _ ≤ t * (1 - t) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr (by linarith) (by omega)) ht
        _ ≤ 1 / 5 := by
          have h := mul_nonneg (show 0 ≤ 4 / 3 - t by linarith) (sq_nonneg (t - 1 / 3))
          linarith only [h]
    rw [Nat.cast_succ]
    calc
      _ = (1 - t) * (((k + 3 : ℝ) * t ^ 2 - 1) * (1 - t) ^ (k + 1)) +
          t * (t * (1 - t) ^ (k + 2)) := by ring
      _ ≤ (1 - t) * (1 / 5) + t * (1 / 5) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hr) (mul_le_mul_of_nonneg_left h ht)
      _ = _ := by ring

private lemma pair_mass_le_one (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    {i j : Fin m} (hj : j ∈ univ.erase i) : q i + q j ≤ 1 := by
  have h := single_le_sum (s := univ.erase i) (f := q) (fun a _ => hq0 a) hj
  rw [sum_erase_eq_sub (mem_univ i), hq1] at h
  linarith

private lemma risk_bound_large (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hn : 3 ≤ n) :
    n * (∫ x, (goodTuring x - missingMass q x) ^ 2 ∂𝒫[q, n]) ≤ 5 / 4 := by
  rw [integral_sq_goodTuring_sub_missingMass hq0 hq1 (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hx (i : Fin m) : q i ≤ 1 :=
    (single_le_sum (f := q) (fun a _ => hq0 a) (mem_univ i)).trans_eq hq1
  have hsum (c : ℝ) : ∑ i, q i * c = c := by rw [← sum_mul, hq1, one_mul]
  refine le_trans (b := (∑ i, q i * (21 / 20)) + ∑ i, q i * (1 / 5)) ?_ ?_
  · refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun i _ => ?_)
    · apply mul_le_mul_of_nonneg_left _ (hq0 i)
      rw [show k + 3 - 1 = k + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
      exact diag_bound k (hx i)
    · calc
        _ ≤ ∑ j ∈ univ.erase i, q i * q j * (1 / 5) := by
          refine sum_le_sum fun j hj => ?_
          rw [mul_assoc (q i * q j)]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hq0 i) (hq0 j))
          rw [show k + 3 - 2 = k + 1 by omega, Nat.cast_add, Nat.cast_ofNat]
          exact pair_bound k (add_nonneg (hq0 i) (hq0 j)) (pair_mass_le_one hq0 hq1 hj)
        _ ≤ ∑ j, q i * q j * (1 / 5) := by
          refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => ?_
          exact mul_nonneg (mul_nonneg (hq0 i) (hq0 j)) (by norm_num)
        _ = q i * (1 / 5) := by rw [← sum_mul, ← mul_sum, hq1, mul_one]
  · rw [hsum, hsum]
    norm_num

/-! ### The two small sample sizes -/

private lemma risk_one (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    ∫ x, (goodTuring x - missingMass q x) ^ 2 ∂𝒫[q, 1] = ∑ i, q i ^ 3 := by
  have := isProbabilityMeasure_categorical hq0 hq1
  rw [integral_cons hq0 hq1]
  refine sum_congr rfl fun i _ => ?_
  have err (x : Fin 0 → Fin m) :
      goodTuring (Fin.cons i x) - missingMass q (Fin.cons i x) = q i := by
    have hc (j : Fin m) : categoricalCounts (Fin.cons i x) j = if i = j then 1 else 0 := by
      rw [counts_cons]
      simp [categoricalCounts]
    have hg : goodTuring (Fin.cons i x) = 1 := by simp [goodTuring, hc]
    rw [hg, missingMass, ← add_sum_erase _ _ (mem_univ i)]
    have he : ∀ j ∈ univ.erase i,
        q j * (if categoricalCounts (Fin.cons i x) j = 0 then (1 : ℝ) else 0) = q j := by
      intro j hj
      simp [hc, (ne_of_mem_erase hj).symm]
    rw [sum_congr rfl he, sum_erase_eq_sub (mem_univ i), hq1]
    simp [hc]
  simp_rw [err]
  rw [integral_const, probReal_univ, one_smul]
  ring

-- Combining the contributions for two draws cancels the third powers after summation.
private lemma risk_two (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    2 * (∫ x, (goodTuring x - missingMass q x) ^ 2 ∂𝒫[q, 2]) =
      2 * (∑ i, q i ^ 2) + 4 * (∑ i, q i ^ 2) ^ 2 - 6 * ∑ i, q i ^ 4 := by
  have h := integral_sq_goodTuring_sub_missingMass hq0 hq1 (le_refl 2)
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_zero, pow_one, mul_one] at h
  rw [h, ← sum_add_distrib]
  have expand (x y : ℝ) :
      x * y * (2 * (x + y) ^ 2 - 1) = (2 * x ^ 3 - x) * y +
        4 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 := by ring
  calc
    _ = ∑ i, (2 * q i ^ 2 + 4 * q i ^ 2 * (∑ j, q j ^ 2) - 6 * q i ^ 4 +
          (2 * q i * (∑ j, q j ^ 3) - 2 * q i ^ 3)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_erase_eq_sub (mem_univ i)]
      simp_rw [expand, sum_add_distrib, ← mul_sum, hq1]
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hq1]
      ring

private lemma off_sum (p : Fin m → ℝ) :
    (∑ i, p i) ^ 2 - ∑ i, p i ^ 2 = ∑ i, ∑ j ∈ univ.erase i, p i * p j := by
  simp only [sum_erase_eq_sub (mem_univ _), ← mul_sum, sum_sub_distrib, ← sum_mul, sq]

-- The off-diagonal sum of squared probabilities has two complementary bounds.
private lemma risk_bound_two (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    2 * (∫ x, (goodTuring x - missingMass q x) ^ 2 ∂𝒫[q, 2]) ≤ 5 / 4 := by
  let s := ∑ i, q i ^ 2
  have hs : s ^ 2 ≤ ∑ i, q i ^ 3 := by
    have h := sum_nonneg (s := univ)
      (fun i _ => mul_nonneg (hq0 i) (sq_nonneg (q i - s)))
    have e (x : ℝ) : x * (x - s) ^ 2 = x ^ 3 - x ^ 2 * (2 * s) + x * s ^ 2 := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, hq1] at h
    change 0 ≤ (∑ i, q i ^ 3) - s * (2 * s) + 1 * s ^ 2 at h
    linarith
  have h₁ : s ^ 2 - ∑ i, q i ^ 4 ≤ s / 4 := by
    refine le_trans (sub_le_sub hs (le_refl (∑ i, q i ^ 4))) ?_
    change (∑ i, q i ^ 3) - (∑ i, q i ^ 4) ≤ (∑ i, q i ^ 2) / 4
    rw [← sum_sub_distrib, sum_div]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (sq_nonneg (q i)) (sq_nonneg (2 * q i - 1))]
  have h₂ : s ^ 2 - ∑ i, q i ^ 4 ≤ (1 - s) / 4 := by
    have hd := off_sum (fun i => q i ^ 2)
    have hp := off_sum q
    simp only [← pow_mul, Nat.reduceMul] at hd
    rw [hq1, one_pow] at hp
    unfold s
    rw [hd, hp, sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [sum_div]
    refine sum_le_sum fun j hj => ?_
    have hij := pair_mass_le_one hq0 hq1 hj
    have h : q i * q j ≤ 1 / 4 := by
      nlinarith [sq_nonneg (q i - q j), hq0 i, hq0 j]
    rw [← mul_pow, sq]
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (hq0 i) (hq0 j))).trans_eq (by ring)
  rw [risk_two hq0 hq1]
  change 2 * s + 4 * s ^ 2 - 6 * (∑ i, q i ^ 4) ≤ 5 / 4
  linarith only [h₁, h₂, sq_nonneg (2 * s - 1)]

/-- The squared-error risk of Good–Turing estimation is at most `5 / (4 * n)` for
every positive sample size and every finite alphabet. A finite-sample bound derived here. -/
theorem integral_sq_goodTuring_sub_missingMass_le
    -- USER-INPUT: nonnegative masses (Rajaraman et al., §I).
    (hq0 : ∀ i, 0 ≤ q i)
    -- USER-INPUT: unit mass (Rajaraman et al., §I).
    (hq1 : ∑ i, q i = 1)
    -- USER-INPUT: the sample size is positive.
    (hn : 1 ≤ n) :
    n * (∫ x, (goodTuring x - missingMass q x) ^ 2
      ∂(Measure.pi fun _ : Fin n => categorical q)) ≤ 5 / 4 := by
  rcases show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega with rfl | rfl | h
  · rw [Nat.cast_one, one_mul, risk_one hq0 hq1]
    calc
      _ ≤ ∑ i, q i := by
        refine sum_le_sum fun i _ => ?_
        have hi := (single_le_sum (f := q) (fun a _ => hq0 a) (mem_univ i)).trans_eq hq1
        exact (pow_le_pow_of_le_one (hq0 i) hi (show 1 ≤ 3 by decide)).trans_eq (pow_one _)
      _ ≤ _ := by rw [hq1]; norm_num
  · rw [Nat.cast_ofNat]
    exact risk_bound_two hq0 hq1
  · exact risk_bound_large hq0 hq1 h

/-- The optimal uniform constant in the preceding bound is attained by two independent
fair binary draws. The maximum ranges over sample sizes and finite probability vectors,
with the estimator fixed. -/
theorem isGreatest_goodTuring_scaledRisk :
    IsGreatest {r : ℝ | ∃ (m n : ℕ) (q : Fin m → ℝ),
      1 ≤ n ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      r = n * (∫ x, (goodTuring x - missingMass q x) ^ 2
        ∂(Measure.pi fun _ : Fin n => categorical q))} (5 / 4) := by
  constructor
  · let q : Fin 2 → ℝ := fun _ => 1 / 2
    have hq0 : ∀ i, 0 ≤ q i := by intro i; norm_num [q]
    have hq1 : ∑ i, q i = 1 := by norm_num [Fin.sum_univ_two, q]
    refine ⟨2, 2, q, by decide, hq0, hq1, ?_⟩
    rw [Nat.cast_ofNat, risk_two hq0 hq1]
    norm_num [Fin.sum_univ_two, q]
  · rintro _ ⟨m, n, q, hn, hq0, hq1, rfl⟩
    exact integral_sq_goodTuring_sub_missingMass_le hq0 hq1 hn

end StatLean.ComputationalStatistics
