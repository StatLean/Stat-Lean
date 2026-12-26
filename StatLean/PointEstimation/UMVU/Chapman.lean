import StatLean.ExperimentalDesign.SurveySampling.SimpleRandomSampling
import StatLean.PointEstimation.Completeness.Defs
import StatLean.PointEstimation.UMVU.Defs

/-!
# Chapman estimation in a two-sample recapture experiment

Fix a marked subset of size `M` in a population of size `N`. A uniform sample of size `n`
without replacement reveals only the overlap count. We compute exact finite-sample errors
of the Chapman estimate and its usual variance estimate, including zero recaptures.

* `pmfExpect_recapture` connects the overlap law to a simple random sample of a finite set.
* `chapman_shift` gives a finite difference identity with an endpoint correction.
  It yields the exact point bias and separates variance bias from mean squared error.
* `chapman_isUMVU_unique` and `chapmanVariance_isUMVU_unique` give uniqueness on the range
  from the larger sample size to the sum of the sample sizes.
* `exists_unbiased_recapture_iff` characterizes all finite sets of candidate population
  sizes admitting an unbiased real-valued estimate of size based only on the overlap.
  On a set as large as the observation space, `recapture_extrapolation` gives the
  exact bias at every other feasible size.

The two statistics are those in P. Dupuis, B. Kaynar, A. Ridder, R. Rubinstein and
R. Vaisman, "Counting with Combined Splitting and Capture-Recapture Methods",
Stochastic Models 28 (2012), §3.1, p. 486, (12) and the following display defining
`V` (DOI 10.1080/15326349.2012.699761). The identities and interpolation arguments
below are derived directly under uniform sampling without replacement.
-/

open MeasureTheory ProbabilityTheory Finset
open StatLean.ExperimentalDesign
open scoped ENNReal

namespace StatLean.PointEstimation

variable {M n N : ℕ}

/-- Chapman estimate of population size from `x` recaptures. -/
noncomputable def chapman (M n x : ℕ) : ℝ :=
  ((M : ℝ) + 1) * (n + 1) / (x + 1) - 1

/-- Standard estimate of the sampling variance of the Chapman estimate. -/
noncomputable def chapmanVariance (M n x : ℕ) : ℝ :=
  ((M : ℝ) + 1) * (n + 1) * (M - (x : ℝ)) * (n - (x : ℝ)) /
    (((x : ℝ) + 1) ^ 2 * (x + 2))

/-- Hypergeometric probability of `x` recaptures. Infeasible sample sizes and counts
are assigned zero mass, including counts larger than the second sample size. -/
noncomputable def recaptureMass (M n N x : ℕ) : ℝ :=
  if M ≤ N ∧ n ≤ N ∧ x ≤ min M n then
    M.choose x * ((N - M).choose (n - x) : ℝ) / N.choose n
  else 0

/-- Distribution of the observed number of marked items in a sample without replacement.
The marked and sampled subsets have sizes `M` and `n` in a population of size `N`. -/
noncomputable def recaptureLaw (M n N : ℕ) : Measure (Fin (min M n + 1)) :=
  ∑ i : Fin (min M n + 1), ENNReal.ofReal (recaptureMass M n N i.val) • Measure.dirac i

/-- The fiber at an overlap count is a product of two families of subsets. -/
private lemma overlap_card {U : Type*} [Fintype U] [DecidableEq U] (A : Finset U)
    {x : ℕ} (hx : x ≤ n) :
    #{s ∈ powersetCard n (univ : Finset U) | #(s ∩ A) = x} =
      A.card.choose x * (Fintype.card U - A.card).choose (n - x) := by
  rw [← card_compl A, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij (fun s _ => (s ∩ A, s \ A)) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs, he⟩ := mem_filter.mp hs
    have hn := (mem_powersetCard.mp hs).2
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, he⟩,
      mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro i hi
      exact mem_compl.mpr (mem_sdiff.mp hi).2
    · change #(s \ A) = n - x
      have := card_sdiff_add_card_inter s A
      omega
  · intro s _ t _ h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact (sdiff_union_inter s A).symm.trans (by rw [ha, hb, sdiff_union_inter])
  · rintro ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := mem_product.mp h
    obtain ⟨hu, hcu⟩ := mem_powersetCard.mp hu
    obtain ⟨hv, hcv⟩ := mem_powersetCard.mp hv
    have hd : Disjoint u v :=
      disjoint_left.mpr fun _ hi hj => mem_compl.mp (hv hj) (hu hi)
    have h₁ : (u ∪ v) ∩ A = u := by
      ext i
      have hu' : i ∈ u → i ∈ A := fun h => hu h
      have hv' : i ∈ v → i ∉ A := fun h => mem_compl.mp (hv h)
      simp only [mem_inter, mem_union]
      tauto
    have h₂ : (u ∪ v) \ A = v := by
      ext i
      have hu' : i ∈ u → i ∈ A := fun h => hu h
      have hv' : i ∈ v → i ∉ A := fun h => mem_compl.mp (hv h)
      simp only [mem_sdiff, mem_union]
      tauto
    refine ⟨u ∪ v, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      by rw [h₁, hcu]⟩, Prod.ext h₁ h₂⟩
    rw [card_union_of_disjoint hd, hcu, hcv, Nat.add_sub_of_le hx]

private lemma mass_nonneg (M n N x : ℕ) : 0 ≤ recaptureMass M n N x := by
  unfold recaptureMass
  split <;> positivity

/-- Evaluate the integral of any function of the overlap by a finite weighted sum. -/
theorem integral_recaptureLaw
    (g : Fin (min M n + 1) → ℝ) :
    ∫ i, g i ∂recaptureLaw M n N =
      ∑ i : Fin (min M n + 1),
        recaptureMass M n N i.val * g i := by
  rw [recaptureLaw, integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mass_nonneg ..),
      smul_eq_mul]
  · exact fun i _ => (Integrable.of_finite (μ := Measure.dirac i)).smul_measure
      ENNReal.ofReal_ne_top

private lemma integral_range (M n N : ℕ) (f : ℕ → ℝ) :
    ∫ i, f i.val ∂recaptureLaw M n N =
      ∑ x ∈ range (min M n + 1), recaptureMass M n N x * f x := by
  rw [integral_recaptureLaw, ← Fin.sum_univ_eq_sum_range]

/-- Counting the marked and unmarked parts gives the full law of the observed overlap. -/
theorem pmfExpect_recapture
    {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset U) (f : ℕ → ℝ)
    -- USER-INPUT: the second sample fits in the population.
    (hn : n ≤ Fintype.card U) :
    pmfExpect (simpleRandomSampling n hn)
        (fun s => f #(s ∩ A)) =
      ∫ i, f i.val ∂recaptureLaw A.card n (Fintype.card U) := by
  let S := powersetCard n (univ : Finset U)
  have hm : ∀ s ∈ S, #(s ∩ A) ∈ range (min A.card n + 1) := by
    intro s hs
    rw [mem_range_succ_iff]
    exact le_min (card_le_card inter_subset_right)
      ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hs).2)
  rw [simpleRandomSampling, pmfExpect_uniformOfFinset, integral_range,
    ← sum_fiberwise_of_maps_to hm (fun s => f #(s ∩ A)), card_powersetCard, card_univ,
    mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hxn := (mem_range_succ_iff.mp hx).trans (min_le_right _ _)
  rw [sum_congr (s₁ := S.filter (fun s => #(s ∩ A) = x)) rfl
    (g := fun _ => f x) (fun s hs => congrArg f (mem_filter.mp hs).2), sum_const, nsmul_eq_mul]
  have hA : A.card ≤ Fintype.card U := card_le_univ _
  unfold S recaptureMass
  rw [ite_eq_left ⟨hA, hn, mem_range_succ_iff.mp hx⟩, overlap_card A hxn, Nat.cast_mul]
  ring

private lemma mass_sum (hM : M ≤ N) (hn : n ≤ N) :
    ∑ i : Fin (min M n + 1), recaptureMass M n N i = 1 := by
  have hM' : M ≤ Fintype.card (Fin N) := by simpa using hM
  have hn' : n ≤ Fintype.card (Fin N) := by simpa using hn
  obtain ⟨A, hA⟩ := samplesOfCard_nonempty hM'
  have h := pmfExpect_recapture A (fun _ => 1) hn'
  rw [pmfExpect_const, (mem_powersetCard.mp hA).2, Fintype.card_fin, integral_recaptureLaw] at h
  simpa only [mul_one] using h.symm

/-- For feasible sample sizes the overlap law is a probability measure. -/
theorem isProbabilityMeasure_recaptureLaw
    -- USER-INPUT: the marked subset fits in the population.
    (hM : M ≤ N)
    -- USER-INPUT: the second sample fits in the population.
    (hn : n ≤ N) :
    IsProbabilityMeasure (recaptureLaw M n N) := by
  rw [isProbabilityMeasure_iff, recaptureLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mass_nonneg ..), mass_sum hM hn,
    ENNReal.ofReal_one]

/-- Nonnegative amount by which the Chapman mean falls short of the population size.
It depends on the unknown population size, unlike the two sample statistics. -/
noncomputable def chapmanDeficit (M n N : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (↑((N - M).choose (n + 1)) : ℝ) / N.choose n

/-- Real subtraction is essential even beyond the upper support. -/
private lemma choose_shift (a k : ℕ) :
    (a.choose k : ℝ) * (a - (k : ℝ)) = (a.choose (k + 1) : ℝ) * (k + 1) := by
  rcases le_or_gt k a with h | h
  · rw [← Nat.cast_sub h]
    exact_mod_cast (Nat.choose_succ_right_eq a k).symm
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show a < k + 1 by omega)]
    simp

private lemma mass_step (hM : M ≤ N) (hn : n ≤ N) {x : ℕ} (hx : x < min M n) :
    recaptureMass M n N x * ((M - (x : ℝ)) * (n - (x : ℝ)) / (x + 1)) =
      recaptureMass M n N (x + 1) * ((N : ℝ) - M - n + (x + 1)) := by
  have hc := choose_shift (N - M) (n - (x + 1))
  rw [show n - (x + 1) + 1 = n - x by omega, Nat.cast_sub hM,
    Nat.cast_sub (show x + 1 ≤ n from (lt_min_iff.mp hx).2), Nat.cast_add, Nat.cast_one] at hc
  have hb : (↑((N - M).choose (n - x)) : ℝ) * (n - (x : ℝ)) =
      (↑((N - M).choose (n - (x + 1))) : ℝ) * ((N : ℝ) - M - n + (x + 1)) := by
    convert! hc.symm using 1 <;> ring
  have hpos : 0 < (N.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  unfold recaptureMass
  rw [ite_eq_left ⟨hM, hn, hx.le⟩, ite_eq_left ⟨hM, hn, hx⟩]
  field_simp
  linear_combination (↑((N - M).choose (n - x)) : ℝ) * ((n : ℝ) - x) * choose_shift M x +
    (M.choose (x + 1) : ℝ) * (x + 1) * hb

private lemma shifted_sum {K : ℕ} (g h f : ℕ → ℝ) (hend : g K = 0)
    (hstep : ∀ x < K, g x = h (x + 1)) :
    (∑ x ∈ range (K + 1), g x * f (x + 1)) =
      (∑ x ∈ range (K + 1), h x * f x) - h 0 * f 0 := by
  rw [sum_range_succ, hend, zero_mul, add_zero, sum_range_succ' (fun x => h x * f x),
    add_sub_cancel_right]
  exact sum_congr rfl fun i hi => by rw [hstep i (mem_range.mp hi)]

private lemma mass_zero (hM : M ≤ N) (hn : n ≤ N) :
    recaptureMass M n N 0 * ((N : ℝ) - M - n) = chapmanDeficit M n N := by
  unfold recaptureMass chapmanDeficit
  rw [ite_eq_left ⟨hM, hn, Nat.zero_le _⟩, Nat.choose_zero_right, Nat.sub_zero,
    Nat.cast_one, ← Nat.cast_sub hM, one_mul,
    div_mul_eq_mul_div, choose_shift, mul_comm]

/-- A finite difference identity for the overlap count. The correction at zero
recaptures persists when the two sample sizes sum to less than the population size. -/
theorem chapman_shift (f : ℕ → ℝ)
    -- USER-INPUT: the marked subset fits in the population.
    (hM : M ≤ N)
    -- USER-INPUT: the second sample fits in the population.
    (hn : n ≤ N) :
    (∫ i, (chapman M n i.val - N) * f i.val
        ∂recaptureLaw M n N) =
      (∫ i, (M - (i.val : ℝ)) * (n - (i.val : ℝ)) /
          ((i.val : ℝ) + 1) * (f i.val - f (i.val + 1))
        ∂recaptureLaw M n N) - chapmanDeficit M n N * f 0 := by
  let r := fun x : ℕ => (M - (x : ℝ)) * (n - (x : ℝ)) / (x + 1)
  let g := fun x => recaptureMass M n N x * r x
  let h := fun x => recaptureMass M n N x * ((N : ℝ) - M - n + x)
  have he : g (min M n) = 0 := by
    rcases le_total M n with h | h
    · simp [g, r, min_eq_left h]
    · simp [g, r, min_eq_right h]
  have hs (x : ℕ) (hx : x < min M n) : g x = h (x + 1) := by
    simpa only [h, Nat.cast_add, Nat.cast_one] using mass_step hM hn hx
  have hz : h 0 = chapmanDeficit M n N := by
    simpa only [h, Nat.cast_zero, add_zero] using mass_zero hM hn
  have hid (x : ℕ) : chapman M n x - N = r x - ((N : ℝ) - M - n + x) := by
    unfold chapman r
    field_simp
    ring
  have hdiff (x : ℕ) : recaptureMass M n N x * ((chapman M n x - N) * f x) =
      g x * f x - h x * f x := by
    rw [hid]
    unfold h g
    ring
  change _ = (∫ i, r i.val * (f i.val - f (i.val + 1)) ∂recaptureLaw M n N) - _
  rw [integral_range M n N (fun x => (chapman M n x - N) * f x),
    integral_range M n N (fun x => r x * (f x - f (x + 1)))]
  have hright (x) : recaptureMass M n N x * (r x * (f x - f (x + 1))) =
      g x * f x - g x * f (x + 1) := by unfold g; ring
  simp_rw [hdiff, hright, sum_sub_distrib]
  rw [shifted_sum g h f he hs, hz]
  ring

private lemma deficit_nonneg (M n N : ℕ) : 0 ≤ chapmanDeficit M n N := by
  unfold chapmanDeficit
  positivity

private lemma deficit_zero (hM : M ≤ N) (hn : n ≤ N) :
    chapmanDeficit M n N = 0 ↔ N ≤ M + n := by
  have hd : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [chapmanDeficit, div_eq_zero_iff, or_iff_left hd, mul_eq_zero, or_iff_right hn',
    Nat.cast_eq_zero, Nat.choose_eq_zero_iff]
  omega

/-- The correction is the signed coverage gap times the probability of zero recaptures.
It vanishes at the boundary even when zero has positive mass. -/
theorem chapmanDeficit_spec
    -- USER-INPUT: the marked subset fits in the population.
    (hM : M ≤ N)
    -- USER-INPUT: the second sample fits in the population.
    (hn : n ≤ N) :
    chapmanDeficit M n N =
      (recaptureLaw M n N).real {0} * ((N : ℝ) - M - n) ∧
    0 ≤ chapmanDeficit M n N ∧
    (chapmanDeficit M n N = 0 ↔ N ≤ M + n) := by
  refine ⟨?_, deficit_nonneg .., deficit_zero hM hn⟩
  rw [← mass_zero hM hn, measureReal_def, recaptureLaw, Measure.finsetSum_apply]
  simp [Measure.smul_apply, Set.indicator, ENNReal.toReal_ofReal (mass_nonneg ..)]

/-- Exact mean, including the zero-recapture contribution. -/
theorem integral_chapman
    -- USER-INPUT: the marked subset fits in the population.
    (hM : M ≤ N)
    -- USER-INPUT: the second sample fits in the population.
    (hn : n ≤ N) :
    (∫ i, chapman M n i.val ∂recaptureLaw M n N) =
      N - chapmanDeficit M n N := by
  have := isProbabilityMeasure_recaptureLaw hM hn
  have h := chapman_shift (fun _ => 1) hM hn
  simp only [mul_one, sub_self, mul_zero, integral_zero, integral_sub Integrable.of_finite
    Integrable.of_finite, integral_const, probReal_univ, one_smul] at h
  linarith

/-- The estimate is unbiased at the population size exactly in the coverage range,
and its mean can never exceed that size. -/
private lemma chapman_mean_bounds (hM : M ≤ N) (hn : n ≤ N) :
    (∫ i, chapman M n i.val ∂recaptureLaw M n N) ≤ N ∧
      ((∫ i, chapman M n i.val ∂recaptureLaw M n N) = N ↔ N ≤ M + n) := by
  rw [integral_chapman hM hn, sub_eq_self]
  exact ⟨sub_le_self _ (deficit_nonneg ..), deficit_zero hM hn⟩

private lemma variance_difference (M n x : ℕ) (a : ℝ) :
    (M - (x : ℝ)) * (n - (x : ℝ)) / (x + 1) *
      ((chapman M n x - a) - (chapman M n (x + 1) - a)) =
        chapmanVariance M n x := by
  unfold chapman chapmanVariance
  rw [Nat.cast_add, Nat.cast_one, show (x : ℝ) + 1 + 1 = x + 2 by ring]
  field_simp
  ring

private lemma weighted_error (a : ℝ) (hM : M ≤ N) (hn : n ≤ N) :
    (∫ i, (chapman M n i.val - N) * (chapman M n i.val - a) ∂recaptureLaw M n N) =
      (∫ i, chapmanVariance M n i.val ∂recaptureLaw M n N) -
        chapmanDeficit M n N * (chapman M n 0 - a) := by
  have h := chapman_shift (fun x => chapman M n x - a) hM hn
  simp_rw [variance_difference] at h
  exact h

/-- The mean of the usual variance estimate can lie on either side of the mean squared
error. The sign depends on the population size relative to the estimate at zero. -/
theorem chapmanVariance_sub_mse
    -- USER-INPUT: the marked subset fits in the population.
    (hM : M ≤ N)
    -- USER-INPUT: the second sample fits in the population.
    (hn : n ≤ N) :
    (∫ i, chapmanVariance M n i.val ∂recaptureLaw M n N) -
        (∫ i, (chapman M n i.val - N) ^ 2
          ∂recaptureLaw M n N) =
      chapmanDeficit M n N * (chapman M n 0 - N) := by
  simp_rw [sq, weighted_error N hM hn, sub_sub_cancel]

/-- Exact bias relative to the sampling variance, using the true mean in the
centering term even when the point estimate is biased. -/
theorem chapmanVariance_sub_variance
    -- USER-INPUT: the marked subset fits in the population.
    (hM : M ≤ N)
    -- USER-INPUT: the second sample fits in the population.
    (hn : n ≤ N) :
    (∫ i, chapmanVariance M n i.val ∂recaptureLaw M n N) -
        variance (fun i => chapman M n i.val)
          (recaptureLaw M n N) =
      chapmanDeficit M n N *
        (chapman M n 0 -
          ∫ i, chapman M n i.val ∂recaptureLaw M n N) := by
  have := isProbabilityMeasure_recaptureLaw hM hn
  let a := ∫ i, chapman M n i.val ∂recaptureLaw M n N
  have hz : (∫ i, chapman M n i.val - a ∂recaptureLaw M n N) = 0 := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul, sub_self]
  have h := weighted_error a hM hn
  have hid (i : Fin (min M n + 1)) :
      (chapman M n i.val - N) * (chapman M n i.val - a) =
      (chapman M n i.val - a) ^ 2 + (a - N) * (chapman M n i.val - a) := by ring
  simp_rw [hid] at h
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    hz, mul_zero, add_zero] at h
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, h, sub_sub_cancel]

private lemma mass_pos (hM : M ≤ N) (hn : n ≤ N) {x : ℕ}
    (hx : x ≤ min M n) (hl : n - x ≤ N - M) : 0 < recaptureMass M n N x := by
  have hm := Nat.choose_pos (le_min_iff.mp hx).1
  have h₁ := Nat.choose_pos hl
  have h₂ := Nat.choose_pos hn
  rw [recaptureMass, ite_eq_left ⟨hM, hn, hx⟩]
  positivity

private lemma mean_gap (hM : M ≤ N) (hn : n ≤ N) :
    let d := chapman M n 0 - ∫ i, chapman M n i.val ∂recaptureLaw M n N
    0 ≤ d ∧ (d = 0 ↔ M = 0 ∨ n = 0) := by
  have := isProbabilityMeasure_recaptureLaw hM hn
  have he : chapman M n 0 - (∫ i, chapman M n i.val ∂recaptureLaw M n N) =
      ∑ i : Fin (min M n + 1), recaptureMass M n N i *
        (chapman M n 0 - chapman M n i.val) := by
    rw [← integral_recaptureLaw (fun i => chapman M n 0 - chapman M n i.val),
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul]
  dsimp only
  rw [he]
  by_cases hz : min M n = 0
  · have hz' (i : Fin (min M n + 1)) : i.val = 0 := by omega
    have hzero : M = 0 ∨ n = 0 := by omega
    simp [hz', hzero]
  have hd (x : ℕ) : chapman M n 0 - chapman M n x =
      ((M : ℝ) + 1) * (n + 1) * x / (x + 1) := by
    unfold chapman
    rw [Nat.cast_zero]
    field_simp
    ring
  simp_rw [hd]
  have hp : 0 < ∑ i : Fin (min M n + 1), recaptureMass M n N i *
      (((M : ℝ) + 1) * (n + 1) * i.val / (i.val + 1)) := by
    refine sum_pos' (fun i _ => mul_nonneg (mass_nonneg ..) (by positivity))
      ⟨Fin.last _, mem_univ _, ?_⟩
    rw [Fin.val_last]
    have : 0 < min M n := Nat.pos_of_ne_zero hz
    exact mul_pos (mass_pos hM hn le_rfl (by omega)) (by positivity)
  exact ⟨hp.le, iff_of_false hp.ne' (by omega)⟩

/-- The variance estimate never understates the sampling variance in expectation.
With two positive sample sizes, unbiasedness holds exactly when their sum covers
the population. An empty sample instead makes both variances zero. -/
theorem chapmanVariance_bounds
    -- USER-INPUT: the marked subset fits in the population.
    (hM : M ≤ N)
    -- USER-INPUT: the second sample fits in the population.
    (hn : n ≤ N) :
    variance (fun i => chapman M n i.val)
          (recaptureLaw M n N) ≤
      (∫ i, chapmanVariance M n i.val ∂recaptureLaw M n N) ∧
    ((∫ i, chapmanVariance M n i.val ∂recaptureLaw M n N) =
      variance (fun i => chapman M n i.val)
          (recaptureLaw M n N) ↔
        N ≤ M + n ∨ M = 0 ∨ n = 0) := by
  obtain ⟨hnn, hz⟩ := mean_gap hM hn
  rw [← sub_nonneg, ← sub_eq_zero (a := ∫ i, chapmanVariance M n i.val
    ∂recaptureLaw M n N), chapmanVariance_sub_variance hM hn, mul_eq_zero,
    deficit_zero hM hn, hz]
  exact ⟨mul_nonneg (deficit_nonneg ..) hnn, Iff.rfl⟩

/-- Overlap experiment with the population size restricted to the range from the larger
sample size to the sum of the sample sizes. This restriction allows zero recaptures. -/
noncomputable def recaptureFamily (M n : ℕ) :
    Set.Icc (max M n) (M + n) → Measure (Fin (min M n + 1)) :=
  fun N => recaptureLaw M n N.val

private lemma family_prob (N : Set.Icc (max M n) (M + n)) :
    IsProbabilityMeasure (recaptureFamily M n N) :=
  isProbabilityMeasure_recaptureLaw (max_le_iff.mp N.property.1).1
    (max_le_iff.mp N.property.1).2

/-- At population size `M + n - i`, the smallest possible overlap is exactly `i`.
Thus zero means on this range force pointwise vanishing, including at overlap zero. -/
private lemma zero_of_zero_means {f : Fin (min M n + 1) → ℝ}
    (h : ∀ N, (∫ i, f i ∂recaptureFamily M n N) = 0) : f = 0 := by
  classical
  by_contra hf
  let s := univ.filter fun i => f i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := s.max' hs
  have hi : f i ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have hle : i.val ≤ min M n := Nat.le_of_lt_succ i.isLt
  let N := M + n - i.val
  have hN : N ∈ Set.Icc (max M n) (M + n) :=
    ⟨by unfold N; omega, Nat.sub_le ..⟩
  have eq := h ⟨N, hN⟩
  change (∫ j, f j ∂recaptureLaw M n N) = 0 at eq
  rw [integral_recaptureLaw, sum_eq_single i] at eq
  · have hp := mass_pos (N := N) (by unfold N; omega) (by unfold N; omega) hle
      (by unfold N; omega)
    exact mul_ne_zero hp.ne' hi eq
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hj : j.val < i.val := hlt
      have hc : N - M < n - j.val := by unfold N; omega
      simp [recaptureMass, Nat.choose_eq_zero_of_lt hc]
    · have hz : f j = 0 := by
        by_contra hj
        exact hgt.not_ge (le_max' s j (mem_filter.mpr ⟨mem_univ _, hj⟩))
      rw [hz, mul_zero]
  · exact fun h => (h (mem_univ _)).elim

/-- The family of overlap distributions in the coverage range is complete. -/
theorem isCompleteFamily_recapture (M n : ℕ) :
    IsCompleteFamily (recaptureFamily M n) := by
  intro f _ _ h N
  rw [zero_of_zero_means h]

private lemma umvu_unique {g : Set.Icc (max M n) (M + n) → ℝ}
    {d : Fin (min M n + 1) → ℝ} (hd : IsUnbiased (recaptureFamily M n) g d) :
    IsUMVU (recaptureFamily M n) g d ∧
      ∀ u, IsUnbiased (recaptureFamily M n) g u → u = d := by
  have hu (u) (h : IsUnbiased (recaptureFamily M n) g u) : u = d := by
    apply sub_eq_zero.mp
    apply zero_of_zero_means (M := M) (n := n)
    intro N
    have := family_prob N
    simp only [Pi.sub_apply, integral_sub Integrable.of_finite Integrable.of_finite, h N,
      hd N, sub_self]
  refine ⟨⟨hd, ?_, fun u h _ _ => by rw [hu u h]⟩, hu⟩
  intro N
  have := family_prob N
  exact (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    Integrable.of_finite

/-- For population sizes in the coverage range, Chapman is the unique unbiased
estimator of population size from the overlap, hence uniformly minimum variance. -/
theorem chapman_isUMVU_unique (M n : ℕ) :
    IsUMVU (recaptureFamily M n) (fun N => (N.val : ℝ))
      (fun i => chapman M n i.val) ∧
    ∀ u, IsUnbiased (recaptureFamily M n)
        (fun N => (N.val : ℝ)) u →
        u = fun i => chapman M n i.val := by
  apply umvu_unique
  intro N
  obtain ⟨hM, hn⟩ := max_le_iff.mp N.property.1
  exact (chapman_mean_bounds hM hn).2.mpr N.property.2

/-- On the same range the usual variance estimate is itself the unique unbiased
overlap-based estimator of the sampling variance of the point estimate. -/
theorem chapmanVariance_isUMVU_unique (M n : ℕ) :
    let g := fun N =>
      variance (fun i => chapman M n i.val)
        (recaptureFamily M n N)
    IsUMVU (recaptureFamily M n) g
      (fun i => chapmanVariance M n i.val) ∧
    ∀ u, IsUnbiased (recaptureFamily M n) g u →
        u = fun i => chapmanVariance M n i.val := by
  apply umvu_unique
  intro N
  obtain ⟨hM, hn⟩ := max_le_iff.mp N.property.1
  exact (chapmanVariance_bounds hM hn).2.mpr (Or.inl N.property.2)

/-- Even a single additional population size above the sum of the sample sizes
precludes an unbiased estimator of population size based only on the overlap. -/
theorem no_unbiased_recapture_extension
    -- USER-INPUT: one further size above the coverage range.
    (hN : M + n < N) :
    ¬ ∃ u, IsUnbiased (recaptureFamily M n)
        (fun k => (k.val : ℝ)) u ∧
      (∫ i, u i ∂recaptureLaw M n N) = N := by
  rintro ⟨u, hu, he⟩
  rw [(chapman_isUMVU_unique M n).2 u hu] at he
  exact hN.not_ge ((chapman_mean_bounds (M := M) (n := n) (N := N)
    (by omega) (by omega)).2.mp he)

/-- For nonempty samples the same failure holds for unbiased estimation of the
sampling variance. The positivity assumptions exclude constant point estimators. -/
theorem no_unbiased_chapmanVariance_extension
    -- USER-INPUT: at least one marked item.
    (hm : 0 < M)
    -- USER-INPUT: at least one item in the second sample.
    (hk : 0 < n)
    -- USER-INPUT: one further size above the coverage range.
    (hN : M + n < N) :
    ¬ ∃ u, IsUnbiased (recaptureFamily M n)
        (fun k => variance (fun i => chapman M n i.val)
          (recaptureFamily M n k)) u ∧
      (∫ i, u i ∂recaptureLaw M n N) =
        variance (fun i => chapman M n i.val)
          (recaptureLaw M n N) := by
  rintro ⟨u, hu, he⟩
  rw [(chapmanVariance_isUMVU_unique M n).2 u hu] at he
  have h := (chapmanVariance_bounds (M := M) (n := n) (N := N)
    (by omega) (by omega)).2.mp he
  omega

/-! ## Estimation at an arbitrary set of possible sizes -/

open Polynomial

/-- Multiplication by the falling factorial of order `min M n` cancels the denominator
simultaneously at every overlap count. The remaining dependence on `N` is polynomial. -/
private lemma mass_scaled {x : ℕ} (hx : x ≤ min M n) (hM : M ≤ N) (hn : n ≤ N) :
    recaptureMass M n N x * N.descFactorial (min M n) =
      (M.choose x : ℝ) * n.descFactorial x * (N - max M n).descFactorial (min M n - x) := by
  let K := min M n
  have hK : K ≤ n := min_le_right ..
  have he : N - M - (n - K) = N - max M n := by unfold K; omega
  have hc : (N - M).descFactorial (n - K) = (N - K).descFactorial (n - K) := by
    rcases le_total M n with h | h
    · simp [K, min_eq_left h]
    · simp [K, min_eq_right h]
  have ha := Nat.descFactorial_mul_descFactorial (n := N - M)
    (show n - K ≤ n - x by unfold K; omega)
  rw [he, show n - x - (n - K) = K - x by unfold K; omega, hc] at ha
  have h₁ : (↑((N - M).choose (n - x)) : ℝ) * n.factorial =
      (n.descFactorial x : ℝ) * (N - max M n).descFactorial (K - x) *
        (N - K).descFactorial (n - K) := by
    rw [mul_assoc (n.descFactorial x : ℝ), ← Nat.cast_mul ((N - max M n).descFactorial (K - x)), ha,
      Nat.descFactorial_eq_factorial_mul_choose (N - M), Nat.cast_mul,
      ← Nat.factorial_mul_descFactorial (le_min_iff.mp hx).2, Nat.cast_mul]
    ring
  have h₂ : (N.choose n : ℝ) * n.factorial =
      (N.descFactorial K : ℝ) * (N - K).descFactorial (n - K) := by
    rw [mul_comm, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, mul_comm,
      ← Nat.cast_mul, Nat.descFactorial_mul_descFactorial hK]
  have hp : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rw [recaptureMass, ite_eq_left ⟨hM, hn, hx⟩, div_mul_eq_mul_div, div_eq_iff hp]
  apply mul_right_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
  change (M.choose x : ℝ) * _ * (N.descFactorial K : ℝ) * _ =
    _ * _ * (N - max M n).descFactorial (K - x) * _ * _
  calc
    _ = (M.choose x : ℝ) * (↑((N - M).choose (n - x)) * (n.factorial : ℝ)) *
        N.descFactorial K := by ring
    _ = _ := by rw [h₁, mul_assoc _ (N.choose n : ℝ), h₂]; ring

/-- Polynomial numerator of the mean on the common falling-factorial denominator. -/
private noncomputable def meanNumerator (M n : ℕ) (u : Fin (min M n + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (min M n + 1), C ((M.choose i.val : ℝ) * n.descFactorial i.val * u i) *
    (descPochhammer ℝ (min M n - i.val)).comp (X - C (↑(max M n) : ℝ))

private lemma meanNumerator_degree (u : Fin (min M n + 1) → ℝ) :
    (meanNumerator M n u).natDegree ≤ min M n := by
  unfold meanNumerator
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_comp_le.trans ?_
  rw [descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
  exact Nat.sub_le ..

private lemma meanNumerator_eval (u : Fin (min M n + 1) → ℝ)
    (hM : M ≤ N) (hn : n ≤ N) :
    (meanNumerator M n u).eval (N : ℝ) =
      (∫ i, u i ∂recaptureLaw M n N) * N.descFactorial (min M n) := by
  rw [integral_recaptureLaw, sum_mul, meanNumerator, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C,
    ← Nat.cast_sub (max_le hM hn), descPochhammer_eval_eq_descFactorial,
    mul_right_comm, mul_right_comm (recaptureMass M n N i.val),
    mass_scaled (M := M) (n := n) (Nat.le_of_lt_succ i.isLt) hM hn]

/-- Evaluate the mean of an overlap-based estimate at the proposed sizes. -/
private noncomputable def recaptureMeans (M n : ℕ) (s : Finset ℕ) :
    (Fin (min M n + 1) → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun u N := ∫ i, u i ∂recaptureLaw M n N.val
  map_add' u v := by
    ext N
    simp only [Pi.add_apply, integral_recaptureLaw, mul_add, sum_add_distrib]
  map_smul' c u := by
    ext N
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, integral_recaptureLaw, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

private lemma means_injective {s : Finset ℕ} (h : ∀ t ∈ s, max M n ≤ t)
    (hs : s.card = min M n + 1) : Function.Injective (recaptureMeans M n s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hi : Function.Injective (fun t : s => (t.val : ℝ)) :=
    fun _ _ e => Subtype.ext (Nat.cast_injective e)
  have hz : meanNumerator M n u = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro t
      obtain ⟨hm, hn⟩ := max_le_iff.mp (h t t.property)
      have he : (∫ i, u i ∂recaptureLaw M n t.val) = 0 := congrFun hu t
      rw [meanNumerator_eval u hm hn, he, zero_mul]
    · rw [Fintype.card_coe, hs]
      exact Nat.lt_succ_of_le (meanNumerator_degree u)
  apply zero_of_zero_means
  intro N
  obtain ⟨hm, hn⟩ := max_le_iff.mp N.property.1
  have hp : 0 < (N.val.descFactorial (min M n) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (min_le_of_left_le hm)
  have he := meanNumerator_eval u hm hn
  rw [hz, eval_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hp.ne'

/-- On any prespecified set of one more feasible sizes than the smaller sample size,
every real-valued estimand has a unique unbiased estimator based on the overlap. -/
theorem existsUnique_unbiased_recapture
    {s : Finset ℕ} (g : s → ℝ)
    -- USER-INPUT: every candidate size admits both samples.
    (h : ∀ t ∈ s, max M n ≤ t)
    -- USER-INPUT: one candidate size per possible count.
    (hs : s.card = min M n + 1) :
    ∃! u, IsUnbiased (fun t : s => recaptureLaw M n t.val) g u := by
  have hi := means_injective h hs
  have he : Module.finrank ℝ (Fin (min M n + 1) → ℝ) =
      Module.finrank ℝ (s → ℝ) := by simp [hs]
  obtain ⟨u, hu⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi g
  exact ⟨u, fun t => congrFun hu t, fun v hv => hi ((funext hv).trans hu.symm)⟩

/-- Exact extrapolation error of the population-size estimate calibrated on any
full set of feasible sizes. Each further size has nonzero bias. -/
theorem recapture_extrapolation
    {s : Finset ℕ} {u : Fin (min M n + 1) → ℝ}
    -- USER-INPUT: every calibration size admits both samples.
    (h : ∀ t ∈ s, max M n ≤ t)
    -- USER-INPUT: one calibration size per possible count.
    (hs : s.card = min M n + 1)
    -- USER-INPUT: unbiasedness at the calibration sizes.
    (hu : IsUnbiased (fun t : s => recaptureLaw M n t.val)
      (fun t => (t.val : ℝ)) u)
    -- USER-INPUT: both samples fit at the evaluation size.
    (hN : max M n ≤ N) :
    ((N : ℝ) - ∫ i, u i ∂recaptureLaw M n N) *
        N.descFactorial (min M n) =
      ∏ t ∈ s, ((N : ℝ) - t) := by
  let K := min M n
  let p := descPochhammer ℝ K * X - meanNumerator M n u
  let q := ∏ t ∈ s, (X - C (t : ℝ))
  have hq : q.natDegree = K + 1 := by
    unfold q
    rw [natDegree_prod_of_monic s (fun i => X - C (i : ℝ))
      (fun i _ => monic_X_sub_C (i : ℝ))]
    simp_rw [natDegree_X_sub_C]
    simp [hs, K]
  have he (t : ℕ) (ht : max M n ≤ t) :
      p.eval (t : ℝ) = ((t : ℝ) - ∫ i, u i ∂recaptureLaw M n t) * t.descFactorial K := by
    obtain ⟨hm, hn⟩ := max_le_iff.mp ht
    unfold p
    rw [eval_sub, eval_mul, eval_X, descPochhammer_eval_eq_descFactorial,
      meanNumerator_eval u hm hn, sub_mul, mul_comm]
  have heq : p = q := by
    have hi : Function.Injective (fun t : s => (t.val : ℝ)) :=
      fun _ _ e => Subtype.ext (Nat.cast_injective e)
    rw [← sub_eq_zero]
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro t
      have ht : (∫ i, u i ∂recaptureLaw M n t.val) = t.val := hu t
      rw [eval_sub, he _ (h t t.property), ht, sub_self, zero_mul]
      unfold q
      rw [eval_prod, prod_eq_zero t.property (by rw [eval_sub, eval_X, eval_C, sub_self]),
        sub_zero]
    · rw [Fintype.card_coe, hs]
      -- The two monic terms of degree K + 1 cancel.
      rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
      intro m hm
      unfold p
      rw [coeff_sub, coeff_sub, coeff_eq_zero_of_natDegree_lt
        ((meanNumerator_degree u).trans_lt hm), sub_zero, sub_eq_zero]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hlt
      · rw [coeff_mul_X]
        have h₁ := (monic_descPochhammer ℝ K).coeff_natDegree
        have h₂ : q.coeff q.natDegree = 1 :=
          (monic_prod_X_sub_C (fun t : ℕ => (t : ℝ)) s).coeff_natDegree
        rw [descPochhammer_natDegree] at h₁
        rw [hq] at h₂
        exact h₁.trans h₂.symm
      · rw [coeff_eq_zero_of_natDegree_lt (p := descPochhammer ℝ K * X) (by
              rw [natDegree_mul_X (monic_descPochhammer ℝ K).ne_zero,
                descPochhammer_natDegree]
              exact hlt),
            coeff_eq_zero_of_natDegree_lt (hq.trans_lt hlt)]
  rw [← he N hN, heq]
  simp [q, eval_prod]

/-- A population-size estimate that uses only the overlap can be unbiased on a
prespecified finite set of feasible sizes exactly up to the number of possible counts.
No sign, integer-value or range constraint is imposed on the estimate. -/
theorem exists_unbiased_recapture_iff {s : Finset ℕ}
    -- USER-INPUT: both samples fit at each candidate size.
    (h : ∀ t ∈ s, max M n ≤ t) :
    (∃ u, IsUnbiased (fun t : s => recaptureLaw M n t.val)
      (fun t => (t.val : ℝ)) u) ↔
      s.card ≤ min M n + 1 := by
  constructor
  · rintro ⟨u, hu⟩
    by_contra! hlt
    obtain ⟨a, has, ha⟩ := exists_subset_card_eq hlt.le
    obtain ⟨N, hNs, hNa⟩ := exists_mem_notMem_of_card_lt_card (ha.trans_lt hlt)
    have heu : IsUnbiased (fun t : a => recaptureLaw M n t.val)
        (fun t => (t.val : ℝ)) u := fun t => hu ⟨t.val, has t.property⟩
    have he := recapture_extrapolation (fun t ht => h t (has ht)) ha heu (h N hNs)
    have hmu : (∫ i, u i ∂recaptureLaw M n N) = N := hu ⟨N, hNs⟩
    rw [hmu, sub_self, zero_mul] at he
    obtain ⟨t, ht, hz⟩ := prod_eq_zero_iff.mp he.symm
    have hNt : N = t := Nat.cast_injective (sub_eq_zero.mp hz)
    exact hNa (hNt.symm ▸ ht)
  · intro hs
    let a := Icc (max M n) (M + n)
    have hcard : min M n + 1 ≤ a.card := by
      unfold a
      rw [Nat.card_Icc]
      omega
    obtain ⟨t, hst, hta, ht⟩ := exists_subsuperset_card_eq
      (subset_union_left (s₂ := a)) hs (hcard.trans (card_le_card subset_union_right))
    have ht' (k) (hk : k ∈ t) : max M n ≤ k := by
      rcases mem_union.mp (hta hk) with h' | h'
      · exact h k h'
      · exact (mem_Icc.mp h').1
    obtain ⟨u, hu, _⟩ := existsUnique_unbiased_recapture (fun k => (k.val : ℝ)) ht' ht
    exact ⟨u, fun k => hu ⟨k.val, hst k.property⟩⟩

end StatLean.PointEstimation
