import StatLean.ExperimentalDesign.Stratified.StratifiedEstimator

/-!
# Sharp variance guarantees for stratified sampling

A survey has a fixed budget in units and knows the stratum sizes. What
multiple of the simple-random-sample variance can it guarantee without
knowing any response values? The comparison is between actual design
variances for a common finite population, including constant responses.

Use the within- and between-stratum decomposition of the total sum of
squares. Each within-stratum component carries a coefficient depending
only on the two counts in that stratum. A contrast of two units in a
single stratum realizes the largest coefficient. This gives a sharp
comparison, a budget test for any proposed guarantee and a rule for
allocating successive units.

See S. L. Lohr, *Sampling: Design and Analysis*, 2nd ed. (2010),
§3.2, (3.3), and §3.4.1, Table 3.3 and (3.11), for the variance and
the proportional comparison. We derive the worst-case comparison
and the integer allocation results.
-/

namespace StatLean.ExperimentalDesign

open Finset

variable {U B : Type*} [Fintype U] [Fintype B]

/-- Fixed sample counts, with at least one draw in each stratum and
no more draws than units. -/
def FitsStrata (M n : B → ℕ) (m : ℕ) : Prop :=
  (∀ b, 0 < n b) ∧ (∀ b, n b ≤ M b) ∧ ∑ b, n b = m

/-- Coefficient of a centered sum of squares in the variance of an
expanded sample total. For a one-unit stratum this is zero. -/
noncomputable def samplingLoss (M k : ℕ) : ℝ :=
  (M : ℝ) * (M - k : ℝ) / ((k : ℝ) * (M - 1 : ℝ))

/-- Largest of the coefficients on within-stratum sums of squares. -/
noncomputable def peakSamplingLoss [Nonempty B] (M n : B → ℕ) : ℝ :=
  univ.sup' univ_nonempty fun b => samplingLoss (M b) (n b)

/-- Minimum integer sample size in a nonempty stratum that keeps
its coefficient at most a given nonnegative level. -/
noncomputable def stratumRequirement (M : ℕ) (c : ℝ) : ℕ :=
  ⌈(M : ℝ) ^ 2 / ((M : ℝ) + c * (M - 1 : ℝ))⌉₊

/-- Total squared deviations from the population mean. -/
noncomputable def populationSS (y : U → ℝ) : ℝ :=
  ∑ i, (y i - populationMean y) ^ 2

/-- Number of population units in a stratum. -/
abbrev stratumSize [DecidableEq B] (st : U → B) (b : B) : ℕ :=
  Fintype.card (Stratum st b)

/-- Sum of squared deviations of stratum means from the population
mean, weighted by stratum sizes. -/
noncomputable def betweenStrataSS [DecidableEq B] (st : U → B) (y : U → ℝ) : ℝ :=
  ∑ b, (stratumSize st b : ℝ) *
    (populationMean (fun i : Stratum st b => y i) - populationMean y) ^ 2

section Coefficients

variable {M k l : ℕ} {c : ℝ}

private lemma loss_nonneg (hk : 0 < k) (h : k ≤ M) :
    0 ≤ samplingLoss M k := by
  have hu : (k : ℝ) ≤ M := by exact_mod_cast h
  have hv : (1 : ℝ) ≤ M := by exact_mod_cast hk.trans_le h
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hv))

private lemma loss_pos (hk : 0 < k) (h : k < M) :
    0 < samplingLoss M k := by
  have hu : (k : ℝ) < M := by exact_mod_cast h
  have hv : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  unfold samplingLoss
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr hu))
    (mul_pos (by positivity) (sub_pos.mpr hv))

private lemma requirement_iff (hk : 0 < k) (h : k ≤ M) (hc : 0 ≤ c) :
    stratumRequirement M c ≤ k ↔ samplingLoss M k ≤ c := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hk.trans_le h
  have hu : (1 : ℝ) ≤ M := by exact_mod_cast hk.trans_le h
  have hd := add_pos_of_pos_of_nonneg hm (mul_nonneg hc (sub_nonneg.mpr hu))
  rw [stratumRequirement, Nat.ceil_le, div_le_iff₀ hd]
  rcases hu.eq_or_lt with he | he
  · have hM : M = 1 := by exact_mod_cast he.symm
    have h1 : k = 1 := by omega
    simp [hM, h1, samplingLoss, hc]
  · have hp : 0 < (k : ℝ) * (M - 1 : ℝ) := mul_pos (by positivity) (sub_pos.mpr he)
    rw [samplingLoss, div_le_iff₀ hp]
    constructor <;> intro hi <;> linarith only [hi]

private lemma requirement_pos (hM : 0 < M) (hc : 0 ≤ c) :
    0 < stratumRequirement M c := by
  have hu : (1 : ℝ) ≤ M := by exact_mod_cast hM
  exact Nat.ceil_pos.mpr (div_pos (by positivity)
    (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hc (sub_nonneg.mpr hu))))

private lemma loss_antitone (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ M) :
    samplingLoss M l ≤ samplingLoss M k := by
  have h := hkl.trans hl
  have hc := loss_nonneg hk h
  exact (requirement_iff (hk.trans_le hkl) hl hc).mp
    (((requirement_iff hk h hc).mpr le_rfl).trans hkl)

end Coefficients

section Decomposition

private lemma populationSS_nonneg (y : U → ℝ) : 0 ≤ populationSS y :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma shift_ss (y : U → ℝ) (c : ℝ) :
    ∑ i, (y i - c) ^ 2 =
      populationSS y + (Fintype.card U : ℝ) * (populationMean y - c) ^ 2 := by
  have zero : ∑ i, (y i - populationMean y) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      show ∑ i, y i = (Fintype.card U : ℝ) * populationMean y from
        populationTotal_eq_card_mul_mean y, sub_self]
  have h (i : U) : (y i - c) ^ 2 =
      (y i - populationMean y) ^ 2 +
      (2 * (populationMean y - c) * (y i - populationMean y) + (populationMean y - c) ^ 2) := by
    ring
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_add_distrib,
    ← mul_sum, zero, mul_zero, zero_add, sum_const, card_univ, nsmul_eq_mul]
  rfl

private lemma populationSS_variance (y : U → ℝ) :
    populationSS y = (Fintype.card U - 1 : ℝ) * populationVariance y := by
  by_cases h : Fintype.card U = 1
  · have he := Fintype.card_le_one_iff.mp h.le
    have hs : ∀ i, y i = populationMean y := by
      intro i
      have eq : y = fun _ => y i := funext fun j => congrArg y (he j i)
      rw [eq, populationMean, sum_const, card_univ, h]
      simp
    simp [populationSS, hs, h]
  · have hc : (Fintype.card U - 1 : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast h)
    rw [populationVariance, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rfl

variable [DecidableEq B]

/-- Population analysis of variance for a finite stratification, with
zero contribution from any empty stratum. -/
theorem populationSS_stratified
    (st : U → B) (y : U → ℝ) :
    populationSS y =
      (∑ b, populationSS (fun i : Stratum st b => y i)) +
        betweenStrataSS st y := by
  unfold populationSS betweenStrataSS
  rw [← Fintype.sum_fiberwise st (fun i => (y i - populationMean y) ^ 2),
    ← sum_add_distrib]
  exact sum_congr rfl fun b _ => shift_ss (fun i : Stratum st b => y i) (populationMean y)

end Decomposition

section DesignVariance

private lemma scaled_loss (y : U → ℝ) {m : ℕ} (hm : m ≤ Fintype.card U) (hp : 0 < m) :
    (Fintype.card U : ℝ) ^ 2 *
        ((1 - m / (Fintype.card U : ℝ)) * populationVariance y / m) =
      samplingLoss (Fintype.card U) m * populationSS y := by
  have hN : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp.trans_le hm).ne'
  have he : (Fintype.card U : ℝ) ^ 2 * (1 - m / (Fintype.card U : ℝ)) =
      (Fintype.card U : ℝ) * (Fintype.card U - m : ℝ) := by
    field_simp
  rw [← mul_div_assoc, ← mul_assoc, he, samplingLoss, populationVariance, populationSS]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable [DecidableEq U]

/-- On the scale of a population total the simple-sample variance is
a single coefficient times the population sum of squares. -/
theorem srs_mean_variance_scaled
    (m : ℕ)
    -- USER-INPUT: Sample size fits the population.
    (hm : m ≤ Fintype.card U)
    -- USER-INPUT: The sample is nonempty.
    (hp : 0 < m) (y : U → ℝ) :
    (Fintype.card U : ℝ) ^ 2 *
        pmfVar (simpleRandomSampling m hm) (sampleMean y) =
      samplingLoss (Fintype.card U) m * populationSS y := by
  rw [srs_sampleMean_variance m hm hp.ne', scaled_loss y hm hp]

variable [DecidableEq B] [Nonempty B]

omit [DecidableEq U] [DecidableEq B] in
private lemma total_pos {M n : B → ℕ} {m : ℕ} (h : FitsStrata M n m) : 0 < m := by
  rw [← h.2.2]
  exact sum_pos (fun b _ => h.1 b) univ_nonempty

omit [Nonempty B] [DecidableEq U] in
private lemma total_le {st : U → B} {n : B → ℕ} {m : ℕ}
    (h : FitsStrata (stratumSize st) n m) : m ≤ Fintype.card U := by
  classical
  rw [← h.2.2, ← sum_card_stratum st]
  exact sum_le_sum fun b _ => h.2.1 b

/-- On the scale of a population total, the variance of a stratified
mean is a weighted sum of the within-stratum sums of squares. -/
theorem stratifiedSRS_variance_scaled
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m) (y : U → ℝ) :
    (Fintype.card U : ℝ) ^ 2 *
        pmfVar (stratifiedSRS st n h.2.1)
          (stratifiedMeanEstimator st y) =
      ∑ b, samplingLoss (stratumSize st b) (n b) *
        populationSS (fun i : Stratum st b => y i) := by
  have hN : (Fintype.card U : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((total_pos h).trans_le (total_le h)).ne'
  rw [stratifiedSRS_mean_variance st n h.2.1 (fun i => (h.1 i).ne'), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hN]
  exact scaled_loss _ (h.2.1 b) (h.1 b)

end DesignVariance

section Peak

variable [Nonempty B] {M n : B → ℕ} {m : ℕ}

private lemma loss_le_peak (M n : B → ℕ) (b : B) :
    samplingLoss (M b) (n b) ≤ peakSamplingLoss M n :=
  le_sup' (fun i => samplingLoss (M i) (n i)) (mem_univ b)

private lemma peak_le {c : ℝ} (h : ∀ b, samplingLoss (M b) (n b) ≤ c) :
    peakSamplingLoss M n ≤ c :=
  (sup'_le_iff _ _).mpr fun b _ => h b

private lemma max_loss (M n : B → ℕ) :
    ∃ b, samplingLoss (M b) (n b) = peakSamplingLoss M n := by
  obtain ⟨b, _, hb⟩ := exists_max_image univ (fun i => samplingLoss (M i) (n i)) univ_nonempty
  exact ⟨b, le_antisymm (loss_le_peak M n b) (peak_le fun j => hb j (mem_univ j))⟩

private lemma peak_nonneg (h : FitsStrata M n m) : 0 ≤ peakSamplingLoss M n := by
  obtain ⟨b, hb⟩ := max_loss M n
  rw [← hb]
  exact loss_nonneg (h.1 b) (h.2.1 b)

private lemma peak_pos (h : FitsStrata M n m) (hu : m < ∑ b, M b) :
    0 < peakSamplingLoss M n := by
  rw [← h.2.2] at hu
  obtain ⟨b, _, hb⟩ := exists_lt_of_sum_lt hu
  exact (loss_pos (h.1 b) hb).trans_le (loss_le_peak M n b)

omit [Fintype B] [Nonempty B] in
private lemma unsaturated (M n : B → ℕ) (b : B) (hb : n b ≤ M b)
    (hp : 0 < samplingLoss (M b) (n b)) : n b < M b := by
  exact hb.lt_of_ne fun he => by simp [samplingLoss, he] at hp

end Peak

section Contrast

variable [DecidableEq U] [DecidableEq B]

omit [DecidableEq U] in
private lemma ss_pos_of_ne (y : U → ℝ) (i j : U) (h : y i ≠ y j) : 0 < populationSS y := by
  apply sum_pos' (fun _ _ => sq_nonneg _)
  by_cases hi : y i = populationMean y
  · exact ⟨j, mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.mpr fun hj => h (hi.trans hj.symm))⟩
  · exact ⟨i, mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

-- All the squared deviations can be concentrated in one stratum.
omit [DecidableEq U] in
private lemma single_stratum_contrast (st : U → B) (b : B) (hb : 1 < stratumSize st b) :
    ∃ y : U → ℝ, 0 < populationSS y ∧ ∀ f : B → ℝ,
      (∑ d, f d * populationSS (fun i : Stratum st d => y i)) = f b * populationSS y := by
  classical
  have : Nontrivial (Stratum st b) := Fintype.one_lt_card_iff_nontrivial.mp hb
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Stratum st b)
  have hne : (i : U) ≠ j := fun he => hij (Subtype.ext he)
  let y : U → ℝ := fun u => (if u = i then 1 else 0) - (if u = j then 1 else 0)
  have zero : ∑ u, y u = 0 := by simp [y, sum_sub_distrib]
  have off (d : B) (hd : d ≠ b) (u : Stratum st d) : y u = 0 := by
    have h1 : (u : U) ≠ i := fun he => hd (u.property.symm.trans
      ((congrArg st he).trans i.property))
    have h2 : (u : U) ≠ j := fun he => hd (u.property.symm.trans
      ((congrArg st he).trans j.property))
    simp [y, h1, h2]
  have allzero (d : B) : ∑ u : Stratum st d, y u = 0 := by
    by_cases hd : d = b
    · subst d
      rw [← zero, ← Fintype.sum_fiberwise st y]
      symm
      refine sum_eq_single b (fun a _ ha => sum_eq_zero fun u _ => off a ha u) ?_
      simp
    · exact sum_eq_zero fun u _ => off d hd u
  have he (d : B) : populationSS (fun u : Stratum st d => y u) =
      ∑ u : Stratum st d, y u ^ 2 := by
    simp only [populationSS, populationMean, allzero d, mul_zero, sub_zero]
  have hout (d : B) (hd : d ≠ b) : populationSS (fun u : Stratum st d => y u) = 0 := by
    rw [he]
    exact sum_eq_zero fun u _ => by simp [off d hd u]
  have inside : populationSS y = populationSS (fun u : Stratum st b => y u) := by
    rw [populationSS_stratified st, sum_eq_single b (fun d _ hd => hout d hd) (by simp)]
    simp [betweenStrataSS, populationMean, zero, allzero]
  refine ⟨y, ss_pos_of_ne y i j ?_, ?_⟩
  · norm_num [y, hne, hne.symm]
  · intro f
    rw [inside]
    refine sum_eq_single b (fun d _ hd => ?_) (by simp)
    rw [hout d hd, mul_zero]

end Contrast

section Guarantee

variable [DecidableEq U] [DecidableEq B] [Nonempty B]
  {st : U → B} {n : B → ℕ} {m : ℕ}

omit [DecidableEq U] in
private lemma ss_bound (h : FitsStrata (stratumSize st) n m) (y : U → ℝ) :
    (∑ b, samplingLoss (stratumSize st b) (n b) *
        populationSS (fun i : Stratum st b => y i)) ≤
      peakSamplingLoss (stratumSize st) n * populationSS y := by
  rw [populationSS_stratified st, mul_add, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun b _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_right (loss_le_peak _ _ b) (populationSS_nonneg _)
  · exact mul_nonneg (peak_nonneg h) (sum_nonneg fun _ _ => by positivity)

private lemma ss_attained (h : FitsStrata (stratumSize st) n m)
    (hp : 0 < peakSamplingLoss (stratumSize st) n) :
    ∃ y : U → ℝ, 0 < populationSS y ∧
      (Fintype.card U : ℝ) ^ 2 * pmfVar (stratifiedSRS st n h.2.1)
        (stratifiedMeanEstimator st y) = peakSamplingLoss (stratumSize st) n * populationSS y := by
  obtain ⟨b, hb⟩ := max_loss (stratumSize st) n
  rw [← hb] at hp
  have hlt := unsaturated _ _ b (h.2.1 b) hp
  obtain ⟨y, hy, he⟩ := single_stratum_contrast st b (lt_of_le_of_lt (h.1 b) hlt)
  refine ⟨y, hy, ?_⟩
  rw [stratifiedSRS_variance_scaled st n m h, he (fun i => samplingLoss (stratumSize st i) (n i)),
    hb]

omit [DecidableEq U] in
private lemma size_sq_pos (h : FitsStrata (stratumSize st) n m) :
    0 < (Fintype.card U : ℝ) ^ 2 := by
  have : 0 < Fintype.card U := (total_pos h).trans_le (total_le h)
  positivity

/-- Exact criterion for a uniform variance bound relative to a simple
random sample of the same size. No division by a variance is needed. -/
theorem stratifiedSRS_bound_iff
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m)
    -- USER-INPUT: The sample fits the population.
    (hm : m ≤ Fintype.card U) (q : ℝ)
    -- USER-INPUT: Nonnegative comparison factor.
    (hq : 0 ≤ q) :
    (∀ y : U → ℝ, pmfVar (stratifiedSRS st n h.2.1)
        (stratifiedMeanEstimator st y) ≤
      q * pmfVar (simpleRandomSampling m hm) (sampleMean y)) ↔
    peakSamplingLoss (stratumSize st) n ≤
      q * samplingLoss (Fintype.card U) m := by
  have pos := size_sq_pos h
  have rhs (y : U → ℝ) :
      (Fintype.card U : ℝ) ^ 2 *
          (q * pmfVar (simpleRandomSampling m hm) (sampleMean y)) =
        q * samplingLoss (Fintype.card U) m * populationSS y := by
    rw [mul_left_comm, srs_mean_variance_scaled m hm (total_pos h), mul_assoc]
  constructor
  · intro hall
    by_contra! hlt
    have hp := (mul_nonneg hq (loss_nonneg (total_pos h) hm)).trans_lt hlt
    obtain ⟨y, hy, he⟩ := ss_attained h hp
    have ht := mul_le_mul_of_nonneg_left (hall y) pos.le
    rw [he, rhs] at ht
    exact (mul_lt_mul_of_pos_right hlt hy).not_ge ht
  · intro hi y
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [stratifiedSRS_variance_scaled st n m h, rhs]
    exact (ss_bound h y).trans (mul_le_mul_of_nonneg_right hi (populationSS_nonneg y))

/-- Below a census the worst factor is attained for a population
with positive simple-sample variance. -/
theorem stratifiedSRS_worst_case
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m)
    -- USER-INPUT: A proper subsample.
    (hm : m < Fintype.card U) :
    ∃ y : U → ℝ,
      0 < pmfVar (simpleRandomSampling m hm.le)
        (sampleMean y) ∧
      pmfVar (stratifiedSRS st n h.2.1)
          (stratifiedMeanEstimator st y) =
        peakSamplingLoss (stratumSize st) n /
          samplingLoss (Fintype.card U) m *
        pmfVar (simpleRandomSampling m hm.le) (sampleMean y) := by
  have hlt : m < ∑ b, stratumSize st b := by
    rwa [show (∑ b, stratumSize st b) = Fintype.card U from sum_card_stratum st]
  obtain ⟨y, hy, he⟩ := ss_attained h (peak_pos h hlt)
  have h0 := srs_mean_variance_scaled m hm.le (total_pos h) y
  have hp := loss_pos (total_pos h) hm
  refine ⟨y, ?_, ?_⟩
  · apply (mul_lt_mul_iff_right₀ (size_sq_pos h)).mp
    rw [mul_zero, h0]
    exact mul_pos hp hy
  · apply mul_left_cancel₀ (size_sq_pos h).ne'
    rw [he, mul_left_comm, h0, ← mul_assoc, div_mul_cancel₀ _ hp.ne']

end Guarantee

section Rates

variable {M K k N m : ℕ}

private lemma ratio_le (hk : 0 < k) (hm : 0 < m) (h : k * N ≤ m * M) :
    (N : ℝ) / m ≤ (M : ℝ) / k := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm, mul_comm (M : ℝ)]
  exact_mod_cast h

private lemma size_factor_lt (hM : 1 < M) (h : M < N) :
    (N : ℝ) / (N - 1 : ℝ) < (M : ℝ) / (M - 1 : ℝ) := by
  have h1 : (1 : ℝ) < M := by exact_mod_cast hM
  have h2 : (M : ℝ) < N := by exact_mod_cast h
  rw [div_lt_div_iff₀ (sub_pos.mpr (h1.trans h2)) (sub_pos.mpr h1)]
  linarith only [h2]

private lemma loss_split (hk : 0 < k) (hM : 1 < M) :
    samplingLoss M k = (M : ℝ) / (M - 1 : ℝ) * (M / (k : ℝ) - 1) := by
  have hp : (0 : ℝ) < M - 1 := sub_pos.mpr (by exact_mod_cast hM)
  unfold samplingLoss
  field_simp

private lemma subunit (hm : m < N) (hM : 0 < M)
    (h : k * N ≤ m * M) : k < M := by
  by_contra! hbad
  have hx := Nat.mul_lt_mul_of_pos_right hm hM
  rw [mul_comm N] at hx
  exact (h.trans_lt hx).not_ge (Nat.mul_le_mul_right N hbad)

private lemma loss_lt_of_rate (hk : 0 < k) (hh : k ≤ M) (hp : 0 < m) (hm : m < N)
    (hlt : M < N) (hr : k * N ≤ m * M) : samplingLoss N m < samplingLoss M k := by
  have hM : 1 < M := lt_of_le_of_lt hk (subunit hm (hk.trans_le hh) hr)
  have h1 : (1 : ℝ) < M := by exact_mod_cast hM
  have h2 : (1 : ℝ) < N / (m : ℝ) := (one_lt_div (by positivity)).mpr (by exact_mod_cast hm)
  rw [loss_split hp (hM.trans hlt), loss_split hk hM]
  exact (mul_lt_mul_of_pos_right (size_factor_lt hM hlt) (sub_pos.mpr h2)).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub (ratio_le hk hp hr) le_rfl)
      (div_nonneg (by positivity) (sub_nonneg.mpr h1.le)))

end Rates

section StrictComparisons

variable [DecidableEq U] [DecidableEq B]

omit [DecidableEq U] in
private lemma stratum_lt [Nontrivial B] {st : U → B} {n : B → ℕ} {m : ℕ}
    (h : FitsStrata (stratumSize st) n m) (b : B) : stratumSize st b < Fintype.card U := by
  obtain ⟨d, hd⟩ := exists_ne b
  have hp : 0 < stratumSize st d := (h.1 d).trans_le (h.2.1 d)
  obtain ⟨i⟩ : Nonempty (Stratum st d) := Fintype.card_pos_iff.mp hp
  exact Fintype.card_subtype_lt (p := fun u => st u = b) (x := i.val)
    (fun he => hd (i.property.symm.trans he))

/-- With two or more strata, every noncensus allocation has a
population on which the stratified mean is strictly less precise. -/
theorem stratifiedSRS_can_lose
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: At least two strata.
    (hB : 1 < Fintype.card B)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m)
    -- USER-INPUT: A proper subsample.
    (hm : m < Fintype.card U) :
    ∃ y : U → ℝ,
      pmfVar (simpleRandomSampling m hm.le) (sampleMean y) <
      pmfVar (stratifiedSRS st n h.2.1)
        (stratifiedMeanEstimator st y) := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hB
  have hs : ∑ b, n b * Fintype.card U ≤ ∑ b, m * stratumSize st b := by
    rw [← sum_mul, h.2.2, ← mul_sum, show ∑ b, stratumSize st b = Fintype.card U from
      sum_card_stratum st]
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty hs
  have hlt := loss_lt_of_rate (h.1 b) (h.2.1 b) (total_pos h) hm (stratum_lt h b) hb
  by_contra! hall
  have hu := (stratifiedSRS_bound_iff st n m h hm.le 1 zero_le_one).mp
    (fun y => by simpa only [one_mul] using hall y)
  rw [one_mul] at hu
  exact hlt.not_ge ((loss_le_peak _ _ b).trans hu)

/-- A response constant within strata but varying between strata
can remove all sampling variance, strictly improving on simple sampling. -/
theorem stratifiedSRS_can_gain
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: At least two strata.
    (hB : 1 < Fintype.card B)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m)
    -- USER-INPUT: A proper subsample.
    (hm : m < Fintype.card U) :
    ∃ y : U → ℝ, pmfVar (stratifiedSRS st n h.2.1)
        (stratifiedMeanEstimator st y) = 0 ∧
      0 < pmfVar (simpleRandomSampling m hm.le)
        (sampleMean y) := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hB
  obtain ⟨b, d, hbd⟩ := exists_pair_ne B
  have hp (e : B) : Nonempty (Stratum st e) :=
    Fintype.card_pos_iff.mp ((h.1 e).trans_le (h.2.1 e))
  obtain ⟨i⟩ := hp b
  obtain ⟨j⟩ := hp d
  let y : U → ℝ := fun u => if st u = b then 1 else 0
  refine ⟨y, ?_, ?_⟩
  · rw [stratifiedSRS_mean_variance st n h.2.1 (fun e => (h.1 e).ne')]
    refine sum_eq_zero fun e _ => ?_
    have he : (fun u : Stratum st e => y u) =
        fun _ => if e = b then (1 : ℝ) else 0 := by
      funext u
      simp only [y, u.property]
    rw [he, populationVariance_const]
    ring
  · have ht : y i ≠ y j := by simp [y, i.property, j.property, hbd.symm]
    apply (mul_lt_mul_iff_right₀ (size_sq_pos h)).mp
    rw [mul_zero, srs_mean_variance_scaled m hm.le (total_pos h)]
    exact mul_pos (loss_pos (total_pos h) hm) (ss_pos_of_ne y i j ht)

end StrictComparisons

section Budget

variable [DecidableEq B] {M n : B → ℕ} {m : ℕ}

/-- Add one draw in a selected stratum. -/
def addStratumDraw (n : B → ℕ) (b i : B) : ℕ :=
  n i + if i = b then 1 else 0

private lemma add_draw_valid (h : FitsStrata M n m) (b : B) (hb : n b < M b) :
    FitsStrata M (addStratumDraw n b) (m + 1) := by
  refine ⟨fun i => (h.1 i).trans_le (Nat.le_add_right _ _), ?_, ?_⟩
  · intro i
    by_cases hi : i = b
    · subst i
      simpa [addStratumDraw] using Nat.succ_le_of_lt hb
    · simpa [addStratumDraw, hi] using h.2.1 i
  · simp [addStratumDraw, sum_add_distrib, h.2.2]

-- If the lower counts fit the budget, keep adding to a nonfull
-- stratum until the budget is exhausted.
omit [DecidableEq B] in
private lemma extend_counts (lo : B → ℕ) (hp : ∀ i, 0 < lo i) (hu : ∀ i, lo i ≤ M i)
    (hl : ∑ i, lo i ≤ m) (hm : m ≤ ∑ i, M i) :
    ∃ x, FitsStrata M x m ∧ ∀ i, lo i ≤ x i := by
  classical
  induction m, hl using Nat.le_induction with
  | base => exact ⟨lo, ⟨hp, hu, rfl⟩, fun _ => le_rfl⟩
  | succ k hk ih =>
    obtain ⟨x, hx, hxl⟩ := ih (Nat.le_of_succ_le hm)
    have hlt : ∑ i, x i < ∑ i, M i := by
      rw [hx.2.2]
      exact hm
    obtain ⟨i, _, hi⟩ := exists_lt_of_sum_lt hlt
    exact ⟨_, add_draw_valid hx i hi, fun j => (hxl j).trans (Nat.le_add_right _ _)⟩

variable [Nonempty B]

omit [DecidableEq B] in
private lemma feasible_peak_iff (hM : ∀ i, 0 < M i) (hm : m ≤ ∑ i, M i) {c : ℝ} (hc : 0 ≤ c) :
    (∃ n, FitsStrata M n m ∧ peakSamplingLoss M n ≤ c) ↔
      ∑ i, stratumRequirement (M i) c ≤ m := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact (sum_le_sum fun i _ => (requirement_iff (hx.1 i) (hx.2.1 i) hc).mpr
      ((loss_le_peak M x i).trans he)).trans_eq hx.2.2
  · intro hl
    have hu (i : B) : stratumRequirement (M i) c ≤ M i := by
      rw [requirement_iff (hM i) le_rfl hc]
      simpa [samplingLoss] using hc
    obtain ⟨x, hx, hx'⟩ := extend_counts _ (fun i => requirement_pos (hM i) hc) hu hl hm
    exact ⟨x, hx, peak_le fun i => (requirement_iff (hx.1 i) (hx.2.1 i) hc).mp (hx' i)⟩

variable [DecidableEq U]

/-- A fixed budget permits a uniform variance guarantee precisely
when it covers the sum of the minimum stratum sample sizes. -/
theorem stratifiedSRS_budget_iff
    (st : U → B) (m : ℕ)
    -- USER-INPUT: Every stratum contains a unit.
    (hs : ∀ b, 0 < stratumSize st b)
    -- USER-INPUT: The budget is positive.
    (hp : 0 < m)
    -- USER-INPUT: The budget fits the population.
    (hm : m ≤ Fintype.card U) (q : ℝ)
    -- USER-INPUT: Nonnegative comparison factor.
    (hq : 0 ≤ q) :
    (∃ n, ∃ h : FitsStrata (stratumSize st) n m,
      ∀ y : U → ℝ, pmfVar (stratifiedSRS st n h.2.1)
          (stratifiedMeanEstimator st y) ≤
        q * pmfVar (simpleRandomSampling m hm)
          (sampleMean y)) ↔
    ∑ b, stratumRequirement (stratumSize st b)
        (q * samplingLoss (Fintype.card U) m) ≤ m := by
  have hu : m ≤ ∑ b, stratumSize st b := hm.trans_eq (sum_card_stratum st).symm
  rw [← feasible_peak_iff hs hu (mul_nonneg hq (loss_nonneg hp hm))]
  constructor
  · rintro ⟨n, h, he⟩
    exact ⟨n, h, (stratifiedSRS_bound_iff st n m h hm q hq).mp he⟩
  · rintro ⟨n, h, he⟩
    exact ⟨n, h, (stratifiedSRS_bound_iff st n m h hm q hq).mpr he⟩

end Budget

section Allocation

/-- The loss just before the last extra draw in each stratum is at
least every current loss. The initial one draw per stratum is exempt. -/
def GreedyStrata (M n : B → ℕ) : Prop :=
  ∀ i, 1 < n i → ∀ j, samplingLoss (M j) (n j) ≤ samplingLoss (M i) (n i - 1)

variable [Nonempty B]

/-- The last-draw inequalities guarantee the smallest possible peak
loss among all allocations of the same budget. -/
theorem greedyStrata_peak_min
    (M n z : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible current counts totaling m.
    (h : FitsStrata M n m)
    -- USER-INPUT: Last-draw inequalities.
    (hg : GreedyStrata M n)
    -- USER-INPUT: Feasible alternative totaling m.
    (hz : FitsStrata M z m) :
    peakSamplingLoss M n ≤ peakSamplingLoss M z := by
  by_cases he : ∀ i, n i ≤ z i
  · have hsame : n = z := by
      funext i
      refine le_antisymm (he i) ?_
      by_contra! hlt
      have ht := sum_lt_sum (s := univ) (fun j _ => he j) ⟨i, mem_univ i, hlt⟩
      rw [h.2.2, hz.2.2] at ht
      exact ht.false
    rw [hsame]
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hp := hz.1 i
    have hl : n i - 1 ≤ M i := (Nat.sub_le _ _).trans (h.2.1 i)
    have hd := loss_antitone hp (Nat.le_sub_one_of_lt hi) hl
    exact peak_le fun j => ((hg i (by omega) j).trans hd).trans (loss_le_peak _ _ i)

variable [DecidableEq B]

/-- Below a census, putting one more draw in any stratum currently
having greatest loss preserves the last-draw inequalities and feasibility. -/
theorem greedyStrata_step
    (M n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible current counts totaling m.
    (h : FitsStrata M n m)
    -- USER-INPUT: Last-draw inequalities.
    (hg : GreedyStrata M n)
    -- USER-INPUT: At least one unit remains.
    (hr : m < ∑ i, M i) (b : B)
    -- USER-INPUT: A stratum with greatest current loss.
    (hb : samplingLoss (M b) (n b) =
      peakSamplingLoss M n) :
    FitsStrata M (addStratumDraw n b) (m + 1) ∧
      GreedyStrata M (addStratumDraw n b) := by
  have hp := peak_pos h hr
  rw [← hb] at hp
  have hx := add_draw_valid h b (unsaturated M n b (h.2.1 b) hp)
  refine ⟨hx, ?_⟩
  intro i hi j
  refine (loss_antitone (h.1 j) (Nat.le_add_right _ _) (hx.2.1 j)).trans ?_
  by_cases he : i = b
  · subst i
    simpa [addStratumDraw] using (loss_le_peak M n j).trans_eq hb.symm
  · simp only [addStratumDraw, ite_eq_right he, add_zero] at hi ⊢
    exact hg i hi j

omit [DecidableEq B] in
/-- Starting at one per stratum and increasing a current maximum
gives feasible counts satisfying the last-draw inequalities for any budget. -/
theorem greedyStrata_exists
    (M : B → ℕ) (m : ℕ)
    -- USER-INPUT: Every stratum contains a unit.
    (hp : ∀ i, 0 < M i)
    -- USER-INPUT: At least one draw per stratum.
    (hl : Fintype.card B ≤ m)
    -- USER-INPUT: Budget within the population.
    (hu : m ≤ ∑ i, M i) :
    ∃ n, FitsStrata M n m ∧ GreedyStrata M n := by
  classical
  induction m, hl using Nat.le_induction with
  | base =>
    refine ⟨fun _ => 1, ⟨fun _ => Nat.zero_lt_one, hp, by simp⟩, ?_⟩
    exact fun _ hi => False.elim (lt_irrefl _ hi)
  | succ k hk ih =>
    obtain ⟨x, hx, hg⟩ := ih (Nat.le_of_succ_le hu)
    obtain ⟨b, hb⟩ := max_loss M x
    exact ⟨_, greedyStrata_step M x k hx hg hu b hb⟩

end Allocation

section Optimality

variable [DecidableEq U] [DecidableEq B] [Nonempty B]

omit [DecidableEq U] [DecidableEq B] in
private lemma peak_census {M n : B → ℕ} {m : ℕ} (h : FitsStrata M n m)
    (ht : m = ∑ i, M i) : peakSamplingLoss M n = 0 := by
  obtain ⟨b, hb⟩ := max_loss M n
  have he : n b = M b := by
    refine le_antisymm (h.2.1 b) ?_
    by_contra! hlt
    have hs := sum_lt_sum (s := univ) (fun i _ => h.2.1 i) ⟨b, mem_univ b, hlt⟩
    rw [h.2.2, ht] at hs
    exact hs.false
  rw [← hb, he]
  simp [samplingLoss]

/-- The last-draw inequalities give a minimax variance guarantee
over all response vectors and all admissible allocations. The least
nonnegative multiplier is zero for a census. -/
theorem stratifiedSRS_minimax
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m)
    -- USER-INPUT: Last-draw inequalities.
    (hg : GreedyStrata (stratumSize st) n)
    -- USER-INPUT: The budget fits the population.
    (hm : m ≤ Fintype.card U) :
    IsLeast {q : ℝ | 0 ≤ q ∧
      ∃ z, ∃ hz : FitsStrata (stratumSize st) z m,
        ∀ y : U → ℝ, pmfVar (stratifiedSRS st z hz.2.1)
            (stratifiedMeanEstimator st y) ≤
          q * pmfVar (simpleRandomSampling m hm)
            (sampleMean y)}
      (peakSamplingLoss (stratumSize st) n /
        samplingLoss (Fintype.card U) m) := by
  have hp := total_pos h
  have hq := div_nonneg (peak_nonneg h) (loss_nonneg hp hm)
  constructor
  · refine ⟨hq, n, h, (stratifiedSRS_bound_iff st n m h hm _ hq).mpr ?_⟩
    rcases hm.eq_or_lt with he | he
    · have ht := he.trans (sum_card_stratum st).symm
      rw [peak_census h ht, zero_div, zero_mul]
    · rw [div_mul_cancel₀ _ (loss_pos hp he).ne']
  · rintro q ⟨hq', z, hz, hu⟩
    have he := (stratifiedSRS_bound_iff st z m hz hm q hq').mp hu
    rcases hm.eq_or_lt with hm' | hm'
    · rw [peak_census h (hm'.trans (sum_card_stratum st).symm), zero_div]
      exact hq'
    · exact (div_le_iff₀ (loss_pos hp hm')).mpr ((greedyStrata_peak_min _ _ _ _ h hg hz).trans he)

end Optimality

section Proportional

/-- Correction to the between-stratum sum of squares in the comparison
of proportional stratification with simple random sampling. -/
noncomputable def stratificationCorrection [DecidableEq B] (st : U → B) (y : U → ℝ) : ℝ :=
  ∑ b, (1 - (stratumSize st b : ℝ) / Fintype.card U) *
    populationVariance (fun i : Stratum st b => y i)

private lemma same_rate {M k N m : ℕ} (hk : 0 < k) (hp : 0 < m)
    (hr : k * N = m * M) : (M : ℝ) / k = (N : ℝ) / m := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm, mul_comm (N : ℝ)]
  exact_mod_cast hr.symm

private lemma proportional_coefficient {M k N m : ℕ} (hk : 0 < k) (h : k ≤ M)
    (hp : 0 < m) (hm : m ≤ N) (hr : k * N = m * M) (v : ℝ) :
    samplingLoss M k * ((M - 1 : ℝ) * v) =
      samplingLoss N m * ((M - 1 : ℝ) * v + (1 - (M : ℝ) / N) * v) := by
  rcases hm.eq_or_lt with he | he
  · have hx : k = M := by
      rw [← he, mul_comm m M] at hr
      exact Nat.eq_of_mul_eq_mul_right hp hr
    simp [samplingLoss, he, hx]
  have hM : 1 < M := lt_of_le_of_lt hk (subunit he (hk.trans_le h) hr.le)
  have hN : 1 < N := lt_of_le_of_lt hp he
  have hd : (0 : ℝ) < M - 1 := sub_pos.mpr (by exact_mod_cast hM)
  have hd' : (0 : ℝ) < N - 1 := sub_pos.mpr (by exact_mod_cast hN)
  rw [loss_split hk hM, loss_split hp hN, same_rate hk hp hr]
  field_simp
  ring

variable [DecidableEq U] [DecidableEq B] [Nonempty B]

/-- Exact gain for a common sampling fraction. The finite-population
correction in each stratum can reverse the precision comparison. -/
theorem stratifiedSRS_proportional_gap
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m)
    -- USER-INPUT: The budget fits the population.
    (hm : m ≤ Fintype.card U)
    -- USER-INPUT: Common sampling fraction.
    (hr : ∀ b, n b * Fintype.card U = m * stratumSize st b)
    (y : U → ℝ) :
    pmfVar (simpleRandomSampling m hm) (sampleMean y) -
        pmfVar (stratifiedSRS st n h.2.1)
          (stratifiedMeanEstimator st y) =
      samplingLoss (Fintype.card U) m /
        (Fintype.card U : ℝ) ^ 2 *
        (betweenStrataSS st y -
          stratificationCorrection st y) := by
  have term (b : B) : samplingLoss (stratumSize st b) (n b) *
        populationSS (fun i : Stratum st b => y i) =
      samplingLoss (Fintype.card U) m *
        (populationSS (fun i : Stratum st b => y i) +
          (1 - (stratumSize st b : ℝ) / Fintype.card U) *
            populationVariance (fun i : Stratum st b => y i)) := by
    rw [populationSS_variance]
    exact proportional_coefficient (h.1 b) (h.2.1 b) (total_pos h) hm (hr b) _
  apply mul_left_cancel₀ (size_sq_pos h).ne'
  rw [mul_sub, srs_mean_variance_scaled m hm (total_pos h),
    stratifiedSRS_variance_scaled st n m h, sum_congr rfl fun i _ => term i,
    ← mul_sum, sum_add_distrib, populationSS_stratified st, stratificationCorrection,
    ← mul_assoc _ (_ / _), mul_div_cancel₀ _ (size_sq_pos h).ne']
  ring

/-- The sign of the population comparison, including the exact
equality case. A census is excluded since both variances then vanish. -/
theorem stratifiedSRS_proportional_compare
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m)
    -- USER-INPUT: A proper subsample.
    (hm : m < Fintype.card U)
    -- USER-INPUT: Common sampling fraction.
    (hr : ∀ b, n b * Fintype.card U = m * stratumSize st b)
    (y : U → ℝ) :
    let v := pmfVar (stratifiedSRS st n h.2.1)
      (stratifiedMeanEstimator st y)
    let u := pmfVar (simpleRandomSampling m hm.le)
      (sampleMean y)
    let d := betweenStrataSS st y
    let c := stratificationCorrection st y
    (v < u ↔ c < d) ∧ (v = u ↔ c = d) ∧ (u < v ↔ d < c) := by
  dsimp only
  have he := stratifiedSRS_proportional_gap st n m h hm.le hr y
  have hp := div_pos (loss_pos (total_pos h) hm) (size_sq_pos h)
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, he, mul_pos_iff_of_pos_left hp, sub_pos]
  · rw [eq_comm, ← sub_eq_zero, he, mul_eq_zero, or_iff_right hp.ne', sub_eq_zero, eq_comm]
  · rw [← sub_neg, he]
    simpa only [mul_zero, sub_neg] using
      (mul_lt_mul_iff_right₀ (b := betweenStrataSS st y - stratificationCorrection st y)
        (c := 0) hp)

omit [DecidableEq U] in
/-- Under proportional allocation the smallest stratum determines
the worst variance ratio. The minimum stratum has at least two units
because the common sampling fraction is strictly below one. -/
theorem stratifiedSRS_proportional_worst
    (st : U → B) (n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata (stratumSize st) n m)
    -- USER-INPUT: A proper subsample.
    (hm : m < Fintype.card U)
    -- USER-INPUT: Common sampling fraction.
    (hr : ∀ b, n b * Fintype.card U = m * stratumSize st b)
    (b : B)
    -- USER-INPUT: A stratum of minimum size.
    (hb : ∀ i, stratumSize st b ≤ stratumSize st i) :
    peakSamplingLoss (stratumSize st) n /
        samplingLoss (Fintype.card U) m =
      (stratumSize st b : ℝ) * (Fintype.card U - 1 : ℝ) /
        ((Fintype.card U : ℝ) * (stratumSize st b - 1 : ℝ)) := by
  have hp := total_pos h
  have hN : 1 < Fintype.card U := lt_of_le_of_lt hp hm
  have hM (i : B) : 1 < stratumSize st i :=
    lt_of_le_of_lt (h.1 i) (subunit hm ((h.1 i).trans_le (h.2.1 i)) (hr i).le)
  have hpos : 0 < Fintype.card U / (m : ℝ) - 1 :=
    sub_pos.mpr ((one_lt_div (by positivity)).mpr (by exact_mod_cast hm))
  have hmax : peakSamplingLoss (stratumSize st) n =
      samplingLoss (stratumSize st b) (n b) := by
    refine le_antisymm (peak_le fun i => ?_) (loss_le_peak _ _ b)
    rw [loss_split (h.1 i) (hM i), loss_split (h.1 b) (hM b),
      same_rate (h.1 i) hp (hr i), same_rate (h.1 b) hp (hr b)]
    apply mul_le_mul_of_nonneg_right _ hpos.le
    rcases (hb i).eq_or_lt with he | he
    · rw [he]
    exact (size_factor_lt (hM b) he).le
  rw [hmax, loss_split (h.1 b) (hM b), same_rate (h.1 b) hp (hr b), loss_split hp hN,
    mul_div_mul_right _ _ hpos.ne']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end Proportional

section Tests

/-- Minimum for a strict bound. An answer above the stratum size
signals that strict improvement in this stratum is impossible. -/
noncomputable def strictStratumRequirement (M : ℕ) (c : ℝ) : ℕ :=
  let r := stratumRequirement M c
  if samplingLoss M r = c then r + 1 else r

private lemma requirement_at_loss {M k : ℕ} (hp : 0 < k) (hu : k ≤ M) :
    stratumRequirement M (samplingLoss M k) = k := by
  have hM := hp.trans_le hu
  rcases (show 1 ≤ M from hM).eq_or_lt with he | he
  · have h : k = 1 := by omega
    simp [stratumRequirement, ← he, h]
  have hd : (0 : ℝ) < M - 1 := sub_pos.mpr (by exact_mod_cast he)
  have hv : (M : ℝ) ^ 2 / (M + samplingLoss M k * (M - 1 : ℝ)) = k := by
    apply (div_eq_iff (add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (loss_nonneg hp hu) hd.le)).ne').mpr
    unfold samplingLoss
    field_simp
    ring
  rw [stratumRequirement, hv, Nat.ceil_natCast]

private lemma strict_requirement_iff {M k : ℕ} {c : ℝ} (hp : 0 < k) (hu : k ≤ M)
    (hc : 0 ≤ c) : strictStratumRequirement M c ≤ k ↔ samplingLoss M k < c := by
  have hb : stratumRequirement M c ≤ strictStratumRequirement M c := by
    unfold strictStratumRequirement
    dsimp only
    split <;> omega
  constructor
  · intro hs
    refine ((requirement_iff hp hu hc).mp (hb.trans hs)).lt_of_ne ?_
    intro he
    rw [← he, strictStratumRequirement] at hs
    simp [requirement_at_loss hp hu] at hs
  · intro hl
    have hr := (requirement_iff hp hu hc).mpr hl.le
    unfold strictStratumRequirement
    dsimp only
    split
    · rename_i he
      exact Nat.succ_le_of_lt (hr.lt_of_ne fun hk => hl.ne (hk ▸ he))
    · exact hr

private lemma requirement_zero {M : ℕ} (hp : 0 < M) : stratumRequirement M 0 = M := by
  simpa [samplingLoss] using requirement_at_loss hp (le_refl M)

variable [Nonempty B] {M n : B → ℕ} {m : ℕ}

private lemma min_counts (h : FitsStrata M n m) (i : B) :
    stratumRequirement (M i) (peakSamplingLoss M n) ≤ n i :=
  (requirement_iff (h.1 i) (h.2.1 i) (peak_nonneg h)).mpr (loss_le_peak M n i)

private lemma strict_counts (h : FitsStrata M n m)
    (hs : ∑ i, strictStratumRequirement (M i) (peakSamplingLoss M n) ≤ m) :
    ∃ z, FitsStrata M z m ∧ peakSamplingLoss M z < peakSamplingLoss M n := by
  have hm : m ≤ ∑ i, M i := h.2.2.symm.le.trans (sum_le_sum fun i _ => h.2.1 i)
  have hM (i : B) := (h.1 i).trans_le (h.2.1 i)
  have hc : 0 < peakSamplingLoss M n := by
    refine (peak_nonneg h).lt_of_ne ?_
    intro he
    have hv : ∑ i, M i < ∑ i, strictStratumRequirement (M i) (peakSamplingLoss M n) := by
      refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
      rw [← he]
      simp [strictStratumRequirement, requirement_zero (hM i), samplingLoss]
    exact hv.not_ge (hs.trans hm)
  have hp (i : B) : 0 < strictStratumRequirement (M i) (peakSamplingLoss M n) := by
    have hv := requirement_pos (hM i) hc.le
    unfold strictStratumRequirement
    dsimp only
    split <;> omega
  have hu (i : B) : strictStratumRequirement (M i) (peakSamplingLoss M n) ≤ M i := by
    rw [strict_requirement_iff (hM i) le_rfl hc.le]
    simpa [samplingLoss] using hc
  classical
  obtain ⟨z, hz, hz'⟩ := extend_counts _ hp hu hs hm
  obtain ⟨i, hi⟩ := max_loss M z
  refine ⟨z, hz, ?_⟩
  rw [← hi]
  exact (strict_requirement_iff (hz.1 i) (hz.2.1 i) hc.le).mp (hz' i)

/-- Global optimality test for any proposed allocation, including
allocations that were not obtained by successive draws. -/
theorem peakSamplingLoss_min_iff
    (M n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata M n m) :
    (∀ z, FitsStrata M z m →
      peakSamplingLoss M n ≤ peakSamplingLoss M z) ↔
    m < ∑ i, strictStratumRequirement (M i)
      (peakSamplingLoss M n) := by
  constructor
  · intro optimal
    by_contra! hs
    obtain ⟨z, hz, he⟩ := strict_counts h hs
    exact he.not_ge (optimal z hz)
  · intro hs z hz
    by_contra! hl
    have hu (i : B) : strictStratumRequirement (M i) (peakSamplingLoss M n) ≤ z i :=
      (strict_requirement_iff (hz.1 i) (hz.2.1 i) (peak_nonneg h)).mpr
        ((loss_le_peak M z i).trans_lt hl)
    exact hs.not_ge ((sum_le_sum fun i _ => hu i).trans_eq hz.2.2)

-- Slack in the sum of the minimum counts allows an alternative:
-- increase one stratum attaining the maximum, then fill to budget.
private lemma alternative_counts (h : FitsStrata M n m)
    (hs : ∑ i, stratumRequirement (M i) (peakSamplingLoss M n) < m) :
    ∃ z, FitsStrata M z m ∧ z ≠ n ∧ peakSamplingLoss M z ≤ peakSamplingLoss M n := by
  classical
  have hm : m ≤ ∑ i, M i := h.2.2.symm.le.trans (sum_le_sum fun i _ => h.2.1 i)
  have hc : 0 < peakSamplingLoss M n := by
    refine (peak_nonneg h).lt_of_ne ?_
    intro he
    have hz (i : B) := requirement_zero ((h.1 i).trans_le (h.2.1 i))
    rw [← he, sum_congr rfl fun i _ => hz i] at hs
    exact hs.not_ge hm
  let lo (i : B) := stratumRequirement (M i) (peakSamplingLoss M n)
  have hlo : FitsStrata M lo (∑ i, lo i) :=
    ⟨fun i => requirement_pos ((h.1 i).trans_le (h.2.1 i)) hc.le,
      fun i => (min_counts h i).trans (h.2.1 i), rfl⟩
  obtain ⟨b, hb⟩ := max_loss M n
  have he : lo b = n b := by
    unfold lo
    rw [← hb, requirement_at_loss (h.1 b) (h.2.1 b)]
  have hlt : lo b < M b := by
    rw [he]
    exact unsaturated M n b (h.2.1 b) (hc.trans_eq hb.symm)
  have ht := add_draw_valid hlo b hlt
  obtain ⟨z, hz, hz'⟩ := extend_counts _ ht.1 ht.2.1 (ht.2.2.le.trans (Nat.succ_le_of_lt hs)) hm
  refine ⟨z, hz, ?_, peak_le fun i => ?_⟩
  · intro eq
    have hu := hz' b
    simp [addStratumDraw, he, eq] at hu
  · apply (requirement_iff (hz.1 i) (hz.2.1 i) hc.le).mp
    exact (Nat.le_add_right (lo i) _).trans (hz' i)

/-- Strict optimality among all allocations of the same budget
is equivalent to exhausting the budget at the minimum counts. -/
theorem peakSamplingLoss_unique_iff
    (M n : B → ℕ) (m : ℕ)
    -- USER-INPUT: Feasible positive counts totaling m.
    (h : FitsStrata M n m) :
    (∀ z, FitsStrata M z m → z ≠ n →
      peakSamplingLoss M n < peakSamplingLoss M z) ↔
    ∑ i, stratumRequirement (M i) (peakSamplingLoss M n) =
      m := by
  constructor
  · intro hu
    refine le_antisymm ((sum_le_sum fun i _ => min_counts h i).trans_eq h.2.2) ?_
    by_contra! hlt
    obtain ⟨z, hz, he, hs⟩ := alternative_counts h hlt
    exact (hu z hz he).not_ge hs
  · intro he z hz hne
    by_contra! hb
    have fixed (x : B → ℕ) (hx : FitsStrata M x m)
        (hc : peakSamplingLoss M x ≤ peakSamplingLoss M n) (i : B) :
        x i = stratumRequirement (M i) (peakSamplingLoss M n) := by
      have hlo (j : B) : stratumRequirement (M j) (peakSamplingLoss M n) ≤ x j :=
        (requirement_iff (hx.1 j) (hx.2.1 j) (peak_nonneg h)).mpr
          ((loss_le_peak M x j).trans hc)
      refine le_antisymm ?_ (hlo i)
      by_contra! hlt
      have ht := sum_lt_sum (s := univ) (fun j _ => hlo j) ⟨i, mem_univ i, hlt⟩
      rw [he, hx.2.2] at ht
      exact ht.false
    exact hne (funext fun i => (fixed z hz hb i).trans (fixed n h le_rfl i).symm)

end Tests

end StatLean.ExperimentalDesign
