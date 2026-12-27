import StatLean.ExperimentalDesign.SurveySampling.SimpleRandomSampling

/-!
# Cluster visits under a uniform precision constraint

With a fixed sample size, how few sites must a survey visit in expectation
to preserve the precision of a simple random sample for every response
vector? A site contains a fixed number of units. Only the sample design
varies. The estimator is the ordinary mean of the sampled values.

Test the requirement on pairs of units to obtain an exact moment
constraint on the site loads. A discrete lower bound then gives the
optimal cost, attained by mixing two balanced designs.

* `preservesSRS_iff_pairs` characterizes the precision constraint.
* `exists_bracketsPower` finds adjacent visit counts in the interior.
* `visitDesign_optimal` constructs a design and proves optimality.
* `expectedVisits_optimal_iff` tests any eligible design for equality.
* `fewerVisits_iff` decides whether strict savings are possible.
* `srs_expectedVisits` gives the cost of the reference design.

For background on cluster costs see S. L. Lohr, *Sampling: Design and
Analysis*, 2nd ed. (2010), §5.4.2, (5.31). For the use of matched
inclusion probabilities see Statistics Canada, *Statistical Methodology
Research and Development Program*, 2010/2011, "Controlled random sampling".
We derive the visit bound and its attaining design.
-/

namespace StatLean.ExperimentalDesign

open Finset
open scoped ENNReal

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Every sample with positive mass has exactly the requested size. -/
def HasSampleSize (D : SamplingDesign U) (m : ℕ) : Prop :=
  ∀ s ∈ D.support, s.card = m

/-- For every population, the ordinary sample mean is unbiased and
its variance is at most that under simple random sampling. -/
def PreservesSRS (D : SamplingDesign U) (m : ℕ) (hm : m ≤ Fintype.card U) : Prop :=
  ∀ y : U → ℝ,
    pmfExpect D (sampleMean y) = populationMean y ∧
      pmfVar D (sampleMean y) ≤ pmfVar (simpleRandomSampling m hm) (sampleMean y)

section Expectations

variable {Ω : Type*} [Fintype Ω]

private lemma agree_on_draws (D : PMF Ω) {f g : Ω → ℝ}
    (he : ∀ s ∈ D.support, f s = g s) : pmfExpect D f = pmfExpect D g := by
  apply sum_congr rfl
  intro s _
  by_cases hs : s ∈ D.support
  · rw [he s hs]
  · rw [(D.apply_eq_zero_iff s).mpr hs, ENNReal.toReal_zero, zero_mul, zero_mul]

private lemma order_on_draws (D : PMF Ω) {f g : Ω → ℝ}
    (he : ∀ s ∈ D.support, f s ≤ g s) : pmfExpect D f ≤ pmfExpect D g := by
  apply sum_le_sum
  intro s _
  by_cases hs : s ∈ D.support
  · exact mul_le_mul_of_nonneg_left (he s hs) ENNReal.toReal_nonneg
  · rw [(D.apply_eq_zero_iff s).mpr hs, ENNReal.toReal_zero, zero_mul, zero_mul]

end Expectations

/-! ## Population-uniform precision and inclusion probabilities -/

section Precision

variable {D : SamplingDesign U} {m : ℕ}

private lemma simple_fixed (hm : m ≤ Fintype.card U) :
    HasSampleSize (simpleRandomSampling m hm) m :=
  fun _ hs => mem_support_simpleRandomSampling.mp hs

private lemma expand_mean (hD : HasSampleSize D m) (hp : 0 < m) (y : U → ℝ)
    (s : Finset U) (hs : s ∈ D.support) :
    (m : ℝ) * sampleMean y s = ∑ i, y i * inclusionIndicator i s := by
  rw [sampleMean, hD s hs, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    sum_sample_eq_sum_indicator]
  exact sum_congr rfl fun i _ => mul_comm _ _

private lemma first_moment (hD : HasSampleSize D m) (hp : 0 < m) (y : U → ℝ) :
    (m : ℝ) * pmfExpect D (sampleMean y) = ∑ i, y i * inclusionProb D i := by
  rw [← pmfExpect_smul, ← show pmfExpect D (fun s => ∑ i, y i * inclusionIndicator i s) =
      ∑ i, y i * inclusionProb D i from by
        rw [pmfExpect_sum D univ (fun i s => y i * inclusionIndicator i s)]
        simp only [pmfExpect_smul, inclusionProb]]
  exact agree_on_draws D (expand_mean hD hp y)

private lemma second_moment (hD : HasSampleSize D m) (hp : 0 < m) (y : U → ℝ) :
    (m : ℝ) ^ 2 * pmfExpect D (fun s => sampleMean y s ^ 2) =
      ∑ i, y i * ∑ j, y j * pairInclusionProb D i j := by
  let f (i j : U) (s : Finset U) :=
    y j * (inclusionIndicator i s * inclusionIndicator j s)
  rw [← pmfExpect_smul]
  trans pmfExpect D (fun s => ∑ i, y i * ∑ j, f i j s)
  · apply agree_on_draws
    intro s hs
    rw [← mul_pow, expand_mean hD hp y s hs, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    ring
  · rw [pmfExpect_sum D univ (fun i s => y i * ∑ j, f i j s)]
    apply sum_congr rfl
    intro i _
    rw [pmfExpect_smul, pmfExpect_sum D univ (f i)]
    simp only [f, pmfExpect_smul, pairInclusionProb]

/-- A response supported on two units, with a signed coefficient on the second. -/
private def testPair (i j : U) (c : ℝ) (v : U) : ℝ :=
  (if i = v then 1 else 0) + (if j = v then c else 0)

private lemma test_sum (i j : U) (c : ℝ) (f : U → ℝ) :
    ∑ v, testPair i j c v * f v = f i + c * f j := by
  simp [testPair, add_mul, ite_mul, sum_add_distrib]

private lemma test_second (D : SamplingDesign U) (i j : U) (c : ℝ) :
    (∑ u, testPair i j c u * ∑ v, testPair i j c v * pairInclusionProb D u v) =
      inclusionProb D i + c * (2 * pairInclusionProb D i j + c * inclusionProb D j) := by
  simp only [test_sum, pairInclusionProb_self, pairInclusionProb_comm D j i]
  ring

private lemma match_pairs (hD : HasSampleSize D m) (hp : 0 < m)
    {hm : m ≤ Fintype.card U} (h : PreservesSRS D m hm) (i j : U) :
    pairInclusionProb D i j = pairInclusionProb (simpleRandomSampling m hm) i j := by
  let E := simpleRandomSampling m hm
  have hE : HasSampleSize E m := simple_fixed hm
  have hav (y : U → ℝ) : pmfExpect D (sampleMean y) = pmfExpect E (sampleMean y) :=
    (h y).1.trans (srs_sampleMean_unbiased m hm hp.ne' y).symm
  have hfirst (u : U) : inclusionProb D u = inclusionProb E u := by
    have he := congrArg (fun x => (m : ℝ) * x) (hav (testPair u u 0))
    simp only [first_moment hD hp, first_moment hE hp, test_sum, zero_mul, add_zero] at he
    exact he
  have bound (c : ℝ) :
      inclusionProb D i + c * (2 * pairInclusionProb D i j + c * inclusionProb D j) ≤
      inclusionProb E i + c * (2 * pairInclusionProb E i j + c * inclusionProb E j) := by
    let y := testPair i j c
    have hv := (h y).2
    rw [pmfVar_eq_expect_sq_sub_sq, pmfVar_eq_expect_sq_sub_sq, hav, sub_le_sub_iff_right] at hv
    rw [← test_second, ← test_second, ← second_moment hD hp, ← second_moment hE hp]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  change pairInclusionProb D i j = pairInclusionProb E i j
  have h₁ := bound 1
  have h₂ := bound (-1)
  rw [hfirst i, hfirst j] at h₁ h₂
  linarith

private lemma matched_moments {E : SamplingDesign U}
    (hD : HasSampleSize D m) (hE : HasSampleSize E m) (hp : 0 < m)
    (h : ∀ i j, pairInclusionProb D i j = pairInclusionProb E i j) (y : U → ℝ) :
    pmfExpect D (sampleMean y) = pmfExpect E (sampleMean y) ∧
    pmfVar D (sampleMean y) = pmfVar E (sampleMean y) := by
  have hf (i : U) : inclusionProb D i = inclusionProb E i := by
    simpa only [pairInclusionProb_self] using h i i
  have hav : pmfExpect D (sampleMean y) = pmfExpect E (sampleMean y) := by
    apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by positivity)
    rw [first_moment hD hp, first_moment hE hp]
    simp only [hf]
  refine ⟨hav, ?_⟩
  rw [pmfVar_eq_expect_sq_sub_sq, pmfVar_eq_expect_sq_sub_sq, hav]
  congr 1
  apply mul_left_cancel₀ (show (m : ℝ) ^ 2 ≠ 0 by positivity)
  rw [second_moment hD hp, second_moment hE hp]
  simp only [h]

/-- Uniform unbiasedness and variance no larger than under a simple
random sample force equality of every pair inclusion probability,
including the diagonal. These probabilities also suffice. -/
theorem preservesSRS_iff_pairs
    (D : SamplingDesign U) (m : ℕ)
    -- LEAN-ONLY: The reference sample exists.
    (hm : m ≤ Fintype.card U)
    -- USER-INPUT: Measure at least one unit.
    (hp : 0 < m)
    -- USER-INPUT: The measurement count is fixed.
    (hD : HasSampleSize D m) :
    PreservesSRS D m hm ↔ ∀ i j,
      pairInclusionProb D i j =
        pairInclusionProb (simpleRandomSampling m hm) i j := by
  refine ⟨match_pairs hD hp, ?_⟩
  intro h y
  obtain ⟨ha, hv⟩ := matched_moments hD (simple_fixed hm) hp h y
  exact ⟨ha.trans (srs_sampleMean_unbiased m hm hp.ne' y), hv.le⟩

/-- With the ordinary sample mean, no fixed-size design satisfying
the uniform precision requirement can strictly improve any variance. -/
theorem preservesSRS_variance
    (D : SamplingDesign U) (m : ℕ)
    -- LEAN-ONLY: The reference sample exists.
    (hm : m ≤ Fintype.card U)
    -- USER-INPUT: Measure at least one unit.
    (hp : 0 < m)
    -- USER-INPUT: The measurement count is fixed.
    (hD : HasSampleSize D m)
    -- USER-INPUT: The guarantee holds for all populations.
    (h : PreservesSRS D m hm) (y : U → ℝ) :
    pmfVar D (sampleMean y) =
      pmfVar (simpleRandomSampling m hm) (sampleMean y) := by
  exact (matched_moments hD (simple_fixed hm) hp (match_pairs hD hp h) y).2

end Precision

variable {G I : Type*} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]

/-! ## Site loads and the required second moment -/

/-- Number of sampled units at one site. -/
def clusterLoad (s : Finset (G × I)) (g : G) : ℕ :=
  #{i | (g, i) ∈ s}

/-- Number of sites a field team must enter. -/
def clusterVisits (s : Finset (G × I)) : ℕ :=
  #{g | 0 < clusterLoad s g}

/-- Sum of the squared loads. It counts ordered pairs of sampled
units at the same site, including each unit paired with itself. -/
noncomputable def clusterPower (s : Finset (G × I)) : ℝ :=
  ∑ g, (clusterLoad s g : ℝ) ^ 2

/-- Expected squared-load sum required to match simple sampling
when there are `N` units in sites of size `B` and `m` measurements. -/
noncomputable def targetPower (N B m : ℕ) : ℝ :=
  m + (m : ℝ) * (m - 1) * (B - 1) / (N - 1)

/-- Pair inclusion probabilities take just three values, according
to whether the two units coincide, share a site or lie at different
sites. This only concerns first and second inclusion probabilities. -/
def HasClusterRates (D : SamplingDesign (G × I)) (a b c : ℝ) : Prop :=
  ∀ g i h j, pairInclusionProb D (g, i) (h, j) =
    if g = h then (if i = j then a else b) else c

omit [Fintype G] in
private lemma load_sum (s : Finset (G × I)) (g : G) :
    (clusterLoad s g : ℝ) = ∑ i, inclusionIndicator (g, i) s := by
  simp [clusterLoad, inclusionIndicator, sum_boole]

private lemma sum_load (s : Finset (G × I)) : ∑ g, clusterLoad s g = s.card := by
  have h := card_sample_eq_sum_indicator s
  rw [Fintype.sum_prod_type] at h
  simp_rw [← load_sum] at h
  exact_mod_cast h.symm

private lemma visits_sum (s : Finset (G × I)) :
    (clusterVisits s : ℝ) = ∑ g, if 0 < clusterLoad s g then (1 : ℝ) else 0 := by
  simp [clusterVisits, sum_boole]

section Rates

variable {D : SamplingDesign (G × I)} {m : ℕ} {a b c : ℝ}

private lemma rates_single (hr : HasClusterRates D a b c) (u : G × I) :
    inclusionProb D u = a := by
  obtain ⟨g, i⟩ := u
  simpa only [pairInclusionProb_self, ite_true] using hr g i g i

private lemma sum_one_exception {A : Type*} [Fintype A] [DecidableEq A] (u : A)
    (x y : ℝ) : (∑ v, if u = v then x else y) = x + (Fintype.card A - 1 : ℝ) * y := by
  have h (v : A) : (if u = v then x else y) = (if u = v then x - y else 0) + y := by
    split <;> ring
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  ring

private lemma rates_row (hr : HasClusterRates D a b c) (g : G) (i : I) :
    ∑ j, pairInclusionProb D (g, i) (g, j) = a + (Fintype.card I - 1 : ℝ) * b := by
  simp only [hr g i g, ite_true, sum_one_exception]

private lemma rates_total (hr : HasClusterRates D a b c) (g : G) (i : I) :
    ∑ v, pairInclusionProb D (g, i) v = a + (Fintype.card I - 1 : ℝ) * b +
      (Fintype.card G - 1 : ℝ) * (Fintype.card I * c) := by
  rw [Fintype.sum_prod_type]
  simp only [hr g i, sum_ite_irrel, sum_one_exception, sum_const, card_univ, nsmul_eq_mul]

private lemma power_pairs (D : SamplingDesign (G × I)) :
    pmfExpect D clusterPower = ∑ g, ∑ i : I, ∑ j : I, pairInclusionProb D (g, i) (g, j) := by
  unfold clusterPower
  rw [pmfExpect_sum D univ (fun g s => (clusterLoad s g : ℝ) ^ 2)]
  refine sum_congr rfl fun g _ => ?_
  simp_rw [load_sum, sq, sum_mul, mul_sum]
  rw [pmfExpect_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pmfExpect_sum]
  rfl

private lemma rates_first (hr : HasClusterRates D a b c) (hD : HasSampleSize D m) :
    (Fintype.card (G × I) : ℝ) * a = m := by
  have h : pmfExpect D (fun s => (s.card : ℝ)) = pmfExpect D (fun _ => (m : ℝ)) :=
    agree_on_draws D fun s hs => by rw [hD s hs]
  rw [expect_sampleCard, pmfExpect_const] at h
  simpa only [rates_single hr, sum_const, card_univ, nsmul_eq_mul] using h

private lemma rates_power (hr : HasClusterRates D a b c) :
    pmfExpect D clusterPower = (Fintype.card (G × I) : ℝ) *
      (a + (Fintype.card I - 1 : ℝ) * b) := by
  rw [power_pairs]
  simp only [rates_row hr, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    mul_assoc]

private lemma rates_fixed (hr : HasClusterRates D a b c) (hD : HasSampleSize D m)
    (g : G) (i : I) :
    a + (Fintype.card I - 1 : ℝ) * b + (Fintype.card G - 1 : ℝ) * (Fintype.card I * c) =
      (m : ℝ) * a := by
  rw [← rates_total hr g i, ← rates_single hr (g, i)]
  simp only [pairInclusionProb, inclusionProb, ← pmfExpect_sum, ← pmfExpect_smul]
  apply agree_on_draws
  intro s hs
  rw [← mul_sum, ← card_sample_eq_sum_indicator, hD s hs, mul_comm]

private lemma simple_rates (hm : m ≤ Fintype.card (G × I)) :
    let N : ℝ := Fintype.card (G × I)
    let r : ℝ := (m : ℝ) * (m - 1) / (N * (N - 1))
    HasClusterRates (simpleRandomSampling m hm) (m / N) r r := by
  intro N r g i h j
  by_cases hg : g = h
  · subst h
    rw [ite_eq_left rfl]
    by_cases hi : i = j
    · subst j
      rw [ite_eq_left rfl, pairInclusionProb_self, srs_inclusionProb]
    · rw [ite_eq_right hi, srs_pairInclusionProb m hm (by simp [hi])]
  · rw [ite_eq_right hg, srs_pairInclusionProb m hm (by simp [hg])]

private lemma simple_power (hm : m ≤ Fintype.card (G × I)) (hp : 0 < m) :
    pmfExpect (simpleRandomSampling m hm) clusterPower =
      targetPower (Fintype.card (G × I))
        (Fintype.card I) m := by
  have hn : (Fintype.card (G × I) : ℝ) ≠ 0 := by exact_mod_cast (hp.trans_le hm).ne'
  rw [rates_power (simple_rates hm), targetPower, mul_add, mul_div_cancel₀ _ hn,
    mul_left_comm, ← mul_div_assoc, mul_div_mul_left _ _ hn]
  ring

private lemma equal_rates {E : SamplingDesign (G × I)} {a' b' c' : ℝ}
    (hG : 1 < Fintype.card G) (hI : 1 < Fintype.card I)
    (hD : HasSampleSize D m) (hE : HasSampleSize E m)
    (hd : HasClusterRates D a b c) (he : HasClusterRates E a' b' c')
    (hp : pmfExpect D clusterPower = pmfExpect E clusterPower) (u v : G × I) :
    pairInclusionProb D u v = pairInclusionProb E u v := by
  obtain ⟨g, i⟩ := u
  obtain ⟨h, j⟩ := v
  have hn : (Fintype.card (G × I) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(g, i)⟩).ne'
  have hB : (1 : ℝ) < Fintype.card I := by exact_mod_cast hI
  have hH : (1 : ℝ) < Fintype.card G := by exact_mod_cast hG
  have ha := mul_left_cancel₀ hn ((rates_first hd hD).trans (rates_first he hE).symm)
  subst a'
  rw [rates_power hd, rates_power he] at hp
  have hb := mul_left_cancel₀ (sub_ne_zero.mpr hB.ne')
    (add_left_cancel (mul_left_cancel₀ hn hp))
  subst b'
  have hc := (rates_fixed hd hD g i).trans (rates_fixed he hE g i).symm
  have eq := mul_left_cancel₀ (zero_lt_one.trans hB).ne'
    (mul_left_cancel₀ (sub_ne_zero.mpr hH.ne') (add_left_cancel hc))
  subst c'
  rw [hd, he]

/-- Matching the expected sum of squared loads is necessary for
every admissible design, without any exchangeability assumption. -/
theorem preservesSRS_power
    (D : SamplingDesign (G × I)) (m : ℕ)
    -- LEAN-ONLY: The reference sample exists.
    (hm : m ≤ Fintype.card (G × I))
    -- USER-INPUT: The number measured is positive.
    (hp : 0 < m)
    -- USER-INPUT: Every draw measures this many units.
    (hD : HasSampleSize D m)
    -- USER-INPUT: Precision is preserved for every response.
    (h : PreservesSRS D m hm) :
    pmfExpect D clusterPower =
      targetPower (Fintype.card (G × I))
        (Fintype.card I) m := by
  rw [← simple_power hm hp, power_pairs, power_pairs]
  simp only [match_pairs hD hp h]

/-- For designs with three common rates, one scalar moment
characterizes the full population-uniform precision requirement. -/
theorem clusterRates_preservesSRS_iff
    (D : SamplingDesign (G × I)) (m : ℕ)
    -- USER-INPUT: At least two sites.
    (hG : 1 < Fintype.card G)
    -- USER-INPUT: At least two units per site.
    (hI : 1 < Fintype.card I)
    -- LEAN-ONLY: The reference sample exists.
    (hm : m ≤ Fintype.card (G × I))
    -- USER-INPUT: The number measured is positive.
    (hp : 0 < m)
    -- USER-INPUT: The sample size is fixed.
    (hD : HasSampleSize D m)
    -- USER-INPUT: First and second rates respect sites.
    (hr : ∃ a b c, HasClusterRates D a b c) :
    PreservesSRS D m hm ↔ pmfExpect D clusterPower =
      targetPower (Fintype.card (G × I))
        (Fintype.card I) m := by
  obtain ⟨a, b, c, hd⟩ := hr
  refine ⟨preservesSRS_power D m hm hp hD, fun h => ?_⟩
  rw [preservesSRS_iff_pairs D m hm hp hD]
  exact equal_rates hG hI hD (simple_fixed hm) hd (simple_rates hm)
    (h.trans (simple_power hm hp).symm)

end Rates

/-! ## The integer envelope of the squared loads

For each nonnegative integer `q`, the consecutive integers `q` and `q + 1`
give a lower support line. At each feasible visit count one such line
is tight. The chord between two adjacent counts is valid at every
integer visit count, even when their quotients differ.
-/

/-- Proposed visit count for a survey on `H` sites of size `B`. -/
def FeasibleVisits (H B m k : ℕ) : Prop :=
  0 < k ∧ k ≤ H ∧ k ≤ m ∧ m ≤ k * B

/-- The squared-load sum with the measurements distributed as
evenly as possible over `k` visited sites. Division here is integer. -/
noncomputable def balancedPower (m k : ℕ) : ℝ :=
  let q : ℝ := ↑(m / k)
  (2 * q + 1) * m - q * (q + 1) * k

variable {m k : ℕ}

omit [Fintype G] in
private lemma load_bound (s : Finset (G × I)) (g : G) :
    clusterLoad s g ≤ Fintype.card I := card_le_univ _

private lemma visits_bounds (s : Finset (G × I)) :
    clusterVisits s ≤ Fintype.card G ∧ clusterVisits s ≤ s.card ∧
      s.card ≤ clusterVisits s * Fintype.card I := by
  let A := univ.filter fun g => 0 < clusterLoad s g
  have ht : ∑ g ∈ A, clusterLoad s g = s.card := by
    rw [← sum_load]
    apply sum_subset (subset_univ _)
    intro g hg hn
    simpa [A] using hn
  refine ⟨card_le_univ _, ?_, ?_⟩
  · calc
      clusterVisits s = ∑ _g ∈ A, 1 := by simp [clusterVisits, A]
      _ ≤ ∑ g ∈ A, clusterLoad s g := sum_le_sum fun _ hg => (mem_filter.mp hg).2
      _ = s.card := ht
  · rw [← ht]
    calc
      _ ≤ ∑ _g ∈ A, Fintype.card I := sum_le_sum fun g _ => load_bound s g
      _ = clusterVisits s * Fintype.card I := by simp [clusterVisits, A]

private lemma load_line (q a : ℕ) :
    (2 * (q : ℝ) + 1) * a ≤
      (a : ℝ) ^ 2 + q * ((q : ℝ) + 1) * (if 0 < a then 1 else 0) := by
  by_cases ha : 0 < a
  · rw [ite_eq_left ha]
    rcases le_or_gt a q with h | h
    · have hd : (a : ℝ) ≤ q := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ (q : ℝ) + 1 - a by linarith)]
    · have hd : (q : ℝ) + 1 ≤ a := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ (a : ℝ) - q by linarith)]
  · simp [Nat.eq_zero_of_not_pos ha]

private lemma power_line (q : ℕ) (s : Finset (G × I)) (hs : s.card = m) :
    (2 * (q : ℝ) + 1) * m ≤
      clusterPower s + q * ((q : ℝ) + 1) * clusterVisits s := by
  have h := sum_le_sum (s := univ) fun g _ => load_line q (clusterLoad s g)
  rw [← mul_sum, ← Nat.cast_sum, sum_load, hs, sum_add_distrib, ← mul_sum, ← visits_sum] at h
  exact h

private lemma exact_line (q : ℕ) (s : Finset (G × I)) (hs : s.card = m)
    (h : ∀ g, 0 < clusterLoad s g → clusterLoad s g = q ∨ clusterLoad s g = q + 1) :
    (2 * (q : ℝ) + 1) * m =
      clusterPower s + q * ((q : ℝ) + 1) * clusterVisits s := by
  rw [← hs, ← sum_load, Nat.cast_sum, mul_sum, clusterPower, visits_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : 0 < clusterLoad s g
  · rw [ite_eq_left hg]
    rcases h g hg with e | e <;> rw [e] <;> push_cast <;> ring
  · simp [Nat.eq_zero_of_not_pos hg]

omit [Fintype G] in
private lemma realize_loads [Finite G] (a : G → ℕ) (h : ∀ g, a g ≤ Fintype.card I) :
    ∃ s : Finset (G × I), ∀ g, clusterLoad s g = a g := by
  let _ := Fintype.ofFinite G
  have hsub (g : G) : ∃ t : Finset I, t.card = a g := by
    obtain ⟨t, ht⟩ := powersetCard_nonempty.mpr
      (show a g ≤ #(univ : Finset I) by simpa using h g)
    exact ⟨t, (mem_powersetCard.mp ht).2⟩
  choose t ht using hsub
  refine ⟨univ.filter (fun u => u.2 ∈ t u.1), fun g => ?_⟩
  simp [clusterLoad, ht]

private lemma balanced_exists
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k) :
    ∃ s : Finset (G × I), s.card = m ∧ clusterVisits s = k ∧
      clusterPower s = balancedPower m k := by
  obtain ⟨hk, hg, hm, hb⟩ := hk
  let q := m / k
  let r := m % k
  have hq : 0 < q := Nat.div_pos hm hk
  have he : k * q + r = m := Nat.div_add_mod m k
  obtain ⟨A, ha⟩ := powersetCard_nonempty.mpr (show k ≤ #(univ : Finset G) by simpa)
  have hA := (mem_powersetCard.mp ha).2
  obtain ⟨R, hr⟩ := powersetCard_nonempty.mpr
    (show r ≤ A.card by
      rw [hA]
      exact (Nat.mod_lt m hk).le)
  obtain ⟨hR, hrc⟩ := mem_powersetCard.mp hr
  let a (g : G) := (if g ∈ A then q else 0) + (if g ∈ R then 1 else 0)
  have hcap (g : G) : a g ≤ Fintype.card I := by
    by_cases h : g ∈ R
    · simp only [a, ite_eq_left h, ite_eq_left (hR h)]
      have hrp : 0 < r := hrc ▸ card_pos.mpr ⟨g, h⟩
      exact Nat.lt_of_mul_lt_mul_left (show k * q < k * Fintype.card I by omega)
    · have hle : q ≤ Fintype.card I :=
        Nat.le_of_mul_le_mul_left (by omega : k * q ≤ k * Fintype.card I) hk
      simp only [a, ite_eq_right h, add_zero]
      split <;> omega
  obtain ⟨s, hs⟩ := realize_loads a hcap
  have hc : s.card = m := by
    rw [← sum_load]
    simp only [hs, a, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, smul_eq_mul, hA, hrc, mul_one, he]
  have hv : clusterVisits s = k := by
    unfold clusterVisits
    convert hA using 2
    ext g
    by_cases h : g ∈ A
    · simp [hs, a, h, hq]
    · have hh : g ∉ R := fun v => h (hR v)
      simp [hs, a, h, hh]
  refine ⟨s, hc, hv, ?_⟩
  have h := exact_line q s hc (by
    intro g hp
    rw [hs] at hp ⊢
    by_cases h : g ∈ R
    · simp [a, h, hR h]
    · by_cases hg : g ∈ A
      · simp [a, hg, h]
      · simp [a, hg, h] at hp)
  rw [hv] at h
  exact eq_sub_of_add_eq h.symm

/-- The least possible squared-load sum at a fixed visit count is
attained by an actual sample with integer loads. -/
theorem balancedPower_isLeast
    (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m k : ℕ)
    -- USER-INPUT: The sites have enough room for these draws.
    (hk : FeasibleVisits (Fintype.card G)
      (Fintype.card I) m k) :
    IsLeast {x | ∃ s : Finset (G × I),
      s.card = m ∧ clusterVisits s = k ∧ clusterPower s = x}
      (balancedPower m k) := by
  refine ⟨balanced_exists hk, ?_⟩
  rintro _ ⟨s, hs, hv, rfl⟩
  have h := power_line (m / k) s hs
  rw [hv] at h
  exact sub_le_iff_le_add.mpr h

omit [DecidableEq G] [DecidableEq I] in
private lemma feasible_line {q : ℕ}
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k) :
    (2 * (q : ℝ) + 1) * m - q * ((q : ℝ) + 1) * k ≤ balancedPower m k := by
  classical
  obtain ⟨s, hs, hv, he⟩ := balanced_exists hk
  have h := power_line q s hs
  rw [hv, he] at h
  exact sub_le_iff_le_add.mpr h

omit [DecidableEq G] [DecidableEq I] in
private lemma adjacent_slopes
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k)
    (hl : FeasibleVisits (Fintype.card G) (Fintype.card I) m (k + 1)) :
    let q : ℝ := ↑(m / k)
    let r : ℝ := ↑(m / (k + 1))
    let d := balancedPower m k - balancedPower m (k + 1)
    0 < d ∧ r * (r + 1) ≤ d ∧ d ≤ q * (q + 1) := by
  have hu := feasible_line (q := m / k) hl
  have hv := feasible_line (q := m / (k + 1)) hk
  have hp : (0 : ℝ) < ↑(m / (k + 1)) := by exact_mod_cast Nat.div_pos hl.2.2.1 hl.1
  have hpos := mul_pos hp (add_pos hp zero_lt_one)
  simp only [balancedPower, Nat.cast_add, Nat.cast_one] at hu hv ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma chord_line
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k)
    (hl : FeasibleVisits (Fintype.card G) (Fintype.card I) m (k + 1))
    (s : Finset (G × I)) (hs : s.card = m) :
    let d := balancedPower m k - balancedPower m (k + 1)
    balancedPower m (k + 1) + d * (k + 1 : ℝ) ≤ clusterPower s + d * clusterVisits s := by
  obtain ⟨_, hd, hu⟩ := adjacent_slopes hk hl
  rcases le_or_gt (clusterVisits s) k with hv | hv
  · have hv' : (clusterVisits s : ℝ) ≤ k := by exact_mod_cast hv
    have e := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv')
    have h : balancedPower m k =
        (2 * (↑(m / k) : ℝ) + 1) * m - ↑(m / k) * ((↑(m / k) : ℝ) + 1) * k := rfl
    linarith [power_line (m / k) s hs]
  · have hv' : (k : ℝ) + 1 ≤ clusterVisits s := by exact_mod_cast hv
    have e := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hv')
    have h : balancedPower m (k + 1) = (2 * (↑(m / (k + 1)) : ℝ) + 1) * m -
        ↑(m / (k + 1)) * ((↑(m / (k + 1)) : ℝ) + 1) * (k + 1 : ℝ) := by
      simp only [balancedPower, Nat.cast_add, Nat.cast_one]
    linarith [power_line (m / (k + 1)) s hs]

/-- Adjacent feasible visit counts whose minimum squared loads
bracket the required moment. Both endpoints are allowed. -/
def BracketsPower (H B m k : ℕ) : Prop :=
  FeasibleVisits H B m k ∧ FeasibleVisits H B m (k + 1) ∧
    balancedPower m (k + 1) ≤ targetPower (H * B) B m ∧
    targetPower (H * B) B m ≤ balancedPower m k

section Endpoints

variable {H B : ℕ}

private lemma square_bound (hk : 0 < k) :
    (m : ℝ) ^ 2 ≤ k * balancedPower m k := by
  have he : (k : ℝ) * ↑(m / k) + ↑(m % k) = m := by exact_mod_cast Nat.div_add_mod m k
  have hr : (↑(m % k) : ℝ) ≤ k := by exact_mod_cast (Nat.mod_lt m hk).le
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m % k)) (sub_nonneg.mpr hr)
  unfold balancedPower
  rw [← he]
  linarith

private lemma upper_endpoint (hI : 1 < B) (hk : k < H) (h : (k - 1) * B ≤ m - 1)
    (hp : 0 < k) (hm : 1 < m) (hkm : k ≤ m) :
    targetPower (H * B) B m ≤ balancedPower m k := by
  have hn : (k : ℝ) * B ≤ ↑(H * B) - (1 : ℝ) := by
    have hmul := Nat.mul_lt_mul_of_pos_right hk (show 0 < B by omega)
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hmul)
  have hd : (0 : ℝ) < ↑(H * B) - (1 : ℝ) :=
    lt_of_lt_of_le (by positivity) hn
  have hv : ((k : ℝ) - 1) * B ≤ (m : ℝ) - 1 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp, ← Nat.cast_sub (show 1 ≤ m by omega)]
    exact_mod_cast h
  have ht : ((m : ℝ) - 1) * (B - 1) ≤ (m - k : ℝ) * B := by linarith
  have h₁ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)
  have hmk : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have h₂ := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hmk)
  have h₃ : (k : ℝ) * ((m : ℝ) - 1) * (B - 1) ≤
      ((m : ℝ) - k) * (↑(H * B) - (1 : ℝ)) := by linarith
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0 : ℝ) < k)
  apply le_trans _ (square_bound hp)
  rw [targetPower, mul_add, ← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) m)]

omit [DecidableEq G] [DecidableEq I] in
private lemma lower_endpoint (hm : m ≤ Fintype.card (G × I)) (hp : 0 < m) :
    balancedPower m (min (Fintype.card G) m) ≤
      targetPower (Fintype.card G * Fintype.card I) (Fintype.card I) m := by
  classical
  let k := min (Fintype.card G) m
  let q := m / k
  let E := simpleRandomSampling m hm
  rw [← Fintype.card_prod, ← simple_power hm hp, ← pmfExpect_const E (balancedPower m k)]
  apply order_on_draws
  intro s hs
  have hc := simple_fixed hm s hs
  obtain ⟨hg, hm', _⟩ := visits_bounds s
  rw [hc] at hm'
  have hv : (clusterVisits s : ℝ) ≤ k := by exact_mod_cast le_min hg hm'
  have e := mul_le_mul_of_nonneg_left hv (show 0 ≤ (q : ℝ) * (q + 1 : ℝ) by positivity)
  change (2 * (q : ℝ) + 1) * m - q * (q + 1 : ℝ) * k ≤ clusterPower s
  linarith [power_line q s hc]

private lemma cross_interval (f : ℕ → ℝ) (t : ℝ) {u v : ℕ}
    (h : u < v) (hu : t ≤ f u) (hv : f v ≤ t) :
    ∃ k, u ≤ k ∧ k < v ∧ f (k + 1) ≤ t ∧ t ≤ f k := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases le_total t (f v) with e | e
    · exact ⟨v, by omega, by omega, hv, e⟩
    · by_cases hv' : u = v
      · exact ⟨u, le_rfl, h, hv' ▸ hv, hu⟩
      obtain ⟨k, hk, hl, ha, hb⟩ := ih (by omega) e
      exact ⟨k, hk, by omega, ha, hb⟩

/-- Outside the one-draw and compulsory full-visit cases, two
adjacent feasible counts always bracket the required moment. -/
theorem exists_bracketsPower
    (G I : Type*) [Fintype G] [Fintype I]
    (m : ℕ)
    -- USER-INPUT: At least two units per site.
    (hI : 1 < Fintype.card I)
    -- USER-INPUT: At least two measurements.
    (hp : 1 < m)
    -- USER-INPUT: It is possible to omit a site.
    (h : m ≤ (Fintype.card G - 1) * Fintype.card I) :
    ∃ k, BracketsPower (Fintype.card G)
      (Fintype.card I) m k := by
  let B := Fintype.card I
  let H := Fintype.card G
  change m ≤ (H - 1) * B at h
  let u := (m - 1) / B + 1
  have hb : 0 < B := by omega
  have hu : 0 < u := Nat.succ_pos _
  have hU : u < H := by
    have hlt : (m - 1) / B < H - 1 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
    omega
  have hv : u < m := by
    have hpos : 0 < m - 1 := by omega
    have hx : (m - 1) / B < m - 1 :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by simpa using Nat.mul_lt_mul_of_pos_left hI hpos)
    omega
  have hcap : m ≤ u * B := by
    have he := Nat.div_add_mod (m - 1) B
    have hr := Nat.mod_lt (m - 1) hb
    unfold u
    rw [add_mul, one_mul, mul_comm _ B]
    omega
  have hm : m ≤ Fintype.card (G × I) := by
    rw [Fintype.card_prod]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have huh : (u - 1) * B ≤ m - 1 := by simpa [u] using Nat.div_mul_le_self (m - 1) B
  have high := upper_endpoint hI hU huh hu hp hv.le
  have low := lower_endpoint hm (by omega)
  obtain ⟨k, hk, hl, hc, hd⟩ := cross_interval (balancedPower m) _ (lt_min hU hv) high low
  have fits (j : ℕ) (hj : u ≤ j) (hj' : j ≤ min H m) : FeasibleVisits H B m j :=
    ⟨hu.trans_le hj, (le_min_iff.mp hj').1, (le_min_iff.mp hj').2,
      hcap.trans (Nat.mul_le_mul_right B hj)⟩
  exact ⟨k, fits k hk hl.le, fits (k + 1) (by omega) hl, hc, hd⟩

end Endpoints

/-! ## Uniform balanced designs and the attaining mixture -/

/-- The samples minimizing the squared loads at a prescribed visit count. -/
private noncomputable def balancedSet (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m k : ℕ) : Finset (Finset (G × I)) :=
  univ.filter fun s => s.card = m ∧ clusterVisits s = k ∧ clusterPower s = balancedPower m k

private lemma balanced_mem {s : Finset (G × I)} :
    s ∈ balancedSet G I m k ↔
      s.card = m ∧ clusterVisits s = k ∧ clusterPower s = balancedPower m k := by
  simp only [balancedSet, mem_filter, mem_univ, true_and]

private lemma set_nonempty
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k) :
    (balancedSet G I m k).Nonempty := by
  obtain ⟨s, hs⟩ := balanced_exists hk
  exact ⟨s, balanced_mem.mpr hs⟩

/-- Draw uniformly among the size-`m` samples attaining the least
squared-load sum at visit count `k`. -/
noncomputable def balancedClusters (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m k : ℕ)
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k) : SamplingDesign (G × I) :=
  PMF.uniformOn (balancedSet G I m k) (set_nonempty hk)

/-- Exact support, including when some or all visited sites are full. -/
theorem mem_support_balancedClusters
    (m k : ℕ)
    -- USER-INPUT: This many visits is feasible.
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k)
    (s : Finset (G × I)) :
    s ∈ (balancedClusters G I m k hk).support ↔
      s.card = m ∧ clusterVisits s = k ∧
        clusterPower s = balancedPower m k := by
  rw [balancedClusters, PMF.mem_support_uniformOn_iff]
  exact balanced_mem

/-- Permute sites and separately permute the unit labels in each original site. -/
private def relabel (p : Equiv.Perm G) (q : G → Equiv.Perm I) : Equiv.Perm (G × I) where
  toFun u := (p u.1, q u.1 u.2)
  invFun u := (p.symm u.1, (q (p.symm u.1)).symm u.2)
  left_inv := by
    intro u
    simp
  right_inv := by
    intro u
    simp

omit [Fintype G] [Fintype I] in
private lemma member_relabel (p : Equiv.Perm G) (q : G → Equiv.Perm I)
    (s : Finset (G × I)) (u : G × I) :
    relabel p q u ∈ s.image (relabel p q) ↔ u ∈ s := by
  simp only [mem_image, (relabel p q).injective.eq_iff, exists_eq_right]

private lemma relabel_preserves (p : Equiv.Perm G) (q : G → Equiv.Perm I)
    (s : Finset (G × I)) (hs : s ∈ balancedSet G I m k) :
    s.image (relabel p q) ∈ balancedSet G I m k := by
  have hload (g : G) :
      clusterLoad (s.image (relabel p q)) (p g) = clusterLoad s g := by
    apply Nat.cast_injective (R := ℝ)
    rw [load_sum, load_sum, ← Equiv.sum_comp (q g)]
    refine sum_congr rfl fun i _ => ?_
    change inclusionIndicator (relabel p q (g, i)) _ = _
    simp only [inclusionIndicator, member_relabel]
  obtain ⟨hc, hv, he⟩ := balanced_mem.mp hs
  refine balanced_mem.mpr ⟨(card_image_of_injective s (relabel p q).injective).trans hc, ?_, ?_⟩
  · rw [← hv]
    apply Nat.cast_injective (R := ℝ)
    rw [visits_sum, visits_sum, ← Equiv.sum_comp p]
    simp only [hload]
  · rw [← he, clusterPower, clusterPower, ← Equiv.sum_comp p]
    simp only [hload]

private lemma balanced_invariant
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k)
    (p : Equiv.Perm G) (q : G → Equiv.Perm I) (u v : G × I) :
    pairInclusionProb (balancedClusters G I m k hk) (relabel p q u) (relabel p q v) =
      pairInclusionProb (balancedClusters G I m k hk) u v := by
  let A := balancedSet G I m k
  let e := relabel p q
  have hi : Function.Injective (fun s : Finset (G × I) => s.image e) := by
    intro s t he
    ext w
    rw [← member_relabel p q s w, ← member_relabel p q t w]
    exact iff_of_eq (congrArg (fun A => relabel p q w ∈ A) he)
  have he : A.image (fun s => s.image e) = A :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (relabel_preserves p q))
      (card_image_of_injective A hi).ge
  rw [pairInclusionProb, pairInclusionProb, balancedClusters, pmfExpect_uniformOfFinset,
    pmfExpect_uniformOfFinset]
  congr 1
  change (∑ s ∈ A, inclusionIndicator (e u) s * inclusionIndicator (e v) s) = _
  conv_lhs => rw [← he, sum_image hi.injOn]
  simp only [A, e, inclusionIndicator, member_relabel]

private lemma move_pair {A : Type*} {a b x y : A}
    (hab : a ≠ b) (hxy : x ≠ y) : ∃ p : Equiv.Perm A, p a = x ∧ p b = y := by
  classical
  let e := Equiv.swap a x
  have hx : e a = x := Equiv.swap_apply_left _ _
  have hne : x ≠ e b := hx ▸ e.injective.ne hab
  refine ⟨e.trans (Equiv.swap (e b) y), ?_, ?_⟩
  · rw [Equiv.trans_apply, hx, Equiv.swap_apply_of_ne_of_ne hne hxy]
  · exact Equiv.swap_apply_left _ _

private lemma balanced_rates
    (hG : 1 < Fintype.card G) (hI : 1 < Fintype.card I)
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k) :
    ∃ a b c, HasClusterRates (balancedClusters G I m k hk) a b c := by
  obtain ⟨g, h, hg⟩ := Fintype.one_lt_card_iff_nontrivial.mp hG
  obtain ⟨i, j, hi⟩ := Fintype.one_lt_card_iff_nontrivial.mp hI
  let π := pairInclusionProb (balancedClusters G I m k hk)
  refine ⟨π (g, i) (g, i), π (g, i) (g, j), π (g, i) (h, i), ?_⟩
  intro x u y v
  by_cases hxy : x = y
  · subst y
    rw [ite_eq_left rfl]
    by_cases huv : u = v
    · subst v
      rw [ite_eq_left rfl]
      simpa only [relabel, Equiv.coe_fn_mk, Equiv.swap_apply_left] using
        balanced_invariant hk (Equiv.swap g x) (fun _ => Equiv.swap i u) (g, i) (g, i)
    · rw [ite_eq_right huv]
      obtain ⟨e, he, hf⟩ := move_pair hi huv
      simpa only [relabel, Equiv.coe_fn_mk, Equiv.swap_apply_left, he, hf] using
        balanced_invariant hk (Equiv.swap g x) (fun _ => e) (g, i) (g, j)
  · rw [ite_eq_right hxy]
    obtain ⟨p, hp, hr⟩ := move_pair hg hxy
    let q := fun z => if z = g then Equiv.swap i u else Equiv.swap i v
    simpa only [relabel, Equiv.coe_fn_mk, hp, hr, q, ite_true, ite_eq_right hg.symm,
      Equiv.swap_apply_left] using balanced_invariant hk p q (g, i) (h, i)

/-- Probability assigned to the smaller visit count. -/
noncomputable def visitWeight (H B m k : ℕ) : ℝ :=
  (targetPower (H * B) B m - balancedPower m (k + 1)) /
    (balancedPower m k - balancedPower m (k + 1))

/-- Mix two sampling designs with respective probabilities `p` and `1 - p`. -/
private noncomputable def mixSamples (D E : SamplingDesign U)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : SamplingDesign U :=
  PMF.ofFintype (fun s => ENNReal.ofReal p * D s + ENNReal.ofReal (1 - p) * E s) (by
    have hD := D.tsum_coe
    have hE := E.tsum_coe
    rw [tsum_fintype] at hD hE
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hD, hE, mul_one, mul_one,
      ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), show p + (1 - p) = 1 by ring,
      ENNReal.ofReal_one])

omit [DecidableEq U] in
private lemma mix_expect (D E : SamplingDesign U) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (f : Finset U → ℝ) :
    pmfExpect (mixSamples D E p hp) f = p * pmfExpect D f + (1 - p) * pmfExpect E f := by
  unfold pmfExpect
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [mixSamples, PMF.ofFintype_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (D.apply_ne_top s))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (E.apply_ne_top s)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  ring

omit [DecidableEq U] in
private lemma mix_fixed {D E : SamplingDesign U} (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hD : HasSampleSize D m) (hE : HasSampleSize E m) :
    HasSampleSize (mixSamples D E p hp) m := by
  intro s hs
  by_cases hd : s ∈ D.support
  · exact hD s hd
  by_cases he : s ∈ E.support
  · exact hE s he
  exfalso
  apply (PMF.mem_support_iff _ _).mp hs
  rw [mixSamples, PMF.ofFintype_apply, (D.apply_eq_zero_iff s).mpr hd,
    (E.apply_eq_zero_iff s).mpr he, mul_zero, mul_zero, add_zero]

private lemma mix_rates {D E : SamplingDesign (G × I)} (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hd : ∃ a b c, HasClusterRates D a b c) (he : ∃ a b c, HasClusterRates E a b c) :
    ∃ a b c, HasClusterRates (mixSamples D E p hp) a b c := by
  obtain ⟨a, b, c, h⟩ := hd
  obtain ⟨u, v, w, t⟩ := he
  refine ⟨p * a + (1 - p) * u, p * b + (1 - p) * v, p * c + (1 - p) * w, ?_⟩
  intro g i r j
  rw [pairInclusionProb, mix_expect, ← pairInclusionProb, ← pairInclusionProb, h, t]
  split_ifs <;> rfl

omit [DecidableEq G] [DecidableEq I] in
private lemma weight_bounds
    (h : BracketsPower (Fintype.card G) (Fintype.card I) m k) :
    0 ≤ visitWeight (Fintype.card G) (Fintype.card I) m k ∧
      visitWeight (Fintype.card G) (Fintype.card I) m k ≤ 1 := by
  have hd := (adjacent_slopes h.1 h.2.1).1
  exact ⟨div_nonneg (sub_nonneg.mpr h.2.2.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub h.2.2.2 le_rfl)⟩

/-- Optimal survey design in the nontrivial budget range. Use the
two adjacent balanced designs with weights `p` and `1 - p`. -/
noncomputable def visitDesign (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m k : ℕ)
    (h : BracketsPower (Fintype.card G) (Fintype.card I) m k) : SamplingDesign (G × I) :=
  mixSamples (balancedClusters G I m k h.1) (balancedClusters G I m (k + 1) h.2.1)
    (visitWeight (Fintype.card G) (Fintype.card I) m k) (weight_bounds h)

/-- How to evaluate the design, including a zero or unit mixing
weight. The survey statistic `f` may be arbitrary. -/
theorem visitDesign_expect
    (m k : ℕ)
    -- USER-INPUT: Adjacent counts bracket the target moment.
    (h : BracketsPower (Fintype.card G) (Fintype.card I) m k)
    (f : Finset (G × I) → ℝ) :
    let p := visitWeight (Fintype.card G) (Fintype.card I) m k
    0 ≤ p ∧ p ≤ 1 ∧ pmfExpect (visitDesign G I m k h) f =
      p * pmfExpect (balancedClusters G I m k h.1) f +
      (1 - p) *
      pmfExpect (balancedClusters G I m (k + 1) h.2.1) f := by
  exact ⟨(weight_bounds h).1, (weight_bounds h).2, mix_expect _ _ _ _ _⟩

private lemma balanced_mean
    (hk : FeasibleVisits (Fintype.card G) (Fintype.card I) m k) :
    HasSampleSize (balancedClusters G I m k hk) m ∧
    pmfExpect (balancedClusters G I m k hk) clusterPower = balancedPower m k ∧
    pmfExpect (balancedClusters G I m k hk) (fun s => (clusterVisits s : ℝ)) = k := by
  have h := fun s => (mem_support_balancedClusters m k hk s).mp
  refine ⟨fun s hs => (h s hs).1, ?_, ?_⟩
  · rw [← pmfExpect_const (balancedClusters G I m k hk) (balancedPower m k)]
    exact agree_on_draws _ fun s hs => (h s hs).2.2
  · rw [← pmfExpect_const (balancedClusters G I m k hk) (k : ℝ)]
    exact agree_on_draws _ fun s hs => by rw [(h s hs).2.1]

private lemma visit_moments
    (h : BracketsPower (Fintype.card G) (Fintype.card I) m k) :
    HasSampleSize (visitDesign G I m k h) m ∧
    pmfExpect (visitDesign G I m k h) clusterPower =
      targetPower (Fintype.card (G × I)) (Fintype.card I) m ∧
    pmfExpect (visitDesign G I m k h) (fun s => (clusterVisits s : ℝ)) =
      k + 1 - visitWeight (Fintype.card G) (Fintype.card I) m k := by
  obtain ⟨hd, hp, hv⟩ := balanced_mean h.1
  obtain ⟨he, hq, hw⟩ := balanced_mean h.2.1
  refine ⟨mix_fixed _ _ hd he, ?_, ?_⟩
  · rw [(visitDesign_expect m k h _).2.2, hp, hq, visitWeight, Fintype.card_prod]
    have hn := (adjacent_slopes h.1 h.2.1).1.ne'
    field_simp
    ring
  · rw [(visitDesign_expect m k h _).2.2, hv, hw, Nat.cast_add, Nat.cast_one]
    ring

/-- Exact inclusion rates of each balanced component separately.
They determine its sample-mean variance even when the component
alone fails to preserve simple-sample precision. -/
theorem balancedClusters_rates
    (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m k : ℕ)
    -- USER-INPUT: At least two sites.
    (hG : 1 < Fintype.card G)
    -- USER-INPUT: At least two units per site.
    (hI : 1 < Fintype.card I)
    -- USER-INPUT: This many visits is feasible.
    (hk : FeasibleVisits (Fintype.card G)
      (Fintype.card I) m k) :
    let N : ℝ := Fintype.card (G × I)
    let B : ℝ := Fintype.card I
    let F := balancedPower m k
    HasClusterRates (balancedClusters G I m k hk) (m / N)
      ((F - m) / (N * (B - 1)))
      (((m : ℝ) ^ 2 - F) / (N * (N - B))) := by
  intro N B F
  obtain ⟨a, b, c, hr⟩ := balanced_rates hG hI hk
  obtain ⟨hd, hf, _⟩ := balanced_mean hk
  obtain ⟨g, _, _⟩ := Fintype.one_lt_card_iff_nontrivial.mp hG
  obtain ⟨i, _, _⟩ := Fintype.one_lt_card_iff_nontrivial.mp hI
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(g, i)⟩)
  have hu : 1 < B := by
    unfold B
    exact_mod_cast hI
  have he : N - B = ((Fintype.card G : ℝ) - 1) * B := by
    simp only [N, B, Fintype.card_prod, Nat.cast_mul, sub_mul, one_mul]
  have hv : 0 < N - B := by
    rw [he]
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hG)) (zero_lt_one.trans hu)
  have h₁ : N * a = m := rates_first hr hd
  have h₂ : N * (a + (B - 1) * b) = F := (rates_power hr).symm.trans hf
  have h₃ : a + (B - 1) * b + (N - B) * c = m * a := by
    rw [he, mul_assoc _ B c]
    exact rates_fixed hr hd g i
  have ha : (m : ℝ) / N = a := (div_eq_iff hn.ne').mpr (by rw [mul_comm, h₁])
  have hb : (F - m) / (N * (B - 1)) = b := by
    rw [div_eq_iff (mul_pos hn (sub_pos.mpr hu)).ne']
    linarith only [h₁, h₂]
  have hc : ((m : ℝ) ^ 2 - F) / (N * (N - B)) = c := by
    rw [div_eq_iff (mul_pos hn hv).ne']
    linarith only [h₂, congrArg (N * ·) h₃, congrArg ((m : ℝ) * ·) h₁]
  rw [ha, hb, hc]
  exact hr

/-- Expected number of distinct sites visited by a design. -/
noncomputable def expectedVisits (D : SamplingDesign (G × I)) : ℝ :=
  pmfExpect D fun s => (clusterVisits s : ℝ)

/-- Achievable expected visit counts at fixed sample size under the
population-uniform mean and variance requirements. -/
def visitCosts (G I : Type*) [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    (m : ℕ) (hm : m ≤ Fintype.card (G × I)) : Set ℝ :=
  {x | ∃ D : SamplingDesign (G × I),
    HasSampleSize D m ∧ PreservesSRS D m hm ∧ expectedVisits D = x}

/-! ## Optimality and the full equality condition -/

section Optimality

variable {D : SamplingDesign (G × I)}

private lemma tight_on_draws {Ω : Type*} [Fintype Ω] (D : PMF Ω) {f g : Ω → ℝ}
    (hl : ∀ s ∈ D.support, f s ≤ g s) :
    pmfExpect D f = pmfExpect D g ↔ ∀ s ∈ D.support, f s = g s := by
  refine ⟨fun h s hs => ?_, agree_on_draws D⟩
  have he : pmfExpect D (fun u => g u - f u) = 0 := by rw [pmfExpect_sub, h, sub_self]
  have hn (u : Ω) (_ : u ∈ univ) : 0 ≤ (D u).toReal * (g u - f u) := by
    by_cases hu : u ∈ D.support
    · exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hl u hu))
    · rw [(D.apply_eq_zero_iff u).mpr hu, ENNReal.toReal_zero, zero_mul]
  have hh := (sum_eq_zero_iff_of_nonneg hn).mp he s (mem_univ _)
  have hp := ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hp.ne')).symm

private lemma cost_line (h : BracketsPower (Fintype.card G) (Fintype.card I) m k)
    (hD : HasSampleSize D m)
    (he : pmfExpect D clusterPower = targetPower (Fintype.card (G × I)) (Fintype.card I) m) :
    let d := balancedPower m k - balancedPower m (k + 1)
    let v := (k : ℝ) + 1 - visitWeight (Fintype.card G) (Fintype.card I) m k
    v ≤ expectedVisits D ∧ (expectedVisits D = v ↔ ∀ s ∈ D.support,
      clusterPower s + d * clusterVisits s = balancedPower m (k + 1) + d * (k + 1 : ℝ)) := by
  intro d v
  let A := balancedPower m (k + 1) + d * (k + 1 : ℝ)
  let f := fun s : Finset (G × I) => clusterPower s + d * clusterVisits s
  have hd : 0 < d := (adjacent_slopes h.1 h.2.1).1
  have hl (s) (hs : s ∈ D.support) : A ≤ f s := chord_line h.1 h.2.1 s (hD s hs)
  have hA : pmfExpect D (fun _ => A) = pmfExpect D clusterPower + d * v := by
    rw [pmfExpect_const, he, Fintype.card_prod]
    unfold A v visitWeight
    change balancedPower m (k + 1) + d * (k + 1 : ℝ) =
      _ + d * ((k : ℝ) + 1 - (_ - balancedPower m (k + 1)) / d)
    rw [mul_sub, mul_div_cancel₀ _ hd.ne']
    ring
  have hf : pmfExpect D f = pmfExpect D clusterPower + d * expectedVisits D := by
    exact (pmfExpect_add D clusterPower (fun s => d * clusterVisits s)).trans
      (congrArg (pmfExpect D clusterPower + ·) (pmfExpect_smul D d _))
  have hb := order_on_draws D (f := fun _ => A) (g := f) hl
  rw [hA, hf, add_le_add_iff_left] at hb
  refine ⟨le_of_mul_le_mul_left hb hd, ?_⟩
  have ht := tight_on_draws D (f := fun _ => A) (g := f) hl
  rw [hA, hf, add_right_inj, mul_right_inj' hd.ne'] at ht
  simpa only [eq_comm (a := v), eq_comm (a := A)] using ht

/-- Under the scalar moment constraint alone, every fixed-size
design obeys the sharp lower bound on expected visits. -/
theorem expectedVisits_lower
    (D : SamplingDesign (G × I)) (m k : ℕ)
    -- USER-INPUT: The survey fixes the number measured.
    (hD : HasSampleSize D m)
    -- USER-INPUT: Adjacent counts bracket the target moment.
    (h : BracketsPower (Fintype.card G) (Fintype.card I) m k)
    -- USER-INPUT: The squared loads match the target in mean.
    (he : pmfExpect D clusterPower =
      targetPower (Fintype.card (G × I)) (Fintype.card I) m) :
    (k : ℝ) + 1 -
      visitWeight (Fintype.card G) (Fintype.card I) m k ≤
        expectedVisits D := by
  exact (cost_line h hD he).1

/-- The mixed design measures exactly `m` people, matches simple
sampling for all responses, and minimizes expected visits among
all competing designs, including asymmetric ones. -/
theorem visitDesign_optimal
    (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m k : ℕ)
    -- USER-INPUT: At least two sites.
    (hG : 1 < Fintype.card G)
    -- USER-INPUT: At least two units per site.
    (hI : 1 < Fintype.card I)
    -- LEAN-ONLY: The reference sample exists.
    (hm : m ≤ Fintype.card (G × I))
    -- USER-INPUT: Adjacent counts bracket the target moment.
    (h : BracketsPower (Fintype.card G) (Fintype.card I) m k) :
    let D := visitDesign G I m k h
    HasSampleSize D m ∧ PreservesSRS D m hm ∧
      expectedVisits D = k + 1 -
        visitWeight (Fintype.card G) (Fintype.card I) m k ∧
      IsLeast (visitCosts G I m hm) (expectedVisits D) := by
  intro D
  have hp := h.1.1.trans_le h.1.2.2.1
  obtain ⟨hd, he, hv⟩ := visit_moments h
  have hr : ∃ a b c, HasClusterRates D a b c :=
    mix_rates _ _ (balanced_rates hG hI h.1) (balanced_rates hG hI h.2.1)
  have hs := (clusterRates_preservesSRS_iff D m hG hI hm hp hd hr).mpr he
  refine ⟨hd, hs, hv, ⟨D, hd, hs, rfl⟩, ?_⟩
  rintro _ ⟨E, hf, hu, rfl⟩
  exact hv.le.trans (expectedVisits_lower E m k hf h (preservesSRS_power E m hm hp hf hu))

/-- A sharpness check for any competing design. Its cost is
minimal exactly when every supported sample lies on the chord. -/
theorem expectedVisits_optimal_iff
    (D : SamplingDesign (G × I)) (m k : ℕ)
    -- USER-INPUT: At least two sites.
    (hG : 1 < Fintype.card G)
    -- USER-INPUT: At least two units per site.
    (hI : 1 < Fintype.card I)
    -- LEAN-ONLY: The reference sample exists.
    (hm : m ≤ Fintype.card (G × I))
    -- USER-INPUT: Adjacent counts bracket the target moment.
    (h : BracketsPower (Fintype.card G) (Fintype.card I) m k)
    -- USER-INPUT: The number measured is fixed.
    (hD : HasSampleSize D m)
    -- USER-INPUT: Precision is preserved for every response.
    (hs : PreservesSRS D m hm) :
    let d := balancedPower m k - balancedPower m (k + 1)
    IsLeast (visitCosts G I m hm) (expectedVisits D) ↔
      ∀ s ∈ D.support, clusterPower s + d * clusterVisits s =
        balancedPower m (k + 1) + d * (k + 1 : ℝ) := by
  obtain ⟨_, _, hv, hl⟩ := visitDesign_optimal G I m k hG hI hm h
  have hp := h.1.1.trans_le h.1.2.2.1
  rw [hv] at hl
  dsimp only
  rw [← (cost_line h hD (preservesSRS_power D m hm hp hD hs)).2]
  exact ⟨fun hd => hd.unique hl, fun he => he.symm ▸ hl⟩

private lemma reference_ok {U : Type*} [Fintype U] [DecidableEq U]
    (hm : m ≤ Fintype.card U) (hp : 0 < m) : PreservesSRS (simpleRandomSampling m hm) m hm :=
  fun y => ⟨srs_sampleMean_unbiased m hm hp.ne' y, le_rfl⟩

/-- A single measurement forces one visit. When even all but one
of the sites have too little capacity, every site must be visited. -/
theorem expectedVisits_forced
    (D : SamplingDesign (G × I)) (m : ℕ)
    -- USER-INPUT: The sample size is fixed.
    (hD : HasSampleSize D m) :
    (m = 1 → expectedVisits D = 1) ∧
    ((Fintype.card G - 1) * Fintype.card I < m →
      expectedVisits D = Fintype.card G) := by
  constructor
  · intro he
    rw [expectedVisits, ← pmfExpect_const D (1 : ℝ)]
    apply agree_on_draws
    intro s hs
    obtain ⟨_, hl, hu⟩ := visits_bounds s
    rw [hD s hs, he] at hl hu
    have h : clusterVisits s ≠ 0 := by
      intro h
      simp [h] at hu
    exact_mod_cast (by omega : clusterVisits s = 1)
  · intro hm
    rw [expectedVisits, ← pmfExpect_const D (Fintype.card G : ℝ)]
    apply agree_on_draws
    intro s hs
    obtain ⟨hl, _, hu⟩ := visits_bounds s
    rw [hD s hs] at hu
    have h : Fintype.card G ≤ clusterVisits s := by
      by_contra! hn
      exact hm.not_ge (hu.trans (Nat.mul_le_mul_right _ (by omega)))
    rw [hl.antisymm h]

private lemma reference_forced (hm : m ≤ Fintype.card (G × I)) (hp : 0 < m)
    (h : m = 1 ∨ (Fintype.card G - 1) * Fintype.card I < m) :
    IsLeast (visitCosts G I m hm) (expectedVisits (simpleRandomSampling m hm)) := by
  have hd := simple_fixed hm
  refine ⟨⟨_, hd, reference_ok hm hp, rfl⟩, ?_⟩
  rintro _ ⟨D, he, _, rfl⟩
  rcases h with h | h
  · rw [(expectedVisits_forced _ m hd).1 h, (expectedVisits_forced _ m he).1 h]
  · rw [(expectedVisits_forced _ m hd).2 h, (expectedVisits_forced _ m he).2 h]

/-- Every positive feasible budget admits an optimal survey. -/
theorem exists_minimumVisits
    (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m : ℕ)
    -- USER-INPUT: At least two sites.
    (hG : 1 < Fintype.card G)
    -- USER-INPUT: At least two units per site.
    (hI : 1 < Fintype.card I)
    -- USER-INPUT: Measure at least one unit.
    (hp : 0 < m)
    -- LEAN-ONLY: There are enough units to measure.
    (hm : m ≤ Fintype.card (G × I)) :
    ∃ D : SamplingDesign (G × I),
      HasSampleSize D m ∧ PreservesSRS D m hm ∧
      IsLeast (visitCosts G I m hm) (expectedVisits D) := by
  by_cases h : m = 1 ∨ (Fintype.card G - 1) * Fintype.card I < m
  · exact ⟨_, simple_fixed hm, reference_ok hm hp, reference_forced hm hp h⟩
  obtain ⟨k, hk⟩ := exists_bracketsPower G I m hI (by omega) (by omega)
  obtain ⟨hd, he, _, hl⟩ := visitDesign_optimal G I m k hG hI hm hk
  exact ⟨_, hd, he, hl⟩

end Optimality

/-! ## Strict savings relative to simple random sampling -/

/- If the two sample summaries satisfy an affine identity, the
required moment determines the cost of every eligible design. -/
private lemma affine_cost {D : SamplingDesign (G × I)}
    (hD : HasSampleSize D m) (hm : m ≤ Fintype.card (G × I)) (hp : 0 < m)
    (h : PreservesSRS D m hm) {d t : ℝ} (hd : 0 < d)
    (ha : ∀ s : Finset (G × I), s.card = m → clusterPower s + d * clusterVisits s = t) :
    expectedVisits D = expectedVisits (simpleRandomSampling m hm) := by
  have hs (E : SamplingDesign (G × I)) (he : HasSampleSize E m) :
      pmfExpect E clusterPower + d * expectedVisits E = t := by
    unfold expectedVisits
    rw [← pmfExpect_smul, ← pmfExpect_add, ← pmfExpect_const E t]
    exact agree_on_draws _ fun s hv => ha s (he s hv)
  have e := (hs D hD).trans (hs _ (simple_fixed hm)).symm
  rw [preservesSRS_power D m hm hp hD h, simple_power hm hp] at e
  exact mul_left_cancel₀ hd.ne' (add_left_cancel e)

private lemma small_loads (s : Finset (G × I)) (hc : s.card = m)
    (h : Fintype.card I ≤ 2 ∨ m ≤ 2) :
    clusterPower s + 2 * clusterVisits s = 3 * (m : ℝ) := by
  have he := exact_line 1 s hc (by
    intro g hg
    have hu := load_bound s g
    have hv : clusterLoad s g ≤ m := by
      rw [← hc, ← sum_load]
      exact single_le_sum (f := clusterLoad s) (fun _ _ => Nat.zero_le _) (mem_univ g)
    omega)
  norm_num at he
  linarith

private lemma two_sites (s : Finset (G × I)) (hc : s.card = 3) (h : Fintype.card G = 2) :
    clusterPower s + 4 * clusterVisits s = 13 := by
  obtain ⟨g, t, hgt, hg⟩ := card_eq_two.mp (show #(univ : Finset G) = 2 by simpa)
  have he := (sum_load s).trans hc
  rw [hg, sum_pair hgt] at he
  rw [clusterPower, visits_sum, hg, sum_pair hgt, sum_pair hgt]
  have hh : clusterLoad s g ≤ 3 := by omega
  interval_cases h₀ : clusterLoad s g <;>
    have ht : clusterLoad s t = 3 - clusterLoad s g := by omega
  all_goals
    rw [ht, h₀]
    norm_num

private lemma three_sites {d t : ℝ} (hG : 3 ≤ Fintype.card G) (hI : 3 ≤ Fintype.card I)
    (he : ∀ s : Finset (G × I), s.card = 3 → clusterPower s + d * clusterVisits s = t) :
    False := by
  have h (k : ℕ) (hk : 0 < k) (hl : k ≤ 3) :
      balancedPower 3 k + d * k = t := by
    obtain ⟨s, hs, hv, hp⟩ := balanced_exists
      (show FeasibleVisits (Fintype.card G) (Fintype.card I) 3 k from
        ⟨hk, hl.trans hG, hl, hI.trans (Nat.le_mul_of_pos_left _ hk)⟩)
    simpa only [hv, hp] using he s hs
  have h₁ := h 1 (by decide) (by decide)
  have h₂ := h 2 (by decide) (by decide)
  have h₃ := h 3 (by decide) (by decide)
  norm_num [balancedPower] at h₁ h₂ h₃
  linarith

/- With at least four draws we can keep the visited sites fixed and
move one observation from a load of at least three to a load of one.
The two possible samples cannot both lie on an affine cost bound. -/
omit [DecidableEq G] [DecidableEq I] in
private lemma initial_loads (g h : G) (hne : g ≠ h) (hb : 3 ≤ Fintype.card I)
    (hm : 4 ≤ m) (hc : m ≤ (Fintype.card G - 1) * Fintype.card I) :
    ∃ a : G → ℕ, (∀ r, a r ≤ Fintype.card I) ∧
      ∑ r, a r = m ∧ a g = 1 ∧ 3 ≤ a h := by
  classical
  obtain ⟨A, hA⟩ := powersetCard_nonempty.mpr
    (show 3 ≤ #(univ : Finset I) by simpa)
  have h3 := (mem_powersetCard.mp hA).2
  let P := ({h} : Finset G) ×ˢ A
  let R := (univ.erase g) ×ˢ (univ : Finset I)
  have hs : P ⊆ R := by
    intro u hu
    obtain ⟨hx, _⟩ := mem_product.mp hu
    exact mem_product.mpr ⟨mem_erase.mpr ⟨(mem_singleton.mp hx).symm ▸ hne.symm, mem_univ _⟩,
      mem_univ _⟩
  have hp : P.card ≤ m - 1 := by
    simp [P, h3]
    omega
  have hr : m - 1 ≤ R.card := by
    simp only [R, card_product, card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨s, hps, hsr, hcard⟩ := exists_subsuperset_card_eq hs hp hr
  have hg : clusterLoad s g = 0 := by
    apply card_eq_zero.mpr
    ext i
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro hi
    exact (mem_erase.mp (mem_product.mp (hsr hi)).1).1 rfl
  have hh : 3 ≤ clusterLoad s h := by
    rw [← h3]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,
      hps (mem_product.mpr ⟨mem_singleton_self h, hi⟩)⟩
  refine ⟨fun r => clusterLoad s r + if g = r then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro r
    by_cases he : g = r
    · subst r
      simp [hg]
      omega
    · simpa [he] using load_bound s r
  · rw [sum_add_distrib, sum_load, hcard, sum_ite_eq, ite_eq_left (mem_univ _)]
    omega
  · simp [hg]
  · simpa [hne] using hh

omit [DecidableEq G] in
private lemma sum_two_changes {A : Type*} [AddCommMonoid A] {g h : G} (hne : g ≠ h)
    (a b : G → A) (he : ∀ r, r ≠ g → r ≠ h → a r = b r) :
    (∑ r, a r) + (b g + b h) = (∑ r, b r) + (a g + a h) := by
  classical
  let R := (univ.erase g).erase h
  have ha (f : G → A) : ∑ r, f r = (∑ r ∈ R, f r) + f h + f g := by
    rw [← sum_erase_add _ f (mem_univ g), ← sum_erase_add _ f (mem_erase.mpr
      ⟨hne.symm, mem_univ h⟩ : h ∈ univ.erase g)]
  have hs : ∑ r ∈ R, a r = ∑ r ∈ R, b r := by
    refine sum_congr rfl fun r hr => ?_
    exact he r (mem_erase.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1
  rw [ha a, ha b, hs]
  ac_rfl

private lemma different_power {d t : ℝ} (hG : 1 < Fintype.card G) (hI : 3 ≤ Fintype.card I)
    (hm : 4 ≤ m) (hc : m ≤ (Fintype.card G - 1) * Fintype.card I)
    (he : ∀ s : Finset (G × I), s.card = m → clusterPower s + d * clusterVisits s = t) :
    False := by
  obtain ⟨g, h, hne⟩ := Fintype.one_lt_card_iff_nontrivial.mp hG
  obtain ⟨a, hu, hsum, hg, hh⟩ := initial_loads g h hne hI hm hc
  let b (r : G) := if r = g then 2 else if r = h then a h - 1 else a r
  have bg : b g = 2 := by simp [b]
  have bh : b h = a h - 1 := by simp [b, hne.symm]
  have eq (r) (u : r ≠ g) (v : r ≠ h) : a r = b r := by simp [b, u, v]
  have hcap (r) : b r ≤ Fintype.card I := by
    by_cases x : r = g
    · rw [x, bg]
      omega
    by_cases z : r = h
    · rw [z, bh]
      exact (Nat.sub_le _ _).trans (hu h)
    rw [← eq r x z]
    exact hu r
  obtain ⟨s, hs⟩ := realize_loads a hu
  obtain ⟨u, hv⟩ := realize_loads b hcap
  have hcard : u.card = m := by
    rw [← sum_load]
    simp only [hv]
    have ha := sum_two_changes hne a b eq
    rw [hg, bg, bh, hsum] at ha
    omega
  have hvv : clusterVisits s = clusterVisits u := by
    unfold clusterVisits
    congr 1
    apply filter_congr
    intro r _
    rw [hs, hv]
    by_cases x : r = g
    · rw [x, hg, bg]
      omega
    by_cases z : r = h
    · rw [z, bh]
      omega
    rw [eq r x z]
  have h₁ := he s (by simp only [← hsum, ← sum_load, hs])
  have h₂ := he u hcard
  rw [hvv] at h₁
  have hp := sum_two_changes hne (fun r => (a r : ℝ) ^ 2)
    (fun r => (b r : ℝ) ^ 2) (fun r x z => by rw [eq r x z])
  simp only [clusterPower, hs, hv] at h₁ h₂
  rw [hg, bg, bh, Nat.cast_sub (by omega : 1 ≤ a h)] at hp
  push_cast at hp
  have hr : (3 : ℝ) ≤ a h := by exact_mod_cast hh
  linarith

/-- Exact budgets where a different design can reduce expected site
visits strictly while retaining the simple-sample precision guarantee. -/
theorem fewerVisits_iff
    (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m : ℕ)
    -- USER-INPUT: At least two sites.
    (hG : 1 < Fintype.card G)
    -- USER-INPUT: At least two units per site.
    (hI : 1 < Fintype.card I)
    -- USER-INPUT: Measure at least one unit.
    (hp : 0 < m)
    -- LEAN-ONLY: There are enough units to measure.
    (hm : m ≤ Fintype.card (G × I)) :
    (∃ D : SamplingDesign (G × I),
      HasSampleSize D m ∧ PreservesSRS D m hm ∧
      expectedVisits D <
        expectedVisits (simpleRandomSampling m hm)) ↔
    3 ≤ Fintype.card I ∧ 3 ≤ m ∧
      m ≤ (Fintype.card G - 1) * Fintype.card I ∧
      (3 ≤ Fintype.card G ∨ 4 ≤ m) := by
  constructor
  · rintro ⟨D, hd, hs, ht⟩
    have hb : ¬(Fintype.card I ≤ 2 ∨ m ≤ 2) := by
      intro h
      exact ht.ne (affine_cost hd hm hp hs (by norm_num : (0 : ℝ) < 2)
        (fun s hc => small_loads s hc h))
    have hu : m ≤ (Fintype.card G - 1) * Fintype.card I := by
      by_contra! h
      exact ht.not_ge ((reference_forced hm hp (Or.inr h)).2 ⟨D, hd, hs, rfl⟩)
    refine ⟨by omega, by omega, hu, ?_⟩
    by_contra! h
    have he : m = 3 := by omega
    subst m
    exact ht.ne (affine_cost hd hm hp hs (by norm_num : (0 : ℝ) < 4)
      (fun s hc => two_sites s hc (by omega)))
  · rintro ⟨hb, hm3, hu, hn⟩
    obtain ⟨k, hk⟩ := exists_bracketsPower G I m hI (by omega) hu
    obtain ⟨hd, hs, _, hl⟩ := visitDesign_optimal G I m k hG hI hm hk
    have ha := simple_fixed hm
    have hi := reference_ok hm hp
    refine ⟨_, hd, hs, lt_of_le_of_ne (hl.2 ⟨_, ha, hi, rfl⟩) ?_⟩
    intro eq
    rw [eq] at hl
    have ht := (expectedVisits_optimal_iff _ m k hG hI hm hk ha hi).mp hl
    have he := fun (s : Finset (G × I)) (hc : s.card = m) =>
      ht s (mem_support_simpleRandomSampling.mpr hc)
    rcases eq_or_lt_of_le hm3 with e | e
    · subst m
      exact three_sites (by omega) hb he
    · exact different_power hG hb e hu he

private lemma omitted_site (m : ℕ) (hm : m ≤ Fintype.card (G × I)) (g : G) :
    pmfExpect (simpleRandomSampling m hm)
      (fun s => if clusterLoad s g = 0 then 1 else 0) =
    (Nat.choose ((Fintype.card G - 1) * Fintype.card I) m : ℝ) /
      Nat.choose (Fintype.card (G × I)) m := by
  let R := (univ.erase g) ×ˢ (univ : Finset I)
  have he : (powersetCard m (univ : Finset (G × I))).filter
      (fun s => clusterLoad s g = 0) = powersetCard m R := by
    ext s
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hc, hs⟩
      refine ⟨?_, hc⟩
      rintro ⟨h, i⟩ hi
      have hne : h ≠ g := by
        rintro rfl
        have hp : 0 < clusterLoad s h := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
        omega
      exact mem_product.mpr ⟨mem_erase.mpr ⟨hne, mem_univ _⟩, mem_univ _⟩
    · rintro ⟨hs, hc⟩
      refine ⟨hc, card_eq_zero.mpr ?_⟩
      ext i
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun hi => (mem_erase.mp (mem_product.mp (hs hi)).1).1 rfl
  rw [simpleRandomSampling, pmfExpect_uniformOfFinset, sum_boole, he, card_powersetCard,
    card_univ, card_powersetCard, show R.card = _ from card_product _ _,
    card_erase_of_mem (mem_univ g), card_univ, card_univ, div_eq_mul_inv, mul_comm]

/-- Exact benchmark cost. A site is missed precisely by the samples
drawn entirely from its complement. This includes the empty sample. -/
theorem srs_expectedVisits
    (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] (m : ℕ)
    -- LEAN-ONLY: The reference sample exists.
    (hm : m ≤ Fintype.card (G × I)) :
    expectedVisits (simpleRandomSampling m hm) =
      Fintype.card G * (1 -
        (Nat.choose
          ((Fintype.card G - 1) * Fintype.card I) m : ℝ) /
          Nat.choose (Fintype.card (G × I)) m) := by
  have h (s : Finset (G × I)) : (clusterVisits s : ℝ) =
      ∑ g, (1 - if clusterLoad s g = 0 then 1 else 0 : ℝ) := by
    rw [visits_sum]
    refine sum_congr rfl fun g _ => ?_
    rcases Nat.eq_zero_or_pos (clusterLoad s g) with e | e
    · simp [e]
    · simp [e, e.ne']
  unfold expectedVisits
  simp_rw [h]
  rw [pmfExpect_sum]
  simp only [pmfExpect_sub, pmfExpect_const, omitted_site, sum_const, card_univ, nsmul_eq_mul]

end StatLean.ExperimentalDesign
