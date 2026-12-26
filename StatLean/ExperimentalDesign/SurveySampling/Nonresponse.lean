import StatLean.ExperimentalDesign.SurveySampling.SimpleRandomSampling

/-!
# Two-phase sampling of initial nonrespondents

The population, responses and initial response types are fixed. The first
sample is simple random without replacement. Of its initial nonrespondents
we subsample an integer number, again without replacement, and observe every
unit chosen for follow-up. The observer learns the initial response types
inside the first sample only.

We compute the variance of the weighted mean and ask when *one* rule based
on these observations can estimate it without bias for every response group
and every population. The rule must follow up at least two units whenever
at least two are missing from the first sample. The proof of necessity
sums over possible response groups and uses a mixed difference in two values.

See S. L. Lohr, *Sampling: Design and Analysis*, 2nd ed. (2010), (8.1) and
(12.5)–(12.7), for the classical estimator and two-phase variance formulas.
We keep the integer counts, reduce the variance increment to a population
quantity and derive the criterion for a rule uniform over response types.
-/

namespace StatLean.ExperimentalDesign

open Finset

variable {U : Type*} {n : ℕ}

/-- The number selected for follow-up fits the group and is positive for
every nonempty group. This also forces zero selections from an empty group. -/
def ValidFollowUp (k : ℕ → ℕ) : Prop :=
  (∀ b, k b ≤ b) ∧ ∀ b, b ≠ 0 → k b ≠ 0

/-- A record of labels, consisting of the first sample, its initial
nonrespondents and the subsample selected for follow-up, in that order. -/
abbrev FollowUpSample (U : Type*) := Finset U × Finset U × Finset U

/-- Variance within a set of units, with divisor one less than its size.
We use zero on singletons and on the empty set. -/
noncomputable def withinVariance (y : U → ℝ) (B : Finset U) : ℝ :=
  ((B.card : ℝ) - 1)⁻¹ * ∑ i ∈ B, (y i - sampleMean y B) ^ 2

/-- The multiplier on the variance within the initial nonrespondents
when the sample, group and follow-up sizes are `n`, `b` and `r`. -/
noncomputable def followUpFactor (n b r : ℕ) : ℝ :=
  ((b : ℝ) / n) ^ 2 * ((r : ℝ)⁻¹ - (b : ℝ)⁻¹)

/-- A simple random subsample of `r` units drawn from the set `B`. -/
noncomputable def followUpDraw (B : Finset U) (r : ℕ) (hr : r ≤ B.card) :
    PMF (Finset U) :=
  PMF.uniformOn (B.powersetCard r) (powersetCard_nonempty.mpr hr)

variable [DecidableEq U]

/-- Labels whose values are observed, including successful follow-up. -/
def followUpUnits (w : FollowUpSample U) : Finset U :=
  (w.1 \ w.2.1) ∪ w.2.2

/-- Observed responses padded by zeros elsewhere. The labels in the record
make an observed zero distinguishable from a missing value. -/
noncomputable def followUpData (y : U → ℝ) (w : FollowUpSample U) (i : U) : ℝ :=
  if i ∈ followUpUnits w then y i else 0

/-- Give each initial respondent weight one and expand the follow-up mean
to the full number of nonrespondents before dividing by the sample size. -/
noncomputable def followUpMean (y : U → ℝ) (w : FollowUpSample U) : ℝ :=
  (w.1.card : ℝ)⁻¹ *
    ((∑ i ∈ w.1 \ w.2.1, y i) + (w.2.1.card : ℝ) * sampleMean y w.2.2)

variable [Fintype U]

/-- The joint sampling law given the fixed group `M` of initial nonrespondents.
Only the intersection of `M` with the first sample is in the record. -/
noncomputable def followUpDesign (n : ℕ) (hn : n ≤ Fintype.card U)
    (k : ℕ → ℕ) (hk : ValidFollowUp k) (M : Finset U) : PMF (FollowUpSample U) :=
  (simpleRandomSampling n hn).bind fun s =>
    (followUpDraw (s ∩ M) _ (hk.1 _)).map fun t => (s, s ∩ M, t)

/-- A variance estimate accounting both for the first sample and for
subsampling. It uses only the record, observed responses and population size. -/
noncomputable def followUpVarianceEstimate (y : U → ℝ) (w : FollowUpSample U) : ℝ :=
  let v := followUpFactor w.1.card w.2.1.card w.2.2.card * withinVariance y w.2.2
  (1 - (w.1.card : ℝ) / Fintype.card U) / (w.1.card - 1 : ℝ) *
    (followUpMean (fun i => y i ^ 2) w - followUpMean y w ^ 2 + v) + v

section Subsamples

omit [Fintype U] [DecidableEq U] in
private lemma mean_on_group (B : Finset U) (y : U → ℝ) :
    populationMean (fun i : B => y i) = sampleMean y B := by
  rw [populationMean, Fintype.card_coe, sampleMean]
  exact congrArg ((B.card : ℝ)⁻¹ * ·) (sum_attach B y)

omit [Fintype U] [DecidableEq U] in
private lemma variance_on_group (B : Finset U) (y : U → ℝ) :
    populationVariance (fun i : B => y i) = withinVariance y B := by
  rw [populationVariance, mean_on_group, Fintype.card_coe, withinVariance]
  exact congrArg (((B.card : ℝ) - 1)⁻¹ * ·)
    (sum_attach B fun i => (y i - sampleMean y B) ^ 2)

omit [DecidableEq U] in
private lemma population_gap (hN : 2 ≤ Fintype.card U) (y : U → ℝ) :
    populationMean (fun i => y i ^ 2) - populationMean y ^ 2 =
      (1 - (Fintype.card U : ℝ)⁻¹) * populationVariance y := by
  have h : (1 : ℝ) < Fintype.card U := by exact_mod_cast (show 1 < Fintype.card U from hN)
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  rw [populationVariance, sum_sq_sub_populationMean]
  unfold populationMean
  field_simp

omit [Fintype U] [DecidableEq U] in
private lemma sample_gap (B : Finset U) (hb : 2 ≤ B.card) (y : U → ℝ) :
    withinVariance y B = (B.card : ℝ) / (B.card - 1 : ℝ) *
      (sampleMean (fun i => y i ^ 2) B - sampleMean y B ^ 2) := by
  have he := population_gap (U := ↥B) (by simpa only [Fintype.card_coe] using hb)
    (fun i => y i)
  rw [mean_on_group B (fun i => y i ^ 2), mean_on_group, Fintype.card_coe,
    variance_on_group] at he
  have h : (1 : ℝ) < B.card := by exact_mod_cast (show 1 < B.card from hb)
  have h0 : (B.card : ℝ) ≠ 0 := by linarith
  have h1 : (B.card : ℝ) - 1 ≠ 0 := by linarith
  rw [he]
  field_simp

private lemma expect_on_support {Ω : Type*} [Fintype Ω] (D : PMF Ω) {f g : Ω → ℝ}
    (he : ∀ w ∈ D.support, f w = g w) : pmfExpect D f = pmfExpect D g := by
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : D w = 0
  · simp [hw]
  rw [he w hw]

private lemma expect_sample_variance (hn : n ≤ Fintype.card U)
    (hn2 : 2 ≤ n) (y : U → ℝ) :
    pmfExpect (simpleRandomSampling n hn) (withinVariance y) = populationVariance y := by
  have hn0 : n ≠ 0 := by omega
  let D := simpleRandomSampling n hn
  have eq : pmfExpect D (withinVariance y) = pmfExpect D (fun s =>
      (n : ℝ) / (n - 1 : ℝ) * (sampleMean (fun i => y i ^ 2) s - sampleMean y s ^ 2)) := by
    refine expect_on_support D fun s hs => ?_
    have he := mem_support_simpleRandomSampling.mp hs
    rw [sample_gap s (by omega), he]
  have hV := pmfVar_eq_expect_sq_sub_sq D (sampleMean y)
  rw [show pmfVar D (sampleMean y) = _ from srs_sampleMean_variance n hn hn0 y,
    show pmfExpect D (sampleMean y) = _ from srs_sampleMean_unbiased n hn hn0 y] at hV
  have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn2)
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h' : (n : ℝ) - 1 ≠ 0 := by linarith
  have hN : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change pmfExpect D _ = _
  rw [eq, pmfExpect_smul, pmfExpect_sub, eq_add_of_sub_eq hV.symm,
    show pmfExpect D (sampleMean (fun i => y i ^ 2)) = _ from
      srs_sampleMean_unbiased n hn hn0 (fun i => y i ^ 2), add_comm, ← sub_sub,
    population_gap (hn2.trans hn)]
  field_simp
  ring

-- Identify a draw within B with ordinary SRS on the subtype of its members.
private lemma expect_on_group (B : Finset U) (r : ℕ) (hr : r ≤ B.card)
    (f : Finset U → ℝ) :
    pmfExpect (followUpDraw B r hr) f =
      pmfExpect (simpleRandomSampling r (U := ↥B) (by simpa only [Fintype.card_coe] using hr))
        (fun t => f (t.map (Function.Embedding.subtype (· ∈ B)))) := by
  let e := Function.Embedding.subtype (fun i => i ∈ B)
  have h : (univ : Finset B).map e = B := attach_map_val
  have h' : B.powersetCard r =
      ((univ : Finset B).powersetCard r).map (mapEmbedding e).toEmbedding :=
    (congrArg (powersetCard r) h).symm.trans (powersetCard_map e _ _)
  rw [followUpDraw, pmfExpect_uniformOfFinset, simpleRandomSampling, pmfExpect_uniformOfFinset,
    h', card_map, sum_map]
  rfl

omit [DecidableEq U] in
private lemma followUpDraw_mean (B : Finset U) (r : ℕ)
    (hr : r ≤ B.card) (hr0 : r ≠ 0) (y : U → ℝ) :
    pmfExpect (followUpDraw B r hr) (sampleMean y) = sampleMean y B := by
  classical
  rw [expect_on_group, ← mean_on_group]
  refine Eq.trans ?_ (srs_sampleMean_unbiased r (by simpa using hr) hr0 (fun i : B => y i))
  refine expect_on_support _ fun t _ => ?_
  rw [sampleMean, card_map, sum_map, sampleMean]
  rfl

omit [DecidableEq U] in
private lemma followUpDraw_var (B : Finset U) (r : ℕ)
    (hr : r ≤ B.card) (hr0 : r ≠ 0) (y : U → ℝ) :
    pmfVar (followUpDraw B r hr) (sampleMean y) =
      (1 - (r : ℝ) / B.card) * withinVariance y B / (r : ℝ) := by
  classical
  rw [pmfVar, followUpDraw_mean B r hr hr0, expect_on_group]
  have hv := srs_sampleMean_variance r (U := ↥B) (by simpa using hr) hr0 (fun i => y i)
  rw [pmfVar, srs_sampleMean_unbiased _ _ hr0, mean_on_group, variance_on_group] at hv
  conv_rhs at hv => rw [Fintype.card_coe]
  refine Eq.trans ?_ hv
  refine expect_on_support _ fun t _ => ?_
  rw [sampleMean, card_map, sum_map, sampleMean]
  rfl

omit [DecidableEq U] in
private lemma followUpDraw_within (B : Finset U) (r : ℕ)
    (hr : r ≤ B.card) (hr2 : 2 ≤ r) (y : U → ℝ) :
    pmfExpect (followUpDraw B r hr) (withinVariance y) = withinVariance y B := by
  classical
  rw [expect_on_group, ← variance_on_group]
  refine Eq.trans ?_ (expect_sample_variance (by simpa using hr) hr2 (fun i : B => y i))
  refine expect_on_support _ fun t _ => ?_
  rw [withinVariance, card_map, sum_map, sampleMean, card_map, sum_map,
    withinVariance, sampleMean]
  rfl

end Subsamples

private lemma expect_bind_finite {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (D : PMF Ω) (E : Ω → PMF Ξ) (f : Ξ → ℝ) :
    pmfExpect (D.bind E) f = pmfExpect D (fun s => pmfExpect (E s) f) := by
  have he : ∀ t, (D.bind E t).toReal = ∑ s, (D s).toReal * (E s t).toReal := by
    intro t
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · exact fun s _ => ENNReal.mul_ne_top (D.apply_ne_top _) ((E s).apply_ne_top _)
  simp only [pmfExpect, he, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private lemma expect_followUp (hn : n ≤ Fintype.card U)
    {k : ℕ → ℕ} (hk : ValidFollowUp k) (M : Finset U) (f : FollowUpSample U → ℝ) :
    pmfExpect (followUpDesign n hn k hk M) f = pmfExpect (simpleRandomSampling n hn)
      (fun s => pmfExpect (followUpDraw (s ∩ M) _ (hk.1 _)) (fun t => f (s, s ∩ M, t))) := by
  simp only [followUpDesign, expect_bind_finite, pmfExpect_map]

omit [DecidableEq U] [Fintype U] in
private lemma mem_followUpDraw {B : Finset U} {r : ℕ} {hr : r ≤ B.card}
    {t : Finset U} :
    t ∈ (followUpDraw B r hr).support ↔ t ⊆ B ∧ t.card = r := by
  rw [followUpDraw, PMF.mem_support_uniformOn_iff, mem_powersetCard]

private lemma mem_followUp {hn : n ≤ Fintype.card U} {M : Finset U}
    {k : ℕ → ℕ} {hk : ValidFollowUp k} {w : FollowUpSample U}
    (hw : w ∈ (followUpDesign n hn k hk M).support) :
    w.1.card = n ∧ w.2.1 = w.1 ∩ M ∧ w.2.2 ⊆ w.2.1 ∧
      w.2.2.card = k w.2.1.card := by
  obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨mem_support_simpleRandomSampling.mp hs, rfl, mem_followUpDraw.mp ht⟩

-- Split a sample according to its intersection with a fixed group. Later we
-- also reverse the roles, fixing the sample and varying the response group.
private lemma sum_by_response_count (s : Finset U) (m : ℕ) (f : Finset U → ℝ) :
    ∑ d ∈ (univ : Finset U).powersetCard m, f (s ∩ d) =
      ∑ b ∈ range (m + 1), ((Fintype.card U - s.card).choose (m - b) : ℝ) *
        ∑ x ∈ s.powersetCard b, f x := by
  have hm : ∀ d ∈ (univ : Finset U).powersetCard m, (s ∩ d).card ∈ range (m + 1) := by
    intro d hd
    rw [mem_range, Nat.lt_succ_iff, ← (mem_powersetCard.mp hd).2]
    exact card_le_card inter_subset_right
  rw [← sum_fiberwise_of_maps_to (g := fun d => (s ∩ d).card) hm]
  refine sum_congr rfl fun b hb => ?_
  have hbm : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
  have separate : ∀ x ∈ s.powersetCard b, ∀ c ∈ sᶜ.powersetCard (m - b),
      s ∩ (x ∪ c) = x ∧ (x ∪ c) \ s = c ∧ Disjoint x c := by
    intro x hx c hc
    have hxs := (mem_powersetCard.mp hx).1
    have hcs := (mem_powersetCard.mp hc).1
    have hn : ∀ i ∈ c, i ∉ s := fun _ hi => mem_compl.mp (hcs hi)
    refine ⟨?_, ?_, disjoint_left.mpr fun i hi hc' => hn i hc' (hxs hi)⟩
    · ext i
      rw [mem_inter, mem_union]
      exact ⟨fun h => h.2.resolve_right (fun hc' => hn i hc' h.1),
        fun hi => ⟨hxs hi, Or.inl hi⟩⟩
    · ext i
      rw [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hx' => h.2 (hxs hx')),
        fun hi => ⟨Or.inr hi, hn i hi⟩⟩
  symm
  calc
    _ = ∑ p ∈ (s.powersetCard b) ×ˢ (sᶜ.powersetCard (m - b)), f p.1 := by
        simp only [sum_product, sum_const, card_powersetCard, card_compl, nsmul_eq_mul]
        rw [mul_sum]
    _ = _ := by
      refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun d _ => (s ∩ d, d \ s)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨x, c⟩ h
        obtain ⟨hx, hc⟩ := mem_product.mp h
        obtain ⟨hi, -, hd⟩ := separate x hx c hc
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
        · exact (card_union_of_disjoint hd).trans (by
            rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hc).2, Nat.add_sub_of_le hbm])
        · exact congrArg card hi |>.trans (mem_powersetCard.mp hx).2
      · intro d hd
        obtain ⟨h, hsd⟩ := mem_filter.mp hd
        refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, hsd⟩,
          mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2, ?_⟩⟩
        exact card_sdiff.trans (by rw [(mem_powersetCard.mp h).2, hsd])
      · rintro ⟨x, c⟩ h
        obtain ⟨hx, hc⟩ := mem_product.mp h
        exact Prod.ext (separate x hx c hc).1 (separate x hx c hc).2.1
      · intro d _
        ext i
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
      · rintro ⟨x, c⟩ h
        obtain ⟨hx, hc⟩ := mem_product.mp h
        exact congrArg f (separate x hx c hc).1.symm

-- A statistic whose design expectation vanishes for every response group
-- must also vanish on average at each *sampled* count, after summing over
-- all groups inside the sample. There is no conditional unbiasedness premise.
private lemma zero_by_response_count (hn : n ≤ Fintype.card U)
    (f : Finset U → Finset U → ℝ)
    (h : ∀ M, pmfExpect (simpleRandomSampling n hn) (fun s => f s (s ∩ M)) = 0)
    (b : ℕ) :
    pmfExpect (simpleRandomSampling n hn)
      (fun s => ∑ B ∈ s.powersetCard b, f s B) = 0 := by
  let D := simpleRandomSampling n hn
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have eq : pmfExpect D (fun s =>
        ∑ M ∈ (univ : Finset U).powersetCard b, f s (s ∩ M)) = 0 := by
      rw [pmfExpect_sum D _ (fun M s => f s (s ∩ M))]
      exact sum_eq_zero fun M _ => h M
    have eq' : pmfExpect D (fun s =>
        ∑ i ∈ range (b + 1), ((Fintype.card U - n).choose (b - i) : ℝ) *
          ∑ B ∈ s.powersetCard i, f s B) = 0 := by
      refine Eq.trans ?_ eq
      unfold pmfExpect
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : D s = 0
      · simp [hs]
      have hc : s.card = n := mem_support_simpleRandomSampling.mp hs
      simp only [sum_by_response_count s b (f s), hc]
    rw [pmfExpect_sum D _ (fun i s => ((Fintype.card U - n).choose (b - i) : ℝ) *
      ∑ B ∈ s.powersetCard i, f s B), sum_range_succ] at eq'
    have small : ∀ i ∈ range b, pmfExpect D (fun s =>
        ((Fintype.card U - n).choose (b - i) : ℝ) * ∑ B ∈ s.powersetCard i, f s B) = 0 := by
      intro i hi
      rw [pmfExpect_smul, show pmfExpect D (fun s => ∑ B ∈ s.powersetCard i, f s B) =
        0 from ih i (mem_range.mp hi), mul_zero]
    rw [sum_eq_zero small] at eq'
    simpa [D] using eq'
section Moments

/-- Conditional on the first sample, expanding the follow-up mean recovers
the mean of the entire first sample in expectation, even with no missing units. -/
theorem followUpMean_conditional
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (s M : Finset U) (y : U → ℝ) :
    pmfExpect (followUpDraw (s ∩ M) _ (hk.1 _))
      (fun t => followUpMean y (s, s ∩ M, t)) = sampleMean y s := by
  let B := s ∩ M
  have hb : B ⊆ s := inter_subset_left
  change pmfExpect (followUpDraw B _ (hk.1 _)) (fun t =>
    (s.card : ℝ)⁻¹ * ((∑ i ∈ s \ B, y i) + (B.card : ℝ) * sampleMean y t)) = _
  rw [pmfExpect_smul, pmfExpect_add, pmfExpect_const, pmfExpect_smul]
  conv_rhs => unfold sampleMean
  by_cases h : B.card = 0
  · simp [card_eq_zero.mp h]
  have h0 : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  rw [followUpDraw_mean B _ _ (hk.2 _ h), sampleMean, ← mul_assoc, mul_inv_cancel₀ h0,
    one_mul, sum_sdiff hb]

/-- Conditional sampling variance contributed by the follow-up. The group
with no initial nonrespondents contributes zero. -/
theorem followUpMean_conditional_variance
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (s M : Finset U) (y : U → ℝ) :
    pmfVar (followUpDraw (s ∩ M) _ (hk.1 _))
      (fun t => followUpMean y (s, s ∩ M, t)) =
        followUpFactor s.card (s ∩ M).card (k (s ∩ M).card) *
          withinVariance y (s ∩ M) := by
  let B := s ∩ M
  have he : (fun t => followUpMean y (s, s ∩ M, t)) =
      fun t => ((B.card : ℝ) / s.card) * sampleMean y t +
        (s.card : ℝ)⁻¹ * ∑ i ∈ s \ B, y i := by
    funext t
    simp only [followUpMean, B]
    ring
  rw [he, pmfVar_add_const, pmfVar_smul]
  change ((B.card : ℝ) / s.card) ^ 2 * pmfVar (followUpDraw B _ (hk.1 _)) (sampleMean y) =
    followUpFactor s.card B.card (k B.card) * withinVariance y B
  by_cases h : B.card = 0
  · simp [followUpFactor, h]
  have hr : (k B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk.2 _ h)
  have h0 : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have v : (1 - (k B.card : ℝ) / B.card) * withinVariance y B / (k B.card : ℝ) =
      ((k B.card : ℝ)⁻¹ - (B.card : ℝ)⁻¹) * withinVariance y B := by
    field_simp
  rw [followUpDraw_var B _ _ (hk.2 _ h), v, followUpFactor, mul_assoc]

/-- The two-phase mean is design-unbiased for every fixed response vector
and every fixed group of initial nonrespondents. -/
theorem followUpMean_unbiased
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: The first sample is nonempty.
    (hn0 : n ≠ 0)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (M : Finset U) (y : U → ℝ) :
    pmfExpect (followUpDesign n hn k hk M) (followUpMean y) =
        populationMean y := by
  rw [expect_followUp]
  simp only [followUpMean_conditional k hk, srs_sampleMean_unbiased n hn hn0]

/-- The first-phase variance plus the average conditional variance of
subsampling the initial nonrespondents. -/
theorem followUpMean_variance
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: The first sample is nonempty.
    (hn0 : n ≠ 0)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (M : Finset U) (y : U → ℝ) :
    pmfVar (followUpDesign n hn k hk M) (followUpMean y) =
      (1 - (n : ℝ) / Fintype.card U) *
        populationVariance y / n +
        pmfExpect (simpleRandomSampling n hn) (fun s =>
        followUpFactor n (s ∩ M).card (k (s ∩ M).card) *
          withinVariance y (s ∩ M)) := by
  have he : ∀ s ∈ (simpleRandomSampling n hn).support,
      pmfExpect (followUpDraw (s ∩ M) _ (hk.1 _))
        (fun t => followUpMean y (s, s ∩ M, t) ^ 2) = sampleMean y s ^ 2 +
          followUpFactor n (s ∩ M).card (k (s ∩ M).card) * withinVariance y (s ∩ M) := by
    intro s hs
    have e := followUpMean_conditional_variance k hk s M y
    rw [pmfVar_eq_expect_sq_sub_sq, followUpMean_conditional k hk,
      mem_support_simpleRandomSampling.mp hs] at e
    exact (eq_add_of_sub_eq e).trans (add_comm _ _)
  rw [pmfVar_eq_expect_sq_sub_sq, followUpMean_unbiased n hn hn0, expect_followUp,
    expect_on_support _ he, pmfExpect_add,
    ← srs_sampleMean_variance n hn hn0, pmfVar_eq_expect_sq_sub_sq,
    srs_sampleMean_unbiased n hn hn0]
  ring

private lemma factor_small {k : ℕ → ℕ} (hk : ValidFollowUp k)
    (n b : ℕ) (hb : b ≤ 1) : followUpFactor n b (k b) = 0 := by
  have h : k b = b := by
    have h1 := hk.1 b
    have h2 := hk.2 b
    omega
  simp [followUpFactor, h]

private lemma reduce_by_count (hn : n ≤ Fintype.card U) (M : Finset U) (y : U → ℝ)
    (a : ℕ → ℝ) (ha : ∀ b, b ≤ 1 → a b = 0) :
    pmfExpect (simpleRandomSampling n hn)
      (fun s => a (s ∩ M).card * withinVariance y (s ∩ M)) =
    withinVariance y M * pmfExpect (simpleRandomSampling n hn)
      (fun s => a (s ∩ M).card) := by
  have centered (b : ℕ) :
      ∑ B ∈ M.powersetCard b, a B.card *
        (withinVariance y B - withinVariance y M) = 0 := by
    by_cases hm : b ≤ M.card
    · have he : ∀ B ∈ M.powersetCard b, a B.card =
          a b := by
        intro B hB
        rw [(mem_powersetCard.mp hB).2]
      calc
        _ = a b *
            ∑ B ∈ M.powersetCard b, (withinVariance y B - withinVariance y M) := by
              rw [mul_sum]
              exact sum_congr rfl fun B hB => congrArg (· * _) (he B hB)
        _ = 0 := by
          by_cases hb : b ≤ 1
          · rw [ha b hb, zero_mul]
          have hz : pmfExpect (followUpDraw M b hm)
              (fun B => withinVariance y B - withinVariance y M) = 0 := by
            rw [pmfExpect_sub, pmfExpect_const, followUpDraw_within M b hm (by omega), sub_self]
          have hne : ((M.powersetCard b).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (card_pos.mpr (powersetCard_nonempty.mpr hm)).ne'
          rw [followUpDraw, pmfExpect_uniformOfFinset] at hz
          rw [(mul_eq_zero.mp hz).resolve_left (inv_ne_zero hne), mul_zero]
    · rw [powersetCard_eq_empty.mpr (lt_of_not_ge hm), sum_empty]
  let f : Finset U → ℝ := fun B =>
    a B.card * (withinVariance y B - withinVariance y M)
  have hz : pmfExpect (simpleRandomSampling n hn) (fun s => f (M ∩ s)) = 0 := by
    rw [simpleRandomSampling, pmfExpect_uniformOfFinset, sum_by_response_count M n f]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun b _ => ?_)
    exact mul_eq_zero_of_right _ (centered b)
  apply sub_eq_zero.mp
  rw [← pmfExpect_smul, ← pmfExpect_sub]
  refine Eq.trans (expect_on_support _ ?_) hz
  intro s _
  dsimp [f]
  rw [inter_comm s M]
  ring

/-- The follow-up increment depends only on the variance in the population
group of nonrespondents and the distribution of its sampled size. -/
theorem followUpMean_variance_by_count
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: The first sample is nonempty.
    (hn0 : n ≠ 0)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (M : Finset U) (y : U → ℝ) :
    pmfVar (followUpDesign n hn k hk M) (followUpMean y) =
      (1 - (n : ℝ) / Fintype.card U) *
        populationVariance y / n +
      withinVariance y M *
        pmfExpect (simpleRandomSampling n hn) (fun s =>
          followUpFactor n (s ∩ M).card (k (s ∩ M).card)) := by
  rw [followUpMean_variance n hn hn0]
  exact congrArg (_ + ·) (reduce_by_count hn M y _ (factor_small hk n))

private lemma sampled_group_size (hn : n ≤ Fintype.card U) (hn0 : n ≠ 0)
    (M : Finset U) :
    pmfExpect (simpleRandomSampling n hn) (fun s => ((s ∩ M).card : ℝ)) =
      (n : ℝ) * (M.card / (Fintype.card U : ℝ)) := by
  let y : U → ℝ := fun i => if i ∈ M then 1 else 0
  have he : populationMean y = (M.card / (Fintype.card U : ℝ)) := by
    simp [populationMean, y, sum_ite_mem, div_eq_inv_mul]
  rw [← he, ← srs_sampleMean_unbiased n hn hn0, ← pmfExpect_smul]
  refine expect_on_support _ fun s hs => ?_
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [sampleMean, mem_support_simpleRandomSampling.mp hs, ← mul_assoc, mul_inv_cancel₀ h]
  simp [y, sum_ite_mem]

private lemma factor_slack {k : ℕ → ℕ} (hk : ValidFollowUp k)
    (n b : ℕ) (h : ℝ) :
    followUpFactor n b (k b) =
      (h - 1) / (n : ℝ) ^ 2 * b - ((n : ℝ) ^ 2)⁻¹ * (b * (h - b / (k b : ℝ))) := by
  by_cases hb : b = 0
  · simp [followUpFactor, hb]
  by_cases hn : n = 0
  · simp [followUpFactor, hn]
  have hm : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hr : (k b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk.2 _ hb)
  have hs : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold followUpFactor
  field_simp
  ring

/-- Exact discrepancy from the formula with a fixed inverse follow-up rate
`h`. A zero remainder recovers proportional follow-up. -/
theorem followUpMean_rounding
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: The first sample is nonempty.
    (hn0 : n ≠ 0)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (M : Finset U) (y : U → ℝ) (h : ℝ) :
    pmfVar (followUpDesign n hn k hk M) (followUpMean y) =
      (1 - (n : ℝ) / Fintype.card U) *
        populationVariance y / n +
      withinVariance y M *
        ((h - 1) * M.card / ((Fintype.card U : ℝ) * n) -
          pmfExpect (simpleRandomSampling n hn) (fun s =>
            ((s ∩ M).card : ℝ) *
              (h - (s ∩ M).card / (k (s ∩ M).card : ℝ))) /
            (n : ℝ) ^ 2) := by
  rw [followUpMean_variance_by_count n hn hn0]
  simp_rw [factor_slack hk n _ h]
  rw [pmfExpect_sub, pmfExpect_smul, pmfExpect_smul, sampled_group_size hn hn0 M]
  have hs : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hN : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- If every positive group in the sample is followed up at a rate of at
least one in `h`, the proportional expression bounds the variance from above. -/
theorem followUpMean_variance_le
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: The first sample is nonempty.
    (hn0 : n ≠ 0)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (M : Finset U) (y : U → ℝ) (h : ℝ)
    -- USER-INPUT: The follow-up rate is at least one in h.
    (hr : ∀ b : ℕ, b ≠ 0 → b ≤ n → (b : ℝ) ≤ h * k b) :
    pmfVar (followUpDesign n hn k hk M) (followUpMean y) ≤
      (1 - (n : ℝ) / Fintype.card U) *
        populationVariance y / n +
      withinVariance y M *
        ((h - 1) * M.card / ((Fintype.card U : ℝ) * n)) := by
  rw [followUpMean_rounding n hn hn0 k hk M y h]
  have hv : 0 ≤ withinVariance y M :=
    (variance_on_group _ y) ▸ populationVariance_nonneg (fun i : M => y i)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ ?_) hv)
  refine div_nonneg ?_ (sq_nonneg _)
  rw [simpleRandomSampling, pmfExpect_uniformOfFinset]
  refine mul_nonneg (by positivity) (sum_nonneg fun s hs => ?_)
  have he : (s ∩ M).card ≤ n := (card_le_card inter_subset_left).trans
    (mem_powersetCard.mp hs).2.le
  by_cases hb : (s ∩ M).card = 0
  · simp [hb]
  have hp : (0 : ℝ) < k (s ∩ M).card := by exact_mod_cast Nat.pos_of_ne_zero (hk.2 _ hb)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (hr _ hb he)))

end Moments

section Estimation

omit [Fintype U] [DecidableEq U] in
private lemma mean_agrees {y z : U → ℝ} {s : Finset U} (h : ∀ i ∈ s, y i = z i) :
    sampleMean y s = sampleMean z s := by
  unfold sampleMean
  rw [sum_congr rfl h]

omit [Fintype U] in
private lemma followUpMean_agrees {y z : U → ℝ} {w : FollowUpSample U}
    (h : ∀ i ∈ followUpUnits w, y i = z i) : followUpMean y w = followUpMean z w := by
  have hr : ∀ i ∈ w.1 \ w.2.1, y i = z i := fun i hi => h i (mem_union_left _ hi)
  have ht : ∀ i ∈ w.2.2, y i = z i := fun i hi => h i (mem_union_right _ hi)
  unfold followUpMean
  rw [sum_congr rfl hr, mean_agrees ht]

omit [Fintype U] [DecidableEq U] in
private lemma within_agrees {y z : U → ℝ} {B : Finset U} (h : ∀ i ∈ B, y i = z i) :
    withinVariance y B = withinVariance z B := by
  unfold withinVariance
  rw [mean_agrees h]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i hi]

/-- Both statistics are unchanged when all unobserved responses are replaced
by zeros. The record itself contains no initial types outside the sample. -/
theorem followUp_observed
    (y : U → ℝ) (w : FollowUpSample U) :
    followUpMean (followUpData y w) w = followUpMean y w ∧
      followUpVarianceEstimate (followUpData y w) w =
        followUpVarianceEstimate y w := by
  have h : ∀ i ∈ followUpUnits w, followUpData y w i = y i :=
    fun _ hi => ite_eq_left hi
  have h2 : ∀ i ∈ followUpUnits w, followUpData y w i ^ 2 = y i ^ 2 :=
    fun i hi => by rw [h i hi]
  have ht : ∀ i ∈ w.2.2, followUpData y w i = y i := fun i hi => h i (mem_union_right _ hi)
  refine ⟨followUpMean_agrees h, ?_⟩
  unfold followUpVarianceEstimate
  rw [followUpMean_agrees h, within_agrees ht,
    followUpMean_agrees (y := fun i => followUpData y w i ^ 2) (z := fun i => y i ^ 2) h2]

private lemma factor_nonneg (n b r : ℕ) (hr : r ≤ b) (hp : b ≠ 0 → r ≠ 0) :
    0 ≤ followUpFactor n b r := by
  by_cases hb : b = 0
  · simp [followUpFactor, hb]
  have h0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (hp hb)
  have h := one_div_le_one_div_of_le h0 (show (r : ℝ) ≤ b by exact_mod_cast hr)
  rw [one_div, one_div] at h
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)

omit [Fintype U] in
private lemma followUpMean_const {w : FollowUpSample U} (hs : w.1.card ≠ 0)
    (hb : w.2.1 ⊆ w.1) (ht : w.2.1.card ≠ 0 → w.2.2.card ≠ 0) (c : ℝ) :
    followUpMean (fun _ => c) w = c := by
  have hs' : (w.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have he : (w.2.1.card : ℝ) * sampleMean (fun _ => c) w.2.2 = (w.2.1.card : ℝ) * c := by
    by_cases h : w.2.1.card = 0
    · simp [h]
    have hp : (w.2.2.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ht h)
    rw [sampleMean, sum_const, nsmul_eq_mul, ← mul_assoc _ (w.2.2.card : ℝ) _,
      inv_mul_cancel₀ hp, one_mul]
  rw [followUpMean, he, sum_const, nsmul_eq_mul, ← add_mul, ← Nat.cast_add,
    card_sdiff_add_card_eq_card hb, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]

omit [Fintype U] in
private lemma weighted_gap_nonneg {w : FollowUpSample U} (hs : w.1.card ≠ 0)
    (hb : w.2.1 ⊆ w.1) (ht : w.2.1.card ≠ 0 → w.2.2.card ≠ 0) (y : U → ℝ) :
    0 ≤ followUpMean (fun i => y i ^ 2) w - followUpMean y w ^ 2 := by
  let a := followUpMean y w
  have he : followUpMean (fun i => (y i - a) ^ 2) w =
      followUpMean (fun i => y i ^ 2) w - 2 * a * followUpMean y w +
        followUpMean (fun _ => a ^ 2) w := by
    have expand : ∀ x : ℝ, (x - a) ^ 2 = x ^ 2 - (2 * a) * x + a ^ 2 := by
      intro x
      ring
    simp only [followUpMean, sampleMean, expand, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    ring
  rw [followUpMean_const hs hb ht] at he
  have hp : 0 ≤ followUpMean (fun i => (y i - a) ^ 2) w := by
    unfold followUpMean sampleMean
    positivity
  rw [he] at hp
  change 0 ≤ followUpMean (fun i => y i ^ 2) w - 2 * a * a + a ^ 2 at hp
  change 0 ≤ followUpMean (fun i => y i ^ 2) w - a ^ 2
  linarith

/-- The estimate is nonnegative on every possible record. This sign property
alone does not require two follow-ups for a group of at least two. -/
theorem followUpVarianceEstimate_nonneg
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: At least two units are sampled.
    (hn2 : 2 ≤ n)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (M : Finset U) (y : U → ℝ) (w : FollowUpSample U)
    -- USER-INPUT: The design can produce this record.
    (hw : w ∈ (followUpDesign n hn k hk M).support) :
    0 ≤ followUpVarianceEstimate y w := by
  obtain ⟨hs, hb, -, ht⟩ := mem_followUp hw
  have h1 : (1 : ℝ) < w.1.card := by exact_mod_cast (show 1 < w.1.card by omega)
  have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast (show 0 < Fintype.card U by omega)
  have h2 : 0 ≤ 1 - (w.1.card : ℝ) / Fintype.card U :=
    sub_nonneg.mpr ((div_le_one hN).mpr (by exact_mod_cast hs.le.trans hn))
  have hsub : w.2.1 ⊆ w.1 := by
    rw [hb]
    exact inter_subset_left
  have hgap := weighted_gap_nonneg (w := w) (by omega) hsub
    (fun h => ht.symm ▸ hk.2 _ h) y
  have hf := factor_nonneg w.1.card w.2.1.card w.2.2.card (ht.le.trans (hk.1 _))
    (fun h => ht.symm ▸ hk.2 _ h)
  have hv : 0 ≤ withinVariance y w.2.2 :=
    (variance_on_group _ y) ▸ populationVariance_nonneg (fun i : w.2.2 => y i)
  exact add_nonneg (mul_nonneg (div_nonneg h2 (sub_nonneg.mpr h1.le))
    (add_nonneg hgap (mul_nonneg hf hv))) (mul_nonneg hf hv)

/-- Follow-up variance contribution computed from the units reached. -/
private noncomputable def observedIncrement (y : U → ℝ) (w : FollowUpSample U) : ℝ :=
  followUpFactor w.1.card w.2.1.card w.2.2.card * withinVariance y w.2.2

private lemma expect_increment (hn : n ≤ Fintype.card U)
    {k : ℕ → ℕ} (hk : ValidFollowUp k) (M : Finset U) (y : U → ℝ) :
    pmfExpect (followUpDesign n hn k hk M) (observedIncrement y) =
      pmfExpect (simpleRandomSampling n hn) (fun s =>
        followUpFactor n (s ∩ M).card (k (s ∩ M).card) * withinVariance y (s ∩ M)) -
      withinVariance y M * pmfExpect (simpleRandomSampling n hn) (fun s =>
        if k (s ∩ M).card = 1 then followUpFactor n (s ∩ M).card 1 else 0) := by
  let loss := fun b => if k b = 1 then followUpFactor n b 1 else 0
  have hl : ∀ b, b ≤ 1 → loss b = 0 := by
    intro b hb
    dsimp only [loss]
    split
    next h => rw [← h, factor_small hk n b hb]
    next => rfl
  rw [expect_followUp, ← reduce_by_count hn M y loss hl, ← pmfExpect_sub]
  refine expect_on_support _ fun s hs => ?_
  have he := mem_support_simpleRandomSampling.mp hs
  let B := s ∩ M
  let D := followUpDraw B _ (hk.1 _)
  have ht : pmfExpect D (fun t => observedIncrement y (s, B, t)) =
      pmfExpect D (fun t => followUpFactor n B.card (k B.card) * withinVariance y t) := by
    refine expect_on_support D fun t h => ?_
    simp only [observedIncrement, he, (mem_followUpDraw.mp h).2]
  change pmfExpect D (fun t => observedIncrement y (s, B, t)) =
    followUpFactor n B.card (k B.card) * withinVariance y B - loss B.card * withinVariance y B
  rw [ht, pmfExpect_smul]
  by_cases h : k B.card = 1
  · have hz : pmfExpect D (withinVariance y) = 0 := by
      refine Eq.trans (expect_on_support _ ?_) (pmfExpect_const _ 0)
      intro t ht'
      simp [withinVariance, (mem_followUpDraw.mp ht').2, h]
    simp [hz, loss, h]
  have he' : loss B.card = 0 := ite_eq_right h
  rw [he', zero_mul, sub_zero]
  by_cases hb : B.card = 0
  · simp [factor_small hk n _ (by omega : B.card ≤ 1)]
  have hr : 2 ≤ k B.card := by
    have h0 := hk.2 _ hb
    omega
  rw [show pmfExpect D (withinVariance y) = _ from followUpDraw_within B _ _ hr y]

/-- Exact amount missed by the variance estimate with a zero contribution
from singleton follow-ups. Only groups followed up with one unit can matter. -/
theorem followUpVarianceEstimate_shortfall
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: At least two units are sampled.
    (hn2 : 2 ≤ n)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    (M : Finset U) (y : U → ℝ) :
    pmfVar (followUpDesign n hn k hk M) (followUpMean y) -
      pmfExpect (followUpDesign n hn k hk M)
        (followUpVarianceEstimate y) =
    (1 + (1 - (n : ℝ) / Fintype.card U) / (n - 1 : ℝ)) *
      (withinVariance y M *
        pmfExpect (simpleRandomSampling n hn) (fun s =>
          if k (s ∩ M).card = 1 then
            followUpFactor n (s ∩ M).card 1 else 0)) := by
  let D := followUpDesign n hn k hk M
  have hn0 : n ≠ 0 := by omega
  have eq : pmfExpect D (followUpVarianceEstimate y) = pmfExpect D (fun w =>
      (1 - (n : ℝ) / Fintype.card U) / (n - 1 : ℝ) *
      (followUpMean (fun i => y i ^ 2) w - followUpMean y w ^ 2 + observedIncrement y w) +
        observedIncrement y w) := by
    refine expect_on_support _ fun w hw => ?_
    simp only [followUpVarianceEstimate, observedIncrement, (mem_followUp hw).1]
  have hv := pmfVar_eq_expect_sq_sub_sq D (followUpMean y)
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn2)
  have hn' : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn'' : (n : ℝ) ≠ 0 := by linarith
  have hN : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq, pmfExpect_add, pmfExpect_smul, pmfExpect_add, pmfExpect_sub,
    eq_add_of_sub_eq hv.symm]
  dsimp only [D]
  rw [followUpMean_unbiased n hn hn0, followUpMean_unbiased n hn hn0,
    followUpMean_variance n hn hn0, expect_increment hn hk]
  have hg := population_gap (hn2.trans hn) y
  rw [sub_eq_iff_eq_add.mp hg]
  field_simp
  ring

/-- A nonempty group of size one is followed up in full. If at least two
units are followed up in every larger group that can occur, the variance
estimate is unbiased for the full two-phase design variance. -/
theorem followUpVarianceEstimate_unbiased
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: At least two units are sampled.
    (hn2 : 2 ≤ n)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k)
    -- USER-INPUT: Trace ≥ 2 when ≥ 2 are missing.
    (h2 : ∀ b, 2 ≤ b → b ≤ n → 2 ≤ k b)
    (M : Finset U) (y : U → ℝ) :
    pmfExpect (followUpDesign n hn k hk M)
        (followUpVarianceEstimate y) =
      pmfVar (followUpDesign n hn k hk M) (followUpMean y) := by
  have hz : pmfExpect (simpleRandomSampling n hn) (fun s =>
      if k (s ∩ M).card = 1 then followUpFactor n (s ∩ M).card 1 else 0) = 0 := by
    refine Eq.trans (expect_on_support _ ?_) (pmfExpect_const _ 0)
    intro s hs
    have hb : (s ∩ M).card ≤ n :=
      (card_le_card inter_subset_left).trans (mem_support_simpleRandomSampling.mp hs).le
    split
    next h =>
      have hsmall : (s ∩ M).card ≤ 1 := by
        have hlarge := h2 (s ∩ M).card
        omega
      rw [← h, factor_small hk n _ hsmall]
    next => rfl
  have he := followUpVarianceEstimate_shortfall n hn hn2 k hk M y
  rw [hz, mul_zero, mul_zero] at he
  exact (sub_eq_zero.mp he).symm

end Estimation

section Necessity

-- A rule that estimates the variance would give an estimate of the
-- squared population mean. Take the mixed difference in units i and j.
/-- Response equal to one at the chosen label and zero elsewhere. -/
private noncomputable def unitResponse (i a : U) : ℝ :=
  if a = i then 1 else 0

/-- Alternating difference over four populations after masking unseen responses. -/
private noncomputable def mixedResponse
    (g : FollowUpSample U → (U → ℝ) → ℝ) (i j : U) (w : FollowUpSample U) : ℝ :=
  g w (followUpData (unitResponse i + unitResponse j) w) -
    g w (followUpData (unitResponse i) w) -
    g w (followUpData (unitResponse j) w) + g w (followUpData 0 w)

omit [Fintype U] in
private lemma unseen_unit (w : FollowUpSample U) (i : U) (hi : i ∉ followUpUnits w)
    (y : U → ℝ) :
    followUpData (unitResponse i + y) w = followUpData y w := by
  funext a
  by_cases ha : a ∈ followUpUnits w
  · have hne : a ≠ i := fun h => hi (h ▸ ha)
    simp [followUpData, ha, unitResponse, hne]
  · simp [followUpData, ha]

omit [Fintype U] in
private lemma mixed_vanish (g : FollowUpSample U → (U → ℝ) → ℝ)
    (i j : U) (w : FollowUpSample U) (h : ¬ (i ∈ followUpUnits w ∧ j ∈ followUpUnits w)) :
    mixedResponse g i j w = 0 := by
  unfold mixedResponse
  by_cases hi : i ∈ followUpUnits w
  · have hj : j ∉ followUpUnits w := fun hj => h ⟨hi, hj⟩
    rw [add_comm (unitResponse i) (unitResponse j), unseen_unit w j hj,
      show followUpData (unitResponse j) w = followUpData 0 w by
        simpa using unseen_unit w j hj 0]
    ring
  · rw [unseen_unit w i hi, show followUpData (unitResponse i) w =
      followUpData 0 w by simpa using unseen_unit w i hi 0]
    ring

private lemma expect_mixed (D : PMF (FollowUpSample U))
    (g : FollowUpSample U → (U → ℝ) → ℝ)
    (hg : ∀ y, pmfExpect D (fun w => g w (followUpData y w)) = populationMean y ^ 2)
    (i j : U) :
    pmfExpect D (mixedResponse g i j) = 2 * ((Fintype.card U : ℝ)⁻¹) ^ 2 := by
  have he : ∀ a : U, populationMean (unitResponse a) = (Fintype.card U : ℝ)⁻¹ := by
    intro a
    simp [populationMean, unitResponse]
  have hz : populationMean (0 : U → ℝ) = 0 := by simp [populationMean]
  have ha : populationMean (unitResponse i + unitResponse j) =
      populationMean (unitResponse i) + populationMean (unitResponse j) :=
    populationMean_add _ _
  unfold mixedResponse
  rw [pmfExpect_add, pmfExpect_sub, pmfExpect_sub, hg, hg, hg, hg, ha, he, he, hz]
  ring

/-- Indicator of joint membership of the two labels in the set. -/
private noncomputable def pairSeen (i j : U) (s : Finset U) : ℝ :=
  inclusionIndicator i s * inclusionIndicator j s

omit [Fintype U] in
private lemma pair_seen_inter (i j : U) (s M : Finset U) :
    pairSeen i j (s ∩ M) = pairSeen i j M * pairSeen i j s := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [pairSeen, inclusionIndicator, hi, hj]

private lemma pair_seen_expect (hn : n ≤ Fintype.card U) (i j : U) (M : Finset U) :
    pmfExpect (simpleRandomSampling n hn) (fun s => pairSeen i j (s ∩ M)) =
      pairSeen i j M * pairInclusionProb (simpleRandomSampling n hn) i j := by
  simp only [pair_seen_inter, pmfExpect_smul]
  rfl

-- When the two units are in the population's nonresponse group, the mixed
-- difference already vanishes unless both are sampled. We can therefore
-- replace the unobservable population membership test by a sample test.
private lemma pair_seen_mixed (hn : n ≤ Fintype.card U)
    {k : ℕ → ℕ} (hk : ValidFollowUp k) (g : FollowUpSample U → (U → ℝ) → ℝ)
    (i j : U) (M : Finset U) :
    pmfExpect (simpleRandomSampling n hn) (fun s => pairSeen i j (s ∩ M) *
      pmfExpect (followUpDraw (s ∩ M) _ (hk.1 _))
        (fun t => mixedResponse g i j (s, s ∩ M, t))) =
    pairSeen i j M * pmfExpect (followUpDesign n hn k hk M) (mixedResponse g i j) := by
  rw [expect_followUp, ← pmfExpect_smul]
  refine expect_on_support _ fun s _ => ?_
  by_cases hij : i ∈ s ∧ j ∈ s
  · simp [pairSeen, inclusionIndicator, hij.1, hij.2]
  have hzero : pmfExpect (followUpDraw (s ∩ M) _ (hk.1 _))
      (fun t => mixedResponse g i j (s, s ∩ M, t)) = 0 := by
    refine Eq.trans (expect_on_support _ ?_) (pmfExpect_const _ 0)
    intro t ht
    have sub : followUpUnits (s, s ∩ M, t) ⊆ s :=
      union_subset sdiff_subset ((mem_followUpDraw.mp ht).1.trans inter_subset_left)
    exact mixed_vanish g i j _ fun h => hij ⟨sub h.1, sub h.2⟩
  rw [hzero, mul_zero, mul_zero]

omit [Fintype U] in
private lemma pair_seen_value (i j : U) (B : Finset U) :
    pairSeen i j B = if i ∈ B ∧ j ∈ B then 1 else 0 := by
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [pairSeen, inclusionIndicator, hi, hj]

private lemma mixed_single_trace {k : ℕ → ℕ} (hk : ValidFollowUp k)
    (g : FollowUpSample U → (U → ℝ) → ℝ) {i j : U} (hij : i ≠ j)
    (s B : Finset U) (hb : k B.card < 2) :
    pairSeen i j B * pmfExpect (followUpDraw B _ (hk.1 _))
      (fun t => mixedResponse g i j (s, B, t)) = 0 := by
  by_cases h : i ∈ B ∧ j ∈ B
  · refine mul_eq_zero_of_right _ ?_
    refine Eq.trans (expect_on_support _ ?_) (pmfExpect_const _ 0)
    intro t ht
    apply mixed_vanish
    intro hv
    have hs : {i, j} ⊆ t := by
      have hi : i ∈ t := (mem_union.mp hv.1).resolve_left fun hi => (mem_sdiff.mp hi).2 h.1
      have hj : j ∈ t := (mem_union.mp hv.2).resolve_left fun hj => (mem_sdiff.mp hj).2 h.2
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hi
      · exact mem_singleton.mp ha ▸ hj
    have hc := card_le_card hs
    rw [(mem_followUpDraw.mp ht).2] at hc
    exact hb.not_ge (by simpa [hij] using hc)
  · rw [pair_seen_value, ite_eq_right h, zero_mul]

-- The transfer by sampled count rules out even a missed *intermediate*
-- group size. For a single fixed M, other sizes could expose the pair.
private lemma two_required (hn : n ≤ Fintype.card U) (hn2 : 2 ≤ n)
    {k : ℕ → ℕ} (hk : ValidFollowUp k) (g : FollowUpSample U → (U → ℝ) → ℝ)
    (hg : ∀ M y, pmfExpect (followUpDesign n hn k hk M)
      (fun w => g w (followUpData y w)) = populationMean y ^ 2)
    (b : ℕ) (hb : 2 ≤ b) (hbn : b ≤ n) : 2 ≤ k b := by
  have hN := hn2.trans hn
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp hN
  obtain ⟨i, j, hij⟩ := exists_pair_ne U
  let c := 2 * ((Fintype.card U : ℝ)⁻¹) ^ 2
  let p := pairInclusionProb (simpleRandomSampling n hn) i j
  let f : Finset U → Finset U → ℝ := fun s B =>
    c * pairSeen i j B - p * (pairSeen i j B *
      pmfExpect (followUpDraw B _ (hk.1 _)) (fun t => mixedResponse g i j (s, B, t)))
  have h0 : ∀ M, pmfExpect (simpleRandomSampling n hn) (fun s => f s (s ∩ M)) = 0 := by
    intro M
    dsimp only [f]
    rw [pmfExpect_sub, pmfExpect_smul, pmfExpect_smul, pair_seen_expect,
      pair_seen_mixed hn hk g, expect_mixed _ g (hg M)]
    dsimp only [c, p]
    ring
  have hz := zero_by_response_count hn f h0 b
  by_contra! hbad
  have hc : 0 < c := by
    have hpos : 0 < Fintype.card U := by omega
    unfold c
    positivity
  have he : ∀ s : Finset U, ∀ B ∈ s.powersetCard b, f s B =
      c * (if i ∈ B ∧ j ∈ B then 1 else 0) := by
    intro s B hB
    have hlt : k B.card < 2 := by
      rw [(mem_powersetCard.mp hB).2]
      exact hbad
    dsimp only [f]
    rw [mixed_single_trace hk g hij s B hlt, mul_zero, sub_zero, pair_seen_value]
  have hp : ∀ s : Finset U, ∀ B ∈ s.powersetCard b, 0 ≤ f s B := by
    intro s B hB
    rw [he s B hB]
    split <;> simp [hc.le]
  have hpair : ({i, j} : Finset U).card = 2 := by simp [hij]
  obtain ⟨s, hs, hsu, hs'⟩ := exists_subsuperset_card_eq (subset_univ {i, j})
    (hpair.le.trans hn2) (by simpa using hn)
  obtain ⟨B, hB, hBs, hB'⟩ := exists_subsuperset_card_eq hs (hpair.le.trans hb)
    (hbn.trans hs'.ge)
  have hm : B ∈ s.powersetCard b := mem_powersetCard.mpr ⟨hBs, hB'⟩
  have hboth : i ∈ B ∧ j ∈ B := ⟨hB (by simp), hB (by simp)⟩
  rw [simpleRandomSampling, pmfExpect_uniformOfFinset] at hz
  refine (ne_of_gt ?_) hz
  refine mul_pos (inv_pos.mpr ?_) (sum_pos' (fun a _ => sum_nonneg (hp a)) ?_)
  · exact_mod_cast card_pos.mpr (samplesOfCard_nonempty hn)
  · refine ⟨s, mem_powersetCard.mpr ⟨hsu, hs'⟩, sum_pos' (hp s) ⟨B, hm, ?_⟩⟩
    rwa [he s B hm, ite_eq_left hboth, mul_one]

/-- A single rule using only the sample labels, observed initial types and
observed responses estimates the variance without bias for *all* populations
and initial response groups exactly when at least two units are followed up
whenever at least two are missing. Necessity allows arbitrary signed rules. -/
theorem followUp_variance_estimable_iff
    (n : ℕ)
    -- USER-INPUT: The sample fits the population.
    (hn : n ≤ Fintype.card U)
    -- USER-INPUT: At least two units are sampled.
    (hn2 : 2 ≤ n)
    (k : ℕ → ℕ)
    -- USER-INPUT: Valid integer follow-up sizes.
    (hk : ValidFollowUp k) :
    (∃ g : FollowUpSample U → (U → ℝ) → ℝ, ∀ M y,
      pmfExpect (followUpDesign n hn k hk M) (fun w =>
        g w (followUpData y w)) =
        pmfVar (followUpDesign n hn k hk M) (followUpMean y)) ↔
    ∀ b, 2 ≤ b → b ≤ n → 2 ≤ k b := by
  constructor
  · rintro ⟨g, hg⟩
    apply two_required hn hn2 hk (fun w z => followUpMean z w ^ 2 - g w z)
    intro M y
    have he : (fun w => followUpMean (followUpData y w) w ^ 2) =
        fun w => followUpMean y w ^ 2 :=
      funext fun w => congrArg (· ^ 2) (followUp_observed y w).1
    rw [pmfExpect_sub, he, hg, pmfVar_eq_expect_sq_sub_sq,
      followUpMean_unbiased n hn (by omega)]
    ring
  · intro h2
    refine ⟨fun w z => followUpVarianceEstimate z w, fun M y => ?_⟩
    have he : (fun w => followUpVarianceEstimate (followUpData y w) w) =
        followUpVarianceEstimate y := funext fun w => (followUp_observed y w).2
    rw [he, followUpVarianceEstimate_unbiased n hn hn2 k hk h2]
end Necessity

end StatLean.ExperimentalDesign
