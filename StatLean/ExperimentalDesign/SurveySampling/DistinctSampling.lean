import StatLean.ExperimentalDesign.SurveySampling.SimpleRandomSampling
import StatLean.ExperimentalDesign.Stratified.ProductDesign

/-!
# Estimating a survey mean after removing repeated draws

A unit has one fixed real response. Observing the same label repeatedly does not
give new measurements. We compare averaging every draw with averaging each
observed **label** once. Different labels with equal values remain distinct.

We only assume that the sampling law is invariant under simultaneous relabeling
of the units. Draws may be dependent. Uniform sampling with replacement is a
special case. Averaging over relabelings gives both the exact gain and a way to
estimate the variance of the distinct-unit mean. The event of seeing just one
label needs special treatment, even when the number of draws is large.

See R. Singh and N. S. Mangat, *Elements of Survey Sampling* (1996), §3.4,
p. 48, (3.14)–(3.16), for simple random sampling with replacement. We derive
the general label-invariant identities, equality conditions and singleton
correction below.
-/

namespace StatLean.ExperimentalDesign

open Equiv

variable {U : Type*} {n : ℕ}

/-- The draw law is unchanged when the units are renamed, with draw order kept. -/
def LabelInvariant (D : PMF (Fin n → U)) : Prop :=
  ∀ (σ : Equiv.Perm U) (x : Fin n → U), D (σ ∘ x) = D x

/-- Mean giving equal weight to each draw, counting repeats with multiplicity. -/
noncomputable def drawMean (y : U → ℝ) (x : Fin n → U) : ℝ :=
  populationMean (y ∘ x)

variable [DecidableEq U]

/-- The set of different labels seen in an ordered sample. -/
def distinctUnits (x : Fin n → U) : Finset U := Finset.univ.image x

/-- Mean giving equal weight to each distinct unit sampled. -/
noncomputable def distinctMean (y : U → ℝ) (x : Fin n → U) : ℝ :=
  sampleMean y (distinctUnits x)

/-- Number of times a label occurs among the draws. -/
def drawCount (x : Fin n → U) (i : U) : ℕ :=
  (Finset.univ.filter fun t => x t = i).card

/-- Squared distance of the empirical frequencies from equal weights on the
observed labels. This depends only on the sample, not on the responses. -/
noncomputable def repeatImbalance (x : Fin n → U) : ℝ :=
  ∑ i ∈ distinctUnits x,
    ((drawCount x i : ℝ) / n - ((distinctUnits x).card : ℝ)⁻¹) ^ 2

/-- Variance among distinct sampled units, with zero assigned for a singleton. -/
noncomputable def distinctSampleVariance (y : U → ℝ) (x : Fin n → U) : ℝ :=
  (((distinctUnits x).card : ℝ) - 1)⁻¹ *
    ∑ i ∈ distinctUnits x, (y i - distinctMean y x) ^ 2

variable [Fintype U]

/-- Probability that a sample contains just one distinct unit. -/
noncomputable def singletonSampleProb (D : PMF (Fin n → U)) : ℝ :=
  pmfExpect D fun x => if (distinctUnits x).card = 1 then 1 else 0

/-- A statistic uses only sampled responses on every possible sequence. -/
def UsesDrawnResponses (D : PMF (Fin n → U)) (T : (U → ℝ) → (Fin n → U) → ℝ) : Prop :=
  ∀ x ∈ D.support, ∀ y z, (∀ t, y (x t) = z (x t)) → T y x = T z x

/-- A correction for the probability of seeing only one distinct unit.
The target is the unconditional design variance of `distinctMean`. The report on a given
sample can differ from both the squared error and the variance conditional on the number
of distinct labels. For two independent uniform draws from two units with responses 0
and 1, the singleton probability is 1/2. Seeing both gives zero error and a report of
1/4. A repeat gives squared error 1/4 and a zero report. Both quantities average 1/8. -/
noncomputable def correctedDistinctVariance (D : PMF (Fin n → U))
    (y : U → ℝ) (x : Fin n → U) : ℝ :=
  let q := singletonSampleProb D
  let r := (Fintype.card U : ℝ)⁻¹
  (((distinctUnits x).card : ℝ)⁻¹ - r + q * (1 - r) / (1 - q)) *
    distinctSampleVariance y x

section Relabel

/-- Average a statistic over uniform permutations of the population. -/
private noncomputable def labelAverage (f : Equiv.Perm U → ℝ) : ℝ :=
  pmfExpect (PMF.uniform (Equiv.Perm U)) f

private lemma avg_right (e : Equiv.Perm U) (f : Equiv.Perm U → ℝ) :
    labelAverage (fun σ => f (σ * e)) = labelAverage f := by
  unfold labelAverage
  rw [pmfExpect_uniformOfFintype, pmfExpect_uniformOfFintype,
    show (∑ σ, f (σ * e)) = ∑ σ, f σ from Equiv.sum_comp (Equiv.mulRight e) f]

private lemma symmetrize_draws (D : PMF (Fin n → U)) (hD : LabelInvariant D)
    (f : (Fin n → U) → ℝ) :
    pmfExpect D f = pmfExpect D (fun x => labelAverage (fun σ => f (σ ∘ x))) := by
  have e (σ : Equiv.Perm U) : pmfExpect D (fun x => f (σ ∘ x)) = pmfExpect D f := by
    unfold pmfExpect
    let b := Equiv.arrowCongr (Equiv.refl (Fin n)) σ
    exact (Finset.sum_congr rfl fun x _ => show (D x).toReal * f (σ ∘ x) =
      (D (b x)).toReal * f (b x) from by
        change _ = (D (σ ∘ x)).toReal * f (σ ∘ x)
        rw [hD σ x]).trans (Equiv.sum_comp b (fun x => (D x).toReal * f x))
  calc
    pmfExpect D f = labelAverage (fun _ : Equiv.Perm U => pmfExpect D f) :=
      (pmfExpect_const _ _).symm
    _ = labelAverage (fun σ => pmfExpect D (fun x => f (σ ∘ x))) := by simp only [e]
    _ = _ := by
      unfold labelAverage pmfExpect
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma avg_unit (y : U → ℝ) (i : U) :
    labelAverage (fun σ => y (σ i)) = populationMean y := by
  have he (j : U) : labelAverage (fun σ => y (σ j)) = labelAverage (fun σ => y (σ i)) := by
    simpa using avg_right (Equiv.swap i j) (fun σ => y (σ i))
  have hsum : labelAverage (fun σ => ∑ j, y (σ j)) = ∑ j, y j := by
    simp only [Equiv.sum_comp, labelAverage, pmfExpect_const]
  unfold labelAverage at he hsum ⊢
  rw [pmfExpect_sum] at hsum
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [populationMean, ← hsum, inv_mul_cancel_left₀]
  exact_mod_cast @Fintype.card_ne_zero U _ ⟨i⟩

private lemma avg_diag (hN : 2 ≤ Fintype.card U) (y : U → ℝ) (i : U) :
    labelAverage (fun σ => (y (σ i) - populationMean y) ^ 2) =
      (1 - (Fintype.card U : ℝ)⁻¹) * populationVariance y := by
  rw [avg_unit (fun j => (y j - populationMean y) ^ 2)]
  have hp : (1 : ℝ) < Fintype.card U := by exact_mod_cast hN
  unfold populationVariance
  rw [populationMean]
  have hd := sub_pos.mpr hp
  field_simp

private lemma avg_cross (hN : 2 ≤ Fintype.card U) (y : U → ℝ) (i j : U) :
    labelAverage (fun σ =>
      (y (σ i) - populationMean y) * (y (σ j) - populationMean y)) =
    ((if i = j then 1 else 0) - (Fintype.card U : ℝ)⁻¹) * populationVariance y := by
  let z := fun k => y k - populationMean y
  let g := fun k => labelAverage (fun σ : Equiv.Perm U => z (σ i) * z (σ k))
  have hdiag : g i = (1 - (Fintype.card U : ℝ)⁻¹) * populationVariance y := by
    simpa only [g, z, sq] using avg_diag hN y i
  by_cases hij : i = j
  · simpa only [hij, ite_true, g, z] using hdiag
  have hs (k : U) (hik : i ≠ k) : g k = g j := by
    simpa only [g, Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hij hik] using
        avg_right (Equiv.swap j k) (fun σ => z (σ i) * z (σ j))
  have hzero : ∑ k, g k = 0 := by
    let _ : Nonempty U := ⟨i⟩
    simp only [g, labelAverage]
    rw [← pmfExpect_sum]
    have hz (σ : Equiv.Perm U) : ∑ k, z (σ i) * z (σ k) = 0 := by
      rw [← Finset.mul_sum, Equiv.sum_comp σ z, sum_sub_populationMean y, mul_zero]
    simp only [hz, pmfExpect_const]
  have hg (k : U) : g k = (if i = k then g i - g j else 0) + g j := by
    split
    · subst k
      rw [sub_add_cancel]
    · rename_i h
      rw [zero_add, hs k h]
  have ht : g i - g j + Fintype.card U * g j = 0 := by
    calc
      _ = ∑ k : U, ((if i = k then g i - g j else 0) + g j) := by
        simp [Finset.sum_add_distrib]
      _ = 0 := (Finset.sum_congr rfl fun k _ => (hg k).symm).trans hzero
  rw [ite_eq_right hij, zero_sub]
  change g j = _
  rw [hdiag] at ht
  have hpos : (0 : ℝ) < Fintype.card U - (1 : ℝ) := by
    have e : (1 : ℝ) < Fintype.card U := by exact_mod_cast hN
    linarith
  apply mul_left_cancel₀ hpos.ne'
  have hp : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have hc := congrArg (fun t => t * populationVariance y) (mul_inv_cancel₀ hp)
  linarith only [ht, hc]

private lemma avg_sum (s : Finset U) (f : U → Equiv.Perm U → ℝ) :
    labelAverage (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, labelAverage (f i) :=
  pmfExpect_sum _ s f

private lemma avg_mul (c : ℝ) (f : Equiv.Perm U → ℝ) :
    labelAverage (fun σ => c * f σ) = c * labelAverage f :=
  pmfExpect_smul _ c f

private lemma avg_linear (s : Finset U) (a y : U → ℝ) :
    labelAverage (fun σ => ∑ i ∈ s, a i * y (σ i)) =
      (∑ i ∈ s, a i) * populationMean y := by
  rw [avg_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [avg_mul, avg_unit]

private lemma avg_product (hN : 2 ≤ Fintype.card U) (s : Finset U) (a b y : U → ℝ) :
    labelAverage (fun σ =>
      (∑ i ∈ s, a i * (y (σ i) - populationMean y)) *
      (∑ j ∈ s, b j * (y (σ j) - populationMean y))) =
    ((∑ i ∈ s, a i * b i) - (∑ i ∈ s, a i) * (∑ j ∈ s, b j) *
      (Fintype.card U : ℝ)⁻¹) * populationVariance y := by
  let r := (Fintype.card U : ℝ)⁻¹
  have term (i j : U) :
      labelAverage (fun σ =>
        a i * (y (σ i) - populationMean y) * (b j * (y (σ j) - populationMean y))) =
      a i * b j * ((if i = j then 1 else 0) - r) * populationVariance y := by
    conv_lhs =>
      enter [1, σ]
      rw [mul_mul_mul_comm]
    rw [avg_mul, avg_cross hN, ← mul_assoc]
  conv_lhs =>
    enter [1, σ]
    rw [Finset.sum_mul]
    enter [2, i]
    rw [Finset.mul_sum]
  rw [avg_sum, sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [avg_sum]
  simp only [term]
  rw [← Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, hi, ite_true, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma avg_weighted_sq (hN : 2 ≤ Fintype.card U) (s : Finset U) (a y : U → ℝ) :
    labelAverage (fun σ => (∑ i ∈ s, a i * (y (σ i) - populationMean y)) ^ 2) =
    ((∑ i ∈ s, a i ^ 2) - (∑ i ∈ s, a i) ^ 2 * (Fintype.card U : ℝ)⁻¹) *
      populationVariance y := by
  simpa only [sq] using avg_product hN s a a y

end Relabel

section Weights

omit [Fintype U]

/-- Relative frequency of a label in a sample, retaining repetitions. -/
private noncomputable def freq (x : Fin n → U) (i : U) : ℝ :=
  (drawCount x i : ℝ) / n

/-- The common weight on the different units that appear. -/
private noncomputable def equalMass (x : Fin n → U) : ℝ :=
  ((distinctUnits x).card : ℝ)⁻¹

private lemma label_seen (x : Fin n → U) (t : Fin n) : x t ∈ distinctUnits x :=
  Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

private lemma seen_pos (hn : 0 < n) (x : Fin n → U) : 0 < (distinctUnits x).card :=
  Finset.card_pos.mpr ⟨_, label_seen x ⟨0, hn⟩⟩

private lemma seen_relabel (x : Fin n → U) (σ : Equiv.Perm U) :
    distinctUnits (σ ∘ x) = (distinctUnits x).image σ := by
  rw [distinctUnits, distinctUnits, Finset.image_image]

private lemma seen_size (x : Fin n → U) (σ : Equiv.Perm U) :
    (distinctUnits (σ ∘ x)).card = (distinctUnits x).card :=
  (congrArg Finset.card (seen_relabel x σ)).trans (Finset.card_image_of_injective _ σ.injective)

private lemma by_label (x : Fin n → U) (f : U → ℝ) :
    ∑ i ∈ distinctUnits x, (drawCount x i : ℝ) * f i = ∑ t, f (x t) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := distinctUnits x) (g := x)
    (fun t _ => label_seen x t) (fun t => f (x t)))
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _t ∈ Finset.univ.filter (fun t => x t = i), f i := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = _ := Finset.sum_congr rfl fun t ht => congrArg f (Finset.mem_filter.mp ht).2.symm

private lemma freq_sum (hn : 0 < n) (x : Fin n → U) :
    ∑ i ∈ distinctUnits x, freq x i = 1 := by
  have h := by_label x (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [freq, ← Finset.sum_div, h, div_self (show (n : ℝ) ≠ 0 by positivity)]

private lemma equal_sum (hn : 0 < n) (x : Fin n → U) :
    ∑ _i ∈ distinctUnits x, equalMass x = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, equalMass, mul_inv_cancel₀]
  exact_mod_cast (seen_pos hn x).ne'

private lemma freq_form (x : Fin n → U) (y : U → ℝ) (σ : Equiv.Perm U) :
    drawMean y (σ ∘ x) = ∑ i ∈ distinctUnits x, freq x i * y (σ i) := by
  simp only [drawMean, populationMean, Function.comp_apply, Fintype.card_fin, freq,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [by_label x (fun i => y (σ i)), div_eq_inv_mul]

private lemma equal_form (x : Fin n → U) (y : U → ℝ) (σ : Equiv.Perm U) :
    distinctMean y (σ ∘ x) = ∑ i ∈ distinctUnits x, equalMass x * y (σ i) := by
  rw [distinctMean, sampleMean, seen_size, seen_relabel, Finset.sum_image σ.injective.injOn,
    ← Finset.mul_sum, equalMass]

omit [DecidableEq U] in
private lemma centered_form (s : Finset U) (a : U → ℝ) (ha : ∑ i ∈ s, a i = 1)
    (f : U → ℝ) (m : ℝ) :
    (∑ i ∈ s, a i * f i) - m = ∑ i ∈ s, a i * (f i - m) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha, one_mul]

private lemma balance_zero (hn : 0 < n) (x : Fin n → U) :
    ∑ i ∈ distinctUnits x, (freq x i - equalMass x) = 0 := by
  rw [Finset.sum_sub_distrib, freq_sum hn, equal_sum hn, sub_self]

private lemma imbalance_zero_iff (hn : 0 < n) (x : Fin n → U) :
    repeatImbalance x = 0 ↔
      ∀ i ∈ distinctUnits x, ∀ j ∈ distinctUnits x, drawCount x i = drawCount x j := by
  change (∑ i ∈ distinctUnits x, (freq x i - equalMass x) ^ 2) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h i hi j hj
    have e := (h i hi).trans (h j hj).symm
    have hn' : (n : ℝ) ≠ 0 := by positivity
    exact_mod_cast (div_left_inj' hn').mp e
  intro h i hi
  have c : (distinctUnits x).card * (freq x i - equalMass x) = (0 : ℝ) := by
    rw [← balance_zero hn x, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj => by rw [freq, freq, h i hi j hj]
  have hk : ((distinctUnits x).card : ℝ) ≠ 0 := by exact_mod_cast (seen_pos hn x).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_left hk)

end Weights

section Moments

omit [DecidableEq U] in
/-- Averaging all draws is unbiased under any label-invariant design. -/
theorem drawMean_unbiased
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    (y : U → ℝ) :
    pmfExpect D (drawMean y) = populationMean y := by
  classical
  rw [symmetrize_draws D hD]
  simp only [freq_form, avg_linear, freq_sum hn, one_mul, pmfExpect_const]

/-- Averaging once per distinct label also preserves the population mean. -/
theorem distinctMean_unbiased
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    (y : U → ℝ) :
    pmfExpect D (distinctMean y) = populationMean y := by
  rw [symmetrize_draws D hD]
  simp only [equal_form, avg_linear, equal_sum hn, one_mul, pmfExpect_const]

private lemma distinct_centered (hn : 0 < n) (x : Fin n → U) (y : U → ℝ)
    (σ : Equiv.Perm U) :
    distinctMean y (σ ∘ x) - populationMean y =
      ∑ i ∈ distinctUnits x, equalMass x * (y (σ i) - populationMean y) := by
  rw [equal_form, centered_form _ _ (equal_sum hn x) (fun i => y (σ i))]

private lemma difference_form (hn : 0 < n) (x : Fin n → U) (y : U → ℝ)
    (σ : Equiv.Perm U) :
    drawMean y (σ ∘ x) - distinctMean y (σ ∘ x) =
      ∑ i ∈ distinctUnits x, (freq x i - equalMass x) * (y (σ i) - populationMean y) := by
  rw [← sub_sub_sub_cancel_right (drawMean _ _) (distinctMean _ _) (populationMean y),
    distinct_centered hn, freq_form, centered_form _ _ (freq_sum hn x) (fun i => y (σ i))]
  simp only [sub_mul, Finset.sum_sub_distrib]

private lemma mean_var_at (hn : 0 < n) (hN : 2 ≤ Fintype.card U) (x : Fin n → U)
    (y : U → ℝ) :
    labelAverage (fun σ => (distinctMean y (σ ∘ x) - populationMean y) ^ 2) =
      (equalMass x - (Fintype.card U : ℝ)⁻¹) * populationVariance y := by
  have hb : ∑ _i ∈ distinctUnits x, equalMass x ^ 2 = equalMass x := by
    simp only [sq, ← Finset.sum_mul, equal_sum hn, one_mul]
  simp only [distinct_centered hn, avg_weighted_sq hN, hb, equal_sum hn, one_pow, one_mul]

/-- Exact variance using the expected reciprocal of the number of different units. -/
theorem distinctMean_variance
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) :
    pmfVar D (distinctMean y) =
      (pmfExpect D (fun x => ((distinctUnits x).card : ℝ)⁻¹) -
        (Fintype.card U : ℝ)⁻¹) * populationVariance y := by
  rw [pmfVar, distinctMean_unbiased D hn hD, symmetrize_draws D hD]
  simp only [mean_var_at hn hN]
  simp_rw [mul_comm _ (populationVariance y)]
  rw [pmfExpect_smul, pmfExpect_sub, pmfExpect_const]
  rfl

/-- The gain from removing repeats is exactly the expected squared change in estimate. -/
theorem drawMean_variance_split
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) :
    pmfVar D (drawMean y) = pmfVar D (distinctMean y) +
      pmfExpect D (fun x =>
        (drawMean y x - distinctMean y x) ^ 2) := by
  have hz : pmfExpect D (fun x =>
      (drawMean y x - distinctMean y x) * (distinctMean y x - populationMean y)) = 0 := by
    rw [symmetrize_draws D hD]
    have hz' (x : Fin n → U) :
        ∑ i ∈ distinctUnits x, (freq x i - equalMass x) * equalMass x = 0 := by
      rw [← Finset.sum_mul, balance_zero hn, zero_mul]
    simp only [difference_form hn, distinct_centered hn, avg_product hN, hz', balance_zero hn,
      zero_mul, sub_self, pmfExpect_const]
  rw [pmfVar, pmfVar, drawMean_unbiased D hn hD, distinctMean_unbiased D hn hD]
  have e (x : Fin n → U) :
      (drawMean y x - populationMean y) ^ 2 =
      ((distinctMean y x - populationMean y) ^ 2 +
        (drawMean y x - distinctMean y x) ^ 2) +
        2 * ((drawMean y x - distinctMean y x) * (distinctMean y x - populationMean y)) := by
    ring
  simp only [e, pmfExpect_add, pmfExpect_smul, hz, mul_zero, add_zero]

/-- The exact variance gain factors into the population variance and the
expected squared imbalance of the repetitions. -/
theorem drawMean_variance_gain
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) :
    pmfVar D (drawMean y) - pmfVar D (distinctMean y) =
      populationVariance y * pmfExpect D repeatImbalance := by
  rw [drawMean_variance_split D hn hD hN, add_sub_cancel_left, symmetrize_draws D hD,
    ← pmfExpect_smul]
  simp only [difference_form hn, avg_weighted_sq hN, balance_zero hn,
    zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
  exact congrArg (pmfExpect D) (funext fun x => mul_comm (repeatImbalance x) (populationVariance y))

end Moments

section Equality

omit [Fintype U] in
private lemma imbalance_nonneg (x : Fin n → U) : 0 ≤ repeatImbalance x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq U] in
private lemma draw_expect_congr (D : PMF (Fin n → U)) {f g : (Fin n → U) → ℝ}
    (h : ∀ x ∈ D.support, f x = g x) : pmfExpect D f = pmfExpect D g := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ D.support
  · rw [h x hx]
  have hz : D x = 0 := by simpa only [D.mem_support_iff, ne_eq, not_not] using hx
  simp [hz]

omit [DecidableEq U] in
private lemma draw_expect_zero_iff (D : PMF (Fin n → U)) {f : (Fin n → U) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    pmfExpect D f = 0 ↔ ∀ x ∈ D.support, f x = 0 := by
  constructor
  · intro h x hx
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => mul_nonneg (ENNReal.toReal_nonneg (a := D y)) (hf y))).mp h x
        (Finset.mem_univ _)
    exact (mul_eq_zero.mp he).resolve_left
      (ENNReal.toReal_pos ((D.mem_support_iff x).mp hx) (D.apply_ne_top x)).ne'
  intro h
  exact (draw_expect_congr D (g := fun _ => 0) h).trans (pmfExpect_const D 0)

/-- Strict improvement requires unequal responses and a possible sequence
with unequal multiplicities among the labels that appear. -/
theorem distinctMean_variance_lt_iff
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) :
    pmfVar D (distinctMean y) < pmfVar D (drawMean y) ↔
      (∃ i j, y i ≠ y j) ∧ ∃ x ∈ D.support,
        ∃ i ∈ distinctUnits x, ∃ j ∈ distinctUnits x,
          drawCount x i ≠ drawCount x j := by
  rw [← sub_pos, drawMean_variance_gain D hn hD hN]
  have hp := mul_nonneg (populationVariance_nonneg y) (pmfExpect_nonneg D imbalance_nonneg)
  rw [show 0 < populationVariance y * pmfExpect D repeatImbalance ↔
      ¬ populationVariance y * pmfExpect D repeatImbalance = 0 from
        ⟨fun h => h.ne', fun h => lt_of_le_of_ne hp (Ne.symm h)⟩,
    mul_eq_zero, populationVariance_eq_zero_iff hN, draw_expect_zero_iff D imbalance_nonneg]
  simp only [imbalance_zero_iff hn, not_or, not_forall, exists_prop, ne_eq]

end Equality


section WithinSample

private lemma sum_centered_sq (hn : 0 < n) (x : Fin n → U) (y : U → ℝ)
    (σ : Equiv.Perm U) :
    ∑ j ∈ distinctUnits (σ ∘ x), (y j - distinctMean y (σ ∘ x)) ^ 2 =
    ∑ i ∈ distinctUnits x, (y (σ i) - populationMean y) ^ 2 -
      (distinctUnits x).card * (distinctMean y (σ ∘ x) - populationMean y) ^ 2 := by
  let b := distinctMean y (σ ∘ x)
  let μ := populationMean y
  have hk : ((distinctUnits x).card : ℝ) ≠ 0 := by exact_mod_cast (seen_pos hn x).ne'
  have hs : ∑ i ∈ distinctUnits x, y (σ i) = (distinctUnits x).card * b := by
    rw [show b = _ from equal_form x y σ, ← Finset.mul_sum, equalMass, mul_inv_cancel_left₀ hk]
  have e (i : U) : (y (σ i) - b) ^ 2 = (y (σ i) - μ) ^ 2 -
      2 * (y (σ i) * (b - μ)) + (b ^ 2 - μ ^ 2) := by ring
  rw [seen_relabel, Finset.sum_image σ.injective.injOn]
  change (∑ i ∈ distinctUnits x, (y (σ i) - b) ^ 2) = _
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hs, Finset.sum_const, nsmul_eq_mul]
  dsimp [b, μ]
  ring

private lemma within_average (hn : 0 < n) (hN : 2 ≤ Fintype.card U) (x : Fin n → U)
    (y : U → ℝ) :
    labelAverage (fun σ => distinctSampleVariance y (σ ∘ x)) =
      if (distinctUnits x).card = 1 then 0 else populationVariance y := by
  simp only [distinctSampleVariance, seen_size, sum_centered_sq hn, avg_mul]
  rw [show ∀ (f g : Equiv.Perm U → ℝ),
      labelAverage (fun σ => f σ - g σ) = labelAverage f - labelAverage g from
        fun f g => pmfExpect_sub _ f g, avg_sum, avg_mul, mean_var_at hn hN]
  simp only [avg_diag hN, Finset.sum_const, nsmul_eq_mul, equalMass]
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hk : ((distinctUnits x).card : ℝ) ≠ 0 := by exact_mod_cast (seen_pos hn x).ne'
    have hk' : ((distinctUnits x).card : ℝ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast h)
    rw [← div_eq_inv_mul, div_eq_iff hk']
    field_simp
    ring

/-- Weighting by a function of the number of observed labels gives the
population variance times the expected weight off the singleton event. -/
theorem distinctSampleVariance_weighted
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) (f : ℕ → ℝ) :
    pmfExpect D (fun x =>
      f (distinctUnits x).card * distinctSampleVariance y x) =
    pmfExpect D (fun x =>
      if (distinctUnits x).card = 1 then 0
      else f (distinctUnits x).card) * populationVariance y := by
  rw [symmetrize_draws D hD, mul_comm _ (populationVariance y), ← pmfExpect_smul]
  simp only [seen_size, avg_mul, within_average hn hN, mul_ite, mul_zero]
  exact congrArg (pmfExpect D) (funext fun x => by split <;> first | rfl | exact mul_comm _ _)

end WithinSample

section Correction

private lemma expect_off_singleton (D : PMF (Fin n → U)) (f : ℕ → ℝ) :
    pmfExpect D (fun x => if (distinctUnits x).card = 1 then 0 else f (distinctUnits x).card) =
      pmfExpect D (fun x => f (distinctUnits x).card) - f 1 * singletonSampleProb D := by
  rw [singletonSampleProb, ← pmfExpect_smul, ← pmfExpect_sub]
  exact congrArg (pmfExpect D) (funext fun x => by split <;> simp_all)

/-- The usual sample variance over different labels, set to zero at one
label, misses the singleton share of the population variance. -/
theorem distinctSampleVariance_expect
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) :
    pmfExpect D (distinctSampleVariance y) =
      (1 - singletonSampleProb D) * populationVariance y := by
  have h := distinctSampleVariance_weighted D hn hD hN y (fun _ => 1)
  rw [expect_off_singleton D (fun _ => 1), pmfExpect_const, one_mul] at h
  simpa only [one_mul] using h

/-- The amount lost by reporting zero on a singleton and using the usual
finite population variance formula on larger distinct samples. -/
theorem distinctMean_zeroFill_gap
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) :
    pmfVar D (distinctMean y) - pmfExpect D (fun x =>
      (((distinctUnits x).card : ℝ)⁻¹ -
        (Fintype.card U : ℝ)⁻¹) * distinctSampleVariance y x) =
    singletonSampleProb D * (1 - (Fintype.card U : ℝ)⁻¹) *
      populationVariance y := by
  rw [distinctMean_variance D hn hD hN, distinctSampleVariance_weighted D hn hD hN y
    (fun k => (k : ℝ)⁻¹ - (Fintype.card U : ℝ)⁻¹),
    expect_off_singleton D (fun k => (k : ℝ)⁻¹ - (Fintype.card U : ℝ)⁻¹),
    pmfExpect_sub, pmfExpect_const, Nat.cast_one, inv_one]
  ring

/-- The corrected statistic only uses the labels, responses observed there
and the given design. -/
theorem correctedDistinctVariance_observable
    (D : PMF (Fin n → U)) :
    UsesDrawnResponses D (correctedDistinctVariance D) := by
  intro x _ y z h
  have e (i : U) (hi : i ∈ distinctUnits x) : y i = z i := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact h t
  have hm : distinctMean y x = distinctMean z x := by
    rw [distinctMean, distinctMean, sampleMean, sampleMean, Finset.sum_congr rfl e]
  unfold correctedDistinctVariance distinctSampleVariance
  dsimp only
  rw [hm, Finset.sum_congr rfl (fun i hi =>
    show (y i - distinctMean z x) ^ 2 = _ by rw [e i hi])]

private lemma singleton_bounds (D : PMF (Fin n → U)) :
    0 ≤ singletonSampleProb D ∧ singletonSampleProb D ≤ 1 := by
  refine ⟨pmfExpect_nonneg D (fun x => by split <;> norm_num), ?_⟩
  have h := pmfExpect_nonneg D (fun x =>
    show 0 ≤ 1 - (if (distinctUnits x).card = 1 then 1 else (0 : ℝ)) by split <;> norm_num)
  rw [pmfExpect_sub, pmfExpect_const] at h
  exact sub_nonneg.mp h

omit [DecidableEq U] in
private lemma unit_factor_pos (hN : 2 ≤ Fintype.card U) :
    0 < 1 - (Fintype.card U : ℝ)⁻¹ := by
  have h : (1 : ℝ) < Fintype.card U := by exact_mod_cast hN
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

/-- The corrected variance estimate is nonnegative on every sequence. -/
theorem correctedDistinctVariance_nonneg
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) (x : Fin n → U) :
    0 ≤ correctedDistinctVariance D y x := by
  have hp : 0 < ((distinctUnits x).card : ℝ) := by exact_mod_cast seen_pos hn x
  have hk : 1 ≤ ((distinctUnits x).card : ℝ) := by exact_mod_cast seen_pos hn x
  have hu : ((distinctUnits x).card : ℝ) ≤ Fintype.card U := by
    exact_mod_cast Finset.card_le_univ (distinctUnits x)
  have hb := one_div_le_one_div_of_le hp hu
  simp only [one_div] at hb
  exact mul_nonneg (add_nonneg (sub_nonneg.mpr hb)
    (div_nonneg (mul_nonneg (singleton_bounds D).1 (unit_factor_pos hN).le)
      (sub_nonneg.mpr (singleton_bounds D).2)))
    (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hk)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- If observing at least two different labels has positive probability, the
expectation of the corrected statistic equals the full design variance of the
distinct mean. Conditioning on the number of distinct units can break this equality. -/
theorem correctedDistinctVariance_unbiased
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    -- USER-INPUT: Seeing two distinct labels is possible.
    (hq : singletonSampleProb D < 1)
    (y : U → ℝ) :
    pmfExpect D (correctedDistinctVariance D y) =
      pmfVar D (distinctMean y) := by
  have h := distinctMean_zeroFill_gap D hn hD hN y
  unfold correctedDistinctVariance
  simp only [add_mul, pmfExpect_add]
  rw [pmfExpect_smul, distinctSampleVariance_expect D hn hD hN, ← mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hq).ne']
  linarith only [h]

end Correction

section Necessity

private lemma single_on_support (D : PMF (Fin n → U)) (hq : singletonSampleProb D = 1) :
    ∀ x ∈ D.support, (distinctUnits x).card = 1 := by
  let f := fun x : Fin n → U => 1 - (if (distinctUnits x).card = 1 then 1 else (0 : ℝ))
  have hz : pmfExpect D f = 0 := by
    unfold f
    rw [pmfExpect_sub, pmfExpect_const]
    exact sub_eq_zero.mpr hq.symm
  intro x hx
  have he := (draw_expect_zero_iff D (f := f) (fun w => by unfold f; split <;> norm_num)).mp
    hz x hx
  by_contra h
  simp [f, h] at he

omit [Fintype U] in
private lemma singleton_iff_constant (hn : 0 < n) (x : Fin n → U) :
    (distinctUnits x).card = 1 ↔ ∃ i : U, x = fun _ => i := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, funext fun t => Finset.mem_singleton.mp (hi ▸ label_seen x t)⟩
  rintro ⟨i, rfl⟩
  refine ⟨i, Finset.ext fun j => ?_⟩
  simp only [distinctUnits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, hn⟩, h.symm⟩⟩

private lemma complement_identity (D : PMF (Fin n → U)) (hn : 0 < n)
    (hq : singletonSampleProb D = 1) (T : (U → ℝ) → (Fin n → U) → ℝ)
    (ht : UsesDrawnResponses D T) (z : U → ℝ) (hz : ∀ i, z i = 0 ∨ z i = 1) :
    pmfExpect D (T z) + pmfExpect D (T (fun j => 1 - z j)) =
      pmfExpect D (T (fun _ => 0)) + pmfExpect D (T (fun _ => 1)) := by
  rw [← pmfExpect_add, ← pmfExpect_add]
  refine draw_expect_congr D fun x hx => ?_
  obtain ⟨i, rfl⟩ := (singleton_iff_constant hn x).mp (single_on_support D hq x hx)
  rcases hz i with h | h
  · exact congrArg₂ (· + ·) (ht _ hx z (fun _ => 0) (fun _ => h))
      (ht _ hx _ (fun _ => 1) (fun _ => sub_eq_self.mpr h))
  rw [add_comm (T z _)]
  exact congrArg₂ (· + ·)
    (ht _ hx (fun j => 1 - z j) (fun _ => 0) (fun _ => sub_eq_zero.mpr h.symm))
    (ht _ hx z (fun _ => 1) (fun _ => h))

/-- A single observable rule unbiased for the variance at every population
exists precisely when there is a chance of seeing two different labels.
Necessity allows signed estimators without any polynomial assumption. -/
theorem distinctMean_variance_estimable_iff
    (D : PMF (Fin n → U))
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: Relabeling units preserves the draw law.
    (hD : LabelInvariant D)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U) :
    (∃ T : (U → ℝ) → (Fin n → U) → ℝ,
      UsesDrawnResponses D T ∧
      ∀ y, pmfExpect D (T y) = pmfVar D (distinctMean y)) ↔
    singletonSampleProb D < 1 := by
  constructor
  · rintro ⟨T, ht, hu⟩
    apply lt_of_le_of_ne (singleton_bounds D).2
    intro hq
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hN
    let z := fun k : U => if i = k then (1 : ℝ) else 0
    have hp : 0 < populationVariance z := by
      apply lt_of_le_of_ne (populationVariance_nonneg z)
      intro e
      have h := (populationVariance_eq_zero_iff hN z).mp e.symm i j
      simp [z, hij] at h
    have he := complement_identity D hn hq T ht z (fun k => by unfold z; split <;> simp)
    have hc : pmfExpect D (fun x => ((distinctUnits x).card : ℝ)⁻¹) = 1 := by
      rw [draw_expect_congr D (g := fun _ => 1) (fun x hx => by
        rw [single_on_support D hq x hx, Nat.cast_one, inv_one]), pmfExpect_const]
    simp only [hu, distinctMean_variance D hn hD hN, hc, populationVariance_const,
      mul_zero, add_zero] at he
    have hs := unit_factor_pos hN
    exact (add_pos_of_pos_of_nonneg (mul_pos hs hp)
      (mul_nonneg hs.le (populationVariance_nonneg (fun k => 1 - z k)))).ne' he
  exact fun hq => ⟨_, correctedDistinctVariance_observable D,
    correctedDistinctVariance_unbiased D hn hD hN hq⟩

end Necessity

section Uniform

variable [Nonempty U]

omit [DecidableEq U] in
/-- Independent uniform draws with replacement, viewed as a uniform
sequence, are invariant under relabeling. -/
theorem labelInvariant_uniform
    (n : ℕ) (U : Type*) [Fintype U] [Nonempty U] :
    LabelInvariant (PMF.uniform (Fin n → U)) := by
  intro σ x
  rw [PMF.uniform_apply, PMF.uniform_apply]

private lemma uniform_product :
    PMF.uniform (Fin n → U) =
      productDesign (Ω := fun _ : Fin n => U) (fun _ => PMF.uniform U) := by
  ext x
  rw [PMF.uniform_apply, productDesign_apply]
  simp only [PMF.uniform_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

omit [DecidableEq U] in
private lemma one_uniform_var (hN : 2 ≤ Fintype.card U) (y : U → ℝ) :
    pmfVar (PMF.uniform U) y =
      (1 - (Fintype.card U : ℝ)⁻¹) * populationVariance y := by
  rw [pmfVar, pmfExpect_uniformOfFintype, pmfExpect_uniformOfFintype]
  change _ = (1 - (Fintype.card U : ℝ)⁻¹) * (((Fintype.card U : ℝ) - 1)⁻¹ *
    ∑ i, (y i - (Fintype.card U : ℝ)⁻¹ * ∑ j, y j) ^ 2)
  have hp : (1 : ℝ) < Fintype.card U := by exact_mod_cast hN
  have hd := sub_pos.mpr hp
  field_simp

omit [DecidableEq U] in
/-- Ordinary sample mean variance under independent uniform sampling with
replacement. The population variance uses denominator population size minus one. -/
theorem drawMean_variance_uniform
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) :
    pmfVar (PMF.uniform (Fin n → U)) (drawMean y) =
      (1 - (Fintype.card U : ℝ)⁻¹) * populationVariance y / n := by
  classical
  rw [uniform_product]
  unfold drawMean populationMean
  simp only [Function.comp_apply, Fintype.card_fin]
  rw [pmfVar_smul, pmfVar_productDesign_sum (Ω := fun _ : Fin n => U)
    (fun _ => PMF.uniform U) (fun _ => y), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_uniform_var hN]
  field_simp

/-- With replacement the singleton event consists of the constant sequences. -/
theorem singletonSampleProb_uniform
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    (U : Type*) [Fintype U] [DecidableEq U] [Nonempty U] :
    singletonSampleProb (PMF.uniform (Fin n → U)) =
      (Fintype.card U : ℝ) / (Fintype.card U : ℝ) ^ n := by
  let c := fun i : U => fun _ : Fin n => i
  have hi : Function.Injective c := fun _ _ e => congrFun e ⟨0, hn⟩
  have e : (Finset.univ.filter fun x : Fin n → U => (distinctUnits x).card = 1) =
      Finset.univ.image c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      singleton_iff_constant hn, c]
    exact exists_congr fun i => eq_comm
  rw [singletonSampleProb, pmfExpect_uniformOfFintype, Finset.sum_boole, e,
    Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, div_eq_inv_mul]

/-- For uniform sampling the correction is available from two draws onward. -/
theorem singletonSampleProb_uniform_lt_one_iff
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U) :
    singletonSampleProb (PMF.uniform (Fin n → U)) < 1 ↔ 2 ≤ n := by
  rw [singletonSampleProb_uniform hn U]
  have hp : (1 : ℝ) < Fintype.card U := by exact_mod_cast hN
  rw [div_lt_one (by positivity)]
  have hi : (Fintype.card U : ℝ) ^ 1 < (Fintype.card U : ℝ) ^ n ↔ 1 < n :=
    pow_lt_pow_iff_right₀ hp
  rwa [pow_one] at hi

omit [Fintype U] [Nonempty U] in
private lemma unequal_counts_require_three (x : Fin n → U)
    {i j : U} (hi : i ∈ distinctUnits x) (hj : j ∈ distinctUnits x)
    (h : drawCount x i ≠ drawCount x j) : 3 ≤ n := by
  let s := fun k : U => Finset.univ.filter (fun t => x t = k)
  have hp (k : U) (hk : k ∈ distinctUnits x) : 0 < (s k).card := by
    obtain ⟨t, ht, e⟩ := Finset.mem_image.mp hk
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, e⟩⟩
  have hd : Disjoint (s i) (s j) := by
    refine Finset.disjoint_left.mpr fun t ht hu => ?_
    exact h (congrArg (drawCount x) ((Finset.mem_filter.mp ht).2.symm.trans
      (Finset.mem_filter.mp hu).2))
  have hl := Finset.card_le_univ (s i ∪ s j)
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hl
  change (s i).card ≠ (s j).card at h
  have hi' := hp i hi
  have hj' := hp j hj
  omega

private lemma unequal_counts_possible (hn : 3 ≤ n) (hN : 2 ≤ Fintype.card U) :
    ∃ x ∈ (PMF.uniform (Fin n → U)).support, ∃ i ∈ distinctUnits x,
      ∃ j ∈ distinctUnits x, drawCount x i ≠ drawCount x j := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hN
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let x := fun t : Fin n => if t = a then i else j
  have hba : b ≠ a := fun e => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val e)
  have hx : x ∈ (PMF.uniform (Fin n → U)).support := by
    rw [PMF.mem_support_iff, PMF.uniform_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hi : i ∈ distinctUnits x := by simpa [x] using label_seen x a
  have hj : j ∈ distinctUnits x := by simpa [x, hba] using label_seen x b
  refine ⟨x, hx, i, hi, j, hj, ?_⟩
  have ei : Finset.univ.filter (fun t => x t = i) = {a} := by
    ext t
    by_cases h : t = a <;> simp [x, h, hij.symm]
  have ej : Finset.univ.filter (fun t => x t = j) = Finset.univ.erase a := by
    ext t
    by_cases h : t = a <;> simp [x, h, hij]
  rw [drawCount, ei, Finset.card_singleton, drawCount, ej,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Under independent uniform sampling with replacement, removing repeat
labels improves precision exactly from the third draw for a nonconstant response. -/
theorem distinctMean_variance_lt_uniform_iff
    -- USER-INPUT: At least one draw is made.
    (hn : 0 < n)
    -- USER-INPUT: There are at least two population units.
    (hN : 2 ≤ Fintype.card U)
    (y : U → ℝ) :
    pmfVar (PMF.uniform (Fin n → U)) (distinctMean y) <
      pmfVar (PMF.uniform (Fin n → U)) (drawMean y) ↔
      (∃ i j, y i ≠ y j) ∧ 3 ≤ n := by
  rw [distinctMean_variance_lt_iff _ hn (labelInvariant_uniform n U) hN]
  refine and_congr_right fun _ => ⟨?_, fun h => unequal_counts_possible h hN⟩
  rintro ⟨x, _, _, hi, _, hj, h⟩
  exact unequal_counts_require_three x hi hj h

end Uniform

end StatLean.ExperimentalDesign
