import StatLean.NonparametricStatistics.ForMathlib.InnerStatistic
import StatLean.NonparametricStatistics.KernelMean.Embedding

/-!
# Estimating squared kernel discrepancy with two independent samples

The statistic uses all distinct pairs within each sample and all cross pairs.
There is no matching of observations, and the sample sizes need not agree. The
variance is a sum of five nonnegative terms. Among deterministic, symmetric,
zero-diagonal weights with the same block sums, the excess variance is exactly
the variance of the statistic formed from the weight differences.

The population target is as in Muandet et al. (2017), *Kernel Mean Embedding of
Distributions*, §3.5. See Wei, Jalali and Sutherland (arXiv:2512.13997v2),
equation (1), for the estimator. The variance and optimality proofs below use
independent derivations by centering. They do not use the variance formula in
Theorem 3.4 of that version.
-/

open ProbabilityTheory MeasureTheory Finset
open scoped RealInnerProductSpace

namespace StatLean.NonparametricStatistics

variable {X Ω ι E : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Feature relative to its Bochner mean under one law. -/
noncomputable def centeredFeature (φ : X → E) (P : Measure X) (x : X) : E :=
  φ x - ∫ y, φ y ∂P

/-- Second moment of a centered projection in a fixed direction. -/
noncomputable def projectionMoment (φ : X → E) (P : Measure X) (d : E) : ℝ :=
  ∫ x, ⟪centeredFeature φ P x, d⟫ ^ 2 ∂P

/-- Second moment of the inner product of two independent centered features. -/
noncomputable def interactionMoment (φ : X → E) (P Q : Measure X) : ℝ :=
  ∫ z, ⟪centeredFeature φ P z.1, centeredFeature φ Q z.2⟫ ^ 2 ∂P.prod Q

variable {P Q : Measure X} {φ : X → E}

private lemma interaction_swap [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    interactionMoment φ Q P = interactionMoment φ P Q := by
  unfold interactionMoment
  rw [← integral_prod_swap]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [Prod.fst_swap, Prod.snd_swap, real_inner_comm (centeredFeature φ P _)])

section Transfer

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {Z : ι → Ω → X} {R : ι → Measure X}

omit [InnerProductSpace ℝ E] [IsProbabilityMeasure ν] in
private lemma feature_memLp (hm : ∀ i, Measurable (Z i)) (hlaw : ∀ i, ν.map (Z i) = R i)
    (hφ : Measurable φ) (hL : ∀ i, MemLp φ 2 (R i)) (i : ι) :
    MemLp (fun ω => φ (Z i ω)) 2 ν := by
  have he := hL i
  rw [← hlaw] at he
  exact (memLp_map_measure_iff hφ.aestronglyMeasurable (hm i).aemeasurable).mp he

omit [IsProbabilityMeasure ν] in
private lemma feature_integral (hm : ∀ i, Measurable (Z i)) (hlaw : ∀ i, ν.map (Z i) = R i)
    (hφ : Measurable φ) (i : ι) :
    (∫ ω, φ (Z i ω) ∂ν) = ∫ x, φ x ∂R i := by
  rw [← hlaw, integral_map (hm i).aemeasurable hφ.aestronglyMeasurable]

omit [IsProbabilityMeasure ν] [SecondCountableTopology E] in
private lemma projection_integral (hm : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = R i) (hφ : Measurable φ) (i : ι) (d : E) :
    (∫ ω, ⟪centeredFeature φ (R i) (Z i ω), d⟫ ^ 2 ∂ν) = projectionMoment φ (R i) d := by
  have hf : Measurable (fun x => ⟪centeredFeature φ (R i) x, d⟫ ^ 2) := by
    unfold centeredFeature
    fun_prop
  have he := integral_map (μ := ν) (hm i).aemeasurable hf.aestronglyMeasurable
  rw [hlaw] at he
  exact he.symm

private lemma pair_integral (hi : iIndepFun Z ν) (hm : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = R i) (hφ : Measurable φ)
    {i j : ι} (hij : i ≠ j) :
    (∫ ω, ⟪centeredFeature φ (R i) (Z i ω), centeredFeature φ (R j) (Z j ω)⟫ ^ 2 ∂ν) =
      interactionMoment φ (R i) (R j) := by
  let f : X × X → ℝ := fun z =>
    ⟪centeredFeature φ (R i) z.1, centeredFeature φ (R j) z.2⟫ ^ 2
  have hf : Measurable f := by unfold f centeredFeature; fun_prop
  have he := integral_map (μ := ν) ((hm i).prodMk (hm j)).aemeasurable hf.aestronglyMeasurable
  have ha := (hi.indepFun hij).map_prod_eq_prod_map_map (hm i).aemeasurable
    (hm j).aemeasurable
  rw [ha, hlaw, hlaw] at he
  exact he.symm

variable [Fintype ι] {W : ι → ι → ℝ}

/-- Feature statistic built from independent observations. -/
private noncomputable def featureStatistic (φ : X → E) (W : ι → ι → ℝ)
    (Z : ι → Ω → X) (ω : Ω) : ℝ :=
  innerStatistic W (fun i => φ (Z i ω))

variable [CompleteSpace E]

private lemma variance_feature (hi : iIndepFun Z ν) (hm : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = R i) (hφ : Measurable φ)
    (hL : ∀ i, MemLp φ 2 (R i)) (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0) :
    Var[featureStatistic φ W Z; ν] =
      4 * (∑ i, projectionMoment φ (R i)
        (innerDirection W (fun j => ∫ x, φ x ∂R j) i)) +
      2 * ∑ i, ∑ j, W i j ^ 2 * interactionMoment φ (R i) (R j) := by
  have hi' : iIndepFun (fun i ω => φ (Z i ω)) ν := hi.comp (fun _ => φ) fun _ => hφ
  have he := variance_innerStatistic hi' (fun i => hφ.comp (hm i))
    (feature_memLp hm hlaw hφ hL) hs hd
  dsimp only at he
  simp_rw [feature_integral hm hlaw hφ] at he
  refine he.trans (congrArg₂ (· + ·) (congrArg (4 * ·) ?_) (congrArg (2 * ·) ?_))
  · exact sum_congr rfl fun i _ => projection_integral hm hlaw hφ i _
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij, hd]
    exact congrArg (W i j ^ 2 * ·) (pair_integral hi hm hlaw hφ hij)

end Transfer

section Projections

variable {m : ℕ}

private lemma direction_squares (hm : 2 ≤ m) (r : Fin m → E) (d : E)
    (h : ∑ i, r i = d) (z : E) :
    (∑ i, ⟪z, r i⟫ ^ 2) =
      ⟪z, d⟫ ^ 2 / m + ∑ i, ⟪z, r i - (m : ℝ)⁻¹ • d⟫ ^ 2 := by
  have hs : (∑ i, ⟪z, r i⟫) = ⟪z, d⟫ := by rw [← inner_sum, h]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast show m ≠ 0 by omega
  have he (x y : ℝ) : (x - y) ^ 2 = x ^ 2 - 2 * y * x + y ^ 2 := by ring
  simp only [inner_sub_right, real_inner_smul_right, he, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma projection_split [IsProbabilityMeasure P] (hL : MemLp φ 2 P)
    (hm : 2 ≤ m) (r : Fin m → E) (d : E) (h : ∑ i, r i = d) :
    (∑ i, projectionMoment φ P (r i)) =
      projectionMoment φ P d / m +
        ∑ i, projectionMoment φ P (r i - (m : ℝ)⁻¹ • d) := by
  have hU : MemLp (centeredFeature φ P) 2 P := hL.sub (memLp_const _)
  have hi (a : E) : Integrable (fun x => ⟪centeredFeature φ P x, a⟫ ^ 2) P :=
    (hU.inner_const (𝕜 := ℝ) a).integrable_sq
  let s i := r i - (m : ℝ)⁻¹ • d
  have hr : Integrable (fun x => ∑ i, ⟪centeredFeature φ P x, s i⟫ ^ 2) P :=
    integrable_finsetSum _ fun i _ => hi (s i)
  unfold projectionMoment
  rw [← integral_finsetSum univ (fun i _ => hi (r i)),
    ← integral_finsetSum univ (fun i _ => hi (s i)), ← integral_div,
    ← integral_add ((hi d).div_const m) hr]
  exact integral_congr_ae (ae_of_all _ fun x => direction_squares hm r d h _)

private lemma projection_uniform (hm : 2 ≤ m) (d : E) :
    (∑ _ : Fin m, projectionMoment φ P ((m : ℝ)⁻¹ • d)) =
      projectionMoment φ P d / m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast show m ≠ 0 by omega
  simp only [projectionMoment, real_inner_smul_right, mul_pow, integral_const_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma projection_flip (a b : E) :
    projectionMoment φ P (b - a) = projectionMoment φ P (a - b) := by
  rw [← neg_sub a b]
  simp only [projectionMoment, inner_neg_right, neg_sq]

end Projections

/-- Indices of two samples, distinguished even if the sample sizes agree. -/
abbrev TwoSampleIndex (m n : ℕ) := Fin m ⊕ Fin n

variable {m n : ℕ}

/-- Assign the first value to the first sample and the second to the second sample. -/
def sampleGroup {A : Type*} (a b : A) : TwoSampleIndex m n → A :=
  Sum.elim (fun _ => a) (fun _ => b)

/-- A symmetric zero-diagonal array with unit total weight in each within-sample
block and total weight minus one in each cross block. Weights need not have a fixed sign. -/
structure IsContrastWeight (W : TwoSampleIndex m n → TwoSampleIndex m n → ℝ) : Prop where
  /-- Swapping two observations in a pair does not change its weight. -/
  symm : ∀ i j, W i j = W j i
  /-- No self-pairs are used. -/
  diag : ∀ i, W i i = 0
  /-- First within-sample normalization. -/
  left : (∑ i, ∑ j, W (.inl i) (.inl j)) = 1
  /-- Second within-sample normalization. -/
  right : (∑ i, ∑ j, W (.inr i) (.inr j)) = 1
  /-- Normalization on one cross block. Symmetry gives the other. -/
  cross : (∑ i, ∑ j, W (.inl i) (.inr j)) = -1

/-- Equal weights within each block, with the diagonal deleted. -/
noncomputable def allPairsWeight (m n : ℕ) :
    TwoSampleIndex m n → TwoSampleIndex m n → ℝ
  | .inl i, .inl j => if i = j then 0 else (m * ((m : ℝ) - 1))⁻¹
  | .inr i, .inr j => if i = j then 0 else (n * ((n : ℝ) - 1))⁻¹
  | .inl _, .inr _ => -(m * (n : ℝ))⁻¹
  | .inr _, .inl _ => -(m * (n : ℝ))⁻¹

private lemma within_row (hm : 2 ≤ m) (i : Fin m) :
    (∑ j : Fin m, if i = j then (0 : ℝ) else (m * ((m : ℝ) - 1))⁻¹) =
      (m : ℝ)⁻¹ := by
  have he : 1 < (m : ℝ) := by exact_mod_cast show 1 < m from hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  let c := (m * ((m : ℝ) - 1))⁻¹
  have ht (j : Fin m) : (if i = j then 0 else c) = c - if i = j then c else 0 := by
    split <;> simp
  change (∑ j : Fin m, if i = j then 0 else c) = _
  simp_rw [ht, sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq,
    mem_univ, ite_true, c]
  field_simp

private lemma cross_row (m : ℕ) (hn : 2 ≤ n) :
    (∑ _ : Fin n, -(m * (n : ℝ))⁻¹) = -(m : ℝ)⁻¹ := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast show n ≠ 0 by omega
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_neg, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The all-pairs array is normalized for any two sample sizes at least two. -/
theorem isContrastWeight_allPairsWeight
    -- USER-INPUT: the first sample admits distinct pairs
    (hm : 2 ≤ m)
    -- USER-INPUT: the second sample admits distinct pairs
    (hn : 2 ≤ n) :
    IsContrastWeight (allPairsWeight m n) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast show m ≠ 0 by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast show n ≠ 0 by omega
  constructor
  · rintro (i | i) (j | j) <;> simp [allPairsWeight, eq_comm]
  · rintro (i | i) <;> simp [allPairsWeight]
  · simp only [allPairsWeight, within_row hm, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hm0]
  · simp only [allPairsWeight, within_row hn, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hn0]
  · simp_rw [allPairsWeight, cross_row m hn]
    simp [hm0]

variable {W : TwoSampleIndex m n → TwoSampleIndex m n → ℝ}

private lemma reverse_cross (h : IsContrastWeight W) :
    (∑ i, ∑ j, W (.inr i) (.inl j)) = -1 := by
  rw [sum_comm, ← h.cross]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.symm _ _

section Direction

private lemma row_groups (W : TwoSampleIndex m n → TwoSampleIndex m n → ℝ)
    (a b : E) (i : TwoSampleIndex m n) :
    innerDirection W (sampleGroup a b) i =
      (∑ j, W i (.inl j)) • a + (∑ j, W i (.inr j)) • b := by
  rw [innerDirection, Fintype.sum_sum_type, sum_smul, sum_smul]
  rfl

/-- The first group of row directions has total equal to the difference of the means. -/
private lemma IsContrastWeight.sum_left_direction
    (h : IsContrastWeight W) (a b : E) :
    (∑ i, innerDirection W (sampleGroup a b) (.inl i)) = a - b := by
  simp_rw [row_groups, sum_add_distrib, ← sum_smul]
  rw [h.left, h.cross, one_smul, neg_one_smul, sub_eq_add_neg]

/-- The second group of row directions has total equal to the opposite difference. -/
private lemma IsContrastWeight.sum_right_direction
    (h : IsContrastWeight W) (a b : E) :
    (∑ i, innerDirection W (sampleGroup a b) (.inr i)) = b - a := by
  simp_rw [row_groups, sum_add_distrib, ← sum_smul]
  rw [reverse_cross h, h.right, one_smul, neg_one_smul, add_comm, sub_eq_add_neg]

/-- The all-pairs array equalizes the directions within each group. -/
private lemma allPairsWeight_direction
    (hm : 2 ≤ m)
    (hn : 2 ≤ n)
    (a b : E) (i : TwoSampleIndex m n) :
    innerDirection (allPairsWeight m n) (sampleGroup a b) i =
      sampleGroup ((m : ℝ)⁻¹ • (a - b)) ((n : ℝ)⁻¹ • (b - a)) i := by
  rw [row_groups]
  cases i with
  | inl i =>
    simp only [allPairsWeight, sampleGroup, Sum.elim_inl, within_row hm, cross_row m hn,
      smul_sub, neg_smul]
    rw [sub_eq_add_neg]
  | inr i =>
    have hc : (∑ _ : Fin m, -(m * (n : ℝ))⁻¹) = -(n : ℝ)⁻¹ := by
      rw [mul_comm (m : ℝ)]
      exact cross_row n hm
    simp only [allPairsWeight, sampleGroup, Sum.elim_inr, within_row hn, hc,
      smul_sub, neg_smul]
    rw [sub_eq_add_neg, add_comm]

/-- On two constant groups any admissible weight recovers the squared distance. -/
private lemma IsContrastWeight.innerStatistic_group
    (h : IsContrastWeight W) (a b : E) :
    innerStatistic W (sampleGroup a b) = ‖a - b‖ ^ 2 := by
  have he (i : TwoSampleIndex m n) :
      (∑ j, W i j * ⟪sampleGroup a b i, sampleGroup a b j⟫) =
        ⟪sampleGroup a b i, innerDirection W (sampleGroup a b) i⟫ := by
    simp only [innerDirection, inner_sum, real_inner_smul_right]
  unfold innerStatistic
  simp_rw [he]
  rw [Fintype.sum_sum_type]
  have hl (i : Fin m) : sampleGroup (n := n) a b (.inl i) = a := rfl
  have hr (i : Fin n) : sampleGroup (m := m) a b (.inr i) = b := rfl
  simp only [hl, hr, ← inner_sum]
  rw [h.sum_left_direction a b, h.sum_right_direction a b]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, ← neg_sub a b, inner_neg_right]
  exact (sub_eq_add_neg _ _).symm

end Direction

section BlockMoment

variable {A : Type*}

private lemma block_mixed (h : IsContrastWeight W)
    (g : A → A → ℝ) (a b : A) (hab : g b a = g a b) :
    (∑ i, ∑ j, W i j * allPairsWeight m n i j *
      g (sampleGroup a b i) (sampleGroup a b j)) =
      g a a / (m * ((m : ℝ) - 1)) + g b b / (n * ((n : ℝ) - 1)) +
        2 * g a b / (m * (n : ℝ)) := by
  have hl (i j : Fin m) :
      W (.inl i) (.inl j) * allPairsWeight m n (.inl i) (.inl j) =
        W (.inl i) (.inl j) * (m * ((m : ℝ) - 1))⁻¹ := by
    by_cases hij : i = j <;> simp [allPairsWeight, hij, h.diag]
  have hr (i j : Fin n) :
      W (.inr i) (.inr j) * allPairsWeight m n (.inr i) (.inr j) =
        W (.inr i) (.inr j) * (n * ((n : ℝ) - 1))⁻¹ := by
    by_cases hij : i = j <;> simp [allPairsWeight, hij, h.diag]
  simp_rw [Fintype.sum_sum_type, sum_add_distrib, hl, hr]
  simp only [sampleGroup, Sum.elim_inl, Sum.elim_inr, allPairsWeight, hab, ← sum_mul,
    h.left, h.right, h.cross, reverse_cross h, div_eq_mul_inv]
  ring

private lemma block_second (hm : 2 ≤ m) (hn : 2 ≤ n)
    (g : A → A → ℝ) (a b : A) (hab : g b a = g a b) :
    (∑ i, ∑ j, allPairsWeight m n i j ^ 2 *
      g (sampleGroup a b i) (sampleGroup a b j)) =
      g a a / (m * ((m : ℝ) - 1)) + g b b / (n * ((n : ℝ) - 1)) +
        2 * g a b / (m * (n : ℝ)) := by
  simpa only [sq] using block_mixed (isContrastWeight_allPairsWeight hm hn) g a b hab

private lemma block_residual (hm : 2 ≤ m) (hn : 2 ≤ n) (h : IsContrastWeight W)
    (g : A → A → ℝ) (a b : A) (hab : g b a = g a b) :
    (∑ i, ∑ j, W i j ^ 2 * g (sampleGroup a b i) (sampleGroup a b j)) =
      (∑ i, ∑ j, allPairsWeight m n i j ^ 2 *
        g (sampleGroup a b i) (sampleGroup a b j)) +
      ∑ i, ∑ j, (W - allPairsWeight m n) i j ^ 2 *
        g (sampleGroup a b i) (sampleGroup a b j) := by
  have ht (x y z : ℝ) : (x - y) ^ 2 * z = x ^ 2 * z - 2 * (x * y * z) + y ^ 2 * z := by ring
  simp only [Pi.sub_apply, ht, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [block_second hm hn g a b hab, block_mixed h g a b hab]
  ring

end BlockMoment

section SampleProjection

private lemma group_integral (φ : X → E) (P Q : Measure X) (i : TwoSampleIndex m n) :
    (∫ x, φ x ∂sampleGroup P Q i) =
      sampleGroup (∫ x, φ x ∂P) (∫ x, φ x ∂Q) i := by
  cases i <;> rfl

omit [InnerProductSpace ℝ E] in
private lemma group_memLp (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q) (i : TwoSampleIndex m n) :
    MemLp φ 2 (sampleGroup P Q i) := by
  cases i
  · exact hP
  · exact hQ

private lemma direction_sub (V W : TwoSampleIndex m n → TwoSampleIndex m n → ℝ)
    (u : TwoSampleIndex m n → E) (i : TwoSampleIndex m n) :
    innerDirection (V - W) u i = innerDirection V u i - innerDirection W u i := by
  simp only [innerDirection, Pi.sub_apply, sub_smul, sum_sub_distrib]

private lemma projection_total (hm : 2 ≤ m) (hn : 2 ≤ n) (a b : E) :
    (∑ i, projectionMoment φ (sampleGroup P Q i)
      (innerDirection (allPairsWeight m n) (sampleGroup a b) i)) =
      projectionMoment φ P (a - b) / m + projectionMoment φ Q (a - b) / n := by
  simp_rw [allPairsWeight_direction hm hn]
  rw [Fintype.sum_sum_type]
  simp only [sampleGroup, Sum.elim_inl, Sum.elim_inr]
  rw [projection_uniform hm, projection_uniform hn, projection_flip a b]

private lemma sampleGroup_inl {A : Type*} (x y : A) (i : Fin m) :
    sampleGroup (n := n) x y (.inl i) = x := rfl

private lemma sampleGroup_inr {A : Type*} (x y : A) (i : Fin n) :
    sampleGroup (m := m) x y (.inr i) = y := rfl

private lemma projection_residual [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (h : IsContrastWeight W) (a b : E) :
    (∑ i, projectionMoment φ (sampleGroup P Q i)
      (innerDirection W (sampleGroup a b) i)) =
      (∑ i, projectionMoment φ (sampleGroup P Q i)
        (innerDirection (allPairsWeight m n) (sampleGroup a b) i)) +
      ∑ i, projectionMoment φ (sampleGroup P Q i)
        (innerDirection (W - allPairsWeight m n) (sampleGroup a b) i) := by
  rw [projection_total hm hn a b]
  simp_rw [direction_sub, allPairsWeight_direction hm hn]
  simp only [Fintype.sum_sum_type, sampleGroup_inl, sampleGroup_inr]
  rw [projection_split hP hm _ _ (h.sum_left_direction a b),
    projection_split hQ hn _ _ (h.sum_right_direction a b), projection_flip a b]
  ring

end SampleProjection

section SampleMoments

variable {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {Z : TwoSampleIndex m n → Ω → X}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

private lemma sample_feature_mean (h : IsContrastWeight W)
    (hi : iIndepFun Z ν) (hz : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    (hφ : Measurable φ) (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q) :
    (∫ ω, featureStatistic φ W Z ω ∂ν) = ‖(∫ x, φ x ∂P) - ∫ y, φ y ∂Q‖ ^ 2 := by
  have hi' : iIndepFun (fun i ω => φ (Z i ω)) ν := hi.comp (fun _ => φ) fun _ => hφ
  have he := integral_innerStatistic hi' (feature_memLp hz hlaw hφ (group_memLp hP hQ)) h.diag
  simp_rw [feature_integral hz hlaw hφ, group_integral] at he
  exact he.trans (h.innerStatistic_group _ _)

private lemma variance_sample_feature (hi : iIndepFun Z ν) (hz : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    (hφ : Measurable φ) (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q)
    (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0) :
    let u := sampleGroup (m := m) (n := n) (∫ x, φ x ∂P) (∫ x, φ x ∂Q)
    Var[featureStatistic φ W Z; ν] =
      4 * (∑ i, projectionMoment φ (sampleGroup P Q i) (innerDirection W u i)) +
      2 * ∑ i, ∑ j, W i j ^ 2 * interactionMoment φ (sampleGroup P Q i) (sampleGroup P Q j) := by
  have he := variance_feature hi hz hlaw hφ (group_memLp hP hQ) hs hd
  simp_rw [group_integral] at he
  exact he

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma allPairs_variance (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hi : iIndepFun Z ν) (hz : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    (hφ : Measurable φ) (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q) :
    let d := (∫ x, φ x ∂P) - ∫ x, φ x ∂Q
    Var[featureStatistic φ (allPairsWeight m n) Z; ν] =
      4 * projectionMoment φ P d / m + 4 * projectionMoment φ Q d / n +
      2 * interactionMoment φ P P / (m * ((m : ℝ) - 1)) +
      2 * interactionMoment φ Q Q / (n * ((n : ℝ) - 1)) +
      4 * interactionMoment φ P Q / (m * (n : ℝ)) := by
  have h := isContrastWeight_allPairsWeight hm hn
  have he := variance_sample_feature hi hz hlaw hφ hP hQ h.symm h.diag
  dsimp only at he ⊢
  rw [he, projection_total hm hn, block_second hm hn (interactionMoment φ) P Q interaction_swap]
  ring

private lemma feature_excess (hm : 2 ≤ m) (hn : 2 ≤ n) (h : IsContrastWeight W)
    (hi : iIndepFun Z ν) (hz : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    (hφ : Measurable φ) (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q) :
    Var[featureStatistic φ W Z; ν] =
      Var[featureStatistic φ (allPairsWeight m n) Z; ν] +
      Var[featureStatistic φ (W - allPairsWeight m n) Z; ν] := by
  have hw := isContrastWeight_allPairsWeight hm hn
  have hs (i j) : (W - allPairsWeight m n) i j = (W - allPairsWeight m n) j i := by
    simp only [Pi.sub_apply, h.symm i j, hw.symm i j]
  have hd (i) : (W - allPairsWeight m n) i i = 0 := by
    simp [h.diag, hw.diag]
  have hv := variance_sample_feature hi hz hlaw hφ hP hQ h.symm h.diag
  have ha := variance_sample_feature hi hz hlaw hφ hP hQ hw.symm hw.diag
  have hr := variance_sample_feature hi hz hlaw hφ hP hQ hs hd
  dsimp only at hv ha hr
  rw [hv, ha, hr, projection_residual hP hQ hm hn h,
    block_residual hm hn h (interactionMoment φ) P Q interaction_swap]
  ring

end SampleMoments

section Interaction

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma interaction_integrable (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q) :
    Integrable (fun z : X × X =>
      ⟪centeredFeature φ P z.1, centeredFeature φ Q z.2⟫ ^ 2) (P.prod Q) := by
  have hx : MemLp (centeredFeature φ P) 2 P := hP.sub (memLp_const _)
  have hy : MemLp (centeredFeature φ Q) 2 Q := hQ.sub (memLp_const _)
  have hp := hx.norm.integrable_sq.mul_prod hy.norm.integrable_sq
  refine hp.mono' ?_ ?_
  · exact ((hx.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).inner (𝕜 := ℝ)
      (hy.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).pow 2
  · filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (centeredFeature φ P z.1) (centeredFeature φ Q z.2)) 2

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

-- Independent copies have zero squared interaction only if the feature is constant a.s.
private lemma centered_eq_zero (hφ : Measurable φ) (hP : MemLp φ 2 P)
    (hc : interactionMoment φ P P = 0) : ∀ᵐ x ∂P, centeredFeature φ P x = 0 := by
  let U := centeredFeature φ P
  have hm : Measurable U := hφ.sub measurable_const
  have hs : ∀ᵐ x ∂P, U x ∈ (P.map U).support := by
    apply ae_of_ae_map hm.aemeasurable
    exact Measure.support_mem_ae
  have hz : ∀ᵐ z ∂P.prod P, ⟪U z.1, U z.2⟫ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (interaction_integrable hP hP)).mp hc
  filter_upwards [hs, Measure.ae_ae_of_ae_prod hz] with x hx hz'
  change U x = 0
  by_contra hne
  let S : Set E := {v | ⟪U x, v⟫ ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hmem : U x ∈ S := inner_self_ne_zero.mpr hne
  have hpos := (Measure.mem_support_iff_forall _).mp hx S (ho.mem_nhds hmem)
  rw [Measure.map_apply hm ho.measurableSet] at hpos
  apply hpos.ne'
  suffices h : ∀ᵐ y ∂P, U y ∉ S by
    simp only [ae_iff, not_not] at h
    exact h
  filter_upwards [hz'] with y hy
  exact fun h => h (sq_eq_zero_iff.mp hy)

omit [IsProbabilityMeasure Q] in
private lemma within_pos_of_cross_pos (hφ : Measurable φ) (hP : MemLp φ 2 P)
    (he : 0 < interactionMoment φ P Q) : 0 < interactionMoment φ P P := by
  have hc : 0 ≤ interactionMoment φ P P := integral_nonneg fun _ => sq_nonneg _
  refine hc.lt_of_ne fun h => he.ne' ?_
  have hs := centered_eq_zero hφ hP h.symm
  unfold interactionMoment
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with z hz
  change centeredFeature φ P z.1 = 0 at hz
  simp [hz]

end Interaction

/-- Symmetric cross-block perturbation with zero within-sample blocks. -/
private def crossPerturbation (u : Fin m → ℝ) (v : Fin n → ℝ) :
    TwoSampleIndex m n → TwoSampleIndex m n → ℝ
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0
  | .inl i, .inr j => u i * v j
  | .inr j, .inl i => u i * v j

private lemma centered_vector (hm : 2 ≤ m) :
    ∃ u : Fin m → ℝ, ∑ i, u i = 0 ∧ ∃ i, u i = 1 := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  refine ⟨fun k => (if i = k then 1 else 0) - (if j = k then 1 else 0), ?_, i, ?_⟩
  · simp [sum_sub_distrib]
  · simp [Ne.symm hij]

private lemma cross_feasible {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hv : ∑ j, v j = 0) (h : IsContrastWeight W) :
    IsContrastWeight (W + crossPerturbation u v) := by
  have hk (i j : TwoSampleIndex m n) :
      crossPerturbation u v i j = crossPerturbation u v j i := by
    cases i <;> cases j <;> rfl
  constructor
  · intro i j
    simp only [Pi.add_apply, hk i j, h.symm i j]
  · rintro (i | i) <;> simp [crossPerturbation, h.diag]
  · simpa only [Pi.add_apply, crossPerturbation, add_zero] using h.left
  · simpa only [Pi.add_apply, crossPerturbation, add_zero] using h.right
  · simp only [Pi.add_apply, crossPerturbation, sum_add_distrib, ← mul_sum, hv, mul_zero,
      add_zero, h.cross]

private lemma cross_direction {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) (a b : E) (i : TwoSampleIndex m n) :
    innerDirection (crossPerturbation u v) (sampleGroup a b) i = 0 := by
  rw [row_groups]
  cases i <;> simp [crossPerturbation, ← mul_sum, ← sum_mul, hu, hv]

section Unique

variable {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {Z : TwoSampleIndex m n → Ω → X}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma cross_variance_zero (hi : iIndepFun Z ν) (hz : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    (hφ : Measurable φ) (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q)
    (he : interactionMoment φ P Q = 0) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) :
    Var[featureStatistic φ (crossPerturbation u v) Z; ν] = 0 := by
  have hs (i j) : crossPerturbation u v i j = crossPerturbation u v j i := by
    cases i <;> cases j <;> rfl
  have hd (i) : crossPerturbation u v i i = 0 := by cases i <;> rfl
  have hg := variance_sample_feature hi hz hlaw hφ hP hQ hs hd
  dsimp only at hg
  have hf : interactionMoment φ Q P = 0 := interaction_swap.trans he
  rw [hg]
  simp_rw [cross_direction hu hv]
  have hm (i j : TwoSampleIndex m n) :
      crossPerturbation u v i j ^ 2 *
        interactionMoment φ (sampleGroup P Q i) (sampleGroup P Q j) = 0 := by
    cases i <;> cases j <;> simp [crossPerturbation, sampleGroup, he, hf]
  simp [hm, projectionMoment]

private lemma variance_zero_weight (hi : iIndepFun Z ν) (hz : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    (hφ : Measurable φ) (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q)
    (he : 0 < interactionMoment φ P Q) (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0)
    (hv : Var[featureStatistic φ W Z; ν] = 0) : W = 0 := by
  have ht (i j : TwoSampleIndex m n) :
      0 < interactionMoment φ (sampleGroup P Q i) (sampleGroup P Q j) := by
    have hf : 0 < interactionMoment φ Q P := by rw [interaction_swap]; exact he
    cases i <;> cases j <;> simp only [sampleGroup_inl, sampleGroup_inr]
    · exact within_pos_of_cross_pos hφ hP he
    · exact he
    · exact hf
    · exact within_pos_of_cross_pos hφ hQ hf
  let f := fun i j => W i j ^ 2 * interactionMoment φ (sampleGroup P Q i) (sampleGroup P Q j)
  have hf (i j) : 0 ≤ f i j := mul_nonneg (sq_nonneg _) (ht i j).le
  have hn (i) : 0 ≤ ∑ j, f i j := sum_nonneg fun j _ => hf i j
  have htotal : (∑ i, ∑ j, f i j) = 0 := by
    have hrepr := variance_sample_feature hi hz hlaw hφ hP hQ hs hd
    dsimp only at hrepr
    rw [hv] at hrepr
    have hproj (r : TwoSampleIndex m n → E) :
        0 ≤ ∑ i, projectionMoment φ (sampleGroup P Q i) (r i) :=
      sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hl := hproj (innerDirection W (sampleGroup (∫ x, φ x ∂P) (∫ x, φ x ∂Q)))
    have hb : 0 ≤ ∑ i, ∑ j, f i j := sum_nonneg fun i _ => hn i
    unfold f at hb ⊢
    linarith only [hl, hb, hrepr]
  funext i j
  have hi0 := (sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp htotal i (mem_univ i)
  have hij := (sum_eq_zero_iff_of_nonneg fun j _ => hf i j).mp hi0 j (mem_univ j)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hij).resolve_right (ht i j).ne')

private lemma feature_unique_iff (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hi : iIndepFun Z ν) (hz : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    (hφ : Measurable φ) (hP : MemLp φ 2 P) (hQ : MemLp φ 2 Q) :
    (∀ V : TwoSampleIndex m n → TwoSampleIndex m n → ℝ, IsContrastWeight V →
      Var[featureStatistic φ V Z; ν] = Var[featureStatistic φ (allPairsWeight m n) Z; ν] →
      V = allPairsWeight m n) ↔ 0 < interactionMoment φ P Q := by
  have hw := isContrastWeight_allPairsWeight hm hn
  constructor
  · intro h
    have hnneg : 0 ≤ interactionMoment φ P Q := integral_nonneg fun _ => sq_nonneg _
    refine hnneg.lt_of_ne fun he => ?_
    obtain ⟨u, hu, i, hiu⟩ := centered_vector hm
    obtain ⟨v, hv, j, hjv⟩ := centered_vector hn
    have hd := cross_feasible (u := u) hv hw
    have hvar := feature_excess hm hn hd hi hz hlaw hφ hP hQ
    rw [add_sub_cancel_left, cross_variance_zero hi hz hlaw hφ hP hQ he.symm hu hv,
      add_zero] at hvar
    have hdiff := congrFun (congrFun (h _ hd hvar) (.inl i)) (.inr j)
    simp [crossPerturbation, hiu, hjv] at hdiff
  · intro he V hV heq
    have hs (i j) : (V - allPairsWeight m n) i j = (V - allPairsWeight m n) j i := by
      simp only [Pi.sub_apply, hV.symm i j, hw.symm i j]
    have hd (i) : (V - allPairsWeight m n) i i = 0 := by
      simp [hV.diag, hw.diag]
    have hx := feature_excess hm hn hV hi hz hlaw hφ hP hQ
    rw [heq] at hx
    exact sub_eq_zero.mp (variance_zero_weight hi hz hlaw hφ hP hQ he hs hd
      (add_left_cancel (hx.symm.trans (add_zero _).symm)))

end Unique

section Statistic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H X ℝ]
variable {Z : TwoSampleIndex m n → Ω → X}

variable (H) in
/-- Weighted two-sample statistic on raw observations, evaluated through the scalar kernel. -/
noncomputable def weightedKernelStatistic (W : TwoSampleIndex m n → TwoSampleIndex m n → ℝ)
    (Z : TwoSampleIndex m n → Ω → X) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, W i j * scalarKernel H (Z i ω) (Z j ω)

variable (H) in
/-- All ordered distinct pairs within each sample and all cross pairs, estimating
the **square** of the population discrepancy. A realization may be negative. -/
noncomputable def mmdSqEstimator (Z : TwoSampleIndex m n → Ω → X) : Ω → ℝ :=
  weightedKernelStatistic H (allPairsWeight m n) Z

omit [MeasurableSpace X] [MeasurableSpace Ω] in
private lemma weighted_eq_feature :
    weightedKernelStatistic H W Z = featureStatistic (kernelFun H) W Z := by
  funext ω
  simp only [weightedKernelStatistic, featureStatistic, innerStatistic, scalarKernel_eq_inner]

private lemma within_kernel_sum {k : ℕ} (f : Fin k → Fin k → ℝ) :
    (∑ i, ∑ j, (if i = j then 0 else (k * ((k : ℝ) - 1))⁻¹) * f i j) =
      (∑ i, ∑ j, if i = j then 0 else f i j) / (k * ((k : ℝ) - 1)) := by
  rw [div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

omit [MeasurableSpace X] [MeasurableSpace Ω] in
variable (H) in
/-- The all-pairs statistic as two off-diagonal kernel averages minus twice the
cross-sample average. There is no exclusion at matching labels in the cross term. -/
theorem mmdSqEstimator_eq
    (Z : TwoSampleIndex m n → Ω → X) (ω : Ω) :
    let k := fun i j => scalarKernel H (Z i ω) (Z j ω)
    mmdSqEstimator H Z ω =
      (∑ i, ∑ j, if i = j then 0 else k (.inl i) (.inl j)) /
        (m * ((m : ℝ) - 1)) +
      (∑ i, ∑ j, if i = j then 0 else k (.inr i) (.inr j)) /
        (n * ((n : ℝ) - 1)) -
      2 * (∑ i, ∑ j, k (.inl i) (.inr j)) / (m * (n : ℝ)) := by
  intro k
  have hc : (∑ i, ∑ j, k (.inr i) (.inl j)) = ∑ i, ∑ j, k (.inl i) (.inr j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [k, scalarKernel_eq_inner, real_inner_comm (kernelFun H (Z (.inl i) ω))]
  change (∑ i, ∑ j, allPairsWeight m n i j * k i j) = _
  simp only [Fintype.sum_sum_type, sum_add_distrib, allPairsWeight, within_kernel_sum,
    ← mul_sum, hc]
  ring

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- A weighted statistic without self-pairs is square integrable under finite expected
diagonals. No fourth moment of the feature is needed. -/
theorem weightedKernelStatistic_memLp_two
    -- USER-INPUT: no self-pairs
    (hd : ∀ i, W i i = 0)
    -- USER-INPUT: joint independence of both samples
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of the observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: common law within each group
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: measurable kernel sections
    (hφ : Measurable (kernelFun H))
    -- USER-INPUT: finite expected first-law diagonal
    (hP : Integrable (fun x => scalarKernel H x x) P)
    -- USER-INPUT: finite expected second-law diagonal
    (hQ : Integrable (fun x => scalarKernel H x x) Q) :
    MemLp (weightedKernelStatistic H W Z) 2 ν := by
  have hp := kernelFun_memLp_two hφ.aestronglyMeasurable hP
  have hq := kernelFun_memLp_two hφ.aestronglyMeasurable hQ
  rw [weighted_eq_feature]
  have hi' : iIndepFun (fun i ω => kernelFun H (Z i ω)) ν :=
    hi.comp (fun _ => kernelFun H) fun _ => hφ
  exact innerStatistic_memLp_two hi' (feature_memLp hz hlaw hφ (group_memLp hp hq)) hd

/-- Every block-normalized signed contrast estimates squared discrepancy without bias. -/
theorem integral_weightedKernelStatistic
    -- USER-INPUT: block-normalized contrast weights
    (hw : IsContrastWeight W)
    -- USER-INPUT: joint independence of both samples
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of the observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: common law within each group
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: measurable kernel sections
    (hφ : Measurable (kernelFun H))
    -- USER-INPUT: finite expected first-law diagonal
    (hP : Integrable (fun x => scalarKernel H x x) P)
    -- USER-INPUT: finite expected second-law diagonal
    (hQ : Integrable (fun x => scalarKernel H x x) Q) :
    (∫ ω, weightedKernelStatistic H W Z ω ∂ν) =
      kernelDiscrepancy H P Q ^ 2 := by
  have hp := kernelFun_memLp_two hφ.aestronglyMeasurable hP
  have hq := kernelFun_memLp_two hφ.aestronglyMeasurable hQ
  rw [weighted_eq_feature]
  exact sample_feature_mean hw hi hz hlaw hφ hp hq

/-- The all-pairs estimator is unbiased, even for unequal sample sizes. -/
theorem integral_mmdSqEstimator
    -- USER-INPUT: first sample has at least two observations
    (hm : 2 ≤ m)
    -- USER-INPUT: second sample has at least two observations
    (hn : 2 ≤ n)
    -- USER-INPUT: joint independence of both samples
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of the observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: common law within each group
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: measurable kernel sections
    (hφ : Measurable (kernelFun H))
    -- USER-INPUT: finite expected first-law diagonal
    (hP : Integrable (fun x => scalarKernel H x x) P)
    -- USER-INPUT: finite expected second-law diagonal
    (hQ : Integrable (fun x => scalarKernel H x x) Q) :
    (∫ ω, mmdSqEstimator H Z ω ∂ν) =
      kernelDiscrepancy H P Q ^ 2 :=
  integral_weightedKernelStatistic (isContrastWeight_allPairsWeight hm hn) hi hz hlaw hφ hP hQ

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Exact finite-sample variance. The two single-index projections and the three types
of independent pair interactions are all nonnegative. -/
theorem variance_mmdSqEstimator
    -- USER-INPUT: first sample has at least two observations
    (hm : 2 ≤ m)
    -- USER-INPUT: second sample has at least two observations
    (hn : 2 ≤ n)
    -- USER-INPUT: joint independence of both samples
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of the observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: common law within each group
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: measurable kernel sections
    (hφ : Measurable (kernelFun H))
    -- USER-INPUT: finite expected first-law diagonal
    (hP : Integrable (fun x => scalarKernel H x x) P)
    -- USER-INPUT: finite expected second-law diagonal
    (hQ : Integrable (fun x => scalarKernel H x x) Q) :
    let d := kernelMean H P - kernelMean H Q
    Var[mmdSqEstimator H Z; ν] =
      4 * projectionMoment (kernelFun H) P d / m +
      4 * projectionMoment (kernelFun H) Q d / n +
      2 * interactionMoment (kernelFun H) P P /
        (m * ((m : ℝ) - 1)) +
      2 * interactionMoment (kernelFun H) Q Q /
        (n * ((n : ℝ) - 1)) +
      4 * interactionMoment (kernelFun H) P Q / (m * (n : ℝ)) := by
  have hp := kernelFun_memLp_two hφ.aestronglyMeasurable hP
  have hq := kernelFun_memLp_two hφ.aestronglyMeasurable hQ
  unfold mmdSqEstimator
  rw [weighted_eq_feature]
  exact allPairs_variance hm hn hi hz hlaw hφ hp hq

/-- Under the common-law null the linear projections vanish exactly. -/
theorem variance_mmdSqEstimator_null
    -- USER-INPUT: first sample has at least two observations
    (hm : 2 ≤ m)
    -- USER-INPUT: second sample has at least two observations
    (hn : 2 ≤ n)
    -- USER-INPUT: independence across both samples
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of the observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: both samples have the same law
    (hlaw : ∀ i, ν.map (Z i) = P)
    -- USER-INPUT: measurable kernel sections
    (hφ : Measurable (kernelFun H))
    -- USER-INPUT: finite expected kernel diagonal
    (hP : Integrable (fun x => scalarKernel H x x) P) :
    Var[mmdSqEstimator H Z; ν] =
      (2 / (m * ((m : ℝ) - 1)) + 2 / (n * ((n : ℝ) - 1)) +
        4 / (m * (n : ℝ))) *
        interactionMoment (kernelFun H) P P := by
  have ht (i) : ν.map (Z i) = sampleGroup P P i := by rw [hlaw]; cases i <;> rfl
  have he := variance_mmdSqEstimator hm hn hi hz ht hφ hP hP
  dsimp only at he
  rw [he]
  simp only [sub_self, projectionMoment, inner_zero_right, zero_pow (by decide : 2 ≠ 0),
    integral_zero]
  ring

/-- The exact cost of changing the weights is the variance of the change itself. -/
theorem variance_weightedKernelStatistic_eq
    -- USER-INPUT: first sample has at least two observations
    (hm : 2 ≤ m)
    -- USER-INPUT: second sample has at least two observations
    (hn : 2 ≤ n)
    -- USER-INPUT: block-normalized contrast weights
    (hw : IsContrastWeight W)
    -- USER-INPUT: joint independence of both samples
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of the observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: common law within each group
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: measurable kernel sections
    (hφ : Measurable (kernelFun H))
    -- USER-INPUT: finite expected first-law diagonal
    (hP : Integrable (fun x => scalarKernel H x x) P)
    -- USER-INPUT: finite expected second-law diagonal
    (hQ : Integrable (fun x => scalarKernel H x x) Q) :
    Var[weightedKernelStatistic H W Z; ν] =
      Var[mmdSqEstimator H Z; ν] +
      Var[weightedKernelStatistic H
        (W - allPairsWeight m n) Z; ν] := by
  have hp := kernelFun_memLp_two hφ.aestronglyMeasurable hP
  have hq := kernelFun_memLp_two hφ.aestronglyMeasurable hQ
  simp only [mmdSqEstimator, weighted_eq_feature]
  exact feature_excess hm hn hw hi hz hlaw hφ hp hq

/-- The all-pairs weights minimize variance over all deterministic signed contrasts
with the required symmetry, diagonal and block sums. -/
theorem variance_mmdSqEstimator_le
    -- USER-INPUT: first sample has at least two observations
    (hm : 2 ≤ m)
    -- USER-INPUT: second sample has at least two observations
    (hn : 2 ≤ n)
    -- USER-INPUT: block-normalized contrast weights
    (hw : IsContrastWeight W)
    -- USER-INPUT: joint independence of both samples
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of the observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: common law within each group
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: measurable kernel sections
    (hφ : Measurable (kernelFun H))
    -- USER-INPUT: finite expected first-law diagonal
    (hP : Integrable (fun x => scalarKernel H x x) P)
    -- USER-INPUT: finite expected second-law diagonal
    (hQ : Integrable (fun x => scalarKernel H x x) Q) :
    Var[mmdSqEstimator H Z; ν] ≤
      Var[weightedKernelStatistic H W Z; ν] := by
  rw [variance_weightedKernelStatistic_eq hm hn hw hi hz hlaw hφ hP hQ]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

/-- The minimizing weight array is unique exactly when independent centered features
from opposite groups have strictly positive squared interaction on average. -/
theorem mmdSqEstimator_unique_iff
    -- USER-INPUT: first sample has at least two observations
    (hm : 2 ≤ m)
    -- USER-INPUT: second sample has at least two observations
    (hn : 2 ≤ n)
    -- USER-INPUT: joint independence of both samples
    (hi : iIndepFun Z ν)
    -- USER-INPUT: measurability of the observations
    (hz : ∀ i, Measurable (Z i))
    -- USER-INPUT: common law within each group
    (hlaw : ∀ i, ν.map (Z i) = sampleGroup P Q i)
    -- USER-INPUT: measurable kernel sections
    (hφ : Measurable (kernelFun H))
    -- USER-INPUT: finite expected first-law diagonal
    (hP : Integrable (fun x => scalarKernel H x x) P)
    -- USER-INPUT: finite expected second-law diagonal
    (hQ : Integrable (fun x => scalarKernel H x x) Q) :
    (∀ W : TwoSampleIndex m n → TwoSampleIndex m n → ℝ,
      IsContrastWeight W →
      Var[weightedKernelStatistic H W Z; ν] =
        Var[mmdSqEstimator H Z; ν] →
      W = allPairsWeight m n) ↔
      0 < interactionMoment (kernelFun H) P Q := by
  have hp := kernelFun_memLp_two hφ.aestronglyMeasurable hP
  have hq := kernelFun_memLp_two hφ.aestronglyMeasurable hQ
  simp only [mmdSqEstimator, weighted_eq_feature]
  exact feature_unique_iff hm hn hi hz hlaw hφ hp hq

end Statistic

end StatLean.NonparametricStatistics
