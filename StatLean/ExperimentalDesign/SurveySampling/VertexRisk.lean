import StatLean.ExperimentalDesign.Core.SampleObservation
import StatLean.ExperimentalDesign.SurveySampling.HorvitzThompson

/-!
# Vertex risk for an unbiased estimator of a bounded total

Average the squared error over endpoint choices for the population responses.
The result splits into the risk of the centered Horvitz–Thompson rule and
the expected squared distance from that rule. The cross term vanishes.
See Aronow and Lopatto, arXiv:2605.20572v1, Theorem 1 for the marginal bound.
We use the identity below to study equality in a stronger bound.
-/

namespace StatLean.ExperimentalDesign

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- On every sample of positive probability the rule uses only sampled responses.
Its design expectation equals the population total throughout the prescribed box. -/
def IsUnbiasedSurveyTotal (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) : Prop :=
  IsSampleObservable D T ∧
    ∀ y : U → ℝ, (∀ i, |y i - c i| ≤ r i) → pmfExpect D (T y) = populationTotal y

/-- Estimate the residual total by inverse inclusion weighting, then add the
known total of the centers. -/
noncomputable def centeredHT (D : SamplingDesign U) (c y : U → ℝ) (s : Finset U) : ℝ :=
  horvitzThompson D (y - c) s + populationTotal c

/-- Design mean squared error for estimating the finite-population total. -/
noncomputable def surveyRisk (D : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ)
    (y : U → ℝ) : ℝ :=
  pmfExpect D fun s => (T y s - populationTotal y) ^ 2

/-- Marginal lower bound for the worst risk of any unbiased rule. -/
noncomputable def surveyRiskFloor (D : SamplingDesign U) (r : U → ℝ) : ℝ :=
  ∑ i, r i ^ 2 * (1 - inclusionProb D i) / inclusionProb D i

/-- The response vector at one choice of endpoints. A fixed coordinate
takes the same value under either choice. -/
def surveyVertex (c r : U → ℝ) (x : U → Bool) (i : U) : ℝ :=
  c i + if x i then r i else -r i

/-- Take the root at each vertex before averaging over endpoint choices. -/
noncomputable def surveyRootMean (D : SamplingDesign U) (c r : U → ℝ) : ℝ :=
  pmfExpect (PMF.uniform (U → Bool)) fun x =>
    Real.sqrt (surveyRisk D (centeredHT D c) (surveyVertex c r x))

private lemma centered_mean (D : SamplingDesign U) (c y : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) :
    pmfExpect D (centeredHT D c y) = populationTotal y := by
  unfold centeredHT
  rw [pmfExpect_add, horvitzThompson_unbiased D _ hp, pmfExpect_const]
  simp [populationTotal, Finset.sum_sub_distrib]

/-- The centered rule is observable and unbiased, including at degenerate boxes. -/
lemma isUnbiasedSurveyTotal_centeredHT
    (D : SamplingDesign U) (c r : U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i) :
    IsUnbiasedSurveyTotal D c r (centeredHT D c) := by
  refine ⟨?_, fun y _ => centered_mean D c y hp⟩
  intro s _ y z h
  unfold centeredHT horvitzThompson
  congr 1
  exact Finset.sum_congr rfl fun i hi => by simp only [Pi.sub_apply, h i hi]

omit [Fintype U] [DecidableEq U] in
private lemma vertex_mem (c r : U → ℝ) (hr : ∀ i, 0 ≤ r i) (x : U → Bool) :
    ∀ i, |surveyVertex c r x i - c i| ≤ r i := by
  intro i
  cases h : x i <;> simp [surveyVertex, h, abs_of_nonneg (hr i)]

/-- Toggle a single choice of endpoint while keeping the other labels fixed. -/
private def toggleUnit (i : U) : (U → Bool) ≃ (U → Bool) :=
  let f := fun x : U → Bool => Function.update x i (!x i)
  have h : Function.Involutive f := by
    intro x
    funext j
    by_cases hji : j = i
    · subst j
      simp [f]
    · simp [f, hji]
  ⟨f, f, h, h⟩

omit [Fintype U] in
private lemma toggle_same (i : U) (x : U → Bool) :
    toggleUnit i x i = (!x i) := by simp [toggleUnit]

omit [Fintype U] in
private lemma toggle_other {i j : U} (h : j ≠ i) (x : U → Bool) :
    toggleUnit i x j = x j := by simp [toggleUnit, h]

omit [Fintype U] in
private lemma residual_toggle (c r : U → ℝ) (i : U) (x : U → Bool) :
    (surveyVertex c r (toggleUnit i x) - c) i = -(surveyVertex c r x - c) i := by
  cases h : x i <;> simp [surveyVertex, toggle_same, h]

private lemma odd_mean (i : U) (f : (U → Bool) → ℝ)
    (h : ∀ x, f (toggleUnit i x) = -f x) :
    pmfExpect (PMF.uniform (U → Bool)) f = 0 := by
  have e := (toggleUnit i).sum_comp f
  simp_rw [h, Finset.sum_neg_distrib] at e
  rw [pmfExpect_uniformOfFintype, show (∑ x, f x) = 0 by linarith only [e], mul_zero]

private lemma vertex_product (c r : U → ℝ) (i j : U) :
    pmfExpect (PMF.uniform (U → Bool)) (fun x =>
      (surveyVertex c r x - c) i * (surveyVertex c r x - c) j) =
      if i = j then r i ^ 2 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ← pmfExpect_const (PMF.uniform (U → Bool)) (r i ^ 2)]
    congr 1
    funext x
    cases h : x i <;> simp [surveyVertex, h, pow_two]
  rw [ite_eq_right hij]
  apply odd_mean i
  intro x
  rw [residual_toggle, neg_mul]
  simp only [Pi.sub_apply, surveyVertex, toggle_other (Ne.symm hij) x]

private lemma centered_risk (D : SamplingDesign U) (c y : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) :
    surveyRisk D (centeredHT D c) y =
      ∑ i, ∑ j, (pairInclusionProb D i j - inclusionProb D i * inclusionProb D j) /
        (inclusionProb D i * inclusionProb D j) * ((y - c) i * (y - c) j) := by
  have hv : surveyRisk D (centeredHT D c) y = pmfVar D (centeredHT D c y) := by
    rw [pmfVar, centered_mean D c y hp]
    rfl
  rw [hv]
  unfold centeredHT
  rw [pmfVar_add_const, horvitzThompson_variance D _ hp]

private lemma diagonal_term (D : SamplingDesign U) (r : U → ℝ) (i : U)
    (hp : 0 < inclusionProb D i) :
    (pairInclusionProb D i i - inclusionProb D i * inclusionProb D i) /
        (inclusionProb D i * inclusionProb D i) * r i ^ 2 =
      r i ^ 2 * (1 - inclusionProb D i) / inclusionProb D i := by
  rw [pairInclusionProb_self]
  field_simp

/-- The average vertex risk of the centered rule depends only on the radii and
first-order inclusion probabilities. -/
lemma surveyRisk_centeredHT_vertices
    (D : SamplingDesign U) (c r : U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i) :
    pmfExpect (PMF.uniform (U → Bool)) (fun x =>
      surveyRisk D (centeredHT D c) (surveyVertex c r x)) =
      surveyRiskFloor D r := by
  simp_rw [fun y => centered_risk D c y hp]
  let a := fun i j => (pairInclusionProb D i j - inclusionProb D i * inclusionProb D j) /
    (inclusionProb D i * inclusionProb D j)
  let v := fun x => surveyVertex c r x - c
  rw [pmfExpect_sum _ _ (fun i x => ∑ j, a i j * (v x i * v x j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pmfExpect_sum _ _ (fun j x => a i j * (v x i * v x j))]
  simp only [v, pmfExpect_smul, vertex_product, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact diagonal_term D r i (hp i)

private lemma vertex_orthogonal (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (hp : ∀ i, 0 < inclusionProb D i)
    (hr : ∀ i, 0 ≤ r i) (hT : IsUnbiasedSurveyTotal D c r T) :
    pmfExpect (PMF.uniform (U → Bool)) (fun x => pmfExpect D fun s =>
      (centeredHT D c (surveyVertex c r x) s - populationTotal (surveyVertex c r x)) *
        (T (surveyVertex c r x) s - centeredHT D c (surveyVertex c r x) s)) = 0 := by
  let y := surveyVertex c r
  let M := centeredHT D c
  let z := fun x s => T (y x) s - M (y x) s
  let v := fun x i => (y x - c) i / inclusionProb D i
  let f := fun i x s => (inclusionIndicator i s - 1) * v x i * z x s
  have hz (x : U → Bool) : pmfExpect D (z x) = 0 := by
    unfold z M
    rw [pmfExpect_sub, hT.2 _ (vertex_mem c r hr x), centered_mean D _ _ hp, sub_self]
  have split_mean (x : U → Bool) :
      pmfExpect D (fun s => (M (y x) s - populationTotal (y x)) * z x s) =
        ∑ i, pmfExpect D (f i x) := by
    let a := populationTotal c - populationTotal (y x) + ∑ i, v x i
    have expand : (fun s => (M (y x) s - populationTotal (y x)) * z x s) =
        fun s => (∑ i, f i x s) + a * z x s := by
      funext s
      have h : horvitzThompson D (y x - c) s =
          (∑ i, (inclusionIndicator i s - 1) * v x i) + ∑ i, v x i := by
        rw [horvitzThompson_eq_sum_indicator, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp [v]; ring
      dsimp only [M, centeredHT, a, f]
      rw [h, ← Finset.sum_mul]
      ring
    rw [expand, pmfExpect_add, pmfExpect_smul, hz, mul_zero, add_zero,
      pmfExpect_sum _ _ (fun i s => f i x s)]
  change pmfExpect (PMF.uniform (U → Bool)) (fun x => pmfExpect D fun s =>
    (M (y x) s - populationTotal (y x)) * z x s) = 0
  simp_rw [split_mean]
  rw [pmfExpect_sum _ _ (fun i x => pmfExpect D (f i x))]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold pmfExpect
  rw [show (∑ x, ((PMF.uniform (U → Bool)) x).toReal *
      ∑ s, (D s).toReal * f i x s) =
        ∑ s, pmfExpect (PMF.uniform (U → Bool)) (fun x => (D s).toReal * f i x s) by
          simp only [pmfExpect, Finset.mul_sum]
          rw [Finset.sum_comm]]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s ∈ D.support
  · by_cases hi : i ∈ s
    · simp [f, inclusionIndicator, hi, pmfExpect_const]
    have hz' (x : U → Bool) : z (toggleUnit i x) s = z x s := by
      have he : ∀ j ∈ s, y (toggleUnit i x) j = y x j := by
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp only [y, surveyVertex, toggle_other hji]
      exact congrArg₂ (· - ·) (hT.1 s hs _ _ he)
        ((isUnbiasedSurveyTotal_centeredHT D c r hp).1 s hs _ _ he)
    apply odd_mean i
    intro x
    dsimp only [f, v]
    rw [hz', show (y (toggleUnit i x) - c) i = -(y x - c) i from
      residual_toggle c r i x]
    ring
  simp [(D.apply_eq_zero_iff s).mpr hs, pmfExpect_const]

/-- Averaging over the vertices gives an exact squared-discrepancy decomposition
for **any** observable unbiased rule. No linearity of the rule is required. -/
lemma surveyRisk_vertex_decomposition
    (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Nonnegative radii allow fixed responses.
    (hr : ∀ i, 0 ≤ r i)
    -- USER-INPUT: Observable and unbiased on the box.
    (hT : IsUnbiasedSurveyTotal D c r T) :
    pmfExpect (PMF.uniform (U → Bool)) (fun x =>
      surveyRisk D T (surveyVertex c r x)) =
        surveyRiskFloor D r +
          pmfExpect (PMF.uniform (U → Bool)) (fun x =>
            pmfExpect D fun s =>
              (T (surveyVertex c r x) s -
                centeredHT D c (surveyVertex c r x) s) ^ 2) := by
  have expand (y : U → ℝ) :
      surveyRisk D T y = surveyRisk D (centeredHT D c) y +
        (2 * pmfExpect D (fun s => (centeredHT D c y s - populationTotal y) *
          (T y s - centeredHT D c y s)) +
          pmfExpect D (fun s => (T y s - centeredHT D c y s) ^ 2)) := by
    unfold surveyRisk
    rw [← pmfExpect_smul, ← pmfExpect_add, ← pmfExpect_add]
    congr 1
    funext s
    ring
  simp_rw [expand]
  rw [pmfExpect_add, surveyRisk_centeredHT_vertices D c r hp, pmfExpect_add,
    pmfExpect_smul, vertex_orthogonal D c r T hp hr hT, mul_zero, zero_add]

end StatLean.ExperimentalDesign
