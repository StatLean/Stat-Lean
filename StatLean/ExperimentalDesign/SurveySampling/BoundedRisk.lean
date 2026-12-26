import StatLean.ExperimentalDesign.SurveySampling.HorvitzThompson

/-!
# Unbiased estimation of a bounded population total

A sampling design is fixed. Every response lies in a known interval. How small
can a common risk bound be, if an estimator must see only sampled responses and
must be unbiased throughout the box?

* The uniform average of the squared error at the vertices splits into a term
  fixed by the marginal inclusion probabilities and a squared discrepancy from
  the centered Horvitz–Thompson rule.
* A stronger lower bound uses the **average of the root mean squared errors**
  of that rule. It detects dependence between pairs of varying units.
* The marginal bound is attainable exactly when those pairs have independent
  inclusion indicators. Fixed coordinates impose no pairwise condition.

See P. M. Aronow and P. Lopatto, *Minimax unbiased estimation for finite populations
with bounded outcomes*, arXiv:2605.20572v1, Theorems 1–2 and Propositions 4 and 6.
We use a cross term identity to obtain the decomposition and the root bound.
All risk comparisons are pointwise or over finite sets of vertices.
-/

namespace StatLean.ExperimentalDesign

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- On every sample of positive probability the rule uses only sampled responses.
Its design expectation equals the population total throughout the prescribed box. -/
def IsUnbiasedSurveyTotal (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) : Prop :=
  (∀ s ∈ D.support, ∀ y z, (∀ i ∈ s, y i = z i) → T y s = T z s) ∧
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

/-- Pairwise independence of the inclusion indicators for coordinates with
nonzero interval width. -/
def VaryingPairsIndependent (D : SamplingDesign U) (r : U → ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < r i → 0 < r j →
    pairInclusionProb D i j = inclusionProb D i * inclusionProb D j

private lemma centered_mean (D : SamplingDesign U) (c y : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) :
    pmfExpect D (centeredHT D c y) = populationTotal y := by
  unfold centeredHT
  rw [pmfExpect_add, horvitzThompson_unbiased D _ hp, pmfExpect_const]
  simp [populationTotal, Finset.sum_sub_distrib]

/-- The centered rule is observable and unbiased, including at degenerate boxes. -/
theorem isUnbiasedSurveyTotal_centeredHT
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
theorem surveyRisk_centeredHT_vertices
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
theorem surveyRisk_vertex_decomposition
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

private lemma survey_max_ge_mean {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, pmfExpect (PMF.uniform ι) f ≤ f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, (pmfExpect_mono _ (g := fun _ => f i) fun j => hi j (Finset.mem_univ j)).trans_eq
    (pmfExpect_const _ _)⟩

/-- The lower bound is witnessed at an actual vertex, even if the rule has
unbounded risk on the whole box. -/
theorem exists_vertex_surveyRisk_ge
    (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Nonnegative radii allow fixed responses.
    (hr : ∀ i, 0 ≤ r i)
    -- USER-INPUT: Observable and unbiased on the box.
    (hT : IsUnbiasedSurveyTotal D c r T) :
    ∃ x, surveyRiskFloor D r ≤
      surveyRisk D T (surveyVertex c r x) := by
  obtain ⟨x, hx⟩ := survey_max_ge_mean (fun x => surveyRisk D T (surveyVertex c r x))
  rw [surveyRisk_vertex_decomposition D c r T hp hr hT] at hx
  exact ⟨x, le_trans (le_add_of_nonneg_right (pmfExpect_nonneg _ fun _ =>
    pmfExpect_nonneg _ fun _ => sq_nonneg _)) hx⟩

private lemma expect_zero_at {ι : Type*} [Fintype ι] (p : PMF ι)
    {g : ι → ℝ} (hg : ∀ t, 0 ≤ g t) (he : pmfExpect p g = 0)
    (t : ι) (ht : t ∈ p.support) : g t = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (ENNReal.toReal_nonneg (a := p k)) (hg k))).mp he t (Finset.mem_univ _)
  exact (mul_eq_zero.mp h0).resolve_left
    (ENNReal.toReal_pos ((p.mem_support_iff t).mp ht) (p.apply_ne_top t)).ne'

/-- At the marginal bound there is no freedom left at the vertices. The hypothesis
only constrains the average vertex risk. -/
theorem eq_centeredHT_at_vertices
    (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Nonnegative radii allow fixed responses.
    (hr : ∀ i, 0 ≤ r i)
    -- USER-INPUT: Observable and unbiased on the box.
    (hT : IsUnbiasedSurveyTotal D c r T)
    -- USER-INPUT: Mean vertex risk is at most the floor.
    (h : pmfExpect (PMF.uniform (U → Bool)) (fun x =>
      surveyRisk D T (surveyVertex c r x)) ≤
        surveyRiskFloor D r)
    (x : U → Bool) (s : Finset U)
    -- USER-INPUT: The sample has positive probability.
    (hs : s ∈ D.support) :
    T (surveyVertex c r x) s =
      centeredHT D c (surveyVertex c r x) s := by
  rw [surveyRisk_vertex_decomposition D c r T hp hr hT] at h
  let g := fun u t => (T (surveyVertex c r u) t - centeredHT D c (surveyVertex c r u) t) ^ 2
  let p := PMF.uniform (U → Bool)
  have h0 (u) : 0 ≤ pmfExpect D (g u) := pmfExpect_nonneg _ fun _ => sq_nonneg _
  have he : pmfExpect p (fun u => pmfExpect D (g u)) = 0 := by
    apply le_antisymm _ (pmfExpect_nonneg _ h0)
    change surveyRiskFloor D r + pmfExpect p (fun u => pmfExpect D (g u)) ≤ _ at h
    linarith only [h]
  have hx := expect_zero_at p h0 he x (by simp [p])
  have hh := expect_zero_at D (g := g x) (fun _ => sq_nonneg _) hx s hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)

/-- Any unbiased rule that does at least as well as the centered rule throughout
the response box agrees with it on every possible sample. -/
theorem centeredHT_admissible
    (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Observable and unbiased on the box.
    (hT : IsUnbiasedSurveyTotal D c r T)
    -- USER-INPUT: No higher risk anywhere in the box.
    (h : ∀ y : U → ℝ, (∀ i, |y i - c i| ≤ r i) →
      surveyRisk D T y ≤ surveyRisk D (centeredHT D c) y)
    (y : U → ℝ)
    -- USER-INPUT: The given response lies in the box.
    (hy : ∀ i, |y i - c i| ≤ r i)
    (s : Finset U)
    -- USER-INPUT: The sample has positive probability.
    (hs : s ∈ D.support) :
    T y s = centeredHT D c y s := by
  let t := fun i => |y i - c i|
  have ht : ∀ i, 0 ≤ t i := fun _ => abs_nonneg _
  have hsub : IsUnbiasedSurveyTotal D c t T :=
    ⟨hT.1, fun v hv => hT.2 v fun i => (hv i).trans (hy i)⟩
  let x := fun i => decide (c i ≤ y i)
  have hx : surveyVertex c t x = y := by
    funext i
    by_cases hi : c i ≤ y i
    · simp [surveyVertex, t, x, hi, abs_of_nonneg (sub_nonneg.mpr hi)]
    · simp [surveyVertex, t, x, hi, abs_of_neg (sub_neg.mpr (lt_of_not_ge hi))]
  have hav : pmfExpect (PMF.uniform (U → Bool)) (fun u =>
      surveyRisk D T (surveyVertex c t u)) ≤ surveyRiskFloor D t := by
    rw [← surveyRisk_centeredHT_vertices D c t hp]
    exact pmfExpect_mono _ fun u =>
      h _ fun i => (vertex_mem c t ht u i).trans (hy i)
  simpa only [hx] using eq_centeredHT_at_vertices D c t T hp ht hsub hav x s hs

omit [DecidableEq U] in
private lemma survey_nonneg (D : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ)
    (y : U → ℝ) : 0 ≤ surveyRisk D T y :=
  pmfExpect_nonneg D fun _ => sq_nonneg _

private lemma expect_product_bound {ι : Type*} [Fintype ι] (p : PMF ι) (f g : ι → ℝ) :
    pmfExpect p (fun t => f t * g t) ≤
      Real.sqrt (pmfExpect p (fun t => f t ^ 2)) *
        Real.sqrt (pmfExpect p (fun t => g t ^ 2)) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun t => Real.sqrt (p t).toReal * f t) (fun t => Real.sqrt (p t).toReal * g t)
  have he (t : ι) : Real.sqrt (p t).toReal * f t * (Real.sqrt (p t).toReal * g t) =
      (p t).toReal * (f t * g t) := by
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt ENNReal.toReal_nonneg]
  simp only [he, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at h
  exact h

/-- A common risk bound must account for the variation of the centered rule's
standard errors across vertices. This version requires no division. -/
theorem surveyRiskFloor_le_sqrt_mul_surveyRootMean
    (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Nonnegative radii allow fixed responses.
    (hr : ∀ i, 0 ≤ r i)
    -- USER-INPUT: Observable and unbiased on the box.
    (hT : IsUnbiasedSurveyTotal D c r T)
    (B : ℝ)
    -- USER-INPUT: B bounds the risk at every vertex.
    (hB : ∀ x, surveyRisk D T (surveyVertex c r x) ≤ B) :
    surveyRiskFloor D r ≤ Real.sqrt B * surveyRootMean D c r := by
  let M := centeredHT D c
  let g := fun y s => (T y s - populationTotal y) * (M y s - populationTotal y)
  have split (y : U → ℝ) : pmfExpect D (g y) = surveyRisk D M y +
      pmfExpect D (fun s => (M y s - populationTotal y) * (T y s - M y s)) := by
    rw [surveyRisk, ← pmfExpect_add]
    congr 1
    funext s
    dsimp only [g]
    ring
  have ht : pmfExpect (PMF.uniform (U → Bool)) (fun x =>
      pmfExpect D (g (surveyVertex c r x))) = surveyRiskFloor D r := by
    simp_rw [split]
    unfold M
    rw [pmfExpect_add, surveyRisk_centeredHT_vertices D c r hp,
      vertex_orthogonal D c r T hp hr hT, add_zero]
  rw [← ht, surveyRootMean, ← pmfExpect_smul]
  apply pmfExpect_mono
  intro x
  let y := surveyVertex c r x
  exact (expect_product_bound D (fun s => T y s - populationTotal y)
    (fun s => M y s - populationTotal y)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB x)) (Real.sqrt_nonneg _))

/-- The squared version gives a lower bound on the maximum of the finitely
many vertex risks of the competing rule. -/
theorem exists_vertex_surveyRisk_mul_ge
    (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Nonnegative radii allow fixed responses.
    (hr : ∀ i, 0 ≤ r i)
    -- USER-INPUT: Observable and unbiased on the box.
    (hT : IsUnbiasedSurveyTotal D c r T) :
    ∃ x, surveyRiskFloor D r ^ 2 ≤
      surveyRisk D T (surveyVertex c r x) *
        surveyRootMean D c r ^ 2 := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ
    (fun x => surveyRisk D T (surveyVertex c r x)) Finset.univ_nonempty
  have h := surveyRiskFloor_le_sqrt_mul_surveyRootMean D c r T hp hr hT _
    (fun u => hx u (Finset.mem_univ u))
  have hl : 0 ≤ surveyRiskFloor D r := by
    rw [← surveyRisk_centeredHT_vertices D c r hp]
    exact pmfExpect_nonneg _ fun _ => survey_nonneg D _ _
  have hh := (sq_le_sq₀ hl (hl.trans h)).mpr h
  rw [mul_pow, Real.sq_sqrt (survey_nonneg D _ _)] at hh
  exact ⟨x, hh⟩

private lemma root_dispersion (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) :
    pmfVar (PMF.uniform (U → Bool)) (fun x =>
      Real.sqrt (surveyRisk D (centeredHT D c) (surveyVertex c r x))) =
        surveyRiskFloor D r - surveyRootMean D c r ^ 2 := by
  rw [pmfVar_eq_expect_sq_sub_sq]
  simp_rw [fun y => Real.sq_sqrt (survey_nonneg D (centeredHT D c) y)]
  rw [surveyRisk_centeredHT_vertices D c r hp]
  rfl

/-- Averaging standard errors before squaring never increases the marginal bound. -/
theorem surveyRootMean_sq_le
    (D : SamplingDesign U) (c r : U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i) :
    surveyRootMean D c r ^ 2 ≤ surveyRiskFloor D r := by
  rw [← sub_nonneg, ← root_dispersion D c r hp]
  exact pmfVar_nonneg _ _

private lemma vertices_constant_of_root (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i)
    (ha : surveyRootMean D c r ^ 2 = surveyRiskFloor D r) (x : U → Bool) :
    surveyRisk D (centeredHT D c) (surveyVertex c r x) = surveyRiskFloor D r := by
  have h := root_dispersion D c r hp
  rw [ha, sub_self] at h
  have hx := expect_zero_at _ (fun _ => sq_nonneg _) h x (by simp)
  have he : Real.sqrt (surveyRisk D (centeredHT D c) (surveyVertex c r x)) =
      surveyRootMean D c r := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  rw [← ha, ← he, Real.sq_sqrt (survey_nonneg D _ _)]

private lemma independent_of_constant (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i)
    (h : ∀ x, surveyRisk D (centeredHT D c) (surveyVertex c r x) =
      surveyRiskFloor D r) :
    VaryingPairsIndependent D r := by
  intro i j hij hi hj
  let a := fun k l => (pairInclusionProb D k l - inclusionProb D k * inclusionProb D l) /
    (inclusionProb D k * inclusionProb D l)
  let mask := fun (p q : Bool) (k : U) => if k = i then p else if k = j then q else true
  let v := fun p q => surveyVertex c r (mask p q) - c
  let f := fun p q k l => a k l * (v p q k * v p q l)
  have hs (p q : Bool) : ∑ k, ∑ l, f p q k l = surveyRiskFloor D r := by
    rw [← h (mask p q)]
    exact (centered_risk D c _ hp).symm
  let d := fun k l => f true true k l + f false false k l -
    f true false k l - f false true k l
  have zero : ∑ k, ∑ l, d k l = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]
    ring
  have loc (k : U) : k = i ∨ k = j ∨ k ≠ i ∧ k ≠ j := by tauto
  have calc_d (k l : U) :
      d k l =
        (if k = i then if l = j then 4 * a i j * r i * r j else 0 else 0) +
        (if k = j then if l = i then 4 * a j i * r j * r i else 0 else 0) := by
    have hji := Ne.symm hij
    rcases loc k with hk | hk | ⟨hk, hk'⟩ <;> rcases loc l with hl | hl | ⟨hl, hl'⟩
    all_goals simp [d, f, v, surveyVertex, mask, *]
    all_goals ring
  have sym : a j i = a i j := by
    unfold a
    rw [pairInclusionProb_comm D j i, mul_comm (inclusionProb D j)]
  simp only [calc_d, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
    Finset.sum_const_zero, Finset.mem_univ, ite_true] at zero
  rw [sym] at zero
  have he : a i j * (r i * r j) = 0 := by linarith only [zero]
  have he' := (mul_eq_zero.mp he).resolve_right (mul_pos hi hj).ne'
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he').resolve_right (mul_pos (hp i) (hp j)).ne')

private lemma risk_of_independent (D : SamplingDesign U) (c r y : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hi : VaryingPairsIndependent D r)
    (hy : ∀ i, |y i - c i| ≤ r i) :
    surveyRisk D (centeredHT D c) y = surveyRiskFloor D (y - c) := by
  rw [centered_risk D c y hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have pos (k : U) (hk : (y - c) k ≠ 0) : 0 < r k :=
    (abs_pos.mpr hk).trans_le (hy k)
  rw [Finset.sum_eq_single i]
  · rw [← pow_two ((y - c) i)]
    exact diagonal_term D (y - c) i (hp i)
  · intro j _ hji
    by_cases h : (y - c) i = 0
    · simp [h]
    by_cases h' : (y - c) j = 0
    · simp [h']
    rw [hi i j (Ne.symm hji) (pos i h) (pos j h'), sub_self, zero_div, zero_mul]
  · simp

/-- Pairwise independence on just the varying coordinates lets the centered
rule attain the marginal guarantee over the entire box. -/
theorem surveyRisk_centeredHT_le
    (D : SamplingDesign U) (c r : U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Varying units are pairwise independent.
    (hi : VaryingPairsIndependent D r)
    (y : U → ℝ)
    -- USER-INPUT: Every response is in its interval.
    (hy : ∀ i, |y i - c i| ≤ r i) :
    surveyRisk D (centeredHT D c) y ≤ surveyRiskFloor D r := by
  rw [risk_of_independent D c r y hp hi hy]
  refine Finset.sum_le_sum fun i _ => ?_
  apply div_le_div_of_nonneg_right _ (hp i).le
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (inclusionProb_le_one D i))
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hy i))).mpr (hy i)

private lemma vertices_of_independent (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    (hi : VaryingPairsIndependent D r) (x : U → Bool) :
    surveyRisk D (centeredHT D c) (surveyVertex c r x) = surveyRiskFloor D r := by
  rw [risk_of_independent D c r _ hp hi (vertex_mem c r hr x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : x i <;> simp [surveyVertex, h]

/-- The root bound loses no strength relative to the marginal bound. Equality
between the two scales detects exactly which inclusion indicators must be independent. -/
theorem surveyRootMean_sq_eq_iff
    (D : SamplingDesign U) (c r : U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Nonnegative radii allow fixed responses.
    (hr : ∀ i, 0 ≤ r i) :
    surveyRootMean D c r ^ 2 = surveyRiskFloor D r ↔
      VaryingPairsIndependent D r := by
  refine ⟨fun h => independent_of_constant D c r hp
    (vertices_constant_of_root D c r hp h), ?_⟩
  intro hi
  have h := root_dispersion D c r hp
  simp_rw [vertices_of_independent D c r hp hr hi] at h
  rw [pmfVar_const] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- Dependence between two varying units forces a quantitative gap for
every observable unbiased rule. There is a vertex witnessing the improved bound. -/
theorem surveyRisk_gap_of_not_independent
    (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Nonnegative radii allow fixed responses.
    (hr : ∀ i, 0 ≤ r i)
    -- USER-INPUT: Observable and unbiased on the box.
    (hT : IsUnbiasedSurveyTotal D c r T)
    -- USER-INPUT: Some varying pair fails independence.
    (hi : ¬VaryingPairsIndependent D r) :
    surveyRiskFloor D r <
      surveyRiskFloor D r ^ 2 / surveyRootMean D c r ^ 2 ∧
      ∃ x, surveyRiskFloor D r ^ 2 / surveyRootMean D c r ^ 2 ≤
        surveyRisk D T (surveyVertex c r x) := by
  have ht := lt_of_le_of_ne (surveyRootMean_sq_le D c r hp)
    (mt (surveyRootMean_sq_eq_iff D c r hp hr).mp hi)
  have hl := lt_of_le_of_lt (sq_nonneg _) ht
  obtain ⟨x, hx⟩ := exists_vertex_surveyRisk_mul_ge D c r T hp hr hT
  have ha : 0 < surveyRootMean D c r ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro hz
    rw [← hz, mul_zero] at hx
    exact (not_lt_of_ge hx) (pow_pos hl 2)
  refine ⟨(lt_div_iff₀ ha).mpr ?_, x, (div_le_iff₀ ha).mpr hx⟩
  rw [pow_two (surveyRiskFloor D r)]
  exact mul_lt_mul_of_pos_left ht hl

/-- Among all observable unbiased rules the marginal risk bound is attainable
if and only if the varying units have pairwise independent inclusion indicators. -/
theorem exists_unbiased_surveyRisk_le_iff
    (D : SamplingDesign U) (c r : U → ℝ)
    -- USER-INPUT: Every unit can be observed.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Nonnegative radii allow fixed responses.
    (hr : ∀ i, 0 ≤ r i) :
    (∃ T, IsUnbiasedSurveyTotal D c r T ∧
      ∀ y : U → ℝ, (∀ i, |y i - c i| ≤ r i) →
        surveyRisk D T y ≤ surveyRiskFloor D r) ↔
      VaryingPairsIndependent D r := by
  constructor
  · rintro ⟨T, hT, h⟩
    by_contra hi
    obtain ⟨hlt, x, hx⟩ := surveyRisk_gap_of_not_independent D c r T hp hr hT hi
    exact hlt.not_ge (hx.trans (h _ (vertex_mem c r hr x)))
  · intro hi
    exact ⟨centeredHT D c, isUnbiasedSurveyTotal_centeredHT D c r hp,
      surveyRisk_centeredHT_le D c r hp hi⟩

end StatLean.ExperimentalDesign
