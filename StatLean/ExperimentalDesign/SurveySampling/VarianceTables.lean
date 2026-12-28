import StatLean.ExperimentalDesign.ForMathlib.PMFSupport
import StatLean.ExperimentalDesign.Core.SampleObservation
import StatLean.ExperimentalDesign.SurveySampling.HorvitzThompson

/-!
# A finite test for a bias interval on a response box

A correction to the centered variance estimate can be tested at the vertices.
Interpolation preserves observability. A finite dual test determines whether a
single rule has bias in a prescribed interval for every response in the box.

Aronow and Samii (2013), *Survey Methodology* 39, 231–241, Proposition 1, give the
uncentered bias formula. For design compatibility of quadratic forms, see Harshaw,
Middleton and Sävje, arXiv:2112.01709v3, Proposition 1 and Section S7.4.
We derive the quantitative box results below. We bound bias in expectation, with
no claim about the variance of a rule or its sign on individual samples.
-/

namespace StatLean.ExperimentalDesign

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Design bias of a rule estimating the variance of the Horvitz–Thompson total. -/
noncomputable def htVarianceBias (D : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ)
    (y : U → ℝ) : ℝ :=
  pmfExpect D (T y) - pmfVar D (horvitzThompson D y)

/-- Sum of response products over missing **ordered** pairs. -/
noncomputable def missingPairSum (D : SamplingDesign U) (v : U → ℝ) : ℝ :=
  ∑ i, ∑ j, if pairInclusionProb D i j = 0 then v i * v j else 0

/-- Center at the known vector `c`. Estimate the square of the residual total using
all observable pairs, including the diagonal, and subtract the resulting estimate
of the squared total from the square of the total estimator. -/
noncomputable def htVarianceEstimate (D : SamplingDesign U) (c y : U → ℝ)
    (s : Finset U) : ℝ :=
  horvitzThompson D y s ^ 2 - populationTotal c ^ 2 -
    2 * populationTotal c * horvitzThompson D (y - c) s -
    ∑ i ∈ s, ∑ j ∈ s, if pairInclusionProb D i j = 0 then 0
      else (y - c) i * (y - c) j / pairInclusionProb D i j

private lemma ht_agree (D : SamplingDesign U) {y z : U → ℝ} {s : Finset U}
    (h : ∀ i ∈ s, y i = z i) :
    horvitzThompson D y s = horvitzThompson D z s :=
  Finset.sum_congr rfl fun i hi => by rw [h i hi]

/-- The centered variance estimate uses only sampled responses. -/
lemma isSampleObservable_htVarianceEstimate
    (D : SamplingDesign U) (c : U → ℝ) :
    IsSampleObservable D (htVarianceEstimate D c) := by
  intro s _ y z h
  have hv : ∀ i ∈ s, (y - c) i = (z - c) i := fun i hi => by
    simp only [Pi.sub_apply, h i hi]
  unfold htVarianceEstimate
  rw [ht_agree D h, ht_agree D hv]
  congr 1
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
    rw [hv i hi, hv j hj]

private lemma expect_pair_sum (D : SamplingDesign U) (w : U → U → ℝ) :
    pmfExpect D (fun s => ∑ i ∈ s, ∑ j ∈ s, w i j) =
      ∑ i, ∑ j, w i j * pairInclusionProb D i j := by
  have h : (fun s => ∑ i ∈ s, ∑ j ∈ s, w i j) = fun s =>
      ∑ i, ∑ j, w i j * (inclusionIndicator i s * inclusionIndicator j s) := by
    funext s
    rw [sum_sample_eq_sum_indicator]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_sample_eq_sum_indicator, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h, pmfExpect_sum, pmfExpect_smul, pairInclusionProb]

private lemma expect_residual_sq (D : SamplingDesign U) (v : U → ℝ) :
    pmfExpect D (fun s => ∑ i ∈ s, ∑ j ∈ s, if pairInclusionProb D i j = 0 then 0
      else v i * v j / pairInclusionProb D i j) =
      populationTotal v ^ 2 - missingPairSum D v := by
  rw [expect_pair_sum, sq, populationTotal, Finset.sum_mul, missingPairSum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : pairInclusionProb D i j = 0
  · simp [h]
  · simp [h]

/-- Exact bias for any center. At center zero this is the missing-pair bias of
Aronow and Samii (2013), Proposition 1. -/
lemma htVarianceBias_estimate
    (D : SamplingDesign U) (c y : U → ℝ)
    -- USER-INPUT: Every unit can be sampled.
    (hp : ∀ i, 0 < inclusionProb D i) :
    htVarianceBias D (htVarianceEstimate D c) y =
      missingPairSum D (y - c) := by
  have h : populationTotal (y - c) = populationTotal y - populationTotal c := by
    simp only [populationTotal, Pi.sub_apply, Finset.sum_sub_distrib]
  unfold htVarianceBias htVarianceEstimate
  rw [pmfVar_eq_expect_sq_sub_sq, horvitzThompson_unbiased D y hp,
    pmfExpect_sub, pmfExpect_sub, pmfExpect_sub, pmfExpect_const, pmfExpect_smul,
    horvitzThompson_unbiased D (y - c) hp, expect_residual_sq, h]
  ring

/-- Weight of missing pairs crossing a cut, counted **once** per unordered pair. -/
noncomputable def missingPairCut (D : SamplingDesign U) (r : U → ℝ) (A : Finset U) : ℝ :=
  ∑ i, ∑ j, if i ∈ A ∧ j ∉ A ∧ pairInclusionProb D i j = 0 then r i * r j else 0

/-- A corner of the centered response box. -/
private def corner (r : U → ℝ) (A : Finset U) (i : U) : ℝ :=
  if i ∈ A then r i else -r i

private lemma missingPairSum_corner (D : SamplingDesign U) (r : U → ℝ) (A : Finset U) :
    missingPairSum D (corner r A) = missingPairSum D r - 4 * missingPairCut D r A := by
  let w := fun i j => if i ∈ A ∧ j ∉ A ∧ pairInclusionProb D i j = 0 then r i * r j else 0
  have h : 4 * missingPairCut D r A = (∑ i, ∑ j, 2 * w i j) + ∑ i, ∑ j, 2 * w j i := by
    rw [Finset.sum_comm (f := fun i j => 2 * w j i)]
    simp only [← Finset.mul_sum]
    change 4 * missingPairCut D r A = 2 * missingPairCut D r A + 2 * missingPairCut D r A
    ring
  rw [h]
  simp only [missingPairSum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    by_cases hij : pairInclusionProb D i j = 0 <;>
    simp [w, corner, hi, hj, pairInclusionProb_comm D j i, hij] <;> ring

private lemma missingPairSum_mix (D : SamplingDesign U) (hp : ∀ i, 0 < inclusionProb D i)
    (v : U → ℝ) (k : U) (l u p : ℝ) (h : v k = (1 - p) * l + p * u) :
    missingPairSum D v = (1 - p) * missingPairSum D (Function.update v k l) +
      p * missingPairSum D (Function.update v k u) := by
  simp only [missingPairSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : pairInclusionProb D i j = 0
  · simp only [hij, ↓reduceIte]
    by_cases hi : i = k
    · subst i
      have hj : j ≠ k := by
        intro hj
        subst j
        exact (hp k).ne' ((pairInclusionProb_self D k).symm.trans hij)
      rw [Function.update_self, Function.update_self, Function.update_of_ne hj,
        Function.update_of_ne hj, h]
      ring
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      by_cases hj : j = k
      · subst j
        rw [Function.update_self, Function.update_self, h]
        ring
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        ring
  · simp [hij]

omit [Fintype U] in
private lemma mix_observable (D : SamplingDesign U) (Q : (U → ℝ) → Finset U → ℝ)
    (hQ : IsSampleObservable D Q) (k : U) (l u : ℝ) (p : ℝ → ℝ) :
    IsSampleObservable D (fun v s =>
      (1 - p (v k)) * Q (Function.update v k l) s + p (v k) * Q (Function.update v k u) s) := by
  intro s hs v z hv
  have he (x : ℝ) : Q (Function.update v k x) s = Q (Function.update z k x) s := by
    apply hQ s hs
    intro i hi
    by_cases h : i = k
    · simp [h]
    · rw [Function.update_of_ne h, Function.update_of_ne h, hv i hi]
  dsimp only
  rw [he l, he u]
  by_cases hk : k ∈ s
  · rw [hv k hk]
  · have hz : Q (Function.update z k l) s = Q (Function.update z k u) s := by
      apply hQ s hs
      intro i hi
      have h : i ≠ k := fun e => hk (e ▸ hi)
      rw [Function.update_of_ne h, Function.update_of_ne h]
    rw [hz]
    ring

private lemma mix_coeff {x r : ℝ} (h : |x| ≤ r) :
    let p := (x + r) / (2 * r)
    0 ≤ p ∧ p ≤ 1 ∧ x = (1 - p) * (-r) + p * r := by
  dsimp only
  rcases abs_le.mp h with ⟨hl, hu⟩
  by_cases hz : r = 0
  · have hx : x = 0 := by linarith
    simp [hz, hx]
  have hr : 0 < r := lt_of_le_of_ne (le_trans (abs_nonneg x) h) (Ne.symm hz)
  refine ⟨div_nonneg (by linarith) (by positivity), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · field_simp
    ring

-- Release the coordinates of I from the endpoints, keeping a constant correction
-- unchanged. This last clause also gives the explicit bound for the original rule.
private lemma extend_correction (D : SamplingDesign U) (r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    (R : (U → ℝ) → Finset U → ℝ) (hR : IsSampleObservable D R) (a b : ℝ)
    (hR' : ∀ v : U → ℝ, (∀ i, |v i| = r i) →
      pmfExpect D (R v) + missingPairSum D v ∈ Set.Icc a b) (I : Finset U) :
    ∃ Q, IsSampleObservable D Q ∧
      (∀ v : U → ℝ, (∀ i, |v i| ≤ r i) → (∀ i ∉ I, |v i| = r i) →
        pmfExpect D (Q v) + missingPairSum D v ∈ Set.Icc a b) ∧
      (∀ t : ℝ, (∀ v s, R v s = t) → ∀ v s, Q v s = t) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨R, hR, fun v _ h => hR' v fun i => h i (Finset.notMem_empty i), fun _ h => h⟩
  | @insert k I _ ih =>
    obtain ⟨Q, hQ, hb, hc⟩ := ih
    let p := fun x => (x + r k) / (2 * r k)
    refine ⟨_, mix_observable D Q hQ k (-r k) (r k) p, ?_, ?_⟩
    · intro v hv he
      have hbound (x : ℝ) (hx : |x| = r k) :
          pmfExpect D (Q (Function.update v k x)) +
            missingPairSum D (Function.update v k x) ∈ Set.Icc a b := by
        apply hb
        · intro i
          by_cases hi : i = k
          · simpa only [hi, Function.update_self] using hx.le
          · rw [Function.update_of_ne hi]
            exact hv i
        · intro i hi
          by_cases hi' : i = k
          · simpa only [hi', Function.update_self] using hx
          · rw [Function.update_of_ne hi']
            exact he i (by simp [hi', hi])
      have h₁ := hbound (-r k) (by rw [abs_neg, abs_of_nonneg (hr k)])
      have h₂ := hbound (r k) (abs_of_nonneg (hr k))
      obtain ⟨h0, h1, hx⟩ := mix_coeff (hv k)
      rw [pmfExpect_add, pmfExpect_smul, pmfExpect_smul,
        missingPairSum_mix D hp v k (-r k) (r k) (p (v k)) hx]
      have hm := (convex_Icc a b) h₁ h₂ (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 _)
      change (1 - p (v k)) * _ + p (v k) * _ ∈ Set.Icc a b at hm
      rw [mul_add, mul_add, add_add_add_comm] at hm
      exact hm
    · intro t ht v s
      rw [hc t ht, hc t ht]
      ring

omit [Fintype U] in
private lemma abs_corner (r : U → ℝ) (hr : ∀ i, 0 ≤ r i) (A : Finset U)
    (i : U) : |corner r A i| = r i := by
  unfold corner
  split <;> simp [abs_of_nonneg (hr i)]

private lemma corner_filter (r v : U → ℝ)
    (hv : ∀ i, |v i| = r i) :
    corner r (Finset.univ.filter fun i => 0 < v i) = v := by
  funext i
  simp only [corner, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : 0 < v i
  · rw [ite_eq_left hi, ← hv i, abs_of_pos hi]
  · rw [ite_eq_right hi, ← hv i, abs_of_nonpos (not_lt.mp hi), neg_neg]

private lemma bias_add_residual (D : SamplingDesign U) (c y : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (T : (U → ℝ) → Finset U → ℝ) :
    htVarianceBias D T y =
      pmfExpect D (fun s => T y s - htVarianceEstimate D c y s) + missingPairSum D (y - c) := by
  rw [← htVarianceBias_estimate D c y hp, pmfExpect_sub]
  unfold htVarianceBias
  ring

/-- Exact reduction to a finite table. The unknown table entry indexed by a sample
`s` and the observed positive labels `A ∩ s` may be any real number. The constraints
use only the design and radii, even if some intervals are singletons. -/
lemma exists_htVarianceBias_iff_table
    (D : SamplingDesign U) (c r : U → ℝ)
    -- USER-INPUT: Every unit can be sampled.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Radii may be zero.
    (hr : ∀ i, 0 ≤ r i)
    (a b : ℝ) :
    (∃ T, IsSampleObservable D T ∧
      ∀ y : U → ℝ, (∀ i, |y i - c i| ≤ r i) →
        htVarianceBias D T y ∈ Set.Icc a b) ↔
    ∃ f : Finset U → Finset U → ℝ, ∀ A : Finset U,
      pmfExpect D (fun s => f s (A ∩ s)) -
        4 * missingPairCut D r A ∈ Set.Icc a b := by
  constructor
  · rintro ⟨T, hT, h⟩
    let y := fun A => c + corner r A
    let R := fun A s => T (y A) s - htVarianceEstimate D c (y A) s
    refine ⟨fun s A => R A s + missingPairSum D r, fun A => ?_⟩
    have he : pmfExpect D (fun s => R (A ∩ s) s) = pmfExpect D (R A) := by
      apply pmfExpect_congr_on_support D
      intro s hs
      have hy : ∀ i ∈ s, y (A ∩ s) i = y A i := fun i hi => by
        simp [y, corner, hi]
      unfold R
      rw [hT s hs _ _ hy, isSampleObservable_htVarianceEstimate D c s hs _ _ hy]
    have hv : y A - c = corner r A := add_sub_cancel_left c _
    have hA := h (y A) fun i => by
      change |(y A - c) i| ≤ r i
      rw [hv, abs_corner r hr A i]
    rw [bias_add_residual D c _ hp, hv, missingPairSum_corner] at hA
    rw [pmfExpect_add, pmfExpect_const, he, add_sub_assoc]
    exact hA
  · rintro ⟨f, hf⟩
    let S := fun v : U → ℝ => Finset.univ.filter fun i => 0 < v i
    let R := fun v s => f s (S v ∩ s) - missingPairSum D r
    have hR : IsSampleObservable D R := by
      intro s _ v z h
      have he : S v ∩ s = S z ∩ s := by
        ext i
        by_cases hi : i ∈ s
        · simp [S, hi, h i hi]
        · simp [hi]
      simp only [R, he]
    have hR' (v : U → ℝ) (hv : ∀ i, |v i| = r i) :
        pmfExpect D (R v) + missingPairSum D v ∈ Set.Icc a b := by
      have he : missingPairSum D v = missingPairSum D r - 4 * missingPairCut D r (S v) :=
        (congrArg (missingPairSum D) (corner_filter r v hv)).symm.trans
          (missingPairSum_corner D r (S v))
      unfold R
      rw [he, pmfExpect_sub, pmfExpect_const, sub_add_sub_cancel]
      exact hf (S v)
    obtain ⟨Q, hQ, hb, _⟩ := extend_correction D r hp hr R hR a b hR' Finset.univ
    refine ⟨fun y s => htVarianceEstimate D c y s + Q (y - c) s, ?_, ?_⟩
    · intro s hs y z h
      have hv : ∀ i ∈ s, (y - c) i = (z - c) i := fun i hi => by
        simp only [Pi.sub_apply, h i hi]
      exact congrArg₂ (· + ·) (isSampleObservable_htVarianceEstimate D c s hs _ _ h)
        (hQ s hs _ _ hv)
    · intro y hy
      rw [bias_add_residual D c y hp]
      simp only [add_sub_cancel_left]
      exact hb (y - c) hy (by simp)

-- A finite-dimensional approximation lemma for the table problem. Separating a
-- closed subspace from a compact box produces a linear certificate of infeasibility.
private lemma box_approx_iff {ι : Type*} [Fintype ι] (V : Submodule ℝ (ι → ℝ))
    (g : ι → ℝ) (d : ℝ) (hd : 0 ≤ d) :
    (∃ x ∈ V, ∀ i, |x i - g i| ≤ d) ↔
      ∀ w : ι → ℝ, (∀ x ∈ V, ∑ i, w i * x i = 0) →
        |∑ i, w i * g i| ≤ d * ∑ i, |w i| := by
  classical
  constructor
  · rintro ⟨x, hx, hd'⟩ w hw
    have he : (∑ i, w i * g i) = ∑ i, w i * (g i - x i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hw x hx, sub_zero]
    rw [he, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_sub_comm, mul_comm d]
    exact mul_le_mul_of_nonneg_left (hd' i) (abs_nonneg _)
  · intro h
    by_contra hn
    have hdisj : Disjoint (V : Set (ι → ℝ)) (Metric.closedBall g d) := by
      refine Set.disjoint_left.mpr fun x hx hb => hn ⟨x, hx, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hd] at hb
      exact fun i => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hb i
    obtain ⟨F, l, u, hl, hlu, hu⟩ := geometric_hahn_banach_closed_compact
      V.convex V.closed_of_finiteDimensional (convex_closedBall g d) (isCompact_closedBall g d)
      hdisj
    have hz (x) (hx : x ∈ V) : F x = 0 := by
      by_contra he
      have he' := hl _ (V.smul_mem (l / F x) hx)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ he] at he'
      exact lt_irrefl _ he'
    let e := fun i j : ι => if i = j then (1 : ℝ) else 0
    let w := fun i => F (e i)
    have hF (x : ι → ℝ) : F x = ∑ i, w i * x i := by
      have hx : x = ∑ i, x i • e i := by
        funext j
        simp [Finset.sum_apply, e]
      calc
        F x = F (∑ i, x i • e i) := congrArg F hx
        _ = ∑ i, w i * x i := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [map_smul, smul_eq_mul, mul_comm]
    have hw := h w fun x hx => (hF x).symm.trans (hz x hx)
    let z := fun i => if w i < 0 then g i + d else g i - d
    have hb : z ∈ Metric.closedBall g d := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hd]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      unfold z
      split
      · rw [add_sub_cancel_left, abs_of_nonneg hd]
      · rw [show g i - d - g i = -d by ring, abs_neg, abs_of_nonneg hd]
    have he : F z = (∑ i, w i * g i) - d * ∑ i, |w i| := by
      rw [hF, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold z
      split
      next hi =>
        rw [abs_of_neg hi]
        ring
      next hi =>
        rw [abs_of_nonneg (not_lt.mp hi)]
        ring
    have h0 := hl 0 V.zero_mem
    rw [map_zero] at h0
    have hz' := hu z hb
    rw [he] at hz'
    linarith only [h0, hlu, hz', le_trans (le_abs_self _) hw]

/-- Tabulate expected corrections, one entry for each sign set. -/
private noncomputable def tableMean (D : SamplingDesign U) :
    (Finset U → Finset U → ℝ) →ₗ[ℝ] (Finset U → ℝ) where
  toFun f A := pmfExpect D fun s => f s (A ∩ s)
  map_add' f g := by
    funext A
    exact pmfExpect_add D (fun s => f s (A ∩ s)) (fun s => g s (A ∩ s))
  map_smul' t f := by
    funext A
    exact pmfExpect_smul D t (fun s => f s (A ∩ s))

private lemma tableMean_orthogonal (D : SamplingDesign U) (w : Finset U → ℝ) :
    (∀ x ∈ (tableMean D).range, ∑ A, w A * x A = 0) ↔
      (∀ s ∈ D.support, ∀ h : Finset U → ℝ, ∑ A, w A * h (A ∩ s) = 0) := by
  have he (f : Finset U → Finset U → ℝ) :
      (∑ A, w A * tableMean D f A) = ∑ s, (D s).toReal * ∑ A, w A * f s (A ∩ s) := by
    change (∑ A, w A * pmfExpect D (fun s => f s (A ∩ s))) = _
    simp only [pmfExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => by ring
  constructor
  · intro hw s hs h
    let f := fun t B => if t = s then h B else 0
    have hf := hw _ (LinearMap.mem_range_self (tableMean D) f)
    rw [he, Finset.sum_eq_single s] at hf
    · have hp : 0 < (D s).toReal :=
        ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s)
      simpa [f] using (mul_eq_zero.mp hf).resolve_left hp.ne'
    · intro t _ ht
      simp [f, ht]
    · simp
  · rintro hw _ ⟨f, rfl⟩
    rw [he]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s ∈ D.support
    · rw [hw s hs (f s), mul_zero]
    · simp [(D.apply_eq_zero_iff s).mpr hs]

/-- Dual test for an attainable bias interval. Signed corner weights must cancel
on every possible sample observation. A single violating choice of weights therefore
rules out the interval for *every* observable rule. The criterion only uses the
support of the design and the radii of the response intervals. -/
lemma exists_htVarianceBias_iff_dual
    (D : SamplingDesign U) (c r : U → ℝ)
    -- USER-INPUT: Every unit can be sampled.
    (hp : ∀ i, 0 < inclusionProb D i)
    -- USER-INPUT: Radii may be zero.
    (hr : ∀ i, 0 ≤ r i)
    (a b : ℝ)
    -- USER-INPUT: Ordered interval endpoints.
    (hab : a ≤ b) :
    (∃ T, IsSampleObservable D T ∧
      ∀ y : U → ℝ, (∀ i, |y i - c i| ≤ r i) →
        htVarianceBias D T y ∈ Set.Icc a b) ↔
    ∀ w : Finset U → ℝ,
      (∀ s ∈ D.support, ∀ h : Finset U → ℝ,
        ∑ A, w A * h (A ∩ s) = 0) →
      8 * |∑ A, w A * missingPairCut D r A| ≤
        (b - a) * ∑ A, |w A| := by
  let m := (a + b) / 2
  let d := (b - a) / 2
  let g := fun A => 4 * missingPairCut D r A
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (by norm_num)
  have hcenter : (∃ f : Finset U → Finset U → ℝ, ∀ A : Finset U,
      pmfExpect D (fun s => f s (A ∩ s)) - 4 * missingPairCut D r A ∈ Set.Icc a b) ↔
      (∃ x ∈ (tableMean D).range, ∀ A, |x A - g A| ≤ d) := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨_, LinearMap.mem_range_self (tableMean D) (fun s B => f s B - m), fun A => ?_⟩
      change |pmfExpect D (fun s => f s (A ∩ s) - m) - g A| ≤ d
      rw [pmfExpect_sub, pmfExpect_const, abs_le]
      unfold g m d
      exact ⟨by linarith only [(hf A).1], by linarith only [(hf A).2]⟩
    · rintro ⟨_, ⟨f, rfl⟩, hf⟩
      refine ⟨fun s B => f s B + m, fun A => ?_⟩
      have h : |pmfExpect D (fun s => f s (A ∩ s)) - g A| ≤ d := hf A
      rw [pmfExpect_add, pmfExpect_const]
      unfold g d at h
      unfold m
      exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩
  rw [exists_htVarianceBias_iff_table D c r hp hr, hcenter, box_approx_iff _ g d hd]
  apply forall_congr'
  intro w
  have he : (∑ A, w A * g A) = 4 * ∑ A, w A * missingPairCut D r A := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => mul_left_comm _ _ _
  rw [tableMean_orthogonal, he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply forall_congr'
  intro _
  unfold d
  constructor <;> intro h <;> linarith only [h]

end StatLean.ExperimentalDesign
