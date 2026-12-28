import StatLean.ExperimentalDesign.ForMathlib.PMFSupport
import StatLean.ExperimentalDesign.SurveySampling.VertexRisk

/-!
# Equality in a risk bound for a bounded total

The target is a fixed population total. Each unknown response is confined
to its given interval. We use the decomposition from
VertexRisk. For the marginal lower bound and its equality conditions see
Aronow and Lopatto, arXiv:2605.20572v1, Theorems 1 and 2. The question here
is when the bound involving the mean square root of the reference risk is
attainable for a given design.
-/

/-!
## Equality in the mean-root risk bound

This development uses the public vertex decomposition for the bounded
unbiased population total. A nonnegative sum of squares proves alignment of
the error vectors at equality. The relation is cross-multiplied throughout,
so vertices of zero risk do not require division by zero.

These are necessary conditions, not a claim that the bound always is sharp.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section

variable {Ω : Type*} [Fintype Ω]

private lemma point_zero (p : PMF Ω) {f : Ω → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : pmfExpect p f = 0) {i : Ω} (hi : i ∈ p.support) : f i = 0 := by
  have he : (p i).toReal * f i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (ENNReal.toReal_nonneg (a := p j)) (hf j))).mp h i (Finset.mem_univ i)
  exact (mul_eq_zero.mp he).resolve_left
    (ENNReal.toReal_pos ((p.mem_support_iff i).mp hi) (p.apply_ne_top i)).ne'

/-- Expected square under a finite distribution. -/
private def energy (p : PMF Ω) (f : Ω → ℝ) : ℝ := pmfExpect p fun i => f i ^ 2

private lemma energy_nonneg (p : PMF Ω) (f : Ω → ℝ) : 0 ≤ energy p f :=
  pmfExpect_nonneg p fun _ => sq_nonneg _

private lemma energy_zero (p : PMF Ω) {f : Ω → ℝ} (h : energy p f = 0)
    {i : Ω} (hi : i ∈ p.support) : f i = 0 :=
  sq_eq_zero_iff.mp (point_zero p (f := fun j => f j ^ 2) (fun _ => sq_nonneg _) h hi)

/-- Twice the difference between the root bound and the inner product. -/
private def gap (p : PMF Ω) (f e : Ω → ℝ) (t : ℝ) : ℝ :=
  2 * t * Real.sqrt (energy p e) - energy p f - energy p e + energy p (fun i => f i - e i)

private lemma residual (p : PMF Ω) (f e : Ω → ℝ) (t : ℝ) :
    energy p (fun i => Real.sqrt (energy p e) * f i - t * e i) +
        energy p e * (t ^ 2 - energy p f) =
      Real.sqrt (energy p e) * t * gap p f e t := by
  let a := Real.sqrt (energy p e)
  have ha : a ^ 2 = energy p e := Real.sq_sqrt (energy_nonneg p e)
  have ident :
      energy p (fun i => a * f i - t * e i) =
        (a ^ 2 - a * t) * energy p f + (t ^ 2 - a * t) * energy p e +
          (a * t) * energy p (fun i => f i - e i) := by
    unfold energy
    rw [← pmfExpect_smul, ← pmfExpect_smul, ← pmfExpect_smul,
      ← pmfExpect_add, ← pmfExpect_add]
    congr 1
    funext i
    ring
  change energy p (fun i => a * f i - t * e i) + energy p e * (t ^ 2 - energy p f) =
    a * t * (2 * t * a - energy p f - energy p e + energy p (fun i => f i - e i))
  rw [ident, ← ha]
  ring

private lemma gap_nonneg (p : PMF Ω) (f e : Ω → ℝ) {t : ℝ} (ht : 0 < t)
    (h : energy p f ≤ t ^ 2) : 0 ≤ gap p f e t := by
  rcases (energy_nonneg p e).eq_or_lt with he | he
  · have he' := he.symm
    have eq : energy p (fun i => f i - e i) = energy p f := by
      unfold energy
      apply pmfExpect_congr_on_support
      intro i hi
      simp only [energy_zero p he' hi, sub_zero]
    rw [gap, he', eq, Real.sqrt_zero]
    linarith
  have hpos := mul_pos (Real.sqrt_pos.2 he) ht
  apply nonneg_of_mul_nonneg_right _ hpos
  rw [← residual]
  exact add_nonneg (energy_nonneg p _) (mul_nonneg he.le (sub_nonneg.mpr h))

private lemma aligned (p : PMF Ω) (f e : Ω → ℝ) {t : ℝ}
    (h : energy p f ≤ t ^ 2) (hz : gap p f e t = 0) {i : Ω} (hi : i ∈ p.support) :
    Real.sqrt (energy p e) * f i = t * e i := by
  have hh := residual p f e t
  rw [hz, mul_zero] at hh
  have he := mul_nonneg (energy_nonneg p e) (sub_nonneg.mpr h)
  have hs : energy p (fun j => Real.sqrt (energy p e) * f j - t * e j) = 0 :=
    le_antisymm (by linarith only [hh, he]) (energy_nonneg p _)
  exact sub_eq_zero.mp (energy_zero p hs hi)

private lemma scaled_residual (p : PMF Ω) (f e : Ω → ℝ) (t : ℝ) :
    let a := Real.sqrt (energy p e)
    a * energy p (fun i => f i - t / a * e i) =
      a * energy p f - a * t ^ 2 + t * gap p f e t := by
  intro a
  have ha : a ^ 2 = energy p e := Real.sq_sqrt (energy_nonneg p e)
  by_cases hz : a = 0
  · have he : energy p e = 0 := by rw [← ha, hz, zero_pow (by decide : 2 ≠ 0)]
    have hd : energy p (fun i => f i - e i) = energy p f := by
      unfold energy
      apply pmfExpect_congr_on_support
      intro i hi
      dsimp only
      rw [energy_zero p he hi, sub_zero]
    rw [hz, gap, he, hd, Real.sqrt_zero]
    ring
  have hid : a * (a * energy p (fun i => f i - t / a * e i)) =
      energy p (fun i => a * f i - t * e i) := by
    unfold energy
    rw [← pmfExpect_smul, ← pmfExpect_smul]
    congr 1
    funext i
    have hm : a * (f i - t / a * e i) = a * f i - t * e i := by
      rw [mul_sub, ← mul_assoc a, mul_div_cancel₀ _ hz]
    dsimp only
    rw [← hm]
    ring
  apply mul_left_cancel₀ hz
  rw [hid]
  have hr : energy p (fun i => a * f i - t * e i) +
      energy p e * (t ^ 2 - energy p f) = a * t * gap p f e t := residual p f e t
  rw [← ha] at hr
  linear_combination hr

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The root risk at one vertex, before averaging over vertices. -/
def vertexRoot (D : SamplingDesign U) (c r : U → ℝ) (x : U → Bool) : ℝ :=
  Real.sqrt (surveyRisk D (centeredHT D c) (surveyVertex c r x))

private lemma average_gap (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (hp : ∀ i, 0 < inclusionProb D i)
    (hr : ∀ i, 0 ≤ r i) (hT : IsUnbiasedSurveyTotal D c r T)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r) :
    pmfExpect (PMF.uniform (U → Bool)) (fun u =>
      gap D (fun s => T (surveyVertex c r u) s - populationTotal (surveyVertex c r u))
        (fun s => centeredHT D c (surveyVertex c r u) s - populationTotal (surveyVertex c r u)) t) =
      0 := by
  let p := PMF.uniform (U → Bool)
  let M := centeredHT D c
  let Y := surveyVertex c r
  let f := fun u s => T (Y u) s - populationTotal (Y u)
  let e := fun u s => M (Y u) s - populationTotal (Y u)
  let g := fun u => gap D (f u) (e u) t
  have decomp : pmfExpect p (fun u => energy D (f u)) =
      surveyRiskFloor D r + pmfExpect p (fun u => energy D (fun s => f u s - e u s)) := by
    simpa only [p, energy, surveyRisk, f, e, Y, M, sub_sub_sub_cancel_right] using
      surveyRisk_vertex_decomposition D c r T hp hr hT
  have ref : pmfExpect p (fun u => energy D (e u)) = surveyRiskFloor D r :=
    surveyRisk_centeredHT_vertices D c r hp
  have avg : t * pmfExpect p (fun u => Real.sqrt (energy D (e u))) = surveyRiskFloor D r := he
  have hg : pmfExpect p g = 0 := by
    unfold g gap
    rw [pmfExpect_add, pmfExpect_sub, pmfExpect_sub, pmfExpect_smul, decomp, ref]
    linear_combination 2 * avg
  exact hg

/-- Target report prescribed by collinearity at a vertex of positive
reference risk. A zero root gives zero weight to that vertex in the identity.
This target need not be observable. -/
def rootTarget (D : SamplingDesign U) (c r : U → ℝ) (t : ℝ)
    (x : U → Bool) (s : Finset U) : ℝ :=
  let y := surveyVertex c r x
  populationTotal y + t / vertexRoot D c r x * (centeredHT D c y s - populationTotal y)

/-- The residual at an endpoint, weighted by the root of the reference risk. -/
def alignmentLoss (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (t : ℝ) (x : U → Bool) : ℝ :=
  vertexRoot D c r x * pmfExpect D fun s =>
    (T (surveyVertex c r x) s - rootTarget D c r t x s) ^ 2

private lemma regroup (a b c : ℝ) : a - (b + c) = a - b - c := by ring

/-- Exact remainder in the average-root lower bound for design-unbiased
reports. In particular, the right side may use zero-risk vertices without a
positivity assumption. -/
theorem mean_root_remainder (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (hp : ∀ i, 0 < inclusionProb D i)
    (hr : ∀ i, 0 ≤ r i) (hT : IsUnbiasedSurveyTotal D c r T)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r) :
    pmfExpect (PMF.uniform (U → Bool)) (alignmentLoss D c r T t) =
      pmfExpect (PMF.uniform (U → Bool)) (fun x =>
        vertexRoot D c r x * surveyRisk D T (surveyVertex c r x)) -
      t ^ 2 * surveyRootMean D c r := by
  let p := PMF.uniform (U → Bool)
  let M := centeredHT D c
  let Y := surveyVertex c r
  let f := fun u s => T (Y u) s - populationTotal (Y u)
  let e := fun u s => M (Y u) s - populationTotal (Y u)
  let g := fun u => gap D (f u) (e u) t
  have hg : pmfExpect p g = 0 := average_gap D c r T hp hr hT he
  have ident : alignmentLoss D c r T t = fun u =>
      vertexRoot D c r u * surveyRisk D T (Y u) - t ^ 2 * vertexRoot D c r u + t * g u := by
    funext u
    rw [mul_comm (t ^ 2)]
    simpa only [alignmentLoss, rootTarget, vertexRoot, surveyRisk, g, e, f, M, Y,
      energy, regroup] using scaled_residual D (f u) (e u) t
  change pmfExpect p (alignmentLoss D c r T t) =
    pmfExpect p (fun u => vertexRoot D c r u * surveyRisk D T (Y u)) -
      t ^ 2 * pmfExpect p (vertexRoot D c r)
  rw [ident, pmfExpect_add, pmfExpect_sub, pmfExpect_smul, pmfExpect_smul,
    hg, mul_zero, add_zero]

/-- A uniform upper bound on vertex risks controls the mean squared error
of the reports relative to the prescribed targets. -/
lemma alignmentLoss_le (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (hp : ∀ i, 0 < inclusionProb D i)
    (hr : ∀ i, 0 ≤ r i) (hT : IsUnbiasedSurveyTotal D c r T)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {B : ℝ} (hB : ∀ x, surveyRisk D T (surveyVertex c r x) ≤ B) :
    pmfExpect (PMF.uniform (U → Bool)) (alignmentLoss D c r T t) ≤
      (B - t ^ 2) * surveyRootMean D c r := by
  rw [mean_root_remainder D c r T hp hr hT he, sub_mul]
  refine sub_le_sub ?_ le_rfl
  change _ ≤ B * pmfExpect (PMF.uniform (U → Bool)) (vertexRoot D c r)
  rw [← pmfExpect_smul]
  apply pmfExpect_mono
  intro x
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB x) (Real.sqrt_nonneg _)

/-- Equality in the average-root bound forces collinear errors on each
positive-probability sample. This also holds, without division, at a vertex
where the reference risk vanishes. -/
theorem vertex_alignment (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (hp : ∀ i, 0 < inclusionProb D i)
    (hr : ∀ i, 0 ≤ r i) (hT : IsUnbiasedSurveyTotal D c r T)
    {t : ℝ} (ht : 0 < t) (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    (h : ∀ x, surveyRisk D T (surveyVertex c r x) ≤ t ^ 2)
    (x : U → Bool) {s : Finset U} (hs : s ∈ D.support) :
    vertexRoot D c r x * (T (surveyVertex c r x) s - populationTotal (surveyVertex c r x)) =
      t * (centeredHT D c (surveyVertex c r x) s - populationTotal (surveyVertex c r x)) := by
  let p := PMF.uniform (U → Bool)
  let M := centeredHT D c
  let Y := surveyVertex c r
  let f := fun u s => T (Y u) s - populationTotal (Y u)
  let e := fun u s => M (Y u) s - populationTotal (Y u)
  let g := fun u => gap D (f u) (e u) t
  have g0 : ∀ u, 0 ≤ g u := fun u => gap_nonneg D (f u) (e u) ht (h u)
  have hg : pmfExpect p g = 0 := average_gap D c r T hp hr hT he
  have zx := point_zero p g0 hg (i := x) (by simp [p])
  exact aligned D (f x) (e x) (h x) zx hs

/-- If a possible sample cannot distinguish two vertices of equal reference
risk with different totals, that common root risk must equal the proposed
optimal root bound. This provides a direct obstruction to equality. -/
lemma equal_root_on_fibre (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (hp : ∀ i, 0 < inclusionProb D i)
    (hr : ∀ i, 0 ≤ r i) (hT : IsUnbiasedSurveyTotal D c r T)
    {t : ℝ} (ht : 0 < t) (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    (h : ∀ x, surveyRisk D T (surveyVertex c r x) ≤ t ^ 2)
    (x y : U → Bool) {s : Finset U} (hs : s ∈ D.support)
    (agree : ∀ i ∈ s, surveyVertex c r x i = surveyVertex c r y i)
    (tot : populationTotal (surveyVertex c r x) ≠ populationTotal (surveyVertex c r y))
    (roots : vertexRoot D c r x = vertexRoot D c r y) :
    vertexRoot D c r x = t := by
  have hx := vertex_alignment D c r T hp hr hT ht he h x hs
  have hy := vertex_alignment D c r T hp hr hT ht he h y hs
  have obs := (isUnbiasedSurveyTotal_centeredHT D c r hp).1
  rw [← roots, ← hT.1 s hs _ _ agree, ← obs s hs _ _ agree] at hy
  have hmul : (vertexRoot D c r x - t) *
      (populationTotal (surveyVertex c r x) - populationTotal (surveyVertex c r y)) = 0 := by
    linear_combination hy - hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr tot))

/-- If two samples both fail to distinguish two vertices with different root
risks, the two reference reports agree at the first vertex. The proof also
covers the case that one of the two risks is zero. -/
lemma reports_agree_on_crossed_fibres (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (hp : ∀ i, 0 < inclusionProb D i)
    (hr : ∀ i, 0 ≤ r i) (hT : IsUnbiasedSurveyTotal D c r T)
    {t : ℝ} (ht : 0 < t) (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    (h : ∀ x, surveyRisk D T (surveyVertex c r x) ≤ t ^ 2)
    (x y : U → Bool) {s u : Finset U} (hs : s ∈ D.support) (hu : u ∈ D.support)
    (hsame : ∀ i ∈ s, surveyVertex c r x i = surveyVertex c r y i)
    (huSame : ∀ i ∈ u, surveyVertex c r x i = surveyVertex c r y i)
    (roots : vertexRoot D c r x ≠ vertexRoot D c r y) :
    centeredHT D c (surveyVertex c r x) s = centeredHT D c (surveyVertex c r x) u := by
  have ax := vertex_alignment D c r T hp hr hT ht he h x hs
  have bx := vertex_alignment D c r T hp hr hT ht he h x hu
  have ay := vertex_alignment D c r T hp hr hT ht he h y hs
  have by' := vertex_alignment D c r T hp hr hT ht he h y hu
  have obs := (isUnbiasedSurveyTotal_centeredHT D c r hp).1
  rw [← hT.1 s hs _ _ hsame, ← obs s hs _ _ hsame] at ay
  rw [← hT.1 u hu _ _ huSame, ← obs u hu _ _ huSame] at by'
  have hk : (vertexRoot D c r x - vertexRoot D c r y) *
      (T (surveyVertex c r x) s - T (surveyVertex c r x) u) = 0 := by
    linear_combination ax - bx - ay + by'
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (sub_ne_zero.mpr roots))
  rw [eq] at ax
  have same := mul_left_cancel₀ ht.ne' (ax.symm.trans bx)
  linarith only [same]

private lemma atom_le (p : PMF Ω) (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) (i : Ω) :
    (p i).toReal * f i ≤ pmfExpect p f := by
  exact Finset.single_le_sum (f := fun j => (p j).toReal * f j)
    (fun j _ => mul_nonneg ENNReal.toReal_nonneg (hf j)) (Finset.mem_univ i)

private lemma pair_le (p : PMF Ω) (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i)
    {i j : Ω} (hij : i ≠ j) :
    (p i).toReal * f i + (p j).toReal * f j ≤ pmfExpect p f := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset Ω))
    (f := fun k => (p k).toReal * f k) (fun k _ _ => mul_nonneg ENNReal.toReal_nonneg (hf k))
  simpa only [Finset.sum_pair hij, pmfExpect] using h

/-- Prior mass times reference root risk. -/
def rootWeight (D : SamplingDesign U) (c r : U → ℝ) (x : U → Bool) : ℝ :=
  ((PMF.uniform (U → Bool)) x).toReal * vertexRoot D c r x

private lemma rootWeight_nonneg (D : SamplingDesign U) (c r : U → ℝ) (x : U → Bool) :
    0 ≤ rootWeight D c r x := mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)

private lemma weighted_loss_atom (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (t : ℝ) (s : Finset U) (x : U → Bool) :
    (D s).toReal * (rootWeight D c r x *
      (T (surveyVertex c r x) s - rootTarget D c r t x s) ^ 2) ≤
    ((PMF.uniform (U → Bool)) x).toReal * alignmentLoss D c r T t x := by
  rw [alignmentLoss, rootWeight, ← mul_assoc ((PMF.uniform (U → Bool)) x).toReal,
    mul_left_comm (D s).toReal]
  exact mul_le_mul_of_nonneg_left
    (atom_le D (fun j => (T (surveyVertex c r x) j - rootTarget D c r t x j) ^ 2)
      (fun _ => sq_nonneg _) s) (rootWeight_nonneg D c r x)

/-- A single visible observation shared by two distinct vertices can
obstruct equality quantitatively. The cross-multiplied form is valid even
when a root weight vanishes. When both are positive the penalty is strict
if the prescribed reports differ. -/
theorem two_vertex_penalty (D : SamplingDesign U) (c r : U → ℝ)
    (T : (U → ℝ) → Finset U → ℝ) (hp : ∀ i, 0 < inclusionProb D i)
    (hr : ∀ i, 0 ≤ r i) (hT : IsUnbiasedSurveyTotal D c r T)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {B : ℝ} (hB : ∀ x, surveyRisk D T (surveyVertex c r x) ≤ B)
    {x y : U → Bool} (hxy : x ≠ y) {s : Finset U} (hs : s ∈ D.support)
    (agree : ∀ i ∈ s, surveyVertex c r x i = surveyVertex c r y i) :
    (D s).toReal * (rootWeight D c r x * rootWeight D c r y *
      (rootTarget D c r t x s - rootTarget D c r t y s) ^ 2) ≤
    (rootWeight D c r x + rootWeight D c r y) * ((B - t ^ 2) * surveyRootMean D c r) := by
  let p := PMF.uniform (U → Bool)
  let f := alignmentLoss D c r T t
  have hf : ∀ u, 0 ≤ f u := fun u => mul_nonneg (Real.sqrt_nonneg _)
    (pmfExpect_nonneg D fun _ => sq_nonneg _)
  have hl := (add_le_add (weighted_loss_atom D c r T t s x)
    (weighted_loss_atom D c r T t s y)).trans ((pair_le p f hf hxy).trans
      (alignmentLoss_le D c r T hp hr hT he hB))
  rw [← hT.1 s hs _ _ agree, ← mul_add (D s).toReal] at hl
  let a := rootWeight D c r x
  let b := rootWeight D c r y
  let v := T (surveyVertex c r x) s
  let u := rootTarget D c r t x s
  let w := rootTarget D c r t y s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (add_nonneg (rootWeight_nonneg D c r x) (rootWeight_nonneg D c r y)))
  rw [mul_left_comm (rootWeight D c r x + rootWeight D c r y)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  change a * b * (u - w) ^ 2 ≤ (a + b) * (a * (v - u) ^ 2 + b * (v - w) ^ 2)
  linear_combination sq_nonneg (a * (v - u) + b * (v - w))

end

end StatLean.ExperimentalDesign.RootRisk

/-!
## Extending a design-unbiased endpoint table

An arbitrary report is required to use the observed labels and responses.
There is no linearity assumption. Equal observed *values* must give equal
reports, including for distinct encodings of a singleton interval. The
interpolation works for one fixed design and preserves each upper risk bound.

The observability step follows the coordinate argument for the variance-bias
problem. The target here is affine, and the square loss is convex.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A worst squared error budget on the whole response box. -/
def BoxBudget (D : SamplingDesign U) (c r : U → ℝ) (B : ℝ) : Prop :=
  ∃ T, IsUnbiasedSurveyTotal D c r T ∧
    ∀ y : U → ℝ, (∀ i, |y i - c i| ≤ r i) → surveyRisk D T y ≤ B

/-- A table indexed by full endpoint assignments, with consistency checked
on the actual observations. No equality is required off the design support. -/
def EndpointObservable (D : SamplingDesign U) (c r : U → ℝ)
    (F : (U → Bool) → Finset U → ℝ) : Prop :=
  ∀ s ∈ D.support, ∀ x z, (∀ i ∈ s, surveyVertex c r x i = surveyVertex c r z i) →
    F x s = F z s

/-- One mean constraint and one square loss constraint, at a specified total. -/
def Meets {A : Type*} [Fintype A] (D : PMF A) (f : A → ℝ) (a B : ℝ) : Prop :=
  pmfExpect D f = a ∧ pmfExpect D (fun s => (f s - a) ^ 2) ≤ B

/-- The same budget tested on a finite table. -/
def TableBudget (D : SamplingDesign U) (c r : U → ℝ) (B : ℝ) : Prop :=
  ∃ F, EndpointObservable D c r F ∧
    ∀ x, Meets D (F x) (populationTotal (surveyVertex c r x)) B

private lemma mix_loss (u v a b p : ℝ) (h : 0 ≤ p) (h' : p ≤ 1) :
    ((1 - p) * u + p * v - ((1 - p) * a + p * b)) ^ 2 ≤
      (1 - p) * (u - a) ^ 2 + p * (v - b) ^ 2 := by
  linear_combination mul_nonneg (mul_nonneg h (sub_nonneg.mpr h'))
    (sq_nonneg (u - a - (v - b)))

omit [DecidableEq U] in
private lemma mix_meets (D : SamplingDesign U) {f g : Finset U → ℝ} {a b B p : ℝ}
    (hf : Meets D f a B) (hg : Meets D g b B) (h : 0 ≤ p) (h' : p ≤ 1) :
    Meets D (fun s => (1 - p) * f s + p * g s) ((1 - p) * a + p * b) B := by
  constructor
  · rw [pmfExpect_add, pmfExpect_smul, pmfExpect_smul, hf.1, hg.1]
  · refine le_trans (pmfExpect_mono D (fun s => mix_loss (f s) (g s) a b p h h')) ?_
    rw [pmfExpect_add, pmfExpect_smul, pmfExpect_smul]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.mpr h'))
      (mul_le_mul_of_nonneg_left hg.2 h)) ?_
    exact le_of_eq (by ring)

omit [Fintype U] in
private lemma mix_samples (D : SamplingDesign U) (Q : (U → ℝ) → Finset U → ℝ)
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

private lemma interpolation_weight {x c r : ℝ} (h : |x - c| ≤ r) :
    let p := (x - c + r) / (2 * r)
    0 ≤ p ∧ p ≤ 1 ∧ x = (1 - p) * (c - r) + p * (c + r) := by
  dsimp only
  rcases abs_le.mp h with ⟨hl, hu⟩
  by_cases hz : r = 0
  · have hx : x = c := by linarith
    simp [hz, hx]
  have hr : 0 < r := lt_of_le_of_ne ((abs_nonneg _).trans h) (Ne.symm hz)
  refine ⟨div_nonneg (by linarith) (by positivity), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · field_simp
    ring

private lemma total_step (v : U → ℝ) (k : U) (l u p : ℝ)
    (h : v k = (1 - p) * l + p * u) :
    populationTotal v = (1 - p) * populationTotal (Function.update v k l) +
      p * populationTotal (Function.update v k u) := by
  unfold populationTotal
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · simpa only [hi, Function.update_self] using h
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    ring

omit [DecidableEq U] in
private lemma release (D : SamplingDesign U) (c r : U → ℝ) (B : ℝ)
    (hr : ∀ i, 0 ≤ r i) (R : (U → ℝ) → Finset U → ℝ) (hR : IsSampleObservable D R)
    (h : ∀ y : U → ℝ, (∀ i, |y i - c i| = r i) → Meets D (R y) (populationTotal y) B)
    (I : Finset U) :
    ∃ T, IsSampleObservable D T ∧ ∀ y : U → ℝ, (∀ i, |y i - c i| ≤ r i) →
      (∀ i ∉ I, |y i - c i| = r i) → Meets D (T y) (populationTotal y) B := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨R, hR, fun y _ hy => h y fun i => hy i (Finset.notMem_empty i)⟩
  | @insert k I _ ih =>
    obtain ⟨Q, hQ, hcap⟩ := ih
    let p := fun x => (x - c k + r k) / (2 * r k)
    refine ⟨_, mix_samples D Q hQ k (c k - r k) (c k + r k) p, ?_⟩
    intro y hy he
    have hbound (v : ℝ) (hv : |v - c k| = r k) :
        Meets D (Q (Function.update y k v)) (populationTotal (Function.update y k v)) B := by
      apply hcap
      · intro i
        by_cases hi : i = k
        · simpa only [hi, Function.update_self] using hv.le
        · rw [Function.update_of_ne hi]
          exact hy i
      · intro i hi
        by_cases hik : i = k
        · simpa only [hik, Function.update_self] using hv
        · rw [Function.update_of_ne hik]
          exact he i (by simp [hik, hi])
    have hl := hbound (c k - r k) (by
      rw [show c k - r k - c k = -r k by ring, abs_neg, abs_of_nonneg (hr k)])
    have hu := hbound (c k + r k) (by rw [add_sub_cancel_left, abs_of_nonneg (hr k)])
    obtain ⟨h0, h1, hx⟩ := interpolation_weight (hy k)
    rw [total_step y k (c k - r k) (c k + r k) (p (y k)) hx]
    exact mix_meets D hl hu h0 h1

omit [Fintype U] [DecidableEq U] in
/-- Vertices are feasible, also when different sign vectors represent one point. -/
lemma feasible_vertex (c r : U → ℝ) (hr : ∀ i, 0 ≤ r i) (x : U → Bool) :
    ∀ i, |surveyVertex c r x i - c i| ≤ r i := by
  intro i
  cases h : x i <;> simp [surveyVertex, h, abs_of_nonneg (hr i)]

omit [Fintype U] [DecidableEq U] in
private lemma sign_section (c r : U → ℝ) (y : U → ℝ)
    (h : ∀ i, |y i - c i| = r i) :
    surveyVertex c r (fun i => decide (c i ≤ y i)) = y := by
  funext i
  by_cases hi : c i ≤ y i
  · have hh := h i
    rw [abs_of_nonneg (sub_nonneg.mpr hi)] at hh
    simp only [surveyVertex, decide_eq_true hi, ↓reduceIte]
    linarith
  · have hh := h i
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hi))] at hh
    simp only [surveyVertex, decide_eq_false hi, Bool.false_eq_true, ↓reduceIte]
    linarith

omit [DecidableEq U] in
/-- Exact finite feasibility reduction for arbitrary design-unbiased rules
on a closed box. The design need not give positive weight to every unit. -/
theorem box_iff_table (D : SamplingDesign U) (c r : U → ℝ)
    (hr : ∀ i, 0 ≤ r i) (B : ℝ) :
    BoxBudget D c r B ↔ TableBudget D c r B := by
  constructor
  · rintro ⟨T, hT, hB⟩
    refine ⟨fun x => T (surveyVertex c r x), ?_, fun x =>
      ⟨hT.2 _ (feasible_vertex c r hr x), hB _ (feasible_vertex c r hr x)⟩⟩
    exact fun s hs x z h => hT.1 s hs _ _ h
  rintro ⟨F, hf, hb⟩
  let signs := fun (y : U → ℝ) i => decide (c i ≤ y i)
  let R := fun y => F (signs y)
  have hR : IsSampleObservable D R := by
    intro s hs y z h
    apply hf s hs
    intro i hi
    simp only [surveyVertex, signs, h i hi]
  have h : ∀ y : U → ℝ, (∀ i, |y i - c i| = r i) → Meets D (R y) (populationTotal y) B := by
    intro y hy
    have hid : surveyVertex c r (signs y) = y := sign_section c r y hy
    have hh := hb (signs y)
    rw [hid] at hh
    exact hh
  obtain ⟨T, hT, hfull⟩ := release D c r B hr R hR h Finset.univ
  have hall (y : U → ℝ) (hy : ∀ i, |y i - c i| ≤ r i) :=
    hfull y hy (by simp)
  exact ⟨T, ⟨hT, fun y hy => (hall y hy).1⟩, fun y hy => (hall y hy).2⟩

end

end StatLean.ExperimentalDesign.RootRisk
