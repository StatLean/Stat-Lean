import StatLean.ExperimentalDesign.SurveySampling.RootBudget

/-!
# A finite test of whether the root bound is sharp

The argument derives an explicit completion for observations that meet
only zero-risk endpoints. The endpoint assignments may include distinct
encodings of one population when some response is known. Every report in
the completion has to be a function of what was actually seen.
-/

/-!
## Least squared loss on the part of a table still free

When only some reports at one response vector have been prescribed, any
remaining mean deficit is spread evenly over the other records. This is
used at vertices with vanishing reference risk. Division by zero has no
effect when the free set has probability zero.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section


variable {U : Type*} [Fintype U]

/-- Only the records not fixed by the prescription contribute. -/
def unlockedMass (D : SamplingDesign U) (P : Finset U → Prop) : ℝ :=
  open scoped Classical in
  pmfExpect D fun s => if P s then 0 else 1

/-- Common report on the unrestricted part, for required mean a. -/
def commonValue (D : SamplingDesign U) (P : Finset U → Prop)
    (f : Finset U → ℝ) (a : ℝ) : ℝ :=
  open scoped Classical in
  (a - pmfExpect D (fun s => if P s then f s else 0)) / unlockedMass D P

/-- Keep the fixed part and fill the rest with the common value. -/
def fillRow (D : SamplingDesign U) (P : Finset U → Prop)
    (f : Finset U → ℝ) (a : ℝ) (s : Finset U) : ℝ :=
  open scoped Classical in
  if P s then f s else commonValue D P f a

private lemma no_free_record (D : SamplingDesign U) (P : Finset U → Prop)
    (h : unlockedMass D P = 0) {s : Finset U} (hs : s ∈ D.support) : P s := by
  classical
  have ht : (D s).toReal * (if P s then 0 else 1 : ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun u => (D u).toReal * (if P u then 0 else 1 : ℝ))
      (fun u _ => mul_nonneg ENNReal.toReal_nonneg (by split <;> norm_num))).mp h s
        (Finset.mem_univ s)
  by_contra hh
  rw [ite_eq_right hh, mul_one] at ht
  exact (ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s)).ne' ht

private lemma mean_fill (D : SamplingDesign U) (P : Finset U → Prop)
    (f : Finset U → ℝ) {a : ℝ} {g : Finset U → ℝ}
    (h : pmfExpect D g = a) (he : ∀ s ∈ D.support, P s → g s = f s) :
    pmfExpect D (fillRow D P f a) = a := by
  classical
  by_cases hp : unlockedMass D P = 0
  · refine (pmfExpect_congr_on_support D (g := g) ?_).trans h
    intro s hs
    have hw := no_free_record D P hp hs
    rw [fillRow, ite_eq_left hw, he s hs hw]
  have hi : fillRow D P f a =
      fun s => (if P s then f s else 0) + commonValue D P f a * (if P s then 0 else 1) := by
    funext s
    by_cases hh : P s <;> simp [fillRow, hh]
  rw [hi, pmfExpect_add, pmfExpect_smul, commonValue]
  change pmfExpect D _ + (_ / unlockedMass D P) * unlockedMass D P = a
  rw [div_mul_cancel₀ _ hp]
  ring

/-- Completing an incompletely specified row never increases loss relative
to a feasible alternative. This includes the case with no free record. -/
lemma fillRow_meets (D : SamplingDesign U) (P : Finset U → Prop)
    (f : Finset U → ℝ) {a B : ℝ} {g : Finset U → ℝ}
    (h : Meets D g a B) (he : ∀ s ∈ D.support, P s → g s = f s) :
    Meets D (fillRow D P f a) a B := by
  classical
  let u := fillRow D P f a
  let b := commonValue D P f a
  have hm : pmfExpect D u = a := mean_fill D P f h.1 he
  refine ⟨hm, ?_⟩
  have hd : pmfExpect D (fun s => (g s - a) ^ 2) =
      pmfExpect D (fun s => (u s - a) ^ 2 + (g s - u s) ^ 2 +
        (2 * (b - a)) * (g s - u s)) := by
    refine pmfExpect_congr_on_support D fun s hs => ?_
    by_cases hh : P s
    · have hv : g s = u s := (he s hs hh).trans (by simp [u, fillRow, hh])
      rw [hv]
      ring
    · have hv : u s = b := ite_eq_right hh
      rw [hv]
      ring
  rw [pmfExpect_add, pmfExpect_add, pmfExpect_smul, pmfExpect_sub, h.1, hm] at hd
  have hn := pmfExpect_nonneg D (fun s => sq_nonneg (g s - u s))
  change pmfExpect D (fun s => (u s - a) ^ 2) ≤ B
  linarith only [hd, hn, h.2]

end

end StatLean.ExperimentalDesign.RootRisk

/-!
## A finite test of sharpness for the average-root bound

Every record compatible with a positive-risk reference vertex is prescribed
by equality in the root bound. An unprescribed record must reveal every varying
coordinate. Its completion can therefore be chosen row by row, even when some
coordinate has a singleton range. The test below has no unknown estimator.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section


variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A record admits at least one endpoint extension with positive HT risk. -/
def HasPositive (D : SamplingDesign U) (c r y : U → ℝ) (s : Finset U) : Prop :=
  ∃ z, 0 < vertexRoot D c r z ∧ ∀ i ∈ s, y i = surveyVertex c r z i

/-- Take the prescribed value from a positive extension when there is one.
The fallback value is never used by the completed report. -/
def fromPositive (D : SamplingDesign U) (c r : U → ℝ) (t : ℝ) (y : U → ℝ)
    (s : Finset U) : ℝ :=
  open scoped Classical in
  if h : HasPositive D c r y s then rootTarget D c r t (Classical.choose h) s else 0

/-- The mean constraint and squared loss determine a canonical completion. -/
def completed (D : SamplingDesign U) (c r : U → ℝ) (t : ℝ) (y : U → ℝ) : Finset U → ℝ :=
  fillRow D (HasPositive D c r y) (fromPositive D c r t y) (populationTotal y)

/-- Finite test. Only vertex labels and possible populations of sampled
coordinates are used. No minimization over the unknown report is required. -/
def RootTest (D : SamplingDesign U) (c r : U → ℝ) (t : ℝ) : Prop :=
  let F := fun x => completed D c r t (surveyVertex c r x)
  EndpointObservable D c r F ∧
    ∀ x, Meets D (F x) (populationTotal (surveyVertex c r x)) (t ^ 2)

private lemma exact_if_zero (D : SamplingDesign U) (c r : U → ℝ)
    {x : U → Bool} (h : ¬0 < vertexRoot D c r x) {s : Finset U} (hs : s ∈ D.support) :
    centeredHT D c (surveyVertex c r x) s = populationTotal (surveyVertex c r x) := by
  let y := surveyVertex c r x
  let e := fun u => centeredHT D c y u - populationTotal y
  have hrisk : pmfExpect D (fun u => e u ^ 2) = 0 := by
    apply le_antisymm _ (pmfExpect_nonneg D (fun _ => sq_nonneg _))
    exact le_of_not_gt (fun hh => h (Real.sqrt_pos.mpr hh))
  have he : (D s).toReal * e s ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => mul_nonneg (ENNReal.toReal_nonneg (a := D u)) (sq_nonneg (e u)))).mp
        hrisk s (Finset.mem_univ s)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left
    (ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s)).ne'))

omit [DecidableEq U] in
private lemma coordinate_eq {y z : U → ℝ} {k : U} (h : ∀ i, i ≠ k → y i = z i)
    (ht : populationTotal y = populationTotal z) : y k = z k := by
  classical
  have he : ∑ i ∈ Finset.univ.erase k, y i = ∑ i ∈ Finset.univ.erase k, z i :=
    Finset.sum_congr rfl fun i hi => h i (Finset.mem_erase.mp hi).1
  unfold populationTotal at ht
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ z (Finset.mem_univ k), he] at ht
  exact add_left_cancel ht

/-- If the sample sees only zero-risk extensions at an endpoint, the whole
response vector is already determined. Sign labels need not be determined. -/
lemma no_positive_determines (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) {x z : U → Bool} {s : Finset U}
    (hs : s ∈ D.support) (hn : ¬HasPositive D c r (surveyVertex c r x) s)
    (h : ∀ i ∈ s, surveyVertex c r x i = surveyVertex c r z i) :
    surveyVertex c r x = surveyVertex c r z := by
  let Y := surveyVertex c r
  have hx : ¬0 < vertexRoot D c r x := fun hx => hn ⟨x, hx, fun _ _ => rfl⟩
  funext k
  by_cases hk : k ∈ s
  · exact h k hk
  let w := Function.update x k (z k)
  have he (i : U) (hi : i ≠ k) : Y x i = Y w i := by
    simp only [Y, surveyVertex, w, Function.update_of_ne hi]
  have ha (i : U) (hi : i ∈ s) : Y x i = Y w i := he i (fun hh => hk (hh ▸ hi))
  have hw : ¬0 < vertexRoot D c r w := fun hw => hn ⟨w, hw, ha⟩
  have ht := (isUnbiasedSurveyTotal_centeredHT D c r hp).1 s hs (Y x) (Y w) ha
  have ht' : populationTotal (Y x) = populationTotal (Y w) :=
    (exact_if_zero D c r hx hs).symm.trans (ht.trans (exact_if_zero D c r hw hs))
  have hk' : Y x k = Y w k := coordinate_eq he ht'
  simpa only [Y, w, surveyVertex, Function.update_self] using hk'

private lemma gets_prescription (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 < t) (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {T : (U → ℝ) → Finset U → ℝ} (hT : IsUnbiasedSurveyTotal D c r T)
    (hB : ∀ x, surveyRisk D T (surveyVertex c r x) ≤ t ^ 2)
    (x : U → Bool) (s : Finset U) (hs : s ∈ D.support)
    (h : HasPositive D c r (surveyVertex c r x) s) :
    T (surveyVertex c r x) s = fromPositive D c r t (surveyVertex c r x) s := by
  rw [fromPositive, dite_eq_left h]
  let z := Classical.choose h
  obtain ⟨hpos, hsame⟩ := Classical.choose_spec h
  rw [hT.1 s hs _ _ hsame, rootTarget]
  have hx := vertex_alignment D c r T hp hr hT ht he hB z hs
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ hpos.ne'
  rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  exact hx

/-- An exact check of attainment for arbitrary design-unbiased estimation of
a bounded total. It also covers repeated endpoint labels and singular risk
profiles. The positive scalar is specified without a denominator. -/
theorem box_iff_rootTest (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 < t) (he : t * surveyRootMean D c r = surveyRiskFloor D r) :
    BoxBudget D c r (t ^ 2) ↔ RootTest D c r t := by
  constructor
  · rintro ⟨T, hT, hB⟩
    let Y := surveyVertex c r
    have hb (x : U → Bool) := hB _ (feasible_vertex c r hr x)
    have prescribed := gets_prescription D c r hp hr ht he hT hb
    constructor
    · intro s hs x z ha
      change completed D c r t (Y x) s = completed D c r t (Y z) s
      by_cases hx : HasPositive D c r (Y x) s
      · have hz : HasPositive D c r (Y z) s := by
          obtain ⟨w, hw, hm⟩ := hx
          exact ⟨w, hw, fun i hi => (ha i hi).symm.trans (hm i hi)⟩
        rw [completed, completed, fillRow, fillRow, ite_eq_left hx, ite_eq_left hz,
          ← prescribed x s hs hx, ← prescribed z s hs hz]
        exact hT.1 s hs _ _ ha
      · have hsame : Y x = Y z := no_positive_determines D c r hp hs hx ha
        rw [hsame]
    · intro x
      exact fillRow_meets D _ _ (g := T (Y x))
        ⟨hT.2 _ (feasible_vertex c r hr x), hb x⟩ (prescribed x)
  · intro h
    exact (box_iff_table D c r hr _).mpr
      ⟨fun x => completed D c r t (surveyVertex c r x), h⟩

end

end StatLean.ExperimentalDesign.RootRisk

/-!
## Testing nondegenerate risk profiles and certifying strict gaps

When every vertex risk of the centered rule is positive, the prescribed
reports automatically have the required moments. The remaining test is
exactly consistency within each observed record. A failed pair yields a
strictly positive lower bound on excess risk, common to every competitor.
The pair certificate itself does not require positivity elsewhere.
-/

namespace StatLean.ExperimentalDesign.RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

private lemma target_meets (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    (t : ℝ) (x : U → Bool) (hx : 0 < vertexRoot D c r x) :
    Meets D (rootTarget D c r t x) (populationTotal (surveyVertex c r x)) (t ^ 2) := by
  let y := surveyVertex c r x
  let a := populationTotal y
  let r₀ := vertexRoot D c r x
  let f := centeredHT D c y
  have hm : pmfExpect D f = a :=
    (isUnbiasedSurveyTotal_centeredHT D c r hp).2 y (feasible_vertex c r hr x)
  have hv : r₀ ^ 2 = pmfExpect D (fun s => (f s - a) ^ 2) :=
    Real.sq_sqrt (pmfExpect_nonneg D fun _ => sq_nonneg _)
  constructor
  · change pmfExpect D (fun s => a + t / r₀ * (f s - a)) = a
    rw [pmfExpect_add, pmfExpect_smul, pmfExpect_sub, pmfExpect_const, hm]
    ring
  · change pmfExpect D (fun s => (a + t / r₀ * (f s - a) - a) ^ 2) ≤ t ^ 2
    simp only [add_sub_cancel_left, mul_pow]
    rw [pmfExpect_smul, ← hv, ← mul_pow, div_mul_cancel₀ _ hx.ne']

private lemma aligned_target (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 < t) (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {T : (U → ℝ) → Finset U → ℝ} (hT : IsUnbiasedSurveyTotal D c r T)
    (hB : ∀ x, surveyRisk D T (surveyVertex c r x) ≤ t ^ 2)
    (x : U → Bool) (hx : 0 < vertexRoot D c r x)
    {s : Finset U} (hs : s ∈ D.support) :
    T (surveyVertex c r x) s = rootTarget D c r t x s := by
  have h := vertex_alignment D c r T hp hr hT ht he hB x hs
  unfold rootTarget
  dsimp only
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ hx.ne'
  rw [← mul_assoc, mul_div_cancel₀ _ hx.ne']
  exact h

/-- For a positive profile, the existence of any rule achieving the bound on
the full box reduces exactly to observability of one explicit vertex table. -/
theorem box_iff_observable_of_pos (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 < t) (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    (hpos : ∀ x, 0 < vertexRoot D c r x) :
    BoxBudget D c r (t ^ 2) ↔ EndpointObservable D c r (rootTarget D c r t) := by
  constructor
  · rintro ⟨T, hT, hB⟩ s hs x z ha
    have hx := aligned_target D c r hp hr ht he hT (fun u => hB _ (feasible_vertex c r hr u))
    rw [← hx x (hpos x) hs, ← hx z (hpos z) hs]
    exact hT.1 s hs _ _ ha
  · intro h
    exact (box_iff_table D c r hr _).mpr
      ⟨rootTarget D c r t, h, fun x => target_meets D c r hp hr t x (hpos x)⟩

/-- Risk increment certified by a specified pair, on the scale of squared
population totals. Only the two endpoints must have positive roots. -/
def excess (D : SamplingDesign U) (c r : U → ℝ) (t : ℝ)
    (s : Finset U) (x z : U → Bool) : ℝ :=
  (D s).toReal * (rootWeight D c r x * rootWeight D c r z *
    (rootTarget D c r t x s - rootTarget D c r t z s) ^ 2) /
      ((rootWeight D c r x + rootWeight D c r z) * surveyRootMean D c r)

private lemma weight_pos (D : SamplingDesign U) (c r : U → ℝ)
    (x : U → Bool) (hx : 0 < vertexRoot D c r x) : 0 < rootWeight D c r x := by
  let p := PMF.uniform (U → Bool)
  have h : x ∈ p.support := by simp [p]
  exact mul_pos (ENNReal.toReal_pos ((p.mem_support_iff x).mp h) (p.apply_ne_top x)) hx

private lemma mean_pos (D : SamplingDesign U) (c r : U → ℝ)
    (x : U → Bool) (hx : 0 < vertexRoot D c r x) : 0 < surveyRootMean D c r := by
  apply lt_of_lt_of_le (weight_pos D c r x hx)
  exact Finset.single_le_sum (f := rootWeight D c r)
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) (Finset.mem_univ x)

/-- A conflict at one observation gives a uniform strictly positive margin,
without assuming an infimum is attained. -/
theorem certified_excess (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    {x z : U → Bool} (hx : 0 < vertexRoot D c r x) (hz : 0 < vertexRoot D c r z)
    {s : Finset U} (hs : s ∈ D.support)
    (ha : ∀ i ∈ s, surveyVertex c r x i = surveyVertex c r z i)
    (hne : rootTarget D c r t x s ≠ rootTarget D c r t z s) :
    0 < excess D c r t s x z ∧
      ∀ B, BoxBudget D c r B → t ^ 2 + excess D c r t s x z ≤ B := by
  have hx' := weight_pos D c r x hx
  have hz' := weight_pos D c r z hz
  have hden := mul_pos (add_pos hx' hz') (mean_pos D c r x hx)
  constructor
  · exact div_pos (mul_pos
      (ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s))
      (mul_pos (mul_pos hx' hz') (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))) hden
  · rintro B ⟨T, hT, hB⟩
    have hdiff : x ≠ z := fun h => hne (h ▸ rfl)
    have h := two_vertex_penalty D c r T hp hr hT he
      (fun u => hB _ (feasible_vertex c r hr u)) hdiff hs ha
    rw [add_comm, ← le_sub_iff_add_le, excess, div_le_iff₀ hden]
    exact h.trans_eq (by ring)

/-- For a strictly positive profile, failure to attain the bound always
has a two-vertex quantitative certificate. -/
lemma exists_excess_of_failure (D : SamplingDesign U) (c r : U → ℝ)
    (hp : ∀ i, 0 < inclusionProb D i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 < t) (he : t * surveyRootMean D c r = surveyRiskFloor D r)
    (hpos : ∀ x, 0 < vertexRoot D c r x)
    (h : ¬BoxBudget D c r (t ^ 2)) :
    ∃ s ∈ D.support, ∃ x z, (∀ i ∈ s, surveyVertex c r x i = surveyVertex c r z i) ∧
      0 < excess D c r t s x z ∧
      ∀ B, BoxBudget D c r B → t ^ 2 + excess D c r t s x z ≤ B := by
  rw [box_iff_observable_of_pos D c r hp hr ht he hpos, EndpointObservable] at h
  push Not at h
  obtain ⟨s, hs, x, z, ha, hne⟩ := h
  exact ⟨s, hs, x, z, ha, certified_excess D c r hp hr he (hpos x) (hpos z) hs ha hne⟩

end

end StatLean.ExperimentalDesign.RootRisk
