import StatLean.ExperimentalDesign.SurveySampling.VarianceContrasts
import StatLean.ExperimentalDesign.SurveySampling.ParityPanels

/-!
# Lower bounds for the variance of the complete report

The response is any fixed vector in the nine-dimensional unit box. All
bounds apply to the full report for the variance of the Horvitz--Thompson
total. The interval containing all biases can be translated freely.

We derive two certificates for the same design. The first preserves
a signed contrast and uses the residual at a common observation. The second
uses four populations split into two groups. Both use the two-point variance
principle of Derumigny and Schmidt-Hieber (arXiv:2006.00278v4, Lemma 2.1).
Attainability of the larger bound remains open here.
-/

/-!
## Transferring the signed moment to other populations

It is enough to reproduce the two anchor lists on each extra observation.
The pairing chosen for the subsequent variance bound has no role in
the signed moment calculation.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

/-- Two integral populations, keeping the coordinate labels fixed. -/
abbrev Duo := (Site → ℤ) × (Site → ℤ)

/-- Read an integral population as a real response vector. -/
def response (x : Site → ℤ) (i : Site) : ℝ := x i

/-- The product observed on a new sample, zero on the common samples. -/
def contrastSign (Q : SamplingDesign Site) (x : Site → ℤ) (s : Finset Site) : ℝ :=
  extra Q s * ∏ i ∈ s, response x i

/-- List all the records on a panel, preserving multiplicity. -/
def profiles (r : List Site) (l : List Duo) : List (List ℤ) :=
  l.flatMap (fun z => [r.map z.1, r.map z.2])

/-- Five copies of a list of records. -/
def fiveCopies {A : Type*} (l : List A) : List A := l ++ l ++ l ++ l ++ l

private lemma profile_sum (r : List Site) (l : List Duo) (k : List ℤ → ℝ)
    (g : (Site → ℤ) → ℝ) (hg : ∀ x, k (r.map x) = g x) :
    ((profiles r l).map k).sum = (l.map (fun z => g z.1 + g z.2)).sum := by
  induction l with
  | nil => simp [profiles]
  | cons z zs ih =>
    simp only [profiles, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil, add_zero, hg] at ih ⊢
    rw [ih]

variable {P Q : SamplingDesign Site} {T : (Site → ℝ) → Finset Site → ℝ}
  {l : List Duo}

private lemma agree_profile (ht : IsSampleObservable P T) {s : Finset Site}
    (hs : s ∈ P.support) {r : List Site} (hr : s = r.toFinset)
    (he : List.Perm (profiles r l) (fiveCopies (profiles r anchors))) :
    (l.map (fun z => contrastSign Q z.1 s * T (response z.1) s +
      contrastSign Q z.2 s * T (response z.2) s)).sum =
    5 * (anchors.map (fun z => contrastSign Q z.1 s * T (response z.1) s +
      contrastSign Q z.2 s * T (response z.2) s)).sum := by
  classical
  let g (x : Site → ℤ) := contrastSign Q x s * T (response x) s
  let k (u : List ℤ) := if h : ∃ x : Site → ℤ, r.map x = u then g h.choose else 0
  have hg (x : Site → ℤ) : k (r.map x) = g x := by
    have hh : ∃ z : Site → ℤ, r.map z = r.map x := ⟨x, rfl⟩
    dsimp only [k]
    rw [dite_eq_left hh]
    have ha : ∀ i ∈ s, response hh.choose i = response x i := by
      intro i hi
      rw [hr, List.mem_toFinset] at hi
      exact congrArg Int.cast (List.map_eq_map_iff.mp hh.choose_spec i hi)
    dsimp only [g, contrastSign]
    rw [ht _ hs _ _ ha, prod_congr rfl ha]
  have hk := (he.map k).sum_eq
  simp only [fiveCopies, List.map_append, List.sum_append, profile_sum _ _ k g hg] at hk
  change (l.map (fun z => g z.1 + g z.2)).sum =
    5 * (anchors.map (fun z => g z.1 + g z.2)).sum
  linarith only [hk]

private lemma one_table (h : Extension P Q) (ht : IsSampleObservable P T)
    (he : ∀ r ∈ decisive, List.Perm (profiles r l) (fiveCopies (profiles r anchors)))
    (s : Finset Site) (hs : s ∈ P.support) :
    (l.map (fun z => contrastSign Q z.1 s * T (response z.1) s +
      contrastSign Q z.2 s * T (response z.2) s)).sum =
    5 * (anchors.map (fun z => extra Q s * T (response z.2) s -
      extra Q s * T (response z.1) s)).sum := by
  by_cases hq : s ∈ Q.support
  · simp [contrastSign, extra, hq]
  obtain ⟨r, hr, ha⟩ := h.added s hs hq
  have hsr := decisive_exact h.full hs hr ha
  rw [agree_profile (Q := Q) ht hs hsr (he r hr)]
  congr 2
  apply List.map_congr_left
  intro z hz
  have hb : ∀ v ∈ decisive, ∀ x ∈ anchors, (∏ i ∈ v.toFinset, x.1 i) = -1 ∧
      (∏ i ∈ v.toFinset, x.2 i) = 1 := by decide +kernel
  have hu : (∏ i ∈ s, response z.1 i) = -1 := by
    rw [hsr]
    unfold response
    exact_mod_cast (hb r hr z hz).1
  have hv : (∏ i ∈ s, response z.2 i) = 1 := by
    rw [hsr]
    unfold response
    exact_mod_cast (hb r hr z hz).2
  rw [contrastSign, contrastSign, hu, hv]
  ring

/-- Each balanced record table forces the same aggregate moment for
every observable report, even though the populations themselves differ. -/
theorem signed_table_bound (h : Extension P Q) (ht : IsSampleObservable P T)
    {a b d : ℝ} (hb : Within P T a b) (hw : b - a ≤ 24 - 2 * d)
    (he : ∀ r ∈ decisive, List.Perm (profiles r l) (fiveCopies (profiles r anchors))) :
    80 * d ≤ (l.map (fun z => signedMoment P (contrastSign Q z.1) (T (response z.1)) +
      signedMoment P (contrastSign Q z.2) (T (response z.2)))).sum := by
  obtain ⟨R, hR, hE⟩ := remove_extra (star_positive h.full) (star_positive h.base)
    (fun i j hij => (h.full i j).mpr ((h.base i j).mp hij)) ht
  have ha := anchor_contrast h.base h.ordinary hw hR (fun y => extraMean P Q (T y)) (by
    intro y hy
    rw [hE, sub_add_cancel]
    exact hb y hy)
  have hx : (l.map (fun z => signedMoment P (contrastSign Q z.1) (T (response z.1)) +
      signedMoment P (contrastSign Q z.2) (T (response z.2)))).sum =
      5 * (anchors.map (fun z => extraMean P Q (T (response z.2)) -
        extraMean P Q (T (response z.1)))).sum := by
    simp only [signedMoment, extraMean, ← pmfExpect_add, ← pmfExpect_sub, expect_list]
    rw [← pmfExpect_smul]
    exact pmfExpect_congr_on_support P (one_table h ht he)
  rw [hx]
  change 16 * d ≤ (anchors.map (fun z => extraMean P Q (T (response z.2)) -
    extraMean P Q (T (response z.1)))).sum at ha
  linarith only [ha]

end

end StatLean.ExperimentalDesign.ObservationWidth

/-!
## Computing moments from the two designs on nine units

All certificates for particular populations use integer sums over
the actual samples. The moment identities here link those sums to the
variance of the total, the report and its signed contrast.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth.Parity

noncomputable section

/-- The sample consisting of all four inner units. -/
def innerSample : Finset Site := {0, 1, 2, 3}

/-- Integer numerator of the target variance with denominator 64. -/
def targetNum (b : Bool) (x : Site → ℤ) : ℤ :=
  9 * (∑ j : Fin 13, (mass j : ℤ) * (∑ i ∈ rows b j, x i) ^ 2) - 64 * (∑ i, x i) ^ 2

/-- Signed first moment before multiplication by the mixture weight divided by 36. -/
def signedNum (x : Site → ℤ) : ℤ :=
  ∑ j : Fin 13, (mass j : ℤ) * ((tag j : ℤ) * ∏ i ∈ rows true j, x i)

/-- Sign populations on which the contrast does not change the mean. -/
def Balanced (x : Site → ℤ) : Prop :=
  (∀ i, x i ^ 2 = 1) ∧ signedNum x = 0

/-- Direct enumeration suffices for the finite sign certificate. -/
instance instBalanced (x : Site → ℤ) : Decidable (Balanced x) := by
  unfold Balanced
  infer_instance

variable (t : Set.Ico (0 : ℝ) 1)

/-- Every unit has the same inclusion rate regardless of the mixing weight. -/
lemma rate (i : Site) : inclusionProb (mixture t) i = 4 / 9 := by
  rw [inclusionProb, average]
  change (1 - t.val) * inclusionProb (fixed false) i + t.val * inclusionProb (fixed true) i = _
  rw [equal_chances, equal_chances]
  ring

/-- The two labels for the all-inner set in the even design are aggregated. -/
lemma inner_probability : (mixture t innerSample).toReal = (13 - t.val) / 36 := by
  let f (s : Finset Site) : ℝ := if s = innerSample then 1 else 0
  have he : pmfExpect (mixture t) f = (mixture t innerSample).toReal := by
    simp [pmfExpect, f]
  have hp : ∀ b j, rows b j = innerSample ↔ j = 0 ∨ (b = false ∧ j = 5) := by
    decide +kernel
  rw [← he, average, draw, draw]
  simp only [f, hp]
  norm_num [Fin.sum_univ_succ, mass]
  ring

/-- The common observation has positive probability throughout the family. -/
lemma inner_support : innerSample ∈ (mixture t).support := by
  by_contra hn
  have hp := inner_probability t
  rw [((mixture t).apply_eq_zero_iff _).mpr hn, ENNReal.toReal_zero] at hp
  linarith only [hp, t.property.2]

private lemma inner_in : innerSample ∈ (fixed false).support := by
  let t : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  have hh := (cases_mixture t _).mp (inner_support t)
  exact hh.resolve_right (fun h => (lt_irrefl 0) h.1)

private lemma second_label (x : Site → ℤ) (b : Bool) :
    pmfExpect (fixed b) (fun s => horvitzThompson (mixture t) (response x) s ^ 2) =
    (9 : ℝ) / 64 * ↑(∑ j : Fin 13, (mass j : ℤ) * (∑ i ∈ rows b j, x i) ^ 2) := by
  have h (s) : horvitzThompson (mixture t) (response x) s =
      (9 : ℝ) / 4 * ↑(∑ i ∈ s, x i) := by
    rw [horvitzThompson, Int.cast_sum, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [rate, response]
    ring
  rw [draw, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [h, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  ring

/-- Exact target for integral responses computed without any estimator assumptions. -/
lemma target_value (x : Site → ℤ) :
    pmfVar (mixture t) (horvitzThompson (mixture t) (response x)) =
    ((1 - t.val) * targetNum false x + t.val * targetNum true x) / 64 := by
  have hp (i) : 0 < inclusionProb (mixture t) i := by rw [rate]; norm_num
  rw [pmfVar_eq_expect_sq_sub_sq, horvitzThompson_unbiased _ _ hp, average,
    second_label, second_label]
  unfold targetNum response populationTotal
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_sum]
  ring

private lemma signed_first (x : Site → ℤ) (hx : Balanced x) :
    pmfExpect (mixture t) (contrastSign (fixed false) x) = 0 := by
  have he : pmfExpect (fixed false) (contrastSign (fixed false) x) = 0 := by
    rw [← pmfExpect_const (fixed false) 0]
    exact pmfExpect_congr_on_support _ fun s hs => by simp [contrastSign, extra, hs]
  have ho : pmfExpect (fixed true) (contrastSign (fixed false) x) =
      (signedNum x : ℝ) / 36 := by
    rw [draw, signedNum, Int.cast_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [contrastSign, response, extra_tag, Int.cast_mul, Int.cast_natCast, Int.cast_prod]
    ring
  rw [average, he, ho, hx.2]
  simp

/-- Balanced sign populations lie in the full response box. -/
lemma Balanced.box {x : Site → ℤ} (h : Balanced x) (i : Site) : |response x i| ≤ 1 := by
  have he : response x i ^ 2 = 1 := by unfold response; exact_mod_cast h.1 i
  rw [abs_le]
  constructor <;> nlinarith only [he, sq_nonneg (response x i - 1), sq_nonneg (response x i + 1)]

/-- Every balanced sign population satisfies the moment hypotheses of
the paired variance bound at the all-inner observation. -/
lemma balanced_record {x : Site → ℤ} (h : Balanced x) {g : Finset Site → ℝ} {B : ℝ}
    (hb : pmfVar (mixture t) g ≤ B) :
    RecordBound (mixture t) innerSample (2 * t.val / 9) B g (contrastSign (fixed false) x) := by
  refine ⟨by rw [contrastSign, extra, ite_eq_left inner_in, zero_mul], signed_first t x h, ?_, hb⟩
  rw [← mass_extra, frequency]
  apply pmfExpect_congr_on_support
  intro s _
  have hi (i) : response x i ^ 2 = 1 := by unfold response; exact_mod_cast h.1 i
  rw [contrastSign, mul_pow, ← prod_pow]
  simp only [hi, prod_const_one, mul_one]
  unfold extra
  split <;> norm_num

end

end StatLean.ExperimentalDesign.ObservationWidth.Parity

/-!
## Variance of the entire report on nine units

Two groups of eight pairs have large target differences at a shared
sample. Another twenty-four pairs restore balance on the extra samples.
No claim of optimality over all reports is made for this lower bound.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth.Parity

noncomputable section

variable (t : Set.Ico (0 : ℝ) 1) {a b B d : ℝ}
  {T : (Site → ℝ) → Finset Site → ℝ}

/-- Design variance of the total estimator for a given sign population. -/
private def target (x : Site → ℤ) : ℝ :=
  pmfVar (mixture t) (horvitzThompson (mixture t) (response x))

/-- Squared separation of the required expectations after allowing for the bias. -/
private def gap (d : ℝ) (z : Duo) : ℝ :=
  (max 0 (target t z.2 - target t z.1 - (24 - 2 * d))) ^ 2

private lemma separated (hb : Within (mixture t) T a b) (hw : b - a ≤ 24 - 2 * d)
    {z : Duo} (hx : Balanced z.1) (hy : Balanced z.2) :
    gap t d z ≤ (pmfExpect (mixture t) (T (response z.1)) -
      pmfExpect (mixture t) (T (response z.2))) ^ 2 := by
  have hl := (hb _ hx.box).2
  have hr := (hb _ hy.box).1
  unfold htVarianceBias at hl hr
  unfold gap target
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (le_max_left ..)]
  exact max_le (abs_nonneg _) (le_trans (by linarith only [hl, hr, hw]) (neg_le_abs _))

private lemma project (ht : IsSampleObservable (mixture t) T)
    (hb : Within (mixture t) T a b) (hw : b - a ≤ 24 - 2 * d)
    (hB : ∀ y, (∀ i, |y i| ≤ 1) → pmfVar (mixture t) (T y) ≤ B)
    (ht0 : 0 < t.val) (hd : 0 ≤ d) (l : List Duo) (hn : l.length = 40)
    (hp : ∀ z ∈ l, Balanced z.1 ∧ Balanced z.2 ∧ ∀ i ∈ innerSample, z.1 i = z.2 i)
    (he : ∀ r ∈ decisive, List.Perm (profiles r l) (fiveCopies (profiles r anchors))) :
    d ^ 2 / (2 * t.val / 9) + ((13 - t.val) / (23 + t.val)) * (l.map (gap t d)).sum / 160 ≤
      B := by
  let f (z : Duo) := T (response z.1)
  let g (z : Duo) := T (response z.2)
  let H (z : Duo) := contrastSign (fixed false) z.1
  let K (z : Duo) := contrastSign (fixed false) z.2
  have hs (z) (hz : z ∈ l) : f z innerSample = g z innerSample := by
    exact ht _ (inner_support t) _ _ (fun i hi => congrArg Int.cast ((hp z hz).2.2 i hi))
  have hc : 2 * l.length * d ≤ (l.map (fun z =>
      signedMoment (mixture t) (H z) (f z) + signedMoment (mixture t) (K z) (g z))).sum := by
    rw [hn, show 2 * ((40 : ℕ) : ℝ) = 80 by norm_num]
    exact signed_table_bound (enlarges t) ht hb hw he
  have hl : (13 - t.val) / 36 < 1 := by linarith only [ht0]
  have hm : 0 < 2 * t.val / 9 := by positivity
  have h := paired_variance (B := B) (inner_probability t) hl hm hd l f g H K (gap t d)
    (fun z hz => balanced_record t (hp z hz).1 (hB _ (hp z hz).1.box))
    (fun z hz => balanced_record t (hp z hz).2.1 (hB _ (hp z hz).2.1.box))
    hs (fun z hz => separated t hb hw (hp z hz).1 (hp z hz).2.1) hc
  have hdiv : (13 - t.val) / 36 / (1 - (13 - t.val) / 36) =
      (13 - t.val) / (23 + t.val) := by
    have h₁ := sub_pos.mpr hl
    have h₂ : 0 < 23 + t.val := by positivity
    rw [div_eq_div_iff h₁.ne' h₂.ne']
    ring
  rw [hdiv, hn, show ((40 : ℕ) : ℝ) = 40 by norm_num] at h
  linarith only [h]

private lemma fixed_gaps (l : List Duo) (hn : l.length = 8) (n : ℤ)
    (hnn : 1536 ≤ n) (hd : 0 ≤ d)
    (h : ∀ z ∈ l, ∀ b, targetNum b z.2 - targetNum b z.1 = n) :
    (l.map (gap t d)).sum = 8 * ((n : ℝ) / 64 - 24 + 2 * d) ^ 2 := by
  have he (z) (hz : z ∈ l) : target t z.2 - target t z.1 = (n : ℝ) / 64 := by
    have hr (b) : (targetNum b z.2 : ℝ) - targetNum b z.1 = n := by
      exact_mod_cast h z hz b
    unfold target
    rw [target_value, target_value, ← sub_div]
    rw [sub_eq_iff_eq_add.mp (hr false), sub_eq_iff_eq_add.mp (hr true)]
    ring
  have hi : (1536 : ℝ) ≤ n := by exact_mod_cast hnn
  have hk : l.map (gap t d) = l.map (fun _ => ((n : ℝ) / 64 - 24 + 2 * d) ^ 2) := by
    apply List.map_congr_left
    intro z hz
    rw [gap, he z hz, max_eq_right (by linarith only [hi, hd])]
    ring
  rw [hk, List.map_const', List.sum_replicate, hn, nsmul_eq_mul]
  norm_num

-- In the first group the inner responses agree and the two leaf vectors
-- have a single exceptional sign. In the second the roles are reversed.
/-- Arm signs with one exceptional sign, followed by the majority sign. -/
private def signs : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(1, -1, -1, -1, -1), (-1, 1, -1, -1, -1), (-1, -1, 1, -1, -1), (1, 1, 1, -1, 1),
    (-1, -1, -1, 1, -1), (1, 1, -1, 1, 1), (1, -1, 1, 1, 1), (-1, 1, 1, 1, 1)]

/-- Eight pairs with constant inner responses and one exceptional leaf. -/
private def firstGroup : List Duo :=
  signs.map fun ⟨i, j, k, m, c⟩ =>
    (![c, c, c, c, i, j, k, m, c], ![c, c, c, c, -i, -j, -k, -m, -c])

/-- Eight pairs with one exceptional inner response and equal leaves. -/
private def secondGroup : List Duo :=
  signs.map fun ⟨i, j, k, m, c⟩ =>
    (![i, j, k, m, c, c, c, c, -c], ![i, j, k, m, -c, -c, -c, -c, -c])

-- Use each of the four possible (inner, leaf) signs once.
/-- Twenty-four coincident pairs completing all the required projections. -/
private def thirdGroup : List Duo :=
  [((1 : ℤ), (1 : ℤ), (-1 : ℤ), (-1 : ℤ)), (1, -1, 1, -1), (1, -1, -1, 1),
    (-1, -1, 1, 1), (-1, 1, -1, 1), (-1, 1, 1, -1)].flatMap fun v =>
    [(1 : ℤ), -1].flatMap fun a => [(1 : ℤ), -1].map fun b =>
      let y : Site → ℤ := ![v.1, v.2.1, v.2.2.1, v.2.2.2, a,
        if v.1 = v.2.1 then -a else b,
        if v.1 = v.2.2.1 then -a else if v.1 = v.2.1 then b else -b,
        if v.1 = v.2.2.2 then -a else -b, 1]
      (y, y)

/-- The forty pairs used for the common observation bound. -/
private def paired : List Duo := firstGroup ++ secondGroup ++ thirdGroup

private lemma regular : ∀ z ∈ paired, Balanced z.1 ∧ Balanced z.2 ∧
    ∀ i ∈ innerSample, z.1 i = z.2 i := by
  decide +kernel

private lemma tables : ∀ r ∈ decisive,
    List.Perm (profiles r paired) (fiveCopies (profiles r anchors)) := by
  decide +kernel

private lemma summed_gaps (hd : 0 ≤ d) (hu : d ≤ 1) :
    (paired.map (gap t d)).sum =
    8 * ((69 / 4 + 2 * d) ^ 2 + (49 / 4 + 2 * d) ^ 2) := by
  have ha := fixed_gaps t firstGroup (by decide) 2640 (by decide) hd (by decide +kernel)
  have hb := fixed_gaps t secondGroup (by decide) 2320 (by decide) hd (by decide +kernel)
  have he : ∀ z ∈ thirdGroup, ∀ i, z.1 i = z.2 i := by decide +kernel
  have hz : thirdGroup.map (gap t d) = thirdGroup.map (fun _ => (0 : ℝ)) := by
    apply List.map_congr_left
    intro z hz
    rw [gap, funext (he z hz), sub_self, max_eq_left (by linarith only [hu])]
    norm_num
  rw [paired, List.map_append, List.map_append, List.sum_append, List.sum_append, ha, hb, hz]
  simp only [List.map_const', List.sum_replicate, smul_zero]
  norm_num
  ring

/-- In the mixture with unchanged three-unit projections the worst
variance of the entire report has an additive lower bound. The first
term comes from the extra observations. The second is forced by the
shared all-inner record after subtracting the signed direction. -/
theorem mixture_report_variance (ht0 : 0 < t.val) (hd : 0 ≤ d) (hu : d ≤ 1)
    (ht : IsSampleObservable (mixture t) T)
    (hb : Within (mixture t) T a b) (hw : b - a ≤ 24 - 2 * d)
    (hB : ∀ y, (∀ i, |y i| ≤ 1) → pmfVar (mixture t) (T y) ≤ B) :
    d ^ 2 / (2 * t.val / 9) + (13 - t.val) / (23 + t.val) *
      ((69 / 4 + 2 * d) ^ 2 + (49 / 4 + 2 * d) ^ 2) / 20 ≤ B := by
  have h := project t ht hb hw hB ht0 hd paired (by decide) regular tables
  rw [summed_gaps t hd hu] at h
  convert h using 1
  ring

/-- At the least possible width the variance still includes a strictly
positive term beyond the reciprocal of the odd-panel probability. -/
theorem minimum_width_variance (ht0 : 0 < t.val) (ht : IsSampleObservable (mixture t) T)
    (hb : Within (mixture t) T a b) (hw : b - a ≤ 22)
    (hB : ∀ y, (∀ i, |y i| ≤ 1) → pmfVar (mixture t) (T y) ≤ B) :
    1 / (2 * t.val / 9) + (13 - t.val) / (23 + t.val) * (4589 / 160) ≤ B := by
  have h := mixture_report_variance t ht0 zero_le_one le_rfl ht hb (by linarith only [hw]) hB
  convert h using 1
  ring

end

end StatLean.ExperimentalDesign.ObservationWidth.Parity

/-!
## A second variance obstruction in the nine-unit example

Use four populations, constant on the inner units and constant on the
remaining five. The only observations distinguishing the diagonals have
at least one member from each group.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth.Parity

noncomputable section

/-- Indicator for a sample meeting both parts of the partition. -/
private def both (s : Finset Site) : ℕ :=
  if (∃ i ∈ s, i ∈ innerSample) ∧ (∃ i ∈ s, i ∉ innerSample) then 1 else 0

/-- One constant on the inner units and another on their complement. -/
private def pattern (a b : ℤ) (i : Site) : ℤ := if i ∈ innerSample then a else b

private lemma both_total (b : Bool) :
    pmfExpect (fixed b) (fun s => (both s : ℝ)) = (if b then 8 else 6) / 36 := by
  have hn : ∀ v, (∑ i, mass i * both (rows v i)) = if v then 8 else 6 := by
    decide +kernel
  have he : (if b then 8 else 6 : ℝ) = ↑(∑ i, mass i * both (rows b i)) := by
    rw [hn]
    cases b <;> norm_num
  rw [draw, he, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_mul]; ring

private lemma box_pattern (a b : ℤ) (ha : |a| = 1) (hb : |b| = 1) (i : Site) :
    |response (pattern a b) i| ≤ 1 := by
  unfold response
  have h : |pattern a b i| ≤ 1 := by
    unfold pattern
    split
    · exact ha.le
    exact hb.le
  exact_mod_cast h

variable (t : Set.Ico (0 : ℝ) 1)

private lemma pattern_target (a b : ℤ) (n : ℤ)
    (h : ∀ v, targetNum v (pattern a b) = n) :
    pmfVar (mixture t) (horvitzThompson (mixture t) (response (pattern a b))) =
      (n : ℝ) / 64 := by
  rw [target_value, h, h]
  ring

private lemma cancel {T : (Site → ℝ) → Finset Site → ℝ}
    (ht : IsSampleObservable (mixture t) T) (s : Finset Site) (hs : s ∈ (mixture t).support)
    (hz : (both s : ℝ) = 0) :
    T (response (pattern 1 (-1))) s + T (response (pattern (-1) 1)) s =
    T (response (pattern 1 1)) s + T (response (pattern (-1) (-1))) s := by
  have hm : ¬ ((∃ i ∈ s, i ∈ innerSample) ∧ (∃ i ∈ s, i ∉ innerSample)) := by
    intro he
    simp [both, he] at hz
  by_cases h : ∃ i ∈ s, i ∈ innerSample
  · have hx (i) (hi : i ∈ s) : i ∈ innerSample := by
      by_contra hn
      exact hm ⟨h, i, hi, hn⟩
    exact congrArg₂ (· + ·) (ht s hs _ _ (fun i hi => by simp [response, pattern, hx i hi]))
      (ht s hs _ _ (fun i hi => by simp [response, pattern, hx i hi]))
  have hx (i) (hi : i ∈ s) : i ∉ innerSample := fun hn => h ⟨i, hi, hn⟩
  rw [add_comm]
  exact congrArg₂ (· + ·) (ht s hs _ _ (fun i hi => by simp [response, pattern, hx i hi]))
    (ht s hs _ _ (fun i hi => by simp [response, pattern, hx i hi]))

/-- If the available bias width is at most 24 minus twice d, the full
report also pays for learning the interaction between the two groups.
This constraint and the paired variance bound apply simultaneously. -/
theorem mixture_interaction {T : (Site → ℝ) → Finset Site → ℝ} {a b d B : ℝ}
    (hd : 0 ≤ d) (ht : IsSampleObservable (mixture t) T)
    (hb : Within (mixture t) T a b) (hw : b - a ≤ 24 - 2 * d)
    (hB : ∀ y, (∀ i, |y i| ≤ 1) → pmfVar (mixture t) (T y) ≤ B) :
    (15 - t.val) * (85 / 4 + d) ^ 2 ≤ (3 + t.val) * B := by
  have hj (s : Finset Site) : (both s : ℝ) = 0 ∨ (both s : ℝ) = 1 := by
    unfold both
    split <;> simp
  have he : pmfExpect (mixture t) (fun s => (both s : ℝ)) = (3 + t.val) / 18 := by
    rw [average, both_total, both_total]
    norm_num
    ring
  have hr : 0 < (3 + t.val) / 18 := by linarith only [t.property.1]
  have h₁ := box_pattern 1 (-1) (by norm_num) (by norm_num)
  have h₂ := box_pattern (-1) 1 (by norm_num) (by norm_num)
  have h₃ := box_pattern 1 1 (by norm_num) (by norm_num)
  have h₄ := box_pattern (-1) (-1) (by norm_num) (by norm_num)
  have hx (y : Site → ℝ) (hy : ∀ i, |y i| ≤ 1) :
      pmfExpect (mixture t) (T y) - pmfVar (mixture t) (horvitzThompson (mixture t) y) ∈
        Set.Icc a b := hb y hy
  have h := rectangle_variance _ _ _ _ _ hj he hr (cancel t ht)
    (hx _ h₁) (hx _ h₂) (hx _ h₃) (hx _ h₄)
    (hB _ h₁) (hB _ h₂) (hB _ h₃) (hB _ h₄)
    (show 0 ≤ 85 / 4 + d by positivity) (by
      rw [pattern_target t 1 (-1) 4256 (by decide +kernel),
        pattern_target t (-1) 1 4256 (by decide +kernel),
        pattern_target t 1 1 0 (by decide +kernel),
        pattern_target t (-1) (-1) 0 (by decide +kernel)]
      push_cast
      linarith only [hw])
  linarith only [h]

end

end StatLean.ExperimentalDesign.ObservationWidth.Parity
