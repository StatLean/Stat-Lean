import StatLean.ExperimentalDesign.SurveySampling.ObservationWidth

/-!
# Which parts of the observation structure determine attainable intervals?

The designs can have different positive probabilities and different numerical
variance targets. A transfer argument starts from the missing-pair formula of
Aronow and Samii (2013), Section 2. The refinement by even subsets follows by
symmetrizing the finite dual certificate on the response box. It applies without
a bound on the individual reports or their variance.
-/

/-!
## Moving variance reports between sampling designs

The target variance changes even when both designs can observe the
same pairs. That change can be compensated by a report on the common
samples. Thus removing extra panels affects the bias only through the
mean contribution of the discarded reports.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

variable {U : Type*} [Fintype U] {P Q : SamplingDesign U}

/-- Use the probability ratio on the overlap. On an unsupported target
sample the value is immaterial, and a zero source probability gives zero. -/
def adjust (P Q : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ)
    (y : U → ℝ) (s : Finset U) : ℝ :=
  (P s).toReal * T y s / (Q s).toReal

open Classical in
/-- Indicator of a panel outside the specified common support. -/
def extra (Q : SamplingDesign U) (s : Finset U) : ℝ :=
  if s ∈ Q.support then 0 else 1

/-- Mass that P puts outside the support of Q. -/
def frequency (P Q : SamplingDesign U) : ℝ := pmfExpect P (extra Q)

/-- Contribution to the design mean from just the additional panels. -/
def extraMean (P Q : SamplingDesign U) (g : Finset U → ℝ) : ℝ :=
  pmfExpect P fun s => extra Q s * g s

variable {T : (U → ℝ) → Finset U → ℝ}

omit [Fintype U] in
/-- The reweighted statistic only uses observed information on its new support. -/
lemma adjust_observed (h : IsSampleObservable P T) (Q : SamplingDesign U) :
    IsSampleObservable Q (adjust P Q T) := by
  intro s _ y z hy
  by_cases hs : s ∈ P.support
  · rw [adjust, adjust, h s hs y z hy]
  simp [adjust, (P.apply_eq_zero_iff s).mpr hs]

/-- The change of measure accounts separately for panels outside the overlap. -/
lemma adjust_expect (P Q : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ) (y : U → ℝ) :
    pmfExpect Q (adjust P Q T y) = pmfExpect P (T y) - extraMean P Q (T y) := by
  simp only [adjust, extraMean, pmfExpect, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ Q.support
  · have h := ENNReal.toReal_pos ((Q.mem_support_iff s).mp hs) (Q.apply_ne_top s)
    simp only [extra, ite_eq_left hs, zero_mul, mul_zero, sub_zero, mul_div_cancel₀ _ h.ne']
  simp [extra, hs, (Q.apply_eq_zero_iff s).mpr hs]

/-- When every original sample is still possible, no mean is lost. -/
lemma adjust_full (hi : P.support ⊆ Q.support) (T : (U → ℝ) → Finset U → ℝ) (y : U → ℝ) :
    pmfExpect Q (adjust P Q T y) = pmfExpect P (T y) := by
  have he : extraMean P Q (T y) = 0 := by
    rw [← pmfExpect_const P (0 : ℝ)]
    exact pmfExpect_congr_on_support P fun s hs => by simp [extra, hi hs]
  rw [adjust_expect, he, sub_zero]

private lemma available_sum {ι : Type*} [Fintype ι] (f : ι → (U → ℝ) → ℝ)
    (h : ∀ i, Available Q (f i)) : Available Q (fun y => ∑ i, f i y) := by
  choose R hR he using h
  refine ⟨fun y s => ∑ i, R i y s, ?_, ?_⟩
  · intro s hs y z hy
    exact sum_congr rfl (fun i _ => hR i s hs y z hy)
  intro y
  rw [pmfExpect_sum]
  exact sum_congr rfl (fun i _ => he i y)

private lemma available_sub {f g : (U → ℝ) → ℝ} (hf : Available Q f) (hg : Available Q g) :
    Available Q (fun y => f y - g y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using available_add hf (available_mul (-1) hg)

variable [DecidableEq U]

private lemma second (P : SamplingDesign U) (y : U → ℝ) :
    pmfExpect P (fun s => horvitzThompson P y s ^ 2) =
      ∑ i, ∑ j, (y i / inclusionProb P i * (y j / inclusionProb P j)) *
        pairInclusionProb P i j := by
  have h (s : Finset U) : horvitzThompson P y s ^ 2 =
      ∑ i, ∑ j, (y i / inclusionProb P i * (y j / inclusionProb P j)) *
        (inclusionIndicator i s * inclusionIndicator j s) := by
    rw [horvitzThompson_eq_sum_indicator, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [h, pmfExpect_sum, pmfExpect_smul, pairInclusionProb]

private lemma transferable (h : ∀ i j, pairInclusionProb Q i j = 0 →
    pairInclusionProb P i j = 0) :
    Available Q (fun y => pmfExpect P (fun s => horvitzThompson P y s ^ 2)) := by
  simp_rw [second]
  apply available_sum
  intro i
  apply available_sum
  intro j
  by_cases he : pairInclusionProb Q i j = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ _ => rfl, fun y => ?_⟩
    simp only [pmfExpect_const, h i j he, mul_zero]
  obtain ⟨s, hs, hi, hj⟩ := (pair_supported Q i j).mp he
  apply available_single s hs
  intro y z hy
  rw [hy i hi, hy j hj]

/-- The difference of the two population variance functions is observable
in expectation on the common design. Matching numerical pair rates is unnecessary. -/
theorem variance_change (hp : ∀ i, 0 < inclusionProb P i) (hq : ∀ i, 0 < inclusionProb Q i)
    (h : ∀ i j, pairInclusionProb Q i j = 0 → pairInclusionProb P i j = 0) :
    Available Q (fun y => pmfVar P (horvitzThompson P y) - pmfVar Q (horvitzThompson Q y)) := by
  have ha := available_sub (transferable h) (transferable (P := Q) (fun _ _ e => e))
  simp only [pmfVar_eq_expect_sq_sub_sq, horvitzThompson_unbiased P _ hp,
    horvitzThompson_unbiased Q _ hq, sub_sub_sub_cancel_right]
  exact ha

/-- Dropping the additional panels changes the bias only by their
design-weighted contribution, after the variance target is adjusted. -/
lemma remove_extra (hp : ∀ i, 0 < inclusionProb P i) (hq : ∀ i, 0 < inclusionProb Q i)
    (h : ∀ i j, pairInclusionProb Q i j = 0 → pairInclusionProb P i j = 0)
    (ht : IsSampleObservable P T) :
    ∃ R, IsSampleObservable Q R ∧ ∀ y,
      htVarianceBias Q R y = htVarianceBias P T y - extraMean P Q (T y) := by
  obtain ⟨V, ho, he⟩ := variance_change hp hq h
  refine ⟨fun y s => adjust P Q T y s - V y s, ?_, fun y => ?_⟩
  · exact fun s hs y z hy => congrArg₂ (· - ·)
      (adjust_observed ht Q s hs y z hy) (ho s hs y z hy)
  rw [htVarianceBias, htVarianceBias, pmfExpect_sub, adjust_expect, he]
  ring

/-- In the reverse direction the common part can carry an arbitrary
observable correction at no charge to the additional panels. -/
lemma add_extra (hp : ∀ i, 0 < inclusionProb P i) (hq : ∀ i, 0 < inclusionProb Q i)
    (h : ∀ i j, pairInclusionProb Q i j = 0 → pairInclusionProb P i j = 0)
    (hi : Q.support ⊆ P.support) {f : (U → ℝ) → ℝ} (hf : Available Q f) :
    ∃ R, IsSampleObservable P R ∧
      (∀ y, htVarianceBias P R y = missingPairSum Q y + f y) ∧
      (∀ s, s ∉ Q.support → ∀ y, R y s = 0) := by
  obtain ⟨V, ho, he⟩ := available_add (variance_change hp hq h) hf
  let W := fun y s => htVarianceEstimate Q 0 y s + V y s
  have hw : IsSampleObservable Q W :=
    fun s hs y z hy => congrArg₂ (· + ·) (isSampleObservable_htVarianceEstimate Q 0 s hs y z hy)
      (ho s hs y z hy)
  refine ⟨adjust Q P W, adjust_observed hw P, fun y => ?_, fun s hs y => ?_⟩
  · have hb := htVarianceBias_estimate Q 0 y hq
    rw [htVarianceBias, sub_zero] at hb
    rw [htVarianceBias, adjust_full hi]
    unfold W
    rw [pmfExpect_add, he]
    linarith only [hb]
  simp [adjust, (Q.apply_eq_zero_iff s).mpr hs]

/-- Every observation under P can be made as part of a single possible
observation under Q. No comparison of the probabilities themselves is required. -/
def Refines (Q P : SamplingDesign U) : Prop :=
  ∀ s ∈ P.support, ∃ t ∈ Q.support, s ⊆ t

/-- A more informative family of panels can reproduce every attainable
bias function for the variance of the total estimator under its own design. -/
theorem reproduce (hp : ∀ i, 0 < inclusionProb P i) (hq : ∀ i, 0 < inclusionProb Q i)
    (hr : Refines Q P) (ht : IsSampleObservable P T) :
    ∃ R, IsSampleObservable Q R ∧ ∀ y, htVarianceBias Q R y = htVarianceBias P T y := by
  have he (i j : U) (h : pairInclusionProb Q i j = 0) : pairInclusionProb P i j = 0 := by
    by_contra hn
    obtain ⟨s, hs, hi, hj⟩ := (pair_supported P i j).mp hn
    obtain ⟨t, hw, hl⟩ := hr s hs
    exact (pair_supported Q i j).mpr ⟨t, hw, hl hi, hl hj⟩ h
  have hf : Available Q (fun y => pmfExpect P (T y)) := by
    unfold pmfExpect
    apply available_sum
    intro s
    by_cases hs : s ∈ P.support
    · obtain ⟨t, hw, hl⟩ := hr s hs
      apply available_single t hw
      intro y z h
      rw [ht s hs y z (fun i hi => h i (hl hi))]
    refine ⟨fun _ _ => 0, fun _ _ _ _ _ => rfl, fun y => ?_⟩
    simp [(P.apply_eq_zero_iff s).mpr hs, pmfExpect_const]
  obtain ⟨R, hR, hx⟩ := available_sub hf (variance_change hp hq he)
  refine ⟨R, hR, fun y => ?_⟩
  rw [htVarianceBias, htVarianceBias, hx]
  ring

/-- Enlarging the family of observable panels cannot increase the best
bias width, even if the pair probabilities and target variance change. -/
lemma widths_mono (hp : ∀ i, 0 < inclusionProb P i) (hq : ∀ i, 0 < inclusionProb Q i)
    (hr : Refines Q P) : widths P ⊆ widths Q := by
  rintro _ ⟨a, b, ⟨T, ht, hb⟩, rfl⟩
  obtain ⟨R, hR, he⟩ := reproduce hp hq hr ht
  exact ⟨a, b, ⟨R, hR, fun y hy => (he y).symm ▸ hb y hy⟩, rfl⟩

/-- Only the inclusion-maximal panels matter if report size is unrestricted. -/
lemma widths_equal (hp : ∀ i, 0 < inclusionProb P i) (hq : ∀ i, 0 < inclusionProb Q i)
    (hr : Refines Q P) (hs : Refines P Q) : widths P = widths Q :=
  Set.Subset.antisymm (widths_mono hp hq hr) (widths_mono hq hp hs)

end

end StatLean.ExperimentalDesign.ObservationWidth

/-!
## Even panel information controls variance-bias width

For an odd panel, every table invariant under simultaneous reversal
of the endpoint labels is determined by lower-order information. We
use the dual form: after symmetrization a signed weight vanishes on an
odd panel if it already vanishes on each one-person deletion. The box
may have unequal widths, including zero-width coordinates.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U] {P Q : SamplingDesign U}

/-- Every even-size subset observable under P is jointly observable under Q. -/
def EvenRefines (Q P : SamplingDesign U) : Prop :=
  ∀ s ∈ P.support, ∀ r : Finset U, r ⊆ s → Even r.card → ∃ t ∈ Q.support, r ⊆ t

/-- All statistics computed from any one observable endpoint record
have zero signed mean. -/
def Vanishes (Q : SamplingDesign U) (w : Finset U → ℝ) : Prop :=
  ∀ s ∈ Q.support, ∀ f : Finset U → ℝ, ∑ A, w A * f (A ∩ s) = 0

variable {w : Finset U → ℝ} {s : Finset U}

private lemma smaller (h : Vanishes Q w) (hc : ∃ t ∈ Q.support, s ⊆ t)
    (f : Finset U → ℝ) : ∑ A, w A * f (A ∩ s) = 0 := by
  obtain ⟨t, ht, hs⟩ := hc
  simpa only [inter_assoc, inter_eq_right.mpr hs] using h t ht (fun B => f (B ∩ s))

/-- Switch the endpoint signs at precisely the coordinates in r. -/
private def flipAt (r A : Finset U) : Finset U := (A \ r) ∪ (r \ A)

omit [Fintype U] in
private lemma flip_erase {r : Finset U} {i : U} (hi : i ∈ s) (hn : i ∉ r)
    (f : Finset U → ℝ) (A : Finset U) :
    let B := flipAt r (A ∩ s.erase i) ∩ s
    f (flipAt (insert i r) A ∩ s) + f (flipAt r A ∩ s) = f B + f (insert i B) := by
  let B := flipAt r (A ∩ s.erase i) ∩ s
  have h (j : U) (hj : j ≠ i) :
      (j ∈ flipAt (insert i r) A ∩ s ↔ j ∈ B) ∧ (j ∈ flipAt r A ∩ s ↔ j ∈ B) := by
    by_cases hs : j ∈ s <;> simp [B, flipAt, hj, hs]
  by_cases ha : i ∈ A
  · have e : flipAt (insert i r) A ∩ s = B := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [B, flipAt, hi, hn, ha]
      exact (h j hj).1
    have g : flipAt r A ∩ s = insert i B := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [flipAt, hi, hn, ha]
      simpa only [mem_insert, hj, false_or] using (h j hj).2
    rw [e, g]
  have e : flipAt (insert i r) A ∩ s = insert i B := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [flipAt, hi, ha]
    simpa only [mem_insert, hj, false_or] using (h j hj).1
  have g : flipAt r A ∩ s = B := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [B, flipAt, hn, ha]
    exact (h j hj).2
  rw [e, g, add_comm]

private lemma cancel_record (h : Vanishes Q w)
    (hc : ∀ i ∈ s, ∃ t ∈ Q.support, s.erase i ⊆ t)
    (f : Finset U → ℝ) (r : Finset U) (hr : r ⊆ s) :
    ∑ A, w A * f (flipAt r A ∩ s) = (-1 : ℝ) ^ r.card * ∑ A, w A * f (A ∩ s) := by
  induction r using Finset.induction_on with
  | empty => simp [flipAt]
  | @insert i r hn ih =>
    have hi : i ∈ s := hr (mem_insert_self _ _)
    have hs : r ⊆ s := fun _ hj => hr (mem_insert_of_mem hj)
    have hz :
        (∑ A, w A * f (flipAt (insert i r) A ∩ s)) +
        (∑ A, w A * f (flipAt r A ∩ s)) = 0 := by
      rw [← sum_add_distrib]
      refine Eq.trans ?_ (smaller h (hc i hi)
        (fun C => f (flipAt r C ∩ s) + f (insert i (flipAt r C ∩ s))))
      exact sum_congr rfl fun A _ => by rw [← mul_add, flip_erase hi hn]
    rw [card_insert_of_notMem hn, pow_succ]
    linarith only [hz, ih hs]

private lemma odd_panel (h : Vanishes Q w) (ho : Odd s.card)
    (hc : ∀ i ∈ s, ∃ t ∈ Q.support, s.erase i ⊆ t) (f : Finset U → ℝ) :
    (∑ A, w A * f (A ∩ s)) + ∑ A, w A * f (Aᶜ ∩ s) = 0 := by
  have he (A : Finset U) : flipAt s A ∩ s = Aᶜ ∩ s := by
    ext i
    by_cases hi : i ∈ s <;> simp [flipAt, hi]
  have hu := cancel_record h hc f s (Subset.refl _)
  simp only [he, ho.neg_one_pow, neg_one_mul] at hu
  rw [hu, add_neg_cancel]

private lemma pair_sums (w f : Finset U → ℝ) :
    ∑ A, (w A + w Aᶜ) * f A = (∑ A, w A * f A) + ∑ A, w A * f Aᶜ := by
  simp only [add_mul, sum_add_distrib]
  congr 1
  let e : Finset U ≃ Finset U := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  exact Fintype.sum_equiv e _ _ fun A => by
    change w Aᶜ * f A = w Aᶜ * f (Aᶜ)ᶜ
    rw [compl_compl]

/-- Symmetrization of a dual witness transfers across an even refinement.
No constraints are placed on the odd sample probabilities. -/
lemma vanishes_paired (hr : EvenRefines Q P) (h : Vanishes Q w) :
    Vanishes P (fun A => w A + w Aᶜ) := by
  intro s hs f
  rw [pair_sums w (fun A => f (A ∩ s))]
  by_cases he : Even s.card
  · have hc := hr s hs s (Subset.refl _) he
    have ha (A : Finset U) : (A ∩ s)ᶜ ∩ s = Aᶜ ∩ s := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi]
    have hh := smaller h hc (fun B => f (Bᶜ ∩ s))
    simp only [ha] at hh
    rw [smaller h hc, hh, add_zero]
  have ho := Nat.not_even_iff_odd.mp he
  apply odd_panel h ho
  intro i hi
  apply hr s hs _ (erase_subset _ _)
  rw [card_erase_of_mem hi, Nat.even_iff]
  have hm := Nat.not_even_iff.mp he
  omega

private lemma paired_norm (w : Finset U → ℝ) :
    ∑ A, |w A + w Aᶜ| ≤ 2 * ∑ A, |w A| := by
  calc
    _ ≤ ∑ A, (|w A| + |w Aᶜ|) := sum_le_sum fun _ _ => abs_add_le _ _
    _ = 2 * ∑ A, |w A| := by
      have e := pair_sums (fun A => |w A|) (fun _ => 1)
      simpa only [mul_one, two_mul] using e

private lemma cut_flip (P : SamplingDesign U) (r : U → ℝ) (A : Finset U) :
    missingPairCut P r Aᶜ = missingPairCut P r A := by
  unfold missingPairCut
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [hi, hj, pairInclusionProb_comm P j i, mul_comm]

private lemma cut_piece (hr : EvenRefines Q P) (h : Vanishes Q w)
    (i j : U) (x : ℝ) :
    (∑ A, w A * (if i ∈ A ∧ j ∉ A ∧ pairInclusionProb P i j = 0 then x else 0)) =
     ∑ A, w A * (if i ∈ A ∧ j ∉ A ∧ pairInclusionProb Q i j = 0 then x else 0) := by
  by_cases hij : i = j
  · subst j
    refine sum_congr rfl fun A _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  by_cases hq : pairInclusionProb Q i j = 0
  · have hp : pairInclusionProb P i j = 0 := by
      by_contra hn
      obtain ⟨s, hs, hi, hj⟩ := (pair_supported P i j).mp hn
      have e : Even ({i, j} : Finset U).card := by
        rw [card_eq_two.mpr ⟨i, j, hij, rfl⟩]
        exact even_two
      obtain ⟨t, ht, ha⟩ := hr s hs {i, j} (fun _ hk =>
        (mem_insert.mp hk).elim (fun e => e.symm ▸ hi) (fun e => (mem_singleton.mp e).symm ▸ hj)) e
      exact (pair_supported Q i j).mpr
        ⟨t, ht, ha (mem_insert_self _ _), ha (mem_insert_of_mem (mem_singleton_self _))⟩ hq
    simp only [hp, hq]
  obtain ⟨s, hs, hi, hj⟩ := (pair_supported Q i j).mp hq
  have e := h s hs (fun A => if i ∈ A ∧ j ∉ A ∧ pairInclusionProb P i j = 0 then x else 0)
  simpa [hi, hj, hq] using e

private lemma cut_transfer (hr : EvenRefines Q P) (h : Vanishes Q w) (r : U → ℝ) :
    ∑ A, w A * missingPairCut P r A = ∑ A, w A * missingPairCut Q r A := by
  simp only [missingPairCut, mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => cut_piece hr h i j (r i * r j)

private lemma paired_cut (hr : EvenRefines Q P) (h : Vanishes Q w) (r : U → ℝ) :
    ∑ A, (w A + w Aᶜ) * missingPairCut P r A = 2 * ∑ A, w A * missingPairCut Q r A := by
  rw [pair_sums w (missingPairCut P r)]
  simp only [cut_flip, cut_transfer hr h, two_mul]

/-- Covering all observable even subsets suffices for every bias interval
on any centered or translated box. The two target variances may differ. -/
theorem even_transfer (hp : ∀ i, 0 < inclusionProb P i) (hq : ∀ i, 0 < inclusionProb Q i)
    (hr : EvenRefines Q P) (c d r : U → ℝ) (hn : ∀ i, 0 ≤ r i) (a b : ℝ) (hab : a ≤ b)
    (hf : ∃ T, IsSampleObservable P T ∧ ∀ y : U → ℝ, (∀ i, |y i - c i| ≤ r i) →
      htVarianceBias P T y ∈ Set.Icc a b) :
    ∃ T, IsSampleObservable Q T ∧ ∀ y : U → ℝ, (∀ i, |y i - d i| ≤ r i) →
      htVarianceBias Q T y ∈ Set.Icc a b := by
  apply (exists_htVarianceBias_iff_dual Q d r hq hn a b hab).mpr
  intro w hw
  have h := (exists_htVarianceBias_iff_dual P c r hp hn a b hab).mp hf
    (fun A => w A + w Aᶜ) (vanishes_paired hr hw)
  rw [paired_cut hr hw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith only [h, mul_le_mul_of_nonneg_left (paired_norm w) (sub_nonneg.mpr hab)]

/-- Every achievable bias width remains achievable under even coverage. -/
theorem even_widths (hp : ∀ i, 0 < inclusionProb P i) (hq : ∀ i, 0 < inclusionProb Q i)
    (hr : EvenRefines Q P) : widths P ⊆ widths Q := by
  rintro _ ⟨a, b, hf, rfl⟩
  have hab : a ≤ b := by
    obtain ⟨T, _, ht⟩ := hf
    have h := ht 0 (by simp)
    exact h.1.trans h.2
  have h := even_transfer hp hq hr 0 0 1 (by simp) a b hab
  refine ⟨a, b, ?_, rfl⟩
  simpa [Fits] using h (by simpa [Fits] using hf)

/-- If the largest sample has three people, matching the missing pairs
already gives the required one-sided coverage. -/
lemma small_even (hp : ∀ s ∈ P.support, s.card ≤ 3)
    (hq : ∀ i j, pairInclusionProb Q i j = 0 → pairInclusionProb P i j = 0) :
    EvenRefines Q P := by
  intro s hs u hu he
  have hm := (card_le_card hu).trans (hp s hs)
  rw [Nat.even_iff] at he
  have h : u.card = 0 ∨ u.card = 2 := by omega
  rcases h with h | h
  · obtain ⟨t, ht⟩ := Q.support_nonempty
    exact ⟨t, ht, by rw [card_eq_zero.mp h]; exact empty_subset _⟩
  obtain ⟨i, j, _, rfl⟩ := card_eq_two.mp h
  have hn := (pair_supported P i j).mpr
    ⟨s, hs, hu (mem_insert_self _ _), hu (mem_insert_of_mem (mem_singleton_self _))⟩
  obtain ⟨t, ht, hi, hj⟩ := (pair_supported Q i j).mp (fun e => hn (hq i j e))
  exact ⟨t, ht, fun _ hk => (mem_insert.mp hk).elim (fun e => e.symm ▸ hi)
    (fun e => (mem_singleton.mp e).symm ▸ hj)⟩

/-- Three observations per sample cannot separate two designs with the
same missing pairs. This includes arbitrary nonlinear observable reports. -/
theorem triples_same_widths (hp : ∀ i, 0 < inclusionProb P i)
    (hq : ∀ i, 0 < inclusionProb Q i) (hs : ∀ s ∈ P.support, s.card ≤ 3)
    (ht : ∀ s ∈ Q.support, s.card ≤ 3)
    (he : ∀ i j, pairInclusionProb P i j = 0 ↔ pairInclusionProb Q i j = 0) :
    widths P = widths Q :=
  Set.Subset.antisymm
    (even_widths hp hq (small_even hs fun i j => (he i j).mpr))
    (even_widths hq hp (small_even ht fun i j => (he i j).mp))

end

end StatLean.ExperimentalDesign.ObservationWidth
