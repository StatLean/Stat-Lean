import StatLean.ExperimentalDesign.SurveySampling.FollowUpSampling
import StatLean.ExperimentalDesign.ForMathlib.PMFSupport

/-!
# Conditional laws for survey follow-up

The first draw and the masked observations come from `FollowUpSampling`.
Calibration is conditional on the first sample and its observed missing
set. Complete follow-up with positive probability is a sufficient
condition for the variance construction.
-/

/-!
## Observable reports for randomized follow-up

Use the same labels and data as `FollowUpSampling`. The second phase can use a
different law for every observed missing set. The full record is an event,
not a stored random seed. The implementation uses the support congruence
from `PMFSupport`.
-/

namespace StatLean.ExperimentalDesign.RandomFollowUp

open Finset
noncomputable section

variable {U : Type*}

/-- A law on the follow-up set, given the observed missing set. -/
abbrev Kernel (U : Type*) := Finset U → PMF (Finset U)

/-- A rule on labels and a padded vector of observations. -/
abbrev Report (U : Type*) := FollowUpSample U → (U → ℝ) → ℝ

/-- No unit outside the observed missing set is followed up. -/
def Inside (Q : Kernel U) : Prop := ∀ B, ∀ t ∈ (Q B).support, t ⊆ B

/-- Every possible missing set has positive probability of complete follow-up. -/
def Complete (Q : Kernel U) : Prop := ∀ B, B ∈ (Q B).support

variable [DecidableEq U]

/-- Evaluate the report on a record after masking unavailable values. -/
def observe (g : Report U) (y : U → ℝ) (w : FollowUpSample U) : ℝ :=
  g w (followUpData y w)

/-- Completing the second stage captures all data needed to recompute any
other report for a permissible follow-up of the same first sample. -/
lemma replay (g : Report U) (y : U → ℝ) (s B t : Finset U) (ht : t ⊆ B) :
    observe g (followUpData y (s,B,B)) (s,B,t) = observe g y (s,B,t) := by
  unfold observe
  apply congrArg (g (s,B,t))
  funext i
  by_cases hi : i ∈ followUpUnits (s,B,t)
  · have hi' : i ∈ followUpUnits (s,B,B) :=
      mem_union.mpr ((mem_union.mp hi).imp_right (fun h => ht h))
    simp only [followUpData, ite_eq_left hi, ite_eq_left hi']
  simp only [followUpData, ite_eq_right hi]

variable [Fintype U] {n : ℕ}

/-- Joint law of the initial sample, observed missing set and follow-up set. -/
def law (n : ℕ) (hn : n ≤ Fintype.card U) (Q : Kernel U) (M : Finset U) :
    PMF (FollowUpSample U) :=
  (simpleRandomSampling n hn).bind fun s =>
    (Q (s ∩ M)).map fun t => (s, s ∩ M, t)

/-- Each conditional report has the first-sample mean as expectation. -/
def Calibrated (Q : Kernel U) (g : Report U) : Prop :=
  ∀ (s B : Finset U), B ⊆ s → ∀ y : U → ℝ,
    pmfExpect (Q B) (fun t => observe g y (s,B,t)) = sampleMean y s

/-- Conditional variance given the first sample and observed initial types. -/
def rowVar (Q : Kernel U) (g : Report U) (y : U → ℝ) (s B : Finset U) : ℝ :=
  pmfVar (Q B) (fun t => observe g y (s,B,t))

/-- The completed record suffices to recover the conditional variance. -/
lemma row_replay {Q : Kernel U} (hi : Inside Q) (g : Report U) (y : U → ℝ)
    (s B : Finset U) : rowVar Q g (followUpData y (s,B,B)) s B = rowVar Q g y s B := by
  have he : ∀ t ∈ (Q B).support, observe g (followUpData y (s,B,B)) (s,B,t) =
      observe g y (s,B,t) := fun t ht => replay g y s B t (hi B t ht)
  unfold rowVar
  rw [pmfVar_eq_expect_sq_sub_sq, pmfVar_eq_expect_sq_sub_sq,
    pmfExpect_congr_on_support (Q B) he]
  congr 1
  exact pmfExpect_congr_on_support (Q B) fun t ht => congrArg (· ^ 2) (he t ht)

/-- Finite tower identity, also used for mixtures of follow-up counts. -/
lemma expect_kernel {α β : Type*} [Fintype α] [Fintype β]
    (D : PMF α) (K : α → PMF β) (f : β → ℝ) :
    pmfExpect (D.bind K) f = pmfExpect D (fun a => pmfExpect (K a) f) := by
  have he : ∀ b, (D.bind K b).toReal = ∑ a, (D a).toReal * (K a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · exact fun a _ => ENNReal.mul_ne_top (D.apply_ne_top _) ((K a).apply_ne_top _)
  simp only [pmfExpect, he, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Average first over follow-up and then over the initial sample. -/
lemma tower (hn : n ≤ Fintype.card U) (Q : Kernel U) (M : Finset U)
    (f : FollowUpSample U → ℝ) :
    pmfExpect (law n hn Q M) f =
    pmfExpect (simpleRandomSampling n hn) (fun s =>
      pmfExpect (Q (s ∩ M)) (fun t => f (s,s ∩ M,t))) := by
  simp only [law, expect_kernel, pmfExpect_map]

/-- Calibration implies design unbiasedness for the population mean. -/
theorem unbiased (hn : n ≤ Fintype.card U) (hn0 : n ≠ 0) {Q : Kernel U}
    {g : Report U} (hc : Calibrated Q g) (M : Finset U) (y : U → ℝ) :
    pmfExpect (law n hn Q M) (observe g y) = populationMean y := by
  rw [tower]
  refine Eq.trans ?_ (srs_sampleMean_unbiased n hn hn0 y)
  exact pmfExpect_congr_on_support _ fun s _ => hc _ _ inter_subset_left y

/-- Split design variance into the first-stage and follow-up terms. -/
theorem split_variance (hn : n ≤ Fintype.card U) {Q : Kernel U}
    {g : Report U} (hc : Calibrated Q g) (M : Finset U) (y : U → ℝ) :
    pmfVar (law n hn Q M) (observe g y) =
      pmfVar (simpleRandomSampling n hn) (sampleMean y) +
      pmfExpect (simpleRandomSampling n hn) (fun s => rowVar Q g y s (s ∩ M)) := by
  have eq : ∀ s : Finset U,
      pmfExpect (Q (s ∩ M)) (fun t => observe g y (s,s ∩ M,t)) = sampleMean y s :=
    fun s => hc _ _ inter_subset_left y
  simp only [rowVar, pmfVar_eq_expect_sq_sub_sq, tower, eq, pmfExpect_sub]
  ring

end

end StatLean.ExperimentalDesign.RandomFollowUp

/-!
## The first-stage term on a completed follow-up record

Apply the report in `FollowUpSampling` with no initial nonrespondents to the
complete first-sample data. This avoids treating observed values as if
they were a sample from the entire population of initial nonrespondents.
-/

namespace StatLean.ExperimentalDesign.RandomFollowUp

open Finset
noncomputable section

variable {U : Type*} [DecidableEq U] [Fintype U] {n : ℕ}

/-- First-stage variance estimate from the entire initial sample. -/
def baseVar (y : U → ℝ) (s : Finset U) : ℝ :=
  followUpVarianceEstimate y (s,∅,∅)

omit [Fintype U] in
/-- If all missing responses have arrived, the observed data are just
those of the first sample. -/
lemma completed_data (y : U → ℝ) (s B : Finset U) (h : B ⊆ s) :
    followUpData y (s,B,B) = followUpData y (s,∅,∅) := by
  have he : followUpUnits (s,B,B) = followUpUnits (s,∅,∅) := by
    simpa only [followUpUnits, sdiff_empty, union_empty] using sdiff_union_of_subset h
  funext i
  simp only [followUpData, he]

/-- Completion makes the first-stage variance estimate observable. -/
lemma base_observed (y : U → ℝ) (s B : Finset U) (h : B ⊆ s) :
    baseVar (followUpData y (s,B,B)) s = baseVar y s := by
  rw [completed_data y s B h]
  exact (followUp_observed y (s,∅,∅)).2

private lemma every_valid : ValidFollowUp (fun b => b) :=
  ⟨fun _ => le_rfl, fun _ h => h⟩

private def every (B : Finset U) : PMF (Finset U) :=
  followUpDraw B B.card le_rfl

omit [DecidableEq U] [Fintype U] in
private lemma full_support (B t : Finset U) : t ∈ (every B).support ↔ t = B := by
  rw [every, followUpDraw, PMF.mem_support_uniformOn_iff, mem_powersetCard]
  exact ⟨fun h => eq_of_subset_of_card_le h.1 h.2.ge,
    fun h => by subst t; exact ⟨fun _ hi => hi, rfl⟩⟩

private lemma first_record (hn : n ≤ Fintype.card U) {s : Finset U}
    (hs : s ∈ (simpleRandomSampling n hn).support) :
    (s,∅,∅) ∈ (followUpDesign n hn _ every_valid (∅ : Finset U)).support := by
  unfold followUpDesign
  apply (PMF.mem_support_bind_iff _ _ _).2
  refine ⟨s, hs, (PMF.mem_support_map_iff _ _ _).2 ?_⟩
  refine ⟨∅, (full_support _ _).2 (by simp), ?_⟩
  simp

/-- The first-stage estimate is nonnegative on supported samples. -/
lemma base_nonneg (hn : n ≤ Fintype.card U) (hn2 : 2 ≤ n) (y : U → ℝ)
    (s : Finset U) (hs : s ∈ (simpleRandomSampling n hn).support) :
    0 ≤ baseVar y s :=
  followUpVarianceEstimate_nonneg n hn hn2 _ every_valid ∅ y _ (first_record hn hs)

private lemma first_identity (hn : n ≤ Fintype.card U) (f : FollowUpSample U → ℝ) :
    pmfExpect (followUpDesign n hn _ every_valid ∅) f =
      pmfExpect (simpleRandomSampling n hn) (fun s => f (s,∅,∅)) := by
  change pmfExpect (law n hn every ∅) f = _
  rw [tower]
  refine pmfExpect_congr_on_support _ fun s _ => ?_
  rw [inter_empty]
  refine Eq.trans ?_ (pmfExpect_const (every (∅ : Finset U)) (f (s,∅,∅)))
  refine pmfExpect_congr_on_support _ fun t ht => ?_
  rw [(full_support _ _).mp ht]

/-- Exact variance of the simple random sample mean, without independent
coordinate assumptions. -/
lemma base_expect (hn : n ≤ Fintype.card U) (hn2 : 2 ≤ n) (y : U → ℝ) :
    pmfExpect (simpleRandomSampling n hn) (baseVar y) =
      pmfVar (simpleRandomSampling n hn) (sampleMean y) := by
  have he := followUpVarianceEstimate_unbiased n hn hn2 _ every_valid
    (fun _ h _ => h) ∅ y
  rw [first_identity hn, followUpMean_variance_by_count n hn (by omega)] at he
  rw [srs_sampleMean_variance n hn (by omega)]
  unfold baseVar
  simpa only [withinVariance, sum_empty, mul_zero, zero_mul, add_zero] using he

end

end StatLean.ExperimentalDesign.RandomFollowUp

/-!
## Nonnegative unbiased variance estimation on complete records

The reporting rule needs the first sample, its missing set, the followed
subset and the available observations. It uses a single function for all
population response groups. There is no dependence on which random seed
produced the visible record.
-/

namespace StatLean.ExperimentalDesign.RandomFollowUp

open Finset
noncomputable section

variable {U : Type*} [DecidableEq U] [Fintype U] {n : ℕ}

/-- On complete follow-up one can compute the conditional variance of g
under the entire follow-up law and an estimate of the first-stage term. -/
def varianceReport (Q : Kernel U) (g : Report U) : Report U := fun w z =>
  if w.2.2 = w.2.1 then
    (baseVar z w.1 + rowVar Q g z w.1 w.2.1) / (Q w.2.1 w.2.1).toReal
  else 0

/-- Conditional expectation of the complete-record variance report. -/
lemma report_row {Q : Kernel U} (hi : Inside Q) (hc : Complete Q)
    (g : Report U) (y : U → ℝ) (s B : Finset U) (hb : B ⊆ s) :
    pmfExpect (Q B) (fun t => observe (varianceReport Q g) y (s,B,t)) =
      baseVar y s + rowVar Q g y s B := by
  have pos := ENNReal.toReal_pos (((Q B).mem_support_iff B).mp (hc B))
    ((Q B).apply_ne_top B)
  unfold pmfExpect
  rw [sum_eq_single B]
  · simp only [observe, varianceReport, ite_true, base_observed y s B hb, row_replay hi]
    field_simp
  · intro t _ hne
    simp only [observe, varianceReport, ite_eq_right hne, mul_zero]
  · intro h
    exact (h (mem_univ B)).elim

/-- The observable variance report is nonnegative on the design support. -/
lemma report_nonneg (hn : n ≤ Fintype.card U) (hn2 : 2 ≤ n)
    (Q : Kernel U) (g : Report U) (y : U → ℝ) (M : Finset U) (w : FollowUpSample U)
    (hw : w ∈ (law n hn Q M).support) :
    0 ≤ observe (varianceReport Q g) y w := by
  obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  unfold observe varianceReport
  split
  · exact div_nonneg (add_nonneg (base_nonneg hn hn2 _ s hs)
      (pmfVar_nonneg _ _)) ENNReal.toReal_nonneg
  exact le_rfl

/-- A complete-record payout recovers both terms of the design variance. -/
theorem report_unbiased (hn : n ≤ Fintype.card U) (hn2 : 2 ≤ n)
    {Q : Kernel U} (hi : Inside Q) (hc : Complete Q)
    {g : Report U} (he : Calibrated Q g) (M : Finset U) (y : U → ℝ) :
    pmfExpect (law n hn Q M) (observe (varianceReport Q g) y) =
      pmfVar (law n hn Q M) (observe g y) := by
  rw [tower, split_variance hn he, ← base_expect hn hn2, ← pmfExpect_add]
  exact pmfExpect_congr_on_support _ fun s _ => report_row hi hc g y s _ inter_subset_left

/-- One report before quantification over all response vectors and groups. -/
theorem uniform_report (hn : n ≤ Fintype.card U) (hn2 : 2 ≤ n)
    {Q : Kernel U} (hi : Inside Q) (hc : Complete Q)
    {g : Report U} (he : Calibrated Q g) :
    ∃ V : Report U, ∀ (M : Finset U) (y : U → ℝ),
      pmfExpect (law n hn Q M) (observe V y) =
        pmfVar (law n hn Q M) (observe g y) ∧
      ∀ w ∈ (law n hn Q M).support, 0 ≤ observe V y w := by
  exact ⟨varianceReport Q g, fun M y => ⟨report_unbiased hn hn2 hi hc he M y,
    report_nonneg hn hn2 Q g y M⟩⟩

end

end StatLean.ExperimentalDesign.RandomFollowUp
