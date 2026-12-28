import StatLean.ExperimentalDesign.SurveySampling.SampleSize
import StatLean.ExperimentalDesign.SurveySampling.RareReports

/-!
# Two fixed-size experiments and a one-parameter family

These explicit designs isolate the effect of observing all four arms jointly.
They use the same target at each response vector. They match every distribution
of three inclusion indicators, beyond the pair information in the unbiasedness
criterion of Harshaw, Middleton and Sävje (arXiv:2112.01709v3, Proposition 1).
We derive their bias widths and extra-report costs here.
-/

/-!
## The first three orders of inclusion do not determine bias width

Draw exactly four of nine units. The two designs have uniform inclusion
probabilities. Every team of at most three people sees exactly the same
joint distribution of participation indicators. The optimal bias widths
are nevertheless different. Neither the upper nor the lower bound in
the underlying four-arm classification restricts reports to be quadratic.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth
namespace Parity

/-- Common samples followed by the eight even panels. -/
private def evenRows : Fin 13 → Finset Site :=
  ![{0, 1, 2, 3}, {5, 6, 7, 8}, {4, 6, 7, 8},
    {4, 5, 7, 8}, {4, 5, 6, 8}, {0, 1, 2, 3},
    {4, 5, 2, 3}, {4, 1, 6, 3}, {0, 5, 6, 3},
    {4, 1, 2, 7}, {0, 5, 2, 7}, {0, 1, 6, 7}, {4, 5, 6, 7}]

/-- Common samples followed by the eight odd panels. -/
private def oddRows : Fin 13 → Finset Site :=
  ![{0, 1, 2, 3}, {5, 6, 7, 8}, {4, 6, 7, 8},
    {4, 5, 7, 8}, {4, 5, 6, 8}, {4, 1, 2, 3},
    {0, 5, 2, 3}, {0, 1, 6, 3}, {4, 5, 6, 3},
    {0, 1, 2, 7}, {4, 5, 2, 7}, {4, 1, 6, 7}, {0, 5, 6, 7}]

/-- The actual samples associated with the thirteen labels. -/
def rows (b : Bool) : Fin 13 → Finset Site :=
  if b then oddRows else evenRows

/-- Label masses in units of one thirty-sixth. -/
def mass : Fin 13 → ℕ :=
  ![12, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]

/-- A mass-preserving pairing of labels across the two designs for each arm. -/
private def switch : Fin 4 → Fin 13 → Fin 13 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    ![0, 1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 11],
    ![0, 1, 2, 3, 4, 7, 8, 5, 6, 11, 12, 9, 10],
    ![0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8]]

/-- Arm index on the eight peripheral units, with index zero used at the center. -/
private def arm (i : Site) : Fin 4 := ⟨i.val % 4, by omega⟩

private lemma switch_twice (a : Fin 4) (t : Fin 13) :
    switch a (switch a t) = t := by
  revert a t
  decide +kernel

private lemma same_mass (a : Fin 4) (t : Fin 13) : mass (switch a t) = mass t := by
  revert a t
  decide +kernel

private lemma same_flag (a : Fin 4) (t : Fin 13) (i : Site) (h : a ≠ arm i) :
    inclusionIndicator i (rows false t) = inclusionIndicator i (rows true (switch a t)) := by
  have check : ∀ (j : Fin 4) (u : Fin 13) (x : Site),
      j ≠ arm x → (x ∈ rows false u ↔ x ∈ rows true (switch j u)) := by
    decide +kernel
  simp only [inclusionIndicator, check a t i h]

private lemma unused (i j k : Site) : ∃ a, a ≠ arm i ∧ a ≠ arm j ∧ a ≠ arm k := by
  let S : Finset (Fin 4) := {arm i, arm j, arm k}
  have hs : S.card ≤ 3 := by
    unfold S
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by simp)))
  have h : ∃ a, a ∉ S := by
    by_contra! hx
    have hle := card_le_card (show (univ : Finset (Fin 4)) ⊆ S from fun i _ => hx i)
    rw [card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by simpa [S] using ha⟩

/-- Probability law on labels before equal observations are combined. -/
private noncomputable def bags : PMF (Fin 13) :=
  PMF.ofFintype (fun t => ENNReal.ofReal ((mass t : ℝ) / 36)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    norm_num [Fin.sum_univ_succ, mass])

/-- Common components plus a transversal with the indicated parity. -/
noncomputable def fixed (b : Bool) : SamplingDesign Site := bags.map (rows b)

private lemma legal (b : Bool) (s : Finset Site) :
    s ∈ (fixed b).support ↔ ∃ t, rows b t = s := by
  have pos : ∀ i : Fin 13, 0 < mass i := by decide +kernel
  have hs (t : Fin 13) : t ∈ bags.support := by
    rw [PMF.mem_support_iff, bags, PMF.ofFintype_apply]
    have ht := pos t
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [fixed, PMF.mem_support_map_iff]
  exact ⟨fun ⟨i, _, he⟩ => ⟨i, he⟩, fun ⟨i, he⟩ => ⟨i, hs i, he⟩⟩

/-- Average over the labels, including any duplicate samples with their own weights. -/
lemma draw (b : Bool) (f : Finset Site → ℝ) :
    pmfExpect (fixed b) f = ∑ t, ((mass t : ℝ) / 36) * f (rows b t) := by
  rw [fixed, pmfExpect_map]
  unfold pmfExpect
  refine sum_congr rfl fun t _ => ?_
  have hp : 0 ≤ (mass t : ℝ) / 36 := by positivity
  rw [bags, PMF.ofFintype_apply, ENNReal.toReal_ofReal hp]

/-- There is no change in the total measurement budget between designs. -/
lemma exactly_four (b : Bool) : HasSampleSize (fixed b) 4 := by
  have check : ∀ (v : Bool) (t : Fin 13), (rows v t).card = 4 := by decide +kernel
  intro s hs
  obtain ⟨t, rfl⟩ := (legal b s).mp hs
  exact check b t

/-- Every statistic of the three participation indicators has the same
expectation. The people can be repeated and their order is arbitrary. -/
theorem projections (i j k : Site) (f : ℝ → ℝ → ℝ → ℝ) :
    pmfExpect (fixed false) (fun s =>
      f (inclusionIndicator i s) (inclusionIndicator j s) (inclusionIndicator k s)) =
    pmfExpect (fixed true) (fun s =>
      f (inclusionIndicator i s) (inclusionIndicator j s) (inclusionIndicator k s)) := by
  obtain ⟨a, hi, hj, hk⟩ := unused i j k
  let e : Equiv.Perm (Fin 13) := ⟨switch a, switch a, switch_twice a, switch_twice a⟩
  rw [draw, draw]
  apply sum_equiv e (fun _ => by simp)
  intro t _
  change (mass t : ℝ) / 36 * _ = (mass (switch a t) : ℝ) / 36 * _
  rw [same_mass, same_flag a t i hi, same_flag a t j hj, same_flag a t k hk]
  rfl

/-- In particular all joint inclusion probabilities agree numerically. -/
lemma equal_pairs (i j : Site) :
    pairInclusionProb (fixed false) i j = pairInclusionProb (fixed true) i j :=
  projections i j i (fun x y _ => x * y)

/-- Joint mass of two units under the even design in units of 1/36. -/
private def total (i j : Site) : ℕ :=
  ∑ t : Fin 13, if i ∈ rows false t ∧ j ∈ rows false t then mass t else 0

private lemma total_eq (i j : Site) :
    pairInclusionProb (fixed false) i j = (total i j : ℝ) / 36 := by
  rw [pairInclusionProb, draw, total, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro t _
  by_cases hi : i ∈ rows false t <;> by_cases hj : j ∈ rows false t <;>
    simp [inclusionIndicator, hi, hj]

/-- Marginal sampling probabilities are equal even across different arms
and the centre. -/
theorem equal_chances (b : Bool) (i : Site) : inclusionProb (fixed b) i = 4 / 9 := by
  have main : ∀ j, total j j = 16 := by decide +kernel
  rw [← pairInclusionProb_self]
  cases b
  · rw [total_eq, main]
    norm_num
  rw [← equal_pairs, total_eq, main]
  norm_num

local instance (i j : Site) : Decidable (blocked i j) := by unfold blocked; infer_instance

/-- The two designs have exactly the stated missing edges. -/
lemma support_graph (b : Bool) (i j : Site) :
    pairInclusionProb (fixed b) i j = 0 ↔ blocked i j := by
  have mask : ∀ u v, total u v = 0 ↔ blocked u v := by decide +kernel
  cases b
  · rw [total_eq, ← mask]
    simp
  rw [← equal_pairs, total_eq, ← mask]
  simp

/-- Which parity allows observation of a decisive interaction. -/
lemma panel (b : Bool) : HasDecisivePanel (fixed b) ↔ b = true := by
  cases b
  · constructor
    · rintro ⟨s, hs, u, hu, hu'⟩
      obtain ⟨t, rfl⟩ := (legal false s).mp hs
      have check : ∀ i, ∀ v ∈ decisive, ¬v.toFinset ⊆ rows false i := by decide +kernel
      exact ((check t u hu) hu').elim
    intro he
    cases he
  constructor
  · intro _
    rfl
  intro _
  refine ⟨rows true 5, (legal _ _).mpr ⟨5, rfl⟩, [4, 1, 2, 3], by decide, ?_⟩
  decide +kernel

/-- Equal sample sizes and identical projections through order three
leave the optimal bias width undetermined. Both bounds concern all
observable real-valued reports on the full response box. -/
theorem different_widths :
    IsLeast (widths (fixed false)) 24 ∧ IsLeast (widths (fixed true)) 22 :=
  ⟨four_arm_minimum _ (support_graph false) false (panel false),
    four_arm_minimum _ (support_graph true) true (panel true)⟩

/-- Every additional sample is itself one of the decisive panels. -/
lemma additional {s : Finset Site} (hs : s ∈ (fixed true).support)
    (hn : s ∉ (fixed false).support) : ∃ l ∈ decisive, l.toFinset ⊆ s := by
  obtain ⟨t, rfl⟩ := (legal true s).mp hs
  have check : ∀ i, (∃ j, rows false j = rows true i) ∨
      (∃ l ∈ decisive, l.toFinset ⊆ rows true i) := by decide +kernel
  exact (check t).resolve_left (fun h => hn ((legal _ _).mpr h))

/-- Indicator of the eight odd transversals among the thirteen labels. -/
def tag : Fin 13 → ℕ := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Relative to the even design, exactly the odd transversals are extra. -/
lemma extra_tag (i : Fin 13) : extra (fixed false) (rows true i) = (tag i : ℝ) := by
  have check : ∀ i, (if ∃ j, rows false j = rows true i then (0 : ℕ) else 1) =
      tag i := by decide +kernel
  rw [← check, extra]
  simp only [legal]
  split <;> simp

/-- Only the eight odd transversal labels contribute new observations. -/
lemma fraction : frequency (fixed true) (fixed false) = 2 / 9 := by
  rw [frequency, draw]
  simp only [extra_tag]
  norm_num [Fin.sum_univ_succ, tag, mass]

end Parity
end StatLean.ExperimentalDesign.ObservationWidth

/-!
## Identical three-person projections at arbitrary rare-panel cost

Mix the two fixed-size designs. Every inclusion pattern through order
three is preserved. Even the support is constant throughout the open
parameter interval. The least rare-report power for any fixed positive
improvement diverges as the mixture approaches the even design.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

namespace Parity

variable (t : Set.Ico (0 : ℝ) 1)

/-- Sample probability in the mixture of the two fixed designs. -/
private def weight (s : Finset Site) : ℝ :=
  (1 - t.val) * (fixed false s).toReal + t.val * (fixed true s).toReal

private lemma weight_nonneg (s) : 0 ≤ weight t s :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2.le) ENNReal.toReal_nonneg)
    (mul_nonneg t.property.1 ENNReal.toReal_nonneg)

/-- A design on actual four-person samples. Labels of duplicate sets
are not retained as extra information. -/
def mixture : SamplingDesign Site :=
  PMF.ofFintype (fun s => ENNReal.ofReal (weight t s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => weight_nonneg t s)]
    unfold weight
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_pmf_toReal, sum_pmf_toReal]
    simp)

/-- The mean of a sample statistic under the mixture is affine in the mixing weight. -/
lemma average (f : Finset Site → ℝ) :
    pmfExpect (mixture t) f =
      (1 - t.val) * pmfExpect (fixed false) f + t.val * pmfExpect (fixed true) f := by
  unfold pmfExpect
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [mixture, PMF.ofFintype_apply, ENNReal.toReal_ofReal (weight_nonneg t s)]
  unfold weight
  ring

private lemma positive (D : SamplingDesign Site) (s : Finset Site) :
    s ∈ D.support ↔ 0 < (D s).toReal := by
  refine ⟨fun hs => ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s), ?_⟩
  intro h
  by_contra he
  rw [(D.apply_eq_zero_iff s).mpr he, ENNReal.toReal_zero] at h
  exact (lt_irrefl _) h

/-- The new samples appear exactly at positive mixing weight. -/
lemma cases_mixture (s : Finset Site) :
    s ∈ (mixture t).support ↔
      s ∈ (fixed false).support ∨ (0 < t.val ∧ s ∈ (fixed true).support) := by
  rw [positive, mixture, PMF.ofFintype_apply, ENNReal.toReal_ofReal (weight_nonneg t s),
    weight, positive, positive]
  have hf : 0 ≤ (fixed false s).toReal := ENNReal.toReal_nonneg
  have hg : 0 ≤ (fixed true s).toReal := ENNReal.toReal_nonneg
  have ht := sub_pos.mpr t.property.2
  have hp := t.property.1
  constructor
  · contrapose!
    rintro ⟨h, g⟩
    rw [le_antisymm h hf, mul_zero, zero_add]
    rcases hp.eq_or_lt with e | e
    · rw [← e, zero_mul]
    rw [le_antisymm (g e) hg, mul_zero]
  rintro (h | ⟨h, g⟩)
  · exact add_pos_of_pos_of_nonneg (mul_pos ht h) (mul_nonneg hp hg)
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le hf) (mul_pos h g)

/-- The mixture always draws four distinct units. -/
theorem size_mixture : HasSampleSize (mixture t) 4 := by
  intro s hs
  rcases (cases_mixture t s).mp hs with h | ⟨_, h⟩
  · exact exactly_four false s h
  exact exactly_four true s h

/-- The expectation of any statistic of three inclusion flags is unchanged. -/
theorem same_projections (i j k : Site) (f : ℝ → ℝ → ℝ → ℝ) :
    pmfExpect (mixture t) (fun s =>
      f (inclusionIndicator i s) (inclusionIndicator j s) (inclusionIndicator k s)) =
    pmfExpect (fixed false) (fun s =>
      f (inclusionIndicator i s) (inclusionIndicator j s) (inclusionIndicator k s)) := by
  rw [average, ← projections]
  ring

/-- All second-order inclusion probabilities, including the diagonal. -/
lemma same_pairs (i j : Site) :
    pairInclusionProb (mixture t) i j = pairInclusionProb (fixed false) i j :=
  same_projections t i j i (fun x y _ => x * y)

/-- Relative to the even design, the extra observations all qualify. -/
lemma enlarges : Extension (mixture t) (fixed false) where
  full i j := by rw [same_pairs, support_graph]
  base := support_graph false
  ordinary h := by cases (panel false).mp h
  kept := by
    intro s hs
    exact (cases_mixture t s).mpr (.inl hs)
  added s hs hn := additional (((cases_mixture t s).mp hs).resolve_left hn).2 hn

/-- Unconditional probability of seeing an odd transversal. -/
theorem mass_extra : frequency (mixture t) (fixed false) = 2 * t.val / 9 := by
  have h : pmfExpect (fixed false) (extra (fixed false)) = 0 := by
    rw [← pmfExpect_const (fixed false) 0]
    exact pmfExpect_congr_on_support _ fun s hs => by simp [extra, hs]
  rw [frequency, average, h]
  change (1 - t.val) * 0 + t.val * frequency (fixed true) (fixed false) = _
  rw [fraction]
  ring

/-- Exact response to a uniform cap on odd-transversal reports. -/
theorem mixture_cap {M : ℝ} (hm : 0 ≤ M) :
    IsLeast (cappedWidths (mixture t) (fixed false) M)
      (max 22 (24 - 2 * (2 * t.val / 9 * M))) := by
  rw [← mass_extra]
  exact capped_minimum (enlarges t) hm

/-- Sharp second-moment price for shrinking the width by twice d,
even though all inclusion patterns through order three remain fixed. -/
theorem mixture_power (ht : 0 < t.val) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    IsLeast (powerBudgets (mixture t) (fixed false) d) (9 * d ^ 2 / (2 * t.val)) := by
  have hp : 0 < frequency (mixture t) (fixed false) := by rw [mass_extra]; positivity
  have h := power_minimum (enlarges t) hp hd hu
  rw [mass_extra, show d ^ 2 / (2 * t.val / 9) = 9 * d ^ 2 / (2 * t.val) by
    field_simp] at h
  exact h

end Parity


end

end StatLean.ExperimentalDesign.ObservationWidth
