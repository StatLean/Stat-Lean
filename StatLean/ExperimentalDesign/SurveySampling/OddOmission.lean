import StatLean.ExperimentalDesign.SurveySampling.SignProjection

/-!
# Two adjacent layers for an odd population

For a fixed positive omission law, the prior uses all sign populations
of total plus or minus one. We derive the minimum average risk and
classify when it equals the minimax risk on the whole box, starting at
population size five. This differs from the prior on all signs used for
the first-order bound in Aronow and Lopatto, arXiv:2605.20572v1, Theorem 1.
-/

/-!
## Two adjacent layers for an odd population

The prior is uniform on the sign populations of total plus or minus one.
At an observation of total zero, the missing sign can be paired with its
opposite. At an observation of absolute total two it is forced.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Positive omission probabilities, excluding a deterministic omission. -/
structure Interior (w : U → ℝ) : Prop where
  /-- The omission probabilities sum to one. -/
  total : ∑ i, w i = 1
  /-- Every person can be omitted. -/
  pos (i : U) : 0 < w i
  /-- Every person can be observed. -/
  small (i : U) : w i < 1

/-- Rescaling each probability so that w times one plus the rescaled
probability equals twice the rescaled probability. -/
def tilt (w : U → ℝ) (i : U) : ℝ := w i / (2 - w i)

/-- Sum of the rescaled probabilities. -/
def gsum (w : U → ℝ) : ℝ := ∑ i, tilt w i

/-- Normalizing factor for unbiasedness. -/
def scale (w : U → ℝ) : ℝ := 1 / (1 - gsum w)

/-- Total with the rescaled weights. -/
def tilted (w y : U → ℝ) : ℝ := ∑ j, tilt w j * y j

/-- A linear statistic of the complete population, used in the projection. -/
def potential (w y : U → ℝ) : ℝ :=
  scale w * (populationTotal y + tilted w y)

/-- Subtracting a multiple of the total plus the omitted sign cancels
the coefficient of the unobserved unit. -/
def oddRule (w : U → ℝ) : Rule U := fun y i =>
  potential w y - scale w * ((1 + tilt w i) / 2) * (populationTotal y + y i)

/-- Candidate risk from the two middle layers. -/
def oddBound (w : U → ℝ) : ℝ :=
  ((Fintype.card U : ℝ) + 1) / Fintype.card U * gsum w * scale w

variable {w : U → ℝ}

omit [DecidableEq U] in
lemma Interior.tilt_id (h : Interior w) (i : U) :
    w i * (1 + tilt w i) = 2 * tilt w i := by
  have hp : 0 < 2 - w i := by linarith only [h.small i]
  unfold tilt
  field_simp
  ring

omit [DecidableEq U] in
lemma Interior.tilt_pos (h : Interior w) (i : U) : 0 < tilt w i :=
  div_pos (h.pos i) (by linarith only [h.small i])

omit [DecidableEq U] in
lemma Interior.tilt_inj (h : Interior w) : ∀ i j, tilt w i = tilt w j ↔ w i = w j := by
  intro i j
  constructor
  · intro e
    have hp := h.tilt_id i
    rw [e] at hp
    exact mul_right_cancel₀ (by linarith only [h.tilt_pos j] : 1 + tilt w j ≠ 0)
      (hp.trans (h.tilt_id j).symm)
  · intro e
    simp only [tilt, e]

omit [DecidableEq U] in
lemma Interior.gsum_lt (h : Interior w) : gsum w < 1 := by
  have ha : (univ : Finset U).Nonempty := by
    by_contra hn
    have he := h.total
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at he
    norm_num at he
  rw [← h.total]
  apply sum_lt_sum_of_nonempty ha
  intro i _
  exact div_lt_self (h.pos i) (by linarith only [h.small i])

omit [DecidableEq U] in
lemma Interior.scale_pos (h : Interior w) : 0 < scale w :=
  div_pos one_pos (sub_pos.mpr h.gsum_lt)

omit [DecidableEq U] in
lemma Interior.scale_eq (h : Interior w) :
    scale w * (1 - gsum w) = 1 := by
  exact div_mul_cancel₀ _ (sub_pos.mpr h.gsum_lt).ne'

omit [DecidableEq U] in
lemma potential_delta (w : U → ℝ) (i : U) (x y : U → ℝ)
    (h : ∀ j, j ≠ i → x j = y j) :
    potential w x - potential w y = scale w * (1 + tilt w i) * (x i - y i) := by
  classical
  have h₁ : populationTotal x - populationTotal y = x i - y i := by
    rw [populationTotal, populationTotal, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
    exact fun j _ hj => by rw [h j hj, sub_self]
  have h₂ : tilted w x - tilted w y = tilt w i * (x i - y i) := by
    rw [tilted, tilted, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
    · ring
    intro j _ hj
    rw [h j hj, sub_self]
  unfold potential
  rw [show populationTotal x = _ from (sub_eq_iff_eq_add.mp h₁),
    show tilted w x = _ from (sub_eq_iff_eq_add.mp h₂)]
  ring

omit [DecidableEq U] in
lemma odd_visible (w : U → ℝ) : Visible (oddRule w) := by
  intro i x y h
  have h₁ : populationTotal x - populationTotal y = x i - y i := by
    classical
    rw [populationTotal, populationTotal, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
    exact fun j _ hj => by rw [h j hj, sub_self]
  unfold oddRule
  linear_combination potential_delta w i x y h - scale w * (1 + tilt w i) / 2 * h₁

omit [DecidableEq U] in
lemma odd_affine (w : U → ℝ) : Affine (oddRule w) := by
  classical
  intro i
  let c := scale w * ((1 + tilt w i) / 2)
  refine ⟨0, fun j => scale w * (1 + tilt w j) - c - if j = i then c else 0, ?_⟩
  intro y _
  simp only [oddRule, potential, populationTotal, tilted, sub_mul, add_mul, mul_assoc,
    one_mul, sum_sub_distrib, ← mul_sum, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true, zero_add, c]
  ring

omit [DecidableEq U] in
lemma Interior.odd_mean (h : Interior w) (y : U → ℝ) :
    ∑ i, w i * oddRule w y i = populationTotal y := by
  have e (i : U) : w i * oddRule w y i =
      w i * potential w y - scale w * (tilt w i * populationTotal y + tilt w i * y i) := by
    unfold oddRule
    linear_combination -scale w * (populationTotal y + y i) / 2 * h.tilt_id i
  simp only [e, sum_sub_distrib, ← sum_mul, h.total, one_mul, ← mul_sum, sum_add_distrib]
  unfold potential tilted
  have he := h.scale_eq
  unfold gsum at he
  linear_combination populationTotal y * he

lemma Interior.odd_correct (h : Interior w) : Correct w (oddRule w) :=
  fun X => h.odd_mean (bit X)

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## The squared-distance identity on adjacent layers

A visible function of all but one coordinate may be highly nonlinear.
Its inner product with the discarded sign term vanishes over the two
middle layers, by flipping just the omitted sign.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [Fintype U] [DecidableEq U] in
/-- A sign and its opposite make cancelling contributions on the two middle layers. -/
lemma reverse_term (s x : ℝ) (hx : x = 1 ∨ x = -1) :
    (if |s - 2*x| = 1 then s - 2*x + -x else 0) =
      -(if |s| = 1 then s + x else 0) := by
  rcases hx with rfl | rfl <;> simp only [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] <;>
    grind

private lemma vanish {T : Rule U} (hv : Visible T) (i : U) :
    ∑ X ∈ band 1, (level X + bit X i) * T (bit X) i = 0 := by
  let f := fun X : Finset U => if |level X| = 1 then level X + bit X i else 0
  have h (X : Finset U) : f (flipAt i X) = -f X := by
    unfold f
    rw [flip_total, flip_at_self]
    exact reverse_term _ _ (by by_cases h : i ∈ X <;> simp [bit, h])
  have e := sum_flip i (fun X => f X * T (bit X) i)
  simp only [h, hidden_flip hv, neg_mul, sum_neg_distrib] at e
  have h₀ : ∑ X, f X * T (bit X) i = 0 := by linarith only [e]
  simpa only [band, sum_filter, f, ite_mul, zero_mul] using h₀

private lemma cross_odd {w : U → ℝ} {T : Rule U} (hv : Visible T) (hc : Correct w T) :
    ∑ X ∈ band 1, mixed w (oddRule w) T X =
      ∑ X ∈ band 1, (potential w (bit X) - level X) * level X := by
  let a := fun i => w i * (scale w * ((1 + tilt w i) / 2))
  let F := fun X i => (level X + bit X i) * T (bit X) i
  have he (X) : mixed w (oddRule w) T X =
      (potential w (bit X) - level X) * level X - ∑ i, a i * F X i := by
    have e := hc X
    conv_rhs => lhs; rhs; rw [← e]
    unfold mixed
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold a F oddRule level
    ring
  simp only [he, sum_sub_distrib]
  have hz : ∑ X ∈ band 1, ∑ i, a i * F X i = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by rw [← mul_sum, show ∑ X ∈ band 1, F X i = 0 from
      vanish hv i, mul_zero]
  rw [hz, sub_zero]

private lemma potential_average (w : U → ℝ) :
    (Fintype.card U : ℝ) * ∑ X ∈ band 1, level X * tilted w (bit X) =
      (band (U := U) 1).card * gsum w := by
  have he (X : Finset U) : level X * tilted w (bit X) =
      ∑ i, tilt w i * (level X * bit X i) := by
    unfold tilted
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [he]
  rw [sum_comm, mul_sum, gsum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, mul_left_comm, band_moment]
  ring

omit [DecidableEq U] in
lemma Interior.size_pos {w : U → ℝ} (h : Interior w) : (0 : ℝ) < Fintype.card U := by
  have e : (univ : Finset U).Nonempty := by
    by_contra hn
    have he := h.total
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at he
    norm_num at he
  exact_mod_cast (show 0 < Fintype.card U by simpa using card_pos.mpr e)

variable {w : U → ℝ}

private lemma potential_formula (h : Interior w) :
    ∑ X ∈ band 1, (potential w (bit X) - level X) * level X =
      (band (U := U) 1).card * oddBound w := by
  have e : ∑ X ∈ band 1, (potential w (bit X) - level X) * level X =
      ∑ X ∈ band 1, (scale w - 1 + scale w * (level X * tilted w (bit X))) := by
    refine sum_congr rfl fun X hx => ?_
    have es : level X ^ 2 = 1 := by rw [← sq_abs, in_band.mp hx, one_pow]
    unfold potential
    change (scale w * (level X + _) - _) * _ = _
    linear_combination (scale w - 1) * es
  rw [e, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  let n : ℝ := Fintype.card U
  have hn : 0 < n := h.size_pos
  have he := potential_average w
  unfold oddBound
  dsimp only [n] at hn
  field_simp
  linear_combination scale w * he +
    (Fintype.card U : ℝ) * (band (U := U) 1).card * h.scale_eq

/-- The exact prior decomposition for every observable unbiased rule. -/
lemma Interior.odd_projection (h : Interior w) :
    Projection w (band 1) (oddRule w) (oddBound w) := by
  refine Projection.of_mixed h.total (odd_visible w) h.odd_correct ?_
  exact fun _ hv hc => (cross_odd hv hc).trans (potential_formula h)

/-- The two middle layers are nonempty for an odd number of units. -/
lemma odd_nonempty (hn : Odd (Fintype.card U)) : (band (U := U) 1).Nonempty := by
  obtain ⟨k, hk⟩ := hn
  have e : |2 * ((k+1 : ℕ) : ℝ) - Fintype.card U| = 1 := by
    rw [hk]
    push_cast
    ring_nf
    norm_num
  rw [← e]
  exact band_nonempty _ (by omega)

open RootRisk

/-- Lower bound for an arbitrary design-unbiased estimator
of a bounded total when exactly one of an odd number of people is omitted. -/
theorem odd_budget {D : PMF U} (h : Interior (fun i => (D i).toReal))
    (hn : Odd (Fintype.card U)) {B : ℝ} (hb : BoxBudget (experiment D) 0 1 B) :
    oddBound (fun i => (D i).toReal) ≤ B := by
  have hd (i) : i ∈ D.support := by
    apply (D.mem_support_iff _).mpr
    intro he
    have hp := h.pos i
    rw [he, ENNReal.toReal_zero] at hp
    exact lt_irrefl _ hp
  have : Nonempty U := Fintype.card_pos_iff.mp (by exact_mod_cast h.size_pos)
  obtain ⟨T, ht⟩ := (box_iff hd).mp hb
  exact h.odd_projection.lower (fun i => (h.pos i).le) (odd_nonempty hn) ht.1
    (test_signs ht).1 (test_signs ht).2

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Risk of the reference report away from the prior

A closed form for the vertex risks reduces constancy on the middle layers
to an additive subset score with a single quadratic correction.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The product of a rescaled mass with one plus itself. -/
def loadWeight (w : U → ℝ) (i : U) : ℝ := tilt w i * (1 + tilt w i)

/-- Sum of the weighted signs. -/
def signSum (a : U → ℝ) (X : Finset U) : ℝ := ∑ i, a i * bit X i

lemma signs_eq (a : U → ℝ) (X : Finset U) :
    signSum a X = 2 * (∑ i ∈ X, a i) - ∑ i, a i := by
  have e (i : U) : a i * bit X i = 2 * (if i ∈ X then a i else 0) - a i := by
    by_cases hi : i ∈ X <;> simp [bit, hi]
    ring
  unfold signSum
  simp only [e, sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp

variable {w : U → ℝ}

private lemma risk_centered (h : Interior w) (X : Finset U) :
    riskAt w (oddRule w) X =
      (∑ i, w i * (oddRule w (bit X) i - potential w (bit X)) ^ 2) -
        (potential w (bit X) - level X) ^ 2 := by
  let b := potential w (bit X)
  have he : ∑ i, w i * (oddRule w (bit X) i - level X) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.total, h.odd_correct X, one_mul, sub_self]
  have e (i) : w i * (oddRule w (bit X) i - b) ^ 2 =
      w i * (oddRule w (bit X) i - level X) ^ 2 +
      w i * (b - level X) ^ 2 -
      w i * (oddRule w (bit X) i - level X) * (2 * (b - level X)) := by ring
  change _ = (∑ i, w i * (oddRule w (bit X) i - b) ^ 2) - _
  simp only [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, he, h.total, one_mul,
    zero_mul, sub_zero]
  unfold riskAt
  dsimp only [b]
  ring

private lemma term (h : Interior w) (X : Finset U) (i : U) :
    w i * (oddRule w (bit X) i - potential w (bit X)) ^ 2 =
      scale w ^ 2 * (loadWeight w i * ((level X ^ 2 + 1) / 2) +
        loadWeight w i * bit X i * level X) := by
  unfold oddRule
  rw [sub_right_comm, sub_self, zero_sub, neg_sq]
  change w i * (scale w * _ * (level X + bit X i)) ^ 2 = _
  unfold loadWeight
  linear_combination scale w ^ 2 * (1 + tilt w i) * (level X + bit X i) ^ 2 / 4 * h.tilt_id i +
    scale w ^ 2 * tilt w i * (1 + tilt w i) / 2 * level_sq X i

/-- Exact risk of the linear rule at every sign vector. -/
lemma Interior.odd_loss (h : Interior w) (X : Finset U) :
    riskAt w (oddRule w) X =
      scale w ^ 2 * ((∑ i, loadWeight w i) * ((level X ^ 2 + 1) / 2) +
        signSum (loadWeight w) X * level X - (gsum w * level X + signSum (tilt w) X) ^ 2) := by
  have e : potential w (bit X) - level X =
      scale w * (gsum w * level X + signSum (tilt w) X) := by
    unfold potential
    change scale w * (level X + signSum (tilt w) X) - _ = _
    linear_combination level X * h.scale_eq
  rw [risk_centered h, e]
  simp only [term h, ← mul_sum, sum_add_distrib, ← sum_mul, signSum]
  ring

lemma Interior.positive_set (h : Interior w) {X : Finset U} (hx : level X = 1) :
    riskAt w (oddRule w) X =
      4 * scale w ^ 2 * panelScore (fun i => loadWeight w i / 2) (tilt w) X := by
  rw [h.odd_loss, hx, signs_eq, signs_eq, panelScore, ← sum_div, gsum]
  ring

lemma odd_size {k : ℕ} (hk : Fintype.card U = 2 * k + 1)
    {X : Finset U} (hx : X.card = k + 1) : level X = 1 := by
  rw [level_eq, hk, hx]
  push_cast
  ring

open RootRisk

omit [DecidableEq U] in
lemma support_of_pos {D : PMF U} (h : Interior (fun i => (D i).toReal)) (i : U) :
    i ∈ D.support := by
  apply (D.mem_support_iff _).mpr
  intro e
  have hp := h.pos i
  rw [e, ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

lemma flat_of_budget {D : PMF U} (h : Interior (fun i => (D i).toReal))
    {k : ℕ} (hk : Fintype.card U = 2 * k + 1)
    (hb : BoxBudget (experiment D) 0 1 (oddBound (fun i => (D i).toReal))) :
    Flat (k + 1) (fun i => loadWeight (fun j => (D j).toReal) i / 2)
      (tilt (fun i => (D i).toReal)) := by
  let w := fun i => (D i).toReal
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T, ht⟩ := (box_iff (support_of_pos h)).mp hb
  obtain ⟨hc, hr⟩ := test_signs ht
  have e (X : Finset U) (hx : X.card = k + 1) :
      4 * scale w ^ 2 * panelScore (fun i => loadWeight w i / 2) (tilt w) X = oddBound w := by
    rw [← h.positive_set (odd_size hk hx)]
    exact h.odd_projection.flat h.pos ht.1 hc hr (in_band.mpr (by rw [odd_size hk hx, abs_one]))
  intro X Y hx hy
  have hs : 0 < scale w := h.scale_pos
  exact mul_left_cancel₀ (by positivity : 4 * scale w ^ 2 ≠ 0) ((e X hx).trans (e Y hy).symm)

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Identifying the exception from constant middle-layer risk

For odd population size at least five there are enough positions for two
disjoint exchanges. The remaining scalar restriction is linear in the
exceptional omission probability.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Uniform omissions or one exception with probability four divided by
twice the population size plus one. -/
def OddShape (w : U → ℝ) : Prop :=
  ∃ i d, (∀ j, j ≠ i → w j = d) ∧
    (w i = d ∨ (2 * (Fintype.card U : ℝ) + 1) * w i = 4)

omit [DecidableEq U] in
lemma sum_exception (f : U → ℝ) (i : U) (d : ℝ) (h : ∀ j, j ≠ i → f j = d) :
    ∑ j, f j = ((Fintype.card U : ℝ) - 1) * d + f i := by
  classical
  have e : ∑ j, (f j - d) = f i - d := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    exact fun j _ hj => by rw [h j hj, sub_self]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at e
  linarith only [e]

lemma sign_exception (f : U → ℝ) (i : U) (d : ℝ) (h : ∀ j, j ≠ i → f j = d)
    (X : Finset U) :
    signSum f X = d * level X + (f i - d) * bit X i := by
  have e : ∑ j, (f j * bit X j - d * bit X j) = f i * bit X i - d * bit X i := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    exact fun j _ hj => by rw [h j hj, sub_self]
  rw [sum_sub_distrib, ← mul_sum] at e
  unfold signSum level populationTotal
  linarith only [e]

omit [DecidableEq U] in
private lemma choose_other (i : U) (hu : 2 ≤ Fintype.card U) :
    ∃ j, j ≠ i := by
  have h : 1 < (univ : Finset U).card := by rw [card_univ]; omega
  obtain ⟨j, _, hji⟩ := exists_mem_ne h i
  exact ⟨j, hji⟩

variable {w : U → ℝ}

omit [DecidableEq U] in
private lemma forced {k : ℕ} (hk : Fintype.card U = 2 * k + 1) (hk' : 2 ≤ k)
    (hf : Flat (k + 1) (fun i => loadWeight w i / 2) (tilt w))
    {i j : U} (hd : ∀ l, l ≠ i → tilt w l = tilt w j)
    (hne : tilt w i ≠ tilt w j) :
    (2 * ((Fintype.card U : ℝ) - 1) + 1) * tilt w j + tilt w i = 1 := by
  classical
  have hsize : k ≤ ((univ.erase i).erase j).card := by
    have h₁ := pred_card_le_card_erase (s := (univ : Finset U)) (a := i)
    have h₂ := pred_card_le_card_erase (s := univ.erase i) (a := j)
    rw [card_univ] at h₁
    omega
  obtain ⟨X, hs, hx⟩ := exists_subset_card_eq hsize
  have hi (l : U) (hl : l ∈ X) : l ≠ i := (mem_erase.mp (mem_erase.mp (hs hl)).2).1
  have hj' : j ∉ X := fun h => (mem_erase.mp (hs h)).1 rfl
  have e := hf.exchange (i := i) (X := X) (fun h => hi _ h rfl) hj' (by rw [hx])
  have es : (∑ l ∈ X, tilt w l) = (k : ℝ) * tilt w j := by
    rw [sum_congr rfl (fun l hl => hd l (hi l hl)), sum_const, nsmul_eq_mul, hx]
  rw [es] at e
  unfold loadWeight at e
  rw [hk]
  push_cast
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linarith only [e]

private lemma solve_rate {n a b x y : ℝ}
    (hx : x * (1 + a) = 2 * a) (hy : y * (1 + b) = 2 * b)
    (hs : n * x + y = 1) (hf : (2 * n + 1) * a + b = 1) (ha : 0 < a) :
    (2 * n + 3) * y = 4 := by
  have e : a * ((2 * n + 1) * b - 2) = 0 := by
    linear_combination (1 + a) * (1 + b) * hs - n * (1 + b) * hx - (1 + a) * hy - hf
  have he := (mul_eq_zero.mp e).resolve_left ha.ne'
  linear_combination (2 * n + 1) * hy + (2 - y) * he

omit [DecidableEq U] in
lemma Interior.shape_of_flat (h : Interior w)
    {k : ℕ} (hk : Fintype.card U = 2 * k + 1) (hk' : 2 ≤ k)
    (hf : Flat (k + 1) (fun i => loadWeight w i / 2) (tilt w)) : OddShape w := by
  obtain ⟨i, _, hi⟩ := hf.rigid (by omega) (by omega)
  obtain ⟨j, hj⟩ := choose_other i (by omega)
  have hd (l : U) (hl : l ≠ i) : tilt w l = tilt w j := (hi l hl).trans (hi j hj).symm
  have hw (l : U) (hl : l ≠ i) : w l = w j := (h.tilt_inj _ _).mp (hd l hl)
  refine ⟨i, w j, hw, ?_⟩
  by_cases e : w i = w j
  · exact Or.inl e
  have hne : tilt w i ≠ tilt w j := fun eq => e ((h.tilt_inj _ _).mp eq)
  have he := forced hk hk' hf hd hne
  have ht := (sum_exception w i (w j) hw).symm.trans h.total
  right
  linarith only [solve_rate (h.tilt_id j) (h.tilt_id i) ht he (h.tilt_pos j)]

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## The two possible omission profiles

Write n for the number observed. In the two cases that can make the
projection bound exact, the interaction with the exceptional person's sign
vanishes. The remaining quadratic coefficient is negative.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Coefficient of the squared total, after removing a positive scale.
The ordinary and exceptional rescaled probabilities are a and b. -/
def slope (n a b : ℝ) : ℝ :=
  (n * (a * (1 + a)) + b * (1 + b)) / 2 + a * (1 + a) - (n * a + b + a) ^ 2

private lemma slope_uniform {n a : ℝ} (ha : 0 < a) (hn : (2 * n + 1) * a = 1) :
    slope n a a < 0 := by
  have e : slope n a a = -a^2 := by
    unfold slope
    linear_combination -(n + 3) * a / 2 * hn
  rw [e]
  exact neg_neg_of_pos (by positivity)

private lemma slope_special {n a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (he : (2 * n + 1) * a + b = 1) (hd : (2 * n + 1) * b = 2) : slope n a b < 0 := by
  have hc : 2 * a < b := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2 * n + 1)
    linarith only [hb, he, hd]
  have e : slope n a b = (n + 1) * a / 2 * ((2 * n + 3) * a - 1) := by
    rw [show b = 1 - (2 * n + 1) * a by linarith only [he]]
    unfold slope
    ring
  rw [e]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith only [he, hc])

private lemma cancel {n a b x y : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hx : x * (1 + a) = 2 * a) (hy : y * (1 + b) = 2 * b)
    (hs : n * x + y = 1) (hp : a = b ∨ (2 * n + 3) * y = 4) :
    (b - a) * (1 - ((2 * n + 1) * a + b)) = 0 ∧ slope n a b < 0 := by
  rcases hp with he | he
  · subst b
    have e : (2 * n + 1) * a = 1 := by
      linear_combination (1 + a) * hs - n * hx - hy
    exact ⟨by ring, slope_uniform ha e⟩
  have h₁ : (2 * n + 1) * b = 2 := by
    linear_combination (1 + b) / 2 * he - (2 * n + 3) / 2 * hy
  have h₂ : (2 * n + 1) * a + b = 1 := by
    linear_combination (1 + a) * (1 + b) * hs - n * (1 + b) * hx - (1 + a) * hy - a * h₁
  exact ⟨by rw [h₂, sub_self, mul_zero], slope_special hn ha hb h₂ h₁⟩

private lemma expand_loss {n a b z : ℝ}
    (hz : z ^ 2 = 1) (h : (b - a) * (1 - ((2 * n + 1) * a + b)) = 0)
    (S : ℝ) :
    (n * (a * (1 + a)) + b * (1 + b)) * ((S ^ 2 + 1) / 2) +
      (a * (1 + a) * S + (b * (1 + b) - a * (1 + a)) * z) * S -
      ((n * a + b) * S + (a * S + (b - a) * z)) ^ 2 =
    ((n * (a * (1 + a)) + b * (1 + b)) / 2 - (b - a)^2) + slope n a b * S^2 := by
  unfold slope
  linear_combination S * z * h - (b - a)^2 * hz

/-- The dependence on the sign vector reduces to the square of its total. -/
lemma OddShape.quadratic {w : U → ℝ} (ho : OddShape w) (h : Interior w)
    (hu : 1 < Fintype.card U) :
    ∃ L M : ℝ, M < 0 ∧ ∀ X, riskAt w (oddRule w) X = L + M * level X ^ 2 := by
  obtain ⟨i, d, hr, hs⟩ := ho
  obtain ⟨j, _, hj⟩ := exists_mem_ne (show 1 < (univ : Finset U).card by rwa [card_univ]) i
  let n := (Fintype.card U : ℝ) - 1
  let a := tilt w j
  let b := tilt w i
  have hn : 0 < n := sub_pos.mpr (by exact_mod_cast hu)
  have hw (l : U) (hl : l ≠ i) : w l = w j := (hr l hl).trans (hr j hj).symm
  have ht (l : U) (hl : l ≠ i) : tilt w l = a := (h.tilt_inj _ _).mpr (hw l hl)
  have hl (l : U) (he : l ≠ i) : loadWeight w l = a * (1 + a) := by
    unfold loadWeight
    rw [ht l he]
  have ep : a = b ∨ (2 * n + 3) * w i = 4 := by
    rcases hs with e | e
    · exact Or.inl ((h.tilt_inj _ _).mpr ((hr j hj).trans e.symm))
    · right
      unfold n
      linarith only [e]
  have he : n * w j + w i = 1 := (sum_exception w i _ hw).symm.trans h.total
  obtain ⟨hc, hneg⟩ := cancel hn (h.tilt_pos j) (h.tilt_pos i)
    (h.tilt_id j) (h.tilt_id i) he ep
  refine ⟨scale w ^ 2 * ((n * (a * (1 + a)) + b * (1 + b)) / 2 - (b - a)^2),
    scale w ^ 2 * slope n a b, mul_neg_of_pos_of_neg (pow_pos h.scale_pos 2) hneg, ?_⟩
  intro X
  rw [h.odd_loss, gsum, sum_exception _ _ _ hl, sum_exception _ _ _ ht,
    sign_exception _ _ _ hl, sign_exception _ _ _ ht]
  change scale w ^ 2 * ((n * (a * (1 + a)) + b * (1 + b)) * ((level X ^ 2 + 1) / 2) +
    (a * (1 + a) * level X + (b * (1 + b) - a * (1 + a)) * bit X i) * level X -
    ((n * a + b) * level X + (a * level X + (b - a) * bit X i)) ^ 2) = _
  rw [expand_loss (level_sq X i) hc]
  ring

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Attainment of the two-layer bound

At an odd size of at least five, equality is possible for uniform omissions
and one specified nonuniform profile only. The comparison is with every
unbiased observable rule, over the full response box.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Preservation of affine mixtures on the ambient vector space. -/
def Mixes (R : Rule U) : Prop :=
  ∀ y z t i, R (fun j => (1 - t) * y j + t * z j) i = (1 - t) * R y i + t * R z i

omit [DecidableEq U] in
lemma total_mix (y z : U → ℝ) (t : ℝ) :
    populationTotal (fun j => (1 - t) * y j + t * z j) =
      (1 - t) * populationTotal y + t * populationTotal z := by
  simp only [populationTotal, sum_add_distrib, mul_sum]

omit [DecidableEq U] in
lemma odd_mixes (w : U → ℝ) : Mixes (oddRule w) := by
  intro y z t i
  have he : tilted w (fun j => (1 - t) * y j + t * z j) =
      (1 - t) * tilted w y + t * tilted w z := by
    unfold tilted
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  unfold oddRule potential
  rw [total_mix, he]
  ring

variable {D : PMF U} {R : Rule U} {B : ℝ}

lemma feasible_of_mix (hv : Visible R) (hm : Mixes R)
    (he : ∀ y, pmfExpect D (R y) = populationTotal y)
    (hb : ∀ X, riskAt (fun i => (D i).toReal) R X ≤ B) : Feasible D R B := by
  refine ⟨hv, fun y hy => ⟨he y, ?_⟩⟩
  refine extend_vertices (fun z => pmfExpect D (fun i => (R z i - populationTotal z)^2))
    hb ?_ y hy
  intro x z t ht hu
  rw [← pmfExpect_smul, ← pmfExpect_smul, ← pmfExpect_add]
  apply pmfExpect_mono
  intro j
  rw [hm, total_mix]
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (sq_nonneg ((R x j - populationTotal x) - (R z j - populationTotal z)))
  linarith only [h]

private lemma odd_square (hn : Odd (Fintype.card U)) (X : Finset U) :
    1 ≤ level X ^ 2 := by
  obtain ⟨k, hk⟩ := hn
  rw [level_eq, hk]
  push_cast
  rcases le_or_gt X.card k with h | h
  · have he : (X.card : ℝ) ≤ k := by exact_mod_cast h
    have hf : 0 ≤ (k : ℝ) - X.card := sub_nonneg.mpr he
    nlinarith only [hf, sq_nonneg ((k : ℝ) - X.card)]
  · have he : (k : ℝ) + 1 ≤ X.card := by exact_mod_cast h
    have hf := sub_nonneg.mpr he
    nlinarith only [hf, sq_nonneg ((X.card : ℝ) - (k + 1))]

lemma odd_control {w : U → ℝ} (h : Interior w) (hn : Odd (Fintype.card U))
    (hu : 1 < Fintype.card U) (hs : OddShape w) (X : Finset U) :
    riskAt w (oddRule w) X ≤ oddBound w := by
  obtain ⟨L, M, hm, he⟩ := hs.quadratic h hu
  have hz (Y : Finset U) (hy : Y ∈ band 1) : riskAt w (oddRule w) Y = L + M := by
    have e : level Y ^ 2 = 1 := by rw [← sq_abs, in_band.mp hy, one_pow]
    rw [he, e, mul_one]
  have e := h.odd_projection.average (odd_visible _) h.odd_correct
  rw [sum_congr rfl hz, sum_const, nsmul_eq_mul] at e
  have hp : (0 : ℝ) < (band (U := U) 1).card := by
    exact_mod_cast card_pos.mpr (odd_nonempty hn)
  rw [← mul_left_cancel₀ hp.ne' e, he]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hm.le (sub_nonneg.mpr (odd_square hn X))]

open RootRisk

/-- A linear rule achieves the middle-layer bound for either specified profile. -/
theorem odd_affine_budget (h : Interior (fun i => (D i).toReal))
    (hn : Odd (Fintype.card U)) (hu : 1 < Fintype.card U)
    (hs : OddShape (fun i => (D i).toReal)) :
    AffineBox (experiment D) (oddBound (fun i => (D i).toReal)) := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  apply (affine_iff (support_of_pos h)).mpr
  exact ⟨_, feasible_of_mix (odd_visible _) (odd_mixes _) h.odd_mean
    (odd_control h hn hu hs), odd_affine _⟩

/-- Classification of the designs for which the two-layer bound is exact.
A failure to attain this particular bound does not imply an advantage
over all affine rules. -/
theorem odd_sharp_iff (h : Interior (fun i => (D i).toReal))
    (hn : Odd (Fintype.card U)) (hu : 5 ≤ Fintype.card U) :
    BoxBudget (experiment D) 0 1 (oddBound (fun i => (D i).toReal)) ↔
      OddShape (fun i => (D i).toReal) := by
  constructor
  · intro hb
    obtain ⟨k, hk⟩ := hn
    exact h.shape_of_flat hk (by omega) (flat_of_budget h hk hb)
  intro hs
  obtain ⟨T, ht, hr, _⟩ := odd_affine_budget h hn (by omega) hs
  exact ⟨T, ht, fun y hy => hr y ((bounded_iff y).mp hy)⟩

end

end StatLean.ExperimentalDesign.Omission.Center
