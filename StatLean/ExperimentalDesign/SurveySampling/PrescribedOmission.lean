import StatLean.ExperimentalDesign.SurveySampling.OmissionPrior

/-!
# Optimal sampling with a prescribed omission probability

For an even population of at least four, sample everyone except one unit.
Fix the omission probability of a specified unit strictly between zero and
one. The target is the total, with every response between minus one and
one. We optimize over the other probabilities and all observable rules
unbiased for each population. We find the exact value, a linear rule and
the unique optimal design. The risk loss from changing the design admits
a quadratic lower bound. The two formulas meet when the prescribed
probability is twice the uniform one.
-/

/-!
## Omission profiles with one prescribed probability

The equal allocation on the remaining labels gives a concrete PMF.
A competing law can assign zero mass to some labels. Fill the missing
columns by zero before applying the sign bounds.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A probability vector on labels with one entry fixed and the rest equal. -/
def profile (i : U) (p : ℝ) (j : U) : ℝ :=
  if j = i then p else (1 - p) / ((Fintype.card U : ℝ) - 1)

lemma profile_interior (i : U) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hn : 1 < Fintype.card U) : Interior (profile i p) := by
  have hn' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast (show 2 ≤ Fintype.card U from hn)
  have hd : 0 < (Fintype.card U : ℝ) - 1 := by linarith only [hn']
  constructor
  · rw [sum_exception _ i ((1 - p) / ((Fintype.card U : ℝ) - 1))
      (fun j h => by simp [profile, h]), mul_div_cancel₀ _ hd.ne']
    simp [profile]
  · intro j
    unfold profile
    split
    · exact hp
    exact div_pos (sub_pos.mpr hp') hd
  intro j
  unfold profile
  split
  · exact hp'
  exact (div_lt_iff₀ hd).mpr (by linarith only [hn', hp])

/-- Construct an omission law for every allowed prescribed probability. -/
lemma profile_exists (i : U) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hn : 1 < Fintype.card U) : ∃ D : PMF U, ∀ j, (D j).toReal = profile i p j := by
  have h := profile_interior i hp hp' hn
  refine ⟨PMF.ofFintype (fun j => ENNReal.ofReal (profile i p j)) ?_, ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (h.pos j).le), h.total, ENNReal.ofReal_one]
  intro j
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (h.pos j).le]

lemma omit_table {D : PMF U} {W : ℝ} (hb : BoxBudget (experiment D) 0 1 W) :
    ∃ T, Feasible D T W := by
  classical
  obtain ⟨R, hm, hr⟩ := hb
  let T : Rule U := fun y j => if j ∈ D.support then R y (panel j) else 0
  refine ⟨T, ?_, ?_⟩
  · intro j y z he
    by_cases hj : j ∈ D.support
    · have hs : panel j ∈ (experiment D).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨j, hj, rfl⟩
      simp only [T, ite_eq_left hj]
      exact hm.1 _ hs _ _ (fun l hl => he l (mem_panel.mp hl))
    simp only [T, ite_eq_right hj]
  intro y hy
  have hz := (bounded_iff y).mpr hy
  have h₁ := hm.2 y hz
  have h₂ := hr y hz
  rw [experiment, pmfExpect_map] at h₁
  rw [surveyRisk, experiment, pmfExpect_map] at h₂
  constructor
  · refine Eq.trans (pmfExpect_congr_on_support D ?_) h₁
    exact fun j hj => by simp only [T, ite_eq_left hj]
  refine le_trans (le_of_eq (pmfExpect_congr_on_support D ?_)) h₂
  exact fun j hj => by simp only [T, ite_eq_left hj]

/-- Multiplier for the sum of observed ordinary units when one of them is missing. -/
def ordinaryScale (U : Type*) [Fintype U] : ℝ :=
  ((Fintype.card U : ℝ) - 1) / ((Fintype.card U : ℝ) - 2)

omit [DecidableEq U] in
lemma scale_from_size (hn : 2 < Fintype.card U) :
    0 < 2 * ordinaryScale U - 1 ∧
      2 * ordinaryScale U - 1 = (Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 2) := by
  have h : (2 : ℝ) < Fintype.card U := by exact_mod_cast hn
  have e : 2 * ordinaryScale U - 1 = (Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 2) := by
    unfold ordinaryScale
    have hp := sub_pos.mpr h
    field_simp
    ring
  exact ⟨by rw [e]; exact div_pos (by linarith) (sub_pos.mpr h), e⟩

omit [DecidableEq U] in
lemma cover_ge (hn : 2 < Fintype.card U) {p : ℝ} (hp : p < 1)
    (hl : 2 ≤ (Fintype.card U : ℝ) * p) : 2 * ordinaryScale U - 1 ≤ 1 / (1 - p) := by
  have h : (2 : ℝ) < Fintype.card U := by exact_mod_cast hn
  rw [(scale_from_size hn).2, div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr hp)]
  linarith only [hl]

lemma profile_equations (i : U) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hn : 2 < Fintype.card U) :
    SplitLaw (profile i p) i (ordinaryScale U) (1 / (1 - p)) := by
  have h := profile_interior i hp hp' (by omega)
  refine ⟨h.total, h.small i, ?_, ?_⟩
  · simp only [profile, ite_true]
    exact mul_div_cancel₀ _ (sub_pos.mpr hp').ne'
  intro j hj
  have h₁ : (2 : ℝ) < Fintype.card U := by exact_mod_cast hn
  have h₂ : 0 < (Fintype.card U : ℝ) - 1 := by linarith
  have h₃ := sub_pos.mpr h₁
  simp only [profile, ite_eq_right hj, ite_true, ordinaryScale]
  field_simp
  ring

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## A quantitative comparison on the tied layer

For the same prescribed omission probability, the sum of squared weights
increases by the squared distance from the equal profile. This gives a
risk penalty even when the competitor has fewer possible samples.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

variable {w : U → ℝ}

omit [DecidableEq U] in
lemma factor_data {i : U} (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hp : 0 < w i) (hp' : w i < 1) :
    factor w * (1 - ∑ j, w j ^ 2) = 1 ∧ 0 < factor w := by
  have hs : ∑ j, w j ^ 2 < 1 := by
    rw [← ht]
    refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · rw [sq]
      exact mul_le_of_le_one_right (hw j) ((single_le_sum (fun k _ => hw k)
        (mem_univ j)).trans_eq ht)
    rw [sq]
    exact mul_lt_of_lt_one_right hp hp'
  exact ⟨div_mul_cancel₀ _ (sub_pos.mpr hs).ne', div_pos one_pos (sub_pos.mpr hs)⟩

lemma profile_norm (i : U) (hw : ∑ j, w j = 1) {p : ℝ} (he : w i = p)
    (hu : ∑ j, profile i p j = 1) :
    ∑ j, w j ^ 2 = (∑ j, profile i p j ^ 2) + ∑ j, (w j - profile i p j) ^ 2 := by
  let a := (1 - p) / ((Fintype.card U : ℝ) - 1)
  have e (j : U) : w j ^ 2 = profile i p j ^ 2 + (w j - profile i p j) ^ 2 +
      2 * a * (w j - profile i p j) := by
    by_cases h : j = i
    · simp [h, he, profile]
    simp only [profile, ite_eq_right h, a]
    ring
  rw [sum_congr rfl (fun j _ => e j), sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, hw, hu, sub_self, mul_zero, add_zero]

private lemma reciprocal_gap {x y f g z : ℝ} (hx : f * (1 - x) = 1)
    (hy : g * (1 - y) = 1) (hf : 0 < f) (hg : 0 < g) (he : y = x + z) (hz : 0 ≤ z) :
    f + f ^ 2 * z ≤ g := by
  have h : g - f = g * f * z := by linear_combination f * hy - g * hx + g * f * he
  have hp : f ≤ g := sub_nonneg.mp (by rw [h]; positivity)
  linarith only [h, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hf.le) hz]

lemma ordinary_penalty (i : U) {k : ℕ} (hk : Fintype.card U = 2 * k)
    (hn : 1 < Fintype.card U) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hp : 0 < w i) (hp' : w i < 1) {T : Rule U} {W : ℝ}
    (hv : Visible T) (hm : Correct w T) (hr : ∀ X, riskAt w T X ≤ W) :
    evenBound (profile i (w i)) +
      designPenalty (factor (profile i (w i))) w (profile i (w i)) ≤ W := by
  let u := profile i (w i)
  have hu : Interior u := profile_interior i hp hp' hn
  obtain ⟨he, hg⟩ := factor_data hw ht hp hp'
  have hlow := (tied_projection hk hn ht he).lower hw (even_nonempty hk) hv hm hr
  have e : ∑ j, w j ^ 2 = (∑ j, u j ^ 2) + ∑ j, (w j - u j) ^ 2 :=
    profile_norm i ht rfl hu.total
  have hgap := reciprocal_gap hu.factor_eq.1 he hu.factor_eq.2 hg e
    (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_trans _ hlow
  let a := (Fintype.card U : ℝ) / (Fintype.card U - 1)
  have ha : 0 ≤ a := div_nonneg (by positivity) (sub_pos.mpr (by exact_mod_cast hn)).le
  change a * factor u + factor u ^ 2 * a * ∑ j, (w j - u j) ^ 2 ≤ a * factor w
  linarith only [mul_le_mul_of_nonneg_left hgap ha]

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Sharp risk with a prescribed omission probability

This solves the joint choice of an estimator and the remaining omission
probabilities. The estimator can be nonlinear, while the upper bound uses
a linear rule on each sample. The uniqueness result concerns the design.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The minimax risk after fixing the omission probability p of label i. -/
def fixedValue (i : U) (p : ℝ) : ℝ :=
  if (Fintype.card U : ℝ) * p ≤ 2 then evenBound (profile i p)
  else splitValue p (ordinaryScale U) (1 / (1 - p))

/-- Scale used to convert a discrepancy of probabilities to excess risk. -/
def fixedScale (i : U) (p : ℝ) : ℝ :=
  if (Fintype.card U : ℝ) * p ≤ 2 then factor (profile i p) else ordinaryScale U

variable {D : PMF U} {p W : ℝ}

/-- Uniform stability over the full response box, with a prescribed probability.
No assumptions are imposed on the remaining probabilities. -/
theorem fixed_stability (i : U) (hp : 0 < p) (hp' : p < 1)
    (hn : Even (Fintype.card U)) (hu : 4 ≤ Fintype.card U)
    (hd : (D i).toReal = p) (hb : BoxBudget (experiment D) 0 1 W) :
    fixedValue i p + designPenalty (fixedScale i p)
      (fun j => (D j).toReal) (profile i p) ≤ W := by
  subst p
  obtain ⟨T, ht⟩ := omit_table hb
  obtain ⟨k, hk⟩ := hn
  rw [← two_mul] at hk
  obtain ⟨hm, hr⟩ := test_signs ht
  have h₁ : 1 < Fintype.card U := by omega
  have h₂ : 2 < Fintype.card U := by omega
  by_cases h : (Fintype.card U : ℝ) * (D i).toReal ≤ 2
  · rw [fixedValue, fixedScale, ite_eq_left h, ite_eq_left h]
    exact ordinary_penalty i hk h₁ (fun _ => ENNReal.toReal_nonneg) (sum_pmf_toReal D)
      hp hp' ht.1 hm hr
  rw [fixedValue, fixedScale, ite_eq_right h, ite_eq_right h]
  have he := prescribed_gap hk h₁ (profile_equations i hp hp' h₂)
    (scale_from_size h₂).1 (cover_ge h₂ hp' (le_of_not_ge h))
    (fun _ => ENNReal.toReal_nonneg) (sum_pmf_toReal D)
    (by simp [profile]) ht.1 hm hr
  rw [show profile i (D i).toReal i = (D i).toReal by simp [profile]] at he
  exact he

lemma split_all {i : U} {c b : ℝ} {k : ℕ} (hk : Fintype.card U = 2 * k)
    (h : SplitLaw (fun j => (D j).toReal) i c b) :
    Feasible D (splitRule i c b) (splitValue (D i).toReal c b) := by
  refine feasible_of_mix (split_visible i c b) (split_mixes i c b) h.mean ?_
  intro X
  rw [h.loss]
  refine sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.seen.le)
    (sq_nonneg _)) ?_)
  unfold partialLevel
  linarith only [level_sq X i, positive_gap hk X i]

/-- An explicit affine solution on either side of the probability threshold. -/
lemma fixed_affine (i : U) (hp : 0 < p) (hp' : p < 1)
    (hn : Even (Fintype.card U)) (hu : 4 ≤ Fintype.card U)
    (hd : ∀ j, (D j).toReal = profile i p j) :
    AffineBox (experiment D) (fixedValue i p) := by
  have he : (fun j => (D j).toReal) = profile i p := funext hd
  have h : Interior (fun j => (D j).toReal) := by
    rw [he]
    exact profile_interior i hp hp' (by omega)
  have hi : (D i).toReal = p := by simpa [profile] using hd i
  have h₁ : 1 < Fintype.card U := by omega
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  unfold fixedValue
  split
  next hl =>
    rw [← he]
    refine even_affine_budget h hn h₁ ⟨i, (1 - p) / ((Fintype.card U : ℝ) - 1), ?_, ?_⟩
    · exact fun j hj => by simpa [profile, hj] using hd j
    simpa only [hi] using hl
  next =>
    obtain ⟨k, hk⟩ := hn
    rw [← two_mul] at hk
    have hs : SplitLaw (fun j => (D j).toReal) i (ordinaryScale U) (1 / (1 - p)) := by
      rw [he]
      exact profile_equations i hp hp' (by omega)
    have hf := split_all hk hs
    rw [hi] at hf
    exact (affine_iff (support_of_pos h)).mpr ⟨_, hf, split_affine _ _ _⟩

/-- For the prescribed label there is a law attaining the value.
The displayed law omits each other person with the same probability. -/
theorem fixed_design (i : U) (hp : 0 < p) (hp' : p < 1)
    (hn : Even (Fintype.card U)) (hu : 4 ≤ Fintype.card U) :
    ∃ E : PMF U, (∀ j, (E j).toReal = profile i p j) ∧
      AffineBox (experiment E) (fixedValue i p) := by
  obtain ⟨E, he⟩ := profile_exists i hp hp' (by omega)
  exact ⟨E, he, fixed_affine i hp hp' hn hu he⟩

/-- Among all laws with one entry prescribed, only the equal allocation
of the remaining mass allows a rule at the optimal value. -/
theorem fixed_design_iff (i : U) (hp : 0 < p) (hp' : p < 1)
    (hn : Even (Fintype.card U)) (hu : 4 ≤ Fintype.card U) (hd : (D i).toReal = p) :
    BoxBudget (experiment D) 0 1 (fixedValue i p) ↔ ∀ j, (D j).toReal = profile i p j := by
  constructor
  · intro hb j
    have ht := fixed_stability i hp hp' hn hu hd hb
    have hx := nonpos_of_add_le_right ht
    have h₂ : (2 : ℝ) < Fintype.card U := by
      exact_mod_cast (by omega : 2 < Fintype.card U)
    have hs : 0 < fixedScale i p := by
      unfold fixedScale
      split
      · exact (profile_interior i hp hp' (by omega)).factor_eq.2
      exact div_pos (by linarith) (sub_pos.mpr h₂)
    have hr : 0 < (Fintype.card U : ℝ) - 1 := by linarith
    have hc := nonpos_of_mul_nonpos_right hx
      (show 0 < fixedScale i p ^ 2 * ((Fintype.card U : ℝ) / (Fintype.card U - 1))
        by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm ((single_le_sum (fun l _ =>
        sq_nonneg ((D l).toReal - profile i p l)) (mem_univ j)).trans hc) (sq_nonneg _)))
  intro h
  obtain ⟨T, ht, hr, _⟩ := fixed_affine i hp hp' hn hu h
  exact ⟨T, ht, fun y hy => hr y ((bounded_iff y).mp hy)⟩

end

end StatLean.ExperimentalDesign.Omission.Center
