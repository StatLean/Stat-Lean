import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The exponential `x ↦ e^{-x}` on `[0, ∞]`

Laplace transforms and Laplace functionals of `[0, ∞]`-valued random variables are expectations
of `e^{-Y}` with the convention `e^{-∞} = 0`. This file packages that function as
`ENNReal.expNeg : ℝ≥0∞ → ℝ≥0∞` and proves the small API used by the point-process files: its
values, the functional equation `expNeg (x + y) = expNeg x * expNeg y`, strict antitonicity,
continuity and measurability, and its behaviour on monotone limits and countable sums. Its
inverse on `[0, 1]` is `ENNReal.negLog t = -log t`, with `negLog 0 = ∞`; it is used to write
the exponent `u*` of the marking formula (5.8).

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §2.3, where the convention
`e^{-∞} := 0` is fixed immediately before Definition 2.8, and §1.1, where the Laplace transform
(1.9) of the Poisson distribution is computed "also for `Po(∞)`".

**Proof formalization notes.** `expNeg x` is defined as `EReal.exp (-x)`, so that the convention
`e^{-∞} = 0` is `EReal.exp_bot` and the functional equation is `EReal.exp_add`. With Lean's
convention `0 * ∞ = 0` in `ℝ≥0∞` one has `expNeg (0 * ∞) = 1` and `expNeg (c * ∞) = 0` for
`c ≠ 0`, which is exactly the book's reading of `e^{-c Y}` on the event `{Y = ∞}`.
-/

open scoped ENNReal NNReal Topology

open Filter

namespace ENNReal

/-- `expNeg x = e^{-x}` for `x ∈ [0, ∞]`, with the convention `e^{-∞} = 0` of Last–Penrose §2.3.
It is an order-reversing homeomorphism of `[0, ∞]` onto `[0, 1]`. -/
noncomputable def expNeg (x : ℝ≥0∞) : ℝ≥0∞ :=
  EReal.exp (-(x : EReal))

@[simp]
lemma expNeg_zero : expNeg 0 = 1 := by
  simp [expNeg]

@[simp]
lemma expNeg_top : expNeg ∞ = 0 := by
  simp [expNeg]

lemma expNeg_coe (x : ℝ≥0) : expNeg x = ENNReal.ofReal (Real.exp (-(x : ℝ))) := by
  rw [expNeg, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, EReal.exp_coe]

lemma expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    expNeg (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal, expNeg_coe, Real.coe_toNNReal _ hx]

lemma expNeg_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ∞) :
    expNeg x = ENNReal.ofReal (Real.exp (-x.toReal)) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hx]
  exact expNeg_ofReal ENNReal.toReal_nonneg

lemma toReal_expNeg_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ∞) :
    (expNeg x).toReal = Real.exp (-x.toReal) := by
  rw [expNeg_of_ne_top hx, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- The functional equation `e^{-(x + y)} = e^{-x} e^{-y}` on `[0, ∞]`. -/
lemma expNeg_add (x y : ℝ≥0∞) : expNeg (x + y) = expNeg x * expNeg y := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  rw [← ENNReal.coe_add, expNeg_coe, expNeg_coe, expNeg_coe,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, NNReal.coe_add, neg_add]

lemma expNeg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    expNeg (∑ i ∈ s, f i) = ∏ i ∈ s, expNeg (f i) := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, expNeg_add, ih]

lemma expNeg_nsmul (n : ℕ) (x : ℝ≥0∞) : expNeg (n • x) = expNeg x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, expNeg_add, ih, pow_succ]

lemma expNeg_natCast_mul (n : ℕ) (x : ℝ≥0∞) : expNeg (n * x) = expNeg x ^ n := by
  rw [← nsmul_eq_mul, expNeg_nsmul]

lemma expNeg_le_one (x : ℝ≥0∞) : expNeg x ≤ 1 := by
  rw [expNeg, EReal.exp_le_one_iff, EReal.neg_le, neg_zero]
  exact EReal.coe_ennreal_nonneg x

lemma expNeg_lt_top (x : ℝ≥0∞) : expNeg x < ∞ := by
  exact (expNeg_le_one x).trans_lt ENNReal.one_lt_top

lemma expNeg_ne_top (x : ℝ≥0∞) : expNeg x ≠ ∞ := by
  exact (expNeg_lt_top x).ne

private lemma expNeg_strictAnti_aux : StrictAnti expNeg := by
  intro a b h
  exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.2 (EReal.coe_ennreal_lt_coe_ennreal_iff.2 h))

@[simp]
lemma expNeg_eq_zero_iff {x : ℝ≥0∞} : expNeg x = 0 ↔ x = ∞ := by
  rw [expNeg, EReal.exp_eq_zero_iff, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]

@[simp]
lemma expNeg_eq_one_iff {x : ℝ≥0∞} : expNeg x = 1 ↔ x = 0 := by
  exact ⟨fun h => expNeg_strictAnti_aux.injective (h.trans expNeg_zero.symm),
    fun h => h ▸ expNeg_zero⟩

lemma expNeg_pos {x : ℝ≥0∞} (hx : x ≠ ∞) : 0 < expNeg x := by
  exact pos_iff_ne_zero.2 (expNeg_eq_zero_iff.not.2 hx)

lemma expNeg_strictAnti : StrictAnti expNeg := by
  exact expNeg_strictAnti_aux

lemma expNeg_antitone : Antitone expNeg := by
  exact expNeg_strictAnti.antitone

lemma expNeg_injective : Function.Injective expNeg := by
  exact expNeg_strictAnti.injective

@[simp]
lemma expNeg_le_expNeg_iff {x y : ℝ≥0∞} : expNeg x ≤ expNeg y ↔ y ≤ x := by
  exact expNeg_strictAnti.le_iff_ge

@[simp]
lemma expNeg_lt_expNeg_iff {x y : ℝ≥0∞} : expNeg x < expNeg y ↔ y < x := by
  exact expNeg_strictAnti.lt_iff_gt

/-- `expNeg (∞ * x)` is the indicator of `{x = 0}`: the Laplace transform at `c = ∞` reads off
the void probability. -/
lemma expNeg_top_mul (x : ℝ≥0∞) : expNeg (∞ * x) = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ENNReal.top_mul hx, expNeg_top]
    simp [hx]

/-- `x ↦ e^{-x}` is continuous on `[0, ∞]`, including at `∞`. -/
lemma continuous_expNeg : Continuous expNeg := by
  exact ENNReal.continuous_exp.comp (continuous_neg.comp continuous_coe_ennreal_ereal)

@[fun_prop]
lemma measurable_expNeg : Measurable expNeg := by
  exact continuous_expNeg.measurable

/-- For `c ∈ [0, ∞)` the map `x ↦ e^{-c x}` is continuous on `[0, ∞]`. (For `c = ∞` it is the
indicator of `{0}`, which is not continuous.) -/
lemma continuous_expNeg_coe_mul (c : ℝ≥0) : Continuous fun x : ℝ≥0∞ => expNeg (c * x) := by
  exact continuous_expNeg.comp (ENNReal.continuous_const_mul ENNReal.coe_ne_top)

/-- The elementary bound `1 - e^{-x} ≤ x`. -/
lemma one_sub_expNeg_le (x : ℝ≥0∞) : 1 - expNeg x ≤ x := by
  rcases eq_or_ne x ∞ with rfl | hx
  · exact le_top
  rw [expNeg_of_ne_top hx]
  calc 1 - ENNReal.ofReal (Real.exp (-x.toReal))
      = ENNReal.ofReal (1 - Real.exp (-x.toReal)) := by
        rw [ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal x.toReal :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-x.toReal)])
    _ = x := ENNReal.ofReal_toReal hx

/-- `expNeg` turns suprema into infima. -/
lemma expNeg_iSup {ι : Sort*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    expNeg (⨆ i, f i) = ⨅ i, expNeg (f i) := by
  exact Antitone.map_ciSup_of_continuousAt continuous_expNeg.continuousAt expNeg_antitone
    (OrderTop.bddAbove _)

/-- `expNeg` turns infima into suprema (also over an empty index type: both sides are `0`). -/
lemma expNeg_iInf {ι : Sort*} (f : ι → ℝ≥0∞) :
    expNeg (⨅ i, f i) = ⨆ i, expNeg (f i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact Antitone.map_ciInf_of_continuousAt continuous_expNeg.continuousAt expNeg_antitone
      (OrderBot.bddBelow _)

/-- `e^{-∑ f}` is the decreasing limit of the finite products `∏_{i < n} e^{-f i}`. -/
lemma expNeg_tsum (f : ℕ → ℝ≥0∞) :
    expNeg (∑' n, f n) = ⨅ n, ∏ i ∈ Finset.range n, expNeg (f i) := by
  rw [ENNReal.tsum_eq_iSup_nat, expNeg_iSup]
  simp_rw [expNeg_sum]

lemma tendsto_prod_expNeg (f : ℕ → ℝ≥0∞) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, expNeg (f i)) atTop (𝓝 (expNeg (∑' n, f n))) := by
  rw [expNeg_tsum]
  refine tendsto_atTop_iInf (antitone_nat_of_succ_le fun n => ?_)
  rw [Finset.prod_range_succ]
  calc (∏ i ∈ Finset.range n, expNeg (f i)) * expNeg (f n)
      ≤ (∏ i ∈ Finset.range n, expNeg (f i)) * 1 := by gcongr; exact expNeg_le_one _
    _ = ∏ i ∈ Finset.range n, expNeg (f i) := mul_one _

/-- `negLog t = -log t` for `t ∈ [0, 1]`, with `negLog 0 = ∞`; it is `0` for `t ≥ 1`. On
`[0, 1]` it is the inverse of `expNeg` (Last–Penrose (5.8) uses it to define `u*`). -/
noncomputable def negLog (t : ℝ≥0∞) : ℝ≥0∞ :=
  (-(ENNReal.log t)).toENNReal

@[simp]
lemma negLog_zero : negLog 0 = ∞ := by
  rw [negLog, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]

@[simp]
lemma negLog_one : negLog 1 = 0 := by
  rw [negLog, ENNReal.log_one, neg_zero, EReal.toENNReal_zero]

lemma negLog_of_one_le {t : ℝ≥0∞} (ht : 1 ≤ t) : negLog t = 0 := by
  refine EReal.toENNReal_of_nonpos ?_
  rw [EReal.neg_le, neg_zero]
  exact ENNReal.zero_le_log_iff.2 ht

@[simp]
lemma negLog_expNeg (x : ℝ≥0∞) : negLog (expNeg x) = x := by
  rw [negLog, expNeg, EReal.log_exp, neg_neg, EReal.toENNReal_coe]

lemma expNeg_negLog {t : ℝ≥0∞} (ht : t ≤ 1) : expNeg (negLog t) = t := by
  have h0 : 0 ≤ -ENNReal.log t := EReal.neg_nonneg.2 (ENNReal.log_le_zero_iff.2 ht)
  rw [expNeg, negLog, EReal.coe_toENNReal h0, neg_neg, ENNReal.exp_log]

lemma negLog_antitone : Antitone negLog := by
  intro a b h
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone h))

lemma negLog_mul {s t : ℝ≥0∞} (hs : s ≤ 1) (ht : t ≤ 1) :
    negLog (s * t) = negLog s + negLog t := by
  apply expNeg_injective
  rw [expNeg_negLog (mul_le_one' hs ht), expNeg_add, expNeg_negLog hs, expNeg_negLog ht]

@[fun_prop]
lemma measurable_negLog : Measurable negLog := by
  exact (EReal.continuous_toENNReal.comp
    (continuous_neg.comp ENNReal.continuous_log)).measurable

end ENNReal
