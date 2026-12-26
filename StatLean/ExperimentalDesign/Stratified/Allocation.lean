import StatLean.ExperimentalDesign.Stratified.StratifiedEstimator

/-!
# Exact integer allocation in stratified sampling

Under independent simple random sampling without replacement within each stratum,
the allocation-dependent part of the variance of the stratified mean is a sum of
terms `a i / x i`. Here `x i` is the number sampled in stratum `i`. We allow
zero variances, positive integer lower bounds and stratum-specific upper bounds.

* `allocationCost_sub_le` bounds the improvement from any reallocation by the
  number of units moved times an upper bound on any single transfer's improvement.
* `allocationCost_box_iff` tests such bounds uniformly over intervals of variance weights.
* `isMinOn_allocationCost_iff` and `allocationCost_strict_iff` characterize
  optimality and uniqueness by comparing marginal gains in distinct strata.
* `isMinOn_allocationCost_iff_threshold` gives a common threshold for the gains.
* `isMinOn_allocationCost_succ` justifies adding a unit at any largest available
  gain. This includes ties and the case when all gains are zero.
* `isMinOn_allocationCost_iff_steps` shows that every minimizer can be reached this way.
* `stratifiedSRS_variance_min_iff` applies the criterion to the sampling design.

The priority rule is Algorithm III in T. Wright, "A Simple Method of Exact Optimal
Sample Allocation under Stratification with Any Mixed Constraint Patterns", U.S.
Census Bureau, Research Report Series (Statistics #2014-07), §4.1. Squaring the
priorities and dividing by the square of the population size gives the variance
decreases for the mean. We derive the comparison and uniqueness results directly.
-/

open Finset Function

namespace StatLean.ExperimentalDesign

variable {B : Type*} [Fintype B]

/-- Integer sample sizes within the given bounds and with prescribed total `n`. -/
def IsStratumAllocation (l u : B → ℕ) (n : ℕ) (x : B → ℕ) : Prop :=
  (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∑ i, x i = n

/-- The part of the sampling variance that depends on the allocation. -/
noncomputable def allocationCost (a : B → ℝ) (x : B → ℕ) : ℝ :=
  ∑ i, a i / x i

/-- Variance decrease from increasing a positive stratum sample size from `k` to `k + 1`. -/
noncomputable def allocationGain (w : ℝ) (k : ℕ) : ℝ :=
  w / ((k : ℝ) * (k + 1))

/-- Reallocate a unit from stratum `i` to `j`, leaving the allocation unchanged if
there is no unit to move or the two strata coincide. -/
def transferUnit [DecidableEq B] (x : B → ℕ) (i j : B) : B → ℕ :=
  if i ≠ j ∧ 0 < x i then update (update x i (x i - 1)) j (x j + 1) else x

variable {a : B → ℝ} {l u x y : B → ℕ} {n : ℕ}

private lemma gain_nonneg {w : ℝ} (hw : 0 ≤ w) (k : ℕ) : 0 ≤ allocationGain w k :=
  div_nonneg hw (by positivity)

private lemma gain_mono {w : ℝ} (hw : 0 ≤ w) {k m : ℕ} (hk : 0 < k) (hm : k ≤ m) :
    allocationGain w m ≤ allocationGain w k := by
  have h : (k : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left hw (by positivity)
    (mul_le_mul h (by linarith) (by positivity) (by positivity))

private lemma gain_eq {k : ℕ} (hk : 0 < k) (w : ℝ) :
    w / k - w / ((k : ℝ) + 1) = allocationGain w k := by
  unfold allocationGain
  field_simp
  ring

private lemma sum_change [DecidableEq B] {R : Type*} [AddCommMonoid R]
    (f : B → ℕ → R) (x : B → ℕ) (i : B) (m : ℕ) :
    (∑ b, f b (update x i m b)) + f i (x i) = (∑ b, f b (x b)) + f i m := by
  have he : ∑ b ∈ univ.erase i, f b (update x i m b) = ∑ b ∈ univ.erase i, f b (x b) := by
    refine sum_congr rfl fun b hb => ?_
    rw [update_of_ne (mem_erase.mp hb).1]
  rw [← add_sum_erase _ (fun b => f b (update x i m b)) (mem_univ i),
    ← add_sum_erase _ (fun b => f b (x b)) (mem_univ i), he, update_self]
  ac_rfl

private lemma size_change [DecidableEq B] (x : B → ℕ) (i : B) (m : ℕ) :
    (∑ b, update x i m b) + x i = (∑ b, x b) + m :=
  sum_change (fun _ k => k) x i m

private lemma cost_change [DecidableEq B] (a : B → ℝ) (x : B → ℕ) (i : B) (m : ℕ) :
    allocationCost a (update x i m) + a i / x i = allocationCost a x + a i / m :=
  sum_change (fun b k => a b / k) x i m

/-- A feasible transfer preserves the budget. Its cost is the loss at the donor
minus the gain at the recipient. -/
theorem allocationCost_transfer [DecidableEq B] (a : B → ℝ)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: current allocation.
    (hx : IsStratumAllocation l u n x)
    {i j : B}
    -- USER-INPUT: distinct strata.
    (hne : i ≠ j)
    -- USER-INPUT: donor above its minimum.
    (hi : l i < x i)
    -- USER-INPUT: recipient below its maximum.
    (hj : x j < u j) :
    IsStratumAllocation l u n (transferUnit x i j) ∧
      allocationCost a (transferUnit x i j) =
        allocationCost a x + allocationGain (a i) (x i - 1)
          - allocationGain (a j) (x j) := by
  have xi := hx.1 i
  have xj := hx.1 j
  have xi' := hl i
  have hji := hne.symm
  have hstep : transferUnit x i j = update (update x i (x i - 1)) j (x j + 1) := by
    simp [transferUnit, hne, (hl i).trans hi]
  rw [hstep]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b
    by_cases hj' : b = j
    · subst b
      rw [update_self]
      omega
    rw [update_of_ne hj']
    by_cases hi' : b = i
    · subst b
      rw [update_self]
      omega
    rw [update_of_ne hi']
    exact hx.1 b
  · have e := size_change (update x i (x i - 1)) j (x j + 1)
    rw [update_of_ne hji] at e
    have t := size_change x i (x i - 1)
    rw [hx.2] at t
    omega
  · have e := cost_change a (update x i (x i - 1)) j (x j + 1)
    rw [update_of_ne hji, Nat.cast_add, Nat.cast_one] at e
    have f := gain_eq (k := x i - 1) (by omega) (a i)
    have he : (↑(x i - 1) : ℝ) + 1 = x i := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ x i)
    rw [he] at f
    linarith only [e, f, cost_change a x i (x i - 1), gain_eq ((hl j).trans_le xj.1) (a j)]

/-- The two secant bounds use the fact that a nonzero change has size at least one. -/
private lemma gain_bounds {w : ℝ} (hw : 0 ≤ w) {k m : ℕ} (hk : 0 < k) (hm : k < m) :
    allocationGain w (m - 1) * ((m : ℝ) - k) ≤ w / k - w / m ∧
      w / k - w / m ≤ allocationGain w k * ((m : ℝ) - k) := by
  have h : 0 < m := by omega
  have hm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hk' : (k : ℝ) ≤ ↑(m - 1) := by exact_mod_cast (by omega : k ≤ m - 1)
  have hd : (0 : ℝ) ≤ m - (k : ℝ) := by linarith
  have he : (↑(m - 1) : ℝ) + 1 = m := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
  have eq : w / k - w / m = w / ((k : ℝ) * m) * ((m : ℝ) - k) := by
    field_simp
  rw [eq]
  unfold allocationGain
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hw (by positivity)
      (mul_le_mul_of_nonneg_right hk' (by positivity))) hd,
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hw (by positivity)
      (mul_le_mul_of_nonneg_left hm' (by positivity))) hd⟩

private lemma cost_comparison {w p q : ℝ} (hw : 0 ≤ w) {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m)
    (hp : m < k → p ≤ allocationGain w (k - 1)) (hq : k < m → allocationGain w k ≤ q) :
    w / k - w / m ≤ q * ((m : ℝ) - k) + (q - p) * ↑(k - m) := by
  rcases lt_trichotomy k m with h | rfl | h
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, mul_zero, add_zero]
    exact (gain_bounds hw hk h).2.trans
      (mul_le_mul_of_nonneg_right (hq h) (sub_nonneg.mpr (by exact_mod_cast h.le)))
  · simp
  · rw [Nat.cast_sub h.le]
    have hd : (0 : ℝ) ≤ (k : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast h.le)
    have t := (mul_le_mul_of_nonneg_right (hp h) hd).trans (gain_bounds hw hm h).1
    linarith only [t]

private lemma more_in_some_stratum (hx : IsStratumAllocation l u n x)
    (hy : IsStratumAllocation l u n y) (h : x ≠ y) :
    (univ.filter fun b => y b < x b).Nonempty := by
  by_contra he
  have hle (i : B) : x i ≤ y i :=
    le_of_not_gt fun hi => he ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have ht := sum_lt_sum (s := univ) (fun b _ => hle b)
    ⟨i, mem_univ _, (hle i).lt_of_ne hi⟩
  exact ht.ne (hx.2.trans hy.2.symm)

/-- Some feasible unit transfer would save at least the average saving per moved unit. -/
private lemma exists_transfer_bound (ha : ∀ b, 0 ≤ a b) (hl : ∀ b, 0 < l b)
    (hx : IsStratumAllocation l u n x) (hy : IsStratumAllocation l u n y) (h : x ≠ y) :
    ∃ i j, i ≠ j ∧ l i < x i ∧ x j < u j ∧ 0 < ∑ b, (↑(x b - y b) : ℝ) ∧
      allocationCost a x - allocationCost a y ≤
        (allocationGain (a j) (x j) - allocationGain (a i) (x i - 1)) *
          ∑ b, (↑(x b - y b) : ℝ) := by
  obtain ⟨i, hi, hp⟩ := exists_min_image _ (fun b => allocationGain (a b) (x b - 1))
    (more_in_some_stratum hx hy h)
  obtain ⟨j, hj, hq⟩ := exists_max_image _ (fun b => allocationGain (a b) (x b))
    (more_in_some_stratum hy hx h.symm)
  have hdi : y i < x i := (mem_filter.mp hi).2
  have hdj : x j < y j := (mem_filter.mp hj).2
  have hij : i ≠ j := by
    rintro rfl
    exact hdi.not_ge hdj.le
  refine ⟨i, j, hij, (hy.1 i).1.trans_lt hdi, hdj.trans_le (hy.1 j).2, ?_, ?_⟩
  · refine sum_pos' (fun b _ => by positivity) ⟨i, mem_univ _, ?_⟩
    exact_mod_cast Nat.sub_pos_of_lt hdi
  let p := allocationGain (a i) (x i - 1)
  let q := allocationGain (a j) (x j)
  have hbal : ∑ b, ((y b : ℝ) - x b) = 0 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hx.2, hy.2, sub_self]
  unfold allocationCost
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b, (q * ((y b : ℝ) - x b) + (q - p) * ↑(x b - y b)) := by
      refine sum_le_sum fun b hb => cost_comparison (ha b) ((hl b).trans_le (hx.1 b).1)
        ((hl b).trans_le (hy.1 b).1) ?_ ?_
      · exact fun h' => hp b (mem_filter.mpr ⟨hb, h'⟩)
      · exact fun h' => hq b (mem_filter.mpr ⟨hb, h'⟩)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hbal, mul_zero, zero_add]

/-- A uniform upper bound on the saving from a single transfer bounds the saving
from any reallocation by that bound times the number of units moved. -/
theorem allocationCost_sub_le {ε : ℝ}
    -- USER-INPUT: nonnegative variance weights.
    (ha : ∀ b, 0 ≤ a b)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: starting allocation.
    (hx : IsStratumAllocation l u n x)
    -- USER-INPUT: comparison allocation.
    (hy : IsStratumAllocation l u n y)
    -- USER-INPUT: cap on any transfer saving.
    (he : ∀ i j, i ≠ j → l i < x i → x j < u j →
      allocationGain (a j) (x j) ≤
        allocationGain (a i) (x i - 1) + ε) :
    allocationCost a x - allocationCost a y ≤
      ε * ∑ b, (↑(x b - y b) : ℝ) := by
  by_cases h : x = y
  · subst y
    simp
  obtain ⟨i, j, hij, hi, hj, ht, hc⟩ := exists_transfer_bound ha hl hx hy h
  exact hc.trans (mul_le_mul_of_nonneg_right (by linarith only [he i j hij hi hj]) ht.le)

/-- A single transfer moves exactly one unit, even when some strata are at a bound. -/
private lemma moved_one [DecidableEq B] {i j : B} (hne : i ≠ j) (hi : 0 < x i) :
    (∑ b, (↑(x b - transferUnit x i j b) : ℝ)) = 1 := by
  rw [sum_eq_single i]
  · rw [transferUnit, ite_eq_left ⟨hne, hi⟩, update_of_ne hne, update_self,
      show x i - (x i - 1) = 1 by omega, Nat.cast_one]
  · intro b _ hbi
    rw [transferUnit, ite_eq_left ⟨hne, hi⟩]
    by_cases hbj : b = j
    · subst b
      rw [update_self, Nat.sub_eq_zero_of_le (Nat.le_succ _), Nat.cast_zero]
    rw [update_of_ne hbj, update_of_ne hbi, Nat.sub_self, Nat.cast_zero]
  · simp

/-- When weights are only known within intervals, a uniform bound on the saving
per unit moved is equivalent to a test using the two adverse endpoints of every
feasible transfer. Taking zero gives optimality for every weight vector in the box. -/
theorem allocationCost_box_iff {lo hi : B → ℝ} {ε : ℝ}
    -- USER-INPUT: nonnegative lower endpoints.
    (ha : ∀ b, 0 ≤ lo b)
    -- USER-INPUT: nonempty weight intervals.
    (hb : ∀ b, lo b ≤ hi b)
    -- USER-INPUT: positive lower sample sizes.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: feasible allocation.
    (hx : IsStratumAllocation l u n x) :
    (∀ w : B → ℝ, (∀ b, lo b ≤ w b ∧ w b ≤ hi b) →
      ∀ y, IsStratumAllocation l u n y →
        allocationCost w x - allocationCost w y ≤
          ε * ∑ b, (↑(x b - y b) : ℝ)) ↔
      ∀ i j, i ≠ j → l i < x i → x j < u j →
        allocationGain (hi j) (x j) ≤
          allocationGain (lo i) (x i - 1) + ε := by
  classical
  constructor
  · intro h i j hij hi' hj
    let w := update lo j (hi j)
    have hw (b : B) : lo b ≤ w b ∧ w b ≤ hi b := by
      by_cases hbj : b = j
      · subst b
        simp [w, hb j]
      simp [w, update_of_ne hbj, hb b]
    obtain ⟨hf, he⟩ := allocationCost_transfer w hl hx hij hi' hj
    have hs := h w hw _ hf
    have hwi : w i = lo i := update_of_ne hij _ _
    have hwj : w j = hi j := update_self _ _ _
    rw [he, moved_one hij ((hl i).trans hi'), hwi, hwj, mul_one] at hs
    linarith only [hs]
  · intro h w hw y hy
    refine allocationCost_sub_le (fun b => (ha b).trans (hw b).1) hl hx hy ?_
    intro i j hij hi' hj
    have mono (k : ℕ) {p q : ℝ} (hpq : p ≤ q) :
        allocationGain p k ≤ allocationGain q k :=
      div_le_div_of_nonneg_right hpq (by positivity)
    exact (mono _ (hw j).2).trans ((h i j hij hi' hj).trans
      (add_le_add (mono _ (hw i).1) le_rfl))

/-- Local optimality under single-unit transfers is equivalent to global optimality
at the specified total sample size. -/
theorem isMinOn_allocationCost_iff
    -- USER-INPUT: nonnegative variance weights.
    (ha : ∀ b, 0 ≤ a b)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: feasible allocation.
    (hx : IsStratumAllocation l u n x) :
    IsMinOn (allocationCost a)
        {z | IsStratumAllocation l u n z} x ↔
      ∀ i j, i ≠ j → l i < x i → x j < u j →
        allocationGain (a j) (x j) ≤
          allocationGain (a i) (x i - 1) := by
  classical
  rw [isMinOn_iff]
  constructor
  · intro hm i j hij hi hj
    obtain ⟨hf, he⟩ := allocationCost_transfer a hl hx hij hi hj
    have hb := hm _ hf
    rw [he] at hb
    linarith only [hb]
  · intro h z hz
    have hb := allocationCost_sub_le (ε := 0) ha hl hx hz
      (fun i j hij hi hj => by simpa using h i j hij hi hj)
    rwa [zero_mul, sub_nonpos] at hb

/-- The minimizer is unique exactly when every feasible transfer between
distinct strata increases the criterion strictly. -/
theorem allocationCost_strict_iff
    -- USER-INPUT: nonnegative variance weights.
    (ha : ∀ b, 0 ≤ a b)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: feasible allocation.
    (hx : IsStratumAllocation l u n x) :
    (∀ z, IsStratumAllocation l u n z → x ≠ z →
      allocationCost a x < allocationCost a z) ↔
      ∀ i j, i ≠ j → l i < x i → x j < u j →
        allocationGain (a j) (x j) <
          allocationGain (a i) (x i - 1) := by
  classical
  constructor
  · intro hm i j hij hi hj
    obtain ⟨hf, he⟩ := allocationCost_transfer a hl hx hij hi hj
    have hne : x ≠ transferUnit x i j := by
      intro h
      have := congrFun h j
      simp [transferUnit, hij, (hl i).trans hi] at this
    have hb := hm _ hf hne
    rw [he] at hb
    linarith only [hb]
  · intro h z hz hne
    obtain ⟨i, j, hij, hi, hj, ht, hc⟩ := exists_transfer_bound ha hl hx hz hne
    exact sub_neg.mp (hc.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr (h i j hij hi hj)) ht))

/-- Optimality is equivalent to a common nonnegative threshold between all
available next gains and all removable last gains. -/
theorem isMinOn_allocationCost_iff_threshold
    -- USER-INPUT: nonnegative variance weights.
    (ha : ∀ b, 0 ≤ a b)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: feasible allocation.
    (hx : IsStratumAllocation l u n x) :
    IsMinOn (allocationCost a)
        {z | IsStratumAllocation l u n z} x ↔
      ∃ t : ℝ, 0 ≤ t ∧
        (∀ j, x j < u j → allocationGain (a j) (x j) ≤ t) ∧
        ∀ i, l i < x i →
          t ≤ allocationGain (a i) (x i - 1) := by
  rw [isMinOn_allocationCost_iff ha hl hx]
  constructor
  · intro h
    by_cases hs : (univ.filter fun b => x b < u b).Nonempty
    · obtain ⟨j, hj, hm⟩ := exists_max_image _ (fun b => allocationGain (a b) (x b)) hs
      refine ⟨_, gain_nonneg (ha j) (x j), fun b hb => hm b (mem_filter.mpr ⟨mem_univ _, hb⟩),
        fun i hi => ?_⟩
      by_cases hij : i = j
      · subst i
        have := hl j
        exact gain_mono (ha j) (by omega) (Nat.sub_le _ _)
      exact h i j hij hi (mem_filter.mp hj).2
    · exact ⟨0, le_rfl, fun j hj => (hs ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim,
        fun i _ => gain_nonneg (ha i) _⟩
  · rintro ⟨t, _, hq, hp⟩ i j _ hi hj
    exact (hq j hj).trans (hp i hi)

/-- Adding a unit at any available stratum of maximal gain preserves optimality.
The gain is the exact decrease of the optimal value for the next budget. -/
theorem isMinOn_allocationCost_succ [DecidableEq B] {j : B}
    -- USER-INPUT: nonnegative variance weights.
    (ha : ∀ b, 0 ≤ a b)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: starting allocation.
    (hx : IsStratumAllocation l u n x)
    -- USER-INPUT: optimality at the original budget.
    (hm : IsMinOn (allocationCost a)
      {z | IsStratumAllocation l u n z} x)
    -- USER-INPUT: available place.
    (hj : x j < u j)
    -- USER-INPUT: maximal gain among available places.
    (hmax : ∀ b, x b < u b →
      allocationGain (a b) (x b) ≤
        allocationGain (a j) (x j)) :
    let y := update x j (x j + 1)
    IsStratumAllocation l u (n + 1) y ∧
      IsMinOn (allocationCost a)
        {z | IsStratumAllocation l u (n + 1) z} y ∧
      allocationCost a y =
        allocationCost a x - allocationGain (a j) (x j) := by
  have xj := hx.1 j
  have hj' := (hl j).trans_le xj.1
  have hy : IsStratumAllocation l u (n + 1) (update x j (x j + 1)) := by
    constructor
    · intro b
      by_cases h : b = j
      · subst b
        rw [update_self]
        omega
      rw [update_of_ne h]
      exact hx.1 b
    · have e := size_change x j (x j + 1)
      rw [hx.2] at e
      omega
  refine ⟨hy, (isMinOn_allocationCost_iff_threshold ha hl hy).2
    ⟨_, gain_nonneg (ha j) (x j), ?_, ?_⟩, ?_⟩
  · intro b hb
    by_cases h : b = j
    · subst b
      rw [update_self]
      exact gain_mono (ha j) hj' (Nat.le_succ _)
    rw [update_of_ne h] at hb ⊢
    exact hmax b hb
  · intro i hi
    by_cases h : i = j
    · subst i
      rw [update_self, Nat.add_sub_cancel]
    rw [update_of_ne h] at hi ⊢
    exact (isMinOn_allocationCost_iff ha hl hx).1 hm i j h hi hj
  · have e := cost_change a x j (x j + 1)
    rw [Nat.cast_add, Nat.cast_one] at e
    linarith only [e, gain_eq hj' (a j)]

/-- Every budget between the sums of the bounds has an optimal allocation.
Start with the lower bounds and apply the maximal-gain step. -/
theorem exists_isMinOn_allocationCost
    -- USER-INPUT: nonnegative variance weights.
    (ha : ∀ b, 0 ≤ a b)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: compatible upper bounds.
    (hu : ∀ b, l b ≤ u b)
    -- USER-INPUT: enough samples for all minima.
    (hlo : ∑ b, l b ≤ n)
    -- USER-INPUT: enough capacity for the budget.
    (hup : n ≤ ∑ b, u b) :
    ∃ x, IsStratumAllocation l u n x ∧
      IsMinOn (allocationCost a)
        {z | IsStratumAllocation l u n z} x := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlo
  clear hlo
  induction k with
  | zero =>
    have hx : IsStratumAllocation l u (∑ b, l b) l := ⟨fun b => ⟨le_rfl, hu b⟩, rfl⟩
    exact ⟨l, hx, (isMinOn_allocationCost_iff ha hl hx).2
      (fun i _ _ hi _ => (lt_irrefl (l i) hi).elim)⟩
  | succ k ih =>
    obtain ⟨x, hx, hm⟩ := ih (by omega)
    have hs : (univ.filter fun b => x b < u b).Nonempty := by
      by_contra hn
      have hux (b : B) : u b ≤ x b :=
        le_of_not_gt fun h => hn ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      have hsum : ∑ b, u b ≤ ∑ b, x b := sum_le_sum fun b _ => hux b
      rw [hx.2] at hsum
      omega
    obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun b => allocationGain (a b) (x b)) hs
    obtain ⟨hy, ho, _⟩ := isMinOn_allocationCost_succ ha hl hx hm (mem_filter.mp hj).2
      (fun b hb => hmax b (mem_filter.mpr ⟨mem_univ _, hb⟩))
    exact ⟨_, hy, ho⟩

/-- A one-unit increase with maximum available gain, allowing any choice in a tie. -/
def IsAllocationStep [DecidableEq B] (a : B → ℝ) (u x y : B → ℕ) : Prop :=
  ∃ j, x j < u j ∧ (∀ i, x i < u i → allocationGain (a i) (x i) ≤
    allocationGain (a j) (x j)) ∧ y = update x j (x j + 1)

/-- Following any finite sequence of priority steps yields a minimizer at its own size. -/
private lemma optimal_of_steps [DecidableEq B] (ha : ∀ b, 0 ≤ a b) (hl : ∀ b, 0 < l b)
    (hu : ∀ b, l b ≤ u b) (hp : Relation.ReflTransGen (IsAllocationStep a u) l x) :
    ∃ k, IsStratumAllocation l u k x ∧
      IsMinOn (allocationCost a) {z | IsStratumAllocation l u k z} x := by
  induction hp with
  | refl =>
    have hf : IsStratumAllocation l u (∑ b, l b) l := ⟨fun b => ⟨le_rfl, hu b⟩, rfl⟩
    exact ⟨_, hf, (isMinOn_allocationCost_iff ha hl hf).2
      (fun i _ _ hi _ => (lt_irrefl (l i) hi).elim)⟩
  | tail _ step ih =>
    obtain ⟨k, hf, hm⟩ := ih
    obtain ⟨j, hj, hmax, rfl⟩ := step
    obtain ⟨hy, ho, _⟩ := isMinOn_allocationCost_succ ha hl hf hm hj hmax
    exact ⟨k + 1, hy, ho⟩

private lemma unfinished {z : B → ℕ} (hz : ∀ b, l b ≤ z b ∧ z b ≤ x b) (h : z ≠ x) :
    (univ.filter fun b => z b < x b).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, (hz i).2.lt_of_ne hi⟩⟩

/-- Build a prescribed minimizer without ever overshooting any of its coordinates. -/
private lemma steps_to_optimal [DecidableEq B] (ha : ∀ b, 0 ≤ a b) (hl : ∀ b, 0 < l b)
    (hx : IsStratumAllocation l u n x)
    (hm : IsMinOn (allocationCost a) {z | IsStratumAllocation l u n z} x)
    (k : ℕ) (z : B → ℕ) (hz : ∀ b, l b ≤ z b ∧ z b ≤ x b)
    (hsize : n ≤ (∑ b, z b) + k) : Relation.ReflTransGen (IsAllocationStep a u) z x := by
  induction k generalizing z with
  | zero =>
    suffices z = x by
      subst z
      exact .refl
    by_contra h
    obtain ⟨i, hi⟩ := unfinished hz h
    have he := sum_lt_sum (s := univ) (fun b _ => (hz b).2)
      ⟨i, mem_univ i, (mem_filter.mp hi).2⟩
    rw [hx.2] at he
    omega
  | succ k ih =>
    by_cases h : z = x
    · subst z
      exact .refl
    obtain ⟨i, hi, hmax⟩ := exists_max_image _ (fun b => allocationGain (a b) (z b))
      (unfinished hz h)
    have hix : z i < x i := (mem_filter.mp hi).2
    have best (j : B) (hju : z j < u j) : allocationGain (a j) (z j) ≤
        allocationGain (a i) (z i) := by
      by_cases hj : z j < x j
      · exact hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
      have he : z j = x j := ((hz j).2).antisymm (le_of_not_gt hj)
      have hne : i ≠ j := fun h' => hj (h' ▸ hix)
      rw [he] at hju ⊢
      exact ((isMinOn_allocationCost_iff ha hl hx).1 hm i j hne ((hz i).1.trans_lt hix)
        hju).trans (gain_mono (ha i) ((hl i).trans_le (hz i).1) (by omega))
    refine Relation.ReflTransGen.head
      ⟨i, hix.trans_le (hx.1 i).2, best, rfl⟩ (ih (update z i (z i + 1)) ?_ ?_)
    · intro b
      by_cases hbi : b = i
      · subst b
        rw [update_self]
        exact ⟨(hz i).1.trans (Nat.le_succ _), hix⟩
      rw [update_of_ne hbi]
      exact hz b
    · have := size_change z i (z i + 1)
      omega

/-- The priority rule generates exactly the set of optimal allocations, including
all ties, when started at the lower bounds. -/
theorem isMinOn_allocationCost_iff_steps [DecidableEq B]
    -- USER-INPUT: nonnegative variance weights.
    (ha : ∀ b, 0 ≤ a b)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: feasible allocation.
    (hx : IsStratumAllocation l u n x) :
    IsMinOn (allocationCost a)
        {z | IsStratumAllocation l u n z} x ↔
      Relation.ReflTransGen (IsAllocationStep a u) l x := by
  constructor
  · intro hm
    exact steps_to_optimal ha hl hx hm n l (fun b => ⟨le_rfl, (hx.1 b).1⟩) (by omega)
  · intro hs
    have hu (b : B) := (hx.1 b).1.trans (hx.1 b).2
    obtain ⟨k, hk, hm⟩ := optimal_of_steps ha hl hu hs
    rwa [← hx.2, hk.2]

variable {U : Type*} [Fintype U] [DecidableEq U] [DecidableEq B]

/-- Squared stratum share times the finite-population variance within the stratum. -/
noncomputable def stratumVarianceWeight (st : U → B) (f : U → ℝ) (b : B) : ℝ :=
  ((Fintype.card (Stratum st b) : ℝ) / Fintype.card U) ^ 2 *
    populationVariance (fun i : Stratum st b => f i)

/-- The finite population correction subtracts a term independent of the
allocation, namely the criterion evaluated at the census sizes. -/
theorem stratifiedSRS_variance_eq_allocationCost
    (st : U → B) (f : U → ℝ)
    -- USER-INPUT: all samples fit their strata.
    (h : ∀ b, x b ≤ Fintype.card (Stratum st b))
    -- USER-INPUT: every stratum is sampled.
    (hp : ∀ b, 0 < x b) :
    pmfVar (stratifiedSRS st x h)
        (stratifiedMeanEstimator st f) =
      allocationCost (stratumVarianceWeight st f) x -
        allocationCost (stratumVarianceWeight st f)
          (fun b => Fintype.card (Stratum st b)) := by
  rw [stratifiedSRS_mean_variance st x h (fun b => (hp b).ne') f]
  unfold allocationCost stratumVarianceWeight
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have hb := hp b
  have hc := hb.trans_le (h b)
  field_simp

/-- A bounded integer allocation minimizes the actual variance of the stratified
sample mean exactly when no one-unit transfer has positive net gain. -/
theorem stratifiedSRS_variance_min_iff
    (st : U → B) (f : U → ℝ)
    -- USER-INPUT: positive lower bounds.
    (hl : ∀ b, 0 < l b)
    -- USER-INPUT: upper bounds fit the strata.
    (hu : ∀ b, u b ≤ Fintype.card (Stratum st b))
    -- USER-INPUT: feasible allocation.
    (hx : IsStratumAllocation l u n x) :
    (∀ z (hz : IsStratumAllocation l u n z),
      pmfVar (stratifiedSRS st x
          (fun b => (hx.1 b).2.trans (hu b)))
        (stratifiedMeanEstimator st f) ≤
      pmfVar (stratifiedSRS st z
          (fun b => (hz.1 b).2.trans (hu b)))
        (stratifiedMeanEstimator st f)) ↔
      ∀ i j, i ≠ j → l i < x i → x j < u j →
        allocationGain (stratumVarianceWeight st f j) (x j) ≤
          allocationGain (stratumVarianceWeight st f i)
            (x i - 1) := by
  have ha (b : B) : 0 ≤ stratumVarianceWeight st f b :=
    mul_nonneg (sq_nonneg _) (populationVariance_nonneg _)
  rw [← isMinOn_allocationCost_iff ha hl hx, isMinOn_iff]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [stratifiedSRS_variance_eq_allocationCost st f _ (fun b => (hl b).trans_le (hx.1 b).1),
    stratifiedSRS_variance_eq_allocationCost st f _ (fun b => (hl b).trans_le (hz.1 b).1),
    sub_le_sub_iff_right]

end StatLean.ExperimentalDesign
