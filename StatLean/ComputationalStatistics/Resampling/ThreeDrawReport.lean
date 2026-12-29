import StatLean.ComputationalStatistics.Resampling.BoundedVarianceReport

/-!
# A sharp bias bound for range-constrained reports from three draws

For at least three labels, two one-dimensional extrema describe the target
range and the best worst-case bias within that range.

## Three draws with reports in the variance range

This development uses the ordered product law and the same matching fraction as
the unrestricted problem. Zero masses are allowed. All competitors are fixed real
functions of the ordered observations. The upper endpoint of the permissible range
is itself identified by maximizing the target over all laws.

The lower bound uses mixtures of product measures. On the upper half of the
spike segment the mixture has nonnegative coefficients on the uniform law,
two-label laws, and point masses. The resulting one-variable bound is attained.
-/

open MeasureTheory ProbabilityTheory Finset
open StatLean.ComputationalStatistics

namespace StatLean.ComputationalStatistics.SmallSample

noncomputable section

variable {m : ℕ}

private def repeated (x : Fin 3 → Fin m) : Prop :=
  x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2

private lemma record_shape (x : Fin 3 → Fin m) :
    (simpsonEstimate x = 1 ∧ constantDraw x = 1 ∧ ∃ i, x = fun _ => i) ∨
    (simpsonEstimate x = 1 / 3 ∧ constantDraw x = 0) ∨
    (simpsonEstimate x = 0 ∧ constantDraw x = 0 ∧ ¬ repeated x) := by
  have he : x = (fun _ => x 1) ↔ x 0 = x 1 ∧ x 1 = x 2 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, (congrFun h 2).symm⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · rfl
      · exact h1.symm
  have hj : constantDraw x = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 := by
    rw [constantDraw, sum_eq_single (x 1)]
    · simp only [he]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (congrFun h 1).symm)
    · exact fun h => (h (mem_univ _)).elim
  by_cases h : x 0 = x 1 ∧ x 1 = x 2
  · refine Or.inl ⟨?_, hj.trans (ite_eq_left h), x 1, he.mpr h⟩
    rw [full_grid]
    simp only [Fin.sum_univ_three]
    norm_num [h.1, h.2]
  rw [ite_eq_right h] at hj
  right
  by_cases hv : repeated x
  · refine Or.inl ⟨?_, hj⟩
    rw [full_grid]
    rcases hv with e | e | e
    · have hn : x 1 ≠ x 2 := fun g => h ⟨e, g⟩
      simp only [Fin.sum_univ_three]
      norm_num [e, hn, Ne.symm hn]
    · have hn : x 1 ≠ x 2 := fun g => h ⟨e.trans g.symm, g⟩
      simp only [Fin.sum_univ_three]
      norm_num [e, hn, Ne.symm hn]
    · have hn : x 0 ≠ x 2 := fun g => h ⟨g.trans e.symm, e⟩
      simp only [Fin.sum_univ_three]
      norm_num [e, hn, Ne.symm hn]
  refine Or.inr ⟨?_, hj, hv⟩
  have ha : x 0 ≠ x 1 := fun e => hv (Or.inl e)
  have hb : x 0 ≠ x 2 := fun e => hv (Or.inr (Or.inl e))
  have hc : x 1 ≠ x 2 := fun e => hv (Or.inr (Or.inr e))
  rw [full_grid]
  simp only [Fin.sum_univ_three]
  norm_num [ha, hb, hc, Ne.symm ha, Ne.symm hb, Ne.symm hc]

private def target3 (q : Law m) : ℝ := (sqsum q - cubes q) / 3 + dispersion q

private lemma variance3_eq {q : Law m} (hq : Valid q) :
    variance simpsonEstimate (Measure.pi fun _ : Fin 3 => categorical q) = target3 q := by
  have h := bias_as_centered_mean (by decide : 2 ≤ 3) hq.1 hq.2 (fun _ => 0)
  have he (x : Fin 3 → Fin m) :
      0 - simpsonEstimate x ^ 2 =
        (-1 / 3) * simpsonEstimate x + (-2 / 3) * constantDraw x := by
    rcases record_shape x with ⟨a, b, -⟩ | ⟨a, b⟩ | ⟨a, b, -⟩ <;>
      rw [a, b] <;> norm_num
  simp_rw [he] at h
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, Collision.integral_simpson_pi (by decide : 2 ≤ 3) hq.1 hq.2,
    constant_mean hq] at h
  simp only [collisionVarianceBias, integral_zero, zero_sub] at h
  unfold target3 dispersion sqsum
  linarith only [h]

private lemma cubes_le_one {q : Law m} (hq : Valid q) : cubes q ≤ 1 := by
  rw [← hq.2]
  refine sum_le_sum fun i _ => ?_
  have hi : q i ≤ 1 :=
    (single_le_sum (fun j _ => hq.1 j) (mem_univ i)).trans hq.2.le
  exact pow_le_of_le_one (hq.1 i) hi (by decide : 3 ≠ 0)

private lemma target3_gap {q : Law m} (_hq : Valid q) :
    2 * target3 q < 2 / 9 + dispersion q := by
  have hi (i) : q i ^ 3 ≤ (3 / 4 * sqsum q + 1 / 3) * q i ^ 2 := by
    have hl : q i ^ 2 ≤ sqsum q :=
      single_le_sum (s := univ) (f := fun j => q j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have hb : q i ≤ 3 / 4 * sqsum q + 1 / 3 := by
      nlinarith only [hl, sq_nonneg (3 * q i - 2)]
    rw [show q i ^ 3 = q i * q i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hc : cubes q ≤ (3 / 4 * sqsum q + 1 / 3) * sqsum q := by
    unfold cubes sqsum
    rw [mul_sum]
    exact sum_le_sum fun i _ => hi i
  unfold target3 dispersion
  nlinarith only [hc, sq_nonneg (27 * sqsum q - 14)]

/-- Variance along the segment from the uniform law to a single label. -/
def threeVarianceCurve (m : ℕ) (t : ℝ) : ℝ :=
  let a := freq m
  (1 - a) * (a / 3 + t^2 / 3 + 2 * (1 - 2*a) * t^3 / 3 - (1 - a) * t^4)

private def spikeCube (m : ℕ) (t : ℝ) : ℝ :=
  let a := freq m
  a^2 + 3 * a * (1 - a) * t^2 + (1 - a) * (1 - 2*a) * t^3

private lemma spike_cubes (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) :
    cubes (spike t i) = spikeCube m t := by
  have h := dispersion_spike hm ht i
  rw [dispersion, sq_spike hm, profile] at h
  unfold spikeCube
  linear_combination h

private lemma spike_value (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) :
    target3 (spike t i) = threeVarianceCurve m t := by
  rw [target3, sq_spike hm, spike_cubes hm ht, dispersion_spike hm ht]
  unfold threeVarianceCurve spikeCube profile
  ring

private lemma spike_dominates (hm : 2 ≤ m) {q : Law m} (hq : Valid q) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin m, sqsum q = sqsum (spike t i) ∧
      cubes q ≤ cubes (spike t i) ∧ target3 q ≤ target3 (spike t i) := by
  obtain ⟨t, ht, he, hd⟩ := dispersion_at_fixed_sq hm hq
  let i : Fin m := ⟨0, by omega⟩
  have hv : sqsum q = sqsum (spike t i) := he.trans (sq_spike hm t i).symm
  have hw : dispersion q ≤ dispersion (spike t i) := by rwa [dispersion_spike hm ht]
  rw [dispersion, dispersion, hv] at hw
  refine ⟨t, ht, i, hv, ?_, ?_⟩
  · linarith only [hw]
  · unfold target3 dispersion
    rw [hv]
    linarith only [hw]

/-- All three-draw variances are bounded by a value attained on a one-label segment. -/
theorem attained_three_variance (m : ℕ) (hm : 2 ≤ m) :
    ∃ M : ℝ, IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M ∧
      IsGreatest {v : ℝ | ∃ q : Fin m → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
        variance simpsonEstimate (Measure.pi fun _ : Fin 3 => categorical q) = v} M := by
  have hc : Continuous (threeVarianceCurve m) := by unfold threeVarianceCurve; fun_prop
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) hc.continuousOn
  refine ⟨threeVarianceCurve m t, ⟨⟨t, ht, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact h hu
  · let i : Fin m := ⟨0, by omega⟩
    have hq := spike_valid hm ht i
    exact ⟨spike t i, hq.1, hq.2, (variance3_eq hq).trans (spike_value hm ht i)⟩
  · rintro _ ⟨q, h0, h1, rfl⟩
    have hq : Valid q := ⟨h0, h1⟩
    obtain ⟨u, hu, j, _, _, hj⟩ := spike_dominates hm hq
    rw [variance3_eq hq]
    rw [spike_value hm hu] at hj
    exact hj.trans (h hu)

/-- Curve of lower bounds from the label mixtures at a prescribed report ceiling. -/
def threeRangeBound (m : ℕ) (M t : ℝ) : ℝ :=
  let j := 3 * (1 - freq m) * t^2 * (1 - t)
  (profile (freq m) t + j * (1 / 9 - M)) / (2 - j)

private def excess (M B : ℝ) : ℝ := B + 1 / 9 - M

private def combinedLoss (m : ℕ) (M B t : ℝ) : ℝ :=
  profile (freq m) t + 3 * (1 - freq m) * t^2 * (1 - t) * excess M B

private lemma denom_pos (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 2 - 3 * (1 - freq m) * t^2 * (1 - t) := by
  have ha := (basic hm).1
  have h0 := ht.1
  have h1 := ht.2
  have hp : 0 ≤ (1 - t)^2 * (1 + 2*t) := by positivity
  have hq : 0 ≤ t^2 * (t + 3 * freq m * (1 - t)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg h0 (mul_nonneg (by positivity) (sub_nonneg.mpr h1)))
  nlinarith only [hp, hq]

private lemma bound_iff (hm : 2 ≤ m) (M B : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    threeRangeBound m M t ≤ B ↔ combinedLoss m M B t ≤ 2 * B := by
  unfold threeRangeBound combinedLoss excess
  rw [div_le_iff₀ (denom_pos hm ht)]
  constructor <;> intro h <;> nlinarith only [h]

private lemma max_bound_exists (hm : 2 ≤ m) (M : ℝ) :
    ∃ B : ℝ, IsGreatest (threeRangeBound m M '' Set.Icc (1 / 2 : ℝ) 1) B := by
  have hc : ContinuousOn (threeRangeBound m M) (Set.Icc (1 / 2 : ℝ) 1) := by
    unfold threeRangeBound profile
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro t ht
    exact (denom_pos hm (t := t) ⟨by linarith [ht.1], ht.2⟩).ne'
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (1 / 2 : ℝ) ≤ 1 by norm_num)) hc
  refine ⟨threeRangeBound m M t, ⟨t, ht, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact h hu

private lemma cap_gap (hm : 2 ≤ m) {M : ℝ}
    (hM : IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M) :
    M < 1 / 9 + threeDrawBias m := by
  obtain ⟨t, ht, hv⟩ := hM.1
  let i : Fin m := ⟨0, by omega⟩
  have h := target3_gap (spike_valid hm ht i)
  rw [spike_value hm ht, hv, dispersion_spike hm ht] at h
  change M < 1 / 9 + profile (freq m) (criticalContrast m) / 2
  linarith only [h, (peak hm).2 t ht.1]

private lemma bound_strict (hm : 2 ≤ m) {M B : ℝ}
    (hM : IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M)
    (hB : IsGreatest (threeRangeBound m M '' Set.Icc (1 / 2 : ℝ) 1) B) :
    0 < threeDrawBias m ∧ threeDrawBias m < B := by
  let z := criticalContrast m
  have hz : z ∈ Set.Icc (1 / 2 : ℝ) 1 := (peak hm).1
  have ha := (basic hm).1
  have hd : 0 < 1 - freq m := by linarith [(basic hm).2.1]
  have hu : 0 < profile (freq m) (1 / 2) := by
    unfold profile
    norm_num
    positivity
  have hpos : 0 < profile (freq m) z := hu.trans_le ((peak hm).2 _ (by norm_num))
  have hz1 : z < 1 := by
    refine lt_of_le_of_ne hz.2 ?_
    intro h
    rw [h, profile] at hpos
    norm_num at hpos
  have h1 : 0 < 1 - z := sub_pos.mpr hz1
  have h0 : 0 < z := by linarith [hz.1]
  have he : 0 < 3 * (1 - freq m) * z^2 * (1 - z) := by positivity
  have hg := cap_gap hm hM
  refine ⟨?_, lt_of_lt_of_le ?_ (hB.2 (show threeRangeBound m M z ∈
    threeRangeBound m M '' Set.Icc (1 / 2 : ℝ) 1 from ⟨z, hz, rfl⟩))⟩
  · change 0 < profile (freq m) z / 2
    positivity
  · rw [threeRangeBound, lt_div_iff₀ (denom_pos hm (t := z) ⟨h0.le, hz.2⟩)]
    have hp := mul_pos he (sub_pos.mpr hg)
    have h : 2 * threeDrawBias m = profile (freq m) z := by
      change 2 * (profile (freq m) z / 2) = _
      ring
    nlinarith only [hp, h]

private lemma extend_bound (hm : 2 ≤ m) {M B : ℝ}
    (hM : IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M)
    (hB : IsGreatest (threeRangeBound m M '' Set.Icc (1 / 2 : ℝ) 1) B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : combinedLoss m M B t ≤ 2 * B := by
  have upper (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 1) : combinedLoss m M B u ≤ 2 * B :=
    (bound_iff hm M B (t := u) ⟨by linarith [hu.1], hu.2⟩).mp (hB.2 ⟨u, hu, rfl⟩)
  rcases le_total (1 / 2 : ℝ) t with h | h
  · exact upper t ⟨h, ht.2⟩
  have ha := (basic hm).1
  have hd : 0 < 1 - freq m := by linarith [(basic hm).2.1]
  have he : 0 < excess M B := by
    unfold excess
    linarith only [cap_gap hm hM, (bound_strict hm hM hB).2]
  have hh : t * (1 - t) ≤ 1 / 2 * (1 - 1 / 2) := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have rep (u : ℝ) : combinedLoss m M B u =
      (1 - freq m) * u * (u * (1 - u)) *
        (freq m + (1 - freq m) * u + 3 * excess M B) := by
    unfold combinedLoss profile
    ring
  apply le_trans _ (upper (1 / 2) ⟨le_rfl, by norm_num⟩)
  rw [rep, rep]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left h hd.le) hh
      (mul_nonneg h0 h1) (mul_nonneg hd.le (by norm_num))
  · nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr h)]

private def reserve (m : ℕ) := 1 / (3 * ((m : ℝ) + 1))

private lemma reserve_eq (hm : 2 ≤ m) :
    reserve m = freq m / (3 * (1 + freq m)) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold reserve freq
  field_simp

private lemma loss_at_reserve (hm : 2 ≤ m) (M t : ℝ) :
    combinedLoss m M (M - reserve m) t =
      threeVarianceCurve m t - reserve m * (1 - spikeCube m t) := by
  have hp := (basic hm).1
  rw [reserve_eq hm]
  unfold combinedLoss profile excess threeVarianceCurve spikeCube
  field_simp
  ring

private lemma top_test (m : ℕ) :
    threeVarianceCurve m (2 / 3) = (12 - freq m - 11 * freq m ^ 2) / 81 := by
  unfold threeVarianceCurve
  ring

private lemma reserve_three (t : ℝ) :
    threeVarianceCurve 3 t + reserve 3 * spikeCube 3 t ≤ 25 / 144 := by
  have h :
      threeVarianceCurve 3 t + reserve 3 * spikeCube 3 t =
      1 / 12 + (5 * t^2 + 3 * t^3 - 8 * t^4) / 18 := by
    norm_num [threeVarianceCurve, reserve, spikeCube, freq]
    ring
  rw [h]
  nlinarith only [sq_nonneg (t - t^2), sq_nonneg (t^2 - 1 / 2)]

private lemma enough_reserve (hm : 3 ≤ m) {M B : ℝ}
    (hM : IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M)
    (hB : IsGreatest (threeRangeBound m M '' Set.Icc (1 / 2 : ℝ) 1) B) :
    B ≤ M - reserve m := by
  have h2 : 2 ≤ m := by omega
  obtain ⟨t, ht, rfl⟩ := hB.1
  have hv : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [bound_iff h2 _ _ hv, loss_at_reserve h2]
  have hlow : threeVarianceCurve m (2 / 3) ≤ M := hM.2 ⟨2 / 3, by norm_num, rfl⟩
  rw [top_test] at hlow
  by_cases e : m = 3
  · subst m
    have hb := reserve_three t
    norm_num [reserve, freq] at hlow hb ⊢
    linarith only [hlow, hb]
  have hm4 : 4 ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
  have hf : freq m ≤ 1 / 4 := by rw [freq, ← one_div]; gcongr
  have hs : 2 * reserve m ≤ 2 / 15 := by
    unfold reserve
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu : 59 / 432 ≤ M := by
    have hp := (basic h2).1
    nlinarith only [hlow, hf,
      mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ 1 / 4 + freq m by linarith)]
  have hv' : threeVarianceCurve m t ≤ M := hM.2 ⟨t, hv, rfl⟩
  have hr : 0 ≤ reserve m := by unfold reserve; positivity
  let i : Fin m := ⟨0, by omega⟩
  have hc := cubes_le_one (spike_valid h2 hv i)
  rw [spike_cubes h2 hv] at hc
  linarith only [hu, hs, hv', mul_nonneg hr (sub_nonneg.mpr hc)]

private def supplement (m : ℕ) (M B : ℝ) : ℝ :=
  3 * excess M B / ((m : ℝ) - 2)

private lemma supplement_eq (hm : 3 ≤ m) (M B : ℝ) :
    ((m : ℝ) - 2) * supplement m M B = 3 * excess M B := by
  have hp : 2 < (m : ℝ) := by exact_mod_cast (show 2 < m by omega)
  rw [supplement, mul_div_cancel₀ _ (sub_pos.mpr hp).ne']

private lemma supplement_cap (hm : 3 ≤ m) {M B : ℝ}
    (hM : IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M)
    (hB : IsGreatest (threeRangeBound m M '' Set.Icc (1 / 2 : ℝ) 1) B) :
    0 < supplement m M B ∧ B + supplement m M B ≤ M ∧
      0 < 1 - m * supplement m M B := by
  have h2 : 2 ≤ m := by omega
  have hp : 2 < (m : ℝ) := by exact_mod_cast (show 2 < m by omega)
  have he : 0 < excess M B := by
    unfold excess
    linarith only [cap_gap h2 hM, (bound_strict h2 hM hB).2]
  have hd : 0 < (m : ℝ) - 2 := sub_pos.mpr hp
  have hb := enough_reserve hm hM hB
  have hr : ((m : ℝ) + 1) * reserve m = 1 / 3 := by
    unfold reserve
    field_simp
  have hu : supplement m M B ≤ reserve m := by
    rw [supplement, div_le_iff₀ hd, excess]
    linarith only [hr, hb]
  have hk : 0 < reserve m := by unfold reserve; positivity
  refine ⟨div_pos (mul_pos (by norm_num) he) hd, by linarith, ?_⟩
  linarith only [hr, hk, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (m : ℝ))]

private def contrast3 (q : Law m) :=
  ((m : ℝ) + 1) * sqsum q - m * cubes q - 1

private lemma contrast_nonneg {q : Law m} (hq : Valid q) : 0 ≤ contrast3 q := by
  have hf (i j) : 0 ≤ (q i - q j)^2 * (1 - q i - q j) := by
    by_cases e : i = j
    · simp [e]
    have hp : q i + q j ≤ 1 := by
      calc
        _ = ∑ k ∈ ({i, j} : Finset (Fin m)), q k := by
          rw [sum_insert (by simp [e]), sum_singleton]
        _ ≤ ∑ k, q k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hq.1 k)
        _ = 1 := hq.2
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hi (i j) : (q i - q j)^2 * (1 - q i - q j) =
      (q i^2 - q i^3) + (q j^2 - q j^3) + q i^2*q j + q i*q j^2 - (2*q i)*q j := by
    ring
  have row (i) :
      (∑ j, (q i - q j)^2 * (1 - q i - q j)) =
        (m : ℝ) * (q i^2 - q i^3) + (sqsum q - cubes q) + q i^2 +
          q i * sqsum q - 2 * q i := by
    simp only [hi, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq.2, mul_one, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, sqsum, cubes]
    ring
  have hs : (∑ i, ∑ j, (q i - q j)^2 * (1 - q i - q j)) = 2 * contrast3 q := by
    simp only [row, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const,
      hq.2, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold contrast3 sqsum cubes
    ring
  have h : 0 ≤ ∑ i, ∑ j, (q i - q j)^2 * (1 - q i - q j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hf i j
  linarith only [h, hs]

private lemma contrast_spike (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin m) :
    contrast3 (spike t i) = ((m : ℝ) - 2) * (1 - freq m) * t^2 * (1 - t) := by
  rw [contrast3, sq_spike hm, spike_cubes hm ht]
  unfold spikeCube
  linear_combination (1 - freq m) * (1 - 3*t^2 + 2*t^3) * (basic hm).2.2

/-- The three reports correspond to a constant, two-label or three-label record.
The arguments M and B are the report ceiling and the absolute-bias threshold. -/
def threeRangeReport (m : ℕ) (M B : ℝ) (x : Fin 3 → Fin m) : ℝ :=
  simpsonEstimate x ^ 2 - constantDraw x + B - supplement m M B *
    (((m : ℝ) + 1) * simpsonEstimate x - m * constantDraw x - 1)

private lemma const_value {x : Fin 3 → Fin m} (M B : ℝ)
    (hx : simpsonEstimate x = 1) (hj : constantDraw x = 1) :
    threeRangeReport m M B x = B := by
  rw [threeRangeReport, hx, hj]
  ring

private lemma double_value (hm : 3 ≤ m) {x : Fin 3 → Fin m} (M B : ℝ)
    (hx : simpsonEstimate x = 1 / 3) (hj : constantDraw x = 0) :
    threeRangeReport m M B x = M := by
  rw [threeRangeReport, hx, hj]
  have he := supplement_eq hm M B
  unfold excess at he
  linear_combination (-1 / 3) * he

private lemma report_feasible (hm : 3 ≤ m) {M B : ℝ}
    (hM : IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M)
    (hB : IsGreatest (threeRangeBound m M '' Set.Icc (1 / 2 : ℝ) 1) B)
    (x : Fin 3 → Fin m) : threeRangeReport m M B x ∈ Set.Icc 0 M := by
  obtain ⟨hs, hc, _⟩ := supplement_cap hm hM hB
  obtain ⟨ha, hb⟩ := bound_strict (show 2 ≤ m by omega) hM hB
  rcases record_shape x with ⟨h, j, -⟩ | ⟨h, j⟩ | ⟨h, j, -⟩
  · rw [const_value M B h j]
    exact ⟨ha.le.trans hb.le, by linarith⟩
  · rw [double_value hm M B h j]
    exact ⟨by linarith, le_rfl⟩
  · have e : threeRangeReport m M B x = B + supplement m M B := by
      rw [threeRangeReport, h, j]
      ring
    rw [e]
    exact ⟨by linarith, hc⟩

private lemma report_bias {q : Law m} (hq : Valid q) (M B : ℝ) :
    collisionVarianceBias q (threeRangeReport m M B) =
      B - (dispersion q + supplement m M B * contrast3 q) := by
  have := isProbabilityMeasure_categorical hq.1 hq.2
  let b := supplement m M B
  have e (x : Fin 3 → Fin m) : threeRangeReport m M B x - simpsonEstimate x ^ 2 =
      B + b + (-b * ((m : ℝ) + 1)) * simpsonEstimate x + (b * m - 1) * constantDraw x := by
    unfold threeRangeReport b
    ring
  rw [bias_as_centered_mean (by decide : 2 ≤ 3) hq.1 hq.2]
  simp_rw [e]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    Collision.integral_simpson_pi (by decide : 2 ≤ 3) hq.1 hq.2, constant_mean hq]
  unfold b contrast3 dispersion sqsum
  ring

private lemma report_spike (hm : 3 ≤ m) (M B : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) :
    collisionVarianceBias (spike t i) (threeRangeReport m M B) =
      B - combinedLoss m M B t := by
  have h2 : 2 ≤ m := by omega
  rw [report_bias (spike_valid h2 ht i), dispersion_spike h2 ht, contrast_spike h2 ht]
  unfold combinedLoss
  linear_combination -((1 - freq m) * t^2 * (1 - t)) * supplement_eq hm M B

private lemma report_upper (hm : 3 ≤ m) {M B : ℝ}
    (hM : IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M)
    (hB : IsGreatest (threeRangeBound m M '' Set.Icc (1 / 2 : ℝ) 1) B)
    {q : Law m} (hq : Valid q) :
    |collisionVarianceBias q (threeRangeReport m M B)| ≤ B := by
  have h2 : 2 ≤ m := by omega
  obtain ⟨t, ht, i, he, hc, _⟩ := spike_dominates h2 hq
  obtain ⟨hp, _, hg⟩ := supplement_cap hm hM hB
  rw [report_bias hq, abs_le]
  constructor
  · have hw : dispersion (spike t i) + supplement m M B * contrast3 (spike t i) =
        combinedLoss m M B t := by
      have hs := report_spike hm M B ht i
      rw [report_bias (spike_valid h2 ht i)] at hs
      linarith only [hs]
    have hu := extend_bound h2 hM hB ht
    rw [← hw] at hu
    unfold dispersion contrast3 at hu ⊢
    rw [he]
    nlinarith only [hu, mul_nonneg hg.le (sub_nonneg.mpr hc)]
  exact sub_le_self _ (add_nonneg (dispersion_nonneg hq) (mul_nonneg hp.le (contrast_nonneg hq)))

private lemma support_two_labels (i j : Fin m) (x : Fin 3 → Fin m)
    (hp : ∀ r, pair i j (x r) ≠ 0) : repeated x := by
  have h (a : Fin 3) : x a = i ∨ x a = j := by
    by_contra! e
    exact hp a (by simp [pair, point, Ne.symm e.1, Ne.symm e.2])
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  unfold repeated
  grind

private lemma pair_comparison (hm : 3 ≤ m) (T : Rule m 3) (M B : ℝ)
    (cap : ∀ x, T x ≤ M)
    (diag : ∀ i, expected (point i) (fun x => T x - threeRangeReport m M B x) ≤ 0)
    (i j : Fin m) :
    expected (pair i j) (fun x => T x - threeRangeReport m M B x) ≤ 0 := by
  refine sum_nonpos fun x _ => ?_
  by_cases h : ∀ r, pair i j (x r) ≠ 0
  · have hp := support_two_labels i j x h
    refine mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun r _ => (pair_valid i j).1 (x r)) ?_
    rcases record_shape x with ⟨_, _, a, rfl⟩ | ⟨ha, hb⟩ | ⟨_, _, hn⟩
    · simpa only [expected_point] using diag a
    · dsimp only
      rw [double_value hm M B ha hb]
      exact sub_nonpos.mpr (cap x)
    · exact (hn hp).elim
  push Not at h
  obtain ⟨r, hr⟩ := h
  have hz : (∏ k, pair i j (x k)) = 0 := prod_eq_zero (mem_univ r) hr
  rw [hz, zero_mul]

private lemma report_lower (hm : 3 ≤ m) {M B : ℝ} (T : Rule m 3)
    (cap : ∀ x, T x ≤ M)
    (hb : ∀ q : Law m, Valid q → |collisionVarianceBias q T| ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) : threeRangeBound m M t ≤ B := by
  have h2 : 2 ≤ m := by omega
  let D (x) := T x - threeRangeReport m M B x
  have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have at_center : expected (center m) D ≤ 0 := by
    let i : Fin m := ⟨0, by omega⟩
    have e : spike 0 i = center m := by funext k; simp [spike, center]
    have h := report_spike hm M B (t := 0) (by norm_num) i
    rw [e] at h
    have he : combinedLoss m M B 0 = 0 := by simp [combinedLoss, profile]
    rw [he, sub_zero] at h
    unfold D
    rw [change_bias (center_valid h2), h]
    exact sub_nonpos.mpr (abs_le.mp (hb _ (center_valid h2))).2
  have at_point (i : Fin m) : expected (point i) D ≤ 0 := by
    have e : spike 1 i = point i := by funext k; simp [spike]
    have h := report_spike hm M B (t := 1) (by norm_num) i
    rw [e] at h
    have he : combinedLoss m M B 1 = 0 := by simp [combinedLoss, profile]
    rw [he, sub_zero] at h
    unfold D
    rw [change_bias (point_valid i), h]
    exact sub_nonpos.mpr (abs_le.mp (hb _ (point_valid i))).2
  have at_pair (i j) : expected (pair i j) D ≤ 0 :=
    pair_comparison hm T M B cap at_point i j
  rw [bound_iff h2 M B ht0]
  by_contra! bad
  have pos (i : Fin m) : 0 < expected (spike t i) D := by
    have hq := spike_valid h2 ht0 i
    unfold D
    rw [change_bias hq, report_spike hm M B ht0]
    linarith only [bad, (abs_le.mp (hb _ hq)).1]
  have hw := avg_positive h2 pos
  rw [mix_three_stat h2] at hw
  have h0 : 0 ≤ (1 - t)^2 * (1 + 2*t) :=
    mul_nonneg (sq_nonneg _) (by linarith [ht.1])
  have h1 : 0 ≤ 4 * t^2 * (1 - t) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)
  have h3 : 0 ≤ t^2 * (2*t - 1) :=
    mul_nonneg (sq_nonneg _) (by linarith [ht.1])
  exact hw.not_ge (add_nonpos
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 at_center)
      (mul_nonpos_of_nonneg_of_nonpos h1
        (avg_nonpos h2 (fun i => avg_nonpos h2 (at_pair i)))))
    (mul_nonpos_of_nonneg_of_nonpos h3 (avg_nonpos h2 at_point)))

/-- Every intermediate variance up to the peak is also achieved, using only
the segment between the uniform law and a single label. -/
theorem threeDrawVariance_values (m : ℕ) (hm : 2 ≤ m) {M : ℝ}
    (hM : IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M) (v : ℝ) :
    (∃ q : Fin m → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      variance simpsonEstimate (Measure.pi fun _ : Fin 3 => categorical q) = v) ↔
        v ∈ Set.Icc 0 M := by
  constructor
  · rintro ⟨q, h0, h1, rfl⟩
    have hq : Valid q := ⟨h0, h1⟩
    obtain ⟨t, ht, i, _, _, h⟩ := spike_dominates hm hq
    rw [spike_value hm ht] at h
    exact ⟨variance_nonneg _ _, (variance3_eq hq).le.trans (h.trans (hM.2 ⟨t, ht, rfl⟩))⟩
  rintro ⟨h0, h1⟩
  obtain ⟨t, ht, he⟩ := hM.1
  have hc : Continuous (threeVarianceCurve m) := by unfold threeVarianceCurve; fun_prop
  have hz : threeVarianceCurve m 1 = 0 := by unfold threeVarianceCurve; ring
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc' ht.2 hc.continuousOn
    (show v ∈ Set.Icc (threeVarianceCurve m 1) (threeVarianceCurve m t) by
      rw [hz, he]; exact ⟨h0, h1⟩)
  have hv : u ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1, hu.2⟩
  let i : Fin m := ⟨0, by omega⟩
  have hq := spike_valid hm hv i
  exact ⟨spike u i, hq.1, hq.2, (variance3_eq hq).trans ((spike_value hm hv i).trans e)⟩

/-- Exact worst absolute bias when the reported value must itself be a possible
variance. It strictly exceeds the unrestricted optimum. This statement covers
all ordered rules and the complete simplex, with no invariance assumption. -/
theorem sharp_three_range_bias (m : ℕ) (hm : 3 ≤ m) :
    ∃ M B : ℝ,
      IsGreatest (threeVarianceCurve m '' Set.Icc (0 : ℝ) 1) M ∧
      IsGreatest (threeRangeBound m M '' Set.Icc (0 : ℝ) 1) B ∧
      threeDrawBias m < B ∧
      (∀ x, threeRangeReport m M B x ∈ Set.Icc 0 M) ∧
      (∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
        |collisionVarianceBias q (threeRangeReport m M B)| ≤ B) ∧
      ∀ b : ℝ, B ≤ b ↔
        ∃ T : (Fin 3 → Fin m) → ℝ, (∀ x, T x ∈ Set.Icc 0 M) ∧
          ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
            |collisionVarianceBias q T| ≤ b := by
  have h2 : 2 ≤ m := by omega
  obtain ⟨M, hM, _⟩ := attained_three_variance m h2
  obtain ⟨B, hB⟩ := max_bound_exists h2 M
  obtain ⟨t, ht, he⟩ := hB.1
  have hx := report_feasible hm hM hB
  have hu (q : Law m) (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) :
      |collisionVarianceBias q (threeRangeReport m M B)| ≤ B :=
    report_upper hm hM hB (q := q) ⟨h0, h1⟩
  refine ⟨M, B, hM, ⟨⟨t, ⟨by linarith [ht.1], ht.2⟩, he⟩, ?_⟩,
    (bound_strict h2 hM hB).2, hx, hu, ?_⟩
  · rintro _ ⟨u, h, rfl⟩
    exact (bound_iff h2 M B h).mpr (extend_bound h2 hM hB h)
  intro b
  constructor
  · exact fun h => ⟨threeRangeReport m M B, hx, fun q h0 h1 => (hu q h0 h1).trans h⟩
  rintro ⟨T, hs, h⟩
  rw [← he]
  exact report_lower hm T (fun x => (hs x).2) (fun q hq => h q hq.1 hq.2) ht

end

end StatLean.ComputationalStatistics.SmallSample
