import StatLean.ComputationalStatistics.Resampling.SmallSampleBias

/-!
# Reports in the range of the sampling variance

These results constrain each output of the report. The range is determined
by the statistical target over the entire probability simplex.

## Restricting reports to the range of the target variance

Here the bound on the report is imposed separately at every record.
For two draws and for three binary draws the matching fraction has only two
values. The same certificate applies after rescaling these two numbers.
-/

open MeasureTheory ProbabilityTheory Finset
open StatLean.ComputationalStatistics

namespace StatLean.ComputationalStatistics.SmallSample

variable {m n : ℕ}

private def TwoLevels (m n : ℕ) (l : ℝ) : Prop :=
  ∀ x : Fin n → Fin m, (simpsonEstimate x = 1 ∧ ∃ i, x = fun _ => i) ∨ simpsonEstimate x = l

/-- Collision frequency from the entire indicator grid minus its diagonal. -/
lemma full_grid (x : Fin n → Fin m) :
    simpsonEstimate x =
      (∑ i, ((∑ j, if x i = x j then (1 : ℝ) else 0) - 1)) / (n * (n - 1) : ℝ) := by
  rw [← collisionFrequency_eq_simpsonEstimate, collisionFrequency]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_sub (mem_univ i), ite_eq_left rfl]

private lemma levels_two (m : ℕ) : TwoLevels m 2 0 := by
  intro x
  by_cases h : x 0 = x 1
  · refine Or.inl ⟨?_, x 1, ?_⟩
    · rw [full_grid]
      simp only [Fin.sum_univ_two]
      norm_num [h]
    · funext i
      fin_cases i
      · exact h
      · rfl
  · right
    rw [full_grid]
    simp only [Fin.sum_univ_two]
    norm_num [h, Ne.symm h]

private lemma levels_three_binary : TwoLevels 2 3 (1 / 3) := by
  intro x
  by_cases h : x 0 = x 1 ∧ x 1 = x 2
  · refine Or.inl ⟨?_, x 2, ?_⟩
    · rw [full_grid]
      simp only [Fin.sum_univ_three]
      norm_num [h.1, h.2]
    · funext i
      fin_cases i
      · exact h.1.trans h.2
      · exact h.2
      · rfl
  right
  rw [full_grid]
  have hh : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by omega
  rcases hh with e | e | e
  · have ne : x 1 ≠ x 2 := fun f => h ⟨e, f⟩
    simp only [Fin.sum_univ_three]
    norm_num [e, ne, Ne.symm ne]
  · have ne : x 1 ≠ x 2 := fun f => h ⟨e.trans f.symm, f⟩
    simp only [Fin.sum_univ_three]
    norm_num [e, ne, Ne.symm ne]
  · have ne : x 0 ≠ x 2 := fun f => h ⟨f.trans e.symm, e⟩
    simp only [Fin.sum_univ_three]
    norm_num [e, ne, Ne.symm ne]

private noncomputable def levelReport (A J : ℝ) (x : Fin n → Fin m) :=
  if simpsonEstimate x = 1 then A else J

private noncomputable def matchMass (q : Law m) (l : ℝ) := (sqsum q - l) / (1 - l)

private lemma level_bias (hn : 2 ≤ n) {l : ℝ} (hl : l < 1) (hx : TwoLevels m n l)
    {q : Law m} (hq : Valid q) (A J : ℝ) :
    collisionVarianceBias (n := n) q (levelReport A J) =
      A * matchMass q l + J * (1 - matchMass q l) -
        (1 - l) ^ 2 * matchMass q l * (1 - matchMass q l) := by
  have := isProbabilityMeasure_categorical hq.1 hq.2
  have h1 := (sub_pos.mpr hl).ne'
  let c := (A - 1 - (J - l^2)) / (1 - l)
  have he (x : Fin n → Fin m) :
      levelReport A J x - simpsonEstimate x ^ 2 = J - l^2 - c * l + c * simpsonEstimate x := by
    unfold levelReport
    rcases hx x with ⟨h, -⟩ | h
    · rw [h, ite_eq_left rfl]
      unfold c
      field_simp [h1]
      ring
    · rw [h, ite_eq_right hl.ne]
      ring
  rw [bias_as_centered_mean hn hq.1 hq.2]
  simp_rw [he]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_const_mul, Collision.integral_simpson_pi hn hq.1 hq.2]
  unfold c matchMass sqsum
  field_simp [h1]
  ring

private lemma level_variance (hn : 2 ≤ n) {l : ℝ} (hl : l < 1) (hx : TwoLevels m n l)
    {q : Law m} (hq : Valid q) :
    variance simpsonEstimate (Measure.pi fun _ : Fin n => categorical q) =
      (1 - l) ^ 2 * matchMass q l * (1 - matchMass q l) := by
  have h := level_bias hn hl hx hq 0 0
  have z : (levelReport 0 0 : Rule m n) = fun _ => 0 := by
    funext x
    simp [levelReport]
  simpa [collisionVarianceBias, z] using h

/-- At a point mass the only possible record is constant. -/
lemma expected_point (T : Rule m n) (i : Fin m) :
    expected (point i) T = T (fun _ => i) := by
  unfold expected
  rw [sum_eq_single (fun _ : Fin n => i)]
  · simp [point]
  · intro x _ hx
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    change x k ≠ i at hk
    have hp : point i (x k) = 0 := ite_eq_right (Ne.symm hk)
    rw [prod_eq_zero (mem_univ k) hp, zero_mul]
  · intro h
    exact (h (mem_univ _)).elim

private lemma level_point_bias (hn : 2 ≤ n) {l : ℝ} (hl : l < 1) (hx : TwoLevels m n l)
    (T : Rule m n) (i : Fin m) :
    collisionVarianceBias (point i) T = T (fun _ => i) := by
  have he : matchMass (point i) l = 1 := by
    rw [matchMass, sq_point, div_self (sub_pos.mpr hl).ne']
  rw [collisionVarianceBias, categorical_product_mean (point_valid i).1,
    level_variance hn hl hx (point_valid i), he]
  change expected (point i) T - _ = _
  rw [expected_point]
  ring

private lemma matchMass_exists (hm : 2 ≤ m) {l w : ℝ}
    (hl0 : 0 ≤ l) (hl : l < 1) (hw0 : 1 / 2 ≤ w) (hw : w ≤ 1) :
    ∃ q : Law m, Valid q ∧ matchMass q l = w := by
  let Q := l + (1 - l) * w
  have hQ : freq m ≤ Q := by
    unfold Q
    nlinarith only [(basic hm).2.1, hl0, mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hw0)]
  have hQ' : Q ≤ 1 := by
    unfold Q
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hw)]
  have hd : 0 < 1 - freq m := by linarith [(basic hm).2.1]
  let t := Real.sqrt ((Q - freq m) / (1 - freq m))
  have he : t^2 = (Q - freq m) / (1 - freq m) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hQ) hd.le)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hle : t^2 ≤ 1 := he.le.trans (by rw [div_le_iff₀ hd]; linarith)
    nlinarith only [hle, sq_nonneg (t - 1)]
  let i : Fin m := ⟨0, by omega⟩
  refine ⟨spike t i, spike_valid hm ht i, ?_⟩
  rw [matchMass, sq_spike hm, he, mul_div_cancel₀ _ hd.ne', div_eq_iff (sub_pos.mpr hl).ne']
  unfold Q
  ring

private lemma level_range (hm : 2 ≤ m) (hn : 2 ≤ n) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l < 1) (hx : TwoLevels m n l) (v : ℝ) :
    (∃ q : Fin m → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      variance simpsonEstimate (Measure.pi fun _ : Fin n => categorical q) = v) ↔
        v ∈ Set.Icc 0 ((1 - l) ^ 2 / 4) := by
  constructor
  · rintro ⟨q, h0, h1, rfl⟩
    refine ⟨variance_nonneg _ _, ?_⟩
    rw [level_variance hn hl hx (q := q) ⟨h0, h1⟩]
    nlinarith only [sq_nonneg ((1 - l) * (matchMass q l - 1 / 2))]
  rintro ⟨hv, hv'⟩
  have hd := sq_pos_of_pos (sub_pos.mpr hl)
  let t := Real.sqrt (1 - 4 * v / (1 - l) ^ 2)
  have h0 : 0 ≤ 1 - 4 * v / (1 - l) ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ hd]
    linarith
  have he : t^2 = 1 - 4 * v / (1 - l) ^ 2 := Real.sq_sqrt h0
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := by
    have hu : t^2 ≤ 1 := he.le.trans (sub_le_self _ (div_nonneg (by linarith) hd.le))
    nlinarith only [hu, sq_nonneg (t - 1)]
  obtain ⟨q, hq, h⟩ := matchMass_exists hm hl0 hl
    (w := (1 + t) / 2) (by linarith) (by linarith)
  refine ⟨q, hq.1, hq.2, ?_⟩
  rw [level_variance hn hl hx hq, h]
  have hmul : (1 - l) ^ 2 * (1 - t^2) = 4 * v := by
    rw [he, sub_sub_cancel, mul_div_cancel₀ _ hd.ne']
  linear_combination (1 / 4) * hmul

/-- Exactly the range in which a valid variance report must lie for two draws. -/
theorem twoDrawVariance_range (m : ℕ) (hm : 2 ≤ m) (v : ℝ) :
    (∃ q : Fin m → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      variance simpsonEstimate (Measure.pi fun _ : Fin 2 => categorical q) = v) ↔
        v ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  simpa only [sub_zero, one_pow] using level_range hm le_rfl le_rfl zero_lt_one (levels_two m) v

/-- For three binary draws the top of the range is smaller. -/
theorem binaryThreeVariance_range (v : ℝ) :
    (∃ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      variance simpsonEstimate (Measure.pi fun _ : Fin 3 => categorical q) = v) ↔
        v ∈ Set.Icc (0 : ℝ) (1 / 9) := by
  have h := level_range le_rfl (by decide) (by norm_num) (by norm_num) levels_three_binary v
  rwa [show (1 - (1 : ℝ) / 3)^2 / 4 = 1 / 9 by norm_num] at h

private noncomputable def boundaryPrice := 13 / 4 - Real.sqrt 10
private noncomputable def worstMass := Real.sqrt 10 / 2 - 1

private lemma range_constants :
    1 / 12 < boundaryPrice ∧ boundaryPrice < 1 / 4 ∧
      1 / 2 ≤ worstMass ∧ worstMass ≤ 1 := by
  have h : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg _
  have hl : 3 < Real.sqrt 10 := by nlinarith
  have hu : Real.sqrt 10 < 19 / 6 := by nlinarith
  unfold boundaryPrice worstMass
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma cap_identity (B d w : ℝ) :
    B * w + d^2 / 4 * (1 - w) - d^2 * w * (1 - w) + B =
      d^2 * (w - worstMass)^2 + (1 + w) * (B - d^2 * boundaryPrice) := by
  unfold boundaryPrice worstMass
  have h : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  linear_combination -(d^2 / 4) * h

private lemma restricted_lower (hm : 2 ≤ m) (hn : 2 ≤ n) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l < 1) (hx : TwoLevels m n l) {B : ℝ}
    (T : Rule m n) (cap : ∀ x, T x ≤ (1 - l) ^ 2 / 4)
    (hb : ∀ q : Law m, Valid q → |collisionVarianceBias q T| ≤ B) :
    (1 - l) ^ 2 * boundaryPrice ≤ B := by
  obtain ⟨_, _, hw, hw'⟩ := range_constants
  obtain ⟨q, hq, h⟩ := matchMass_exists hm hl0 hl hw hw'
  let R : Rule m n := levelReport B ((1 - l) ^ 2 / 4)
  have hu (x) : T x ≤ R x := by
    unfold R levelReport
    split
    next h1 =>
      rcases hx x with ⟨_, i, rfl⟩ | he
      · have hm' := (abs_le.mp (hb _ (point_valid i))).2
        rwa [level_point_bias hn hl hx] at hm'
      · exact (hl.ne (he.symm.trans h1)).elim
    next => exact cap x
  have hs : expected q (fun x => T x - R x) ≤ 0 := by
    refine sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.mpr (hu x))
    exact prod_nonneg fun j _ => hq.1 (x j)
  rw [change_bias hq] at hs
  unfold R at hs
  rw [level_bias hn hl hx hq, h] at hs
  have hp : 0 < 1 + worstMass := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hp
  have e := cap_identity B (1 - l) worstMass
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at e
  linarith only [hs, (abs_le.mp (hb q hq)).1, e]

private lemma restricted_upper (hm : 2 ≤ m) (hn : 2 ≤ n)
    {l : ℝ} (hl : l < 1) (hx : TwoLevels m n l)
    (ha : 1 / 6 ≤ (freq m - l) / (1 - l)) :
    ∃ T : Rule m n, (∀ x, T x ∈ Set.Icc 0 ((1 - l) ^ 2 / 4)) ∧
      ∀ q : Law m, Valid q → |collisionVarianceBias q T| ≤ (1 - l) ^ 2 * boundaryPrice := by
  let B := (1 - l) ^ 2 * boundaryPrice
  have hp := range_constants.1
  have hu := range_constants.2.1
  have hd := sub_pos.mpr hl
  refine ⟨levelReport B ((1 - l) ^ 2 / 4), ?_, ?_⟩
  · intro x
    unfold levelReport B
    split
    · exact ⟨mul_nonneg (sq_nonneg _) (by linarith),
        by nlinarith only [mul_nonneg (sq_nonneg (1 - l)) (sub_nonneg.mpr hu.le)]⟩
    · exact ⟨by positivity, le_rfl⟩
  intro q hq
  let w := matchMass q l
  have hw : 1 / 6 ≤ w :=
    ha.trans (div_le_div_of_nonneg_right (sub_le_sub_right (sq_range hm hq).1 _) hd.le)
  have hw' : w ≤ 1 := by
    rw [show w = (sqsum q - l) / (1 - l) from rfl, div_le_iff₀ hd]
    linarith only [(sq_range hm hq).2]
  rw [level_bias hn hl hx hq, abs_le]
  change -B ≤ B * w + (1 - l) ^ 2 / 4 * (1 - w) - (1 - l) ^ 2 * w * (1 - w) ∧ _ ≤ B
  constructor
  · have h := cap_identity B (1 - l) w
    rw [show B - (1 - l) ^ 2 * boundaryPrice = 0 from sub_self _, mul_zero, add_zero] at h
    linarith only [h, mul_nonneg (sq_nonneg (1 - l)) (sq_nonneg (w - worstMass))]
  · change B * w + (1 - l) ^ 2 / 4 * (1 - w) - (1 - l) ^ 2 * w * (1 - w) ≤ B
    have hv : 0 ≤ w + boundaryPrice - 1 / 4 := by linarith only [hw, hp]
    unfold B
    nlinarith only [mul_nonneg (sq_nonneg (1 - l))
      (mul_nonneg (sub_nonneg.mpr hw') hv)]

private lemma big_alphabet (hm : 7 ≤ m) (x : Fin 2 → Fin m) :
    twoDrawReport m x ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  have hmr : 7 ≤ (m : ℝ) := by exact_mod_cast hm
  have hf : freq m ≤ 1 / 7 := by
    unfold freq
    rw [← one_div]
    gcongr
  have hp := (basic (show 2 ≤ m by omega)).1
  have h0 : 0 ≤ twoDrawBias m := by unfold twoDrawBias; positivity
  have h1 : twoDrawBias m + freq m ≤ 1 / 4 := by
    change (1 - freq m)^2 / 8 + _ ≤ _
    nlinarith only [hf, mul_nonneg (sub_nonneg.mpr hf)
      (show 0 ≤ 1 / 7 + freq m by linarith)]
  rcases levels_two m x with ⟨hx, -⟩ | hx <;>
    rw [twoDrawReport, hx] <;> constructor <;> linarith

/-- With a pointwise range requirement, two draws have a different optimal
bias exactly on alphabets with two through six labels. -/
theorem twoDrawRangeBias_le_iff (m : ℕ) (hm : 2 ≤ m) (B : ℝ) :
    (if m ≤ 6 then 13 / 4 - Real.sqrt 10 else twoDrawBias m) ≤ B ↔
      ∃ T : (Fin 2 → Fin m) → ℝ, (∀ x, T x ∈ Set.Icc (0 : ℝ) (1 / 4)) ∧
        ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
          |collisionVarianceBias q T| ≤ B := by
  by_cases h : m ≤ 6
  · rw [ite_eq_left h]
    have hf : 1 / 6 ≤ (freq m - 0) / (1 - 0) := by
      have hmr : (m : ℝ) ≤ 6 := by exact_mod_cast h
      have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [sub_zero, sub_zero, div_one, freq, ← one_div]
      gcongr
    constructor
    · intro hB
      obtain ⟨T, hu, ht⟩ := restricted_upper hm le_rfl zero_lt_one (levels_two m) hf
      refine ⟨T, ?_, fun q h0 h1 => le_trans ?_ hB⟩
      · simpa only [sub_zero, one_pow] using hu
      · simpa only [sub_zero, one_pow, one_mul, boundaryPrice] using ht q ⟨h0, h1⟩
    rintro ⟨T, hu, ht⟩
    have hp := restricted_lower hm le_rfl le_rfl zero_lt_one (levels_two m) (B := B) T
      (fun x => by simpa only [sub_zero, one_pow] using (hu x).2)
      (fun q hq => ht q hq.1 hq.2)
    simpa only [sub_zero, one_pow, one_mul, boundaryPrice] using hp
  · rw [ite_eq_right h]
    constructor
    · intro hB
      exact ⟨twoDrawReport m, big_alphabet (by omega),
        fun q h0 h1 => (upper_two hm (q := q) ⟨h0, h1⟩).trans hB⟩
    rintro ⟨T, -, ht⟩
    exact (twoDrawBias_le_iff m hm B).mpr ⟨T, ht⟩

/-- The binary three-draw problem has the same two-level lower certificate
after rescaling. Every admissible rule must work at both point masses. -/
theorem binaryThreeRangeBias_le_iff (B : ℝ) :
    (4 / 9) * (13 / 4 - Real.sqrt 10) ≤ B ↔
      ∃ T : (Fin 3 → Fin 2) → ℝ, (∀ x, T x ∈ Set.Icc (0 : ℝ) (1 / 9)) ∧
        ∀ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
          |collisionVarianceBias q T| ≤ B := by
  have ha : (1 : ℝ) / 6 ≤ (freq 2 - 1 / 3) / (1 - 1 / 3) := by norm_num [freq]
  have hC : (1 - (1 : ℝ) / 3)^2 / 4 = 1 / 9 := by norm_num
  have hd : (1 - (1 : ℝ) / 3)^2 = 4 / 9 := by norm_num
  constructor
  · intro hB
    obtain ⟨T, hu, ht⟩ :=
      restricted_upper le_rfl (by decide) (by norm_num) levels_three_binary ha
    rw [hC] at hu
    refine ⟨T, hu, fun q h0 h1 => le_trans ?_ hB⟩
    simpa only [hd, boundaryPrice] using ht q ⟨h0, h1⟩
  rintro ⟨T, hu, ht⟩
  have hp := restricted_lower le_rfl (by decide) (by norm_num) (by norm_num)
    levels_three_binary (B := B) T (fun x => by rw [hC]; exact (hu x).2)
    (fun q hq => ht q hq.1 hq.2)
  simpa only [hd, boundaryPrice] using hp

/-- Requiring possible values of the variance costs strictly positive bias
for every alphabet of size two through six. -/
theorem twoDrawBias_lt_rangePrice (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ 6) :
    twoDrawBias m < 13 / 4 - Real.sqrt 10 := by
  have hmr : (m : ℝ) ≤ 6 := by exact_mod_cast hu
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hf : 1 / 6 ≤ freq m := by
    rw [freq, ← one_div]
    gcongr
  have h1 : twoDrawBias m ≤ 25 / 288 := by
    change (1 - freq m)^2 / 8 ≤ _
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf)
      (show 0 ≤ 11 / 6 - freq m by linarith [(basic hm).2.1])]
  have h2 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 10 < 911 / 288 := by nlinarith
  linarith

end StatLean.ComputationalStatistics.SmallSample
