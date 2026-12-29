import StatLean.ExperimentalDesign.SurveySampling.MeanDesign

/-!
# Which observations determine a minimax mean report?

The underlying finite-population mean problem and sample-size bound
are those of `MeanDesign`. The comparisons below fix the design.

## Uniqueness of optimal rules on a bounded response box

This section compares observable, deterministic rules only on the
support of one fixed optimal sampling design. A coordinate omitted with positive
probability supplies slack for a perturbation when it is observed. The result
does not impose unbiasedness or a bound on the rule off the response box.

Aggarwal (1959), pp. 210–212 discusses minimax sampling procedures with costs.
Here the constraint is expected sample size and the comparison fixes the design.
-/

open Finset

namespace StatLean.ExperimentalDesign

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A rule attains the joint minimax bound for this design. A budget condition
on the design is imposed separately when comparing optimal designs. -/
def AttainsMeanBound (D : SamplingDesign U) (n : ℕ)
    (T : (U → ℝ) → Finset U → ℝ) : Prop :=
  UsesSampleResponses D T ∧
    ∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      surveyMeanRisk D T y ≤ minimaxMeanValue (Fintype.card U) n

/-- Uniqueness means agreement with shrinkage where the experiment can be observed. -/
def UniqueOptimalMean (D : SamplingDesign U) (n : ℕ) : Prop :=
  ∀ T, AttainsMeanBound D n T → ∀ s ∈ D.support, ∀ y : U → ℝ,
    (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → T y s = shrunkenSampleMean n y s

omit [DecidableEq U] in
private lemma support_le (D : SamplingDesign U) {f g : Finset U → ℝ}
    (hf : ∀ s ∈ D.support, f s ≤ g s) : pmfExpect D f ≤ pmfExpect D g := by
  unfold pmfExpect
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ D.support
  · exact mul_le_mul_of_nonneg_left (hf s hs) ENNReal.toReal_nonneg
  have he : D s = 0 := not_ne_iff.mp (fun h => hs ((D.mem_support_iff s).2 h))
  simp [he]

omit [DecidableEq U] in
private lemma single_expect (D : SamplingDesign U) {s : Finset U}
    (hs : D.support = {s}) (f : Finset U → ℝ) : pmfExpect D f = f s := by
  rw [← pmfExpect_const D (f s)]
  apply le_antisymm
  · apply support_le
    intro t ht
    rw [hs, Set.mem_singleton_iff] at ht
    exact le_of_eq (congrArg f ht)
  · apply support_le
    intro t ht
    rw [hs, Set.mem_singleton_iff] at ht
    exact le_of_eq (congrArg f ht.symm)

omit [DecidableEq U] in
private lemma mean_cap (n : ℕ) :
    minimaxMeanValue (Fintype.card U) n ≤ 1 := by
  let d := meanShrinkage (Fintype.card U) n
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  change d ^ 2 / (4 * (n + d : ℝ) ^ 2) ≤ 1
  rcases (show 0 ≤ (n : ℝ) + d by positivity).eq_or_lt with he | he
  · simp [← he]
  rw [div_le_iff₀ (by positivity)]
  have hd' : d ^ 2 ≤ (n + d : ℝ) ^ 2 :=
    pow_le_pow_left₀ hd (le_add_of_nonneg_left (Nat.cast_nonneg n)) _
  nlinarith only [hd', sq_nonneg (n + d : ℝ)]

omit [DecidableEq U] in
private lemma estimate_error_le {n : ℕ} (hn : 0 < n)
    (s : Finset U) (hs : s.card = n) (y : U → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    shrunkenSampleMean n y s - populationMean y ≤ 1 := by
  have hsum : (∑ i ∈ s, y i) ≤ (n : ℝ) := by
    have h := sum_le_sum (s := s) (fun i _ => (hy i).2)
    simpa [hs] using h
  have hd : 0 ≤ meanShrinkage (Fintype.card U) n := Real.sqrt_nonneg _
  have ht : shrunkenSampleMean n y s ≤ 1 := by
    simp only [shrunkenSampleMean]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hm : 0 ≤ populationMean y :=
    mul_nonneg (by positivity) (sum_nonneg (fun i _ => (hy i).1))
  exact (sub_le_self _ hm).trans ht

omit [DecidableEq U] in
private lemma risk_add (D : SamplingDesign U) {n : ℕ} (hn : 0 < n)
    (hf : ∀ s ∈ D.support, s.card = n)
    (y : U → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (g : ℝ) (hg : surveyMeanRisk D (shrunkenSampleMean n) y + g ≤
      minimaxMeanValue (Fintype.card U) n)
    (T : (U → ℝ) → Finset U → ℝ)
    (ht : ∀ s ∈ D.support, T y s - shrunkenSampleMean n y s ∈ Set.Icc 0 (g / 4)) :
    surveyMeanRisk D T y ≤ minimaxMeanValue (Fintype.card U) n := by
  have hv : 0 ≤ surveyMeanRisk D (shrunkenSampleMean n) y :=
    pmfExpect_nonneg D (fun _ => sq_nonneg _)
  have hg' : g ≤ 1 := by linarith only [hv, hg, mean_cap (U := U) n]
  refine le_trans ?_ hg
  unfold surveyMeanRisk
  rw [← pmfExpect_const D g, ← pmfExpect_add]
  apply support_le
  intro s hs
  let δ := T y s - shrunkenSampleMean n y s
  have hδ : 0 ≤ δ := (ht s hs).1
  have hδ' : δ ≤ g / 4 := (ht s hs).2
  have he := mul_le_mul_of_nonneg_right (estimate_error_le hn s (hf s hs) y hy) hδ
  have hd2 := mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith) hδ
  change (T y s - populationMean y) ^ 2 ≤
    (shrunkenSampleMean n y s - populationMean y) ^ 2 + g
  dsimp [δ] at he hd2 hδ hδ'
  nlinarith only [he, hd2, hδ, hδ']

omit [DecidableEq U] in
private lemma affine_error (n : ℕ) (x : ℝ) (u v y : U → ℝ)
    (h : ∀ i, y i = (1 - x) * u i + x * v i) (s : Finset U) :
    shrunkenSampleMean n y s - populationMean y =
      (1 - x) * (shrunkenSampleMean n u s - populationMean u) +
      x * (shrunkenSampleMean n v s - populationMean v) := by
  have e (t : Finset U) : (∑ i ∈ t, y i) = (1 - x) * ∑ i ∈ t, u i + x * ∑ i ∈ t, v i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => h i
  simp only [shrunkenSampleMean, populationMean, e s, e univ]
  ring

private lemma endpoints (y : U → ℝ) (i : U) (s : Finset U) (hi : i ∉ s)
    (n : ℕ) :
    let u := Function.update y i 0
    let v := Function.update y i 1
    shrunkenSampleMean n v s - populationMean v -
      (shrunkenSampleMean n u s - populationMean u) = -(Fintype.card U : ℝ)⁻¹ := by
  let u := Function.update y i 0
  let v := Function.update y i 1
  have h (t : Finset U) (ht : i ∉ t) : ∑ j ∈ t, v j = ∑ j ∈ t, u j := by
    apply sum_congr rfl
    intro j hj
    have hji : j ≠ i := fun e => ht (e ▸ hj)
    simp [v, u, hji]
  have e : (∑ j, v j) = (∑ j, u j) + 1 := by
    rw [← add_sum_erase univ v (mem_univ i), ← add_sum_erase univ u (mem_univ i),
      h _ (notMem_erase i univ)]
    simp [v, u, add_comm]
  change shrunkenSampleMean n v s - populationMean v -
    (shrunkenSampleMean n u s - populationMean u) = _
  simp only [shrunkenSampleMean, populationMean, e, h s hi]
  ring

omit [Fintype U] in
private lemma endpoint_box (y : U → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (i : U) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ j, Function.update y i x j ∈ Set.Icc (0 : ℝ) 1 := by
  intro j
  by_cases h : j = i
  · subst j
    simpa using hx
  simpa [h] using hy j

omit [DecidableEq U] in
/-- A possible omission of a single coordinate gives a quantitative slack term.
The argument interpolates the two populations obtained by replacing that coordinate. -/
lemma risk_slack_of_omission (D : SamplingDesign U) (n : ℕ)
    (hm : AttainsMeanBound D n (shrunkenSampleMean n))
    (t : Finset U) (i : U) (hi : i ∉ t) (y : U → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    surveyMeanRisk D (shrunkenSampleMean n) y +
        (D t).toReal * (y i * (1 - y i) * ((Fintype.card U : ℝ)⁻¹) ^ 2) ≤
      minimaxMeanValue (Fintype.card U) n := by
  classical
  let u := Function.update y i 0
  let v := Function.update y i 1
  let x := y i
  let V := minimaxMeanValue (Fintype.card U) n
  let L (z : U → ℝ) (s : Finset U) := (shrunkenSampleMean n z s - populationMean z) ^ 2
  let g := x * (1 - x) * ((Fintype.card U : ℝ)⁻¹) ^ 2
  have hx : 0 ≤ x := (hy i).1
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr (hy i).2
  have hu : pmfExpect D (L u) ≤ V := hm.2 u (endpoint_box y hy i 0 (by simp))
  have hv : pmfExpect D (L v) ≤ V := hm.2 v (endpoint_box y hy i 1 (by simp))
  have lin (j) : y j = (1 - x) * u j + x * v j := by
    by_cases he : j = i
    · subst j
      simp [u, v, x]
    simp [u, v, he]
    ring
  have he (s) : (1 - x) * L u s + x * L v s =
      L y s + x * (1 - x) *
        (shrunkenSampleMean n v s - populationMean v -
          (shrunkenSampleMean n u s - populationMean u)) ^ 2 := by
    dsimp only [L]
    rw [affine_error n x u v y lin]
    ring
  have hk : pmfExpect D (fun s => if s = t then g else 0) = (D t).toReal * g := by
    simp [pmfExpect, mul_ite]
  change pmfExpect D (L y) + (D t).toReal * g ≤ V
  rw [← hk, ← pmfExpect_add]
  calc
    _ ≤ pmfExpect D (fun s => (1 - x) * L u s + x * L v s) := by
      apply pmfExpect_mono
      intro s
      rw [he]
      by_cases hs : s = t
      · subst s
        have hΔ : shrunkenSampleMean n v t - populationMean v -
            (shrunkenSampleMean n u t - populationMean u) =
            -(Fintype.card U : ℝ)⁻¹ := endpoints y i t hi n
        simp [g, hΔ]
      · rw [ite_eq_right hs, add_zero]
        exact le_add_of_nonneg_right (by positivity)
    _ = (1 - x) * pmfExpect D (L u) + x * pmfExpect D (L v) := by
      rw [pmfExpect_add, pmfExpect_smul, pmfExpect_smul]
    _ ≤ (1 - x) * V + x * V :=
      add_le_add (mul_le_mul_of_nonneg_left hu hx') (mul_le_mul_of_nonneg_left hv hx)
    _ = V := by ring

/-- The perturbation uses the value at i only if i is sampled. -/
noncomputable def omissionPerturbation (D : SamplingDesign U) (n : ℕ)
    (i : U) (t : Finset U) (r : ℝ) (y : U → ℝ) (s : Finset U) : ℝ :=
  shrunkenSampleMean n y s +
    if i ∈ s then
      r * ((D t).toReal * (y i * (1 - y i) * ((Fintype.card U : ℝ)⁻¹) ^ 2)) / 4
    else 0

/-- Every parameter in the unit interval gives an observable rule attaining
the bound. When i is both seen and missed, the rules are genuinely distinct. -/
lemma attainsMeanBound_omissionPerturbation (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (hf : ∀ s ∈ D.support, s.card = n)
    (hm : AttainsMeanBound D n (shrunkenSampleMean n))
    (i : U) (t : Finset U) (hi : i ∉ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    AttainsMeanBound D n (omissionPerturbation D n i t r) := by
  constructor
  · intro s hs y z he
    simp only [omissionPerturbation, hm.1 s hs y z he]
    by_cases hi' : i ∈ s
    · simp [hi', he i hi']
    simp [hi']
  intro y hy
  let g := (D t).toReal * (y i * (1 - y i) * ((Fintype.card U : ℝ)⁻¹) ^ 2)
  have hg : 0 ≤ g := mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg (hy i).1 (sub_nonneg.mpr (hy i).2)) (sq_nonneg _))
  apply risk_add D hn hf y hy g (risk_slack_of_omission D n hm t i hi y hy)
  intro s _
  change (shrunkenSampleMean n y s + (if i ∈ s then r * g / 4 else 0) -
    shrunkenSampleMean n y s) ∈ Set.Icc 0 (g / 4)
  rw [add_sub_cancel_left]
  by_cases h : i ∈ s
  · rw [ite_eq_left h]
    exact ⟨div_nonneg (mul_nonneg hr.1 hg) (by norm_num),
      div_le_div_of_nonneg_right (mul_le_of_le_one_left hg hr.2) (by norm_num)⟩
  rw [ite_eq_right h]
  exact ⟨le_rfl, by positivity⟩

private lemma optimal_data (D : SamplingDesign U) {n : ℕ}
    (hn : 0 < n) (h : n < Fintype.card U)
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (ha : ∃ T, AttainsMeanBound D n T) :
    (∀ s ∈ D.support, s.card = n) ∧
    (n + 1 = Fintype.card U ∨ MatchesSRSInclusions D n) ∧
    AttainsMeanBound D n (shrunkenSampleMean n) := by
  obtain ⟨hf, hc⟩ := (exists_surveyMeanRisk_le_iff D n hn h hb).1 ha
  refine ⟨hf, hc, usesSampleResponses_shrunkenSampleMean D n, fun y hy => ?_⟩
  rcases hc with eq | match'
  · exact surveyMeanRisk_le_of_one_omission D n hn eq hf y hy
  rw [surveyMeanRisk_eq_srs_of_matches D n h.le match']
  exact surveyMeanRisk_shrunkenSampleMean_le n hn h y hy

omit [DecidableEq U] in
/-- A whole interval of optimal rules, distinguished on one fixed possible
sample at one fixed interior response vector. -/
theorem exists_injective_mean_rules (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (h : n < Fintype.card U)
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (ha : ∃ T, AttainsMeanBound D n T)
    (hd : ∃ s ∈ D.support, ∃ t ∈ D.support, s ≠ t) :
    ∃ s ∈ D.support, ∃ F : Set.Icc (0 : ℝ) 1 → (U → ℝ) → Finset U → ℝ,
      (∀ r, AttainsMeanBound D n (F r)) ∧
        Function.Injective (fun r => F r (fun _ => 1 / 2) s) := by
  classical
  obtain ⟨hf, _, hm⟩ := optimal_data D hn h hb ha
  obtain ⟨s, hs, t, ht, hst⟩ := hd
  have hns : ¬ s ⊆ t := fun hsub => hst
    (eq_of_subset_of_card_le hsub (by rw [hf s hs, hf t ht]))
  obtain ⟨i, his, hit⟩ := not_subset.mp hns
  refine ⟨s, hs, fun r => omissionPerturbation D n i t r.val,
    fun r => attainsMeanBound_omissionPerturbation D n hn hf hm i t hit r.property, ?_⟩
  intro r w hw
  have hmass : 0 < (D t).toReal :=
    ENNReal.toReal_pos ((D.mem_support_iff t).mp ht) (D.apply_ne_top t)
  have hN : 0 < Fintype.card U := hn.trans h
  have hp : 0 < (D t).toReal * ((1 / 2 : ℝ) * (1 - 1 / 2) *
      ((Fintype.card U : ℝ)⁻¹) ^ 2) := by
    have hp' : 0 < (1 : ℝ) - 1 / 2 := by norm_num
    positivity
  simp only [omissionPerturbation, ite_eq_left his, add_right_inj] at hw
  apply Subtype.ext
  exact mul_right_cancel₀ hp.ne' (by linarith only [hw])

omit [DecidableEq U] in
private lemma fixed_omission (D : SamplingDesign U) {n : ℕ}
    (hn : 0 < n) (h : n < Fintype.card U)
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (ha : ∃ T, AttainsMeanBound D n T)
    {s : Finset U} (hs : D.support = {s}) :
    n + 1 = Fintype.card U := by
  classical
  obtain ⟨hf, hc, _⟩ := optimal_data D hn h hb ha
  rcases hc with eq | hm
  · exact eq
  have hc : 0 < sᶜ.card := by
    rw [card_compl, hf s (by simp [hs])]
    omega
  obtain ⟨i, hi⟩ := card_pos.mp hc
  have he := hm.1 i
  rw [inclusionProb, single_expect D hs] at he
  simp only [inclusionIndicator, ite_eq_right (mem_compl.mp hi)] at he
  have hp : (0 : ℝ) < (n : ℝ) / Fintype.card U := by
    have hN : 0 < Fintype.card U := hn.trans h
    positivity
  exact False.elim (hp.ne he)

private lemma midpoint_forced {a x b r : ℝ} (hr : 0 ≤ r)
    (hab : b - a = 2 * r) (ha : (x - a) ^ 2 ≤ r ^ 2)
    (hb : (x - b) ^ 2 ≤ r ^ 2) : x = (a + b) / 2 := by
  have hu : x - a ≤ r := by
    by_contra! h
    nlinarith only [ha, mul_pos (sub_pos.mpr h) (show 0 < x - a + r by linarith)]
  have hl : b - x ≤ r := by
    by_contra! h
    nlinarith only [hb, mul_pos (sub_pos.mpr h) (show 0 < b - x + r by linarith)]
  linarith

omit [DecidableEq U] in
private lemma fixed_response (D : SamplingDesign U) {n : ℕ}
    (hn : 0 < n) (hc : n + 1 = Fintype.card U) {s : Finset U}
    (hs : D.support = {s}) (hn' : s.card = n)
    {T : (U → ℝ) → Finset U → ℝ} (ht : AttainsMeanBound D n T)
    (y : U → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    T y s = shrunkenSampleMean n y s := by
  classical
  have hc' : sᶜ.card = 1 := by rw [card_compl, hn']; omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hc'
  have hi' : i ∉ s := mem_compl.mp (by rw [hi]; simp)
  have hd : meanShrinkage (Fintype.card U) n = 1 := by
    have hn₀ : (n : ℝ) ≠ 0 := by positivity
    rw [← hc, meanShrinkage]
    push_cast
    rw [show (n : ℝ) * ((n + 1 : ℝ) - n) / (n + 1 - 1 : ℝ) = 1 by
      rw [add_sub_cancel_left, add_sub_cancel_right, mul_one, div_self hn₀], Real.sqrt_one]
  have N : (Fintype.card U : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hc.symm
  let r := (1 / 2 : ℝ) / (n + 1 : ℝ)
  have hv : minimaxMeanValue (Fintype.card U) n = r ^ 2 := by
    unfold minimaxMeanValue r
    rw [hd]
    field_simp
    ring
  let S := ∑ j ∈ s, y j
  have bound (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      (T y s - (S + a) / (n + 1 : ℝ)) ^ 2 ≤ r ^ 2 := by
    let z := Function.update y i a
    have he (j) (hj : j ∈ s) : z j = y j := by
      have hne : j ≠ i := fun eq => hi' (eq ▸ hj)
      simp [z, hne]
    have htz := ht.1 s (by simp [hs]) z y he
    have hp : populationMean z = (S + a) / (n + 1 : ℝ) := by
      have hsum := sum_add_sum_compl s z
      rw [hi, sum_singleton, show ∑ j ∈ s, z j = S from sum_congr rfl he] at hsum
      rw [populationMean, ← hsum, N]
      simp [S, z, div_eq_mul_inv, mul_comm]
    have hb := ht.2 z (endpoint_box y hy i a ha)
    rw [surveyMeanRisk, single_expect D hs, htz, hp, hv] at hb
    exact hb
  have he := midpoint_forced (r := r) (x := T y s) (by unfold r; positivity)
    (show (S + 1) / (n + 1 : ℝ) - (S + 0) / (n + 1 : ℝ) = 2 * r by unfold r; ring)
    (bound 0 (by simp)) (bound 1 (by simp))
  rw [he]
  simp only [shrunkenSampleMean, hd, S]
  ring

omit [DecidableEq U] in
/-- Among designs attaining the joint bound, uniqueness on every possible
sample and every response in the box is equivalent to omitting a fixed unit. -/
theorem uniqueOptimalMean_iff (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (h : n < Fintype.card U)
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (ha : ∃ T, AttainsMeanBound D n T) :
    UniqueOptimalMean D n ↔
      n + 1 = Fintype.card U ∧ ∃ s, D.support = {s} := by
  classical
  constructor
  · intro hu
    have hsing : ∃ s, D.support = {s} := by
      obtain ⟨s, hs⟩ := D.support_nonempty
      refine ⟨s, Set.ext fun t => ?_⟩
      rw [Set.mem_singleton_iff]
      refine ⟨fun ht => ?_, fun he => he.symm ▸ hs⟩
      by_contra hts
      obtain ⟨a, ha', F, hf, hF⟩ :=
        exists_injective_mean_rules D n hn h hb ha ⟨t, ht, s, hs, hts⟩
      let r : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
      let w : Set.Icc (0 : ℝ) 1 := ⟨1, by simp⟩
      have same (p) := hu (F p) (hf p) a ha' (fun _ => 1 / 2) (by intro; constructor <;> norm_num)
      have e : r = w := hF ((same r).trans (same w).symm)
      exact zero_ne_one (α := ℝ) (congrArg Subtype.val e)
    exact ⟨fixed_omission D hn h hb ha hsing.choose_spec, hsing⟩
  · rintro ⟨hc, s, hs⟩ T ht t ht' y hy
    have hf := (optimal_data D hn h hb ha).1 t ht'
    rw [hs, Set.mem_singleton_iff] at ht'
    subst t
    exact fixed_response D hn hc hs hf ht y hy

/-- Exact slack coefficients for the shrinkage rule on the entire cube.
The algebraic identity can also be required outside the cube. -/
def MeanSlack (D : SamplingDesign U) (n : ℕ) (w : U → ℝ) : Prop :=
  ∀ y : U → ℝ, surveyMeanRisk D (shrunkenSampleMean n) y +
    ∑ i, w i * (y i * (1 - y i)) = minimaxMeanValue (Fintype.card U) n

/-- With SRS inclusions the common coefficient is λ/N, where λ = 4V. -/
theorem meanSlack_of_matches (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (h : n < Fintype.card U) (hm : MatchesSRSInclusions D n) :
    MeanSlack D n (fun _ => 4 * minimaxMeanValue (Fintype.card U) n / Fintype.card U) := by
  intro y
  have hN : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast (lt_trans hn h).ne'
  have hsum : (∑ i, (y i - 1 / 2) ^ 2) + (∑ i, y i * (1 - y i)) =
      (Fintype.card U : ℝ) / 4 := by
    rw [← sum_add_distrib]
    have aux (i : U) (_ : i ∈ (univ : Finset U)) :
        (y i - 1 / 2) ^ 2 + y i * (1 - y i) = 1 / 4 := by ring
    rw [sum_congr rfl aux, sum_const, nsmul_eq_mul, card_univ]
    ring
  rw [surveyMeanRisk_eq_srs_of_matches D n h.le hm, surveyMeanRisk_shrunkenSampleMean_srs n hn h,
    ← mul_sum]
  have hd : 0 < n + meanShrinkage (Fintype.card U) n := by
    have h' : 0 ≤ meanShrinkage (Fintype.card U) n := Real.sqrt_nonneg _
    positivity
  unfold minimaxMeanValue populationMean
  rw [show (∑ i, (y i - 1 / 2) ^ 2) = _ from eq_sub_of_add_eq hsum]
  field_simp
  ring

/-- When there is a single omission, the coefficients are the individual
omission probabilities divided by the square of the population size. -/
theorem meanSlack_of_one_omission (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (hc : n + 1 = Fintype.card U)
    (hf : ∀ s ∈ D.support, s.card = n) :
    MeanSlack D n (fun i => (1 - inclusionProb D i) / (Fintype.card U : ℝ) ^ 2) := by
  intro y
  have hd : meanShrinkage (Fintype.card U) n = 1 := by
    have hn₀ : (n : ℝ) ≠ 0 := by positivity
    rw [← hc, meanShrinkage]
    push_cast
    rw [show (n : ℝ) * ((n + 1 : ℝ) - n) / (n + 1 - 1 : ℝ) = 1 by
      rw [add_sub_cancel_left, add_sub_cancel_right, mul_one, div_self hn₀], Real.sqrt_one]
  have hN : (Fintype.card U : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hc.symm
  let v (i : U) := (y i * (1 - y i)) / (Fintype.card U : ℝ) ^ 2
  let F (i : U) (s : Finset U) := v i * (1 - inclusionIndicator i s)
  have hweight (i : U) (_ : i ∈ (univ : Finset U)) :
      (1 - inclusionProb D i) / (Fintype.card U : ℝ) ^ 2 * (y i * (1 - y i)) =
      pmfExpect D (F i) := by
    unfold F
    rw [pmfExpect_smul, pmfExpect_sub, pmfExpect_const]
    unfold inclusionProb v
    ring
  rw [sum_congr rfl hweight, ← pmfExpect_sum, surveyMeanRisk, ← pmfExpect_add]
  refine Eq.trans ?_ (pmfExpect_const D (minimaxMeanValue (Fintype.card U) n))
  apply pmfExpect_congr_on_support
  intro s hs
  have hc' : sᶜ.card = 1 := by rw [card_compl, hf s hs]; omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hc'
  have hi' : i ∉ s := mem_compl.mp (by rw [hi]; simp)
  have hsum : ∑ j, F j s = v i := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [F, inclusionIndicator, hi']
    intro j _ hji
    have hj : j ∈ s := by
      by_contra h
      exact hji (mem_singleton.mp (hi ▸ (mem_compl.mpr h)))
    simp [F, inclusionIndicator, hj]
  have ht := sum_add_sum_compl s y
  rw [hi, sum_singleton] at ht
  rw [hsum]
  simp only [shrunkenSampleMean, populationMean, minimaxMeanValue, hd, v, hN, ← ht]
  field_simp
  ring

/-- A box of perturbations using only the sampled coordinates. -/
noncomputable def slackAdjustedMean (n : ℕ) (w r : U → ℝ) (y : U → ℝ) (s : Finset U) : ℝ :=
  shrunkenSampleMean n y s + (∑ i ∈ s, r i * (w i * (y i * (1 - y i)))) / 4

omit [DecidableEq U] in
/-- Each visible coordinate can use an independently chosen fraction of
its slack. For a common fraction of one and SRS this is the sum correction
λ/(4N) times the observed sum of yᵢ(1−yᵢ). -/
theorem attainsMeanBound_slackAdjustedMean (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (hf : ∀ s ∈ D.support, s.card = n)
    (w : U → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : MeanSlack D n w)
    (r : U → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) :
    AttainsMeanBound D n (slackAdjustedMean n w r) := by
  constructor
  · intro s hs y z he
    unfold slackAdjustedMean
    rw [usesSampleResponses_shrunkenSampleMean D n s hs y z he,
      sum_congr rfl (fun i hi => by rw [he i hi])]
  intro y hy
  let f (i : U) := w i * (y i * (1 - y i))
  have pos (i : U) : 0 ≤ f i := mul_nonneg (hw i)
    (mul_nonneg (hy i).1 (sub_nonneg.mpr (hy i).2))
  apply risk_add D hn hf y hy (∑ i, f i) (ha y).le
  intro s _
  unfold slackAdjustedMean
  rw [add_sub_cancel_left]
  constructor
  · exact div_nonneg (sum_nonneg (fun i _ => mul_nonneg (hr i).1 (pos i))) (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => pos i))
  exact sum_le_sum fun i _ => mul_le_of_le_one_left (pos i) (hr i).2

omit [DecidableEq U] in
/-- The perturbation leaves every binary observation unchanged. -/
lemma slackAdjustedMean_binary (n : ℕ) (w r : U → ℝ) (y : U → ℝ)
    (s : Finset U) (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    slackAdjustedMean n w r y s = shrunkenSampleMean n y s := by
  have hz (i : U) (hi : i ∈ s) : r i * (w i * (y i * (1 - y i))) = 0 := by
    rcases hy i hi with h | h <;> simp [h]
  rw [slackAdjustedMean, sum_eq_zero hz, zero_div, add_zero]

/-! ## Exactly which observations force the report? -/

omit [DecidableEq U] in
private lemma pullback_bound (D : SamplingDesign U) (n : ℕ)
    (F : (U → ℝ) → U → ℝ)
    (hF : ∀ s ∈ D.support, ∀ y z, (∀ i ∈ s, y i = z i) →
      (∀ i ∈ s, F y i = F z i) ∧
        populationMean y - populationMean (F y) = populationMean z - populationMean (F z))
    (box : ∀ y : U → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i, F y i ∈ Set.Icc (0 : ℝ) 1)
    {T : (U → ℝ) → Finset U → ℝ} (ht : AttainsMeanBound D n T) :
    AttainsMeanBound D n (fun y s => T (F y) s - populationMean (F y) +
      populationMean y) := by
  constructor
  · intro s hs y z hy
    obtain ⟨h, e⟩ := hF s hs y z hy
    dsimp only
    rw [ht.1 s hs (F y) (F z) h]
    linarith only [e]
  intro y hy
  simpa only [surveyMeanRisk, add_sub_cancel_right] using ht.2 (F y) (box y hy)

omit [DecidableEq U] in
private lemma agrees_after_freeze (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (h : n < Fintype.card U)
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    {T R : (U → ℝ) → Finset U → ℝ} (ht : AttainsMeanBound D n T)
    (hr : AttainsMeanBound D n R) {s : Finset U} (hs : s ∈ D.support)
    (y : U → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i ∈ s, ∀ t ∈ D.support, i ∉ t → y i = 0 ∨ y i = 1) :
    T y s = R y s := by
  classical
  let C (i : U) : Prop := ∀ t ∈ D.support, i ∈ t
  let F (z : U → ℝ) (i : U) := if C i then y i else z i
  have box (z : U → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (i : U) :
      F z i ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hi : C i
    · simpa only [F, ite_eq_left hi] using hy i
    simpa only [F, ite_eq_right hi] using hz i
  have e (t : Finset U) (hm : t ∈ D.support) (a b : U → ℝ)
      (eq : ∀ i ∈ t, a i = b i) :
      (∀ i ∈ t, F a i = F b i) ∧
        populationMean a - populationMean (F a) = populationMean b - populationMean (F b) := by
    refine ⟨fun i hi => by simp only [F, eq i hi], ?_⟩
    have diff : ∑ i, (a i - F a i) = ∑ i, (b i - F b i) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : C i
      · simp only [F, ite_eq_left hi, eq i (hi t hm)]
      simp only [F, ite_eq_right hi, sub_self]
    simp only [populationMean, ← mul_sub, ← sum_sub_distrib, diff]
  let x := univ.filter (fun i => y i = 1)
  have same (i : U) (hi : i ∈ s) : F (binaryPopulation x) i = y i := by
    by_cases hc : C i
    · simp only [F, ite_eq_left hc]
    simp only [F, ite_eq_right hc]
    unfold C at hc
    obtain ⟨t, no⟩ := not_forall.mp hc
    obtain ⟨hm, hit⟩ := not_imp.mp no
    rcases he i hi t hm hit with a | a <;>
      simp [x, binaryPopulation, inclusionIndicator, a]
  have hit (P : (U → ℝ) → Finset U → ℝ) (hp : AttainsMeanBound D n P) :
      P y s - populationMean (F (binaryPopulation x)) + populationMean (binaryPopulation x) =
        shrunkenSampleMean n (binaryPopulation x) s := by
    have hq := pullback_bound D n F e box hp
    have mem (w : Finset U) (i : U) : binaryPopulation w i ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hi : i ∈ w <;> simp [binaryPopulation, inclusionIndicator, hi]
    rw [← hp.1 s hs (F (binaryPopulation x)) y same]
    exact (binary_surveyMeanRisk_equality D n hn h hb _ hq.1
      (fun w => hq.2 _ (mem w))).2.1 s hs x
  linarith only [hit T ht, hit R hr]

omit [DecidableEq U] in
/-- At a specified response on a possible sample, shrinkage is forced exactly
when every observed unit that can also be missed has a binary response. Units
that are always measured impose no endpoint restriction. -/
theorem forced_shrunkenSampleMean_iff (D : SamplingDesign U) (n : ℕ)
    (hn : 0 < n) (h : n < Fintype.card U)
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (ha : ∃ T, AttainsMeanBound D n T) {s : Finset U} (hs : s ∈ D.support)
    (y : U → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ T, AttainsMeanBound D n T → T y s = shrunkenSampleMean n y s) ↔
      ∀ i ∈ s, ∀ t ∈ D.support, i ∉ t → y i = 0 ∨ y i = 1 := by
  classical
  obtain ⟨hf, _, hm⟩ := optimal_data D hn h hb ha
  constructor
  · intro he i his t ht hit
    by_contra! hi
    have hx := lt_of_le_of_ne (hy i).1 (Ne.symm hi.1)
    have hz := sub_pos.mpr (lt_of_le_of_ne (hy i).2 hi.2)
    have hmass := ENNReal.toReal_pos ((D.mem_support_iff t).mp ht) (D.apply_ne_top t)
    have hN : 0 < Fintype.card U := hn.trans h
    have pos : 0 < (D t).toReal * (y i * (1 - y i) * ((Fintype.card U : ℝ)⁻¹) ^ 2) := by
      positivity
    have bad := he _ (attainsMeanBound_omissionPerturbation D n hn hf hm i t hit
      (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp))
    simp only [omissionPerturbation, ite_eq_left his, one_mul] at bad
    linarith only [bad, pos]
  intro he T ht
  exact agrees_after_freeze D n hn h hb ht hm hs y hy he

end StatLean.ExperimentalDesign
