import StatLean.ExperimentalDesign.SurveySampling.ObservationTransfer

/-!
# The cost of a small probability of seeing a decisive panel

We derive a cap, a second-moment requirement and an equality condition
for reports in the four-arm problem. The comparison uses each design's
own Horvitz--Thompson variance as the target. In particular it retains the
observable part of the bias when comparing two designs. For background on
variance under a bias constraint see Derumigny and Schmidt-Hieber
(arXiv:2006.00278v4, Section 2). Here only the extra samples are charged.
-/

/-!
## The cost of information from rare four-person panels

The common design has the same absent pairs but no decisive panels.
Every extra observation allows at least one decisive product. No lower
bound on the individual extra probabilities is imposed. The cap concerns
the absolute value of the full report on extra samples.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

/-- Every response in the unit box is considered. -/
def Within (P : SamplingDesign Site) (T : (Site → ℝ) → Finset Site → ℝ) (a b : ℝ) : Prop :=
  ∀ y : Site → ℝ, (∀ i, |y i| ≤ 1) → htVarianceBias P T y ∈ Set.Icc a b

/-- Absolute cap on every additional observation having positive probability. -/
def Capped (P Q : SamplingDesign Site) (T : (Site → ℝ) → Finset Site → ℝ) (M : ℝ) : Prop :=
  ∀ y : Site → ℝ, (∀ i, |y i| ≤ 1) → ∀ s ∈ P.support, s ∉ Q.support → |T y s| ≤ M

/-- Widths under a bound on rare reports, with free translation of the interval. -/
def cappedWidths (P Q : SamplingDesign Site) (M : ℝ) : Set ℝ :=
  {z | ∃ T a b, IsSampleObservable P T ∧ Within P T a b ∧ Capped P Q T M ∧ z = b - a}

/-- A common set of observations and an enlarged family on the four-arm tree. -/
structure Extension (P Q : SamplingDesign Site) : Prop where
  /-- The enlarged design has precisely the stated absent pairs. -/
  full : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j
  /-- The same absent pairs hold on the common design alone. -/
  base : ∀ i j, pairInclusionProb Q i j = 0 ↔ blocked i j
  /-- No decisive panel can be seen on the common support. -/
  ordinary : ¬HasDecisivePanel Q
  /-- All originally possible samples are still possible. -/
  kept : Q.support ⊆ P.support
  /-- Every added sample contains a decisive panel. -/
  added : ∀ s ∈ P.support, s ∉ Q.support → ∃ l ∈ decisive, l.toFinset ⊆ s

variable {P Q : SamplingDesign Site} {T : (Site → ℝ) → Finset Site → ℝ} {a b M : ℝ}

private lemma on_support {g h : Finset Site → ℝ} (P : SamplingDesign Site)
    (e : ∀ s ∈ P.support, g s ≤ h s) : pmfExpect P g ≤ pmfExpect P h := by
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ P.support
  · exact mul_le_mul_of_nonneg_left (e s hs) ENNReal.toReal_nonneg
  rw [(P.apply_eq_zero_iff s).mpr hs, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- The extra probability is nonnegative, including when no panel was added. -/
lemma frequency_nonneg (P Q : SamplingDesign Site) : 0 ≤ frequency P Q := by
  exact pmfExpect_nonneg P fun _ => by unfold extra; split <;> norm_num

/-- A bound on the whole contribution follows from the samplewise cap. -/
lemma extra_bound {g : Finset Site → ℝ}
    (h : ∀ s ∈ P.support, s ∉ Q.support → |g s| ≤ M) :
    |extraMean P Q g| ≤ frequency P Q * M := by
  have he (s) (hs : s ∈ P.support) :
      -M * extra Q s ≤ extra Q s * g s ∧ extra Q s * g s ≤ M * extra Q s := by
    by_cases hx : s ∈ Q.support
    · simp [extra, hx]
    simpa [extra, hx] using abs_le.mp (h s hs hx)
  have hl := on_support (g := fun s => -M * extra Q s)
    (h := fun s => extra Q s * g s) P (fun s hs => (he s hs).1)
  have hu := on_support (g := fun s => extra Q s * g s)
    (h := fun s => M * extra Q s) P (fun s hs => (he s hs).2)
  rw [pmfExpect_smul P (-M)] at hl
  rw [pmfExpect_smul P M] at hu
  unfold extraMean frequency
  rw [abs_le]
  constructor <;> linarith only [hl, hu]

private lemma Extension.same (h : Extension P Q) (i j : Site)
    (e : pairInclusionProb Q i j = 0) : pairInclusionProb P i j = 0 :=
  (h.full i j).mpr ((h.base i j).mp e)

/-- Dropping the extra panels costs at most twice their maximal mean contribution
in width. This lower bound works even with cancellations across rare reports. -/
theorem extra_width_lower (h : Extension P Q) (ht : IsSampleObservable P T)
    (hb : Within P T a b) (hm : ∀ y : Site → ℝ, (∀ i, |y i| ≤ 1) →
      |extraMean P Q (T y)| ≤ M) : max 22 (24 - 2 * M) ≤ b - a := by
  obtain ⟨R, hR, he⟩ := remove_extra (star_positive h.full) (star_positive h.base) h.same ht
  have hf : Fits Q (a - M) (b + M) := by
    refine ⟨R, hR, fun y hy => ?_⟩
    rw [he]
    have hi := hb y hy
    have hh := abs_le.mp (hm y hy)
    exact ⟨by linarith only [hi.1, hh.2], by linarith only [hi.2, hh.1]⟩
  have h₀ := star_lower h.base false (by simp [h.ordinary]) hf
  norm_num at h₀
  have hg : Fits P a b := ⟨T, ht, hb⟩
  refine max_le ?_ (by linarith only [h₀])
  by_cases hp : HasDecisivePanel P
  · exact star_lower h.full true (by simp [hp]) hg
  have h₁ := star_lower h.full false (by simp [hp]) hg
  norm_num at h₁
  linarith only [h₁]

private lemma mono_bound (l : List Site) (y : Site → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    |monomial l y| ≤ 1 := by
  unfold monomial
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hy i)).trans ih

private lemma Extension.selection (h : Extension P Q) :
    ∃ F : Finset Site → List Site, ∀ s ∈ P.support, s ∉ Q.support →
      F s ∈ decisive ∧ (F s).toFinset ⊆ s := by
  have aux (s : Finset Site) : ∃ l : List Site, s ∈ P.support → s ∉ Q.support →
      l ∈ decisive ∧ l.toFinset ⊆ s := by
    by_cases he : s ∈ P.support ∧ s ∉ Q.support
    · obtain ⟨l, hl, hs⟩ := h.added s he.1 he.2
      exact ⟨l, fun _ _ => ⟨hl, hs⟩⟩
    exact ⟨[], fun hp hq => (he ⟨hp, hq⟩).elim⟩
  choose F hF using aux
  exact ⟨F, hF⟩

private lemma blend {C R m p : ℝ} (hc : |C| ≤ 12) (hr : |C * p + R| ≤ p * 11)
    (hm : 0 ≤ m) (hp : p * m ≤ 1) : |C + m * R| ≤ 12 - p * m := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  have hd := sub_nonneg.mpr hp
  rw [abs_le]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hc₁ hd, mul_le_mul_of_nonneg_left hr₁ hm],
    by linarith only [mul_le_mul_of_nonneg_left hc₂ hd, mul_le_mul_of_nonneg_left hr₂ hm]⟩

/-- A single monomial on each added panel interpolates through the full
range of widths. All other terms can be carried by the ordinary samples. -/
lemma extra_report (h : Extension P Q) (hm : 0 ≤ M) (hp : frequency P Q * M ≤ 1) :
    ∃ T, IsSampleObservable P T ∧
      Within P T (-(12 - frequency P Q * M)) (12 - frequency P Q * M) ∧
      Capped P Q T M := by
  obtain ⟨R, hR, he, hz⟩ := add_extra (star_positive h.full) (star_positive h.base)
    h.same h.kept (available_basic h.base)
  obtain ⟨F, hF⟩ := h.selection
  let V (y : Site → ℝ) (s : Finset Site) := monomial (F s) y
  let T (y : Site → ℝ) (s : Finset Site) := R y s + M * (extra Q s * V y s)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro s hs y z hle
    unfold T
    rw [hR s hs y z hle]
    by_cases hq : s ∈ Q.support
    · simp [extra, hq]
    have hv : V y s = V z s :=
      congrArg List.prod (List.map_eq_map_iff.mpr
        fun i hi => hle i ((hF s hs hq).2 (List.mem_toFinset.mpr hi)))
    rw [hv]
  · intro y hy
    let C := score y + basic y
    have h₁ : htVarianceBias P T y = C + M * extraMean P Q (V y) := by
      have e := he y
      rw [star_score h.base] at e
      change htVarianceBias P R y = C at e
      rw [← e, htVarianceBias, htVarianceBias]
      unfold T extraMean
      rw [pmfExpect_add, pmfExpect_smul P M]
      ring
    have h₂ : |C * frequency P Q + extraMean P Q (V y)| ≤ frequency P Q * 11 := by
      have hv : |extraMean P Q (fun s => C + V y s)| ≤ frequency P Q * 11 :=
        extra_bound (fun s hs hq => by
          simpa only [C, V, add_assoc] using augmented y hy _ (hF s hs hq).1)
      have hd (s : Finset Site) : extra Q s * (C + V y s) =
          C * extra Q s + extra Q s * V y s := by ring
      simp only [extraMean, hd, pmfExpect_add, pmfExpect_smul P C] at hv
      exact hv
    rw [h₁]
    exact abs_le.mp (blend (unaugmented y hy) h₂ hm hp)
  intro y hy s _ hq
  simp only [T, hz s hq y, extra, ite_eq_right hq, one_mul, zero_add, abs_mul,
    abs_of_nonneg hm]
  exact mul_le_of_le_one_right hm (mono_bound (F s) y hy)

private lemma choose_level {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    ∃ r, 0 ≤ r ∧ r ≤ m ∧ p * r ≤ 1 ∧ 24 - 2 * (p * r) = max 22 (24 - 2 * (p * m)) := by
  by_cases he : p * m ≤ 1
  · exact ⟨m, hm, le_rfl, he, (max_eq_right (by linarith)).symm⟩
  have h : 0 < p := lt_of_le_of_ne hp (fun e => he (by rw [← e]; simp))
  have ht : p * (1 / p) = 1 := mul_div_cancel₀ _ h.ne'
  refine ⟨1 / p, by positivity, (div_le_iff₀ h).mpr (by linarith), ht.le, ?_⟩
  rw [max_eq_left (by linarith), ht]
  norm_num

/-- Exact width under the rare-panel cap. Only the total additional mass
enters. The result includes mass zero, an arbitrarily small positive mass
and any distribution of that mass across the qualifying panels. -/
theorem capped_minimum (h : Extension P Q) (hm : 0 ≤ M) :
    IsLeast (cappedWidths P Q M) (max 22 (24 - 2 * (frequency P Q * M))) := by
  constructor
  · obtain ⟨r, hr, he, hp, hx⟩ := choose_level (frequency_nonneg P Q) hm
    obtain ⟨T, ht, hb, hc⟩ := extra_report h hr hp
    refine ⟨T, _, _, ht, hb, fun y hy s hs hq => (hc y hy s hs hq).trans he, ?_⟩
    rw [← hx]
    ring
  rintro _ ⟨T, a, b, ht, hb, hc, rfl⟩
  exact extra_width_lower h ht hb (fun y hy => extra_bound (hc y hy))

end

end StatLean.ExperimentalDesign.ObservationWidth

/-!
## Exact quadratic cost of reducing variance-bias width

Only the squared reports on the additional samples are charged. This
criterion is distinct from a bound on the variance of the full report.
The cost grows inversely with the probability of seeing such samples.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

/-- Second moment of the reports on the extra panels, weighted by their
unconditional probabilities. -/
def extraPower (P Q : SamplingDesign Site) (g : Finset Site → ℝ) : ℝ :=
  extraMean P Q (fun s => g s ^ 2)

/-- Budgets allowing a width reduction of at least twice d. -/
def powerBudgets (P Q : SamplingDesign Site) (d : ℝ) : Set ℝ :=
  {B | ∃ T a b, IsSampleObservable P T ∧ Within P T a b ∧ b - a ≤ 24 - 2 * d ∧
    ∀ y : Site → ℝ, (∀ i, |y i| ≤ 1) → extraPower P Q (T y) ≤ B}

variable {P Q : SamplingDesign Site} {d : ℝ}

private lemma power_nonneg (P Q : SamplingDesign Site) (g : Finset Site → ℝ) :
    0 ≤ extraPower P Q g := by
  unfold extraPower extraMean
  apply pmfExpect_nonneg
  intro s
  exact mul_nonneg (by unfold extra; split <;> norm_num) (sq_nonneg _)

/-- The first-moment limit follows from a weighted Cauchy inequality. -/
lemma extra_square (hp : 0 < frequency P Q) (g : Finset Site → ℝ) :
    extraMean P Q g ^ 2 ≤ frequency P Q * extraPower P Q g := by
  let p := frequency P Q
  let m := extraMean P Q g
  have h := power_nonneg P Q (fun s => p * g s - m)
  have he (s : Finset Site) : extra Q s * (p * g s - m) ^ 2 =
      p ^ 2 * (extra Q s * g s ^ 2) - 2 * p * m * (extra Q s * g s) + m ^ 2 * extra Q s := by
    ring
  unfold extraPower extraMean at h
  simp only [he, pmfExpect_add, pmfExpect_sub, pmfExpect_smul] at h
  change 0 ≤ p ^ 2 * extraPower P Q g - 2 * p * m * m + m ^ 2 * p at h
  apply (mul_le_mul_iff_right₀ hp).mp
  change p * m ^ 2 ≤ p * (p * extraPower P Q g)
  linarith only [h]

private lemma needed (h : Extension P Q) (hp : 0 < frequency P Q) (hd : 0 ≤ d)
    {B : ℝ} (hb : B ∈ powerBudgets P Q d) : d ^ 2 / frequency P Q ≤ B := by
  obtain ⟨T, a, b, ht, hw, hv, he⟩ := hb
  have hn : 0 ≤ B := (power_nonneg P Q (T 0)).trans (he 0 (by simp))
  have hu (y : Site → ℝ) (hy : ∀ i, |y i| ≤ 1) :
      |extraMean P Q (T y)| ≤ Real.sqrt (frequency P Q * B) := by
    exact Real.abs_le_sqrt ((extra_square hp _).trans (mul_le_mul_of_nonneg_left (he y hy) hp.le))
  have hl := (max_le_iff.mp (extra_width_lower h ht hw hu)).2
  have hg : d ≤ Real.sqrt (frequency P Q * B) := by linarith only [hv, hl]
  rw [div_le_iff₀ hp, mul_comm B]
  exact (Real.le_sqrt hd (mul_nonneg hp.le hn)).mp hg

/-- The least weighted second moment is exactly d squared over the mass
of the extra observations. The lower bound holds for arbitrary reports. -/
theorem power_minimum (h : Extension P Q) (hp : 0 < frequency P Q)
    (hd : 0 ≤ d) (hu : d ≤ 1) :
    IsLeast (powerBudgets P Q d) (d ^ 2 / frequency P Q) := by
  refine ⟨?_, fun _ hb => needed h hp hd hb⟩
  let m := d / frequency P Q
  have hm : 0 ≤ m := div_nonneg hd hp.le
  have hx : frequency P Q * m = d := mul_div_cancel₀ _ hp.ne'
  obtain ⟨T, ht, hw, hb⟩ := extra_report h hm (hx.trans_le hu)
  refine ⟨T, _, _, ht, hw, by rw [hx]; linarith, ?_⟩
  intro y hy
  have he : |extraPower P Q (T y)| ≤ frequency P Q * m ^ 2 := by
    apply extra_bound
    intro s hs hs'
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr (by rw [abs_of_nonneg hm]; exact hb y hy s hs hs'))
  refine ((le_abs_self _).trans he).trans_eq ?_
  unfold m
  field_simp

end

end StatLean.ExperimentalDesign.ObservationWidth

/-!
## Equality and stability at the smallest rare-panel cost

A bound on squared reports at all populations forces pointwise control
of each individual extra report at every possible endpoint record.
The observed four entries must be signs. The other five entries can
be arbitrary since the statistic only depends on the sampled entries.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

variable {P Q : SamplingDesign Site} {T : (Site → ℝ) → Finset Site → ℝ} {a b d B : ℝ}

private lemma linear_cap (hp : 0 < frequency P Q) {g : Finset Site → ℝ}
    (hb : extraPower P Q g ≤ B) (d : ℝ) :
    |2 * d * extraMean P Q g| ≤ frequency P Q * B + d ^ 2 := by
  have h := (extra_square hp g).trans (mul_le_mul_of_nonneg_left hb hp.le)
  rw [abs_le]
  constructor
  · linarith only [h, sq_nonneg (extraMean P Q g + d)]
  · linarith only [h, sq_nonneg (extraMean P Q g - d)]

private lemma square_control {g : Finset Site → ℝ} {s : Finset Site}
    (hq : s ∉ Q.support) (u : ℝ) :
    (P s).toReal * (g s - u) ^ 2 ≤
      extraPower P Q g - 2 * u * extraMean P Q g + u ^ 2 * frequency P Q := by
  have hn (v : Finset Site) (_ : v ∈ univ) :
      0 ≤ (P v).toReal * (extra Q v * (g v - u) ^ 2) :=
    mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (by unfold extra; split <;> norm_num) (sq_nonneg _))
  have h : (P s).toReal * (g s - u) ^ 2 ≤
      pmfExpect P (fun v => extra Q v * (g v - u) ^ 2) := by
    have hs := single_le_sum hn (mem_univ s)
    rw [show extra Q s = 1 by simp [extra, hq], one_mul] at hs
    exact hs
  have he (v) : extra Q v * (g v - u) ^ 2 =
      extra Q v * g v ^ 2 - 2 * u * (extra Q v * g v) + u ^ 2 * extra Q v := by
    ring
  simp only [he, pmfExpect_add, pmfExpect_sub, pmfExpect_smul] at h
  exact h

private lemma residual_bound (hp : 0 < frequency P Q) {g : Finset Site → ℝ}
    (hb : extraPower P Q g ≤ B) {s : Finset Site} (hq : s ∉ Q.support)
    {u : ℝ} (hu : u ^ 2 = 1)
    (hm : 16 * (2 * d * d) - 15 * (frequency P Q * B + d ^ 2) ≤
      2 * d * u * extraMean P Q g) :
    (P s).toReal * (frequency P Q * g s - d * u) ^ 2 ≤
      16 * frequency P Q * (frequency P Q * B - d ^ 2) := by
  let p := frequency P Q
  have h := square_control (P := P) (g := fun w => p * g w) hq (d * u)
  have hv (v) : extra Q v * (p * g v) ^ 2 = p ^ 2 * (extra Q v * g v ^ 2) := by ring
  have hw (v) : extra Q v * (p * g v) = p * (extra Q v * g v) := by ring
  have hdu : (d * u) ^ 2 = d ^ 2 := by rw [mul_pow, hu, mul_one]
  simp only [extraPower, extraMean, hv, hw, pmfExpect_smul, hdu] at h
  change (P s).toReal * (p * g s - d * u) ^ 2 ≤
    p ^ 2 * extraPower P Q g - 2 * (d * u) * (p * extraMean P Q g) + d ^ 2 * p at h
  refine h.trans ?_
  dsimp only [p]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (frequency P Q)),
    mul_le_mul_of_nonneg_left hm hp.le]

/-- A uniform second-moment budget controls the deviation of every
individual rare report on every observed endpoint record. -/
theorem endpoint_stability (h : Extension P Q) (hp : 0 < frequency P Q)
    (hd : 0 ≤ d) (ht : IsSampleObservable P T)
    (hw : Within P T a b) (hv : b - a ≤ 24 - 2 * d)
    (hb : ∀ y, (∀ i, |y i| ≤ 1) → extraPower P Q (T y) ≤ B)
    {s : Finset Site} (hs : s ∈ P.support) (hq : s ∉ Q.support)
    {l : List Site} (hl : l ∈ decisive) (he : l.toFinset ⊆ s)
    (y : Site → ℝ) (hy : ∀ i ∈ s, y i = 1 ∨ y i = -1) :
    (P s).toReal * (frequency P Q * T y s - d * monomial l y) ^ 2 ≤
      16 * frequency P Q * (frequency P Q * B - d ^ 2) := by
  have hh (i j) (e : pairInclusionProb Q i j = 0) : pairInclusionProb P i j = 0 :=
    (h.full i j).mpr ((h.base i j).mp e)
  obtain ⟨R, hR, hr⟩ := remove_extra (star_positive h.full) (star_positive h.base) hh ht
  let F := fun y => extraMean P Q (T y)
  have hf (y : Site → ℝ) (hbox : ∀ i, |y i| ≤ 1) :
      htVarianceBias Q R y + F y ∈ Set.Icc a b := by
    rw [hr, show F y = extraMean P Q (T y) by rfl, sub_add_cancel]
    exact hw y hbox
  have hj : 0 ≤ 2 * d := by positivity
  obtain ⟨z, hz, hjoint, hu, hm⟩ :=
    panel_pressure h.base h.ordinary hv hj hR F hf
      (fun v hbox => linear_cap hp (hb v hbox) d) hl y (fun i hi => hy i (he hi))
  have hc := decisive_exact h.full hs hl he
  have hval : T z s = T y s := ht s hs z y (by rw [hc]; exact hjoint)
  rw [← hval]
  exact residual_bound hp (hb z hz) hq hu hm

/-- At the least possible extra second moment, each additional observation
has a forced report on all corners of its four-dimensional response box.
The conclusion only identifies the values at those corners. -/
theorem endpoint_rigidity (h : Extension P Q) (hp : 0 < frequency P Q)
    (hd : 0 ≤ d) (ht : IsSampleObservable P T)
    (hw : Within P T a b) (hv : b - a ≤ 24 - 2 * d)
    (hb : ∀ y, (∀ i, |y i| ≤ 1) → extraPower P Q (T y) ≤ d ^ 2 / frequency P Q)
    {s : Finset Site} (hs : s ∈ P.support) (hq : s ∉ Q.support) :
    ∃ l ∈ decisive, s = l.toFinset ∧ ∀ y : Site → ℝ,
      (∀ i ∈ s, y i = 1 ∨ y i = -1) → T y s = d * monomial l y / frequency P Q := by
  obtain ⟨l, hl, he⟩ := h.added s hs hq
  refine ⟨l, hl, decisive_exact h.full hs hl he, ?_⟩
  intro y hy
  have hf := endpoint_stability h hp hd ht hw hv hb hs hq hl he y hy
  rw [mul_div_cancel₀ _ hp.ne', sub_self, mul_zero] at hf
  have hm := ENNReal.toReal_pos ((P.mem_support_iff s).mp hs) (P.apply_ne_top s)
  rw [eq_div_iff hp.ne', mul_comm]
  by_contra hn
  exact (not_lt_of_ge hf) (mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))

end

end StatLean.ExperimentalDesign.ObservationWidth
