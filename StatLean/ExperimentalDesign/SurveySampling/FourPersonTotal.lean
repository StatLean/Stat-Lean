import StatLean.ExperimentalDesign.SurveySampling.OmissionRules

/-!
# Exact risks for a four-person total with random sample size

A cubic adjustment and an eight-point prior separate the minimax risks of
general and affine unbiased rules for this design. For a different example
without a design-unbiasedness constraint and with varying targets see
Chen, Valiant and Valiant, arXiv:1911.03605v2, Appendix D, Example 4.
Here the target is fixed. The example also separates the average-root lower
bound from the unrestricted optimum.
-/

/-!
## Strict improvement over affine unbiased reports for four bounded responses

The fixed experiment observes a single one of the first three units
with probability 1/8 each, just those three with probability 5/72, or all
four with probability 5/9. The target is the sum of all four responses. No assumption
is made about regularity of the reports or their range. The unbiasedness
constraint averages over the five possible samples.

The lower certificate needs only eight populations. The fourth response is
the majority sign of the first three. The affine lower bound in fact applies
as soon as the three-unit report has zero cubic contrast on the vertices.
The upper bound uses separate convexity of squared loss for multilinear
reports and holds everywhere on the real box.
-/

namespace StatLean.ExperimentalDesign.FourUnitRisk

noncomputable section

/-- A real report for each possible record, with observability built in. -/
structure Rule where
  /-- Report after observing only the first unit. -/
  soloA : ℝ → ℝ
  /-- Report after observing only the second unit. -/
  soloB : ℝ → ℝ
  /-- Report after observing only the third unit. -/
  soloC : ℝ → ℝ
  /-- Report on the first three units together. -/
  triple : ℝ → ℝ → ℝ → ℝ
  /-- Report when all four responses are known. -/
  census : ℝ → ℝ → ℝ → ℝ → ℝ

/-- Design mean, with weights in the same order as the fields of Rule. -/
def average (u v w g h : ℝ) : ℝ := (9 * (u + v + w) + 5*g + 40*h)/72

/-- Expected report on a given population. -/
def estimate (F : Rule) (x y z d : ℝ) : ℝ :=
  average (F.soloA x) (F.soloB y) (F.soloC z) (F.triple x y z) (F.census x y z d)

/-- Squared loss averaged over the five records. -/
def loss (u v w g h r : ℝ) : ℝ :=
  average ((u-r)^2) ((v-r)^2) ((w-r)^2) ((g-r)^2) ((h-r)^2)

/-- Design mean squared error for the population total. -/
def risk (F : Rule) (x y z d : ℝ) : ℝ :=
  loss (F.soloA x) (F.soloB y) (F.soloC z) (F.triple x y z)
    (F.census x y z d) (x+y+z+d)

/-- Unbiasedness and a uniform risk budget are both required on the box. -/
def Feasible (F : Rule) (B : ℝ) : Prop :=
  ∀ x y z d : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |d| ≤ 1 →
    estimate F x y z d = x+y+z+d ∧ risk F x y z d ≤ B

/-- Each record may have its own intercept and slopes. Coefficients are
required to give the report only on the observable part of the box. -/
def IsAffineRule (F : Rule) : Prop :=
  (∃ a b : ℝ, ∀ x : ℝ, |x| ≤ 1 → F.soloA x = a+b*x) ∧
  (∃ a b : ℝ, ∀ x : ℝ, |x| ≤ 1 → F.soloB x = a+b*x) ∧
  (∃ a b : ℝ, ∀ x : ℝ, |x| ≤ 1 → F.soloC x = a+b*x) ∧
  (∃ a b c e : ℝ, ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
    F.triple x y z = a+b*x+c*y+e*z) ∧
  (∃ a b c e f : ℝ, ∀ x y z d : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |d| ≤ 1 →
    F.census x y z d = a+b*x+c*y+e*z+f*d)

/-- Eight times the cubic coefficient in the multilinear extension of the
three-unit report on signs. -/
def contrast (F : Rule) : ℝ :=
  F.triple 1 1 1 - F.triple 1 1 (-1) - F.triple 1 (-1) 1 + F.triple 1 (-1) (-1)
    - F.triple (-1) 1 1 + F.triple (-1) 1 (-1) + F.triple (-1) (-1) 1
    - F.triple (-1) (-1) (-1)

lemma IsAffineRule.zero_contrast {F : Rule} (ha : IsAffineRule F) :
    contrast F = 0 := by
  obtain ⟨a, b, c, e, h⟩ := ha.2.2.2.1
  have hp : |(1 : ℝ)| ≤ 1 := by norm_num
  have hn : |(-1 : ℝ)| ≤ 1 := by norm_num
  unfold contrast
  rw [h _ _ _ hp hp hp, h _ _ _ hp hp hn, h _ _ _ hp hn hp, h _ _ _ hp hn hn,
    h _ _ _ hn hp hp, h _ _ _ hn hp hn, h _ _ _ hn hn hp, h _ _ _ hn hn hn]
  ring

/- The census report is eliminated with the unbiasedness constraint. -/
private lemma tangent {u v w g h r : ℝ} (hm : average u v w g h = r)
    (i j k a b : ℝ) :
    (9*((i-b)*u+(j-b)*v+(k-b)*w) + 5*(a-b)*g)/36 +
      2*b*r - r^2 - average (i^2) (j^2) (k^2) (a^2) (b^2) ≤ loss u v w g h r := by
  have hsq : 0 ≤
      (9*((u-i)^2+(v-j)^2+(w-k)^2)+5*(g-a)^2+40*(h-b)^2)/72 := by
    linarith only [sq_nonneg (u-i), sq_nonneg (v-j), sq_nonneg (w-k),
      sq_nonneg (g-a), sq_nonneg (h-b)]
  have he : loss u v w g h r =
      ((9*((i-b)*u+(j-b)*v+(k-b)*w) + 5*(a-b)*g)/36 +
        2*b*r - r^2 - average (i^2) (j^2) (k^2) (a^2) (b^2)) +
      (9*((u-i)^2+(v-j)^2+(w-k)^2)+5*(g-a)^2+40*(h-b)^2)/72 +
      2*(b-r)*(average u v w g h-r) := by
    unfold loss average
    ring
  rw [he, hm, sub_self, mul_zero, add_zero]
  exact le_add_of_nonneg_right hsq

private lemma support_row {F : Rule} {B : ℝ} (h : Feasible F B)
    (a b : ℝ) {x y z d : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hz : |z| ≤ 1) (hd : |d| ≤ 1) :
    let t := x+y+z
    let c := x*y*z
    let g := 2*t-a*c
    let v := 2*t-b*c
    (9*((2*x-v)*F.soloA x+(2*y-v)*F.soloB y+(2*z-v)*F.soloC z)
      + 5*(g-v)*F.triple x y z)/36 +
      2*v*(t+d) - (t+d)^2 - average ((2*x)^2) ((2*y)^2) ((2*z)^2) (g^2) (v^2) ≤ B := by
  obtain ⟨hm, hr⟩ := h x y z d hx hy hz hd
  unfold estimate at hm
  exact (tangent hm (2*x) (2*y) (2*z) (2*(x+y+z)-a*(x*y*z))
    (2*(x+y+z)-b*(x*y*z))).trans hr

/-- A family of lower bounds from eight populations whose last response
equals the majority sign. The single-unit reports cancel in the average. -/
theorem prior_bound {F : Rule} {B : ℝ} (h : Feasible F B) (a b : ℝ) :
    2 + b - (5*a^2+40*b^2)/72 + 5/288*(b-a)*contrast F ≤ B := by
  have hp : |(1 : ℝ)| ≤ 1 := by norm_num
  have hn : |(-1 : ℝ)| ≤ 1 := by norm_num
  have h₁ := support_row h a b hp hp hp hp
  have h₂ := support_row h a b hp hp hn hp
  have h₃ := support_row h a b hp hn hp hp
  have h₄ := support_row h a b hp hn hn hn
  have h₅ := support_row h a b hn hp hp hp
  have h₆ := support_row h a b hn hp hn hn
  have h₇ := support_row h a b hn hn hp hn
  have h₈ := support_row h a b hn hn hn hn
  simp only [average] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  unfold contrast
  ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

/-- Lower certificate for all unbiased reports. -/
lemma lower {F : Rule} {B : ℝ} (h : Feasible F B) : 12/5 ≤ B := by
  have h' := prior_bound h (4/5) (4/5)
  rw [sub_self, mul_zero, zero_mul, add_zero] at h'
  linarith only [h']

/-- This restriction is weaker than assuming every record is affine. -/
lemma lower_zero_contrast {F : Rule} {B : ℝ} (h : Feasible F B)
    (hc : contrast F = 0) : 49/20 ≤ B := by
  have h' := prior_bound h 0 (9/10)
  rw [hc, mul_zero] at h'
  linarith only [h']

/-- The triple and census reports may exchange a multiple of the product of
the first three responses without changing the design mean. -/
def candidate (a : ℝ) : Rule where
  soloA x := 2*x
  soloB y := 2*y
  soloC z := 2*z
  triple x y z := 2*(x+y+z)-a*(x*y*z)
  census x y z d := 11/10*(x+y+z)+a/8*(x*y*z)+9/5*d

lemma candidate_unbiased (a x y z d : ℝ) :
    estimate (candidate a) x y z d = x+y+z+d := by
  simp only [estimate, average, candidate]
  ring

lemma candidate_affine : IsAffineRule (candidate 0) := by
  refine ⟨⟨0, 2, ?_⟩, ⟨0, 2, ?_⟩, ⟨0, 2, ?_⟩, ⟨0, 2, 2, 2, ?_⟩,
    ⟨0, 11/10, 11/10, 11/10, 9/5, ?_⟩⟩
  all_goals
    intros
    simp only [candidate]
    ring

lemma cubic_change (a : ℝ) : contrast (candidate a) = -8*a := by
  simp only [contrast, candidate]
  ring

/-- Linear interpolation from the two endpoints. -/
private def Chord (u : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, u x = (1-x)/2*u (-1) + (1+x)/2*u 1

private lemma chord_square {u r : ℝ → ℝ} (hu : Chord u) (hr : Chord r)
    {x : ℝ} (hx : |x| ≤ 1) :
    (u x-r x)^2 ≤ (1-x)/2*(u (-1)-r (-1))^2 + (1+x)/2*(u 1-r 1)^2 := by
  obtain ⟨hl, hv⟩ := abs_le.mp hx
  have h : 0 ≤ (1-x)/2 * ((1+x)/2) * ((u (-1)-r (-1))-(u 1-r 1))^2 :=
    mul_nonneg (mul_nonneg (by linarith only [hv]) (by linarith only [hl])) (sq_nonneg _)
  rw [hu x, hr x]
  ring_nf at h ⊢
  linarith only [h]

private lemma average_mono {u v w g h u' v' w' g' h' : ℝ}
    (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hg : g ≤ g') (hh : h ≤ h') :
    average u v w g h ≤ average u' v' w' g' h' := by
  unfold average
  linarith only [hu, hv, hw, hg, hh]

private lemma along (u v w g h r : ℝ → ℝ) {x B : ℝ} (hx : |x| ≤ 1)
    (hu : Chord u) (hv : Chord v) (hw : Chord w)
    (hg : Chord g) (hh : Chord h) (hr : Chord r)
    (ends : ∀ s : ℝ, s = -1 ∨ s = 1 → loss (u s) (v s) (w s) (g s) (h s) (r s) ≤ B) :
    loss (u x) (v x) (w x) (g x) (h x) (r x) ≤ B := by
  obtain ⟨hl, ht⟩ := abs_le.mp hx
  have hn : 0 ≤ (1-x)/2 := by linarith only [ht]
  have hp : 0 ≤ (1+x)/2 := by linarith only [hl]
  refine (average_mono (chord_square hu hr hx) (chord_square hv hr hx)
    (chord_square hw hr hx) (chord_square hg hr hx) (chord_square hh hr hx)).trans ?_
  calc
    _ = (1-x)/2*loss (u (-1)) (v (-1)) (w (-1)) (g (-1)) (h (-1)) (r (-1))
        + (1+x)/2*loss (u 1) (v 1) (w 1) (g 1) (h 1) (r 1) := by
      unfold loss average
      ring
    _ ≤ (1-x)/2*B + (1+x)/2*B :=
      add_le_add (mul_le_mul_of_nonneg_left (ends _ (.inl rfl)) hn)
        (mul_le_mul_of_nonneg_left (ends _ (.inr rfl)) hp)
    _ = _ := by ring

private lemma from_corners {a B : ℝ}
    (h : ∀ x y z d : ℝ, x = -1 ∨ x = 1 → y = -1 ∨ y = 1 →
      z = -1 ∨ z = 1 → d = -1 ∨ d = 1 → risk (candidate a) x y z d ≤ B) :
    Feasible (candidate a) B := by
  intro x y z d hx hy hz hd
  refine ⟨candidate_unbiased a x y z d, ?_⟩
  let F := candidate a
  refine along F.soloA (fun _ => F.soloB y) (fun _ => F.soloC z)
    (fun s => F.triple s y z) (fun s => F.census s y z d)
    (fun s => s+y+z+d) hx ?_ ?_ ?_ ?_ ?_ (by intro t; ring) ?_
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  intro i hi
  refine along (fun _ => F.soloA i) F.soloB (fun _ => F.soloC z)
    (fun s => F.triple i s z) (fun s => F.census i s z d)
    (fun s => i+s+z+d) hy ?_ ?_ ?_ ?_ ?_ (by intro t; ring) ?_
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  intro j hj
  refine along (fun _ => F.soloA i) (fun _ => F.soloB j) F.soloC
    (F.triple i j) (fun s => F.census i j s d)
    (fun s => i+j+s+d) hz ?_ ?_ ?_ ?_ ?_ (by intro t; ring) ?_
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  intro k hk
  refine along (fun _ => F.soloA i) (fun _ => F.soloB j) (fun _ => F.soloC k)
    (fun _ => F.triple i j k) (F.census i j k)
    (fun s => i+j+k+s) hd ?_ ?_ ?_ ?_ ?_ (by intro t; ring) ?_
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  · intro t; simp only [F, candidate]; ring
  exact fun l hl => h i j k l hi hj hk hl

/-- A cubic correction attains the unrestricted lower bound on the whole box. -/
lemma cubic_upper : Feasible (candidate (4/5)) (12/5) := by
  apply from_corners
  rintro x y z d (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;>
    norm_num [risk, loss, average, candidate]

/-- Affine upper certificate. -/
lemma affine_upper : Feasible (candidate 0) (49/20) := by
  apply from_corners
  rintro x y z d (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;>
    norm_num [risk, loss, average, candidate]

private lemma enlarge {F : Rule} {B D : ℝ} (h : Feasible F B) (hb : B ≤ D) :
    Feasible F D := by
  intro x y z d hx hy hz hd
  obtain ⟨he, hl⟩ := h x y z d hx hy hz hd
  exact ⟨he, hl.trans hb⟩

/-- Exact feasible budgets for arbitrary real-valued reports. -/
lemma feasible_iff (B : ℝ) : (∃ F, Feasible F B) ↔ 12/5 ≤ B := by
  constructor
  · rintro ⟨_, h⟩
    exact lower h
  · exact fun h => ⟨_, enlarge cubic_upper h⟩

/-- Exact feasible budgets for samplewise affine reports. -/
lemma affine_feasible_iff (B : ℝ) :
    (∃ F, IsAffineRule F ∧ Feasible F B) ↔ 49/20 ≤ B := by
  constructor
  · rintro ⟨_, ha, h⟩
    exact lower_zero_contrast h ha.zero_contrast
  · exact fun h => ⟨_, candidate_affine, enlarge affine_upper h⟩

/-- The strict separation concerns two classes of estimators for one design. -/
lemma separation :
    Feasible (candidate (4/5)) (12/5) ∧
    ¬ ∃ F, IsAffineRule F ∧ Feasible F (12/5) := by
  refine ⟨cubic_upper, ?_⟩
  rw [affine_feasible_iff]
  norm_num

end

end StatLean.ExperimentalDesign.FourUnitRisk

/-!
## The four-person experiment as an ordinary finite sampling design

This is a bridge between the record-specific risk calculations and the
general full-box model. No condition is imposed on an estimator outside
the support of the design. Within the support, reports are observable on
all inputs and unbiased throughout the response box.
-/

open Finset StatLean.ExperimentalDesign.FourUnitRisk

namespace StatLean.ExperimentalDesign.FourPeople

open RootRisk

noncomputable section

/-- The five supported samples in order of their record labels. -/
private def panel : Fin 5 → Finset (Fin 4) := ![{0}, {1}, {2}, {0, 1, 2}, univ]

/-- Probability numerators with common denominator seventy-two. -/
private def times : Fin 5 → ℕ := ![9, 9, 9, 5, 40]

/-- The finite experiment on the five labels. -/
private def pick : PMF (Fin 5) :=
  PMF.ofFintype (fun i => ENNReal.ofReal ((times i : ℝ) / 72)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    norm_num [Fin.sum_univ_succ, times])

/-- Three singleton samples, one three-person sample and the census. -/
def survey : SamplingDesign (Fin 4) := pick.map panel

/-- Exact distribution on records, valid also for squared losses. -/
lemma expectation (F : Finset (Fin 4) → ℝ) :
    pmfExpect survey F =
      average (F {0}) (F {1}) (F {2}) (F {0, 1, 2}) (F univ) := by
  have h (i : Fin 5) : (pick i).toReal = (times i : ℝ) / 72 := by
    rw [pick, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]
  rw [survey, pmfExpect_map, pmfExpect]
  simp [h, Fin.sum_univ_succ, panel, times, average]
  ring

/-- Characterization of the positive-probability records. -/
lemma observed (s : Finset (Fin 4)) :
    s ∈ survey.support ↔ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1, 2} ∨ s = univ := by
  have hp : ∀ i, 0 < times i := by decide
  have hs (i : Fin 5) : i ∈ pick.support := by
    rw [PMF.mem_support_iff, pick, PMF.ofFintype_apply]
    have hi := hp i
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [survey, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    exact .inr (.inr (.inr (.inr rfl)))
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨0, hs 0, rfl⟩
  · exact ⟨1, hs 1, rfl⟩
  · exact ⟨2, hs 2, rfl⟩
  · exact ⟨3, hs 3, rfl⟩
  exact ⟨4, hs 4, rfl⟩

/-- Interpret a rule using only the fields available at the sampled labels. -/
def report (F : Rule) (y : Fin 4 → ℝ) (s : Finset (Fin 4)) : ℝ :=
  if s = {0} then F.soloA (y 0)
  else if s = {1} then F.soloB (y 1)
  else if s = {2} then F.soloC (y 2)
  else if s = {0, 1, 2} then F.triple (y 0) (y 1) (y 2)
  else F.census (y 0) (y 1) (y 2) (y 3)

/-- Recover each observable report by filling every unobserved field with zero. -/
def records (T : (Fin 4 → ℝ) → Finset (Fin 4) → ℝ) : Rule where
  soloA x := T ![x, 0, 0, 0] {0}
  soloB y := T ![0, y, 0, 0] {1}
  soloC z := T ![0, 0, z, 0] {2}
  triple x y z := T ![x, y, z, 0] {0, 1, 2}
  census x y z d := T ![x, y, z, d] univ

variable {T : (Fin 4 → ℝ) → Finset (Fin 4) → ℝ} {F : Rule} {B : ℝ}

/-- Every record rule gives a sample-observable survey report. -/
lemma report_observable (F : Rule) : IsSampleObservable survey (report F) := by
  intro s hs y z e
  rcases (observed s).mp hs with rfl | rfl | rfl | rfl | rfl
  · exact congrArg F.soloA (e 0 (by decide))
  · exact congrArg F.soloB (e 1 (by decide))
  · exact congrArg F.soloC (e 2 (by decide))
  · change F.triple (y 0) (y 1) (y 2) = F.triple (z 0) (z 1) (z 2)
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide)]
  rw [show y = z from funext (fun i => e i (mem_univ i))]

/-- Conversely the record description loses no observable estimator. -/
lemma recover (h : IsSampleObservable survey T) (y : Fin 4 → ℝ) (s : Finset (Fin 4))
    (hs : s ∈ survey.support) : report (records T) y s = T y s := by
  rcases (observed s).mp hs with rfl | rfl | rfl | rfl | rfl
  · change T ![y 0, 0, 0, 0] {0} = _
    apply h _ hs
    intro i hi
    rw [mem_singleton.mp hi]
    rfl
  · change T ![0, y 1, 0, 0] {1} = _
    apply h _ hs
    intro i hi
    rw [mem_singleton.mp hi]
    rfl
  · change T ![0, 0, y 2, 0] {2} = _
    apply h _ hs
    intro i hi
    rw [mem_singleton.mp hi]
    rfl
  · change T ![y 0, y 1, y 2, 0] {0, 1, 2} = _
    apply h _ hs
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  change T ![y 0, y 1, y 2, y 3] univ = _
  apply h _ hs
  intro i _
  fin_cases i <;> rfl

/-- The finite population total in coordinates. -/
lemma sum_four (y : Fin 4 → ℝ) : populationTotal y = y 0 + y 1 + y 2 + y 3 := by
  simp [populationTotal, Fin.sum_univ_succ]
  ring

private lemma eval_mean (F : Rule) (y : Fin 4 → ℝ) :
    pmfExpect survey (report F y) = estimate F (y 0) (y 1) (y 2) (y 3) := by
  rw [expectation]
  rfl

private lemma eval_risk (F : Rule) (y : Fin 4 → ℝ) :
    surveyRisk survey (report F) y = risk F (y 0) (y 1) (y 2) (y 3) := by
  rw [surveyRisk, expectation, sum_four]
  rfl

/-- Upper bounds transfer from the five reports to the full survey model. -/
lemma feasible_report (h : Feasible F B) :
    IsUnbiasedSurveyTotal survey 0 1 (report F) ∧
      ∀ y : Fin 4 → ℝ, (∀ i, |y i - (0 : Fin 4 → ℝ) i| ≤ (1 : Fin 4 → ℝ) i) →
        surveyRisk survey (report F) y ≤ B := by
  have aux (y : Fin 4 → ℝ) (hy : ∀ i, |y i - (0 : Fin 4 → ℝ) i| ≤ (1 : Fin 4 → ℝ) i) :
      pmfExpect survey (report F y) = populationTotal y ∧ surveyRisk survey (report F) y ≤ B := by
    simp only [Pi.zero_apply, Pi.one_apply, sub_zero] at hy
    rw [eval_mean, sum_four, eval_risk]
    exact h _ _ _ _ (hy 0) (hy 1) (hy 2) (hy 3)
  exact ⟨⟨report_observable F, fun y hy => (aux y hy).1⟩, fun y hy => (aux y hy).2⟩

/-- Every estimator in the survey problem gives five reports with the same
unbiasedness and worst-risk guarantees, even if it is nonlinear. -/
lemma feasible_records (ht : IsUnbiasedSurveyTotal survey 0 1 T)
    (hb : ∀ y : Fin 4 → ℝ, (∀ i, |y i - (0 : Fin 4 → ℝ) i| ≤ (1 : Fin 4 → ℝ) i) →
      surveyRisk survey T y ≤ B) : Feasible (records T) B := by
  intro x y z d hx hy hz hd
  let a : Fin 4 → ℝ := ![x, y, z, d]
  have ha : ∀ i, |a i - (0 : Fin 4 → ℝ) i| ≤ (1 : Fin 4 → ℝ) i := by
    simp only [Pi.zero_apply, Pi.one_apply, sub_zero]
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    exact hd
  have he : pmfExpect survey (report (records T) a) = pmfExpect survey (T a) :=
    pmfExpect_congr_on_support survey (recover ht.1 a)
  have hr : surveyRisk survey (report (records T)) a = surveyRisk survey T a := by
    apply pmfExpect_congr_on_support
    intro s hs
    rw [recover ht.1 a s hs]
  rw [eval_mean, ht.2 a ha, sum_four] at he
  rw [eval_risk] at hr
  exact ⟨he, hr.trans_le (hb _ ha)⟩

/-- In the general model the optimal worst risk on this design is exactly 12/5. -/
lemma budget_iff (B : ℝ) : BoxBudget survey 0 1 B ↔ 12/5 ≤ B := by
  constructor
  · rintro ⟨T, ht, hb⟩
    exact lower (feasible_records ht hb)
  intro h
  obtain ⟨F, he⟩ := (feasible_iff B).mpr h
  exact ⟨report F, feasible_report he⟩

end

end StatLean.ExperimentalDesign.FourPeople

/-!
## A strict comparison on the same design

A samplewise affine estimator may have a different intercept and
coefficients on every observed set. Coefficients of unobserved responses
need not be named in the constraint: observability itself makes their
contribution on the box impossible.
-/

open Finset StatLean.ExperimentalDesign.FourUnitRisk

namespace StatLean.ExperimentalDesign.FourPeople

open RootRisk

noncomputable section

/-- Affine on the population box for each possible sample. -/
def AffineOnSamples (T : (Fin 4 → ℝ) → Finset (Fin 4) → ℝ) : Prop :=
  ∀ s ∈ survey.support, ∃ a b c e f : ℝ, ∀ x y z d : ℝ,
    |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |d| ≤ 1 →
    T ![x, y, z, d] s = a + b * x + c * y + e * z + f * d

/-- Worst squared error at most B for an unbiased affine rule on the same frame. -/
def AffineBudget (B : ℝ) : Prop :=
  ∃ T, AffineOnSamples T ∧ IsUnbiasedSurveyTotal survey 0 1 T ∧
    ∀ y : Fin 4 → ℝ, (∀ i, |y i - (0 : Fin 4 → ℝ) i| ≤ (1 : Fin 4 → ℝ) i) →
      surveyRisk survey T y ≤ B

private lemma affine_records {T : (Fin 4 → ℝ) → Finset (Fin 4) → ℝ}
    (h : AffineOnSamples T) : IsAffineRule (records T) := by
  have hz : |(0 : ℝ)| ≤ 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, c, e, f, ha⟩ := h {0} ((observed _).mpr (.inl rfl))
    exact ⟨a, b, fun x hx => by simpa [records] using ha x 0 0 0 hx hz hz hz⟩
  · obtain ⟨a, b, c, e, f, ha⟩ := h {1} ((observed _).mpr (.inr (.inl rfl)))
    exact ⟨a, c, fun y hy => by simpa [records] using ha 0 y 0 0 hz hy hz hz⟩
  · obtain ⟨a, b, c, e, f, ha⟩ := h {2} ((observed _).mpr (.inr (.inr (.inl rfl))))
    exact ⟨a, e, fun z hx => by simpa [records] using ha 0 0 z 0 hz hz hx hz⟩
  · obtain ⟨a, b, c, e, f, ha⟩ := h {0, 1, 2}
      ((observed _).mpr (.inr (.inr (.inr (.inl rfl)))))
    exact ⟨a, b, c, e, fun x y z hx hy hz' => by
      simpa [records] using ha x y z 0 hx hy hz' hz⟩
  exact h univ ((observed _).mpr (.inr (.inr (.inr (.inr rfl)))))

private lemma affine_report {F : Rule} (h : IsAffineRule F) : AffineOnSamples (report F) := by
  intro s hs
  rcases (observed s).mp hs with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a, b, he⟩ := h.1
    refine ⟨a, b, 0, 0, 0, fun x y z d hx _ _ _ => ?_⟩
    simp only [zero_mul, add_zero]
    exact he x hx
  · obtain ⟨a, c, he⟩ := h.2.1
    refine ⟨a, 0, c, 0, 0, fun x y z d _ hy _ _ => ?_⟩
    simp only [zero_mul, add_zero]
    exact he y hy
  · obtain ⟨a, e, he⟩ := h.2.2.1
    refine ⟨a, 0, 0, e, 0, fun x y z d _ _ hz _ => ?_⟩
    simp only [zero_mul, add_zero]
    exact he z hz
  · obtain ⟨a, b, c, e, he⟩ := h.2.2.2.1
    refine ⟨a, b, c, e, 0, fun x y z d hx hy hz _ => ?_⟩
    simp only [zero_mul, add_zero]
    exact he x y z hx hy hz
  exact h.2.2.2.2

/-- Exact affine risk under the same sample-observation constraint. -/
lemma affine_budget_iff (B : ℝ) : AffineBudget B ↔ 49/20 ≤ B := by
  constructor
  · rintro ⟨T, ha, ht, hb⟩
    exact (affine_feasible_iff B).mp ⟨records T, affine_records ha, feasible_records ht hb⟩
  intro h
  obtain ⟨F, ha, he⟩ := (affine_feasible_iff B).mpr h
  exact ⟨report F, affine_report ha, feasible_report he⟩

/-- There are unbiased reports with worst risk 12/5, and none of them
can be affine on every positive-probability sample. -/
lemma strict_advantage :
    BoxBudget survey 0 1 (12/5) ∧ ¬ AffineBudget (12/5) := by
  rw [budget_iff, affine_budget_iff]
  norm_num

end

end StatLean.ExperimentalDesign.FourPeople

/-!
## A strictly unattainable root bound with an exact minimax value

On the same four-person experiment the average-root correction improves
the marginal bound. Even the improved bound falls strictly below the best
achievable risk. All four distinct vertex risks are positive.
-/

open Finset StatLean.ExperimentalDesign.FourUnitRisk

namespace StatLean.ExperimentalDesign.FourPeople

open RootRisk

noncomputable section

/-- Marginal observation rates in the experiment. -/
lemma chances (i : Fin 4) :
    inclusionProb survey i = if i = 3 then 5/9 else 3/4 := by
  rw [inclusionProb, expectation]
  fin_cases i <;> norm_num [inclusionIndicator, average]

/-- All responses can be observed. -/
lemma positive (i : Fin 4) : 0 < inclusionProb survey i := by
  rw [chances]
  split <;> norm_num

/-- Lower bound based on first orders only. -/
lemma floor_value : surveyRiskFloor survey 1 = 9/5 := by
  norm_num [surveyRiskFloor, Fin.sum_univ_succ, chances]

/-- A closed risk formula valid on arbitrary real populations. -/
lemma reference_risk (y : Fin 4 → ℝ) :
    surveyRisk survey (centeredHT survey 0) y =
    2/9 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
      (y 0 + y 1 + y 2 + 3 * y 3) ^ 2 / 9 - y 3 ^ 2 / 5 := by
  rw [surveyRisk, expectation]
  simp only [centeredHT, sub_zero, horvitzThompson, sum_four, Pi.zero_apply,
    sum_singleton, chances]
  norm_num [Fin.sum_univ_succ, average]
  ring

/-- Enumeration of the sign populations on four units. -/
private def assignments : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun a := ![a.1, a.2.1, a.2.2.1, a.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

private lemma assignments_apply (a : Bool × Bool × Bool × Bool) :
    assignments a = ![a.1, a.2.1, a.2.2.1, a.2.2.2] := rfl

private lemma sign_square (x : Fin 4 → Bool) (i : Fin 4) :
    surveyVertex 0 1 x i ^ 2 = 1 := by
  unfold surveyVertex
  split <;> norm_num

private lemma eval_vertex (x : Fin 4 → Bool) :
    let y := surveyVertex 0 1 x
    surveyRisk survey (centeredHT survey 0) y =
      7/15 + (y 0 + y 1 + y 2 + 3 * y 3) ^ 2 / 9 := by
  dsimp only
  rw [reference_risk, sign_square, sign_square, sign_square, sign_square]
  ring

/-- The endpoint mean is an explicit average of four square roots. -/
lemma root_value :
    surveyRootMean survey 0 1 =
    (Real.sqrt (67/15) + Real.sqrt (7/15) +
      3 * Real.sqrt (101/45) + 3 * Real.sqrt (41/45)) / 8 := by
  rw [surveyRootMean, pmfExpect_uniformOfFintype, ← assignments.sum_comp]
  norm_num [Fintype.card_fun, Fintype.sum_prod_type, Fintype.sum_bool, eval_vertex,
    assignments_apply, surveyVertex]
  ring

private lemma brackets :
    5/4 < surveyRootMean survey 0 1 ∧ surveyRootMean survey 0 1 < 13/10 := by
  rw [root_value]
  constructor
  · have a : 21/10 ≤ Real.sqrt (67/15) := Real.le_sqrt_of_sq_le (by norm_num)
    have b : 2/3 ≤ Real.sqrt (7/15) := Real.le_sqrt_of_sq_le (by norm_num)
    have c : 149/100 ≤ Real.sqrt (101/45) := Real.le_sqrt_of_sq_le (by norm_num)
    have d : 19/20 ≤ Real.sqrt (41/45) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [a, b, c, d]
  have a : Real.sqrt (67/15) ≤ 17/8 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt (7/15) ≤ 69/100 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have c : Real.sqrt (101/45) ≤ 3/2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have d : Real.sqrt (41/45) ≤ 24/25 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  linarith only [a, b, c, d]

/-- The root bound is strictly stronger than the first-order bound,
yet a strictly positive uniform gap remains in the survey problem. -/
theorem strict_chain :
    let L := surveyRiskFloor survey 1
    let A := surveyRootMean survey 0 1
    L < L ^ 2 / A ^ 2 ∧ L ^ 2 / A ^ 2 + 204/625 < 12/5 ∧
    (∀ B, BoxBudget survey 0 1 B ↔ 12/5 ≤ B) ∧
    (∀ B, AffineBudget B ↔ 49/20 ≤ B) := by
  obtain ⟨hl, hu⟩ := brackets
  have hp : 0 < surveyRootMean survey 0 1 := by linarith
  have hs := sq_pos_of_pos hp
  have h₁ := pow_lt_pow_left₀ hl (by norm_num) (by decide : 2 ≠ 0)
  have h₂ := pow_lt_pow_left₀ hu hp.le (by decide : 2 ≠ 0)
  dsimp only
  rw [floor_value]
  refine ⟨(lt_div_iff₀ hs).mpr (by linarith only [h₂]), ?_, budget_iff, affine_budget_iff⟩
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hs]
  linarith only [h₁]

/-- The stronger lower bound itself cannot be achieved on this frame. -/
lemma not_sharp :
    ¬BoxBudget survey 0 1 (surveyRiskFloor survey 1 ^ 2 / surveyRootMean survey 0 1 ^ 2) := by
  rw [budget_iff]
  linarith only [strict_chain.2.1]

end

end StatLean.ExperimentalDesign.FourPeople

/-!
## The minimum population size without a fixed sample size

The same definition of improvement is used as in the fixed-size result.
A four-person experiment suffices if a census and smaller samples can
both be drawn. At most three people can never suffice.
-/

open Finset

namespace StatLean.ExperimentalDesign.FourPeople

open RootRisk Omission

noncomputable section

lemma coordinates (y : Fin 4 → ℝ) :
    ![y 0, y 1, y 2, y 3] = y := by
  ext i
  fin_cases i <;> rfl

lemma observable_affine (T : (Fin 4 → ℝ) → Finset (Fin 4) → ℝ) :
    AffineOnSamples T ↔
      ∀ s ∈ survey.support, ∃ a : ℝ, ∃ b : Fin 4 → ℝ, ∀ y, Bounded y →
        T y s = a + ∑ j, b j * y j := by
  constructor
  · intro h s hs
    obtain ⟨a, b, c, e, f, hh⟩ := h s hs
    refine ⟨a, ![b,c,e,f], ?_⟩
    intro y hy
    have he := hh _ _ _ _ (hy 0) (hy 1) (hy 2) (hy 3)
    rw [coordinates] at he
    rw [he]
    norm_num [Fin.sum_univ_succ]
    ring
  intro h s hs
  obtain ⟨a, b, hh⟩ := h s hs
  refine ⟨a, b 0, b 1, b 2, b 3, ?_⟩
  intro x y z d hx hy hz hd
  have he : Bounded ![x,y,z,d] := by
    intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
    · exact hd
  rw [hh _ he]
  norm_num [Fin.sum_univ_succ]
  ring

lemma same_affine (B : ℝ) : AffineBox survey B ↔ AffineBudget B := by
  constructor
  · rintro ⟨T, ht, hr, ha⟩
    exact ⟨T, (observable_affine _).mpr ha, ht, fun y h => hr y ((bounded_iff _).mp h)⟩
  rintro ⟨T, ha, ht, hr⟩
  exact ⟨T, ht, fun y h => hr y ((bounded_iff _).mpr h), (observable_affine _).mp ha⟩

/-- Both thresholds in the general sample-indexed model. -/
theorem both_budgets (B : ℝ) :
    (BoxBudget survey 0 1 B ↔ 12/5 ≤ B) ∧ (AffineBox survey B ↔ 49/20 ≤ B) :=
  ⟨budget_iff B, (same_affine B).trans (affine_budget_iff B)⟩

/-- When sample size is allowed to vary, a strict gain first occurs at
four people. The five possible samples consist of three singletons,
the triple containing these singletons, and the entire population. -/
theorem first_population :
    (∀ {U : Type*} [Fintype U] (P : SamplingDesign U), Advantage P → 4 ≤ Fintype.card U) ∧
      Advantage survey := by
  constructor
  · intro U _ P h
    classical
    obtain ⟨a, _, b, _, hne, hcard⟩ := h.overlap
    by_contra! hu
    have e : a ∩ b = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ]; omega)
    have ha : a = univ := eq_univ_of_forall fun i =>
      (mem_inter.mp (show i ∈ a ∩ b by rw [e]; exact mem_univ i)).1
    have hb : b = univ := eq_univ_of_forall fun i =>
      (mem_inter.mp (show i ∈ a ∩ b by rw [e]; exact mem_univ i)).2
    exact hne (ha.trans hb.symm)
  exact ⟨12/5, 49/20, by norm_num, (budget_iff _).mpr le_rfl,
    fun B => (both_budgets B).2.mp⟩

end

end StatLean.ExperimentalDesign.FourPeople
