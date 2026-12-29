import StatLean.ExperimentalDesign.Core.FinitePopulation

/-!
# Exact cost and risk for two follow-up visits

A self-contained two-unit comparison for the missing-response problem
of `FollowUpSampling`. The box is symmetric about zero. The budget bounds
the expected number of visits, and the joint action can have zero mass.
-/

/-!
## Two units with expected follow-up size at most 1 + h²

The entire population is sampled initially and both units need follow-up.
The available actions are observing only the first unit, only the second or
both. Allow asymmetric action probabilities independent of the responses
and arbitrary real functions of the visible values. Unbiasedness is imposed
after averaging over the actions. The target is the population mean.
-/

namespace FollowUpPair

noncomputable section

/-- The three possible records have distinct observation domains. -/
structure Plan where
  /-- Probability of observing only the first unit. -/
  p : ℝ
  /-- Probability of observing only the second unit. -/
  q : ℝ
  /-- Probability of observing both units. -/
  r : ℝ
  /-- Report for the first singleton. -/
  left : ℝ → ℝ
  /-- Report for the second singleton. -/
  right : ℝ → ℝ
  /-- Report for a complete observation. -/
  both : ℝ → ℝ → ℝ

/-- For nonnegative masses summing to one the expected cost is 1 + r. -/
def Allowed (F : Plan) (h : ℝ) : Prop :=
  0 ≤ F.p ∧ 0 ≤ F.q ∧ 0 ≤ F.r ∧ F.p + F.q + F.r = 1 ∧ F.r ≤ h^2

/-- Expected report at a fixed population. -/
def estimate (F : Plan) (x y : ℝ) : ℝ :=
  F.p * F.left x + F.q * F.right y + F.r * F.both x y

/-- Expected squared error for the two-unit mean. -/
def risk (F : Plan) (x y : ℝ) : ℝ :=
  F.p * (F.left x - (x+y)/2)^2 + F.q * (F.right y - (x+y)/2)^2 +
    F.r * (F.both x y - (x+y)/2)^2

/-- Both conditions hold for every fixed population in the closed box. -/
def Feasible (F : Plan) (h L : ℝ) : Prop :=
  Allowed F h ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
    estimate F x y = (x+y)/2 ∧ risk F x y ≤ L

private def second (F : Plan) (x y : ℝ) : ℝ :=
  F.p * F.left x ^ 2 + F.q * F.right y ^ 2 + F.r * F.both x y ^ 2

private lemma second_bound {F : Plan} {h L x y : ℝ} (hf : Feasible F h L)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : second F x y ≤ L + ((x+y)/2)^2 := by
  obtain ⟨he, hr⟩ := hf.2 x y hx hy
  have hs := hf.1.2.2.2.1
  have eq : second F x y = risk F x y + ((x+y)/2)^2 := by
    unfold estimate at he
    unfold second risk
    linear_combination (x+y)*he - ((x+y)/2)^2*hs
  rw [eq]
  linarith only [hr]

/-- Excess in the four corner certificate. Even the two singletons have
separate residuals, so there is no exchangeability hypothesis. -/
private def remainder (F : Plan) (h : ℝ) : ℝ :=
  let dev := fun (f : ℝ → ℝ) =>
    ((1+h)*h*f 1 - h)^2 + ((1+h)*h*f (-1) + h)^2
  F.p * dev F.left + F.q * dev F.right +
    F.r * (1+h) * (h*((h*F.both 1 1 - 1)^2 + (h*F.both (-1) (-1) + 1)^2) +
      (h*F.both 1 (-1))^2 + (h*F.both (-1) 1)^2)

private lemma remainder_nonneg {F : Plan} {h : ℝ} (ha : Allowed F h)
    (hh : 0 ≤ h) : 0 ≤ remainder F h := by
  obtain ⟨hp, hq, hr, _, _⟩ := ha
  simp only [remainder]
  positivity

/-- The weight ratio for the diagonal and off-diagonal corners is h. -/
private lemma four_identity {F : Plan} {h L : ℝ} (hf : Feasible F h L) :
    (1+h)*h^2*(h*(second F 1 1 + second F (-1) (-1) - 2) +
      second F 1 (-1) + second F (-1) 1) =
    2*(1+h)*h^2*(1-h) + 2*h*(h^2-F.r) + remainder F h := by
  have hp : |(1 : ℝ)| ≤ 1 := by norm_num
  have hn : |(-1 : ℝ)| ≤ 1 := by norm_num
  have eu := (hf.2 1 1 hp hp).1
  have ev := (hf.2 (-1) (-1) hn hn).1
  have hs := hf.1.2.2.2.1
  unfold estimate at eu ev
  simp only [second, remainder]
  linear_combination 2*h^2*(1+h)*(eu-ev) - 2*h^2*hs

private lemma single_bound {F : Plan} {h L : ℝ} (hf : Feasible F h L)
    (hz : F.r = 0) : 1 ≤ L := by
  have hp : |(1 : ℝ)| ≤ 1 := by norm_num
  have hn : |(-1 : ℝ)| ≤ 1 := by norm_num
  have eu := (hf.2 1 1 hp hp).1
  have ev := (hf.2 (-1) (-1) hn hn).1
  obtain ⟨p0, q0, _, hs, _⟩ := hf.1
  have eq : second F 1 (-1) + second F (-1) 1 =
      2 + F.p*((F.left 1 - 1)^2+(F.left (-1) + 1)^2) +
      F.q*((F.right 1 - 1)^2+(F.right (-1) + 1)^2) := by
    unfold estimate at eu ev
    unfold second
    rw [hz] at hs eu ev ⊢
    linear_combination 2*(eu-ev) - 2*hs
  have pos : 0 ≤ F.p*((F.left 1 - 1)^2+(F.left (-1) + 1)^2) +
      F.q*((F.right 1 - 1)^2+(F.right (-1) + 1)^2) := by positivity
  linarith only [eq, pos, second_bound hf hp hn, second_bound hf hn hp]

/-- The lower bound is valid for nonlinear rules and unequal probabilities. -/
theorem lower {F : Plan} {h L : ℝ} (hf : Feasible F h L) (hh : 0 ≤ h) :
    (1-h)/(1+h) ≤ L := by
  rcases hh.eq_or_lt with he | hh
  · subst h
    have hz : F.r = 0 := le_antisymm (by simpa using hf.1.2.2.2.2) hf.1.2.2.1
    simpa using single_bound hf hz
  have hp : |(1 : ℝ)| ≤ 1 := by norm_num
  have hn : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hd : second F 1 1 + second F (-1) (-1) - 2 ≤ 2*L := by
    linarith only [second_bound hf hp hp, second_bound hf hn hn]
  have ho : second F 1 (-1) + second F (-1) 1 ≤ 2*L := by
    linarith only [second_bound hf hp hn, second_bound hf hn hp]
  have hi := add_le_add (mul_le_mul_of_nonneg_left hd hh.le) ho
  have hb := mul_le_mul_of_nonneg_left hi (show 0 ≤ (1+h)*h^2 by positivity)
  rw [← add_assoc _ (second F 1 (-1)) (second F (-1) 1), four_identity hf] at hb
  have hc : 0 ≤ 2*h*(h^2-F.r) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hf.1.2.2.2.2)
  apply (div_le_iff₀ (by positivity : 0 < 1+h)).2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(1+h)*h^2)
  linarith only [hb, hc, remainder_nonneg hf.1 hh.le]

end

end FollowUpPair

/-!
## Attainment with two possible units

The report must expand the full observation when it is rare. At zero
probability of a second visit only the singleton actions are used.
-/

namespace FollowUpPair

noncomputable section

/-- The expression at h=0 for the unused action is irrelevant. -/
def solution (h : ℝ) : Plan where
  p := (1-h^2)/2
  q := (1-h^2)/2
  r := h^2
  left x := x/(1+h)
  right y := y/(1+h)
  both x y := (x+y)/(2*h)

/-- The proposed rule is unbiased including at zero joint mass. -/
lemma solution_mean {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) :
    estimate (solution h) x y = (x+y)/2 := by
  simp only [estimate, solution]
  rcases hh.eq_or_lt with he | hh
  · subst h
    norm_num
    ring
  field_simp
  ring

/-- Exact risk when the joint action has positive probability. -/
theorem solution_risk {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    risk (solution h) x y = (1-h)/(1+h) * ((x^2+y^2)/2) := by
  simp only [risk, solution]
  field_simp
  ring

/-- The endpoint rule observes one uniformly chosen unit. -/
theorem solution_risk_zero (x y : ℝ) :
    risk (solution 0) x y = ((x-y)/2)^2 := by
  norm_num [solution, risk]
  ring

private lemma square_bound {x : ℝ} (hx : |x| ≤ 1) : x^2 ≤ 1 := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx₂) (sub_nonneg.mpr hx₁)]

/-- The value is achieved on opposite endpoints for every budget. -/
lemma solution_corner {h : ℝ} (hh : 0 ≤ h) :
    risk (solution h) 1 (-1) = (1-h)/(1+h) := by
  rcases hh.eq_or_lt with he | hh
  · subst h
    rw [solution_risk_zero]
    norm_num
  rw [solution_risk hh]
  ring

/-- The action law and the report satisfy the common bound on the box. -/
lemma solution_feasible {h : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1) :
    Feasible (solution h) h ((1-h)/(1+h)) := by
  have h0 := sub_nonneg.mpr (square_bound (abs_le.mpr ⟨by linarith, hu⟩))
  constructor
  · simp only [Allowed, solution]
    refine ⟨by positivity, by positivity, sq_nonneg _, ?_, le_rfl⟩
    ring
  intro x y hx hy
  refine ⟨solution_mean hh x y, ?_⟩
  have hs : (x^2+y^2)/2 ≤ 1 := by linarith only [square_bound hx, square_bound hy]
  rcases hh.eq_or_lt with he | hh
  · subst h
    rw [solution_risk_zero]
    nlinarith only [hs, sq_nonneg (x+y)]
  rw [solution_risk hh]
  exact mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr hu) (by positivity)) hs

/-- Exact minimax risk under expected cost at most 1 + h². -/
theorem minimax {h : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1) :
    IsLeast {L : ℝ | ∃ F : Plan, Feasible F h L} ((1-h)/(1+h)) := by
  refine ⟨⟨solution h, solution_feasible hh hu⟩, ?_⟩
  rintro L ⟨F, hf⟩
  exact lower hf hh

/-- A budget of five quarters gives minimax risk one third. -/
lemma quarter_chance :
    IsLeast {L : ℝ | ∃ F : Plan, Feasible F (1/2) L} (1/3) := by
  have h := minimax (h := 1/2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Pay out only if both responses are available. The missing responses
are never used by either of the two singleton reports. -/
def varianceRule (h : ℝ) : Plan :=
  { solution h with
    left := fun _ => 0
    right := fun _ => 0
    both := fun x y => (1-h)/(1+h) * ((x^2+y^2)/2) / h^2 }

/-- For positive joint mass the payout is nonnegative and unbiased for risk. -/
theorem varianceRule_valid {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (x y : ℝ) :
    0 ≤ (varianceRule h).both x y ∧
    estimate (varianceRule h) x y = risk (solution h) x y := by
  have hn := sub_nonneg.mpr hu
  rw [solution_risk hh]
  simp only [estimate, varianceRule, solution, mul_zero, add_zero, zero_add]
  constructor
  · positivity
  field_simp

/-- With one observation, the risk has a nonzero mixed difference.
The two reports are allowed to have either sign. -/
theorem single_no_variance :
    ¬ ∃ A B : ℝ → ℝ, ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      (A x+B y)/2 = risk (solution 0) x y := by
  rintro ⟨A, B, e⟩
  have hp : |(1 : ℝ)| ≤ 1 := by norm_num
  have hn : |(-1 : ℝ)| ≤ 1 := by norm_num
  simp only [solution_risk_zero] at e
  linarith only [e 1 1 hp hp, e 1 (-1) hp hn, e (-1) 1 hn hp, e (-1) (-1) hn hn]

end

end FollowUpPair
