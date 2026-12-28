import StatLean.ExperimentalDesign.SurveySampling.SiteLoads

/-!
# The cost of matching joint rather than marginal inclusion rates

We give exact examples with two large sites and several individuals at distinct
addresses. Separate marginal moment constraints on the large sites can allow a
cheaper visit plan than any unbiased design preserving precision for all responses.
A pair deficit explains the difference. Prices at the remaining individual addresses
need not agree.

The moment reduction follows Lahiri and Mukerjee, Statistica Sinica 10 (2000),
Theorem 1. The marginal bound for a positive count is related to the
Dawson–Sankoff union bound. The costs, attainable pairs and equality cases are
derived here.
-/

/-!
## Visits and pairs of singleton sites in a three-person survey

The first two places are large. Every remaining person lives at a separate
site. A draw is recorded as two loads and a total outside those two sites.
The local constraints fix the marginal first and second moments at each
large site and the first moment outside. They need not fix cross moments.

We keep probabilities scaled by N(N - 1). For a draw of three, the mass
assigned to a triple at a large site is precisely the excess over the
single-site visit bound in the range where loads one and two are optimal.
-/

open Finset

namespace StatLean.ExperimentalDesign.TripleVisits

/-- Population size for a two-site frame augmented by singleton sites. -/
def frameSize (a b r : ℕ) : ℕ := a + b + r

/-- Scale for the masses of load rows. -/
noncomputable def scale (a b r : ℕ) : ℝ :=
  (frameSize a b r : ℝ) * ((frameSize a b r : ℝ) - 1)

/-- The amount lost if joint second moments require site revisits. -/
noncomputable def margin (a b r : ℕ) : ℝ :=
  (a : ℝ) ^ 2 + (b : ℝ) ^ 2 - (a : ℝ) * b - ((r : ℝ) + 1) * (a + (b : ℝ))

/-- Number of unordered pairs in a load, as a real statistic. -/
noncomputable def pairs (i : ℕ) : ℝ := (i : ℝ) * ((i : ℝ) - 1) / 2

/-- Indicator of a load of three. -/
noncomputable def allThree (i : ℕ) : ℝ := if i = 3 then 1 else 0

/-- Indicator of a visit. -/
noncomputable def hit (i : ℕ) : ℝ := if i = 0 then 0 else 1

/-- A single sample visits every person in the last group separately. -/
noncomputable def visits (l : Fin 3 → ℕ) : ℝ := hit (l 0) + hit (l 1) + l 2

/-- A sample has a triple in one of the first two groups. -/
noncomputable def pureVisit (l : Fin 3 → ℕ) : ℝ :=
  allThree (l 0) + allThree (l 1)

/-- Each of the three people is at a different site. -/
noncomputable def spread (l : Fin 3 → ℕ) : ℝ :=
  1 - pairs (l 0) - pairs (l 1) + 2 * pureVisit l

/-- Load restrictions for an actual sample. -/
def Legal (a b r : ℕ) (l : Fin 3 → ℕ) : Prop :=
  l 0 ≤ a ∧ l 1 ≤ b ∧ l 2 ≤ r ∧ l 0 + l 1 + l 2 = 3

/-- Scaled visit cost without the two triple charges. -/
noncomputable def floorCost (a b r : ℕ) : ℝ :=
  3 * scale a b r - 6 * pairs a - 6 * pairs b

variable {Ω : Type*} [Fintype Ω]

/-- The prescribed first and within-place second moments, without any
restriction on the joint probability of visiting two singleton sites. -/
def Calibrated (a b r : ℕ) (P : PMF Ω) (L : Ω → Fin 3 → ℕ) : Prop :=
  (∀ i ∈ P.support, Legal a b r (L i)) ∧
  scale a b r * pmfExpect P (fun i => (L i 0 : ℝ)) =
    3 * a * ((frameSize a b r : ℝ) - 1) ∧
  scale a b r * pmfExpect P (fun i => (L i 1 : ℝ)) =
    3 * b * ((frameSize a b r : ℝ) - 1) ∧
  scale a b r * pmfExpect P (fun i => pairs (L i 0)) = 6 * pairs a ∧
  scale a b r * pmfExpect P (fun i => pairs (L i 1)) = 6 * pairs b

/-- Missing pair mass among the singleton sites. -/
noncomputable def shortfall (a b r : ℕ) (P : PMF Ω) (L : Ω → Fin 3 → ℕ) : ℝ :=
  6 * pairs r - scale a b r * pmfExpect P (fun i => pairs (L i 2))

/-- Scaled probability of a sample coming from one site. -/
noncomputable def surcharge (a b r : ℕ) (P : PMF Ω) (L : Ω → Fin 3 → ℕ) : ℝ :=
  scale a b r * pmfExpect P (fun i => pureVisit (L i))

private lemma one_hit {i : ℕ} (hi : i ≤ 3) :
    hit i = (i : ℝ) - pairs i + allThree i := by
  interval_cases i <;> norm_num [hit, pairs, allThree]

private lemma one_cost {a b r : ℕ} {l : Fin 3 → ℕ} (h : Legal a b r l) :
    visits l = 3 - pairs (l 0) - pairs (l 1) + pureVisit l := by
  have hs := h.2.2.2
  have e : (l 0 : ℝ) + l 1 + l 2 = 3 := by exact_mod_cast hs
  unfold visits pureVisit
  rw [one_hit (show l 0 ≤ 3 by omega), one_hit (show l 1 ≤ 3 by omega)]
  linarith only [e]

private lemma row_bound (x y z : ℕ) (hs : x + y + z = 3) :
    pairs z ≤ 3 * (1 - pairs x - pairs y + 2 * (allThree x + allThree y)) ∧
    (z ≤ 2 → pairs z ≤ 1 - pairs x - pairs y + 2 * (allThree x + allThree y)) := by
  have hx : x ≤ 3 := by omega
  have hy : y ≤ 3 := by omega
  have he : z = 3 - x - y := by omega
  have hxy : x + y ≤ 3 := by omega
  rw [he]
  interval_cases x <;> interval_cases y <;> norm_num at hxy <;> norm_num [pairs, allThree]

private lemma on_support (P : PMF Ω) {f g : Ω → ℝ}
    (le : ∀ i ∈ P.support, f i ≤ g i) : pmfExpect P f ≤ pmfExpect P g := by
  apply sum_le_sum
  intro i _
  by_cases h : P i = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (le i h) ENNReal.toReal_nonneg

variable {a b r : ℕ} {P : PMF Ω} {L : Ω → Fin 3 → ℕ}

/-- The expected bill is an affine function of the one-site mass. -/
lemma cost_identity (h : Calibrated a b r P L) :
    scale a b r * pmfExpect P (fun i => visits (L i)) =
      floorCost a b r + surcharge a b r P L := by
  have he := pmfExpect_congr_on_support P (f := fun i => visits (L i))
    (g := fun i => 3 - pairs (L i 0) - pairs (L i 1) + pureVisit (L i))
    (fun i hi => one_cost (h.1 i hi))
  rw [he, pmfExpect_add, pmfExpect_sub, pmfExpect_sub, pmfExpect_const]
  unfold floorCost surcharge
  linarith only [h.2.2.2.1, h.2.2.2.2]

/-- SRS factorial moments force the excess to count every unit of
probability allocated to a one-site sample. -/
lemma cost_floor (h : Calibrated a b r P L) (hd : 0 < scale a b r) :
    floorCost a b r ≤ scale a b r * pmfExpect P (fun i => visits (L i)) := by
  rw [cost_identity h, le_add_iff_nonneg_right]
  apply mul_nonneg hd.le
  apply pmfExpect_nonneg
  intro i
  unfold pureVisit allThree
  split_ifs <;> norm_num

private lemma spread_formula (h : Calibrated a b r P L) :
    scale a b r * pmfExpect P (fun i => spread (L i)) =
      2 * pairs r - 2 * margin a b r + 2 * surcharge a b r P L := by
  unfold spread surcharge
  rw [pmfExpect_add, pmfExpect_sub, pmfExpect_sub, pmfExpect_const, pmfExpect_smul]
  have he : scale a b r - 6 * pairs a - 6 * pairs b = 2 * pairs r - 2 * margin a b r := by
    unfold scale frameSize pairs margin
    push_cast
    ring
  linarith only [he, h.2.2.2.1, h.2.2.2.2]

/-- Matching local moments and limiting site visits has a sharp cost
in the total inclusion mass of pairs of singleton sites. -/
lemma shortfall_lower (h : Calibrated a b r P L) (hd : 0 < scale a b r) :
    6 * (margin a b r - surcharge a b r P L) ≤ shortfall a b r P L := by
  have hx : pmfExpect P (fun i => pairs (L i 2)) ≤
      pmfExpect P (fun i => 3 * spread (L i)) :=
    on_support P fun i hi => (row_bound _ _ _ (h.1 i hi).2.2.2).1
  rw [pmfExpect_smul] at hx
  unfold shortfall
  linarith only [spread_formula h, mul_le_mul_of_nonneg_left hx hd.le]

/-- When only two singleton sites exist they cannot supply all three
people. This strengthens the lower bound by two units of scaled cost. -/
lemma two_shortfall_lower (h : Calibrated a b 2 P L) (hd : 0 < scale a b 2) :
    2 * (margin a b 2 + 2 - surcharge a b 2 P L) ≤ shortfall a b 2 P L := by
  have hx : pmfExpect P (fun i => pairs (L i 2)) ≤
      pmfExpect P (fun i => spread (L i)) :=
    on_support P fun i hi => (row_bound _ _ _ (h.1 i hi).2.2.2).2 (h.1 i hi).2.2.1
  have ht := spread_formula h
  have hp : pairs 2 = 1 := by norm_num [pairs]
  unfold shortfall
  linarith only [ht, hp, mul_le_mul_of_nonneg_left hx hd.le]

/-- Full precision requires a strictly positive excess when the margin
is positive. The bound makes no assumptions about labeling symmetries. -/
lemma calibrated_lower (h : Calibrated a b r P L) (hd : 0 < scale a b r)
    (hx : shortfall a b r P L = 0) :
    floorCost a b r + margin a b r ≤ scale a b r * pmfExpect P (fun i => visits (L i)) := by
  rw [cost_identity h]
  linarith only [hx, shortfall_lower h hd]

end StatLean.ExperimentalDesign.TripleVisits

/-!
## Attaining the cost and pair-mass tradeoff

A family of seven load rows. The last entry records how many different
singleton sites are visited. The first two sites may have different sizes.
The free variables u and v are scaled masses, not probabilities.
-/

open Finset

namespace StatLean.ExperimentalDesign.TripleVisits

/-- Parameters for an interval of costs, from local optimality to the
least cost compatible with all ordered pairs. -/
def Admissible (a b r : ℕ) (u v : ℝ) : Prop :=
  3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ r ∧ b ≤ a ∧ a ≤ b + r ∧
  0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ margin a b r ∧ margin a b r ≤ pairs r

/-- Each row can be sampled uniformly inside its three groups. -/
def seven : Fin 7 → Fin 3 → ℕ :=
  ![![3, 0, 0], ![0, 3, 0], ![2, 1, 0], ![1, 2, 0],
    ![2, 0, 1], ![0, 2, 1], ![0, 0, 3]]

/-- A scaled allocation with arbitrary division of the extra cost
between the two nonsingleton sites. -/
noncomputable def tickets (a b r : ℕ) (u v : ℝ) : Fin 7 → ℝ :=
  ![u, v, 3 * ((b : ℝ) * ((a : ℝ) + r + 1 - b) + v),
    3 * ((a : ℝ) * ((b : ℝ) + r + 1 - a) + u),
    3 * ((a : ℝ) * r + margin a b r - (u + v)),
    3 * ((b : ℝ) * r + margin a b r - (u + v)),
    2 * pairs r - 2 * (margin a b r - (u + v))]

variable {a b r : ℕ} {u v : ℝ}

/-- The scale is positive on the whole stated parameter range. -/
lemma scale_pos (ha : 3 ≤ a) (b r : ℕ) : 0 < scale a b r := by
  have hn : 1 < frameSize a b r := by unfold frameSize; omega
  have hn' : (1 : ℝ) < frameSize a b r := by exact_mod_cast hn
  exact mul_pos (lt_trans zero_lt_one hn') (sub_pos.mpr hn')

/-- Every row is a possible draw, including the case of zero mass. -/
lemma seven_legal (ha : 3 ≤ a) (hb : 3 ≤ b) (hr : 3 ≤ r) (i : Fin 7) :
    Legal a b r (seven i) := by
  fin_cases i <;> norm_num [Legal, seven] <;> omega

private lemma tickets_nonneg (h : Admissible a b r u v) (i : Fin 7) :
    0 ≤ tickets a b r u v i := by
  obtain ⟨_, _, _, hba, hab, hu, hv, ht, hf⟩ := h
  have h₁ : (b : ℝ) ≤ a := by exact_mod_cast hba
  have h₂ : (a : ℝ) ≤ (b : ℝ) + r := by exact_mod_cast hab
  have h₃ : 0 ≤ (a : ℝ) + r + 1 - b := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have h₄ : 0 ≤ (b : ℝ) + r + 1 - a := by linarith
  have h₅ : 0 ≤ (a : ℝ) * r + margin a b r - (u + v) :=
    sub_nonneg.mpr (ht.trans (le_add_of_nonneg_left (by positivity)))
  have h₆ : 0 ≤ (b : ℝ) * r + margin a b r - (u + v) :=
    sub_nonneg.mpr (ht.trans (le_add_of_nonneg_left (by positivity)))
  have h₇ : 0 ≤ 2 * pairs r - 2 * (margin a b r - (u + v)) := by linarith
  have h₈ : (0 : ℝ) ≤ 3 := by norm_num
  fin_cases i
  · exact hu
  · exact hv
  · exact mul_nonneg h₈ (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h₃) hv)
  · exact mul_nonneg h₈ (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h₄) hu)
  · exact mul_nonneg h₈ h₅
  · exact mul_nonneg h₈ h₆
  exact h₇

private lemma ticket_total (a b r : ℕ) (u v : ℝ) :
    ∑ i, tickets a b r u v i = scale a b r := by
  norm_num [Fin.sum_univ_succ, tickets, scale, frameSize, margin, pairs]
  ring

/-- The load law has no dependence on unobserved responses. -/
noncomputable def sevenLaw (h : Admissible a b r u v) : PMF (Fin 7) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (tickets a b r u v i / scale a b r)) (by
    have hd := scale_pos h.1 b r
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      div_nonneg (tickets_nonneg h i) hd.le)]
    rw [← sum_div, ticket_total, div_self hd.ne', ENNReal.ofReal_one])

/-- The scaled expectation of an arbitrary test function on the rows. -/
lemma seven_expect (h : Admissible a b r u v) (f : Fin 7 → ℝ) :
    scale a b r * pmfExpect (sevenLaw h) f = ∑ i, tickets a b r u v i * f i := by
  have hd := scale_pos h.1 b r
  unfold pmfExpect
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sevenLaw, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (tickets_nonneg h i) hd.le)]
  field_simp

/-- The same law retains local moments for every permitted budget. -/
lemma seven_calibrated (h : Admissible a b r u v) :
    Calibrated a b r (sevenLaw h) seven := by
  refine ⟨fun i _ => seven_legal h.1 h.2.1 h.2.2.1 i, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [seven_expect]
    norm_num [Fin.sum_univ_succ, tickets, seven, margin, frameSize, pairs]
    ring

/-- The two free parameters are the scaled probabilities of pure samples. -/
lemma seven_surcharge (h : Admissible a b r u v) :
    surcharge a b r (sevenLaw h) seven = u + v := by
  rw [surcharge, seven_expect]
  norm_num [Fin.sum_univ_succ, tickets, seven, pureVisit, allThree]

/-- The deviation of the outside second moment attains the lower bound. -/
lemma seven_shortfall (h : Admissible a b r u v) :
    shortfall a b r (sevenLaw h) seven = 6 * (margin a b r - (u + v)) := by
  rw [shortfall, seven_expect]
  norm_num [Fin.sum_univ_succ, tickets, seven, pairs]
  ring

/-- Optimal aggregate two-person inclusion mass for a given visit budget.
The competitors may have any finite number of rows. -/
lemma least_pair_shortfall (h : Admissible a b r u v) :
    IsLeast {s : ℝ | ∃ (n : ℕ) (P : PMF (Fin n)) (L : Fin n → Fin 3 → ℕ),
      Calibrated a b r P L ∧
      scale a b r * pmfExpect P (fun i => visits (L i)) ≤ floorCost a b r + (u + v) ∧
      shortfall a b r P L = s} (6 * (margin a b r - (u + v))) := by
  have hc := seven_calibrated h
  refine ⟨⟨7, sevenLaw h, seven, hc, ?_, seven_shortfall h⟩, ?_⟩
  · rw [cost_identity hc, seven_surcharge h]
  rintro _ ⟨n, P, L, he, hw, rfl⟩
  rw [cost_identity he] at hw
  linarith only [hw, shortfall_lower he (scale_pos h.1 b r)]

/-- A concrete infinite family for which the optimal local visit bound
is compatible with the sample size, but incompatible with the cross pairs. -/
lemma equal_sites_family (r : ℕ) (hr : 6 ≤ r) :
    Admissible (2 * r + 3) (2 * r + 3) r 0 0 ∧
      margin (2 * r + 3) (2 * r + 3) r = 2 * (r : ℝ) + 3 := by
  have hm : margin (2 * r + 3) (2 * r + 3) r = 2 * (r : ℝ) + 3 := by
    unfold margin
    push_cast
    ring
  refine ⟨⟨by omega, by omega, by omega, le_rfl, by omega, le_rfl, le_rfl, ?_, ?_⟩, hm⟩
  · rw [hm, zero_add]
    positivity
  rw [hm, pairs]
  have hs : (6 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (r : ℝ) + 1 by positivity)]

end StatLean.ExperimentalDesign.TripleVisits

/-!
## Three groups determine their own cross moments

At fixed size the joint second moments of three counts follow from their
individual first and second moments. Here the third count is the number
drawn from the singleton locations collectively. This is a bridge to actual
unbiased sample means and their variance on all finite populations.
-/

open Finset

namespace StatLean.ExperimentalDesign.TripleVisits

open SiteSampling

/-- The two large locations and the collection of singletons. -/
def sizes (a b r : ℕ) : Fin 3 → ℕ := ![a, b, r]

variable {Ω : Type*} [Fintype Ω] {a b r : ℕ} {P : PMF Ω} {L : Ω → Fin 3 → ℕ}

/-- For a law with the local moments, the first moment of the third
group is automatic because every sample has size three. -/
lemma group_means (h : Calibrated a b r P L) (j : Fin 3) :
    scale a b r * pmfExpect P (fun i => (L i j : ℝ)) =
      3 * sizes a b r j * ((frameSize a b r : ℝ) - 1) := by
  fin_cases j
  · exact h.2.1
  · exact h.2.2.1
  have hs : pmfExpect P (fun i => (L i 0 : ℝ) + L i 1 + L i 2) = 3 := by
    calc
      _ = pmfExpect P (fun _ => 3) := by
        apply pmfExpect_congr_on_support
        intro i hi
        exact_mod_cast (h.1 i hi).2.2.2
      _ = _ := pmfExpect_const _ _
  rw [pmfExpect_add, pmfExpect_add] at hs
  change scale a b r * pmfExpect P (fun i => (L i 2 : ℝ)) =
    3 * r * ((frameSize a b r : ℝ) - 1)
  have he : 3 * scale a b r = 3 * ((a : ℝ) + b + r) * ((frameSize a b r : ℝ) - 1) := by
    unfold scale frameSize
    push_cast
    ring
  linarith only [h.2.1, h.2.2.1, congrArg (fun x => scale a b r * x) hs, he]

/-- The three diagonal pair totals, in units of unordered pairs. -/
lemma group_pairs (h : Calibrated a b r P L) (zero : shortfall a b r P L = 0) (j : Fin 3) :
    scale a b r * pmfExpect P (fun i => pairs (L i j)) = 6 * pairs (sizes a b r j) := by
  fin_cases j
  · exact h.2.2.2.1
  · exact h.2.2.2.2
  exact (sub_eq_zero.mp zero).symm

private lemma cross_identity (x y z : ℕ) (h : x + y + z = 3) :
    (x : ℝ) * y = 3 - 2 * z + pairs z - pairs x - pairs y := by
  have he : (z : ℝ) = 3 - x - y := by
    have hs : (x : ℝ) + y + z = 3 := by exact_mod_cast h
    linarith
  unfold pairs
  rw [he]
  ring

private lemma group_cross (h : Calibrated a b r P L) (zero : shortfall a b r P L = 0)
    (i j k : Fin 3) (hs : ∀ l : Fin 3 → ℕ, l i + l j + l k = l 0 + l 1 + l 2) :
    scale a b r * pmfExpect P (fun w => (L w i : ℝ) * L w j) =
      6 * (sizes a b r i : ℝ) * sizes a b r j := by
  have he := pmfExpect_congr_on_support P
    (f := fun w => (L w i : ℝ) * L w j)
    (g := fun w => 3 - 2 * (L w k : ℝ) + pairs (L w k) - pairs (L w i) - pairs (L w j))
    (fun w hw => cross_identity _ _ _ ((hs (L w)).trans (h.1 w hw).2.2.2))
  rw [he, pmfExpect_sub, pmfExpect_sub, pmfExpect_add, pmfExpect_sub,
    pmfExpect_const, pmfExpect_smul]
  have size : (frameSize a b r : ℝ) = (sizes a b r i : ℝ) + sizes a b r j + sizes a b r k := by
    have hu : frameSize a b r = sizes a b r i + sizes a b r j + sizes a b r k :=
      (hs (sizes a b r)).symm
    exact_mod_cast hu
  have idn : 3 * scale a b r - 2 * (3 * (sizes a b r k : ℝ) *
      ((frameSize a b r : ℝ) - 1)) + 6 * pairs (sizes a b r k) -
      6 * pairs (sizes a b r i) - 6 * pairs (sizes a b r j) =
      6 * (sizes a b r i : ℝ) * sizes a b r j := by
    unfold scale pairs
    rw [size]
    ring
  linarith only [idn, group_means h k, group_pairs h zero i,
    group_pairs h zero j, group_pairs h zero k]

private lemma off_diag_total (h : Calibrated a b r P L) (zero : shortfall a b r P L = 0)
    (i j : Fin 3) (hne : i ≠ j) :
    scale a b r * pmfExpect P (fun w => (L w i : ℝ) * L w j) =
      6 * (sizes a b r i : ℝ) * sizes a b r j := by
  have he : ∃ k : Fin 3, ∀ l : Fin 3 → ℕ, l i + l j + l k = l 0 + l 1 + l 2 := by
    have labels : ∀ p q : Fin 3, p ≠ q → ∃ k : Fin 3,
        ({p, q, k} : Finset (Fin 3)) = univ ∧ p ≠ k ∧ q ≠ k := by decide
    obtain ⟨k, he, hi, hj⟩ := labels i j hne
    refine ⟨k, fun l => ?_⟩
    have hn : i ∉ ({j, k} : Finset (Fin 3)) := by simp [hi, hne]
    rw [← Fin.sum_univ_three, ← he, sum_insert hn, sum_pair hj, add_assoc]
  obtain ⟨k, hk⟩ := he
  exact group_cross h zero i j k hk

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
private lemma first_eq (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (ha : 3 ≤ a) (j : Fin 3) :
    scale a b r * (#(frame c j) * firstRate U 3) =
      3 * sizes a b r j * ((frameSize a b r : ℝ) - 1) := by
  have hn : 0 < frameSize a b r := by unfold frameSize; omega
  have hz : (frameSize a b r : ℝ) ≠ 0 := by positivity
  rw [hc, firstRate, hN, scale]
  push_cast
  field_simp

omit [DecidableEq U] in
private lemma second_eq (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (hd : 0 < scale a b r)
    (i j : Fin 3) :
    scale a b r * (#(frame c i) * ((#(frame c j) : ℝ) - if i = j then 1 else 0) *
      secondRate U 3) =
      6 * (sizes a b r i : ℝ) * ((sizes a b r j : ℝ) - if i = j then 1 else 0) := by
  have he : secondRate U 3 = 6 / scale a b r := by norm_num [secondRate, hN, scale]
  rw [hc, hc, he]
  field_simp

omit [DecidableEq U] in
/-- Full first and paired inclusion requirements follow from the
local moment equations and the one remaining scalar restriction. -/
lemma matches_of_zero (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (ha : 3 ≤ a)
    (h : Calibrated a b r P L) (zero : shortfall a b r P L = 0) :
    Matches c 3 P L := by
  have hd := scale_pos ha b r
  constructor
  · intro j
    apply mul_left_cancel₀ hd.ne'
    exact (group_means h j).trans (first_eq c hN hc ha j).symm
  intro i j
  apply mul_left_cancel₀ hd.ne'
  rw [second_eq c hN hc hd]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hp := group_pairs h zero i
    have hw (x : ℕ) : pairs x = 2⁻¹ * ((x : ℝ) * ((x : ℝ) - 1)) := by
      unfold pairs
      ring
    simp_rw [hw, pmfExpect_smul] at hp
    linarith only [hp]
  simp only [ite_eq_right hij, sub_zero]
  exact off_diag_total h zero i j hij

omit [DecidableEq U] in
private lemma scaled_pair (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (hd : 0 < scale a b r) (h : Matches c 3 P L)
    (j : Fin 3) :
    scale a b r * pmfExpect P (fun i => pairs (L i j)) = 6 * pairs (sizes a b r j) := by
  have hw (x : ℕ) : pairs x = 2⁻¹ * ((x : ℝ) * ((x : ℝ) - 1)) := by unfold pairs; ring
  have hp := second_eq c hN hc hd j j
  rw [← h.2 j j] at hp
  simp only [ite_true] at hp
  simp_rw [hw, pmfExpect_smul]
  linarith only [hp]

/-- Forward direction from arbitrary, possibly asymmetric, unit sampling. -/
lemma of_full_precision (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (hd : 0 < scale a b r) (ha : 3 ≤ a)
    (D : SamplingDesign U) (hm : 3 ≤ Fintype.card U)
    (hs : HasSampleSize D 3) (hp : PreservesSRS D 3 hm) :
    Calibrated a b r D (counts c) ∧ shortfall a b r D (counts c) = 0 := by
  have h := matches_of_preservesSRS c hm (by decide) hs hp
  have hf (j : Fin 3) : scale a b r * pmfExpect D (fun s => (counts c s j : ℝ)) =
      3 * sizes a b r j * ((frameSize a b r : ℝ) - 1) := by
    rw [h.1]
    exact first_eq c hN hc ha j
  have g := scaled_pair c hN hc hd h
  refine ⟨⟨?_, hf 0, hf 1, g 0, g 1⟩, sub_eq_zero.mpr (g 2).symm⟩
  intro s ss
  have hs' : counts c s ∈ profiles c 3 :=
    mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hs s ss⟩)
  obtain ⟨le, tot⟩ := (mem_profiles_iff c 3 _).mp hs'
  simp_rw [hc] at le
  refine ⟨le 0, le 1, le 2, ?_⟩
  simpa [Fin.sum_univ_succ, add_assoc] using tot

/-- A calibrated load law with the required outside moment has an exact
fixed-size implementation by sampling uniformly in each group. -/
lemma implement (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (ha : 3 ≤ a)
    (hm : 3 ≤ Fintype.card U) (legal : ∀ i, Legal a b r (L i))
    (h : Calibrated a b r P L) (zero : shortfall a b r P L = 0) :
    ∃ D : SamplingDesign U, HasSampleSize D 3 ∧ PreservesSRS D 3 hm ∧
      ∀ f : (Fin 3 → ℕ) → ℝ, pmfExpect D (fun s => f (counts c s)) =
        pmfExpect P (fun i => f (L i)) := by
  let F : Ω → ↥(profiles c 3) := fun i => ⟨L i, by
    rw [mem_profiles_iff]
    obtain ⟨hl, hq, hz, ht⟩ := legal i
    constructor
    · intro j
      rw [hc]
      fin_cases j
      · exact hl
      · exact hq
      · exact hz
    simpa [Fin.sum_univ_succ, add_assoc] using ht⟩
  have hx : Matches c 3 (P.map F) Subtype.val := by
    have g := matches_of_zero c hN hc ha h zero
    constructor
    · intro i
      rw [pmfExpect_map]
      exact g.1 i
    intro i j
    rw [pmfExpect_map]
    exact g.2 i j
  obtain ⟨D, hs, hd, law⟩ := (implementation_iff hm (by decide) (P.map F)).mpr hx
  refine ⟨D, hs, hd, fun f => ?_⟩
  rw [law f, pmfExpect_map]

end StatLean.ExperimentalDesign.TripleVisits

/-!
## Implementing the sharp visit bound

For three people sampled from two large sites and a collection of
single-person sites, some optimal marginal laws have no implementable
coupling preserving the variance of the sample mean for every population.
We contrast the attainable local and full optima, and give a family
with arbitrarily many locations.
-/

namespace StatLean.ExperimentalDesign.TripleVisits

open SiteSampling

variable {U : Type*} [Fintype U] [DecidableEq U] {a b r : ℕ}

/-- The local optimum is attained by a legal constant-sum load law. -/
lemma least_local_visits (h : Admissible a b r 0 0) :
    IsLeast {z : ℝ | ∃ (n : ℕ) (P : PMF (Fin n)) (L : Fin n → Fin 3 → ℕ),
      Calibrated a b r P L ∧ pmfExpect P (fun i => visits (L i)) = z}
      (floorCost a b r / scale a b r) := by
  have hd := scale_pos h.1 b r
  refine ⟨⟨7, sevenLaw h, seven, seven_calibrated h, ?_⟩, ?_⟩
  · rw [eq_div_iff hd.ne', mul_comm, cost_identity (seven_calibrated h),
      seven_surcharge h, zero_add, add_zero]
  rintro _ ⟨n, P, L, hL, rfl⟩
  rw [div_le_iff₀ hd, mul_comm]
  exact cost_floor hL hd

/-- For the endpoint law, give the entire one-site charge to the
first location. Its division between the two locations is immaterial
when only their total number of visits is charged. -/
lemma endpoint (h : Admissible a b r 0 0) :
    Admissible a b r (margin a b r) 0 := by
  obtain ⟨ha, hb, hr, hba, hab, _, _, ht, hf⟩ := h
  rw [zero_add] at ht
  exact ⟨ha, hb, hr, hba, hab, ht, le_rfl, (add_zero _).le, hf⟩

/-- Each permitted division at full precision has a fixed-size
implementation with the given probability of a visit to just one site. -/
lemma realize_seven (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, (frame c j).card = sizes a b r j) (hm : 3 ≤ Fintype.card U)
    {u v : ℝ} (h : Admissible a b r u v) (ht : u + v = margin a b r) :
    ∃ D : SamplingDesign U, HasSampleSize D 3 ∧ PreservesSRS D 3 hm ∧
      scale a b r * pmfExpect D (fun s => visits (counts c s)) = floorCost a b r + margin a b r ∧
      scale a b r * pmfExpect D (fun s => allThree (counts c s 0)) = u ∧
      scale a b r * pmfExpect D (fun s => allThree (counts c s 1)) = v := by
  have ag := seven_calibrated h
  have zero := seven_shortfall h
  rw [ht, sub_self, mul_zero] at zero
  obtain ⟨D, hs, hp, law⟩ := implement c hN hc h.1 hm
    (seven_legal h.1 h.2.1 h.2.2.1) ag zero
  refine ⟨D, hs, hp, ?_, ?_, ?_⟩
  · rw [law visits, cost_identity ag, seven_surcharge h, ht]
  · rw [law (fun l => allThree (l 0)), seven_expect]
    norm_num [Fin.sum_univ_succ, tickets, seven, allThree]
  rw [law (fun l => allThree (l 1)), seven_expect]
  norm_num [Fin.sum_univ_succ, tickets, seven, allThree]

/-- Minimum expected visits over all legal statistical designs on
the labeled population, with unbiasedness and precision for all responses. -/
lemma least_full_visits (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, (frame c j).card = sizes a b r j) (hm : 3 ≤ Fintype.card U)
    (h : Admissible a b r 0 0) :
    IsLeast {z : ℝ | ∃ D : SamplingDesign U, HasSampleSize D 3 ∧ PreservesSRS D 3 hm ∧
      pmfExpect D (fun s => visits (counts c s)) = z}
      ((floorCost a b r + margin a b r) / scale a b r) := by
  have hd := scale_pos h.1 b r
  obtain ⟨D, hs, hp, he, _⟩ := realize_seven c hN hc hm (endpoint h) (add_zero _)
  refine ⟨⟨D, hs, hp, ?_⟩, ?_⟩
  · rwa [eq_div_iff hd.ne', mul_comm]
  rintro _ ⟨Q, hq, hw, rfl⟩
  obtain ⟨ag, hx⟩ := of_full_precision c hN hc hd h.1 Q hm hq hw
  rw [div_le_iff₀ hd, mul_comm]
  exact calibrated_lower ag hd hx

/-- The gap is strict for each frame in the indicated infinite family.
This does not rely on the symmetry of the competing design. -/
theorem strict_visit_gap (r : ℕ) (hr : 6 ≤ r) (c : U → Fin 3)
    (hN : Fintype.card U = frameSize (2 * r + 3) (2 * r + 3) r)
    (hc : ∀ j, (frame c j).card = sizes (2 * r + 3) (2 * r + 3) r j)
    (hm : 3 ≤ Fintype.card U) :
    ∃ x y : ℝ,
      IsLeast {z : ℝ | ∃ (n : ℕ) (P : PMF (Fin n)) (L : Fin n → Fin 3 → ℕ),
        Calibrated (2 * r + 3) (2 * r + 3) r P L ∧ pmfExpect P (fun i => visits (L i)) = z} x ∧
      IsLeast {z : ℝ | ∃ D : SamplingDesign U, HasSampleSize D 3 ∧ PreservesSRS D 3 hm ∧
        pmfExpect D (fun s => visits (counts c s)) = z} y ∧
      x < y ∧ y - x = (2 * (r : ℝ) + 3) / scale (2 * r + 3) (2 * r + 3) r := by
  obtain ⟨h, he⟩ := equal_sites_family r hr
  refine ⟨_, _, least_local_visits h, least_full_visits c hN hc hm h, ?_, ?_⟩
  · apply (div_lt_div_iff_of_pos_right (scale_pos h.1 _ _)).mpr
    rw [he]
    exact lt_add_of_pos_right _ (by positivity)
  rw [← sub_div, add_sub_cancel_left, he]

end StatLean.ExperimentalDesign.TripleVisits

/-!
## A gap on four sites with fourteen people

For two workplaces of six people and two single workers at distinct
addresses, draw three different people. Matching the two workplace
moments and the total sample size permits 183/91 visits on average.
Uniform precision of the sample mean requires 184/91 visits. This section
also gives the exact best pair shortfall at every intermediate cost.
-/

open Finset

namespace StatLean.ExperimentalDesign.TripleVisits

open SiteSampling

/-- Eight possible load rows, grouping the two singleton sites together. -/
def eight : Fin 8 → Fin 3 → ℕ :=
  ![![3, 0, 0], ![0, 3, 0], ![1, 0, 2], ![0, 1, 2],
    ![2, 1, 0], ![1, 2, 0], ![2, 0, 1], ![0, 2, 1]]

/-- Division of pure mass and division of the mass seeing both singletons. -/
def Split (u v f g : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 2 ∧ 0 ≤ f ∧ 0 ≤ g ∧ f + g = 2 + 2 * (u + v)

/-- Integer-scale load probabilities, allowed to vary continuously. -/
noncomputable def entries (u v f g : ℝ) : Fin 8 → ℝ :=
  ![u, v, f, g, 52 + (u + v) - 3 * u + f, 52 + (u + v) - 3 * v + g,
    38 - (u + v) - f, 38 - (u + v) - g]

variable {u v f g : ℝ}

private lemma entries_nonneg (h : Split u v f g) (i : Fin 8) :
    0 ≤ entries u v f g i := by
  obtain ⟨hu, hv, ht, hf, hg, he⟩ := h
  fin_cases i <;> norm_num [entries] <;> linarith

private lemma entries_sum (h : Split u v f g) : ∑ i, entries u v f g i = 182 := by
  norm_num [Fin.sum_univ_succ, entries]
  linarith only [h.2.2.2.2.2]

/-- The eight-row law is normalized by the same 182 as pair probabilities. -/
noncomputable def eightLaw (h : Split u v f g) : PMF (Fin 8) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (entries u v f g i / 182)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      div_nonneg (entries_nonneg h i) (by norm_num))]
    rw [← sum_div, entries_sum h, div_self (by norm_num : (182 : ℝ) ≠ 0),
      ENNReal.ofReal_one])

/-- All rows are possible as sample counts. -/
lemma eight_legal (i : Fin 8) : Legal 6 6 2 (eight i) := by
  fin_cases i <;> norm_num [Legal, eight]

/-- Any statistic of the loads can be checked by summing just eight terms. -/
lemma eight_expect (h : Split u v f g) (w : Fin 8 → ℝ) :
    scale 6 6 2 * pmfExpect (eightLaw h) w = ∑ i, entries u v f g i * w i := by
  unfold pmfExpect
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [eightLaw, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (entries_nonneg h i) (by norm_num))]
  norm_num [scale, frameSize]
  ring

/-- All four single-site moment constraints hold along the segment. -/
lemma eight_calibrated (h : Split u v f g) :
    Calibrated 6 6 2 (eightLaw h) eight := by
  refine ⟨fun i _ => eight_legal i, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [eight_expect]
    norm_num [Fin.sum_univ_succ, entries, eight, frameSize, pairs]
  all_goals linarith only [h.2.2.2.2.2]

/-- The first two rows are the pure samples. -/
lemma eight_surcharge (h : Split u v f g) :
    surcharge 6 6 2 (eightLaw h) eight = u + v := by
  rw [surcharge, eight_expect]
  norm_num [Fin.sum_univ_succ, entries, eight, pureVisit, allThree]

/-- Matching the singleton pair requires two more units of scaled cost. -/
lemma eight_shortfall (h : Split u v f g) :
    shortfall 6 6 2 (eightLaw h) eight = 4 - 2 * (u + v) := by
  rw [shortfall, eight_expect]
  norm_num [Fin.sum_univ_succ, entries, eight, pairs]
  linarith only [h.2.2.2.2.2]

private lemma cost14 : floorCost 6 6 2 = 366 := by
  norm_num [floorCost, pairs, scale, frameSize]

private lemma scale14 : scale 6 6 2 = 182 := by norm_num [scale, frameSize]

private lemma lower14 {Ω : Type*} [Fintype Ω] {P : PMF Ω} {L : Ω → Fin 3 → ℕ}
    (h : Calibrated 6 6 2 P L) :
    4 - 2 * surcharge 6 6 2 P L ≤ shortfall 6 6 2 P L := by
  have bound := two_shortfall_lower h (scale_pos (by decide) _ _)
  norm_num [margin] at bound
  linarith only [bound]

/-- Sharp singleton-pair loss at a fixed bound on expected visits.
The lower bound makes no exchangeability assumption. -/
theorem four_sites_frontier {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    IsLeast {s : ℝ | ∃ (n : ℕ) (P : PMF (Fin n)) (L : Fin n → Fin 3 → ℕ),
      Calibrated 6 6 2 P L ∧
      182 * pmfExpect P (fun i => visits (L i)) ≤ 366 + t ∧
      shortfall 6 6 2 P L = s} (4 - 2 * t) := by
  have h : Split t 0 (2 + 2 * t) 0 := by
    unfold Split
    exact ⟨ht, le_rfl, by linarith, by positivity, le_rfl, by ring⟩
  have hc := eight_calibrated h
  refine ⟨⟨8, eightLaw h, eight, hc, ?_, ?_⟩, ?_⟩
  · rw [← scale14, cost_identity hc, cost14, eight_surcharge h, add_zero]
  · rw [eight_shortfall h, add_zero]
  rintro _ ⟨n, P, L, he, hw, rfl⟩
  rw [← scale14, cost_identity he, cost14] at hw
  linarith only [hw, lower14 he]

/-- The optimum without cross-site restrictions. -/
theorem four_sites_local :
    IsLeast {z : ℝ | ∃ (n : ℕ) (P : PMF (Fin n)) (L : Fin n → Fin 3 → ℕ),
      Calibrated 6 6 2 P L ∧ pmfExpect P (fun i => visits (L i)) = z}
      (183 / 91) := by
  have h : Split 0 0 1 1 := by norm_num [Split]
  have hc := eight_calibrated h
  refine ⟨⟨8, eightLaw h, eight, hc, ?_⟩, ?_⟩
  · have e := cost_identity hc
    rw [scale14, cost14, eight_surcharge h] at e
    linarith only [e]
  rintro _ ⟨n, P, L, he, rfl⟩
  have e := cost_floor he (scale_pos (by decide) _ _)
  rw [cost14, scale14] at e
  linarith only [e]

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- At full precision every indicated split is realized by an actual
size-three design on a population of fourteen labeled people. -/
lemma realize_eight (c : U → Fin 3) (hN : Fintype.card U = frameSize 6 6 2)
    (hc : ∀ j, (frame c j).card = sizes 6 6 2 j) (hm : 3 ≤ Fintype.card U)
    (h : Split u v f g) (ht : u + v = 2) :
    ∃ D : SamplingDesign U, HasSampleSize D 3 ∧ PreservesSRS D 3 hm ∧
      pmfExpect D (fun s => visits (counts c s)) = 184 / 91 ∧
      scale 6 6 2 * pmfExpect D (fun s => allThree (counts c s 0)) = u ∧
      scale 6 6 2 * pmfExpect D (fun s => allThree (counts c s 1)) = v := by
  have ag := eight_calibrated h
  have zero := eight_shortfall h
  rw [ht] at zero
  norm_num at zero
  obtain ⟨D, hs, hp, law⟩ := implement c hN hc (by decide) hm eight_legal ag zero
  refine ⟨D, hs, hp, ?_, ?_, ?_⟩
  · rw [law visits]
    have e := cost_identity ag
    rw [scale14, cost14, eight_surcharge h, ht] at e
    linarith only [e]
  · rw [law (fun l => allThree (l 0)), eight_expect]
    norm_num [Fin.sum_univ_succ, entries, eight, allThree]
  rw [law (fun l => allThree (l 1)), eight_expect]
  norm_num [Fin.sum_univ_succ, entries, eight, allThree]

/-- Minimum visits with the all-response variance guarantee. -/
theorem four_sites_full (c : U → Fin 3) (hN : Fintype.card U = frameSize 6 6 2)
    (hc : ∀ j, (frame c j).card = sizes 6 6 2 j) (hm : 3 ≤ Fintype.card U) :
    IsLeast {z : ℝ | ∃ D : SamplingDesign U, HasSampleSize D 3 ∧ PreservesSRS D 3 hm ∧
      pmfExpect D (fun s => visits (counts c s)) = z} (184 / 91) := by
  have h : Split 1 1 3 3 := by norm_num [Split]
  obtain ⟨D, hs, hp, he, _⟩ := realize_eight c hN hc hm h (by norm_num)
  refine ⟨⟨D, hs, hp, he⟩, ?_⟩
  rintro _ ⟨Q, hq, hw, rfl⟩
  obtain ⟨ag, hx⟩ := of_full_precision c hN hc (scale_pos (by decide) _ _) (by decide)
    Q hm hq hw
  have e := cost_identity ag
  rw [scale14, cost14] at e
  linarith only [e, hx, lower14 ag]

end StatLean.ExperimentalDesign.TripleVisits

/-!
## Visit prices and the sharp cost under uniform precision

The two large sites have separate nonnegative prices. Every person in
the residual group works at a distinct address with an individual fee.
The extra expected charge can be placed entirely on a cheaper site.
The equality test below includes zero or tied prices.
-/

open Finset

namespace StatLean.ExperimentalDesign.TripleVisits

open SiteSampling

variable {U : Type*} [Fintype U] [DecidableEq U] {a b r : ℕ}

/-- Scaled pure mass for one particular site. -/
noncomputable def pureMass (a b r : ℕ) (c : U → Fin 3) (D : SamplingDesign U)
    (j : Fin 3) : ℝ :=
  scale a b r * pmfExpect D (fun s => allThree (counts c s j))

/-- A lower bound and the availability of every way of splitting its mass. -/
def SharpCharge (a b r : ℕ) (c : U → Fin 3) (hm : 3 ≤ Fintype.card U) (k : ℝ) : Prop :=
  0 ≤ k ∧
  (∀ D : SamplingDesign U, HasSampleSize D 3 → PreservesSRS D 3 hm →
    k ≤ pureMass a b r c D 0 + pureMass a b r c D 1) ∧
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = k →
    ∃ D : SamplingDesign U, HasSampleSize D 3 ∧ PreservesSRS D 3 hm ∧
      pureMass a b r c D 0 = u ∧ pureMass a b r c D 1 = v

omit [DecidableEq U] in
private lemma mass_sum (a b r : ℕ) (c : U → Fin 3) (D : SamplingDesign U) :
    pureMass a b r c D 0 + pureMass a b r c D 1 = surcharge a b r D (counts c) := by
  unfold surcharge pureVisit pureMass
  rw [pmfExpect_add, mul_add]

/-- All divisions of the excess are available on the seven-row family. -/
lemma sharp_seven (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (hm : 3 ≤ Fintype.card U)
    (h : Admissible a b r 0 0) : SharpCharge a b r c hm (margin a b r) := by
  have hd := scale_pos h.1 b r
  refine ⟨(endpoint h).2.2.2.2.2.1, ?_, ?_⟩
  · intro D hs hp
    obtain ⟨ag, hx⟩ := of_full_precision c hN hc hd h.1 D hm hs hp
    rw [mass_sum]
    linarith only [hx, shortfall_lower ag hd]
  intro u v hu hv he
  obtain ⟨ha, hb, hr, hba, hab, _, _, _, hf⟩ := h
  have ht : Admissible a b r u v := ⟨ha, hb, hr, hba, hab, hu, hv, he.le, hf⟩
  obtain ⟨D, hs, hp, _, h₁, h₂⟩ := realize_seven c hN hc hm ht he
  exact ⟨D, hs, hp, h₁, h₂⟩

/-- The four-site example also permits any division of the mass. -/
lemma sharp_eight (c : U → Fin 3) (hN : Fintype.card U = frameSize 6 6 2)
    (hc : ∀ j, #(frame c j) = sizes 6 6 2 j) (hm : 3 ≤ Fintype.card U) :
    SharpCharge 6 6 2 c hm 2 := by
  have hd : 0 < scale 6 6 2 := scale_pos (by decide) _ _
  refine ⟨by norm_num, ?_, ?_⟩
  · intro D hs hp
    obtain ⟨ag, hx⟩ := of_full_precision c hN hc hd (by decide) D hm hs hp
    rw [mass_sum]
    have hl := two_shortfall_lower ag hd
    norm_num [margin] at hl
    linarith only [hx, hl]
  intro u v hu hv he
  have ht : Split u v 3 3 := ⟨hu, hv, he.le, by norm_num, by norm_num, by rw [he]; norm_num⟩
  obtain ⟨D, hs, hp, _, h₁, h₂⟩ := realize_eight c hN hc hm ht he
  exact ⟨D, hs, hp, h₁, h₂⟩

/-- Actual charge on one sample. Each address is billed at most once. -/
noncomputable def bill (c : U → Fin 3) (p q : ℝ) (w : U → ℝ) (s : Finset U) : ℝ :=
  p * hit (counts c s 0) + q * hit (counts c s 1) +
    ∑ i ∈ frame c 2, w i * inclusionIndicator i s

/-- The part of the expected charge fixed by all one-site moments. -/
noncomputable def fixedBill (a b r : ℕ) (c : U → Fin 3) (p q : ℝ) (w : U → ℝ) : ℝ :=
  (p * (3 * a * ((frameSize a b r : ℝ) - a)) +
    q * (3 * b * ((frameSize a b r : ℝ) - b))) / scale a b r +
    ∑ i ∈ frame c 2, w i * ((3 : ℝ) / Fintype.card U)

private lemma hit_identity {i : ℕ} (hi : i ≤ 3) :
    hit i = (i : ℝ) - pairs i + allThree i := by
  interval_cases i <;> norm_num [hit, pairs, allThree]

private lemma charge_identity (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (ha : 3 ≤ a) (hm : 3 ≤ Fintype.card U)
    (D : SamplingDesign U) (hs : HasSampleSize D 3) (hp : PreservesSRS D 3 hm)
    (p q : ℝ) (w : U → ℝ) :
    pmfExpect D (bill c p q w) = fixedBill a b r c p q w +
      (p * pureMass a b r c D 0 + q * pureMass a b r c D 1) / scale a b r := by
  have hd := scale_pos ha b r
  obtain ⟨ag, _⟩ := of_full_precision c hN hc hd ha D hm hs hp
  have e (j : Fin 3)
      (h : scale a b r * pmfExpect D (fun s => pairs (counts c s j)) =
        6 * pairs (sizes a b r j)) :
      scale a b r * pmfExpect D (fun s => hit (counts c s j)) =
        3 * sizes a b r j * ((frameSize a b r : ℝ) - sizes a b r j) +
          pureMass a b r c D j := by
    have ht : pmfExpect D (fun s => hit (counts c s j)) =
        pmfExpect D (fun s => (counts c s j : ℝ) - pairs (counts c s j) +
          allThree (counts c s j)) := by
      apply pmfExpect_congr_on_support
      intro s hD
      apply hit_identity
      have hsum := (ag.1 s hD).2.2.2
      fin_cases j
      · change counts c s 0 ≤ 3
        omega
      · change counts c s 1 ≤ 3
        omega
      change counts c s 2 ≤ 3
      omega
    rw [ht, pmfExpect_add, pmfExpect_sub, mul_add, mul_sub, group_means ag, h]
    unfold pureMass
    simp only [pairs]
    ring
  have ea := e 0 ag.2.2.2.1
  have eb := e 1 ag.2.2.2.2
  norm_num [sizes] at ea eb
  have ew : pmfExpect D (fun s => ∑ i ∈ frame c 2, w i * inclusionIndicator i s) =
      ∑ i ∈ frame c 2, w i * ((3 : ℝ) / Fintype.card U) := by
    rw [pmfExpect_sum D _ (fun i s => w i * inclusionIndicator i s)]
    apply sum_congr rfl
    intro i _
    rw [pmfExpect_smul]
    have h := (preservesSRS_iff_pairs D 3 hm (by decide) hs).mp hp i i
    rw [pairInclusionProb_self, pairInclusionProb_self, srs_inclusionProb] at h
    norm_num at h
    exact congrArg (w i * ·) h
  unfold fixedBill bill
  rw [pmfExpect_add, pmfExpect_add, pmfExpect_smul, pmfExpect_smul, ew]
  rw [add_right_comm _ (∑ i ∈ frame c 2, w i * ((3 : ℝ) / Fintype.card U))]
  congr 1
  have hn := hd.ne'
  field_simp
  linear_combination p * ea + q * eb

/-- Conditions on the two pure masses. At a tie both divisions are free.
With a zero minimum price the total pure mass need not be minimal. -/
def Efficient (p q k u v : ℝ) : Prop :=
  min p q * (u + v - k) = 0 ∧
  (p - min p q) * u = 0 ∧ (q - min p q) * v = 0

private lemma price_comparison {p q k u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : k ≤ u + v) :
    min p q * k ≤ p * u + q * v ∧ (p * u + q * v = min p q * k ↔ Efficient p q k u v) := by
  have ha := mul_nonneg (le_min hp hq) (sub_nonneg.mpr he)
  have hb := mul_nonneg (sub_nonneg.mpr (min_le_left p q)) hu
  have hc := mul_nonneg (sub_nonneg.mpr (min_le_right p q)) hv
  unfold Efficient
  refine ⟨by linarith, fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => by linarith⟩
  exact ⟨by linarith, by linarith, by linarith⟩

omit [DecidableEq U] in
private lemma pure_nonnegative (c : U → Fin 3) (D : SamplingDesign U)
    (hd : 0 < scale a b r) (j : Fin 3) : 0 ≤ pureMass a b r c D j := by
  apply mul_nonneg hd.le
  apply pmfExpect_nonneg
  intro s
  unfold allThree
  split <;> norm_num

/-- Exact minimum and all equality conditions, including allocation of
the necessary extra mass when the site charges are unequal. Singleton
costs can vary arbitrarily because their separate inclusion rates are fixed. -/
theorem optimal_prices (c : U → Fin 3) (hN : Fintype.card U = frameSize a b r)
    (hc : ∀ j, #(frame c j) = sizes a b r j) (ha : 3 ≤ a) (hm : 3 ≤ Fintype.card U)
    {k p q : ℝ} (hk : SharpCharge a b r c hm k) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (w : U → ℝ) :
    IsLeast {z : ℝ | ∃ D : SamplingDesign U, HasSampleSize D 3 ∧ PreservesSRS D 3 hm ∧
        pmfExpect D (bill c p q w) = z}
      (fixedBill a b r c p q w + min p q * k / scale a b r) ∧
    ∀ D : SamplingDesign U, HasSampleSize D 3 → PreservesSRS D 3 hm →
      (pmfExpect D (bill c p q w) = fixedBill a b r c p q w + min p q * k / scale a b r ↔
        Efficient p q k (pureMass a b r c D 0) (pureMass a b r c D 1)) := by
  have hd := scale_pos ha b r
  have comp (D : SamplingDesign U) (hs : HasSampleSize D 3) (hf : PreservesSRS D 3 hm) :=
    price_comparison hp hq (pure_nonnegative c D hd 0) (pure_nonnegative c D hd 1)
      (hk.2.1 D hs hf)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases le_total p q with h | h
    · obtain ⟨D, hs, hf, hu, hv⟩ := hk.2.2 k 0 hk.1 le_rfl (add_zero k)
      refine ⟨D, hs, hf, ?_⟩
      rw [charge_identity c hN hc ha hm D hs hf, hu, hv, min_eq_left h, mul_zero, add_zero]
    obtain ⟨D, hs, hf, hu, hv⟩ := hk.2.2 0 k le_rfl hk.1 (zero_add k)
    refine ⟨D, hs, hf, ?_⟩
    rw [charge_identity c hN hc ha hm D hs hf, hu, hv, min_eq_right h, mul_zero, zero_add]
  · rintro _ ⟨D, hs, hf, rfl⟩
    rw [charge_identity c hN hc ha hm D hs hf]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (comp D hs hf).1 hd.le)
  intro D hs hf
  rw [charge_identity c hN hc ha hm D hs hf, ← (comp D hs hf).2]
  constructor
  · intro e
    have eq := add_left_cancel e
    exact mul_right_cancel₀ hd.ne' ((div_eq_div_iff hd.ne' hd.ne').mp eq)
  intro e
  rw [e]

end StatLean.ExperimentalDesign.TripleVisits
