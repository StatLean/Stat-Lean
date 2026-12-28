import StatLean.ExperimentalDesign.SurveySampling.TripPrices

/-!
# Optimal cost at prescribed probabilities of leaving the six loads

Any charge on labeled loads has an exact local cost slope. For charges depending
only on the visited sites, at most ten comparisons test any proposed nonnegative
slope. At most seven comparisons suffice for additive site fees. Every feasible
small departure rate is attained by an actual fixed-size design.

A qualitative polyhedral error bound is classical. See J. V. Burke and
M. C. Ferris, SIAM Journal on Control and Optimization 31 (1993), Theorem 3.5.
Here the deviation is off-support mass, and the pointwise sharp penalties follow
from a basis perturbation. We derive the explicit finite tests on the integer triangle.
-/

/-!
## Exact penalties for departing from the optimal visit law

Allow any charge on loads, not just a function of the visited sites.
For every row outside the original six, the largest valid penalty on
that row is its interpolation residual. All these penalties can be
imposed simultaneously. An actual design certifies each sharp value.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- The six load vectors in the minimum-visit policy. -/
def Marked (t b : ℕ) (l : Fin 3 → ℕ) : Prop :=
  OnRows t (first t (selectRows t b).1) (side t (selectRows t b).2) l

open Classical in
/-- Indicator of using a load outside the reference policy. -/
def leak (t b : ℕ) (l : Fin 3 → ℕ) : ℝ :=
  if Marked t b l then 0 else 1

/-- Extra cost relative to the unique interpolating quadratic. -/
def slack (t : ℕ) (F : (Fin 3 → ℕ) → ℝ) (P : Surface) (l : Fin 3 → ℕ) : ℝ :=
  F l - (F (center t) - P.row t l)

/-- Interpolation of the chosen six loads. -/
def Prices (t b : ℕ) (F : (Fin 3 → ℕ) → ℝ) (P : Surface) : Prop :=
  Calibrated t (selectRows t b).1 (selectRows t b).2 F P

variable {t b : ℕ} {P : Surface} {F G : (Fin 3 → ℕ) → ℝ}

lemma leak_zero {l : Fin 3 → ℕ} (h : Marked t b l) : leak t b l = 0 := by
  simp only [leak, ite_eq_left h]

lemma leak_one {l : Fin 3 → ℕ} (h : ¬Marked t b l) : leak t b l = 1 := by
  simp only [leak, ite_eq_right h]

lemma slack_zero (h : Prices t b F P) {l : Fin 3 → ℕ} (hl : Marked t b l) :
    slack t F P l = 0 := by
  rw [slack, h l hl, sub_sub_cancel, sub_self]

lemma rule_zero (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : ∀ l, Marked t b l → G l = 0) : rule t b G = 0 := by
  have hw := (selected ht hb).positive
  rw [rule, ← hw.expect ht]
  exact (pmfExpect_congr_on_support _ fun a _ => h _ (choices_on_rows _ _ _ a)).trans
    (pmfExpect_const _ 0)

variable {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}
  {hm : 6 * t ≤ Fintype.card U} {D : SamplingDesign U}

/-- The mean residual is precisely the excess over the cost of the reference policy. -/
lemma mean_slack (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b F P)
    (hs : HasSampleSize D (6 * t)) (hd : PreservesSRS D (6 * t) hm) :
    charge c D (slack t F P) = charge c D F - rule t b F := by
  obtain ⟨z, hz⟩ := surface_mean hc hm ht hb P (F (center t))
  obtain ⟨Q, h₁, h₂, hQ⟩ := exact_design hc ht hb hm
  have identity (R : SamplingDesign U) (hR : HasSampleSize R (6 * t))
      (pR : PreservesSRS R (6 * t) hm) :
      charge c R (slack t F P) = charge c R F - z := by
    rw [← hz R hR pR]
    unfold charge slack
    rw [pmfExpect_sub]
  have h₀ := identity Q h₁ h₂
  unfold charge at h₀
  rw [hQ, hQ, rule_zero ht hb (fun _ hl => slack_zero h hl)] at h₀
  rw [identity D hs hd, sub_eq_zero.mp h₀.symm]

/-- A nonuniform departure penalty is valid if and only if it is dominated
pointwise. In particular no grouping of loads can improve a single coefficient. -/
theorem exact_penalty (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b F P)
    (hg : ∀ l, Marked t b l → G l = 0) :
    (∀ D : SamplingDesign U, HasSampleSize D (6 * t) → PreservesSRS D (6 * t) hm →
      charge c D G ≤ charge c D F - rule t b F) ↔
      ∀ l, Fits t b l → G l ≤ slack t F P l := by
  constructor
  · intro hp l hl
    have a := selected ht hb
    obtain ⟨e, he, R, hs, hd, eq⟩ :=
      insert_load hc hm a.room a.independent a.positive hl
    have y := hp R hs hd
    rw [← mean_slack hc ht hb h hs hd, charge, charge, eq G hg,
      eq _ (fun _ hy => slack_zero h hy)] at y
    exact (mul_le_mul_iff_right₀ he).mp y
  intro hp R hs hd
  rw [← mean_slack hc ht hb h hs hd]
  have q := (support_bound R (fun s => slack t F P (counts c s) - G (counts c s))
    (fun s hw => sub_nonneg.mpr (hp _ (counts_fit hc (hs s hw))))).1
  rw [pmfExpect_sub] at q
  exact sub_nonneg.mp q

/-- All the binding load constraints identify the support of an equality design. -/
lemma penalty_equality (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Prices t b F P) (hp : ∀ l, Fits t b l → G l ≤ slack t F P l)
    (hs : HasSampleSize D (6 * t)) (hd : PreservesSRS D (6 * t) hm) :
    charge c D G = charge c D F - rule t b F ↔
      ∀ s ∈ D.support, G (counts c s) = slack t F P (counts c s) := by
  have q := (support_bound D (fun s => slack t F P (counts c s) - G (counts c s))
    (fun s hw => sub_nonneg.mpr (hp _ (counts_fit hc (hs s hw))))).2
  rw [pmfExpect_sub] at q
  rw [← mean_slack hc ht hb h hs hd]
  simp only [sub_eq_zero] at q
  exact eq_comm.trans (q.trans (forall_congr' fun _ => forall_congr' fun _ => eq_comm))

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## The exact marginal cost of leaving the visit policy

For any cost on labeled loads, a single scalar slope controls deviations
from the six-point policy. The complete lower boundary near probability
zero is a line segment. Each point has an implementation on people.
The sign of the slope distinguishes strict optimality in load law,
ties with different laws, and strict improvement over the policy.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- The least interpolation residual outside the reference support. -/
def Margin (t b : ℕ) (F : (Fin 3 → ℕ) → ℝ) (P : Surface) (r : ℝ) : Prop :=
  IsLeast {x | ∃ l, Fits t b l ∧ ¬Marked t b l ∧ slack t F P l = x} r

variable {t b : ℕ} {P : Surface} {F : (Fin 3 → ℕ) → ℝ} {r : ℝ}

lemma Margin.bound (hm : Margin t b F P r) (h : Prices t b F P)
    (l : Fin 3 → ℕ) (hl : Fits t b l) : r * leak t b l ≤ slack t F P l := by
  by_cases h₀ : Marked t b l
  · rw [leak_zero h₀, mul_zero, slack_zero h h₀]
  rw [leak_one h₀, mul_one]
  exact hm.2 ⟨l, hl, h₀, rfl⟩

variable {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}
  {hm : 6 * t ≤ Fintype.card U} {D : SamplingDesign U}

omit [DecidableEq U] in
/-- The complement in the set of feasible loads is finite and nonempty. -/
lemma exists_margin (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (F : (Fin 3 → ℕ) → ℝ) (P : Surface) : ∃ r, Margin t b F P r := by
  classical
  let S := (profiles c (6 * t)).filter (fun l => ¬Marked t b l)
  have hs (l) : l ∈ S ↔ Fits t b l ∧ ¬Marked t b l := by
    unfold S
    rw [mem_filter, fits_iff hc]
  have hr := (selected ht hb).room
  obtain ⟨z, hz, h₀⟩ := strict_row hr
  obtain ⟨l, hl, hmin⟩ := exists_min_image S (slack t F P)
    ⟨z, (hs z).mpr ⟨hz, fun h => h₀ ((contact_iff hr hz).mpr h)⟩⟩
  refine ⟨slack t F P l, ⟨l, ((hs l).mp hl).1, ((hs l).mp hl).2, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, h₁, rfl⟩
  exact hmin a ((hs a).mpr ⟨ha, h₁⟩)

/-- A global inequality, without a sign assumption on costs or on the margin. -/
lemma departure_bound (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Prices t b F P) (hr : Margin t b F P r)
    (hs : HasSampleSize D (6 * t)) (hd : PreservesSRS D (6 * t) hm) :
    r * charge c D (leak t b) ≤ charge c D F - rule t b F := by
  have hi := (exact_penalty hc hm ht hb h
    (G := fun l => r * leak t b l) (fun _ hl => by rw [leak_zero hl, mul_zero])).mpr
    (hr.bound h) D hs hd
  simpa only [charge, pmfExpect_smul] using hi

/-- Equality requires every departure to have minimum residual. -/
theorem departure_equality (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Prices t b F P) (hr : Margin t b F P r)
    (hs : HasSampleSize D (6 * t)) (hd : PreservesSRS D (6 * t) hm) :
    r * charge c D (leak t b) = charge c D F - rule t b F ↔
    ∀ s ∈ D.support, ¬Marked t b (counts c s) → slack t F P (counts c s) = r := by
  have eq := penalty_equality hc ht hb h (G := fun l => r * leak t b l)
    (hr.bound h) hs hd
  simp only [charge, pmfExpect_smul] at eq ⊢
  rw [eq]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  by_cases h₀ : Marked t b (counts c s)
  · simp [h₀, leak_zero h₀, slack_zero h h₀]
  simp [h₀, leak_one h₀, eq_comm]

/-- Every sufficiently small prescribed departure probability is attainable
at the bound. The alternative can be confined to one additional load. -/
lemma departure_interval (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b F P) (hr : Margin t b F P r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, 0 ≤ p → p ≤ ε →
      ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧ PreservesSRS D (6 * t) hm ∧
        charge c D (leak t b) = p ∧ charge c D F = rule t b F + r * p := by
  obtain ⟨l, hl, hn, heq⟩ := hr.1
  have a := selected ht hb
  obtain ⟨ε, hε, hi⟩ := insert_interval hc hm a.room a.independent a.positive hl
  refine ⟨ε, hε, fun p hp hu => ?_⟩
  obtain ⟨R, hs, hd, eq⟩ := hi p hp hu
  refine ⟨R, hs, hd, ?_, ?_⟩
  · rw [charge, eq _ (fun _ hz => leak_zero hz), leak_one hn, mul_one]
  have hs' := mean_slack hc ht hb h hs hd
  rw [charge, eq _ (fun _ hz => slack_zero h hz), heq] at hs'
  linarith

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## When a price change preserves the entire load law

The comparison is against arbitrary designs on people. A strict
minimum of the reduced costs off the six rows identifies uniqueness
of the load distribution. It does not assert uniqueness of the law
of the sample conditional on the loads.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

variable {t b : ℕ} {P : Surface} {F : (Fin 3 → ℕ) → ℝ} {r : ℝ}
  {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}
  {hm : 6 * t ≤ Fintype.card U} {D : SamplingDesign U}

omit [DecidableEq U] in
lemma departure_nonneg (c : U → Fin 3) (D : SamplingDesign U) (t b : ℕ) :
    0 ≤ charge c D (leak t b) := by
  apply (support_bound D _ ?_).1
  intro s _
  simp only [leak]
  split <;> norm_num

/-- Staying on the six loads identifies the whole distribution of loads. -/
lemma no_departure_iff (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (hs : HasSampleSize D (6 * t)) (hd : PreservesSRS D (6 * t) hm) :
    charge c D (leak t b) = 0 ↔ ∀ G, charge c D G = rule t b G := by
  constructor
  · intro h G
    have onS (s) (_ : s ∈ D.support) : 0 ≤ leak t b (counts c s) := by
      simp only [leak]
      split <;> norm_num
    have he := (support_bound D _ onS).2.mp h
    have hx := moments_of_matches hc (by omega) (matches_of_preservesSRS c hm (by omega) hs hd)
    have hq := (selected ht hb).positive
    have hv := hq.moments (hq.expect ht)
    have hr (s) (hs' : s ∈ D.support) : Marked t b (counts c s) := by
      by_contra hh
      exact one_ne_zero ((leak_one hh).symm.trans (he s hs'))
    exact (same_law ht (selected ht hb).independent hx hv hr
      (fun w _ => choices_on_rows _ _ _ w) G).trans (hq.expect ht G)
  intro h
  rw [h, rule_zero ht hb (fun _ hl => leak_zero hl)]

/-- Preservation of optimality alone is equivalent to a nonnegative margin. -/
lemma retains_optimum (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b F P) (hr : Margin t b F P r) :
    (∀ R : SamplingDesign U, HasSampleSize R (6 * t) → PreservesSRS R (6 * t) hm →
      rule t b F ≤ charge c R F) ↔ 0 ≤ r := by
  constructor
  · intro ha
    obtain ⟨ε, hε, hi⟩ := departure_interval hc hm ht hb h hr
    obtain ⟨R, hs, hd, _, he⟩ := hi ε hε.le le_rfl
    exact (mul_nonneg_iff_of_pos_right hε).mp (by linarith only [he, ha R hs hd])
  intro hp R hs hd
  exact sub_nonneg.mp ((mul_nonneg hp (departure_nonneg c R t b)).trans
    (departure_bound hc ht hb h hr hs hd))

/-- Strictly positive margin characterizes retention of the unique optimal
load law. Zero margin produces other optimal laws arbitrarily close to it. -/
theorem retains_unique (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b F P) (hr : Margin t b F P r) :
    (∀ R : SamplingDesign U, HasSampleSize R (6 * t) → PreservesSRS R (6 * t) hm →
      charge c R F ≤ rule t b F → ∀ G, charge c R G = rule t b G) ↔ 0 < r := by
  constructor
  · intro ha
    by_contra! hn
    obtain ⟨ε, hε, hi⟩ := departure_interval hc hm ht hb h hr
    obtain ⟨R, hs, hd, hl, he⟩ := hi ε hε.le le_rfl
    have hm' : charge c R F ≤ rule t b F := by
      rw [he]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn hε.le)
    exact hε.ne' (hl.symm.trans ((no_departure_iff hc ht hb hs hd).mpr (ha R hs hd hm')))
  intro hp R hs hd hu
  apply (no_departure_iff hc ht hb hs hd).mp
  have hb' := (departure_bound hc ht hb h hr hs hd).trans (sub_nonpos.mpr hu)
  refine le_antisymm ?_ (departure_nonneg c R t b)
  exact le_of_not_gt fun h' => (mul_pos hp h').not_ge hb'

/-- Sharp minimum cost at every sufficiently small nonnegative departure rate. -/
theorem local_cost (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b F P) (hr : Margin t b F P r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, 0 ≤ p → p ≤ ε →
    IsLeast {x | ∃ R : SamplingDesign U, HasSampleSize R (6 * t) ∧
      PreservesSRS R (6 * t) hm ∧ charge c R (leak t b) = p ∧ charge c R F = x}
        (rule t b F + r * p) := by
  obtain ⟨ε, hε, hi⟩ := departure_interval hc hm ht hb h hr
  refine ⟨ε, hε, fun p hp he => ⟨hi p hp he, ?_⟩⟩
  rintro _ ⟨R, hs, hd, hl, rfl⟩
  have hu := departure_bound hc ht hb h hr hs hd
  rw [hl] at hu
  linarith

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Sharp bounds on the six directions and the two adjacent roots

In the adjacent-root case, the six signed unit directions control
every noncentral displacement, including along the three edges.
In the transfer case the two step costs on each edge are asymmetric.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section


variable {x y A B C L M r t c j : ℝ}

/-- Three pairs of unit moves have slack at least `r`. -/
structure OuterGap (A B C L M r : ℝ) : Prop where
  /-- Both signs along the first axis. -/
  left : |L| ≤ A - r
  /-- Both signs along the second axis. -/
  right : |M| ≤ B - r
  /-- Transfers between the smaller sites. -/
  swap : |L - M| ≤ A + B - C - r

lemma Step.unit (h : Step x) (hx : x ≠ 0) : 1 ≤ |x| := by
  by_contra! hl
  have ha := mul_lt_mul_of_pos_left hl (abs_pos.mpr hx)
  rw [mul_one, ← sq, sq_abs] at ha
  exact ha.not_ge h

lemma axis_gap (hr : 0 ≤ r) (hl : |L| ≤ A - r) (hx : Step x) (hn : x ≠ 0) :
    r ≤ A * x ^ 2 + L * x := by
  have hp := mul_le_mul_of_nonneg_left ((hx.unit hn).trans hx) hr
  linarith only [hp, axis hl hx]

lemma OuterGap.steps (h : OuterGap A B C L M r) (hr : 0 ≤ r) :
    SixSteps A B C L M :=
  ⟨h.left.trans (sub_le_self _ hr), h.right.trans (sub_le_self _ hr),
    h.swap.trans (sub_le_self _ hr)⟩

/-- Leaving the center along several coordinates uses half of the gap on
each, while a single nonzero coordinate uses the entire axis gap. -/
lemma OuterGap.full (h : OuterGap A B C L M r) (hr : 0 ≤ r)
    (ha : Adjacent t c A B C L M) (hx : Step x) (hy : Step y) (hz : Step (x + y))
    (hn : ¬(x = 0 ∧ y = 0)) : r ≤ value A B C L M x y := by
  by_cases h₁ : x = 0
  · rw [h₁]
    simpa [value] using axis_gap hr h.right hy (fun h₂ => hn ⟨h₁, h₂⟩)
  by_cases h₂ : y = 0
  · rw [h₂]
    simpa [value] using axis_gap hr h.left hx h₁
  obtain ⟨hc, hl, hu⟩ := ha.shape (h.steps hr)
  have lo := (abs_nonneg _).trans h.left
  have hi := (abs_nonneg _).trans h.right
  have p := interior_margin (e := r / 2) (L := L) (M := M) (A := A) (B := B) hc
    (by linarith) (by linarith) (by linarith [h.left]) (by linarith [h.right])
    (by linarith [h.swap]) hx hy hz
  refine le_trans ?_ p
  have a := (hx.unit h₁).trans hx
  have b := (hy.unit h₂).trans hy
  linarith only [mul_le_mul_of_nonneg_left (add_le_add a b) hr]

/-- The two-step slope at the opposing edge is dominated by the tested slope. -/
lemma OuterGap.opposite (h : OuterGap A B C L M r) (hr : 0 ≤ r)
    (ha : Adjacent t c A B C L M) (hx : Step x) (hn : x ≠ 0) :
    value A B C L M t t + r ≤ value A B C L M (t + x) (t - x) := by
  have he : L - M = -((2 * t - c) * (A - B)) := by rw [ha.first, ha.second]; ring
  have hp : 0 ≤ c := le_trans zero_le_one ha.low
  have hq : c ≤ 2 * t - c := by linarith [ha.high]
  have hd := h.swap
  rw [he, abs_neg, abs_mul, abs_of_nonneg (hp.trans hq)] at hd
  have hb : |c * (A - B)| ≤ A + B - C - r := by
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans hd
  have a := axis_gap hr hb hx hn
  unfold value
  rw [ha.first, ha.second]
  linarith only [a]

/-- Both consecutive roots are excluded. Every other step costs at least
twice the leading coefficient. -/
lemma adjacent_gap (hl : L = 2 * t * C - (2 * t - (2 * j - 1)) * A)
    (ha : 0 ≤ A) (hx : NextStep (t - j - x)) (hn : x ≠ t - j)
    (hp : x ≠ t - j + 1) :
    value A B C L M (t - j) (-2 * t) + 2 * A ≤ value A B C L M x (-2 * t) := by
  rcases hx with h | h | h
  · exact False.elim (hn (by linarith))
  · exact False.elim (hp (by linarith))
  unfold value
  rw [hl]
  linarith only [mul_le_mul_of_nonneg_left h ha]

/-- Nearest-step costs at a single root control both tails, with the
lower-coordinate test needed only if that side is allowed. -/
lemma edge_gap (ha : 0 ≤ A) (hr : 0 ≤ r) (hx : Step (x - (t - j)))
    (hn : x ≠ t - j) (hp : r ≤ 2 * ((t - j + 1) * A - t * C))
    (hm : x < t - j → r ≤ 2 * (t * C - (t - j) * A)) :
    value A B C A B (t - j) (-2 * t) + r ≤ value A B C A B x (-2 * t) := by
  have he := hx.unit (sub_ne_zero.mpr hn)
  unfold Step at hx
  unfold value
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_of_neg (sub_neg.mpr h)] at hx he
    linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left he hr,
      mul_le_mul_of_nonneg_right (hm h) (by linarith : 0 ≤ -(x - (t - j)))]
  rw [abs_of_pos (sub_pos.mpr h)] at hx he
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left he hr,
    mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ x - (t - j))]

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Testing the residual away from the six loads

A common lower bound on all unmarked rows is equivalent to a
collection of inequalities on the integer triangle. Pure samples
are tested only when allowed by capacity.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- Slack requirement at single-site loads. -/
def PureGap (t b : ℕ) (q : Quote) (P : Surface) (r : ℝ) : Prop :=
  (6 * t ≤ b + 1 → save q false true true + r ≤ P.eval (-2 * t) (-2 * t)) ∧
  (6 * t ≤ b → save q true false true + r ≤ P.eval (4 * t) (-2 * t) ∧
    save q true true false + r ≤ P.eval (-2 * t) (4 * t))

/-- The test before reducing to a bounded number of moves. -/
def Separated (t b : ℕ) (i : Option ℕ) (j : ℕ) (q : Quote) (P : Surface) (r : ℝ) : Prop :=
  ∀ x y z : ℕ, x ≤ b + 1 → y ≤ b → z ≤ b → x + y + z = 6 * t →
    ¬ Contact t i j x y z →
      save q (decide (x = 0)) (decide (y = 0)) (decide (z = 0)) + r ≤
        P.eval (y - 2 * (t : ℝ)) (z - 2 * (t : ℝ))

/-- Slack on the relative interior of every nonsingleton face. -/
structure GapGrid (t b : ℕ) (i : Option ℕ) (j : ℕ) (P : Surface) (r : ℝ) : Prop where
  /-- All three locations visited. -/
  full : ∀ x y z : ℕ, x + y + z = 6 * t → ¬ Interior t i x y z →
    r ≤ P.eval (y - 2 * (t : ℝ)) (z - 2 * (t : ℝ))
  /-- Third location skipped. -/
  horizontal : ∀ x y : ℕ, x + y = 6 * t → x ≤ b + 1 → x ≠ 3 * t + j → ¬ Edge t i x →
    P.eval ((t : ℝ) - j) (-2 * t) + r ≤ P.eval (y - 2 * (t : ℝ)) (-2 * t)
  /-- Second location skipped. -/
  vertical : ∀ x z : ℕ, x + z = 6 * t → x ≤ b + 1 → x ≠ 3 * t + j → ¬ Edge t i x →
    P.eval (-2 * t) ((t : ℝ) - j) + r ≤ P.eval (-2 * t) (z - 2 * (t : ℝ))
  /-- First location skipped. -/
  opposite : ∀ y z : ℕ, y ≤ b → z ≤ b → y + z = 6 * t → y ≠ z →
    P.eval t t + r ≤ P.eval (y - 2 * (t : ℝ)) (z - 2 * (t : ℝ))

variable {t b j : ℕ} {i : Option ℕ} {q : Quote} {P : Surface} {r : ℝ}

/-- Coordinate and load-vector formulations agree for the selected rows. -/
lemma separated_iff (ht : 1 ≤ t) (hb : 3 * t ≤ b) :
    Separated t b (selectRows t b).1 (selectRows t b).2 q P r ↔
      ∀ l, Fits t b l → ¬Marked t b l → r ≤ slack t (fee q) P l := by
  have hr := (selected ht hb).room
  have eq (l : Fin 3 → ℕ) :
      (save q (decide (l 0 = 0)) (decide (l 1 = 0)) (decide (l 2 = 0)) + r ≤
        P.eval (l 1 - 2 * (t : ℝ)) (l 2 - 2 * (t : ℝ))) ↔ r ≤ slack t (fee q) P l := by
    rw [slack, fee_center ht, fee, save, Surface.row]
    constructor <;> intro h <;> linarith
  constructor
  · intro h l hl hn
    exact (eq l).mp (h _ _ _ hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
      (fun hc => hn ((contact_iff hr hl).mp hc)))
  intro h x y z hx hy hz he hn
  have hl : Fits t b ![x, y, z] := ⟨hx, hy, hz, he⟩
  exact (eq _).mpr (h _ hl (fun hw => hn ((contact_iff hr hl).mpr hw)))

lemma GapGrid.separated (h : GapGrid t b i j P r) (hr : Room t b i j)
    (hp : Calibrated t i j (fee q) P) (hu : PureGap t b q P r) :
    Separated t b i j q P r := by
  have edge := hp.on_side hr.1 hr.2.2.1 (.inl rfl)
  have far := hp.opposite hr.1
  have ez : ((↑(0 : ℕ) : ℝ) - 2 * t) = -2 * t := by simp
  have ee : ((6 * t : ℕ) : ℝ) - 2 * t = 4 * t := by push_cast; ring
  intro x y z hx hy hz he hn
  have ht := hr.1
  by_cases a : x = 0
  · subst x
    rw [decide_eq_true rfl]
    by_cases d : y = 0
    · subst y
      rw [decide_eq_true rfl, decide_eq_false (by omega : z ≠ 0), ez,
        show z = 6 * t by omega, ee]
      exact (hu.2 (by omega)).2
    rw [decide_eq_false d]
    by_cases e : z = 0
    · subst z
      rw [decide_eq_true rfl, ez, show y = 6 * t by omega, ee]
      exact (hu.2 (by omega)).1
    rw [decide_eq_false e, ← far]
    exact h.opposite _ _ hy hz (by omega)
      (fun hh => hn (.inr ⟨by norm_num [visits, d, e], .inl ⟨rfl, hh⟩⟩))
  have off (hv : visits x y z = 2) :
      x ≠ 3 * t + j ∧ ¬Edge t i x :=
    ⟨fun eq => hn (.inr ⟨hv, .inr (.inl eq)⟩), fun hh => hn (.inr ⟨hv, .inr (.inr hh)⟩)⟩
  rw [decide_eq_false a]
  by_cases d : y = 0
  · rw [decide_eq_true d, d, ez]
    by_cases e : z = 0
    · rw [decide_eq_true e, e, ez]
      exact hu.1 (by omega)
    rw [decide_eq_false e, ← edge.2]
    obtain ⟨h₁, h₂⟩ := off (by norm_num [visits, a, d, e])
    exact h.vertical _ _ (by omega) hx h₁ h₂
  rw [decide_eq_false d]
  by_cases e : z = 0
  · rw [decide_eq_true e, e, ez, ← edge.1]
    obtain ⟨h₁, h₂⟩ := off (by norm_num [visits, a, d, e])
    exact h.horizontal _ _ (by omega) hx h₁ h₂
  rw [decide_eq_false e, save, sub_self, zero_add]
  exact h.full _ _ _ he (fun hi => hn (.inl ⟨by norm_num [visits, a, d, e], hi⟩))

lemma Separated.pure (h : Separated t b i j q P r) (ht : 1 ≤ t) :
    PureGap t b q P r := by
  have hp : 6 * t ≠ 0 := by omega
  have e : ((6 * t : ℕ) : ℝ) - 2 * t = 4 * t := by push_cast; ring
  constructor
  · intro hh
    have a := h _ 0 0 hh (by omega) (by omega) (by omega) (by norm_num [Contact, visits, hp])
    simpa [hp] using a
  intro hh
  have a := h 0 _ 0 (by omega) hh (by omega) (by omega) (by norm_num [Contact, visits, hp])
  have b' := h 0 0 _ (by omega) (by omega) hh (by omega) (by norm_num [Contact, visits, hp])
  simpa only [decide_eq_false hp, decide_true, Nat.cast_zero, e, zero_sub, neg_mul]
    using And.intro a b'

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Six tests for adjacent contacts

Endpoint displacements on every boundary can be measured relative
to an integer root. All directions below are actual labeled loads.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

variable {t b a : ℕ} {q : Quote} {P : Surface} {r : ℝ}

/-- Displacement on an edge vanishes exactly at the specified load. -/
lemma edge_zero {x y j : ℕ} (h : x + y = 6 * t) :
    (y : ℝ) - 2 * t = (t : ℝ) - j ↔ x = 3 * t + j := by
  have he : (x : ℝ) + y = 6 * t := by exact_mod_cast h
  constructor
  · intro eq
    have e : (x : ℝ) = 3 * t + j := by linarith
    exact_mod_cast e
  intro eq
  have e : (x : ℝ) = 3 * t + j := by exact_mod_cast eq
  linarith

/-- Opposite-edge coordinates, with coincidence excluded. -/
lemma opposite_offset {y z : ℕ} (he : y + z = 6 * t) (hn : y ≠ z) :
    ∃ v : ℝ, Step v ∧ v ≠ 0 ∧ (y : ℝ) - 2 * t = t + v ∧
      (z : ℝ) - 2 * t = t - v := by
  obtain ⟨v, hv, hy, hz⟩ := opposite_grid t y z he
  refine ⟨v, hv, ?_, hy, hz⟩
  intro h
  exact hn (by exact_mod_cast (show (y : ℝ) = z by linarith))

private lemma outer_shift {x y : ℕ} (ha : 2 * a + 1 ≤ t) (he : x + y = 6 * t)
    (hj : x ≠ 3 * t + (a + 1)) (hn : ¬Edge t (some a) x) :
    let v := (t : ℝ) - (a + 1)
    let u := (y : ℝ) - 2 * t
    NextStep (v - u) ∧ u ≠ v ∧ u ≠ v + 1 := by
  have hm : a + 1 ≤ 3 * t := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h := next_of_counts (3 * t - (a + 1)) y
    rw [Nat.cast_sub hm] at h
    push_cast at h
    convert h using 1
    ring
  · have h := (edge_zero he).not.mpr hj
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [show (t : ℝ) - (a + 1) + 1 = t - a by ring]
  exact fun hu => hn ⟨a, rfl, (edge_zero he).mp hu⟩

/-- Six local tests give the prescribed gap on all nonpure departures
in either adjacent-contact regime. -/
lemma outer_gap_grid (hr : Room t b (some a) (a + 1)) (ha : 2 * a + 1 ≤ t)
    (h : Calibrated t (some a) (a + 1) (fee q) P) (hn : 0 ≤ r)
    (hc : OuterGap P.A P.B P.C P.L P.M r) :
    GapGrid t b (some a) (a + 1) P r := by
  have g := h.outer hr ha
  have hl := (abs_nonneg _).trans hc.left
  have hu := (abs_nonneg _).trans hc.right
  constructor
  · intro x y z he hw
    obtain ⟨hx, hy, hz⟩ := lattice_full t y z
    apply hc.full hn g hx hy hz
    rintro ⟨ey, ez⟩
    have y₀ : y = 2 * t := by exact_mod_cast (sub_eq_zero.mp ey)
    have z₀ : z = 2 * t := by exact_mod_cast (sub_eq_zero.mp ez)
    exact hw (.inl ⟨by omega, y₀, z₀⟩)
  · intro x y he _ hj hw
    obtain ⟨h₀, h₁, h₂⟩ := outer_shift ha he hj hw
    rw [Nat.cast_add, Nat.cast_one]
    exact le_trans (add_le_add le_rfl (by linarith : r ≤ 2 * P.A))
      (adjacent_gap g.first (by linarith) h₀ h₁ h₂)
  · intro x z he _ hj hw
    obtain ⟨h₀, h₁, h₂⟩ := outer_shift ha he hj hw
    rw [Surface.eval, Surface.eval, Nat.cast_add, Nat.cast_one, swap_value, swap_value P.A]
    exact le_trans (add_le_add le_rfl (by linarith : r ≤ 2 * P.B))
      (adjacent_gap g.second (by linarith) h₀ h₁ h₂)
  intro y z _ _ he hw
  obtain ⟨v, hv, h₀, hy, hz⟩ := opposite_offset he hw
  rw [hy, hz]
  exact hc.opposite hn g hv h₀

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Necessary directions at the center

The center always has room for the tested moves. In the transfer
case the joint decrease of both smaller loads provides the extra
test used to measure slack.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

variable {t b j a : ℕ} {i : Option ℕ} {q : Quote} {P : Surface} {r : ℝ}

lemma Separated.full (h : Separated t b i j q P r) (y z : ℕ)
    (hy : 0 < y) (hz : 0 < z) (hu : y ≤ b) (hv : z ≤ b)
    (ha : y + z < 6 * t) (hl : 6 * t ≤ b + 1 + y + z)
    (hn : ¬ Interior t i (6 * t - (y + z)) y z) :
    r ≤ P.eval ((y : ℝ) - 2 * t) ((z : ℝ) - 2 * t) := by
  have hx : 6 * t - (y + z) ≠ 0 := by omega
  have hc : ¬ Contact t i j (6 * t - (y + z)) y z := by
    norm_num [Contact, visits, hx, hy.ne', hz.ne', hn]
  have he := h _ y z (by omega) hu hv (by omega) hc
  rw [decide_eq_false hx, decide_eq_false hy.ne', decide_eq_false hz.ne', save,
    sub_self, zero_add] at he
  exact he

/-- Every gap must pass all six direction tests. -/
lemma Separated.outer (h : Separated t b (some a) (a + 1) q P r)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) : OuterGap P.A P.B P.C P.L P.M r := by
  have aux (y z : ℕ) (hy : 2 * t - 1 ≤ y) (hz : 2 * t - 1 ≤ z)
      (hu : y ≤ 2 * t + 1) (hv : z ≤ 2 * t + 1) (hi : y + z ≤ 4 * t + 1)
      (hh : y ≠ 2 * t ∨ z ≠ 2 * t) :
      r ≤ P.eval ((y : ℝ) - 2 * t) ((z : ℝ) - 2 * t) := by
    apply h.full y z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [Interior, reduceCtorEq, false_and, or_false]
    omega
  have x₁ := aux (2 * t + 1) (2 * t) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have x₂ := aux (2 * t - 1) (2 * t) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have y₁ := aux (2 * t) (2 * t + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have y₂ := aux (2 * t) (2 * t - 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have z₁ := aux (2 * t + 1) (2 * t - 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have z₂ := aux (2 * t - 1) (2 * t + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have ep : ((2 * t + 1 : ℕ) : ℝ) - 2 * t = 1 := by push_cast; ring
  have em : ((2 * t - 1 : ℕ) : ℝ) - 2 * t = -1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have ez : ((2 * t : ℕ) : ℝ) - 2 * t = 0 := by push_cast; ring
  simp only [ep, em, ez, Surface.eval, value] at x₁ x₂ y₁ y₂ z₁ z₂
  exact ⟨abs_le.mpr ⟨by linarith only [x₁], by linarith only [x₂]⟩,
    abs_le.mpr ⟨by linarith only [y₁], by linarith only [y₂]⟩,
    abs_le.mpr ⟨by linarith only [z₁], by linarith only [z₂]⟩⟩


/-- The extra full-visit load with displacements (-1,-1) is feasible
and outside the support even if the first site is capacity constrained. -/
lemma Separated.cross (h : Separated t b none j q P r)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (g : Calibrated t none j (fee q) P) : r ≤ P.C := by
  obtain ⟨hl, hm⟩ := g.slopes ht
  have a := h.full (2 * t - 1) (2 * t - 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by unfold Interior; omega)
  have m : ((2 * t - 1 : ℕ) : ℝ) - 2 * t = -1 := by
    push_cast [Nat.cast_sub (show 1 ≤ 2 * t by omega)]
    ring
  rw [m, Surface.eval, hl, hm, value] at a
  linarith only [a]

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## The transfer regimes with one or two feasible moves on each edge

The full-visit test at (-1,-1) is included even when both neighbors
on each of the two side edges fit. This test controls a gap that may
be strictly smaller than every feasible edge cost.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- The single-root edge costs needed to bound slack by `r`. -/
structure SideGap (t b j : ℕ) (A C r : ℝ) : Prop where
  /-- One person moves away from the largest location. -/
  plus : r ≤ 2 * (((t : ℝ) - j + 1) * A - t * C)
  /-- The reverse move may be blocked by capacity. -/
  minus : 3 * t + j < b + 1 → r ≤ 2 * (t * C - ((t : ℝ) - j) * A)

/-- At most seven comparisons for all nonpure loads. -/
structure InnerGap (t b j : ℕ) (P : Surface) (r : ℝ) : Prop where
  /-- The omitted interior move in a test of optimality alone. -/
  cross : r ≤ P.C
  /-- Second location visited together with the first. -/
  left : SideGap t b j P.A P.C r
  /-- Third location visited together with the first. -/
  right : SideGap t b j P.B P.C r
  /-- Opposite edge when not a singleton. -/
  opposite : 3 * t < b → |(2 * (t : ℝ) + 1) * (P.A - P.B)| ≤ P.A + P.B - P.C - r

variable {t b j : ℕ} {A B C r : ℝ} {q : Quote} {P : Surface}

lemma SideGap.bound (h : SideGap t b j A C r) (ht : 1 ≤ t)
    (hj : 1 ≤ j) (hk : j ≤ t) (hn : 0 ≤ r) (hc : r ≤ C) : C ≤ A := by
  have ha : OneSide t j A C := ⟨hn.trans hc, by linarith [h.plus]⟩
  exact ha.bound (by exact_mod_cast ht) (by exact_mod_cast hj) (by exact_mod_cast hk)

lemma SideGap.grid (h : SideGap t b j A C r) (ha : 0 ≤ A) (hn : 0 ≤ r)
    {x y : ℕ} (he : x + y = 6 * t) (hu : x ≤ b + 1) (hx : x ≠ 3 * t + j)
    (hj : j ≤ t) :
    value A B C A B ((t : ℝ) - j) (-2 * t) + r ≤
      value A B C A B (y - 2 * (t : ℝ)) (-2 * t) := by
  apply edge_gap ha hn (lattice_edge y (by omega)) ((edge_zero he).not.mpr hx) h.plus
  intro hl
  apply h.minus
  have eq : (x : ℝ) + y = 6 * t := by exact_mod_cast he
  have hm : 3 * t + j < x := by
    exact_mod_cast (show 3 * (t : ℝ) + j < x by linarith)
  exact hm.trans_le hu

private lemma next_steps (t y z : ℕ) :
    NextStep (y - 2 * (t : ℝ)) ∧ NextStep (z - 2 * (t : ℝ)) ∧
    NextStep (y - 2 * (t : ℝ) + (z - 2 * (t : ℝ))) := by
  refine ⟨by simpa using next_of_counts y (2 * t), by simpa using next_of_counts z (2 * t), ?_⟩
  have h := next_of_counts (y + z) (4 * t)
  push_cast at h
  rwa [show (y : ℝ) - 2 * t + (z - 2 * (t : ℝ)) = y + z - 4 * (t : ℝ) by ring]

private lemma full_gap {x y z : ℕ} (he : x + y + z = 6 * t)
    (hw : ¬Interior t none x y z) (hn : 0 ≤ C) (ha : C ≤ A) (hb : C ≤ B) :
    C ≤ value A B C A B (y - 2 * (t : ℝ)) (z - 2 * (t : ℝ)) := by
  obtain ⟨h₁, h₂, h₃⟩ := next_steps t y z
  rcases transfer_margin hn ha hb h₁ h₂ h₃ with ⟨_, h⟩ | h
  · have hy : (y : ℝ) - 2 * t = 0 ↔ y = 2 * t := by rw [sub_eq_zero]; norm_cast
    have hz : (z : ℝ) - 2 * t = 0 ↔ z = 2 * t := by rw [sub_eq_zero]; norm_cast
    have low (u : ℕ) (hu : (u : ℝ) - 2 * t = -1) : u + 1 = 2 * t := by
      exact_mod_cast (show (u : ℝ) + 1 = 2 * t by linarith)
    apply False.elim
    apply hw
    rcases h with ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩
    · have h₄ := hy.mp e
      have h₅ := hz.mp f
      exact .inl ⟨by omega, h₄, h₅⟩
    · have h₄ := low y e
      have h₅ := hz.mp f
      exact .inr ⟨rfl, by omega, .inl ⟨h₄, h₅⟩⟩
    have h₄ := hy.mp e
    have h₅ := low z f
    exact .inr ⟨rfl, by omega, .inr ⟨h₅, h₄⟩⟩
  exact h

/-- The seven comparisons imply every nonpure constraint, including
the cases of a blocked move and an opposite edge with only one row. -/
lemma InnerGap.grid (h : InnerGap t b j P r) (ht : 1 ≤ t)
    (hj : 1 ≤ j) (hk : j ≤ t) (hn : 0 ≤ r)
    (g : Calibrated t none j (fee q) P) : GapGrid t b none j P r := by
  obtain ⟨hl, hm⟩ := g.slopes ht
  have hc := hn.trans h.cross
  have ha := h.left.bound ht hj hk hn h.cross
  have hb := h.right.bound ht hj hk hn h.cross
  constructor
  · intro x y z he hw
    rw [Surface.eval, hl, hm]
    exact h.cross.trans (full_gap he hw hc ha hb)
  · intro x y he hu hx _
    unfold Surface.eval
    rw [hl, hm]
    exact h.left.grid (hc.trans ha) hn he hu hx hk
  · intro x z he hu hx _
    unfold Surface.eval
    rw [hl, hm, swap_value, swap_value P.A]
    exact h.right.grid (hc.trans hb) hn he hu hx hk
  intro y z hy hz he hw
  obtain ⟨v, hv, h₀, ey, ez⟩ := opposite_offset he hw
  have e := axis_gap hn (h.opposite (by omega)) hv h₀
  unfold Surface.eval value
  rw [hl, hm, ey, ez]
  linarith only [e]

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Necessity of the transfer-regime tests

For each of the potentially allowed moves, instantiate the integer
constraint and evaluate its difference from a reference contact.
The tests on the two small sites need not have the same values.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

variable {t b j : ℕ} {q : Quote} {P : Surface} {r : ℝ}

private lemma edge_step (hr : Room t b none j)
    (g : Calibrated t none j (fee q) P) (h : Separated t b none j q P r)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hu : x ≤ b + 1) (hv : y ≤ b)
    (he : x + y = 6 * t) (hn : x ≠ 3 * t + j) :
    P.eval ((t : ℝ) - j) (-2 * t) + r ≤ P.eval ((y : ℝ) - 2 * t) (-2 * t) ∧
    P.eval (-2 * t) ((t : ℝ) - j) + r ≤ P.eval (-2 * t) ((y : ℝ) - 2 * t) := by
  have ha := g.on_side hr.1 hr.2.2.1 (.inl rfl)
  have h₁ := h x y 0 hu hv (by omega) (by omega)
    (by norm_num [Contact, visits, hx.ne', hy.ne', hn, Edge])
  have h₂ := h x 0 y hu (by omega) hv (by omega)
    (by norm_num [Contact, visits, hx.ne', hy.ne', hn, Edge])
  rw [decide_eq_false hx.ne', decide_eq_false hy.ne', Nat.cast_zero, zero_sub,
    ← neg_mul] at h₁ h₂
  rw [ha.1, ha.2]
  exact ⟨h₁, h₂⟩

private lemma opposite_step (hr : Room t b none j) (g : Calibrated t none j (fee q) P)
    (h : Separated t b none j q P r) (hb : 3 * t < b) :
    |(2 * (t : ℝ) + 1) * (P.A - P.B)| ≤ P.A + P.B - P.C - r := by
  have ht := hr.1
  have hn : 3 * t + 1 ≠ 0 := by omega
  have ne : 3 * t - 1 ≠ 0 := by omega
  have aux (y z : ℕ) (hy : y ≤ b) (hz : z ≤ b) (he : y + z = 6 * t)
      (y₀ : y ≠ 0) (z₀ : z ≠ 0) (e : y ≠ z) :
      P.eval t t + r ≤ P.eval ((y : ℝ) - 2 * t) ((z : ℝ) - 2 * t) := by
    have h₁ := h 0 y z (by omega) hy hz (by omega) (by
      norm_num [Contact, visits, y₀, z₀, e, Edge]
      omega)
    rw [decide_eq_false y₀, decide_eq_false z₀] at h₁
    rw [g.opposite ht]
    exact h₁
  have e₁ := aux (3 * t + 1) (3 * t - 1) hb (by omega) (by omega) hn ne (by omega)
  have e₂ := aux (3 * t - 1) (3 * t + 1) (by omega) hb (by omega) ne hn (by omega)
  have em : ((3 * t - 1 : ℕ) : ℝ) - 2 * t = t - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have ep : ((3 * t + 1 : ℕ) : ℝ) - 2 * t = t + 1 := by push_cast; ring
  rw [em, ep] at e₁ e₂
  obtain ⟨hl, hm⟩ := g.slopes ht
  unfold Surface.eval value at e₁ e₂
  rw [hl, hm] at e₁ e₂
  exact abs_le.mpr ⟨by linarith only [e₁], by linarith only [e₂]⟩

/-- All the tested moves have slack at least the claimed gap. -/
lemma Separated.inner (h : Separated t b none j q P r) (hr : Room t b none j)
    (hj : 1 ≤ j) (hk : j ≤ t) (g : Calibrated t none j (fee q) P) :
    InnerGap t b j P r := by
  have ht := hr.1
  have hb := hr.2.1
  have hr' := hr.2.2.2.1
  obtain ⟨hl, hm⟩ := g.slopes ht
  have e := edge_step hr g h (3 * t + j - 1) (3 * t - j + 1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have p : ((3 * t - j + 1 : ℕ) : ℝ) - 2 * t = (t : ℝ) - j + 1 := by
    push_cast [Nat.cast_sub (show j ≤ 3 * t by omega)]
    ring
  rw [p] at e
  unfold Surface.eval value at e
  rw [hl, hm] at e
  have low (hh : 3 * t + j < b + 1) :
      r ≤ 2 * (t * P.C - ((t : ℝ) - j) * P.A) ∧
      r ≤ 2 * (t * P.C - ((t : ℝ) - j) * P.B) := by
    have a := edge_step hr g h (3 * t + j + 1) (3 * t - j - 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have m : ((3 * t - j - 1 : ℕ) : ℝ) - 2 * t = (t : ℝ) - j - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [m] at a
    unfold Surface.eval value at a
    rw [hl, hm] at a
    exact ⟨by linarith only [a.1], by linarith only [a.2]⟩
  exact ⟨h.cross ht hb g, ⟨by linarith only [e.1], fun hh => (low hh).1⟩,
    ⟨by linarith only [e.2], fun hh => (low hh).2⟩, opposite_step hr g h⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## A constant-size sharp test of departure cost

For arbitrary trip quotes the number of comparisons is at most ten.
The bound is independent of the capacities and sample size. The
interpolant need only be computed on the original six rows.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- At most six comparisons in an adjacent regime and seven in a transfer regime. -/
def LocalGap (t b : ℕ) (P : Surface) (r : ℝ) : Prop :=
  if (selectRows t b).1 = none then InnerGap t b (selectRows t b).2 P r
    else OuterGap P.A P.B P.C P.L P.M r

/-- Include up to three allowed single-location loads for a general quote. -/
def FareGap (t b : ℕ) (q : Quote) (P : Surface) (r : ℝ) : Prop :=
  LocalGap t b P r ∧ PureGap t b q P r

variable {t b : ℕ} {q : Quote} {P : Surface} {r d : ℝ}

/-- For nonnegative proposed bounds the finite list suffices and is necessary. -/
lemma fare_gap_iff (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b (fee q) P)
    (hn : 0 ≤ d) :
    FareGap t b q P d ↔ ∀ l, Fits t b l → ¬Marked t b l → d ≤ slack t (fee q) P l := by
  rw [← separated_iff ht hb]
  have hr := (selected ht hb).room
  unfold FareGap LocalGap
  unfold Prices at h
  rcases branches ht hb with ⟨a, ha, hu⟩ | ⟨he, hj, hk⟩
  · rw [ha] at hr h ⊢
    simp only [reduceCtorEq, ↓reduceIte]
    exact ⟨fun x => (outer_gap_grid hr hu h hn x.1).separated hr h x.2,
      fun x => ⟨x.outer ht hb, x.pure ht⟩⟩
  rw [he] at hr h ⊢
  simp only [↓reduceIte]
  exact ⟨fun x => (x.1.grid ht hj hk hn h).separated hr h x.2,
    fun x => ⟨x.inner hr hj hk h, x.pure ht⟩⟩

/-- The numerical threshold of the tests is the true margin whenever
the reference design is optimal. -/
lemma fare_gap_threshold (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b (fee q) P)
    (hr : Margin t b (fee q) P r) (hn : 0 ≤ d) :
    FareGap t b q P d ↔ d ≤ r := by
  rw [fare_gap_iff ht hb h hn]
  constructor
  · intro ha
    obtain ⟨l, hl, hw, eq⟩ := hr.1
    exact (ha _ hl hw).trans eq.le
  intro ha l hl hw
  exact ha.trans (hr.2 ⟨l, hl, hw, rfl⟩)

variable {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}

/-- The coefficient `d` is guaranteed simultaneously over every admissible design
if and only if the finite tests pass. The converse uses a sampling design, even
when the coefficient is challenged on just one feasible load. -/
theorem quote_guarantee (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b (fee q) P) (hn : 0 ≤ d) :
    (∀ D : SamplingDesign U, HasSampleSize D (6 * t) → PreservesSRS D (6 * t) hm →
      d * charge c D (leak t b) ≤ charge c D (fee q) - rule t b (fee q)) ↔ FareGap t b q P d := by
  obtain ⟨r, hr⟩ := exists_margin hc ht hb (fee q) P
  rw [fare_gap_threshold ht hb h hr hn]
  constructor
  · intro ha
    obtain ⟨ε, hε, hi⟩ := departure_interval hc hm ht hb h hr
    obtain ⟨D, hs, hd, hl, he⟩ := hi ε hε.le le_rfl
    have hi' := ha D hs hd
    rw [hl, he, add_sub_cancel_left] at hi'
    exact (mul_le_mul_iff_left₀ hε).mp hi'
  intro he D hs hd
  exact (mul_le_mul_of_nonneg_right he (departure_nonneg c D t b)).trans
    (departure_bound hc ht hb h hr hs hd)

/-- Positive feasibility of these tests is equivalent to retaining the
unique optimum in load law. -/
lemma quote_unique (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b (fee q) P) :
    (∀ R : SamplingDesign U, HasSampleSize R (6 * t) → PreservesSRS R (6 * t) hm →
      charge c R (fee q) ≤ rule t b (fee q) → ∀ G, charge c R G = rule t b G) ↔
      ∃ d : ℝ, 0 < d ∧ FareGap t b q P d := by
  obtain ⟨r, hr⟩ := exists_margin hc ht hb (fee q) P
  rw [retains_unique hc hm ht hb h hr]
  exact ⟨fun hr' => ⟨r, hr', (fare_gap_threshold ht hb h hr hr'.le).mpr le_rfl⟩,
    fun ⟨_, hd, he⟩ => hd.trans_le ((fare_gap_threshold ht hb h hr hd.le).mp he)⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Seven comparisons for additive travel costs

The residual inequalities at feasible one-location samples follow
with the same margin. Thus removing them costs nothing even for
the sharp stability constant.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

variable {t b a j : ℕ} {i : Option ℕ} {x y z r : ℝ} {P : Surface}

private lemma solo_gap (hr : Room t b i j)
    (h : Calibrated t i j (fee (additive x y z)) P)
    (hm : 6 * t ≤ b + 1 → r ≤ soloLarge P t j ∧
      r ≤ soloSmall P t j ∧ r ≤ soloSmall P.mirror t j) :
    PureGap t b (additive x y z) P r := by
  have f := h.opposite hr.1
  obtain ⟨g, k⟩ := h.on_side hr.1 hr.2.2.1 (.inl rfl)
  unfold save additive at f g k
  norm_num at f g k
  constructor
  · intro hu
    have he := (hm hu).1
    unfold soloLarge at he
    simp only [neg_mul] at he
    norm_num [save, additive]
    linarith only [he, k, g]
  intro hu
  obtain ⟨h₁, h₂⟩ := (hm (by omega)).2
  unfold soloSmall at h₁ h₂
  simp only [Surface.mirror_eval, neg_mul] at h₁ h₂
  constructor
  · norm_num [save, additive]
    linarith only [h₁, f, g]
  norm_num [save, additive]
  linarith only [h₂, f, k]

private lemma outside (hr : Room t b (some a) (a + 1)) (ha : 2 * a + 1 ≤ t)
    (h : Calibrated t (some a) (a + 1) (fee (additive x y z)) P)
    (hn : 0 ≤ r) (hc : OuterGap P.A P.B P.C P.L P.M r) :
    PureGap t b (additive x y z) P r := by
  have g := h.outer hr ha
  have hs := hc.steps hn
  apply solo_gap hr h
  intro _
  push_cast
  have h₁ := outer_pure (P := P) g hs
  have h₂ := outer_pure (P := P.mirror) g.mirror hs.mirror
  have e := (abs_le.mp hc.left).1
  have u := (abs_nonneg _).trans hc.left
  have v := (abs_nonneg _).trans hc.right
  exact ⟨le_trans (by linarith only [e]) h₁.1,
    le_trans (by linarith only [u]) h₁.2, le_trans (sub_nonneg.mp v) h₂.2⟩

private lemma inside (hr : Room t b none (selectRows t b).2)
    (he : (selectRows t b).1 = none)
    (h : Calibrated t none (selectRows t b).2 (fee (additive x y z)) P)
    (hn : 0 ≤ r) (hc : InnerGap t b (selectRows t b).2 P r) :
    PureGap t b (additive x y z) P r := by
  apply solo_gap hr h
  intro hp
  obtain ⟨hj, ht, hb⟩ := pure_regime hr.1 hp he
  obtain ⟨hl, hm⟩ := h.slopes hr.1
  have h₄ : (4 : ℝ) ≤ t := by exact_mod_cast ht
  rw [hj] at hc ⊢
  have aux (A : ℝ) (ha : SideGap t b 2 A P.C r) : BothSides t 2 A P.C := by
    have h₁ := ha.plus
    have h₂ := ha.minus hb
    push_cast at h₁ h₂
    exact ⟨by linarith only [h₂, hn], by linarith only [h₁, hn]⟩
  have ha := aux _ hc.left
  have hB := aux _ hc.right
  have h₁ := inner_pure h₄ hl hm ha hB
  have h₂ := inner_pure (P := P.mirror) h₄ hm hl hB ha
  push_cast
  exact ⟨hc.cross.trans h₁.1, hc.cross.trans h₁.2, hc.cross.trans h₂.2⟩

/-- No pure comparison is needed to measure the exact nonnegative gap. -/
lemma additive_gap (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Prices t b (fee (additive x y z)) P) (hn : 0 ≤ r) :
    FareGap t b (additive x y z) P r ↔ LocalGap t b P r := by
  refine ⟨And.left, fun h₀ => ⟨h₀, ?_⟩⟩
  have hr := (selected ht hb).room
  unfold LocalGap at h₀
  unfold Prices at h
  rcases branches ht hb with ⟨a, ha, hu⟩ | ⟨he, _, _⟩
  · rw [ha] at hr h h₀
    simp only [reduceCtorEq, ↓reduceIte] at h₀
    exact outside hr hu h hn h₀
  rw [he] at hr h
  rw [ite_eq_left he] at h₀
  exact inside hr he h hn h₀

/-- Compute the interpolant once. The same at most seven tests evaluate
every proposed nonnegative lower bound on marginal departure cost. -/
theorem additive_guarantee {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}
    (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U) (ht : 1 ≤ t)
    (hb : 3 * t ≤ b) (x y z : ℝ) :
    let F := fee (additive x y z)
    ∃ P, Prices t b F P ∧ ∀ d : ℝ, 0 ≤ d →
      ((∀ D : SamplingDesign U, HasSampleSize D (6 * t) → PreservesSRS D (6 * t) hm →
        d * charge c D (leak t b) ≤ charge c D F - rule t b F) ↔ LocalGap t b P d) := by
  intro F
  have a := selected ht hb
  obtain ⟨P, h⟩ := calibrate a.room a.independent F
  exact ⟨P, h, fun _ hd => (quote_guarantee hc hm ht hb h hd).trans
    (additive_gap ht hb h hd)⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites
