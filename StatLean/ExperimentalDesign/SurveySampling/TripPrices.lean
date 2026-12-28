import StatLean.ExperimentalDesign.SurveySampling.LoadPerturbations

/-!
# Which trip quotes preserve optimality of the six-load policy?

A quote charges any real amount for each set of visited sites. We interpolate the
six policy costs, then check a constant number of comparisons, including only the
feasible single-site loads. For sums of site fees none of the single-site tests
is needed.

For related local tests in discrete convex analysis see K. Murota, Discrete
Convex Analysis, SIAM (2003), Chapter 7. Our argument works directly with
quadratic identities. We derive the boundary conditions for the piecewise
constant visit charge and prove necessity on actual feasible samples.
-/

/-!
## Local tariff checks on the three-site interior

On the all-visited part of the load plane, the objective minus the
interpolating minorant is quadratic in two integer deviations. After
a sign reversal this is the two-variable quadratic L-natural-convex
test of K. Murota, Discrete Convex Analysis: Extended Theory with
Applications, (6.42) and Theorem 9.12(1) of the author's manuscript.
A scalar interval intersection supplies an elementary certificate.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

/-- Quadratic part of the saving interpolant in the displacements of
the small sites from the common center. -/
def value (A B C L M x y : ℝ) : ℝ :=
  A * x ^ 2 + B * y ^ 2 + C * x * y + L * x + M * y

/-- Step-size restriction satisfied by every integer. -/
def Step (x : ℝ) : Prop := |x| ≤ x ^ 2

/-- Every difference of two actual counts is a valid step. -/
lemma step_of_counts (i j : ℕ) : Step ((i : ℝ) - j) := by
  unfold Step
  rcases lt_trichotomy i j with h | h | h
  · have ht : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    rw [abs_of_neg (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - i by linarith)
      (show 0 ≤ (j : ℝ) - i - 1 by linarith)]
  · simp [h]
  have ht : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
  rw [abs_of_pos (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ (i : ℝ) - j by linarith)
    (show 0 ≤ (i : ℝ) - j - 1 by linarith)]

variable {A B C L M x y : ℝ}

/-- One-dimensional bound on a shifted integer lattice. -/
lemma axis (hl : |L| ≤ A) (hx : Step x) : 0 ≤ A * x ^ 2 + L * x := by
  have ha := (abs_nonneg _).trans hl
  have h := (mul_le_mul_of_nonneg_right hl (abs_nonneg x)).trans
    (mul_le_mul_of_nonneg_left hx ha)
  rw [← abs_mul] at h
  linarith only [(abs_le.mp h).1]

private lemma split_linear (hc : 0 ≤ C) (ha : C ≤ 2 * A) (hb : C ≤ 2 * B)
    (hl : |L| ≤ A) (hm : |M| ≤ B) (hd : |L - M| ≤ A + B - C) :
    ∃ u, |L - u| ≤ A - C / 2 ∧ |M - u| ≤ B - C / 2 ∧ |u| ≤ C / 2 := by
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  let u := max (-(C / 2)) (max (L - A + C / 2) (M - B + C / 2))
  have h₁ : u ≤ C / 2 := by
    unfold u
    rw [max_le_iff, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h₂ : u ≤ L + A - C / 2 := by
    unfold u
    rw [max_le_iff, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h₃ : u ≤ M + B - C / 2 := by
    unfold u
    rw [max_le_iff, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h₄ : -(C / 2) ≤ u := le_max_left _ _
  have h₅ : L - A + C / 2 ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have h₆ : M - B + C / 2 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨u, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨h₄, h₁⟩⟩ <;>
    linarith

/-- Six local inequalities certify the whole interior. It suffices that
each coordinate and their sum are integer steps. -/
lemma interior (hc : 0 ≤ C) (ha : C ≤ 2 * A) (hb : C ≤ 2 * B)
    (hl : |L| ≤ A) (hm : |M| ≤ B) (hd : |L - M| ≤ A + B - C)
    (hx : Step x) (hy : Step y) (hz : Step (x + y)) :
    0 ≤ value A B C L M x y := by
  obtain ⟨u, h₁, h₂, h₃⟩ := split_linear hc ha hb hl hm hd
  unfold value
  linarith only [axis h₁ hx, axis h₂ hy, axis h₃ hz]

/-- A positive margin on all six steps controls a squared displacement
throughout the lattice. -/
lemma interior_margin {e : ℝ} (hc : 0 ≤ C)
    (ha : C ≤ 2 * (A - e)) (hb : C ≤ 2 * (B - e))
    (hl : |L| ≤ A - e) (hm : |M| ≤ B - e) (hd : |L - M| ≤ A + B - C - 2 * e)
    (hx : Step x) (hy : Step y) (hz : Step (x + y)) :
    e * (x ^ 2 + y ^ 2) ≤ value A B C L M x y := by
  have h := interior hc ha hb hl hm (by linarith only [hd]) hx hy hz
  unfold value at h ⊢
  linarith only [h]

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Tariff checks for two adjacent rows on the boundary

The two contact locations on each outer edge force a linear relation
between the slope and the quadratic coefficients. Six inequalities at
the center imply the missing-site check everywhere on the opposite
edge. The unused singleton tariffs are unrestricted in this module.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

variable {t c A B C L M x y : ℝ}

/-- The four axial and two diagonal inequalities. -/
structure SixSteps (A B C L M : ℝ) : Prop where
  /-- Either direction along the first coordinate. -/
  left : |L| ≤ A
  /-- Either direction along the second coordinate. -/
  right : |M| ≤ B
  /-- A transfer between the two small sites. -/
  transfer : |L - M| ≤ A + B - C

/-- The constants of the two boundary rows differ by one. The parameter
c is the sum of their shifts, either one or three. -/
structure Adjacent (t c A B C L M : ℝ) : Prop where
  /-- Nontrivial sample size. -/
  size : 1 ≤ t
  /-- Positive separation between the center and the edge. -/
  low : 1 ≤ c
  /-- Only the active shifts are considered. -/
  high : c ≤ t
  /-- Slope forced by equality at both horizontal contacts. -/
  first : L = 2 * t * C - (2 * t - c) * A
  /-- Slope forced by equality at both vertical contacts. -/
  second : M = 2 * t * C - (2 * t - c) * B

private lemma constraints (ht : 1 ≤ t) (hc : 1 ≤ c) (h : c ≤ t)
    (he : L = 2 * t * C - (2 * t - c) * A) (hl : |L| ≤ A) :
    0 ≤ C ∧ C ≤ A := by
  have ha := (abs_nonneg _).trans hl
  obtain ⟨h₁, h₂⟩ := abs_le.mp hl
  have hp : 0 < 2 * t := by linarith
  constructor
  · apply (mul_nonneg_iff_of_pos_left hp).mp
    linarith only [h₁, he, mul_nonneg (show 0 ≤ 2 * t - c - 1 by linarith) ha]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [he, h₂, mul_nonneg (sub_nonneg.mpr hc) ha]

/-- The shape conditions required for local optimality follow from
the four axial checks and the two pairs of boundary contacts. -/
lemma Adjacent.shape (h : Adjacent t c A B C L M) (hs : SixSteps A B C L M) :
    0 ≤ C ∧ C ≤ A ∧ C ≤ B :=
  ⟨(constraints h.size h.low h.high h.first hs.left).1,
    (constraints h.size h.low h.high h.first hs.left).2,
    (constraints h.size h.low h.high h.second hs.right).2⟩

/-- All three locations visited. -/
lemma Adjacent.interior (h : Adjacent t c A B C L M) (hs : SixSteps A B C L M)
    (hx : Step x) (hy : Step y) (hz : Step (x + y)) : 0 ≤ value A B C L M x y := by
  obtain ⟨hc, ha, hb⟩ := h.shape hs
  exact Tariff.interior hc (by linarith) (by linarith) hs.left hs.right hs.transfer hx hy hz

/-- The opposite edge needs no further inequality. The possible difference
between the small sites is already controlled more tightly at the center. -/
lemma Adjacent.opposite (h : Adjacent t c A B C L M) (hs : SixSteps A B C L M)
    (hx : Step x) :
    value A B C L M t t ≤ value A B C L M (t + x) (t - x) := by
  have he : L - M = -((2 * t - c) * (A - B)) := by rw [h.first, h.second]; ring
  have hp : 0 ≤ c := le_trans zero_le_one h.low
  have hq : c ≤ 2 * t - c := by linarith [h.high]
  have hd := hs.transfer
  rw [he, abs_neg, abs_mul, abs_of_nonneg (hp.trans hq)] at hd
  have hb : |c * (A - B)| ≤ A + B - C := by
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans hd
  have hn := axis hb hx
  unfold value
  rw [h.first, h.second]
  linarith only [hn]

/-- On a boundary with adjacent contact loads the difference factors
into consecutive integer terms. -/
lemma along {j : ℝ} (h : L = 2 * t * C - (2 * t - (2 * j - 1)) * A)
    (ha : 0 ≤ A) (hx : Step (x - (t - j))) :
    value A B C L M (t - j) (-2 * t) ≤ value A B C L M x (-2 * t) := by
  have he : 0 ≤ (x - (t - j)) ^ 2 - (x - (t - j)) :=
    sub_nonneg.mpr ((le_abs_self _).trans hx)
  unfold value
  rw [h]
  linarith only [mul_nonneg ha he]

/-- Three tests suffice when the sample size is six. -/
lemma Adjacent.small (h : Adjacent 1 1 A B C L M)
    (hu : 0 ≤ value A B C L M 1 0) (hl : 0 ≤ value A B C L M (-1) 0)
    (hr : 0 ≤ value A B C L M 0 (-1)) : SixSteps A B C L M := by
  unfold value at hu hl hr
  have e := h.first
  have f := h.second
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## When two inner transfers enter the optimal design

The active tariff plane now has zeroes at the origin and both negative
unit vectors. Its least value at any other all-visited lattice point is
the cross coefficient. A nonnegative test may be redundant for optimality
even when it is indispensable for the sharp quantitative margin.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

variable {A B C t j x y : ℝ}

/-- Either a displacement is zero or minus one, or the adjacent product
is at least two. -/
def NextStep (x : ℝ) : Prop := x = 0 ∨ x = -1 ∨ 2 ≤ x * (x + 1)

/-- Count differences have the stated separation. -/
lemma next_of_counts (a b : ℕ) : NextStep ((a : ℝ) - b) := by
  unfold NextStep
  rcases lt_trichotomy a b with h | h | h
  · by_cases he : a + 1 = b
    · right
      left
      have e : (a : ℝ) + 1 = b := by exact_mod_cast he
      linarith
    have h₂ : (a : ℝ) + 2 ≤ b := by exact_mod_cast (show a + 2 ≤ b by omega)
    right
    right
    nlinarith [mul_nonneg (show 0 ≤ (b : ℝ) - a - 2 by linarith)
      (show 0 ≤ (b : ℝ) - a + 1 by linarith)]
  · left
    rw [h, sub_self]
  have h₁ : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
  right
  right
  nlinarith [mul_nonneg (show 0 ≤ (a : ℝ) - b - 1 by linarith)
    (show 0 ≤ (a : ℝ) - b + 2 by linarith)]

private lemma pair_gap (h : NextStep x) : 0 ≤ x * (x + 1) := by
  rcases h with h | h | h <;> nlinarith

private lemma transfer (A B C x y : ℝ) :
    value A B C A B x y =
      (A - C / 2) * (x * (x + 1)) + (B - C / 2) * (y * (y + 1)) +
        C / 2 * ((x + y) * (x + y + 1)) := by
  unfold value
  ring

/-- Off the three contact points the value is at least C. All three
contacts do have value zero. The lower bound is attained at (-1,-1). -/
lemma transfer_margin (hc : 0 ≤ C) (ha : C ≤ A) (hb : C ≤ B)
    (hx : NextStep x) (hy : NextStep y) (hz : NextStep (x + y)) :
    (value A B C A B x y = 0 ∧
      ((x = 0 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1))) ∨
      C ≤ value A B C A B x y := by
  by_cases h : (x = 0 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1)
  · left
    refine ⟨?_, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold value <;> ring
  right
  have he : 2 ≤ x * (x + 1) + y * (y + 1) + (x + y) * (x + y + 1) := by
    have px := pair_gap hx
    have py := pair_gap hy
    have pz := pair_gap hz
    rcases hx with hx | hx | hx
    · rcases hy with hy | hy | hy
      · exact (h (.inl ⟨hx, hy⟩)).elim
      · exact (h (.inr (.inr ⟨hx, hy⟩))).elim
      linarith
    · rcases hy with hy | hy | hy
      · exact (h (.inr (.inl ⟨hx, hy⟩))).elim
      · rw [hx, hy]
        norm_num
      linarith
    linarith
  rw [transfer]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (pair_gap hx),
    mul_nonneg (sub_nonneg.mpr hb) (pair_gap hy), mul_le_mul_of_nonneg_left he hc]

/-- Nonnegativity on every three-site sample follows, also for a flat plane. -/
lemma transfer_nonneg (hc : 0 ≤ C) (ha : C ≤ A) (hb : C ≤ B)
    (hx : NextStep x) (hy : NextStep y) (hz : NextStep (x + y)) :
    0 ≤ value A B C A B x y ∧ value A B C A B (-1) (-1) = C := by
  refine ⟨?_, by unfold value; ring⟩
  rcases transfer_margin hc ha hb hx hy hz with he | he
  · exact he.1.ge
  exact hc.trans he

/-- Comparing to the two neighbors of a boundary point, when both fit. -/
def BothSides (t j A C : ℝ) : Prop :=
  (t - j) * A ≤ t * C ∧ t * C ≤ (t - j + 1) * A

/-- Comparing to the only neighbor when the large site is at capacity. -/
def OneSide (t j A C : ℝ) : Prop :=
  0 ≤ C ∧ t * C ≤ (t - j + 1) * A

lemma BothSides.one (h : BothSides t j A C) (ht : 0 < t) (hj : j ≤ t) :
    OneSide t j A C := by
  have hp : 0 ≤ A := by linarith only [h.1, h.2]
  exact ⟨(mul_nonneg_iff_of_pos_left ht).mp
    ((mul_nonneg (sub_nonneg.mpr hj) hp).trans h.1), h.2⟩

lemma OneSide.bound (h : OneSide t j A C) (ht : 1 ≤ t) (hj : 1 ≤ j) (hk : j ≤ t) :
    C ≤ A := by
  have hp : 0 < t := by linarith
  have hn : 0 ≤ A := (mul_nonneg_iff_of_pos_left (show 0 < t - j + 1 by linarith)).mp
    ((mul_nonneg hp.le h.1).trans h.2)
  exact (mul_le_mul_iff_right₀ hp).mp (h.2.trans
    (mul_le_mul_of_nonneg_right (by linarith) hn))

/-- Comparisons on an unrestricted edge. -/
lemma BothSides.edge (h : BothSides t j A C) (hx : Step (x - (t - j))) :
    value A B C A B (t - j) (-2 * t) ≤ value A B C A B x (-2 * t) := by
  have hl : |(2 * (t - j) + 1) * A - 2 * t * C| ≤ A :=
    abs_le.mpr ⟨by linarith only [h.1, h.2], by linarith only [h.1, h.2]⟩
  unfold value
  linarith only [axis hl hx]

/-- Comparison along the half edge allowed by the capacity. -/
lemma OneSide.edge (h : OneSide t j A C) (ht : 1 ≤ t) (hj : 1 ≤ j) (hk : j ≤ t)
    (hx : Step (x - (t - j))) (hr : t - j ≤ x) :
    value A B C A B (t - j) (-2 * t) ≤ value A B C A B x (-2 * t) := by
  have ha := h.1.trans (h.bound ht hj hk)
  have hm := (le_abs_self _).trans hx
  unfold value
  linarith only [mul_le_mul_of_nonneg_left hm ha, mul_le_mul_of_nonneg_right h.2
    (sub_nonneg.mpr hr)]

/-- Neighbors of the balanced point suffice on the opposite edge. -/
lemma opposite_transfer (h : |(2 * t + 1) * (A - B)| ≤ A + B - C) (hx : Step x) :
    value A B C A B t t ≤ value A B C A B (t + x) (t - x) := by
  unfold value
  linarith only [axis h hx]

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Centered polynomials for visit prices

The two small-site counts are the free coordinates on the fixed-total plane.
Interpolation uses six loads. We evaluate each quadratic by a common expected
value on all designs satisfying the precision constraints.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- Coefficients in the two displacements of the smaller sites. -/
structure Surface where
  /-- Quadratic term in the first displacement. -/
  A : ℝ
  /-- Quadratic term in the second displacement. -/
  B : ℝ
  /-- Mixed coefficient, without a factor of two. -/
  C : ℝ
  /-- First slope. -/
  L : ℝ
  /-- Second slope. -/
  M : ℝ

/-- A polynomial vanishing at the equal split. -/
def Surface.eval (P : Surface) (x y : ℝ) : ℝ := value P.A P.B P.C P.L P.M x y

/-- Evaluate the polynomial on a row of actual counts. -/
def Surface.row (P : Surface) (t : ℕ) (l : Fin 3 → ℕ) : ℝ :=
  P.eval ((l 1 : ℝ) - 2 * t) ((l 2 : ℝ) - 2 * t)

/-- Coefficients obtained by eliminating the first count. -/
def fromFeatures (t d e f g k : ℝ) : Surface :=
  ⟨e + f + k, e + f - k, 2 * e + 4 * f, -d - 2 * t * e - 3 * t * f + g + t * k,
    -d - 2 * t * e - 3 * t * f - g - t * k⟩

variable {t b : ℕ} {i : Option ℕ} {j : ℕ} {l : Fin 3 → ℕ}

/-- The change of basis is an identity on all feasible loads. -/
lemma expand_features (hl : Fits t b l) (a d e f g k : ℝ) :
    evalRow t a d e f g k l = a + (fromFeatures t d e f g k).row t l := by
  have he : (l 0 : ℝ) + l 1 + l 2 = 6 * (t : ℝ) := by exact_mod_cast hl.2.2.2
  unfold evalRow loadProduct shift imbalance skew skewContrast contrast
  rw [show (l 0 : ℝ) = 6 * (t : ℝ) - l 1 - l 2 by linarith only [he]]
  dsimp [Surface.row, Surface.eval, fromFeatures, value]
  ring

private lemma basis (P : Surface) (t : ℝ) :
    ∃ d e f g k, fromFeatures t d e f g k = P := by
  obtain ⟨A, B, C, L, M⟩ := P
  let e := A + B - C / 2
  let f := (C - A - B) / 2
  let k := (A - B) / 2
  refine ⟨-(L + M) / 2 - 2 * t * e - 3 * t * f, e, f, (L - M) / 2 - t * k, k, ?_⟩
  unfold fromFeatures e f k
  congr 1 <;> ring

variable {F : (Fin 3 → ℕ) → ℝ} {P : Surface}

/-- Agreement with the savings against the all-visited price at six rows. -/
def Calibrated (t : ℕ) (i : Option ℕ) (j : ℕ) (F : (Fin 3 → ℕ) → ℝ) (P : Surface) : Prop :=
  ∀ l, OnRows t (first t i) (side t j) l → P.row t l = F (center t) - F l

/-- No condition on the quoted prices is needed for interpolation. -/
lemma calibrate (hr : Room t b i j) (hi : IndependentRows t (first t i) (side t j))
    (F : (Fin 3 → ℕ) → ℝ) : ∃ P, Calibrated t i j F P := by
  obtain ⟨a, d, e, f, g, k, h⟩ := interpolate hr.1 hi fun l => F (center t) - F l
  have ha := h (center t) (.inl rfl)
  rw [(eval_fixed _ _ _ _ _ _ _).1, sub_self] at ha
  refine ⟨fromFeatures t d e f g k, fun l hl => ?_⟩
  have he := h l hl
  rwa [expand_features (row_properties hr hl).1, ha, zero_add] at he

variable {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}

/-- The interpolated charge has constant expectation for all competitors. -/
lemma surface_mean (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (P : Surface) (a : ℝ) :
    ∃ z, FixedMean c t hm (fun l => a - P.row t l) z := by
  obtain ⟨d, e, f, g, k, h⟩ := basis P t
  have hx := fixed_polynomial hc hm ht hb 0 d e f g k
  refine ⟨a - (0 + d * excess t b + e * (excess t b * ((b : ℝ) + 1)) +
      f * (excess t b * (3 * (t : ℝ) + 1))), fun D hs hd => ?_⟩
  rw [← hx D hs hd, charge, charge]
  conv_rhs => rw [← pmfExpect_const D a, ← pmfExpect_sub]
  apply pmfExpect_congr_on_support
  intro s hw
  rw [expand_features (counts_fit hc (hs s hw)), h, zero_add]

/-- Pointwise criterion for retaining exactly the original six-row policy. -/
lemma calibrated_iff (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Calibrated t (selectRows t b).1 (selectRows t b).2 F P) :
    IsLeast {z | ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
      PreservesSRS D (6 * t) hm ∧ charge c D F = z} (rule t b F) ↔
      ∀ l, Fits t b l → F (center t) - F l ≤ P.row t l := by
  have a := selected ht hb
  let H := fun l => F (center t) - P.row t l
  obtain ⟨z, hz⟩ := surface_mean hc hm ht hb P (F (center t))
  have e (l) (hl : OnRows t (first t (selectRows t b).1) (side t (selectRows t b).2) l) :
      H l = F l := by
    unfold H
    rw [h l hl, sub_sub_cancel]
  have h₀ := price_iff hc a.room a.independent a.positive hz e
  obtain ⟨D, hs, hd, hD⟩ := exact_design hc ht hb hm
  have hm₀ : rule t b F = z := by
    rw [← hD F, ← hz D hs hd, charge]
    have w := a.positive
    rw [hD F, hD H, rule, rule, ← w.expect ht, ← w.expect ht]
    exact pmfExpect_congr_on_support _ fun k _ => (e _ (choices_on_rows _ _ _ k)).symm
  rw [hm₀, h₀]
  simp only [sub_le_comm]

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Trip prices and the four possible supports

A price is specified by the three absence indicators. Only the seven nonempty
visit patterns can occur. The three pure samples are treated separately.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- Each argument tells whether the corresponding site was skipped. -/
abbrev Quote := Bool → Bool → Bool → ℝ

/-- The bill on a load vector. A quote can be asymmetric or non-additive. -/
def fee (q : Quote) (l : Fin 3 → ℕ) : ℝ :=
  q (decide (l 0 = 0)) (decide (l 1 = 0)) (decide (l 2 = 0))

/-- Savings against going to all three sites. Negative savings are allowed. -/
def save (q : Quote) (a b c : Bool) : ℝ := q false false false - q a b c

/-- A test at each possible pure sample. -/
def Pure (t b : ℕ) (q : Quote) (P : Surface) : Prop :=
  (6 * t ≤ b + 1 → save q false true true ≤ P.eval (-2 * t) (-2 * t)) ∧
  (6 * t ≤ b → save q true false true ≤ P.eval (4 * t) (-2 * t) ∧
    save q true true false ≤ P.eval (-2 * t) (4 * t))

/-- The full list of load inequalities, before any reduction. -/
def AllLoads (t b : ℕ) (q : Quote) (P : Surface) : Prop :=
  ∀ l, Fits t b l → fee q (center t) - fee q l ≤ P.row t l

variable {t b a j : ℕ} {i : Option ℕ} {q : Quote} {P : Surface}

/-- Branch information used in the finite tests. -/
lemma branches (ht : 1 ≤ t) (hb : 3 * t ≤ b) :
    let w := selectRows t b
    (∃ a, w = (some a, a + 1) ∧ 2 * a + 1 ≤ t) ∨
      (w.1 = none ∧ 1 ≤ w.2 ∧ w.2 ≤ t) := by
  dsimp only [selectRows]
  split
  · exact .inl ⟨0, rfl, ht⟩
  rename_i h
  have h₂ : 2 ≤ t := by
    by_contra h'
    have e : t = 1 := by omega
    subst t
    norm_num at h
    omega
  split
  · exact .inr ⟨rfl, le_rfl, ht⟩
  split
  · have h₃ : 3 ≤ t := by
      by_contra h'
      have e : t = 2 := by omega
      subst t
      norm_num at h
      omega
    exact .inl ⟨1, rfl, h₃⟩
  exact .inr ⟨rfl, by decide, h₂⟩

lemma fee_center (ht : 1 ≤ t) (q : Quote) :
    fee q (center t) = q false false false := by
  simp [fee, center, show t ≠ 0 by omega]

/-- Direct evaluation of a test given its three natural counts. -/
lemma AllLoads.at_counts (h : AllLoads t b q P) (ht : 1 ≤ t)
    (x y z : ℕ) (hx : x ≤ b + 1) (hy : y ≤ b) (hz : z ≤ b)
    (hs : x + y + z = 6 * t) :
    save q (decide (x = 0)) (decide (y = 0)) (decide (z = 0)) ≤
      P.eval (y - 2 * (t : ℝ)) (z - 2 * (t : ℝ)) := by
  have e := h ![x, y, z] ⟨hx, hy, hz, hs⟩
  rw [fee_center ht] at e
  exact e

/-- A pure-sample test is necessary whenever the site has enough people. -/
lemma AllLoads.pure (h : AllLoads t b q P) (ht : 1 ≤ t) : Pure t b q P := by
  have hn : 6 * t ≠ 0 := by omega
  constructor
  · intro hx
    simpa [show t ≠ 0 by omega] using h.at_counts ht (6 * t) 0 0 hx
      (by omega) (by omega) (by omega)
  intro hx
  have e : ((6 * t : ℕ) : ℝ) - 2 * t = 4 * t := by push_cast; ring
  constructor
  · have u := h.at_counts ht 0 (6 * t) 0 (by omega) hx (by omega) (by omega)
    rw [decide_eq_false hn, e, Nat.cast_zero, zero_sub, ← neg_mul] at u
    exact u
  have u := h.at_counts ht 0 0 (6 * t) (by omega) (by omega) hx (by omega)
  rw [decide_eq_false hn, e, Nat.cast_zero, zero_sub, ← neg_mul] at u
  exact u

/-- The balanced omission fixes the price on the opposite edge. -/
lemma Calibrated.opposite (h : Calibrated t i j (fee q) P) (ht : 1 ≤ t) :
    P.eval t t = save q true false false := by
  have e := h (missed t) (.inr (.inl rfl))
  rw [fee_center ht] at e
  have key : ((3 * t : ℕ) : ℝ) - 2 * t = t := by push_cast; ring
  have hn : 3 * t ≠ 0 := by omega
  change P.eval (↑(3 * t) - 2 * t) (↑(3 * t) - 2 * t) =
    _ - q true (decide (3 * t = 0)) (decide (3 * t = 0)) at e
  rw [key, decide_eq_false hn] at e
  exact e

/-- The two orientations of a row fix the two other prices. -/
lemma Calibrated.on_side (h : Calibrated t i j (fee q) P) (ht : 1 ≤ t)
    (ha : a ≤ 2) (hr : a = j ∨ i = some a) :
    P.eval ((t : ℝ) - a) (-2 * t) = save q false false true ∧
    P.eval (-2 * t) ((t : ℝ) - a) = save q false true false := by
  have hx : OnRows t (first t i) (side t j) (side t a) ∧
      OnRows t (first t i) (side t j) (turn (side t a)) := by
    rcases hr with rfl | rfl
    · exact ⟨.inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr rfl)))⟩
    exact ⟨.inr (.inr (.inl (.inl rfl))), .inr (.inr (.inl (.inr rfl)))⟩
  have e := h _ hx.1
  have d := h _ hx.2
  have key : ((3 * t - a : ℕ) : ℝ) - 2 * t = (t : ℝ) - a := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [fee_center ht] at e d
  have h₀ : 3 * t + a ≠ 0 := by omega
  have h₁ : 3 * t - a ≠ 0 := by omega
  change P.eval (↑(3 * t - a) - 2 * t) ((↑(0 : ℕ) : ℝ) - 2 * t) =
    _ - q (decide (3 * t + a = 0)) (decide (3 * t - a = 0)) true at e
  change P.eval ((↑(0 : ℕ) : ℝ) - 2 * t) (↑(3 * t - a) - 2 * t) =
    _ - q (decide (3 * t + a = 0)) true (decide (3 * t - a = 0)) at d
  rw [key, Nat.cast_zero, zero_sub, ← neg_mul, decide_eq_false h₀, decide_eq_false h₁] at e d
  exact ⟨e, d⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## From four regions back to all attainable visit costs

Use two free integer counts. The origin corresponds to a balanced allocation.
All choices of signs of the seven bills are allowed. This step includes the
capacity truncation on both small-site edges.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- Inequalities on all-visited loads and on each of the three edges. -/
structure Grid (t b j : ℕ) (P : Surface) : Prop where
  /-- Both centered displacements can vary. -/
  full : ∀ y z : ℕ, 0 ≤ P.eval (y - 2 * (t : ℝ)) (z - 2 * (t : ℝ))
  /-- The third site is skipped. -/
  horizontal : ∀ y : ℕ, 6 * t ≤ b + 1 + y →
    P.eval ((t : ℝ) - j) (-2 * t) ≤ P.eval (y - 2 * (t : ℝ)) (-2 * t)
  /-- The second site is skipped. -/
  vertical : ∀ z : ℕ, 6 * t ≤ b + 1 + z →
    P.eval (-2 * t) ((t : ℝ) - j) ≤ P.eval (-2 * t) (z - 2 * (t : ℝ))
  /-- The large site is skipped. -/
  opposite : ∀ y z : ℕ, y ≤ b → z ≤ b → y + z = 6 * t →
    P.eval t t ≤ P.eval (y - 2 * (t : ℝ)) (z - 2 * (t : ℝ))

variable {t b j : ℕ} {i : Option ℕ} {q : Quote} {P : Surface}

/-- Combining the edge inequalities requires checking only feasible pure samples. -/
lemma Grid.all (h : Grid t b j P) (hr : Room t b i j)
    (hp : Calibrated t i j (fee q) P) (hu : Pure t b q P) : AllLoads t b q P := by
  have ht := hr.1
  have edge := hp.on_side ht hr.2.2.1 (.inl rfl)
  have far := hp.opposite ht
  have ez : ((↑(0 : ℕ) : ℝ) - 2 * t) = -2 * t := by simp
  have ee : ((6 * t : ℕ) : ℝ) - 2 * t = 4 * t := by push_cast; ring
  intro l hl
  obtain ⟨hx, hy, hz, hs⟩ := hl
  rw [fee_center ht, fee, Surface.row]
  by_cases x : l 0 = 0
  · rw [decide_eq_true x]
    by_cases y : l 1 = 0
    · have z : l 2 ≠ 0 := by omega
      rw [decide_eq_true y, decide_eq_false z, y, ez, show l 2 = 6 * t by omega, ee]
      exact (hu.2 (by omega)).2
    rw [decide_eq_false y]
    by_cases z : l 2 = 0
    · rw [decide_eq_true z, z, ez, show l 1 = 6 * t by omega, ee]
      exact (hu.2 (by omega)).1
    rw [decide_eq_false z]
    exact far.ge.trans (h.opposite _ _ hy hz (by omega))
  rw [decide_eq_false x]
  by_cases y : l 1 = 0
  · rw [decide_eq_true y, y, ez]
    by_cases z : l 2 = 0
    · rw [decide_eq_true z, z, ez]
      exact hu.1 (by omega)
    rw [decide_eq_false z]
    exact edge.2.ge.trans (h.vertical _ (by omega))
  rw [decide_eq_false y]
  by_cases z : l 2 = 0
  · rw [decide_eq_true z, z, ez]
    exact edge.1.ge.trans (h.horizontal _ (by omega))
  rw [decide_eq_false z, sub_self]
  exact h.full _ _

/-- Integer displacements also obey the lattice inequalities after addition. -/
lemma lattice_full (t y z : ℕ) :
    Step (y - 2 * (t : ℝ)) ∧ Step (z - 2 * (t : ℝ)) ∧
    Step (y - 2 * (t : ℝ) + (z - 2 * (t : ℝ))) := by
  refine ⟨by simpa using step_of_counts y (2 * t), by simpa using step_of_counts z (2 * t), ?_⟩
  have h := step_of_counts (y + z) (4 * t)
  push_cast at h
  rwa [show (y : ℝ) - 2 * t + (z - 2 * (t : ℝ)) = y + z - 4 * (t : ℝ) by ring]

/-- Displacements along an edge, relative to its contact. -/
lemma lattice_edge (y : ℕ) (hj : j ≤ 3 * t) :
    Step (y - 2 * (t : ℝ) - (t - j)) := by
  have h := step_of_counts y (3 * t - j)
  rw [Nat.cast_sub hj] at h
  push_cast at h
  rwa [show (y : ℝ) - 2 * t - (t - j) = y - (3 * (t : ℝ) - j) by ring]

/-- The exchange of small sites also exchanges the two univariate coefficients. -/
lemma swap_value (A B C L M x y : ℝ) :
    value A B C L M x y = value B A C M L y x := by
  unfold value
  ring

/-- A displacement parallel to the edge missing the first site. -/
lemma opposite_grid (t y z : ℕ) (he : y + z = 6 * t) :
    ∃ r : ℝ, Step r ∧ (y : ℝ) - 2 * t = t + r ∧ (z : ℝ) - 2 * t = t - r := by
  have hh : (y : ℝ) + z = 6 * (t : ℝ) := by exact_mod_cast he
  exact ⟨y - 3 * (t : ℝ), by simpa using step_of_counts y (3 * t), by ring, by linarith⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Local tariff tests when both extra rows are boundary rows

The tests are expressed in terms of six nearest all-site samples.
At sample size six the two neighbouring roots remove three of the tests.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- The three tests at t=1 and six tests for larger sample sizes. -/
def OuterChecks (t : ℕ) (P : Surface) : Prop :=
  if t = 1 then 0 ≤ P.eval 1 0 ∧ 0 ≤ P.eval (-1) 0 ∧ 0 ≤ P.eval 0 (-1)
  else SixSteps P.A P.B P.C P.L P.M

variable {t b a j : ℕ} {q : Quote} {P : Surface}

/-- Every displacement involving all sites is charged the same price. -/
lemma AllLoads.full (h : AllLoads t b q P) (ht : 1 ≤ t) (y z : ℕ)
    (hy : 0 < y) (hz : 0 < z) (hu : y ≤ b) (hv : z ≤ b)
    (ha : y + z < 6 * t) (hl : 6 * t ≤ b + 1 + y + z) :
    0 ≤ P.eval ((y : ℝ) - 2 * t) ((z : ℝ) - 2 * t) := by
  have he := h.at_counts ht (6 * t - (y + z)) y z (by omega) hu hv (by omega)
  rw [decide_eq_false (show 6 * t - (y + z) ≠ 0 by omega), decide_eq_false hy.ne',
    decide_eq_false hz.ne', save, sub_self] at he
  exact he

lemma AllLoads.neighbours (h : AllLoads t b q P) (ht : 1 ≤ t) (hb : 3 * t ≤ b) :
    SixSteps P.A P.B P.C P.L P.M := by
  have aux (y z : ℕ) (hy : 2 * t - 1 ≤ y) (hz : 2 * t - 1 ≤ z)
      (hu : y ≤ 2 * t + 1) (hv : z ≤ 2 * t + 1) (hi : y + z ≤ 4 * t + 1) :
      0 ≤ P.eval ((y : ℝ) - 2 * t) ((z : ℝ) - 2 * t) :=
    h.full ht y z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have x₁ := aux (2 * t + 1) (2 * t) (by omega) (by omega) (by omega) (by omega) (by omega)
  have x₂ := aux (2 * t - 1) (2 * t) (by omega) (by omega) (by omega) (by omega) (by omega)
  have y₁ := aux (2 * t) (2 * t + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have y₂ := aux (2 * t) (2 * t - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have z₁ := aux (2 * t + 1) (2 * t - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have z₂ := aux (2 * t - 1) (2 * t + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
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

/-- Testing the entire grid implies the reduced list of inequalities. -/
lemma AllLoads.outer (h : AllLoads t b q P) (ht : 1 ≤ t) (hb : 3 * t ≤ b) :
    OuterChecks t P := by
  have hs := h.neighbours ht hb
  unfold OuterChecks
  split
  · obtain ⟨hl, hu⟩ := abs_le.mp hs.left
    have hr := (abs_le.mp hs.right).2
    unfold Surface.eval value
    exact ⟨by linarith, by linarith, by linarith⟩
  exact hs

/-- Successive contacts on both edges impose two linear relations. -/
lemma Calibrated.outer (hr : Room t b (some a) (a + 1)) (ha : 2 * a + 1 ≤ t)
    (h : Calibrated t (some a) (a + 1) (fee q) P) :
    Adjacent t (2 * ((a : ℝ) + 1) - 1) P.A P.B P.C P.L P.M := by
  have h₀ := h.on_side hr.1 (hr.2.2.2.2 a rfl).1 (.inr rfl)
  have h₁ := h.on_side hr.1 hr.2.2.1 (.inl rfl)
  have ex := h₀.1.trans h₁.1.symm
  have ey := h₀.2.trans h₁.2.symm
  unfold Surface.eval value at ex ey
  push_cast at ex ey
  have ht : 1 ≤ (t : ℝ) := by exact_mod_cast hr.1
  have hb : (2 : ℝ) * a + 1 ≤ t := by exact_mod_cast ha
  exact ⟨ht, by linarith [Nat.cast_nonneg (α := ℝ) a], by linarith,
    by linear_combination ex, by linear_combination ey⟩

/-- The finite tests imply all grid inequalities in the adjacent case. -/
lemma outer_grid (hr : Room t b (some a) (a + 1)) (ha : 2 * a + 1 ≤ t)
    (h : Calibrated t (some a) (a + 1) (fee q) P) (hc : OuterChecks t P) :
    Grid t b (a + 1) P := by
  have g := h.outer hr ha
  have hs : SixSteps P.A P.B P.C P.L P.M := by
    unfold OuterChecks at hc
    split at hc
    · rename_i he
      have h₀ : a = 0 := by omega
      subst a t
      norm_num at g
      exact g.small hc.1 hc.2.1 hc.2.2
    exact hc
  have ht := hr.1
  have hj := hr.2.2.1
  have hm : a + 1 ≤ 3 * t := by omega
  have hs₁ := (g.shape hs).1
  have hs₂ := g.shape hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y z
    obtain ⟨hx, hy, hz⟩ := lattice_full t y z
    exact g.interior hs hx hy hz
  · intro y _
    have hy := lattice_edge y hm
    rw [Nat.cast_add, Nat.cast_one] at hy
    rw [Nat.cast_add, Nat.cast_one]
    exact along g.first (hs₁.trans hs₂.2.1) hy
  · intro z _
    have hz := lattice_edge z hm
    rw [Nat.cast_add, Nat.cast_one] at hz
    unfold Surface.eval
    rw [Nat.cast_add, Nat.cast_one, swap_value, swap_value P.A]
    exact along g.second (hs₁.trans hs₂.2.2) hz
  intro y z _ _ he
  obtain ⟨x, hx, hy, hz⟩ := opposite_grid t y z he
  rw [hy, hz]
  exact g.opposite hs hx

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Necessary checks for the support with two inner transfers

On each omitted-site edge inspect the immediate neighbours of the contact.
When the larger site is full, one edge test is replaced by an all-site test.
The opposite edge has no additional feasible load if the small sites are full.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- Three, five, or six scalar checks, depending on the capacities. -/
def InnerChecks (t b j : ℕ) (P : Surface) : Prop :=
  t * P.C ≤ ((t : ℝ) - j + 1) * P.A ∧
  t * P.C ≤ ((t : ℝ) - j + 1) * P.B ∧
  (if b + 1 = 3 * t + j then 0 ≤ P.C
    else ((t : ℝ) - j) * P.A ≤ t * P.C ∧ ((t : ℝ) - j) * P.B ≤ t * P.C) ∧
  (3 * t < b → |(2 * (t : ℝ) + 1) * (P.A - P.B)| ≤ P.A + P.B - P.C)

variable {t b j : ℕ} {q : Quote} {P : Surface}

/-- The two transfer contacts make the slopes equal the respective square terms. -/
lemma Calibrated.slopes (h : Calibrated t none j (fee q) P) (ht : 1 ≤ t) :
    P.L = P.A ∧ P.M = P.B := by
  have h₁ := h (first t none) (.inr (.inr (.inl (.inl rfl))))
  have h₂ := h (turn (first t none)) (.inr (.inr (.inl (.inr rfl))))
  have nt : 2 * t ≠ 0 := by omega
  have nn : 2 * t - 1 ≠ 0 := by omega
  have hn : 2 * t + 1 ≠ 0 := by omega
  have em : ((2 * t - 1 : ℕ) : ℝ) - 2 * t = -1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have ez : ((2 * t : ℕ) : ℝ) - 2 * t = 0 := by push_cast; ring
  rw [fee_center ht] at h₁ h₂
  change P.eval (↑(2 * t - 1) - 2 * t) (↑(2 * t) - 2 * t) =
    _ - q (decide (2 * t + 1 = 0)) (decide (2 * t - 1 = 0)) (decide (2 * t = 0)) at h₁
  change P.eval (↑(2 * t) - 2 * t) (↑(2 * t - 1) - 2 * t) =
    _ - q (decide (2 * t + 1 = 0)) (decide (2 * t = 0)) (decide (2 * t - 1 = 0)) at h₂
  rw [em, ez, decide_eq_false hn, decide_eq_false nn, decide_eq_false nt] at h₁ h₂
  unfold Surface.eval value at h₁ h₂
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

private lemma edge_neighbour (hr : Room t b none j)
    (g : Calibrated t none j (fee q) P) (h : AllLoads t b q P)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hu : x ≤ b + 1) (hv : y ≤ b)
    (he : x + y = 6 * t) :
    P.eval ((t : ℝ) - j) (-2 * t) ≤ P.eval ((y : ℝ) - 2 * t) (-2 * t) ∧
    P.eval (-2 * t) ((t : ℝ) - j) ≤ P.eval (-2 * t) ((y : ℝ) - 2 * t) := by
  have ha := g.on_side hr.1 hr.2.2.1 (.inl rfl)
  have h₁ := h.at_counts hr.1 x y 0 hu hv (by omega) (by omega)
  have h₂ := h.at_counts hr.1 x 0 y hu (by omega) hv (by omega)
  rw [decide_eq_false hx.ne', decide_eq_false hy.ne', Nat.cast_zero, zero_sub,
    ← neg_mul] at h₁ h₂
  exact ⟨ha.1.le.trans h₁, ha.2.le.trans h₂⟩

private lemma opposite_test (hr : Room t b none j) (g : Calibrated t none j (fee q) P)
    (h : AllLoads t b q P) (hb : 3 * t < b) :
    |(2 * (t : ℝ) + 1) * (P.A - P.B)| ≤ P.A + P.B - P.C := by
  have ht := hr.1
  have h₁ := h.at_counts ht 0 (3 * t + 1) (3 * t - 1) (by omega) hb (by omega) (by omega)
  have h₂ := h.at_counts ht 0 (3 * t - 1) (3 * t + 1) (by omega) (by omega) hb (by omega)
  have em : ((3 * t - 1 : ℕ) : ℝ) - 2 * t = t - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have ep : ((3 * t + 1 : ℕ) : ℝ) - 2 * t = t + 1 := by push_cast; ring
  have hn : 3 * t + 1 ≠ 0 := by omega
  have ne : 3 * t - 1 ≠ 0 := by omega
  rw [em, ep, decide_eq_false hn, decide_eq_false ne] at h₁ h₂
  have e₁ := (g.opposite ht).le.trans h₁
  have e₂ := (g.opposite ht).le.trans h₂
  obtain ⟨hl, hm⟩ := g.slopes ht
  unfold Surface.eval value at e₁ e₂
  rw [hl, hm] at e₁ e₂
  exact abs_le.mpr ⟨by linarith only [e₁], by linarith only [e₂]⟩

/-- The necessity proof uses only the immediate tests, not a continuum of loads. -/
lemma AllLoads.inner (h : AllLoads t b q P) (hr : Room t b none j)
    (hj : 1 ≤ j) (hk : j ≤ t) (g : Calibrated t none j (fee q) P) :
    InnerChecks t b j P := by
  have ht := hr.1
  have hb := hr.2.1
  have hr' := hr.2.2.2.1
  obtain ⟨hl, hm⟩ := g.slopes ht
  have e := edge_neighbour hr g h (3 * t + j - 1) (3 * t - j + 1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have p : ((3 * t - j + 1 : ℕ) : ℝ) - 2 * t = (t : ℝ) - j + 1 := by
    push_cast [Nat.cast_sub (show j ≤ 3 * t by omega)]
    ring
  rw [p] at e
  unfold Surface.eval value at e
  rw [hl, hm] at e
  refine ⟨by linarith only [e.1], by linarith only [e.2], ?_, opposite_test hr g h⟩
  split
  · have a := h.full ht (2 * t - 1) (2 * t - 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have m : ((2 * t - 1 : ℕ) : ℝ) - 2 * t = -1 := by
      push_cast [Nat.cast_sub (show 1 ≤ 2 * t by omega)]
      ring
    rw [m] at a
    unfold Surface.eval value at a
    rw [hl, hm] at a
    linarith only [a]
  have a := edge_neighbour hr g h (3 * t + j + 1) (3 * t - j - 1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have m : ((3 * t - j - 1 : ℕ) : ℝ) - 2 * t = (t : ℝ) - j - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [m] at a
  unfold Surface.eval value at a
  rw [hl, hm] at a
  exact ⟨by linarith only [a.1], by linarith only [a.2]⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## At most nine scalar tests for arbitrary route prices

Trip prices are arbitrary. The design being tested draws a fixed number
of people, preserves the precision of simple random sampling for all
responses, and minimizes the expected number of visited sites. The result
compares the price of this policy with every other admissible design.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- The nearer endpoint may be imposed by the capacity of the larger site. -/
def EdgeTests (t b j : ℕ) (A C : ℝ) : Prop :=
  if b + 1 = 3 * t + j then OneSide t j A C else BothSides t j A C

variable {t b j : ℕ} {A B C : ℝ} {q : Quote} {P : Surface}

private lemma split_tests (h : InnerChecks t b j P) :
    EdgeTests t b j P.A P.C ∧ EdgeTests t b j P.B P.C := by
  obtain ⟨h₁, h₂, hc, _⟩ := h
  unfold EdgeTests
  split at hc
  · rename_i e
    rw [ite_eq_left e, ite_eq_left e]
    exact ⟨⟨hc, h₁⟩, ⟨hc, h₂⟩⟩
  rename_i e
  rw [ite_eq_right e, ite_eq_right e]
  exact ⟨⟨hc.1, h₁⟩, ⟨hc.2, h₂⟩⟩

lemma EdgeTests.bounds (h : EdgeTests t b j A C) (ht : 1 ≤ t)
    (hj : 1 ≤ j) (hk : j ≤ t) : 0 ≤ C ∧ C ≤ A := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hk' : (j : ℝ) ≤ t := by exact_mod_cast hk
  have e : OneSide t j A C := by
    unfold EdgeTests at h
    split at h
    · exact h
    exact h.one (by linarith) hk'
  exact ⟨e.1, e.bound ht' hj' hk'⟩

lemma EdgeTests.suffice (h : EdgeTests t b j A C) (ht : 1 ≤ t)
    (hj : 1 ≤ j) (hk : j ≤ t) (y : ℕ) (hy : 6 * t ≤ b + 1 + y) :
    value A B C A B ((t : ℝ) - j) (-2 * t) ≤
      value A B C A B (y - 2 * (t : ℝ)) (-2 * t) := by
  have hm : j ≤ 3 * t := by omega
  have hx := lattice_edge y hm
  unfold EdgeTests at h
  split at h
  · have he : 3 * t ≤ j + y := by omega
    have he' : 3 * (t : ℝ) ≤ j + (y : ℝ) := by exact_mod_cast he
    exact h.edge (by exact_mod_cast ht) (by exact_mod_cast hj) (by exact_mod_cast hk)
      hx (by linarith only [he'])
  exact h.edge hx

private lemma next_full (t y z : ℕ) :
    NextStep (y - 2 * (t : ℝ)) ∧ NextStep (z - 2 * (t : ℝ)) ∧
    NextStep (y - 2 * (t : ℝ) + (z - 2 * (t : ℝ))) := by
  refine ⟨by simpa using next_of_counts y (2 * t), by simpa using next_of_counts z (2 * t), ?_⟩
  have h := next_of_counts (y + z) (4 * t)
  push_cast at h
  rwa [show (y : ℝ) - 2 * t + (z - 2 * (t : ℝ)) = y + z - 4 * (t : ℝ) by ring]

/-- The finite tests imply the grid inequalities in the transfer case. -/
lemma inner_grid (hr : Room t b none j) (hj : 1 ≤ j) (hk : j ≤ t)
    (h : Calibrated t none j (fee q) P) (hc : InnerChecks t b j P) :
    Grid t b j P := by
  have ht := hr.1
  obtain ⟨hl, hm⟩ := h.slopes ht
  obtain ⟨ha, hb⟩ := split_tests hc
  obtain ⟨hn, h₁⟩ := ha.bounds ht hj hk
  have h₂ := (hb.bounds ht hj hk).2
  constructor
  · intro y z
    obtain ⟨hx, hy, hz⟩ := next_full t y z
    rw [Surface.eval, hl, hm]
    exact (transfer_nonneg hn h₁ h₂ hx hy hz).1
  · intro y hy
    unfold Surface.eval
    rw [hl, hm]
    exact ha.suffice ht hj hk y hy
  · intro z hz
    unfold Surface.eval
    rw [hl, hm, swap_value, swap_value P.A]
    exact hb.suffice ht hj hk z hz
  intro y z hy hz he
  by_cases hw : 3 * t < b
  · obtain ⟨r, h₀, ey, ez⟩ := opposite_grid t y z he
    unfold Surface.eval
    rw [hl, hm, ey, ez]
    exact opposite_transfer (hc.2.2.2 hw) h₀
  have e : ((3 * t : ℕ) : ℝ) - 2 * t = t := by push_cast; ring
  rw [show y = 3 * t by omega, show z = 3 * t by omega, e]

/-- A fixed number of inequalities. The first group costs at most six tests.
The second group costs at most three, only for feasible one-site samples. -/
def Checks (t b : ℕ) (q : Quote) (P : Surface) : Prop :=
  (if (selectRows t b).1 = none then InnerChecks t b (selectRows t b).2 P
    else OuterChecks t P) ∧ Pure t b q P

/-- The finite price test is exact even at the endpoints. -/
lemma checks_iff (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Calibrated t (selectRows t b).1 (selectRows t b).2 (fee q) P) :
    Checks t b q P ↔ AllLoads t b q P := by
  have hr := (selected ht hb).room
  unfold Checks
  rcases branches ht hb with ⟨a, ha, hu⟩ | ⟨he, hj, hk⟩
  · rw [ha] at hr h ⊢
    simp only [reduceCtorEq, ↓reduceIte]
    exact ⟨fun x => (outer_grid hr hu h x.1).all hr h x.2,
      fun x => ⟨x.outer ht hb, x.pure ht⟩⟩
  rw [he] at hr h
  rw [ite_eq_left he]
  exact ⟨fun x => (inner_grid hr hj hk h x.1).all hr h x.2,
    fun x => ⟨x.inner hr hj hk h, x.pure ht⟩⟩

/-- The six-row design remains optimal for a trip quote exactly when the
interpolated savings pass the constant-size test. The interpolation exists
for every quote and does not use any unknown responses. -/
theorem finite_price_test {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}
    (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (q : Quote) :
    ∃ P, Calibrated t (selectRows t b).1 (selectRows t b).2 (fee q) P ∧
      (IsLeast {z | ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
        PreservesSRS D (6 * t) hm ∧ charge c D (fee q) = z} (rule t b (fee q)) ↔
          Checks t b q P) := by
  have a := selected ht hb
  obtain ⟨P, h⟩ := calibrate a.room a.independent (fee q)
  exact ⟨P, h, (calibrated_iff hc hm ht hb h).trans (checks_iff ht hb h).symm⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Margins on one - site samples for additive prices

For independent charges at the three sites the prices on the three pure
samples are already determined. This section gives quantitative lower bounds
for their slack. The individual prices need not be nonnegative.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- Reversing the roles of the two smaller sites. -/
def Surface.mirror (P : Surface) : Surface := ⟨P.B, P.A, P.C, P.M, P.L⟩

/-- Extra cost above the interpolant for a sample at the large site only. -/
def soloLarge (P : Surface) (t j : ℝ) : ℝ :=
  P.eval (-2 * t) (-2 * t) - P.eval (-2 * t) (t - j) - P.eval (t - j) (-2 * t)

/-- Extra cost above the interpolant for a sample at the first small site only. -/
def soloSmall (P : Surface) (t j : ℝ) : ℝ :=
  P.eval (4 * t) (-2 * t) - P.eval t t - P.eval (t - j) (-2 * t)

variable {P : Surface} {t j : ℝ}

lemma Surface.mirror_eval (P : Surface) (x y : ℝ) :
    P.mirror.eval x y = P.eval y x := by
  dsimp only [Surface.mirror, Surface.eval]
  exact swap_value _ _ _ _ _ _ _

lemma SixSteps.mirror {A B C L M : ℝ} (h : SixSteps A B C L M) :
    SixSteps B A C M L :=
  ⟨h.right, h.left, by rw [abs_sub_comm, add_comm B A]; exact h.transfer⟩

lemma Adjacent.mirror {A B C L M c : ℝ} (h : Adjacent t c A B C L M) :
    Adjacent t c B A C M L := ⟨h.size, h.low, h.high, h.second, h.first⟩

/-- Bounds include the cost of at least one tested step on either type of pure sample. -/
lemma outer_pure (g : Adjacent t (2 * j - 1) P.A P.B P.C P.L P.M)
    (h : SixSteps P.A P.B P.C P.L P.M) :
    P.A + P.L ≤ soloLarge P t j ∧ P.A ≤ soloSmall P t j := by
  have ht := g.size
  have hj := g.low
  have hc := g.high
  obtain ⟨hn, ha, hb⟩ := g.shape h
  have hA := hn.trans ha
  have hB := hn.trans hb
  have htj : 0 ≤ t - j := by linarith
  have hj' : 0 ≤ j - 1 := by linarith
  have hp : 0 ≤ t := by linarith
  have hr : 0 ≤ 2 * j - 1 := by linarith
  unfold soloLarge soloSmall Surface.eval value
  rw [g.first, g.second]
  constructor
  · have h₁ := mul_nonneg (mul_nonneg htj (show 0 ≤ t - j + 1 by linarith)) (add_nonneg hA hB)
    have h₂ := mul_nonneg (show 0 ≤ 2 * t - (2 * j - 1) - 1 by linarith) hA
    have h₃ := mul_nonneg (show 0 ≤ 4 * t ^ 2 - 2 * t by nlinarith) hn
    linarith only [h₁, h₂, h₃]
  have h₁ := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg (mul_nonneg hp hr) hA
  have h₃ := mul_nonneg (mul_nonneg (show 0 ≤ j by linarith) hj') hA
  have h₄ := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hc)) hB
  have h₅ := mul_nonneg (show 0 ≤ 5 * t ^ 2 - 1 by nlinarith) hA
  linarith only [h₁, h₂, h₃, h₄, h₅]

/-- A one-site sample in the transfer regime costs at least the cross coefficient. -/
lemma inner_pure (ht : 4 ≤ t) (hl : P.L = P.A) (hm : P.M = P.B)
    (ha : BothSides t 2 P.A P.C) (hb : BothSides t 2 P.B P.C) :
    P.C ≤ soloLarge P t 2 ∧ P.C ≤ soloSmall P t 2 := by
  have ht' : 1 ≤ t := by linarith
  have hn : 2 ≤ t := by linarith
  have h₀ := ha.one (by linarith) hn
  have hc := h₀.1
  have hA := h₀.bound ht' (by norm_num) hn
  have hB := (hb.one (by linarith) hn).bound ht' (by norm_num) hn
  have hp := hc.trans hA
  have hq := hc.trans hB
  have hba : P.B ≤ 2 * P.A := by
    apply (mul_le_mul_iff_right₀ (show 0 < t - 2 by linarith)).mp
    linarith only [hb.1, mul_le_mul_of_nonneg_left hA (show 0 ≤ t by linarith),
      mul_nonneg (sub_nonneg.mpr ht) hp]
  unfold soloLarge soloSmall Surface.eval value
  rw [hl, hm]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr ht')
    have h₂ := mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.mpr ht')
    have h₃ := mul_nonneg (show 0 ≤ 6 * t * (t - 1) - 1 by nlinarith) hc
    linarith only [h₁, h₂, h₃]
  have h₁ := mul_le_mul_of_nonneg_left hba (show 0 ≤ t ^ 2 + t by nlinarith)
  have h₂ := mul_le_mul_of_nonneg_left hA (show 0 ≤ 7 * t ^ 2 + 4 * t by nlinarith)
  have h₃ := mul_nonneg (show 0 ≤ 5 * t ^ 2 - 3 by nlinarith) hp
  linarith only [h₁, h₂, h₃, hA]

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Six scalar checks suffice for additive trip prices

Each visited site charges a fixed price. The prices may differ and need not
be positive. No optimization over arbitrary load distributions remains.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- The cost of visiting each site once, independent of the number sampled there. -/
def additive (x y z : ℝ) : Quote := fun a b c =>
  (if a then 0 else x) + (if b then 0 else y) + (if c then 0 else z)

/-- Tests on the local steps only. -/
def LocalChecks (t b : ℕ) (P : Surface) : Prop :=
  if (selectRows t b).1 = none then InnerChecks t b (selectRows t b).2 P
    else OuterChecks t P

variable {t b a j : ℕ} {i : Option ℕ} {x y z : ℝ} {P : Surface}

/-- Single-site savings equal the sum of the two omitted-site savings. -/
lemma pure_of_solo (hr : Room t b i j)
    (h : Calibrated t i j (fee (additive x y z)) P)
    (hm : 6 * t ≤ b + 1 → 0 ≤ soloLarge P t j ∧
      0 ≤ soloSmall P t j ∧ 0 ≤ soloSmall P.mirror t j) :
    Pure t b (additive x y z) P := by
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

private lemma outer_solo (hr : Room t b (some a) (a + 1)) (ha : 2 * a + 1 ≤ t)
    (h : Calibrated t (some a) (a + 1) (fee (additive x y z)) P)
    (hc : OuterChecks t P) : Pure t b (additive x y z) P := by
  have g := h.outer hr ha
  have hs : SixSteps P.A P.B P.C P.L P.M := by
    unfold OuterChecks at hc
    split at hc
    · rename_i he
      have h₀ : a = 0 := by omega
      subst a t
      norm_num at g
      exact g.small hc.1 hc.2.1 hc.2.2
    exact hc
  apply pure_of_solo hr h
  intro _
  push_cast
  have h₁ := outer_pure (P := P) g hs
  have h₂ := outer_pure (P := P.mirror) g.mirror hs.mirror
  have e := (abs_le.mp hs.left).1
  have u := (abs_nonneg _).trans hs.left
  have v := (abs_nonneg _).trans hs.right
  exact ⟨le_trans (by linarith only [e]) h₁.1, u.trans h₁.2, v.trans h₂.2⟩

/-- In the transfer case any feasible one-site sample forces the large-sample regime. -/
lemma pure_regime (ht : 1 ≤ t) (hp : 6 * t ≤ b + 1) (he : (selectRows t b).1 = none) :
    (selectRows t b).2 = 2 ∧ 4 ≤ t ∧ 3 * t + 2 < b + 1 := by
  unfold selectRows at he ⊢
  split at he
  · contradiction
  rename_i ha
  have h₄ : 4 ≤ t := by
    by_contra h'
    have w : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases w with rfl | rfl | rfl <;> norm_num at ha <;> omega
  have hn : b ≠ 3 * t := by omega
  rw [ite_eq_right ha, ite_eq_right hn]
  rw [ite_eq_right hn] at he
  split at he
  · contradiction
  rename_i e
  rw [ite_eq_right e]
  exact ⟨rfl, h₄, by omega⟩

private lemma transfer_solo (hr : Room t b none (selectRows t b).2)
    (he : (selectRows t b).1 = none)
    (h : Calibrated t none (selectRows t b).2 (fee (additive x y z)) P)
    (hc : InnerChecks t b (selectRows t b).2 P) : Pure t b (additive x y z) P := by
  apply pure_of_solo hr h
  intro hp
  obtain ⟨hj, ht, hb⟩ := pure_regime hr.1 hp he
  obtain ⟨hl, hm⟩ := h.slopes hr.1
  have h₄ : (4 : ℝ) ≤ t := by exact_mod_cast ht
  rw [hj] at hc ⊢
  obtain ⟨hu, hv, h₀, _⟩ := hc
  rw [ite_eq_right hb.ne'] at h₀
  push_cast at hu hv h₀ ⊢
  have ha : BothSides t 2 P.A P.C := ⟨h₀.1, hu⟩
  have hB : BothSides t 2 P.B P.C := ⟨h₀.2, hv⟩
  have h₁ := inner_pure h₄ hl hm ha hB
  have h₂ := inner_pure (P := P.mirror) h₄ hm hl hB ha
  have hn := (ha.one (by linarith) (by linarith)).1
  exact ⟨hn.trans h₁.1, hn.trans h₁.2, hn.trans h₂.2⟩

/-- At most six inequalities, with no extra checks for one-site samples. -/
lemma additive_checks (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Calibrated t (selectRows t b).1 (selectRows t b).2 (fee (additive x y z)) P) :
    Checks t b (additive x y z) P ↔ LocalChecks t b P := by
  refine ⟨And.left, fun h₀ => ⟨h₀, ?_⟩⟩
  have hr := (selected ht hb).room
  unfold LocalChecks at h₀
  rcases branches ht hb with ⟨a, ha, hu⟩ | ⟨he, _, _⟩
  · rw [ha] at hr h h₀
    simp only [reduceCtorEq, ↓reduceIte] at h₀
    exact outer_solo hr hu h h₀
  rw [he] at hr h
  rw [ite_eq_left he] at h₀
  exact transfer_solo hr he h h₀

/-- The local tests characterize the full comparison for any three real prices. -/
theorem additive_price_test {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}
    (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (x y z : ℝ) :
    ∃ P, Calibrated t (selectRows t b).1 (selectRows t b).2 (fee (additive x y z)) P ∧
      (IsLeast {v | ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
        PreservesSRS D (6 * t) hm ∧ charge c D (fee (additive x y z)) = v}
        (rule t b (fee (additive x y z))) ↔ LocalChecks t b P) := by
  obtain ⟨P, h, e⟩ := finite_price_test hc hm ht hb (additive x y z)
  exact ⟨P, h, e.trans (additive_checks ht hb h)⟩

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites
