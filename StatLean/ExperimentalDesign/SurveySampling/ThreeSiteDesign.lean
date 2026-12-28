import StatLean.ExperimentalDesign.SurveySampling.ThreeSiteBounds

/-!
# Minimum expected visits for site capacities (b + 1, b, b)

For a fixed sample size 6t and an ordinary sample mean preserving the precision
of simple random sampling for all populations, we construct a minimum-cost
design. Visits can be saved exactly when b is at least 3t. In this case six
specific labeled loads determine the unique optimal load distribution.
The law on people need not be unique.

The construction uses the moment reduction of Lahiri and Mukerjee, Statistica
Sinica 10 (2000), Lemma 2 and Theorem 1. The choice of six loads, integer
parameter regions, positive masses and classification of ties are derived here.
-/

/-!
## Frames for arbitrary prescribed site capacities

Use labeled individuals within each site. This constructs finite
populations witnessing the hypotheses on cluster sizes, including
empty sites.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SiteSampling

noncomputable section


variable {H : Type*} [Fintype H] [DecidableEq H]

/-- A canonical population for a given size at every site. -/
abbrev Roster (B : H → ℕ) := Σ h, Fin (B h)

/-- Assignment of each individual to a single site. -/
def location (B : H → ℕ) : Roster B → H := Sigma.fst

omit [DecidableEq H] in
lemma roster_size (B : H → ℕ) : Fintype.card (Roster B) = ∑ h, B h := by
  simp [Roster, Fintype.card_sigma]

lemma location_size (B : H → ℕ) (h : H) : #(frame (location B) h) = B h := by
  let f : Fin (B h) → Roster B := fun i => ⟨h, i⟩
  have hi : Function.Injective f := by
    intro i j he
    simpa [f] using he
  have he : frame (location B) h = univ.image f := by
    ext u
    rw [frame, mem_filter, mem_image]
    constructor
    · rcases u with ⟨a, i⟩
      rintro ⟨_, e⟩
      change a = h at e
      subst a
      exact ⟨i, mem_univ _, rfl⟩
    rintro ⟨i, _, rfl⟩
    exact ⟨mem_univ _, rfl⟩
  rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

/-- The first site has one extra individual. -/
def nearSizes (b : ℕ) : Fin 3 → ℕ := ![b + 1, b, b]

/-- Canonical frames in the nearly equal family. -/
lemma near_sized (b : ℕ) : Sized (location (nearSizes b)) b := by
  refine ⟨location_size _ _, location_size _ _, location_size _ _, ?_⟩
  rw [roster_size, Fin.sum_univ_three]
  simp [nearSizes]
  omega

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## Uniqueness on a six-point face

An interpolation argument works for arbitrary orientation weights in
the competing law. Two nonsingular two-by-two systems separate the
part invariant under exchange of the small locations from the part
which changes sign. No density or site-symmetry assumption is needed.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SixVisits

noncomputable section

/-- The symmetric and antisymmetric pairs of columns each have rank two. -/
def IndependentRows (t : ℕ) (r s : Fin 3 → ℕ) : Prop :=
  loadProduct t r * imbalance t s - loadProduct t s * imbalance t r ≠ 0 ∧
  skew r * skewContrast t s - skew s * skewContrast t r ≠ 0

/-- General quadratic on the fixed-total plane, in the five-moment basis. -/
def evalRow (t : ℕ) (a b c d e f : ℝ) (l : Fin 3 → ℕ) : ℝ :=
  a + b * shift t l + c * loadProduct t l + d * imbalance t l +
    e * skew l + f * skewContrast t l

private lemma solve {x y z w : ℝ} (h : x * w - z * y ≠ 0) (a b : ℝ) :
    ∃ u v : ℝ, u * x + v * y = a ∧ u * z + v * w = b := by
  refine ⟨(a * w - b * y) / (x * w - z * y), (x * b - z * a) / (x * w - z * y),
    ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

variable {t b : ℕ} {r s : Fin 3 → ℕ}

/-- Symmetric rows determine the intercept and linear term. -/
lemma eval_fixed (t : ℕ) (a u c d e f : ℝ) :
    evalRow t a u c d e f (center t) = a ∧
    evalRow t a u c d e f (missed t) = a - 2 * t * u := by
  simp [evalRow, loadProduct, imbalance, shift, skew, skewContrast, contrast, center, missed]
  ring_nf
  simp

private lemma eval_turn (t : ℕ) (r : Fin 3 → ℕ) (a u c d e f : ℝ) :
    evalRow t a u c d e f (turn r) =
      a + u * shift t r + c * loadProduct t r + d * imbalance t r -
        e * skew r - f * skewContrast t r := by
  simp [evalRow, loadProduct, imbalance, shift, skew, skewContrast, turn]
  ring

private lemma on_pair (t : ℕ) (r : Fin 3 → ℕ) (a u c d e f : ℝ)
    (F : (Fin 3 → ℕ) → ℝ)
    (hx : c * loadProduct t r + d * imbalance t r =
      (F r + F (turn r)) / 2 - (a + u * shift t r))
    (hy : e * skew r + f * skewContrast t r = (F r - F (turn r)) / 2)
    (l : Fin 3 → ℕ) (hl : EitherSide l r) : evalRow t a u c d e f l = F l := by
  rcases hl with rfl | rfl
  · unfold evalRow
    linarith only [hx, hy]
  rw [eval_turn]
  linarith only [hx, hy]

/-- Every statistic on the six rows agrees there with a quadratic in the loads. -/
lemma interpolate (ht : 1 ≤ t) (h : IndependentRows t r s)
    (F : (Fin 3 → ℕ) → ℝ) :
    ∃ a u c d e f, ∀ l, OnRows t r s l → evalRow t a u c d e f l = F l := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  let a := F (center t)
  let u := (a - F (missed t)) / (2 * t)
  let v (l : Fin 3 → ℕ) := (F l + F (turn l)) / 2 - (a + u * shift t l)
  let w (l : Fin 3 → ℕ) := (F l - F (turn l)) / 2
  obtain ⟨c, d, hr, hs⟩ := solve h.1 (v r) (v s)
  obtain ⟨e, f, hr', hs'⟩ := solve h.2 (w r) (w s)
  refine ⟨a, u, c, d, e, f, ?_⟩
  intro l hl
  rcases hl with rfl | rfl | h₁ | h₂
  · exact (eval_fixed t a u c d e f).1
  · rw [(eval_fixed t a u c d e f).2]
    unfold u
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * t ≠ 0)]
    ring
  · exact on_pair t r a u c d e f F hr hr' l h₁
  exact on_pair t s a u c d e f F hs hs' l h₂

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {P : PMF Ω} {Q : PMF Ω'}
  {L : Ω → Fin 3 → ℕ} {M : Ω' → Fin 3 → ℕ}

private lemma evaluate (hm : Moments t b P L) (a u c d e f : ℝ) :
    pmfExpect P (fun i => evalRow t a u c d e f (L i)) =
      a + u * excess t b + c * (excess t b * ((b : ℝ) + 1)) +
        d * (excess t b * (3 * (t : ℝ) + 1)) := by
  simp only [evalRow, pmfExpect_add, pmfExpect_smul, pmfExpect_const, hm.1, hm.2.1,
    hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, mul_zero, add_zero]

/-- The complete load law, including both orientations, is forced.
Equality for all real statistics includes indicators of individual loads. -/
lemma same_law (ht : 1 ≤ t) (h : IndependentRows t r s)
    (hp : Moments t b P L) (hq : Moments t b Q M)
    (hr : ∀ w ∈ P.support, OnRows t r s (L w))
    (hs : ∀ w ∈ Q.support, OnRows t r s (M w)) (F : (Fin 3 → ℕ) → ℝ) :
    pmfExpect P (fun w => F (L w)) = pmfExpect Q (fun w => F (M w)) := by
  obtain ⟨a, u, c, d, e, f, hi⟩ := interpolate ht h F
  calc
    _ = pmfExpect P (fun w => evalRow t a u c d e f (L w)) :=
      pmfExpect_congr_on_support P fun w hw => (hi _ (hr w hw)).symm
    _ = pmfExpect Q (fun w => evalRow t a u c d e f (M w)) := by
      rw [evaluate hp, evaluate hq]
    _ = _ := pmfExpect_congr_on_support Q fun w hw => hi _ (hs w hw)

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## From two positive row weights to a sampling design

The weights of the two reflected pairs solve two moment equations.
The mass missing the large location then restores its first moment.
The last remaining mass goes to the equal split. These four numbers
give all six probabilities and an implementation on actual people.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SiteSampling SixVisits

noncomputable section

/-- The two moment equations and positivity of the four masses. The
coefficients u and v are the pair probabilities divided by the excess. -/
structure Weights (t b : ℕ) (r s : Fin 3 → ℕ) (u v : ℝ) : Prop where
  /-- Positive scaled mass for the first reflected pair. -/
  left : 0 < u
  /-- Positive scaled mass for the second reflected pair. -/
  right : 0 < v
  /-- The sample omitting the large site has positive mass. -/
  omitted : 1 < u * shift t r + v * shift t s
  /-- Positive mass remains for the equal three-way split. -/
  middle : 4 * (t : ℝ) * (u + v) + 2 * (u * shift t r + v * shift t s - 1) < 3 * (b : ℝ) + 1
  /-- Balance the centered second moment of the large site. -/
  product : u * loadProduct t r + v * loadProduct t s = (b : ℝ) + 1
  /-- Match the difference of quadratic moments between the sites. -/
  contrast : u * imbalance t r + v * imbalance t s = 3 * (t : ℝ) + 1

/-- Mass of a sample that misses the large location. -/
def missProb (t b : ℕ) (r s : Fin 3 → ℕ) (u v : ℝ) : ℝ :=
  2 * (u * shift t r + v * shift t s - 1) / (3 * (b : ℝ) + 1)

/-- Full formula for every observable function of the labeled loads. -/
def forecast (t b : ℕ) (r s : Fin 3 → ℕ) (u v : ℝ) (F : (Fin 3 → ℕ) → ℝ) : ℝ :=
  let a := missProb t b r s u v
  let z := excess t b
  (1 - a - z * (u + v)) * F (center t) + a * F (missed t) +
    z * u / 2 * (F r + F (turn r)) + z * v / 2 * (F s + F (turn s))

/-- The six labeled possibilities. -/
def choices (t : ℕ) (r s : Fin 3 → ℕ) : Fin 6 → Fin 3 → ℕ :=
  ![center t, missed t, r, turn r, s, turn s]

/-- Probabilities in the same order as the choices. -/
def probabilities (t b : ℕ) (r s : Fin 3 → ℕ) (u v : ℝ) : Fin 6 → ℝ :=
  let a := missProb t b r s u v
  let z := excess t b
  ![1 - a - z * (u + v), a, z * u / 2, z * u / 2, z * v / 2, z * v / 2]

variable {t b j : ℕ} {i : Option ℕ} {r s : Fin 3 → ℕ} {u v : ℝ}

/-- Every row has positive probability. -/
lemma Weights.positive (h : Weights t b r s u v) (ht : 1 ≤ t) (a : Fin 6) :
    0 < probabilities t b r s u v a := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hz : 0 < excess t b := by unfold excess; positivity
  have hn : 0 < 3 * (b : ℝ) + 1 := by positivity
  have ha : 0 < missProb t b r s u v :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr h.omitted)) hn
  have hd : 0 < 1 - missProb t b r s u v - excess t b * (u + v) := by
    unfold missProb excess
    field_simp
    linarith only [h.middle]
  have hp := half_pos (mul_pos hz h.left)
  have hq := half_pos (mul_pos hz h.right)
  fin_cases a
  · exact hd
  · exact ha
  · exact hp
  · exact hp
  · exact hq
  exact hq

private lemma total (t b : ℕ) (r s : Fin 3 → ℕ) (u v : ℝ) :
    ∑ a, probabilities t b r s u v a = 1 := by
  simp [Fin.sum_univ_succ, probabilities]
  ring

/-- First-stage choice among the six labeled rows. -/
def Weights.law (h : Weights t b r s u v) (ht : 1 ≤ t) : PMF (Fin 6) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (probabilities t b r s u v a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (h.positive ht a).le),
      total, ENNReal.ofReal_one])

/-- Direct evaluation needs just the six displayed probabilities. -/
lemma Weights.expect (h : Weights t b r s u v) (ht : 1 ≤ t) (F : (Fin 3 → ℕ) → ℝ) :
    pmfExpect (h.law ht) (fun a => F (choices t r s a)) = forecast t b r s u v F := by
  have he (a : Fin 6) : (h.law ht a).toReal = probabilities t b r s u v a := by
    rw [law, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h.positive ht a).le]
  simp only [pmfExpect, he]
  simp [Fin.sum_univ_succ, probabilities, choices, forecast]
  ring

/-- Both orientations of both pairs are allowed. -/
lemma choices_on_rows (t : ℕ) (r s : Fin 3 → ℕ) (a : Fin 6) :
    OnRows t r s (choices t r s a) := by
  fin_cases a
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl (.inl rfl)))
  · exact .inr (.inr (.inl (.inr rfl)))
  · exact .inr (.inr (.inr (.inl rfl)))
  exact .inr (.inr (.inr (.inr rfl)))

private lemma turn_shift (t : ℕ) (r : Fin 3 → ℕ) : shift t (turn r) = shift t r := rfl

private lemma turn_product (t : ℕ) (r : Fin 3 → ℕ) :
    loadProduct t (turn r) = loadProduct t r := rfl

private lemma turn_balance (t : ℕ) (r : Fin 3 → ℕ) :
    imbalance t (turn r) = imbalance t r := by
  simp [turn, imbalance]
  ring

private lemma turn_skew (r : Fin 3 → ℕ) : skew (turn r) = -skew r := by
  simp [turn, skew]

private lemma turn_second (t : ℕ) (r : Fin 3 → ℕ) :
    skewContrast t (turn r) = -skewContrast t r := by
  simp [turn, skewContrast]

private lemma eval_shift (t b : ℕ) (r s : Fin 3 → ℕ) (u v : ℝ) :
    forecast t b r s u v (shift t) = excess t b := by
  have hn : 0 < 3 * (b : ℝ) + 1 := by positivity
  simp only [forecast, turn_shift, show shift t (center t) = 0 by simp [shift, center],
    show shift t (missed t) = -(2 * (t : ℝ)) by simp [shift, missed]]
  unfold missProb excess
  field_simp
  ring

private lemma eval_product (h : Weights t b r s u v) :
    forecast t b r s u v (loadProduct t) = excess t b * ((b : ℝ) + 1) := by
  simp only [forecast, turn_product,
    show loadProduct t (center t) = 0 by simp [loadProduct, shift, center],
    show loadProduct t (missed t) = 0 by simp [loadProduct, missed]]
  linear_combination excess t b * h.product

private lemma eval_balance (h : Weights t b r s u v) :
    forecast t b r s u v (imbalance t) = excess t b * (3 * (t : ℝ) + 1) := by
  simp only [forecast, turn_balance,
    show imbalance t (center t) = 0 by simp [imbalance, center]; ring,
    show imbalance t (missed t) = 0 by simp [imbalance, missed, contrast]]
  linear_combination excess t b * h.contrast

private lemma eval_skew (t b : ℕ) (r s : Fin 3 → ℕ) (u v : ℝ) :
    forecast t b r s u v skew = 0 ∧ forecast t b r s u v (skewContrast t) = 0 := by
  simp only [forecast, turn_skew, turn_second, add_neg_cancel, mul_zero, add_zero, and_self,
    show skew (center t) = 0 by simp [skew, center],
    show skew (missed t) = 0 by simp [skew, missed],
    show skewContrast t (center t) = 0 by simp [skewContrast, center],
    show skewContrast t (missed t) = 0 by simp [skewContrast, missed]]

/-- The six-row plan passes all five moment checks, for any realization
on an auxiliary probability space. -/
lemma Weights.moments (h : Weights t b r s u v)
    {Ω : Type*} [Fintype Ω] {P : PMF Ω} {L : Ω → Fin 3 → ℕ}
    (he : ∀ F : (Fin 3 → ℕ) → ℝ,
      pmfExpect P (fun a => F (L a)) = forecast t b r s u v F) : Moments t b P L :=
  ⟨(he _).trans (eval_shift _ _ _ _ _ _), (he _).trans (eval_product h),
    (he _).trans (eval_balance h), (he _).trans (eval_skew _ _ _ _ _ _).1,
    (he _).trans (eval_skew _ _ _ _ _ _).2⟩

variable {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}

/-- Implementation on actual people, uniform within each load fiber.
Every statistic of the implemented loads has the stated six-row formula. -/
lemma implement (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U) (hr : Room t b i j)
    (h : Weights t b (first t i) (side t j) u v) :
    ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧ PreservesSRS D (6 * t) hm ∧
    ∀ F : (Fin 3 → ℕ) → ℝ,
      pmfExpect D (fun a => F (counts c a)) = forecast t b (first t i) (side t j) u v F := by
  have ht := hr.1
  have hb := hr.2.1
  let R := choices t (first t i) (side t j)
  have hi (a : Fin 6) : Fits t b (R a) :=
    (row_properties hr (choices_on_rows _ _ _ _)).1
  let L : Fin 6 → ↥(profiles c (6 * t)) := fun a => ⟨R a, (fits_iff hc _).mp (hi a)⟩
  let P := (h.law ht).map L
  have he (F : (Fin 3 → ℕ) → ℝ) : pmfExpect P (fun l => F l.val) =
      forecast t b (first t i) (side t j) u v F := by
    rw [show P = (h.law ht).map L by rfl, pmfExpect_map]
    exact h.expect ht F
  have e : Matches c (6 * t) P Subtype.val :=
    (matches_iff_moments hc (by omega) ht hm (fun l _ => (fits_iff hc _).mpr l.property)).mpr
      (h.moments he)
  obtain ⟨D, hs, hd, law⟩ := (implementation_iff hm (by omega) P).mpr e
  exact ⟨D, hs, hd, fun F => (law F).trans (he F)⟩

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## Positive solutions and the two independent orientations

Signed area tests compare the prescribed pair of moment totals with
each of the two reflected row types. They determine both unknown
weights. A single estimate proves positivity of the remaining mass
at the equal split, in all four regions.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SixVisits

noncomputable section

/-- Signed area against the desired two moments after removing their
common scaling factor. -/
def offset (t b : ℕ) (r : Fin 3 → ℕ) : ℝ :=
  ((b : ℝ) + 1) * imbalance t r - (3 * (t : ℝ) + 1) * loadProduct t r

/-- The determinant for the two symmetric rows. -/
def determinant (t : ℕ) (r s : Fin 3 → ℕ) : ℝ :=
  loadProduct t r * imbalance t s - loadProduct t s * imbalance t r

/-- Normalized total weight of the first pair. -/
def leftWeight (t b : ℕ) (r s : Fin 3 → ℕ) : ℝ := offset t b s / determinant t r s

/-- Normalized total weight of the second pair. -/
def rightWeight (t b : ℕ) (r s : Fin 3 → ℕ) : ℝ := -offset t b r / determinant t r s

/-- Both chosen rows strictly bracket the prescribed direction. -/
def Bracket (t b : ℕ) (r s : Fin 3 → ℕ) : Prop :=
  (offset t b r < 0 ∧ 0 < offset t b s) ∨ (0 < offset t b r ∧ offset t b s < 0)

/-- The equations before the two symmetric masses have been recovered. -/
structure Basic (t b : ℕ) (r s : Fin 3 → ℕ) (u v : ℝ) : Prop where
  /-- Positive first row weight. -/
  left : 0 < u
  /-- Positive second row weight. -/
  right : 0 < v
  /-- Match the centered product involving the first count. -/
  product : u * loadProduct t r + v * loadProduct t s = (b : ℝ) + 1
  /-- Match the quadratic contrast among the three counts. -/
  contrast : u * imbalance t r + v * imbalance t s = 3 * (t : ℝ) + 1

variable {t b j : ℕ} {i : Option ℕ} {r s : Fin 3 → ℕ} {u v : ℝ}

private lemma coefficients (h : Bracket t b r s) (hr : 0 ≤ imbalance t r)
    (hs : 0 < imbalance t s) :
    determinant t r s ≠ 0 ∧ 0 < leftWeight t b r s ∧ 0 < rightWeight t b r s := by
  have hp : 0 < 3 * (t : ℝ) + 1 := by positivity
  have he : (3 * (t : ℝ) + 1) * determinant t r s =
      imbalance t r * offset t b s - imbalance t s * offset t b r := by
    unfold offset determinant
    ring
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hd : 0 < determinant t r s := by
      apply (mul_pos_iff_of_pos_left hp).mp
      rw [he]
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg hs hx).trans_le (mul_nonneg hr hy.le))
    exact ⟨hd.ne', div_pos hy hd, div_pos (neg_pos.mpr hx) hd⟩
  have hd : determinant t r s < 0 := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [mul_zero]
    rw [he]
    exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos hr hy.le).trans_lt (mul_pos hs hx))
  exact ⟨hd.ne, div_pos_of_neg_of_neg hy hd, div_pos_of_neg_of_neg (neg_neg_of_pos hx) hd⟩

/-- The two-by-two system has the stated strictly positive solution. -/
lemma solve_basic (h : Bracket t b r s) (hr : 0 ≤ imbalance t r)
    (hs : 0 < imbalance t s) :
    determinant t r s ≠ 0 ∧ Basic t b r s (leftWeight t b r s) (rightWeight t b r s) := by
  obtain ⟨hd, hu, hv⟩ := coefficients h hr hs
  refine ⟨hd, hu, hv, ?_, ?_⟩ <;> unfold leftWeight rightWeight <;>
    field_simp <;> unfold offset determinant <;> ring

private lemma center_strict (h : 1 ≤ shift t r) :
    4 * (t : ℝ) + 2 * shift t r < 3 * loadProduct t r := by
  have hx : (0 : ℝ) < r 0 := by
    unfold shift at h
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have he := mul_le_mul_of_nonneg_left h hx.le
  unfold loadProduct
  unfold shift at *
  linarith only [he, hx]

/-- The central mass is positive whenever both reflected pairs move at
least one person to the larger site. -/
lemma Basic.complete (h : Basic t b r s u v) (hr : 1 ≤ shift t r) (hs : 1 ≤ shift t s)
    (ha : 1 < u * shift t r + v * shift t s) : Weights t b r s u v := by
  refine ⟨h.left, h.right, ha, ?_, h.product, h.contrast⟩
  linarith only [h.product, mul_lt_mul_of_pos_left (center_strict hr) h.left,
    mul_lt_mul_of_pos_left (center_strict hs) h.right]

/-- A sufficient criterion for the probability of omitting the largest site. -/
lemma Basic.omitted (h : Basic t b r s u v)
    (hr : imbalance t r ≤ (3 * (t : ℝ) + 1) * shift t r)
    (hs : imbalance t s < (3 * (t : ℝ) + 1) * shift t s) :
    1 < u * shift t r + v * shift t s := by
  have hp : 0 < 3 * (t : ℝ) + 1 := by positivity
  apply (mul_lt_mul_iff_right₀ hp).mp
  linarith only [h.contrast, mul_le_mul_of_nonneg_left hr h.left.le,
    mul_lt_mul_of_pos_left hs h.right]

private lemma factor_orientation (h : Fits t b r) :
    skewContrast t r = skew r * (3 * (t : ℝ) - r 0) := by
  have he : (r 0 : ℝ) + r 1 + r 2 = 6 * (t : ℝ) := by exact_mod_cast h.2.2.2
  unfold skew skewContrast contrast
  linear_combination ((r 1 : ℝ) - r 2) * he

private lemma skew_ne (h : r 1 ≠ r 2) : skew r ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast h)

private lemma orientations (hr : Fits t b r) (hs : Fits t b s) (hx : r 0 ≠ s 0)
    (hy : r 1 ≠ r 2) (hz : s 1 ≠ s 2) (hd : determinant t r s ≠ 0) :
    IndependentRows t r s := by
  refine ⟨hd, ?_⟩
  have hp : (r 0 : ℝ) - s 0 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx)
  rw [factor_orientation hr, factor_orientation hs,
    show skew r * (skew s * (3 * (t : ℝ) - s 0)) -
      skew s * (skew r * (3 * (t : ℝ) - r 0)) = skew r * skew s * ((r 0 : ℝ) - s 0) by ring]
  exact mul_ne_zero (mul_ne_zero (skew_ne hy) (skew_ne hz)) hp

/-- The six columns are unisolvent even for a competing law with no
exchangeability. The two smaller locations can always be distinguished. -/
lemma rank (hr : Room t b i j) (hj : 1 ≤ j) (hi : ∀ a, i = some a → a < j)
    (hd : determinant t (first t i) (side t j) ≠ 0) :
    IndependentRows t (first t i) (side t j) := by
  have ht := hr.1
  have he := hr.2.2.1
  have hl : Fits t b (first t i) :=
    (row_properties hr (.inr (.inr (.inl (.inl rfl))))).1
  have hs : Fits t b (side t j) :=
    (row_properties hr (.inr (.inr (.inr (.inl rfl))))).1
  refine orientations hl hs ?_ ?_ ?_ hd
  · cases i with
    | some a =>
      have h := hi a rfl
      change 3 * t + a ≠ 3 * t + j
      omega
    | none =>
      change 2 * t + 1 ≠ 3 * t + j
      omega
  · cases i with
    | some a =>
      have h := hi a rfl
      change 3 * t - a ≠ 0
      omega
    | none =>
      change 2 * t - 1 ≠ 2 * t
      omega
  change 3 * t - j ≠ 0
  omega

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## Strict transitions between the four supports

The primary cut uses integer rounding. At the other cut a tie would
force 9t+2 to divide 64. Both observations are needed to avoid losing
an atom on an apparent boundary between two solutions.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SixVisits

noncomputable section

/-- A decision using just two integer tests and one capacity check. -/
def selectRows (t b : ℕ) : Option ℕ × ℕ :=
  if 9 * t ^ 2 + 14 * t ≤ 9 * b + 3 then (some 0, 1)
  else if b = 3 * t then (none, 1)
  else if (3 * t + 1) * (3 * t + 2) * (t + 2) < (b + 1) * (18 * t + 4) then
    (some 1, 2)
  else (none, 2)

variable {t b a : ℕ}

/-- The three symmetric features on an outer row. -/
lemma side_values (ha : a ≤ 3 * t) :
    shift t (side t a) = (t : ℝ) + a ∧
    loadProduct t (side t a) = (3 * (t : ℝ) + a) * ((t : ℝ) + a) ∧
    imbalance t (side t a) = a * (9 * (t : ℝ) + a) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp [side, loadProduct, shift, imbalance, contrast]
    push_cast [Nat.cast_sub ha]
    ring

/-- The three symmetric features on the transfer row. -/
lemma transfer_values (ht : 1 ≤ t) :
    shift t (first t none) = 1 ∧
    loadProduct t (first t none) = 2 * (t : ℝ) + 1 ∧
    imbalance t (first t none) = 3 * (t : ℝ) + 1 := by
  have h : 1 ≤ 2 * t := by omega
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp [first, loadProduct, shift, imbalance, contrast]
    push_cast [Nat.cast_sub h]
    ring

private lemma first_identity (ht : 1 ≤ t) (b : ℕ) :
    9 * offset t b (side t 1) =
    (9 * (t : ℝ) + 1) * (9 * (b : ℝ) - 9 * (t : ℝ) ^ 2 - 14 * t) + 32 * t := by
  obtain ⟨_, hp, hg⟩ := side_values (t := t) (a := 1) (by omega)
  rw [offset, hp, hg, Nat.cast_one]
  ring

/-- Exact primary boundary, including both nearest integer cases. -/
lemma first_cut (ht : 1 ≤ t) (b : ℕ) :
    (9 * t ^ 2 + 14 * t ≤ 9 * b + 3 → 0 < offset t b (side t 1)) ∧
    (9 * b + 3 < 9 * t ^ 2 + 14 * t → offset t b (side t 1) < 0) := by
  have he := first_identity ht b
  have hr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0 : ℝ) ≤ 9 * t + 1 := by positivity
  constructor
  · intro h
    have hu : 9 * (t : ℝ) ^ 2 + 14 * t ≤ 9 * (b : ℝ) + 3 := by exact_mod_cast h
    linarith only [he, hr, mul_le_mul_of_nonneg_left hu hp]
  intro h
  have hu : 9 * (b : ℝ) + 4 ≤ 9 * (t : ℝ) ^ 2 + 14 * t := by
    exact_mod_cast (show 9 * b + 4 ≤ 9 * t ^ 2 + 14 * t by omega)
  linarith only [he, hr, mul_le_mul_of_nonneg_left hu hp]

/-- At the second cut, equality of the two integer expressions cannot occur. -/
lemma no_second_tie (ht : 1 ≤ t) (b : ℕ) :
    (3 * t + 1) * (3 * t + 2) * (t + 2) ≠ (b + 1) * (18 * t + 4) := by
  intro h
  have hd : 9 * t + 2 ∣ 64 := by
    let d := 9 * t + 2
    have he : d * (d ^ 2 + 21 * d + 84) + 64 = d * (162 * (b + 1)) := by
      unfold d
      nlinarith only [h]
    have h₁ : d ∣ d * (d ^ 2 + 21 * d + 84) + 64 := by
      rw [he]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_right (dvd_mul_right d _)).mp h₁
  have hb := Nat.le_of_dvd (by decide : 0 < 64) hd
  have h₁ : t ≤ 6 := by omega
  interval_cases t <;> norm_num at hd

private lemma second_identity (ht : 1 ≤ t) (b : ℕ) :
    offset t b (side t 2) = ((b : ℝ) + 1) * (18 * (t : ℝ) + 4) -
      (3 * (t : ℝ) + 1) * (3 * (t : ℝ) + 2) * ((t : ℝ) + 2) := by
  obtain ⟨_, hp, hg⟩ := side_values (t := t) (a := 2) (by omega)
  rw [offset, hp, hg, Nat.cast_ofNat]
  ring

/-- Exact secondary boundary, including the non-strict branch of the test. -/
lemma second_cut (ht : 1 ≤ t) (b : ℕ) :
    ((3 * t + 1) * (3 * t + 2) * (t + 2) < (b + 1) * (18 * t + 4) →
      0 < offset t b (side t 2)) ∧
    ((b + 1) * (18 * t + 4) ≤ (3 * t + 1) * (3 * t + 2) * (t + 2) →
      offset t b (side t 2) < 0) := by
  rw [second_identity ht b, sub_pos, sub_neg]
  refine ⟨fun h => by exact_mod_cast h, fun h => ?_⟩
  exact_mod_cast lt_of_le_of_ne h (no_second_tie ht b).symm

/-- The zero shift is always below the target direction. -/
lemma negative_zero (ht : 1 ≤ t) (b : ℕ) : offset t b (side t 0) < 0 := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  obtain ⟨_, hx, hg⟩ := side_values (t := t) (a := 0) (by omega)
  rw [offset, hx, hg]
  simp only [Nat.cast_zero, add_zero, zero_mul, mul_zero, zero_sub, neg_lt_zero]
  positivity

/-- The transfer is strictly above the target whenever the outer rows
can fit into the population. -/
lemma positive_transfer (ht : 1 ≤ t) (hb : 3 * t ≤ b) :
    0 < offset t b (first t none) := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hr : 3 * (t : ℝ) ≤ b := by exact_mod_cast hb
  rw [offset, (transfer_values ht).2.1, (transfer_values ht).2.2]
  have h : 2 * (t : ℝ) + 1 < (b : ℝ) + 1 := by linarith
  rw [mul_comm (3 * (t : ℝ) + 1)]
  exact sub_pos.mpr (mul_lt_mul_of_pos_right h (by positivity))

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## The four supporting polynomials

An edge solution uses two adjacent integral roots. When the left row
is instead a transfer near the center, either the frame excludes the
second root or that root lies strictly between successive integers.
The same bounds control both possible kinds of single-site sample.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SixVisits

noncomputable section

variable {t b j : ℕ} {i : Option ℕ}

private lemma signs {r k l w : ℝ} (ht : 1 ≤ r) (he : k * l = 9 * r ^ 2 * w)
    (hw : 1 ≤ w) (hw' : w < 2) (hl : -1 ≤ drift r k l w) (hu : drift r k l w < 1)
    (hb : 2 ≤ r ∨ -1 / 2 ≤ drift r k l w) :
    0 < slope r k l w ∧ 0 < k * l - 2 * r * slope r k l w ∧
    0 < (6 * r - k) * (6 * r - l) - 2 * r * slope r k l w := by
  have hs : slope r k l w = 2 * r - r * w / 2 - drift r k l w := by
    unfold slope drift
    ring
  have ht' : 0 < r := by linarith
  have hp := mul_lt_mul_of_pos_left hw' ht'
  have hq := mul_le_mul_of_nonneg_left hw ht'.le
  refine ⟨by linarith only [hs, hu, hp, ht], ?_, ?_⟩
  · have h : 0 < 5 * r * w - 2 * r + drift r k l w := by
      linarith only [ht, hq, hl]
    rw [show k * l - 2 * r * slope r k l w =
        2 * r * (5 * r * w - 2 * r + drift r k l w) by
      rw [hs]; linear_combination he]
    exact mul_pos (by positivity) h
  have h : 0 < 4 * r - r * w + 4 * drift r k l w := by
    rcases hb with hb | hb <;> linarith only [ht, hb, hp, hl]
  rw [show (6 * r - k) * (6 * r - l) - 2 * r * slope r k l w =
      2 * r * (4 * r - r * w + 4 * drift r k l w) by
    unfold slope drift
    linear_combination he]
  exact mul_pos (by positivity) h

/-- Build a supporting plane from the root and slope inequalities. -/
private def assemble (l w : ℝ) (ht : 1 ≤ t)
    (h : ℝ) (he : (3 * (t : ℝ) + j) * l = 9 * (t : ℝ) ^ 2 * w)
    (hw : 1 ≤ w) (hw' : w < 2)
    (eh : drift t (3 * (t : ℝ) + j) l w = h) (hl : -1 ≤ h) (hu : h < 1)
    (hb : 2 ≤ t ∨ -1 / 2 ≤ h) (hi : h = -1 ↔ i = none)
    (hr : ∀ x : ℕ, x ≤ b + 1 →
      let p := ((x : ℝ) - (3 * (t : ℝ) + j)) * ((x : ℝ) - l)
      0 ≤ p ∧ (p = 0 ↔ x = 3 * t + j ∨ Edge t i x)) : Plane t b i j := by
  have hr' := signs (show (1 : ℝ) ≤ t by exact_mod_cast ht) he hw hw' (eh.symm ▸ hl) (eh.symm ▸ hu)
    (hb.imp (fun h₂ => by exact_mod_cast h₂) (fun h₂ => by rwa [eh]))
  exact ⟨l, w, he, ⟨by linarith, hw'⟩, hr'.1, by rw [eh]; exact ⟨hl, hu⟩,
    by rwa [eh], hr, hr'.2.1, fun _ => hr'.2.2⟩

private lemma neighbours (t a x : ℕ) :
    let p := ((x : ℝ) - (3 * (t : ℝ) + ((a + 1 : ℕ) : ℝ))) *
      ((x : ℝ) - (3 * (t : ℝ) + a))
    0 ≤ p ∧ (p = 0 ↔ x = 3 * t + (a + 1) ∨ Edge t (some a) x) := by
  dsimp only
  constructor
  · by_cases h : x ≤ 3 * t + a
    · have he : (x : ℝ) ≤ 3 * (t : ℝ) + a := by exact_mod_cast h
      push_cast
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have he : 3 * (t : ℝ) + ((a + 1 : ℕ) : ℝ) ≤ x := by
      exact_mod_cast (show 3 * t + (a + 1) ≤ x by omega)
    refine mul_nonneg (sub_nonneg.mpr he) ?_
    push_cast at he
    linarith
  have hk : Edge t (some a) x ↔ x = 3 * t + a := by simp [Edge]
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, hk]
  norm_cast

private lemma left_of_other (x : ℕ) (hx : x ≤ 3 * t + 1)
    (l : ℝ) (hl : 3 * (t : ℝ) + 1 < l) :
    let p := ((x : ℝ) - (3 * (t : ℝ) + ((1 : ℕ) : ℝ))) * ((x : ℝ) - l)
    0 ≤ p ∧ (p = 0 ↔ x = 3 * t + 1 ∨ Edge t none x) := by
  have he : (x : ℝ) ≤ 3 * t + 1 := by exact_mod_cast hx
  have hn : (x : ℝ) - l < 0 := by linarith
  dsimp only
  rw [Nat.cast_one]
  refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) hn.le, ?_⟩
  rw [mul_eq_zero, or_iff_left hn.ne, sub_eq_zero]
  simp only [Edge, reduceCtorEq, false_and, exists_false, or_false]
  norm_cast

private lemma between (t x : ℕ) (l : ℝ)
    (hl : 3 * (t : ℝ) + 1 < l) (hr : l < 3 * (t : ℝ) + 2) :
    let p := ((x : ℝ) - (3 * (t : ℝ) + ((2 : ℕ) : ℝ))) * ((x : ℝ) - l)
    0 ≤ p ∧ (p = 0 ↔ x = 3 * t + 2 ∨ Edge t none x) := by
  have hh : (0 ≤ ((x : ℝ) - (3 * (t : ℝ) + 2)) * ((x : ℝ) - l)) ∧ (x : ℝ) ≠ l := by
    by_cases h : x ≤ 3 * t + 1
    · have he : (x : ℝ) ≤ 3 * t + 1 := by exact_mod_cast h
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith), by linarith⟩
    have he : 3 * (t : ℝ) + 2 ≤ x := by exact_mod_cast (show 3 * t + 2 ≤ x by omega)
    exact ⟨mul_nonneg (by linarith) (by linarith), by linarith⟩
  dsimp only
  rw [Nat.cast_ofNat]
  refine ⟨hh.1, ?_⟩
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, or_iff_left hh.2]
  simp only [Edge, reduceCtorEq, false_and, exists_false, or_false]
  norm_cast

/-- Edge shifts 0 and 1. -/
def firstPlane (ht : 1 ≤ t) (b : ℕ) : Plane t b (some 0) 1 := by
  have hr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (3 : ℝ) * t := by linarith
  refine assemble (3 * t) ((3 * (t : ℝ) + 1) / (3 * t)) ht (-1/3) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num) ?_
  · norm_num
    field_simp
    ring
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith
  · norm_num [drift]
    field_simp
    ring
  intro x _
  simpa only [Nat.cast_zero, add_zero] using neighbours t 0 x

/-- Edge shifts 1 and 2. -/
def secondPlane (ht : 2 ≤ t) (b : ℕ) : Plane t b (some 1) 2 := by
  have hr : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t : ℝ) := by linarith
  have hn : 0 < 9 * (t : ℝ) ^ 2 := by positivity
  have hh : -1 < -1 + 4 / (9 * (t : ℝ)) := by
    exact lt_add_of_pos_right _ (by positivity)
  have hu : -1 + 4 / (9 * (t : ℝ)) < 1 := by
    have h : 4 / (9 * (t : ℝ)) < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  refine assemble (3 * (t : ℝ) + 1)
    (((3 * (t : ℝ) + 2) * (3 * t + 1)) / (9 * (t : ℝ) ^ 2)) (by omega)
    (-1 + 4 / (9 * (t : ℝ))) ?_ ?_ ?_ ?_ hh.le hu (.inl ht)
    (iff_of_false hh.ne' (by decide)) ?_
  · rw [Nat.cast_ofNat, mul_div_cancel₀ _ hn.ne']
  · rw [le_div_iff₀ hn]
    nlinarith
  · rw [div_lt_iff₀ hn]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℝ) ≤ 9 * t + 3 by positivity)]
  · unfold drift
    push_cast
    field_simp
    ring
  intro x _
  simpa only [Nat.cast_one] using neighbours t 1 x

/-- The first-site capacity removes the interval between roots. -/
def capacityPlane (ht : 2 ≤ t) : Plane t (3 * t) none 1 := by
  have hr : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hd : 0 < 3 * (t : ℝ) - 2 := by linarith
  let l := 9 * (t : ℝ) ^ 2 / (3 * (t : ℝ) - 2)
  have hl : 3 * (t : ℝ) + 1 < l := by
    unfold l
    rw [lt_div_iff₀ hd]
    nlinarith
  refine assemble l ((3 * (t : ℝ) + 1) / (3 * (t : ℝ) - 2)) (by omega)
    (-1) ?_ ?_ ?_ ?_ le_rfl (by norm_num) (.inl ht) (by simp)
    (fun x hx => left_of_other x hx l hl)
  · unfold l
    push_cast
    ring
  · rw [le_div_iff₀ hd]
    linarith
  · rw [div_lt_iff₀ hd]
    linarith
  unfold drift l
  push_cast
  have e₁ := div_mul_cancel₀ (9 * (t : ℝ) ^ 2) hd.ne'
  have e₂ := div_mul_cancel₀ (3 * (t : ℝ) + 1) hd.ne'
  apply mul_right_cancel₀ hd.ne'
  linear_combination -e₁ + 2 * (t : ℝ) * e₂

/-- The second root is strictly between shifts 1 and 2. -/
def interiorPlane (ht : 4 ≤ t) (b : ℕ) : Plane t b none 2 := by
  have hr : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t : ℝ) := by linarith
  have hd : 0 < 3 * (t : ℝ) - 4 := by linarith
  have hd' : 0 < (t : ℝ) * (3 * (t : ℝ) - 4) := by positivity
  let l := 9 * (t : ℝ) * ((t : ℝ) - 1) / (3 * (t : ℝ) - 4)
  have hl : 3 * (t : ℝ) + 1 < l := by
    unfold l
    rw [lt_div_iff₀ hd]
    nlinarith
  have hu : l < 3 * (t : ℝ) + 2 := by
    unfold l
    rw [div_lt_iff₀ hd]
    nlinarith
  refine assemble l ((3 * (t : ℝ) + 2) * ((t : ℝ) - 1) / ((t : ℝ) * (3 * (t : ℝ) - 4)))
    (by omega) (-1) ?_ ?_ ?_ ?_ le_rfl (by norm_num) (.inl (by omega)) (by simp)
    (fun x _ => between t x l hl hu)
  · unfold l
    push_cast
    field_simp
  · rw [le_div_iff₀ hd']
    nlinarith
  · rw [div_lt_iff₀ hd']
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℝ) ≤ 3 * t + 5 by positivity)]
  unfold drift l
  push_cast
  have e₁ := div_mul_cancel₀ (9 * (t : ℝ) * (t - 1)) hd.ne'
  have e₂ := div_mul_cancel₀ ((3 * (t : ℝ) + 2) * (t - 1)) hd'.ne'
  apply mul_right_cancel₀ hd.ne'
  linear_combination -e₁ + 2 * e₂

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## A valid six-row solution for every capacity above the threshold

The unvisited large-site probability is the last sign condition. An
inequality comparing displacements with contrasts handles the interior
of each region. The two exceptions are resolved directly from the two
moment equations, with t = 1 or t = 3.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SixVisits

noncomputable section

variable {t b a j : ℕ} {i : Option ℕ} {u v : ℝ}

/-- Simultaneous feasibility, independence and a matching dual certificate. -/
structure Solution (t b : ℕ) (i : Option ℕ) (j : ℕ) : Prop where
  /-- The selected loads fit within all three site capacities. -/
  room : Room t b i j
  /-- A supporting plane exists for these rows. -/
  dual : Nonempty (Plane t b i j)
  /-- The two interpolation systems have nonsingular coefficients. -/
  independent : IndependentRows t (first t i) (side t j)
  /-- The solved weights satisfy the moments and give six positive masses. -/
  positive : Weights t b (first t i) (side t j)
    (leftWeight t b (first t i) (side t j)) (rightWeight t b (first t i) (side t j))

private lemma outer_nonnegative (ht : 1 ≤ t) (ha : a ≤ 2) :
    0 ≤ imbalance t (side t a) := by
  rw [(side_values (t := t) (a := a) (by omega)).2.2]
  positivity

private lemma outer_positive (ht : 1 ≤ t) (ha : a ≤ 2) (hp : 1 ≤ a) :
    0 < imbalance t (side t a) := by
  have h : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  rw [(side_values (t := t) (a := a) (by omega)).2.2]
  positivity

private lemma displaced (ht : 1 ≤ t) (ha : a ≤ 2) : 1 ≤ shift t (side t a) := by
  rw [(side_values (t := t) (a := a) (by omega)).1]
  exact_mod_cast (show 1 ≤ t + a by omega)

private lemma transfer_le (ht : 1 ≤ t) :
    imbalance t (first t none) ≤ (3 * (t : ℝ) + 1) * shift t (first t none) := by
  rw [(transfer_values ht).1, (transfer_values ht).2.2, mul_one]

private lemma zero_le (ht : 1 ≤ t) :
    imbalance t (side t 0) ≤ (3 * (t : ℝ) + 1) * shift t (side t 0) := by
  obtain ⟨hf, _, hg⟩ := side_values (t := t) (a := 0) (by omega)
  rw [hf, hg, Nat.cast_zero, zero_mul]
  positivity

private lemma one_lt (ht : 2 ≤ t) :
    imbalance t (side t 1) < (3 * (t : ℝ) + 1) * shift t (side t 1) := by
  have he : 2 ≤ (t : ℝ) := by exact_mod_cast ht
  obtain ⟨hf, _, hg⟩ := side_values (t := t) (a := 1) (by omega)
  rw [hf, hg, Nat.cast_one]
  nlinarith

private lemma two_lt (ht : 4 ≤ t) :
    imbalance t (side t 2) < (3 * (t : ℝ) + 1) * shift t (side t 2) := by
  have he : 4 ≤ (t : ℝ) := by exact_mod_cast ht
  obtain ⟨hf, _, hg⟩ := side_values (t := t) (a := 2) (by omega)
  rw [hf, hg, Nat.cast_ofNat]
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (show (0 : ℝ) ≤ 3 * t + 1 by positivity)]

private lemma initial (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Basic t b (side t 0) (side t 1) u v) :
    1 < u * shift t (side t 0) + v * shift t (side t 1) := by
  by_cases h₂ : 2 ≤ t
  · exact h.omitted (zero_le ht) (one_lt h₂)
  have e : t = 1 := by omega
  subst t
  have hr : (3 : ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have hx := h.product
  have hy := h.contrast
  norm_num [shift, side, loadProduct, imbalance, contrast] at hx hy ⊢
  linarith only [hx, hy, hr]

private lemma adjacent (ht : 3 ≤ t) (hb : 3 * t + 1 ≤ b)
    (h : Basic t b (side t 1) (side t 2) u v) :
    1 < u * shift t (side t 1) + v * shift t (side t 2) := by
  by_cases h₂ : 4 ≤ t
  · exact h.omitted (one_lt (by omega)).le (two_lt h₂)
  have e : t = 3 := by omega
  subst t
  have hr : (10 : ℝ) ≤ b := by exact_mod_cast (show 10 ≤ b by omega)
  have hx := h.product
  have hy := h.contrast
  norm_num [shift, side, loadProduct, imbalance, contrast] at hx hy ⊢
  linarith only [hx, hy, hr]

private lemma complete_solution (hr : Room t b i j) (hj : 1 ≤ j)
    (hi : ∀ a, i = some a → a < j) (p : Plane t b i j)
    (h : Bracket t b (first t i) (side t j))
    (hw : ∀ u v : ℝ, Basic t b (first t i) (side t j) u v →
      1 < u * shift t (first t i) + v * shift t (side t j)) : Solution t b i j := by
  have ht := hr.1
  have hf : 1 ≤ shift t (first t i) ∧ 0 ≤ imbalance t (first t i) := by
    cases i with
    | some a =>
      have ha := (hr.2.2.2.2 a rfl).1
      exact ⟨displaced ht ha, outer_nonnegative ht ha⟩
    | none =>
      rw [(transfer_values ht).1, (transfer_values ht).2.2]
      exact ⟨le_rfl, by positivity⟩
  obtain ⟨hd, h₀⟩ := solve_basic h hf.2 (outer_positive ht hr.2.2.1 hj)
  exact ⟨hr, ⟨p⟩, rank hr hj hi hd,
    h₀.complete hf.1 (displaced ht hr.2.2.1) (hw _ _ h₀)⟩

private lemma region_zero (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (hh : 9 * t ^ 2 + 14 * t ≤ 9 * b + 3) : Solution t b (some 0) 1 := by
  have hr : Room t b (some 0) 1 := by simp [Room]; omega
  exact complete_solution hr le_rfl (by simp) (firstPlane ht b)
    (.inl ⟨negative_zero ht b, (first_cut ht b).1 hh⟩) (fun _ _ => initial ht hb)

private lemma region_capped (ht : 2 ≤ t) (hh : 9 * (3 * t) + 3 < 9 * t ^ 2 + 14 * t) :
    Solution t (3 * t) none 1 := by
  have hr : Room t (3 * t) none 1 := by simp [Room]; omega
  exact complete_solution hr le_rfl (by simp) (capacityPlane ht)
    (.inr ⟨positive_transfer hr.1 le_rfl, (first_cut hr.1 _).2 hh⟩)
    (fun _ _ h => h.omitted (transfer_le hr.1) (one_lt ht))

private lemma region_middle (ht : 3 ≤ t) (hb : 3 * t + 1 ≤ b)
    (hh : 9 * b + 3 < 9 * t ^ 2 + 14 * t)
    (hg : (3 * t + 1) * (3 * t + 2) * (t + 2) < (b + 1) * (18 * t + 4)) :
    Solution t b (some 1) 2 := by
  have hr : Room t b (some 1) 2 := by simp [Room]; omega
  exact complete_solution hr (by decide) (by simp) (secondPlane (by omega) b)
    (.inl ⟨(first_cut hr.1 b).2 hh, (second_cut hr.1 b).1 hg⟩)
    (fun _ _ => adjacent ht hb)

private lemma region_inner (ht : 4 ≤ t) (hb : 3 * t + 1 ≤ b)
    (hg : (b + 1) * (18 * t + 4) ≤ (3 * t + 1) * (3 * t + 2) * (t + 2)) :
    Solution t b none 2 := by
  have hr : Room t b none 2 := by simp [Room]; omega
  exact complete_solution hr (by decide) (by simp) (interiorPlane ht b)
    (.inr ⟨positive_transfer hr.1 hr.2.1, (second_cut hr.1 b).2 hg⟩)
    (fun _ _ h => h.omitted (transfer_le hr.1) (two_lt ht))

/-- The integer decision picks legal, independent rows with all six
probabilities positive and a matching dual bound. No omitted tie case. -/
lemma selected (ht : 1 ≤ t) (hb : 3 * t ≤ b) :
    Solution t b (selectRows t b).1 (selectRows t b).2 := by
  unfold selectRows
  split
  · rename_i h
    exact region_zero ht hb h
  rename_i h
  have he := lt_of_not_ge h
  have ht' : 2 ≤ t := by
    by_contra h'
    have e : t = 1 := by omega
    subst t
    norm_num at he
    omega
  split
  · rename_i e
    subst b
    exact region_capped ht' he
  rename_i e
  have h₁ : 3 * t + 1 ≤ b := by omega
  have h₃ : 3 ≤ t := by
    by_contra h'
    have e' : t = 2 := by omega
    subst t
    norm_num at he
    omega
  split
  · rename_i hg
    exact region_middle h₃ h₁ he hg
  rename_i hg
  have h₄ : 4 ≤ t := by
    by_contra h'
    have e' : t = 3 := by omega
    subst t
    norm_num at hg
    omega
  exact region_inner h₄ h₁ (le_of_not_gt hg)

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## Expected visits, strict improvement and all optimal load laws

One certificate is sufficient for every competing design. A feasible
two-pair table attains it. Agreement of the five moments on the exposed
face then determines every individual load probability. Symmetry of the
competitor or of its within-site implementation is not assumed.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SiteSampling SixVisits

noncomputable section

/-- The number of locations visited by this load. -/
def cost (l : Fin 3 → ℕ) : ℝ := visits (l 0) (l 1) (l 2)

variable {t b j : ℕ} {i : Option ℕ} {u v : ℝ}

/-- Value given by a supporting plane and the population moments. -/
def Plane.value (p : Plane t b i j) : ℝ :=
  let d := slope t (3 * (t : ℝ) + j) p.l p.w
  let z := excess t b
  3 - ((1 + p.w / 2) * (z * ((b : ℝ) + 1)) - p.w / 2 * (z * (3 * (t : ℝ) + 1)) -
      d * z) / (2 * (t : ℝ) * d)

/-- Pointwise slack of the plane at a labeled load. -/
private def margin (p : Plane t b i j) (l : Fin 3 → ℕ) : ℝ :=
  residual t (3 * (t : ℝ) + j) p.l p.w (l 0) (l 1) (l 2) (cost l)

variable {Ω : Type*} [Fintype Ω] {P : PMF Ω} {L : Ω → Fin 3 → ℕ}

private lemma mean_margin (p : Plane t b i j) (ht : 1 ≤ t)
    (hi : ∀ w ∈ P.support, Fits t b (L w)) (he : Moments t b P L) :
    let d := slope t (3 * (t : ℝ) + j) p.l p.w
    pmfExpect P (fun w => margin p (L w)) =
      2 * (t : ℝ) * d * (pmfExpect P (fun w => cost (L w)) - p.value) := by
  let d := slope t (3 * (t : ℝ) + j) p.l p.w
  have hd : 0 < d := p.increasing
  have hp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hn : 2 * (t : ℝ) * d ≠ 0 := by positivity
  have hx : pmfExpect P (fun w => margin p (L w)) =
      pmfExpect P (fun w => (1 + p.w / 2) * loadProduct t (L w) -
        p.w / 2 * imbalance t (L w) - d * (shift t (L w) + 2 * (t : ℝ) * (3 - cost (L w)))) :=
    pmfExpect_congr_on_support P fun w hw => p.cost_identity (hi w hw) (cost (L w))
  dsimp only [Plane.value]
  rw [hx]
  simp only [pmfExpect_add, pmfExpect_sub, pmfExpect_smul, pmfExpect_const,
    he.1, he.2.1, he.2.2.1]
  conv_rhs => rw [mul_sub, mul_sub _ (3 : ℝ), mul_div_cancel₀ _ hn]
  ring

/-- Exact equality criterion for arbitrary integer load laws with the
required moments. No symmetry of a competing law is assumed. -/
lemma Plane.bound (p : Plane t b i j) (hr : Room t b i j)
    (hi : ∀ w ∈ P.support, Fits t b (L w)) (he : Moments t b P L) :
    p.value ≤ pmfExpect P (fun w => cost (L w)) ∧
    (pmfExpect P (fun w => cost (L w)) = p.value ↔
      ∀ w ∈ P.support, OnRows t (first t i) (side t j) (L w)) := by
  have h (w : Ω) (hw : w ∈ P.support) :
      0 ≤ margin p (L w) ∧ (margin p (L w) = 0 ↔ OnRows t (first t i) (side t j) (L w)) := by
    have a := p.certifies hr.1 (hi w hw).2.2.2 (hi w hw).1
    exact ⟨a.1, a.2.trans (contact_iff hr (hi w hw))⟩
  have ht : (0 : ℝ) < t := by exact_mod_cast (show 0 < t from hr.1)
  have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht) p.increasing
  have hu := support_bound P (fun w => margin p (L w)) fun w hw => (h w hw).1
  rw [mean_margin p hr.1 hi he, mul_nonneg_iff_of_pos_left hp, sub_nonneg,
    mul_eq_zero, or_iff_right hp.ne', sub_eq_zero] at hu
  exact ⟨hu.1, hu.2.trans (forall_congr' fun w => forall_congr' fun hw => (h w hw).2)⟩

/-- Primal and dual values agree, giving two independent formulas for the cost. -/
lemma forecast_cost (p : Plane t b i j) (hr : Room t b i j)
    (h : Weights t b (first t i) (side t j) u v) :
    forecast t b (first t i) (side t j) u v cost = p.value := by
  have h₁ := h.expect hr.1
  have h₂ : Moments t b (h.law hr.1) (choices t (first t i) (side t j)) := h.moments h₁
  have h₃ := p.bound hr (fun a _ => (row_properties hr (choices_on_rows _ _ _ a)).1) h₂
  exact (h₁ cost).symm.trans (h₃.2.mpr (fun w _ => choices_on_rows _ _ _ w))

variable {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}

/-- A baseline witness of strict improvement: simple random sampling
assigns positive mass to a load which is excluded by the supporting plane. -/
lemma strict_saving (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (p : Plane t b i j) (hr : Room t b i j) :
    p.value < pmfExpect (simpleRandomSampling (6 * t) hm) (bill c) := by
  have ht := hr.1
  have hb := hr.2.1
  have hs : HasSampleSize (simpleRandomSampling (6 * t) hm) (6 * t) :=
    fun _ hw => mem_support_simpleRandomSampling.mp hw
  have he := moments_of_matches hc (by omega)
    (matches_of_preservesSRS c hm (by omega) hs (srs_preserves hm ht))
  have hx := p.bound hr (fun w hw => counts_fit hc (hs w hw)) he
  refine lt_of_le_of_ne hx.1 ?_
  intro e
  obtain ⟨l, hl, hn⟩ := strict_row hr
  obtain ⟨s, hs', rfl⟩ := mem_image.mp ((fits_iff hc l).mp hl)
  have hh := (hx.2.mp e.symm) s
    (mem_support_simpleRandomSampling.mpr (mem_powersetCard.mp hs').2)
  exact hn ((contact_iff hr hl).mpr hh)

/-- Exact criterion at the sample level. Equality determines the joint
distribution of all three counts, even including the two orientations. -/
lemma optimal_iff (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (p : Plane t b i j) (hr : Room t b i j)
    (h : Weights t b (first t i) (side t j) u v)
    (hd : IndependentRows t (first t i) (side t j))
    {D : SamplingDesign U} (hs : HasSampleSize D (6 * t)) (he : PreservesSRS D (6 * t) hm) :
    pmfExpect D (bill c) = p.value ↔ ∀ F : (Fin 3 → ℕ) → ℝ,
    pmfExpect D (fun s => F (counts c s)) = forecast t b (first t i) (side t j) u v F := by
  have ht := hr.1
  have hb := hr.2.1
  have hx := moments_of_matches hc (by omega) (matches_of_preservesSRS c hm (by omega) hs he)
  have hu := p.bound hr (fun w hw => counts_fit hc (hs w hw)) hx
  have hv : Moments t b (h.law ht) (choices t (first t i) (side t j)) :=
    h.moments (h.expect ht)
  constructor
  · intro e F
    exact (same_law ht hd hx hv (hu.2.mp e) (fun w _ => choices_on_rows _ _ _ w) F).trans
      (h.expect ht F)
  intro e
  exact (e cost).trans (forecast_cost p hr h)

/-- No admissible design beats the six-row plan. The optimum is attained
on actual people with a fixed sample size and a uniform precision guarantee. -/
lemma least_cost (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (p : Plane t b i j) (hr : Room t b i j)
    (h : Weights t b (first t i) (side t j) u v) :
    IsLeast {z : ℝ | ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
      PreservesSRS D (6 * t) hm ∧ pmfExpect D (bill c) = z} p.value := by
  obtain ⟨D, hs, he, law⟩ := implement hc hm hr h
  refine ⟨⟨D, hs, he, (law cost).trans (forecast_cost p hr h)⟩, ?_⟩
  rintro _ ⟨D', hs', he', rfl⟩
  have ht := hr.1
  have hb := hr.2.1
  have hx := moments_of_matches hc (by omega) (matches_of_preservesSRS c hm (by omega) hs' he')
  exact (p.bound hr (fun w hw => counts_fit hc (hs' w hw)) hx).1

omit [DecidableEq U] in
/-- Below the capacity threshold every sample visits all three sites,
regardless of any moment or precision constraint. -/
lemma forced (hc : Sized c b) (hb : b < 3 * t) {D : SamplingDesign U}
    (hs : HasSampleSize D (6 * t)) : pmfExpect D (bill c) = 3 := by
  rw [← pmfExpect_const D (3 : ℝ)]
  apply pmfExpect_congr_on_support
  intro s hw
  obtain ⟨hx, hy, hz, hm⟩ := counts_fit hc (hs s hw)
  norm_num [bill, visits, show counts c s 0 ≠ 0 by omega,
    show counts c s 1 ≠ 0 by omega, show counts c s 2 ≠ 0 by omega]

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## Minimum visits for capacities (b+1,b,b) and sample size 6t

For b < 3t even the two largest sites together are insufficient.
For b ≥ 3t a constant-size arithmetic calculation gives the exact
minimum and the unique load distribution that attains it. There are
strict savings in the latter case. The implementation on labeled people
need not be unique. The guarantee concerns the unweighted sample mean.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SiteSampling SixVisits

noncomputable section

/-- Formula for the law of optimal loads in the region where visits can be saved. -/
def rule (t b : ℕ) (F : (Fin 3 → ℕ) → ℝ) : ℝ :=
  let r := first t (selectRows t b).1
  let s := side t (selectRows t b).2
  forecast t b r s (leftWeight t b r s) (rightWeight t b r s) F

/-- Optimum mean number of visits, including the forced all-sites regime. -/
def minimum (t b : ℕ) : ℝ := if b < 3 * t then 3 else rule t b cost

variable {t b : ℕ} {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}

/-- The six-row formula is implemented on the stated frame, without replacement. -/
theorem exact_design (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (hm : 6 * t ≤ Fintype.card U) :
    ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧ PreservesSRS D (6 * t) hm ∧
    ∀ F : (Fin 3 → ℕ) → ℝ, pmfExpect D (fun s => F (counts c s)) = rule t b F :=
  implement hc hm (selected ht hb).room (selected ht hb).positive

/-- Exact optimum over fixed-size samples whose mean is unbiased and has
at most the SRS variance on every real population. -/
theorem minimum_visits (hc : Sized c b) (ht : 1 ≤ t) (hm : 6 * t ≤ Fintype.card U) :
    IsLeast {z : ℝ | ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
      PreservesSRS D (6 * t) hm ∧ pmfExpect D (bill c) = z} (minimum t b) := by
  by_cases hb : b < 3 * t
  · rw [minimum, ite_eq_left hb]
    have hs : HasSampleSize (simpleRandomSampling (6 * t) hm) (6 * t) :=
      fun _ hw => mem_support_simpleRandomSampling.mp hw
    refine ⟨⟨_, hs, srs_preserves hm ht, forced hc hb hs⟩, ?_⟩
    rintro _ ⟨_, hs', _, rfl⟩
    exact (forced hc hb hs').ge
  obtain ⟨hr, ⟨p⟩, _, hw⟩ := selected ht (le_of_not_gt hb)
  rw [minimum, ite_eq_right hb, rule, forecast_cost p hr hw]
  exact least_cost hc hm p hr hw

/-- Precisely the capacities where the expected trip count can be improved. -/
theorem saving_iff (hc : Sized c b) (ht : 1 ≤ t) (hm : 6 * t ≤ Fintype.card U) :
    minimum t b < pmfExpect (simpleRandomSampling (6 * t) hm) (bill c) ↔ 3 * t ≤ b := by
  by_cases hb : b < 3 * t
  · have hs : HasSampleSize (simpleRandomSampling (6 * t) hm) (6 * t) :=
      fun _ hw => mem_support_simpleRandomSampling.mp hw
    rw [minimum, ite_eq_left hb, forced hc hb hs]
    exact iff_of_false (lt_irrefl _) (not_le.mpr hb)
  have h := le_of_not_gt hb
  obtain ⟨hr, ⟨p⟩, _, hw⟩ := selected ht h
  rw [minimum, ite_eq_right hb, rule, forecast_cost p hr hw]
  exact iff_of_true (strict_saving hc hm p hr) h

/-- All optimizers have the same labeled count law, including the orientations. -/
theorem equality_iff (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (hm : 6 * t ≤ Fintype.card U) {D : SamplingDesign U}
    (hs : HasSampleSize D (6 * t)) (hd : PreservesSRS D (6 * t) hm) :
    pmfExpect D (bill c) = minimum t b ↔ ∀ F : (Fin 3 → ℕ) → ℝ,
      pmfExpect D (fun s => F (counts c s)) = rule t b F := by
  obtain ⟨hr, ⟨p⟩, hi, hw⟩ := selected ht hb
  rw [minimum, ite_eq_right (not_lt.mpr hb), rule, forecast_cost p hr hw]
  exact optimal_iff hc hm p hr hw hi hs hd

private lemma separate {r s : Fin 3 → ℕ} (ht : 1 ≤ t)
    (hr : 2 * t < r 0) (hs : 2 * t < s 0) (hx : r 0 ≠ s 0)
    (hy : r 1 ≠ r 2) (hz : s 1 ≠ s 2) : Function.Injective (choices t r s) := by
  let decode (l : Fin 3 → ℕ) : Fin 6 :=
    if l 0 = 2 * t then 0 else if l 0 = 0 then 1 else
    if l 0 = r 0 then (if l 1 = r 1 then 2 else 3) else (if l 1 = s 1 then 4 else 5)
  have hinv : Function.LeftInverse decode (choices t r s) := by
    intro a
    fin_cases a <;> simp [decode, choices, center, missed, turn, hr.ne', hs.ne',
      show 0 ≠ 2 * t by omega, show r 0 ≠ 0 by omega, show s 0 ≠ 0 by omega,
      Ne.symm hx, Ne.symm hy, Ne.symm hz]
  exact hinv.injective

private lemma labels {i : Option ℕ} {j : ℕ} (h : Solution t b i j) :
    Function.Injective (choices t (first t i) (side t j)) := by
  have ht := h.room.1
  have hj := h.room.2.2.1
  have hx : first t i 0 ≠ side t j 0 := by
    intro he
    have hf := h.independent.2
    have aux (r : Fin 3 → ℕ) (hr : Fits t b r) :
        skewContrast t r = skew r * (3 * (t : ℝ) - r 0) := by
      have h₀ : (r 0 : ℝ) + r 1 + r 2 = 6 * (t : ℝ) := by exact_mod_cast hr.2.2.2
      unfold skew skewContrast contrast
      linear_combination ((r 1 : ℝ) - r 2) * h₀
    have hr : Fits t b (first t i) :=
      (row_properties h.room (.inr (.inr (.inl (.inl rfl))))).1
    have hs : Fits t b (side t j) :=
      (row_properties h.room (.inr (.inr (.inr (.inl rfl))))).1
    apply hf
    rw [aux _ hr, aux _ hs, he]
    ring
  refine separate ht ?_ ?_ hx ?_ ?_
  · cases i <;> simp [first, side]
    omega
  · change 2 * t < 3 * t + j
    omega
  · cases i with
    | none =>
      change 2 * t - 1 ≠ 2 * t
      omega
    | some a =>
      have h₀ := (h.room.2.2.2.2 a rfl).1
      change 3 * t - a ≠ 0
      omega
  change 3 * t - j ≠ 0
  omega

omit [DecidableEq U] in
private lemma observed {i : Option ℕ} {j : ℕ} {D : SamplingDesign U}
    {u v : ℝ} (ht : 1 ≤ t) (h : Weights t b (first t i) (side t j) u v)
    (he : ∀ F : (Fin 3 → ℕ) → ℝ, pmfExpect D (fun s => F (counts c s)) =
      forecast t b (first t i) (side t j) u v F) (a : Fin 6) :
    ∃ s ∈ D.support, counts c s = choices t (first t i) (side t j) a := by
  let R := choices t (first t i) (side t j)
  let F : (Fin 3 → ℕ) → ℝ := fun l => if l = R a then 1 else 0
  have hp : a ∈ (h.law ht).support := by
    rw [PMF.mem_support_iff, Weights.law, PMF.ofFintype_apply]
    exact (ENNReal.ofReal_pos.mpr (h.positive ht a)).ne'
  have hv := support_bound (h.law ht) (fun k => F (R k))
    (fun k _ => by unfold F; split <;> norm_num)
  by_contra! hn
  have hz : pmfExpect D (fun s => F (counts c s)) = 0 := by
    rw [← pmfExpect_const D (0 : ℝ)]
    exact pmfExpect_congr_on_support D fun s hs => ite_eq_right (hn s hs)
  rw [he F, ← h.expect ht F] at hz
  have e : F (R a) = 0 := hv.2.mp hz a hp
  simp [F] at e

/-- Every optimum uses exactly six different positive-probability load
vectors. This is required even if it randomizes asymmetrically within sites. -/
theorem six_required (hc : Sized c b) (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (hm : 6 * t ≤ Fintype.card U) {D : SamplingDesign U}
    (hs : HasSampleSize D (6 * t)) (hd : PreservesSRS D (6 * t) hm)
    (he : pmfExpect D (bill c) = minimum t b) :
    let R := choices t (first t (selectRows t b).1) (side t (selectRows t b).2)
    Function.Injective R ∧ ∀ l, (∃ s ∈ D.support, counts c s = l) ↔ ∃ a, R a = l := by
  have h := selected ht hb
  obtain ⟨p⟩ := h.dual
  have hr := h.room
  have hx := moments_of_matches hc (by omega) (matches_of_preservesSRS c hm (by omega) hs hd)
  have hl := (equality_iff hc ht hb hm hs hd).mp he
  rw [minimum, ite_eq_right (not_lt.mpr hb), rule, forecast_cost p hr h.positive] at he
  have he' := (p.bound hr (fun s hw => counts_fit hc (hs s hw)) hx).2.mp he
  refine ⟨labels h, ?_⟩
  intro l
  constructor
  · rintro ⟨s, hw, rfl⟩
    rcases he' s hw with h₀ | h₁ | (h₂ | h₃) | (h₄ | h₅)
    · exact ⟨0, h₀.symm⟩
    · exact ⟨1, h₁.symm⟩
    · exact ⟨2, h₂.symm⟩
    · exact ⟨3, h₃.symm⟩
    · exact ⟨4, h₄.symm⟩
    exact ⟨5, h₅.symm⟩
  rintro ⟨a, rfl⟩
  exact observed ht h.positive hl a

end

end StatLean.ExperimentalDesign.CloseSites
