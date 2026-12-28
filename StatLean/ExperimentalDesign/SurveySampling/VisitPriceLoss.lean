import StatLean.ExperimentalDesign.SurveySampling.DepartureCost

/-!
# The sharp loss from using the shorter list of trip comparisons

With additive fees the list deciding optimality alone can omit a move that
determines the sharp guarantee on departure cost. We prove a uniform factor
of 7/10, identify all positive-threshold equality cases in the original prices
and population sizes, and exhibit an actual population ruling out every
strictly larger factor.

The statements are derived here from the interpolating costs and the integers
in the selected support of `ThreeSiteDesign`. For the general controlled sampling
framework see Lahiri and Mukerjee, Statistica Sinica 10 (2000), Theorem 1.
-/

/-!
## Loss from omitting the additional full visit test

When the first site admits a step in both directions the short
price test uses only edge moves. The sharp conversion factor from
this test to a departure guarantee is (2t-3)/(2t) on this branch.
The smallest allowed t is five.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- The branch with an untested interior move. -/
def FreeMoves (t b : ℕ) : Prop :=
  selectRows t b = (none, 2) ∧ 3 * t + 2 < b + 1

/-- Exact coefficient for this sample size. -/
def reduced (t : ℕ) (d : ℝ) : ℝ := d * (2 * t - 3) / (2 * t)

/-- All three pairs of edge directions. -/
structure EdgeBand (t b : ℕ) (P : Surface) (d : ℝ) : Prop where
  /-- The two feasible directions on the first edge. -/
  left : SideGap t b 2 P.A P.C d
  /-- The two feasible directions on the second edge. -/
  right : SideGap t b 2 P.B P.C d
  /-- Both directions from the opposing contact. -/
  opposite : |(2 * (t : ℝ) + 1) * (P.A - P.B)| ≤ P.A + P.B - P.C - d

variable {t b : ℕ} {A C d r : ℝ} {P : Surface}

lemma FreeMoves.size (h : FreeMoves t b) (ht : 1 ≤ t) : 5 ≤ t := by
  obtain ⟨he, hb⟩ := h
  have hn : b ≠ 3 * t := by omega
  unfold selectRows at he
  split at he
  · contradiction
  split at he
  · contradiction
  rename_i hl
  by_contra hi
  have hw : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases hw with rfl | rfl | rfl | rfl <;> norm_num at hl <;> omega

lemma reduced_eq (ht : 5 ≤ t) : 2 * t * reduced t d = (2 * t - 3) * d := by
  have hp : (t : ℝ) ≠ 0 := by positivity
  unfold reduced
  field_simp

/-- Weighted addition of the two tests cancels the unknown diagonal term. -/
lemma SideGap.reduced_le (h : SideGap t b 2 A C d) (hm : FreeMoves t b)
    (ht : 5 ≤ t) : reduced t d ≤ C := by
  have hu := h.plus
  have hv := h.minus hm.2
  push_cast at hu hv
  have hg : (5 : ℝ) ≤ t := by exact_mod_cast ht
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < 2 * (t : ℝ))).mp
  rw [reduced_eq ht]
  linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ (t : ℝ) - 2),
    mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ (t : ℝ) - 1)]

/-- Equality in the weighted addition fixes the diagonal coefficient. -/
lemma SideGap.diagonal (h : SideGap t b 2 A C d) (hm : FreeMoves t b)
    (ht : 5 ≤ t) (he : C = reduced t d) : A = d := by
  have hu := h.plus
  have hv := h.minus hm.2
  push_cast at hu hv
  have hg : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have eq : 2 * t * C = (2 * t - 3) * d := he.symm ▸ reduced_eq ht
  apply le_antisymm
  · apply (mul_le_mul_iff_right₀ (by linarith : 0 < (t : ℝ) - 2)).mp
    linarith only [hv, eq]
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < (t : ℝ) - 1)).mp
  linarith only [hu, eq]

lemma reduced_lt (ht : 5 ≤ t) (hd : 0 < d) : reduced t d < d := by
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * (t : ℝ))).mp
  rw [reduced_eq ht]
  linarith

lemma reduced_le (ht : 5 ≤ t) (hd : 0 ≤ d) : reduced t d ≤ d := by
  rcases hd.eq_or_lt with e | e
  · simp [← e, reduced]
  exact (reduced_lt ht e).le

lemma reduced_lower (ht : 5 ≤ t) (hd : 0 ≤ d) : 7 / 10 * d ≤ reduced t d := by
  have h : (5 : ℝ) ≤ t := by exact_mod_cast ht
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (t : ℝ))).mp
  rw [reduced_eq ht]
  linarith only [mul_le_mul_of_nonneg_right h hd]

lemma reduced_lower_eq (ht : 5 ≤ t) (hd : 0 < d) :
    reduced t d = 7 / 10 * d ↔ t = 5 := by
  constructor
  · intro he
    have eq := reduced_eq (d := d) ht
    rw [he] at eq
    have hg : (t : ℝ) * d = 5 * d := by linarith only [eq]
    exact_mod_cast (mul_right_cancel₀ hd.ne' hg)
  rintro rfl
  unfold reduced
  norm_num
  ring

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## What the edge tests alone can guarantee

These results apply to arbitrary additive site prices, and to
arbitrary trip quotes if the three applicable pure tests are included.
Equality will force both diagonal coefficients to equal the edge bound.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- Use the short list, keeping both directions whenever both are feasible.
The missing interior test is precisely the one in the free-move regime. -/
def ShortGap (t b : ℕ) (P : Surface) (d : ℝ) : Prop :=
  (FreeMoves t b → EdgeBand t b P d) ∧ (¬FreeMoves t b → LocalGap t b P d)

/-- The finite local tests read the true margin up to level `d`. -/
def ReadsMargin (t b : ℕ) (P : Surface) (d r : ℝ) : Prop :=
  ∀ s, 0 ≤ s → s ≤ d → (LocalGap t b P s ↔ s ≤ r)

variable {t b : ℕ} {A C d r s x y z : ℝ} {q : Quote} {P : Surface}

lemma reads_additive (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Prices t b (fee (additive x y z)) P)
    (hr : Margin t b (fee (additive x y z)) P r) : ReadsMargin t b P d r := by
  intro s hs _
  exact (additive_gap ht hb h hs).symm.trans (fare_gap_threshold ht hb h hr hs)

lemma reads_quote (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b (fee q) P)
    (hr : Margin t b (fee q) P r) (hu : PureGap t b q P d) : ReadsMargin t b P d r := by
  intro s hs hsd
  have hp : PureGap t b q P s := by
    constructor
    · intro he
      linarith only [hu.1 he, hsd]
    intro he
    obtain ⟨ha, hb'⟩ := hu.2 he
    constructor <;> linarith
  rw [← fare_gap_threshold ht hb h hr hs, FareGap]
  exact ⟨fun hw => ⟨hw, hp⟩, And.left⟩

lemma SideGap.weaken (h : SideGap t b 2 A C d) (hl : s ≤ d) : SideGap t b 2 A C s :=
  ⟨hl.trans h.plus, fun he => hl.trans (h.minus he)⟩

/-- Up to the edge level the only remaining comparison is the mixed coefficient. -/
lemma EdgeBand.local_iff (h : EdgeBand t b P d) (hm : FreeMoves t b) (hl : s ≤ d) :
    LocalGap t b P s ↔ s ≤ P.C := by
  unfold LocalGap
  rw [hm.1]
  simp only [↓reduceIte]
  exact ⟨InnerGap.cross, fun he => ⟨he, h.left.weaken hl, h.right.weaken hl,
    fun _ => h.opposite.trans (sub_le_sub_left hl _)⟩⟩

lemma EdgeBand.reduced_bound (h : EdgeBand t b P d) (hm : FreeMoves t b)
    (ht : 5 ≤ t) (hd : 0 ≤ d) (hr : ReadsMargin t b P d r) : reduced t d ≤ r := by
  have hl := reduced_le ht hd
  have hn := (show 0 ≤ 7 / 10 * d by positivity).trans (reduced_lower ht hd)
  exact (hr _ hn hl).mp ((h.local_iff hm hl).mpr (h.left.reduced_le hm ht))

/-- At any fixed eligible sample size equality fixes all three quadratic coefficients. -/
lemma EdgeBand.reduced_eq_iff (h : EdgeBand t b P d) (hm : FreeMoves t b)
    (ht : 5 ≤ t) (hd : 0 < d) (hr : ReadsMargin t b P d r) :
    r = reduced t d ↔ P.A = d ∧ P.B = d ∧ P.C = reduced t d := by
  have hn := (show 0 ≤ 7 / 10 * d by positivity).trans (reduced_lower ht hd.le)
  have hl := reduced_lt ht hd
  have h₀ := h.left.reduced_le hm ht
  constructor
  · intro he
    have hu : min d P.C ≤ r := (hr _ (le_min hd.le (hn.trans h₀)) (min_le_left _ _)).mp
      ((h.local_iff hm (min_le_left _ _)).mpr (min_le_right _ _))
    have e : P.C = reduced t d := le_antisymm
      ((min_le_iff.mp (hu.trans he.le)).resolve_left hl.not_ge) h₀
    exact ⟨h.left.diagonal hm ht e, h.right.diagonal hm ht e, e⟩
  rintro ⟨_, _, he⟩
  refine le_antisymm ?_ (h.reduced_bound hm ht hd.le hr)
  have h₁ := hn.trans (h.reduced_bound hm ht hd.le hr)
  have hu : min d r ≤ P.C := (h.local_iff hm (min_le_left _ _)).mp
    ((hr _ (le_min hd.le h₁) (min_le_left _ _)).mpr (min_le_right _ _))
  exact (min_le_iff.mp (hu.trans he.le)).resolve_left hl.not_ge

/-- A uniform 70 percent guarantee, including the regimes without a missing move. -/
lemma ShortGap.uniform (h : ShortGap t b P d) (ht : 1 ≤ t) (hd : 0 ≤ d)
    (hr : ReadsMargin t b P d r) : 7 / 10 * d ≤ r := by
  by_cases hm : FreeMoves t b
  · have h₅ := hm.size ht
    exact (reduced_lower h₅ hd).trans ((h.1 hm).reduced_bound hm h₅ hd hr)
  exact le_trans (by linarith : 7 / 10 * d ≤ d) ((hr _ hd le_rfl).mp (h.2 hm))

/-- Complete equality test for a positive short-list threshold. -/
lemma ShortGap.uniform_eq_iff (h : ShortGap t b P d) (ht : 1 ≤ t) (hd : 0 < d)
    (hr : ReadsMargin t b P d r) :
    r = 7 / 10 * d ↔ FreeMoves t b ∧ t = 5 ∧ P.A = d ∧ P.B = d ∧ P.C = 7 / 10 * d := by
  constructor
  · intro he
    have hm : FreeMoves t b := by
      by_contra hh
      have hu := (hr _ hd.le le_rfl).mp (h.2 hh)
      linarith
    have h₅ := hm.size ht
    have hv := (h.1 hm).reduced_bound hm h₅ hd.le hr
    have e := le_antisymm (hv.trans he.le) (reduced_lower h₅ hd.le)
    obtain ⟨a, b', c⟩ := ((h.1 hm).reduced_eq_iff hm h₅ hd hr).mp (he.trans e.symm)
    exact ⟨hm, (reduced_lower_eq h₅ hd).mp e, a, b', c.trans e⟩
  rintro ⟨hm, ht', a, b', c⟩
  have e := (reduced_lower_eq (hm.size ht) hd).mpr ht'
  exact (((h.1 hm).reduced_eq_iff hm (hm.size ht) hd hr).mpr ⟨a, b', c.trans e.symm⟩).trans e

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## A price family separating optimality tests from slope tests

On the transfer branch with side offset two, use additive prices
6t² + t and 6t² + 4t - 8 at the large and small sites respectively.
The six edge costs are at least two, but the extra interior move
has residual 2 - 3/t. The branch occurs for an unbounded sequence.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

/-- Per-site prices for the example. -/
def testFare (t : ℝ) : Quote :=
  additive (6 * t ^ 2 + t) (6 * t ^ 2 + 4 * t - 8) (6 * t ^ 2 + 4 * t - 8)

/-- The interpolating coefficients for the example. -/
def testSurface (t : ℝ) : Surface := ⟨2, 2, 2 - 3 / t, 2, 2⟩

variable {t b : ℕ}

lemma example_branch (ht : 5 ≤ t) : selectRows t (3 * t + 2) = (none, 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold selectRows
  split
  · rename_i h
    nlinarith
  split
  · omega
  split
  · rename_i h
    nlinarith [Nat.zero_le (k ^ 3)]
  rfl

/-- The six interpolation equations are satisfied with positive site prices. -/
lemma example_prices (ht : 5 ≤ t) (he : selectRows t b = (none, 2)) :
    Prices t b (fee (testFare t)) (testSurface t) := by
  have ht₀ : (t : ℝ) ≠ 0 := by positivity
  have h₀ : 2 * t ≠ 0 := by omega
  have h₁ : 3 * t ≠ 0 := by omega
  have h₂ : 2 * t + 1 ≠ 0 := by omega
  have h₃ : 2 * t - 1 ≠ 0 := by omega
  have h₄ : 3 * t + 2 ≠ 0 := by omega
  have h₅ : 3 * t - 2 ≠ 0 := by omega
  unfold Prices
  rw [he]
  intro l hl
  change OnRows t (first t none) (side t 2) l at hl
  rcases hl with rfl | rfl | (rfl | rfl) | (rfl | rfl) <;>
    simp only [Surface.row, fee, center, side, first, missed, turn, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, h₀, h₁, h₂, h₃, h₄, h₅] <;>
    norm_num [testSurface, Surface.eval, value, testFare, additive,
      show t ≠ 0 by omega, h₃, h₅,
      Nat.cast_sub (show 1 ≤ 2 * t by omega), Nat.cast_sub (show 2 ≤ 3 * t by omega)] <;>
    field_simp <;> ring

/-- All feasible neighboring side costs are exactly two. -/
lemma example_side (ht : 5 ≤ t) :
    2 = 2 * (((t : ℝ) - 2 + 1) * 2 - t * (2 - 3 / (t : ℝ))) ∧
    2 = 2 * (t * (2 - 3 / (t : ℝ)) - ((t : ℝ) - 2) * 2) := by
  have ht₀ : (t : ℝ) ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

lemma example_cross (ht : 5 ≤ t) :
    0 < 2 - 3 / (t : ℝ) ∧ 2 - 3 / (t : ℝ) < 2 := by
  have h : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t : ℝ) := by linarith
  constructor
  · apply sub_pos.mpr
    rw [div_lt_iff₀ hp]
    linarith
  exact sub_lt_self _ (by positivity)

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## All additive equality cases of the uniform loss bound

Recover the population sizes and the original site prices from
equality. For a positive short-list bound d, only sample size 30,
three possible frames and a single ray of additive prices qualify.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

variable {t b : ℕ} {x y z d r : ℝ} {P : Surface}

lemma free_five : FreeMoves 5 b ↔ 17 ≤ b ∧ b ≤ 19 := by
  unfold FreeMoves selectRows
  norm_num
  split
  · norm_num
    omega
  split
  · norm_num
    omega
  split <;> norm_num <;> omega

/-- Recover the coefficients and vice versa using just the three omitted-site
savings. The two interior contacts have already identified the slopes. -/
lemma price_ray (hm : FreeMoves 5 b) (h : Prices 5 b (fee (additive x y z)) P) :
    (P.A = d ∧ P.B = d ∧ P.C = 7 / 10 * d) ↔
      x = 155 / 2 * d ∧ y = 81 * d ∧ z = 81 * d := by
  unfold Prices at h
  rw [hm.1] at h
  change Calibrated 5 none 2 (fee (additive x y z)) P at h
  obtain ⟨hl, hu⟩ := h.slopes (by decide)
  have a := h.opposite (by decide)
  obtain ⟨c, e⟩ := h.on_side (a := 2) (by decide) (by decide) (.inl rfl)
  norm_num [Surface.eval, value, save, additive, hl, hu] at a c e
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Characterization in the statistical parameters, with no polynomial
coefficients or selected-support indices in the equality conditions. -/
theorem worst_discount_iff (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : Prices t b (fee (additive x y z)) P)
    (hr : Margin t b (fee (additive x y z)) P r) (hd : 0 < d) (hs : ShortGap t b P d) :
    r = 7 / 10 * d ↔ t = 5 ∧ 17 ≤ b ∧ b ≤ 19 ∧
      x = 155 / 2 * d ∧ y = 81 * d ∧ z = 81 * d := by
  rw [hs.uniform_eq_iff ht hd (reads_additive ht hb h hr)]
  constructor
  · rintro ⟨hm, rfl, hc⟩
    have a := free_five.mp hm
    exact ⟨rfl, a.1, a.2, (price_ray hm h).mp hc⟩
  rintro ⟨rfl, lo, hi, hc⟩
  have a := free_five.mpr ⟨lo, hi⟩
  exact ⟨a, rfl, (price_ray a h).mpr hc⟩

/-- Each fixed sample size in the regime admits a positive price vector
with short-list bound two and the smallest possible conversion factor. -/
lemma example_short (ht : 5 ≤ t) (hm : FreeMoves t b) :
    ShortGap t b (testSurface t) 2 := by
  obtain ⟨a, b'⟩ := example_side ht
  have hx : SideGap t b 2 2 (2 - 3 / (t : ℝ)) 2 := by
    constructor
    · push_cast
      exact a.le
    intro _
    push_cast
    exact b'.le
  refine ⟨fun _ => ⟨hx, hx, ?_⟩, fun hn => False.elim (hn hm)⟩
  simp only [testSurface, sub_self, mul_zero, abs_zero]
  linarith [(example_cross ht).2]

lemma example_margin (ht : 5 ≤ t) (hm : FreeMoves t b)
    (hr : Margin t b (fee (testFare t)) (testSurface t) r) :
    r = 2 - 3 / (t : ℝ) := by
  have hx := hm.2
  have h := example_prices ht hm.1
  have h₀ : ReadsMargin t b (testSurface t) 2 r :=
    reads_additive (by omega) (by omega) h hr
  have eq : reduced t 2 = 2 - 3 / (t : ℝ) := by
    have hp : (t : ℝ) ≠ 0 := by positivity
    unfold reduced
    field_simp
  exact (((example_short ht hm).1 hm).reduced_eq_iff hm ht (by norm_num) h₀).mpr
    ⟨rfl, rfl, eq.symm⟩ |>.trans eq

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites

/-!
## Sharp global constant over actual fixed-size sampling designs

The guarantee concerns the probability of a load outside the six-point
policy. It holds for arbitrary response vectors and for any admissible
sample distribution on people. The tight examples support every small
prescribed departure rate.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

namespace Tariff

noncomputable section

open SiteSampling SixVisits

variable {t b : ℕ} {x y z d : ℝ} {P : Surface}
  {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}

/-- Every valid short comparison yields a charge guarantee, with the best
uniform factor. No sign restrictions are imposed on the site prices. -/
lemma discounted_bound (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (h : Prices t b (fee (additive x y z)) P)
    (hd : 0 ≤ d) (hs : ShortGap t b P d) (D : SamplingDesign U)
    (hD : HasSampleSize D (6 * t)) (hp : PreservesSRS D (6 * t) hm) :
    7 / 10 * d * charge c D (leak t b) ≤
      charge c D (fee (additive x y z)) - rule t b (fee (additive x y z)) := by
  obtain ⟨r, hr⟩ := exists_margin hc ht hb (fee (additive x y z)) P
  have hu := hs.uniform ht hd (reads_additive ht hb h hr)
  exact (mul_le_mul_of_nonneg_right hu (departure_nonneg c D t b)).trans
    (departure_bound hc ht hb h hr hD hp)

/-- The exact trade-off for prices in the example on any qualifying frame. -/
theorem example_path (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 5 ≤ t) (hf : FreeMoves t b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, 0 ≤ p → p ≤ ε →
      IsLeast {v | ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
        PreservesSRS D (6 * t) hm ∧ charge c D (leak t b) = p ∧
          charge c D (fee (testFare t)) = v}
        (rule t b (fee (testFare t)) + (2 - 3 / (t : ℝ)) * p) := by
  have hx := hf.2
  have h := example_prices ht hf.1
  obtain ⟨r, hr⟩ := exists_margin hc (by omega : 1 ≤ t) (by omega)
    (fee (testFare t)) (testSurface t)
  rw [example_margin ht hf hr] at hr
  exact local_cost hc hm (by omega) (by omega) h hr

/-- Uniform factor in front of the short-list bound, over frames in the
nontrivial regime and over all labeled additive prices. -/
def ValidFactor (v : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {g : V → Fin 3} {t b : ℕ}
      {x y z d : ℝ} {P : Surface}, Sized g b → ∀ hm : 6 * t ≤ Fintype.card V,
    1 ≤ t → 3 * t ≤ b → Prices t b (fee (additive x y z)) P → 0 ≤ d → ShortGap t b P d →
    ∀ D : SamplingDesign V, HasSampleSize D (6 * t) → PreservesSRS D (6 * t) hm →
      v * d * charge g D (leak t b) ≤
        charge g D (fee (additive x y z)) - rule t b (fee (additive x y z))

/-- The sharp factor is 7/10. An individual population of size 52 witnesses
failure of every strictly larger factor. -/
theorem greatest_factor : IsGreatest {v | ValidFactor v} (7 / 10) := by
  constructor
  · intro V _ _ g t b x y z d P hc hm ht hb h hd hs D hD hp
    exact discounted_bound hc hm ht hb h hd hs D hD hp
  intro v hv
  change ValidFactor v at hv
  have hc := near_sized 17
  have hm : 6 * 5 ≤ Fintype.card (Roster (nearSizes 17)) := by rw [hc.2.2.2]; decide
  have hf : FreeMoves 5 17 := free_five.mpr ⟨le_rfl, by decide⟩
  obtain ⟨ε, hε, hi⟩ := example_path hc hm (by decide) hf
  obtain ⟨R, hs, hd, he, hz⟩ := (hi ε hε.le le_rfl).1
  have h := example_prices (by decide : 5 ≤ 5) hf.1
  have a := hv
    (x := 6 * (↑(5 : ℕ) : ℝ) ^ 2 + (↑(5 : ℕ) : ℝ))
    (y := 6 * (↑(5 : ℕ) : ℝ) ^ 2 + 4 * (↑(5 : ℕ) : ℝ) - 8)
    (z := 6 * (↑(5 : ℕ) : ℝ) ^ 2 + 4 * (↑(5 : ℕ) : ℝ) - 8)
    hc hm (by decide) (by decide) h
    (by norm_num : (0 : ℝ) ≤ 2) (example_short (by decide) hf) R hs hd
  change v * 2 * charge (location (nearSizes 17)) R (leak 5 17) ≤
    charge (location (nearSizes 17)) R (fee (testFare (5 : ℕ))) -
      rule 5 17 (fee (testFare (5 : ℕ))) at a
  rw [he, hz] at a
  norm_num at a
  apply (mul_le_mul_iff_left₀ hε).mp
  linarith only [a]

end

end Tariff

end StatLean.ExperimentalDesign.CloseSites
