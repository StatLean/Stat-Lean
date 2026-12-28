import StatLean.ExperimentalDesign.SurveySampling.EvenOmission

/-!
# A lower bound when one omission is frequent

The design may choose the remaining omission probabilities. We use two
weights on sign populations. A tied population and the one obtained by
flipping the distinguished unit agree on all other coordinates. These
pairs give an exact comparison between rules under different laws.
The comparison includes a penalty for unequal omission rates among the
ordinary units.
-/

/-!
## Moments of a contrast on the tied layer

A contrast is a vector with zero sum. For a uniformly chosen tie, the
mean square of a contrast is the squared norm times N divided by N - 1.
We prove this from a transposition and the row sum, without division
by a layer cardinality.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

private lemma same_pair (i j l : U) (hj : j ≠ i) (hl : l ≠ i) :
    ∑ X ∈ band 0, bit X i * bit X j = ∑ X ∈ band 0, bit X i * bit X l := by
  let σ := Equiv.swap l j
  have hi : σ i = i := Equiv.swap_apply_of_ne_of_ne hl.symm hj.symm
  have he : σ l = j := Equiv.swap_apply_left _ _
  rw [← band_perm 0 σ (fun X => bit X i * bit X j)]
  refine sum_congr rfl fun X _ => ?_
  simpa only [hi, he] using congrArg₂ (· * ·) (map_sign σ X i) (map_sign σ X l)

private lemma tie_pair (hn : 1 < Fintype.card U) (i j : U) (hj : j ≠ i) :
    ∑ X ∈ band 0, bit X i * bit X j =
      -(band (U := U) 0).card / ((Fintype.card U : ℝ) - 1) := by
  let f (l : U) := ∑ X ∈ band 0, bit X i * bit X l
  have hz : ∑ l, f l = 0 := by
    unfold f
    rw [sum_comm]
    refine sum_eq_zero fun X hx => ?_
    rw [← mul_sum]
    change bit X i * level X = 0
    rw [abs_eq_zero.mp (in_band.mp hx), mul_zero]
  have hi : f i = (band (U := U) 0).card := by
    simp only [f, ← sq, level_sq, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_exception f i (f j) (fun l h => same_pair i l j h hj), hi] at hz
  have hp : 0 < (Fintype.card U : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  rw [eq_div_iff hp.ne']
  change f j * _ = _
  linarith only [hz]

/-- The scalar product of a sign with a contrast, summed over ties. -/
lemma tie_component (hn : 1 < Fintype.card U) (v : U → ℝ) (hz : ∑ j, v j = 0)
    (i : U) :
    ∑ X ∈ band 0, bit X i * signSum v X =
      (band (U := U) 0).card * ((Fintype.card U : ℝ) / (Fintype.card U - 1)) * v i := by
  let m : ℝ := (band (U := U) 0).card
  let n : ℝ := Fintype.card U
  have hp : 0 < n - 1 := sub_pos.mpr (by unfold n; exact_mod_cast hn)
  have he (j : U) :
      ∑ X ∈ band 0, bit X i * (v j * bit X j) =
        (if j = i then m * (n / (n - 1)) * v i else 0) - m / (n - 1) * v j := by
    simp_rw [mul_left_comm (bit _ i) (v j)]
    rw [← mul_sum]
    by_cases h : j = i
    · subst j
      simp only [ite_true, ← sq, level_sq, sum_const, nsmul_eq_mul, mul_one]
      change v i * m = _
      field_simp
    rw [tie_pair hn i j h, ite_eq_right h]
    change v j * (-m / (n - 1)) = _
    ring
  unfold signSum
  simp only [mul_sum]
  rw [sum_comm]
  simp only [he, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, hz,
    mul_zero, sub_zero]
  rfl

/-- Exact second moment of any contrast, before normalizing the prior. -/
theorem tie_contrast (hn : 1 < Fintype.card U) (v : U → ℝ) (hz : ∑ j, v j = 0) :
    ∑ X ∈ band 0, signSum v X ^ 2 =
      (band (U := U) 0).card * ((Fintype.card U : ℝ) / (Fintype.card U - 1)) *
        ∑ j, v j ^ 2 := by
  have he (X : Finset U) : signSum v X ^ 2 =
      ∑ j, v j * (bit X j * signSum v X) := by
    simp_rw [← mul_assoc]
    rw [← sum_mul, sq]
    rfl
  simp_rw [he]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, tie_component hn v hz j]
  ring

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## A tie and its neighbor with one distinguished unit

The neighbors have the same observations whenever the distinguished
unit is omitted. In each other column we will pair records by reversing
the corresponding ordinary sign.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Sum of all signs except for the indicated unit. -/
def partialLevel (i : U) (X : Finset U) : ℝ := level X - bit X i

/-- The two layers of the ordinary signs, with the indicated sign free. -/
def flank (i : U) : Finset (Finset U) := univ.filter fun X => |partialLevel i X| = 1

lemma through_flip (i : U) (X : Finset U) :
    partialLevel i (flipAt i X) = partialLevel i X := by
  unfold partialLevel
  rw [flip_total, flip_at_self]
  ring

lemma through_tie (i : U) {X : Finset U} (hx : X ∈ band 0) :
    partialLevel i X = -bit X i := by
  rw [partialLevel, abs_eq_zero.mp (in_band.mp hx), zero_sub]

lemma tie_flank (i : U) {X : Finset U} (hx : X ∈ band 0) : X ∈ flank i := by
  simp only [flank, mem_filter, mem_univ, true_and, through_tie i hx]
  by_cases hi : i ∈ X <;> norm_num [bit, hi]

/-- Each pair consists of a tie and its neighbor. -/
lemma flank_sum (i : U) (f : Finset U → ℝ) :
    ∑ X ∈ flank i, f X = (∑ X ∈ band 0, f X) + ∑ X ∈ band 0, f (flipAt i X) := by
  unfold flank band
  rw [sum_filter, sum_filter, sum_filter]
  have h (X : Finset U) : level (flipAt i (flipAt i X)) = level X := by
    rw [flip_total, flip_total, flip_at_self]
    ring
  have hh := sum_flip i (fun X => if |level (flipAt i X)| = 0 then f X else 0)
  simp only [h] at hh
  rw [hh, ← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  rw [partialLevel, flip_total]
  have hi : bit X i = 1 ∨ bit X i = -1 := by
    by_cases hi : i ∈ X <;> simp [bit, hi]
  rcases hi with hi | hi <;> simp only [hi, abs_eq_zero, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] <;>
    grind

lemma cancel_ordinary (i j : U) (hj : j ≠ i) (d : Finset U → U → ℝ)
    (hd : ∀ X j, d (flipAt j X) j = d X j) :
    ∑ X ∈ flank i, (partialLevel i X + bit X j) * d X j = 0 := by
  let f := fun X => if |partialLevel i X| = 1 then partialLevel i X + bit X j else 0
  have h (X : Finset U) : f (flipAt j X) = -f X := by
    have e : partialLevel i (flipAt j X) = partialLevel i X - 2 * bit X j := by
      unfold partialLevel
      rw [flip_total, flip_at_other _ _ _ hj.symm]
      ring
    unfold f
    rw [e, flip_at_self]
    exact reverse_term _ _ (by by_cases he : j ∈ X <;> simp [bit, he])
  have he := sum_flip j (fun X => f X * d X j)
  simp only [h, hd, neg_mul, sum_neg_distrib] at he
  have hz : ∑ X, f X * d X j = 0 := by linarith only [he]
  simpa only [flank, sum_filter, f, ite_mul, zero_mul] using hz

/-- Column sum over ordinary labels for an observable contrast. -/
def ordinaryPart (i : U) (d : Finset U → U → ℝ) (X : Finset U) : ℝ :=
  ∑ j ∈ univ.erase i, (partialLevel i X + bit X j) * d X j

lemma column_sum {k : ℕ} (hk : Fintype.card U = 2 * k)
    (i : U) (d : Finset U → U → ℝ) (hz : ∀ X, ∑ j, d X j = 0)
    (hd : ∀ X j, d (flipAt j X) j = d X j) :
    ∑ X ∈ band 0, ordinaryPart i d X = 0 ∧ ∑ X ∈ flank i, ordinaryPart i d X = 0 := by
  constructor
  · refine Eq.trans ?_ (balance_zero hk d hz hd)
    refine sum_congr rfl fun X hx => ?_
    unfold ordinaryPart
    rw [sum_erase_eq_sub (mem_univ i), through_tie i hx, neg_add_cancel, zero_mul, sub_zero]
    simp only [add_mul, sum_add_distrib, ← mul_sum, hz, mul_zero, zero_add]
  unfold ordinaryPart
  rw [sum_comm]
  exact sum_eq_zero fun j hj => cancel_ordinary _ _ (mem_erase.mp hj).1 d hd

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Reporting the ordinary sum when the distinguished label is missing

Use c times the observed ordinary sum and b times the distinguished
response if it is seen. If it is missing, report the ordinary sum
itself. The parameters are kept separate for the prior argument.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Linear rule parametrized by an ordinary and a distinguished coefficient. -/
def splitRule (i : U) (c b : ℝ) : Rule U := fun y j =>
  if j = i then populationTotal y - y i
  else c * (populationTotal y - y i - y j) + b * y i

lemma split_expand (i : U) (c b : ℝ) (y : U → ℝ) (j : U) :
    splitRule i c b y j =
      ∑ l, (if j = i then (1 - if l = i then 1 else 0)
        else (c - (if l = i then c else 0) - (if l = j then c else 0) +
          (if l = i then b else 0))) * y l := by
  by_cases h : j = i <;> simp [h, splitRule, sub_mul, add_mul, ite_mul, sum_ite_eq',
    sum_sub_distrib, sum_add_distrib, ← mul_sum, populationTotal]
  ring

lemma split_visible (i : U) (c b : ℝ) : Visible (splitRule i c b) := by
  intro j y z he
  rw [split_expand, split_expand]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : l = j
  · subst l
    by_cases e : j = i <;> simp [e]
  rw [he l h]

lemma split_affine (i : U) (c b : ℝ) : Affine (splitRule i c b) := by
  intro j
  refine ⟨0, fun l => if j = i then (1 - if l = i then 1 else 0)
    else c - (if l = i then c else 0) - (if l = j then c else 0) +
      (if l = i then b else 0), fun y _ => ?_⟩
  exact (split_expand i c b y j).trans (zero_add _).symm

lemma split_mixes (i : U) (c b : ℝ) : Mixes (splitRule i c b) := by
  intro y z t j
  unfold splitRule
  rw [total_mix]
  by_cases h : j = i <;> simp only [h, ite_false, ite_true] <;> ring

/-- The remaining labels have one common weight d. The last two
equations specify the coefficients by unbiasedness. -/
structure SplitLaw (u : U → ℝ) (i : U) (c b : ℝ) : Prop where
  /-- The omission weights add to one. -/
  total : ∑ j, u j = 1
  /-- The inclusion probability of the distinguished label is positive. -/
  seen : u i < 1
  /-- The inverse inclusion probability of the distinguished unit. -/
  cover : (1 - u i) * b = 1
  /-- Every ordinary weight gives the same contribution. -/
  rest : ∀ j, j ≠ i → u j * c = (1 - u i) * (c - 1)

variable {u : U → ℝ} {i : U} {b c : ℝ}

lemma SplitLaw.rest_sum (h : SplitLaw u i c b) (y : U → ℝ) :
    ∑ j ∈ univ.erase i, u j * (c * y j) =
      (1 - u i) * (c - 1) * (populationTotal y - y i) := by
  have he (j : U) (hj : j ∈ univ.erase i) :
      u j * (c * y j) = (1 - u i) * (c - 1) * y j := by
    rw [← mul_assoc, h.rest j (mem_erase.mp hj).1]
  rw [sum_congr rfl he, ← mul_sum, sum_erase_eq_sub (mem_univ i)]
  rfl

lemma SplitLaw.mean (h : SplitLaw u i c b) (y : U → ℝ) :
    ∑ j, u j * splitRule i c b y j = populationTotal y := by
  let s := populationTotal y - y i
  have he (j : U) (hj : j ∈ univ.erase i) :
      u j * splitRule i c b y j = u j * (c * s + b * y i) - u j * (c * y j) := by
    rw [splitRule, ite_eq_right (mem_erase.mp hj).1]
    unfold s
    ring
  rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl he, sum_sub_distrib,
    ← sum_mul, sum_erase_eq_sub (mem_univ i), h.total, h.rest_sum, splitRule,
    ite_eq_left rfl]
  unfold s
  linear_combination y i * h.cover

lemma SplitLaw.correct (h : SplitLaw u i c b) : Correct u (splitRule i c b) :=
  fun X => h.mean (bit X)

/-- Risk on the two ordinary layers with total one in absolute value. -/
def splitValue (p c b : ℝ) : ℝ := p * b + (1 - p) * (2 * c - 1)

private lemma split_scalar {p b s z c : ℝ} (h : (1 - p) * b = 1) (hz : z ^ 2 = 1) :
    p + ((1 - p) * ((c - 1) * s + (b - 1) * z) ^ 2 -
        2 * ((c - 1) * s + (b - 1) * z) * ((1 - p) * (c - 1) * s) + (1 - p) * c ^ 2) =
      splitValue p c b - (1 - p) * (c - 1) ^ 2 * (s ^ 2 - 1) := by
  unfold splitValue
  linear_combination (1 - p) * (b - 1) ^ 2 * hz + (b - 1) * h

lemma SplitLaw.loss (h : SplitLaw u i c b) (X : Finset U) :
    riskAt u (splitRule i c b) X =
      splitValue (u i) c b - (1 - u i) * (c - 1) ^ 2 * (partialLevel i X ^ 2 - 1) := by
  let e := (c - 1) * partialLevel i X + (b - 1) * bit X i
  have he (j : U) (hj : j ∈ univ.erase i) :
      u j * (splitRule i c b (bit X) j - level X) ^ 2 =
        u j * e ^ 2 - 2 * e * (u j * (c * bit X j)) + u j * c ^ 2 := by
    rw [splitRule, ite_eq_right (mem_erase.mp hj).1]
    unfold e partialLevel level
    linear_combination u j * c ^ 2 * level_sq X j
  have hi : (splitRule i c b (bit X) i - level X) ^ 2 = 1 := by
    rw [splitRule, ite_eq_left rfl, level, sub_right_comm, sub_self, zero_sub, neg_sq, level_sq]
  rw [riskAt, ← add_sum_erase _ _ (mem_univ i), hi, mul_one, sum_congr rfl he,
    sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_mul,
    sum_erase_eq_sub (mem_univ i), h.total, h.rest_sum]
  exact split_scalar h.cover (level_sq X i)

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## A prior with two weights

A is the slope from the ordinary labels and b is the inverse observation
probability of the designated unit. The prior need not be normalized.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Count each ordinary middle layer with weight b - A and add twice A on ties. -/
def blend (i : U) (A b : ℝ) (f : Finset U → ℝ) : ℝ :=
  (b - A) * (∑ X ∈ flank i, f X) + 2 * A * ∑ X ∈ band 0, f X

variable {i : U} {A b : ℝ}

lemma blend_le {f g : Finset U → ℝ} (ha : 0 ≤ A) (hab : A ≤ b)
    (he : ∀ X ∈ flank i, f X ≤ g X) : blend i A b f ≤ blend i A b g :=
  add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum he) (sub_nonneg.mpr hab))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun X hx => he X (tie_flank i hx)) (by positivity))

lemma blend_add (i : U) (A b : ℝ) (f g : Finset U → ℝ) :
    blend i A b (fun X => f X + g X) = blend i A b f + blend i A b g := by
  simp only [blend, sum_add_distrib]
  ring

lemma blend_sub (i : U) (A b : ℝ) (f g : Finset U → ℝ) :
    blend i A b (fun X => f X - g X) = blend i A b f - blend i A b g := by
  simp only [blend, sum_sub_distrib]
  ring

lemma blend_mul (i : U) (A b t : ℝ) (f : Finset U → ℝ) :
    blend i A b (fun X => t * f X) = t * blend i A b f := by
  simp only [blend, ← mul_sum]
  ring

lemma blend_fixed (i : U) (A b : ℝ) (f : Finset U → ℝ)
    (h : ∀ X, f (flipAt i X) = f X) :
    blend i A b f = 2 * b * ∑ X ∈ band 0, f X := by
  simp only [blend, flank_sum, h]
  ring

lemma blend_const (i : U) (A b t : ℝ) :
    blend i A b (fun _ => t) = 2 * b * (band (U := U) 0).card * t := by
  rw [blend_fixed i A b _ (fun _ => rfl), sum_const, nsmul_eq_mul, ← mul_assoc]

/-- A paired observation cancels under the calibrated slope. -/
lemma blend_hidden (i : U) (A b a : ℝ) (f : Finset U → ℝ)
    (h : ∀ X, f (flipAt i X) = f X) :
    blend i A b (fun X => (a * partialLevel i X + b * bit X i) * f X) =
      2 * b * (A - a) * ∑ X ∈ band 0, bit X i * f X := by
  have ht (X : Finset U) (hx : X ∈ band 0) :
      (a * partialLevel i X + b * bit X i) * f X = (b - a) * (bit X i * f X) := by
    rw [through_tie i hx]
    ring
  have hu (X : Finset U) (hx : X ∈ band 0) :
      (a * partialLevel i (flipAt i X) + b * bit (flipAt i X) i) * f (flipAt i X) =
        -(a + b) * (bit X i * f X) := by
    rw [h, through_flip, through_tie i hx, flip_at_self]
    ring
  rw [blend, flank_sum, sum_congr rfl ht, sum_congr rfl hu, ← mul_sum, ← mul_sum]
  ring

lemma blend_ordinary {k : ℕ} (hk : Fintype.card U = 2 * k)
    (i : U) (A b : ℝ) (d : Finset U → U → ℝ) (hz : ∀ X, ∑ j, d X j = 0)
    (hd : ∀ X j, d (flipAt j X) j = d X j) :
    blend i A b (ordinaryPart i d) = 0 := by
  obtain ⟨h₁, h₂⟩ := column_sum hk i d hz hd
  rw [blend, h₁, h₂, mul_zero, mul_zero, add_zero]

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## The three cancellations for two omission laws

For a change of rule and of design compare their probability-weighted
reports. Their difference vanishes on summation over labels. A second
contrast, of the probabilities themselves, vanishes at the fixed label.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

variable {i : U} {b c : ℝ}

lemma split_column_identity (i : U) (c b : ℝ) (d : Finset U → U → ℝ)
    (hz : ∀ X, ∑ j, d X j = 0) (X : Finset U) :
    ∑ j, splitRule i c b (bit X) j * d X j =
      0 - ((2 * c - 1) * partialLevel i X + b * bit X i) * d X i -
        c * ordinaryPart i d X := by
  let s := partialLevel i X
  have he (j : U) (hj : j ∈ univ.erase i) :
      splitRule i c b (bit X) j * d X j =
        (2 * c * s + b * bit X i) * d X j - c * ((s + bit X j) * d X j) := by
    rw [splitRule, ite_eq_right (mem_erase.mp hj).1]
    unfold s partialLevel level
    ring
  rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl he, sum_sub_distrib, ← mul_sum,
    ← mul_sum, sum_erase_eq_sub (mem_univ i), hz, splitRule, ite_eq_left rfl]
  unfold s ordinaryPart partialLevel level
  ring

lemma column_cancel {k : ℕ} (hk : Fintype.card U = 2 * k)
    (i : U) (c b : ℝ) (d : Finset U → U → ℝ) (hz : ∀ X, ∑ j, d X j = 0)
    (hd : ∀ X j, d (flipAt j X) j = d X j) :
    blend i (2 * c - 1) b (fun X => ∑ j, splitRule i c b (bit X) j * d X j) = 0 := by
  simp_rw [split_column_identity i c b d hz]
  rw [blend_sub, blend_sub, blend_const,
    blend_hidden i _ _ _ (fun X => d X i) (fun X => hd X i), blend_mul,
    blend_ordinary hk i _ _ d hz hd]
  ring

lemma split_contrast (i : U) (c b : ℝ) (v : U → ℝ) (hz : ∑ j, v j = 0) (hi : v i = 0)
    (X : Finset U) :
    (∑ j, v j * splitRule i c b (bit X) j) = -c * signSum v X ∧
    (∑ j, v j * splitRule i c b (bit X) j ^ 2) =
      (-2 * c) * ((c * partialLevel i X + b * bit X i) * signSum v X) := by
  let e := c * partialLevel i X + b * bit X i
  have h (j : U) :
      v j * splitRule i c b (bit X) j = e * v j - c * (v j * bit X j) ∧
      v j * splitRule i c b (bit X) j ^ 2 =
        (e ^ 2 + c ^ 2) * v j - (2 * c * e) * (v j * bit X j) := by
    by_cases he : j = i
    · simp [he, hi]
    rw [splitRule, ite_eq_right he]
    unfold e partialLevel level
    constructor
    · ring
    linear_combination v j * c ^ 2 * level_sq X j
  constructor
  · simp only [fun j => (h j).1, sum_sub_distrib, ← mul_sum, hz, mul_zero, zero_sub,
      neg_mul, signSum]
  simp only [fun j => (h j).2, sum_sub_distrib, ← mul_sum, hz, mul_zero, zero_sub]
  unfold e signSum
  ring

lemma contrast_flip (i : U) (v : U → ℝ) (hi : v i = 0) (X : Finset U) :
    signSum v (flipAt i X) = signSum v X := by
  refine sum_congr rfl fun j _ => ?_
  by_cases he : j = i
  · simp [he, hi]
  rw [flip_at_other i X j he]

lemma squared_cancel (hn : 1 < Fintype.card U) (i : U) (c b : ℝ)
    (v : U → ℝ) (hz : ∑ j, v j = 0) (hi : v i = 0) :
    blend i (2 * c - 1) b (fun X => ∑ j, v j * splitRule i c b (bit X) j ^ 2) = 0 := by
  simp_rw [fun X => (split_contrast i c b v hz hi X).2]
  rw [blend_mul, blend_hidden _ _ _ _ _ (contrast_flip i v hi), tie_component hn v hz i, hi]
  ring

lemma shift_cost (hn : 1 < Fintype.card U) (i : U) (c b : ℝ)
    (v : U → ℝ) (hz : ∑ j, v j = 0) (hi : v i = 0) :
    blend i (2 * c - 1) b (fun X => c ^ 2 * signSum v X ^ 2) =
      2 * b * (band (U := U) 0).card *
        (c ^ 2 * ((Fintype.card U : ℝ) / (Fintype.card U - 1)) * ∑ j, v j ^ 2) := by
  rw [blend_mul, blend_fixed _ _ _ _ (fun X => by rw [contrast_flip i v hi]),
    tie_contrast hn v hz]
  ring

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Risk comparison with simultaneous changes of design and report

A weighted squared distance dominates the squared difference of
the weighted means. This term detects any change of the omission law
even if all the reports may be changed at the same time.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
private lemma square_mean (w f : U → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) :
    (∑ j, w j * f j) ^ 2 ≤ ∑ j, w j * f j ^ 2 := by
  let m := ∑ j, w j * f j
  have h : 0 ≤ ∑ j, (w j * f j ^ 2 - 2 * m * (w j * f j) + m ^ 2 * w j) := by
    refine sum_nonneg fun j _ => ?_
    linarith only [mul_nonneg (hw j) (sq_nonneg (f j - m))]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ht] at h
  unfold m at h
  linarith only [h]

lemma correct_risk {w : U → ℝ} {T : Rule U} (ht : ∑ j, w j = 1)
    (hm : Correct w T) (X : Finset U) :
    riskAt w T X = ∑ j, w j * T (bit X) j ^ 2 - level X ^ 2 := by
  have he (j : U) : w j * (T (bit X) j - level X) ^ 2 =
      w j * T (bit X) j ^ 2 - 2 * level X * (w j * T (bit X) j) + level X ^ 2 * w j := by ring
  rw [riskAt, sum_congr rfl (fun j _ => he j), sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ht, hm X]
  ring

variable {w u : U → ℝ} {T R : Rule U}

lemma risk_compare (ht : ∑ j, w j = 1) (hu : ∑ j, u j = 1)
    (hm : Correct w T) (hr : Correct u R) (X : Finset U) :
    riskAt w T X =
      riskAt u R X + distAt w T R X +
        2 * (∑ j, R (bit X) j * (w j * T (bit X) j - u j * R (bit X) j)) -
        ∑ j, (w j - u j) * R (bit X) j ^ 2 := by
  rw [correct_risk ht hm, correct_risk hu hr]
  have e : ∑ j, w j * T (bit X) j ^ 2 =
      (∑ j, u j * R (bit X) j ^ 2) + distAt w T R X +
        2 * (∑ j, R (bit X) j * (w j * T (bit X) j - u j * R (bit X) j)) -
        ∑ j, (w j - u j) * R (bit X) j ^ 2 := by
    rw [distAt, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  linarith only [e]

variable {i : U} {c b : ℝ}

lemma SplitLaw.distance (h : SplitLaw u i c b)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (he : w i = u i)
    (hm : Correct w T) (X : Finset U) :
    c ^ 2 * signSum (fun j => w j - u j) X ^ 2 ≤ distAt w T (splitRule i c b) X := by
  let v := fun j => w j - u j
  have hv : ∑ j, v j = 0 := by rw [sum_sub_distrib, ht, h.total, sub_self]
  have e := (split_contrast i c b v hv (sub_eq_zero.mpr he) X).1
  simp only [v, sub_mul, sum_sub_distrib, h.correct X] at e
  have h₁ := square_mean w (fun j => T (bit X) j - splitRule i c b (bit X) j) hw ht
  simp only [mul_sub, sum_sub_distrib, hm X] at h₁
  rw [← neg_sub, e, neg_sq, mul_pow, neg_sq] at h₁
  exact h₁

/-- Departure from the reference design, measured on the risk scale. -/
def designPenalty (c : ℝ) (w u : U → ℝ) : ℝ :=
  c ^ 2 * ((Fintype.card U : ℝ) / (Fintype.card U - 1)) * ∑ j, (w j - u j) ^ 2

/-- A budget uniform in all sign populations forces the claimed gap.
The new law may assign zero probability to some ordinary labels. -/
theorem prescribed_gap {k : ℕ} (hk : Fintype.card U = 2 * k) (hn : 1 < Fintype.card U)
    (h : SplitLaw u i c b) (ha : 0 < 2 * c - 1) (hb : 2 * c - 1 ≤ b)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (he : w i = u i)
    (hv : Visible T) (hm : Correct w T) {W : ℝ} (hr : ∀ X, riskAt w T X ≤ W) :
    splitValue (u i) c b + designPenalty c w u ≤ W := by
  let R := splitRule i c b
  let v := fun j => w j - u j
  let d := fun X j => w j * T (bit X) j - u j * R (bit X) j
  have hz (X) : ∑ j, d X j = 0 := by
    simp only [d, R, sum_sub_distrib, hm X, h.correct X, sub_self]
  have hd (X j) : d (flipAt j X) j = d X j := by
    simp only [d, R, hidden_flip hv, hidden_flip (split_visible i c b)]
  have h₁ : ∑ j, v j = 0 := by rw [sum_sub_distrib, ht, h.total, sub_self]
  have h₂ : v i = 0 := sub_eq_zero.mpr he
  have h₃ := blend_le (i := i) (f := fun X =>
    splitValue (u i) c b + c ^ 2 * signSum v X ^ 2 +
      2 * (∑ j, R (bit X) j * d X j) - ∑ j, v j * R (bit X) j ^ 2)
    (g := fun _ => W) ha.le hb (by
      intro X hx
      have hx' : partialLevel i X ^ 2 = 1 := by
        rw [← sq_abs, (mem_filter.mp hx).2, one_pow]
      have e := hr X
      rw [risk_compare ht h.total hm h.correct X, h.loss X, hx', sub_self, mul_zero,
        sub_zero] at e
      refine le_trans ?_ e
      exact sub_le_sub (add_le_add (add_le_add le_rfl (h.distance hw ht he hm X))
        le_rfl) le_rfl)
  unfold R at h₃
  rw [blend_sub, blend_add, blend_add, blend_const, shift_cost hn i c b v h₁ h₂, blend_mul,
    column_cancel hk i c b d hz hd, squared_cancel hn i c b v h₁ h₂, blend_const,
    mul_zero, add_zero, sub_zero, ← mul_add] at h₃
  have hc : (0 : ℝ) < (band (U := U) 0).card := by exact_mod_cast card_pos.mpr (even_nonempty hk)
  have hp : 0 < b := ha.trans_le hb
  exact le_of_mul_le_mul_left h₃ (by positivity)

end

end StatLean.ExperimentalDesign.Omission.Center
