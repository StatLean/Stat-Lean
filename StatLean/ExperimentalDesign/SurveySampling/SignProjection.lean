import StatLean.ExperimentalDesign.SurveySampling.OmissionRules

/-!
# Finite priors for a design omitting one unit

A weighted projection gives a lower bound with a sum of squared differences
as a remainder. We give a quantitative obstruction to equality, two
cancellation laws on the sign cube, and a restriction on quadratic scores
that are constant on one layer. The estimates and the omitted index are
separate arguments. The report cannot read the omitted value.
-/

/-!
## Projection bounds for the omission experiment

Here a law on omitted labels is written as a vector of real probabilities.
For each nonempty list of sign populations we isolate a test of any prescribed
budget by the squared distance to a reference rule. We do not require the
reference rule to satisfy the budget outside this list.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Total for a sign vector, encoded by its positive entries. -/
def level (X : Finset U) : ℝ := populationTotal (bit X)

/-- Expected squared error at one sign population. -/
def riskAt (w : U → ℝ) (T : Rule U) (X : Finset U) : ℝ :=
  ∑ i, w i * (T (bit X) i - level X) ^ 2

/-- Only the mean is constrained here. -/
def Correct (w : U → ℝ) (T : Rule U) : Prop :=
  ∀ X, ∑ i, w i * T (bit X) i = level X

/-- Squared distance at one population between two observable reports. -/
def distAt (w : U → ℝ) (T R : Rule U) (X : Finset U) : ℝ :=
  ∑ i, w i * (T (bit X) i - R (bit X) i) ^ 2

lemma level_eq (X : Finset U) :
    level X = 2 * (X.card : ℝ) - Fintype.card U := by
  have h (i : U) : bit X i = 2 * (if i ∈ X then 1 else 0) - 1 := by
    by_cases hi : i ∈ X <;> norm_num [bit, hi]
  unfold level populationTotal
  simp only [h, sum_sub_distrib, ← mul_sum]
  simp

omit [Fintype U] in
lemma level_sq (X : Finset U) (i : U) : bit X i ^ 2 = 1 := by
  by_cases hi : i ∈ X <;> norm_num [bit, hi]

lemma test_signs {D : PMF U} {B : ℝ} {T : Rule U} (h : Feasible D T B) :
    Correct (fun i => (D i).toReal) T ∧
      ∀ X, riskAt (fun i => (D i).toReal) T X ≤ B := by
  have hb (X : Finset U) : Bounded (bit X) := by
    intro i
    by_cases hi : i ∈ X <;> simp [bit, hi]
  exact ⟨fun X => (h.2 _ (hb X)).1, fun X => (h.2 _ (hb X)).2⟩

variable {w : U → ℝ} {T R : Rule U} {B J : ℝ} {A : Finset (Finset U)}

lemma dist_nonneg (hw : ∀ i, 0 ≤ w i) (T R : Rule U) (X : Finset U) :
    0 ≤ distAt w T R X := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- A finite projection certificate with the average on its original scale. -/
def Projection (w : U → ℝ) (A : Finset (Finset U)) (R : Rule U) (J : ℝ) : Prop :=
  ∀ T, Visible T → Correct w T →
    ∑ X ∈ A, riskAt w T X = A.card * J + ∑ X ∈ A, distAt w T R X

lemma Projection.distance (h : Projection w A R J)
    (hv : Visible T) (ht : Correct w T) (hr : ∀ X, riskAt w T X ≤ B) :
    ∑ X ∈ A, distAt w T R X ≤ A.card * (B - J) := by
  have l := sum_le_sum (s := A) (fun X _ => hr X)
  rw [h T hv ht, sum_const, nsmul_eq_mul] at l
  linarith only [l]

/-- A nonempty projection certificate forces the stated lower bound. -/
lemma Projection.lower (h : Projection w A R J) (hw : ∀ i, 0 ≤ w i)
    (ha : A.Nonempty) (hv : Visible T) (ht : Correct w T)
    (hr : ∀ X, riskAt w T X ≤ B) : J ≤ B := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have he := (sum_nonneg (s := A) (fun X _ => dist_nonneg hw T R X)).trans
    (h.distance hv ht hr)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he hc)

private lemma compare_error (hw : ∀ i, 0 ≤ w i) (T R : Rule U) (X : Finset U) (a : ℝ) :
    a * (1 - a) * riskAt w R X ≤
      a * riskAt w T X + (1 - a) * distAt w T R X := by
  unfold riskAt distAt
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he := mul_nonneg (hw i)
    (sq_nonneg (T (bit X) i - R (bit X) i + a * (R (bit X) i - level X)))
  linarith only [he]

/-- A single population whose reference risk exceeds the average certifies
a rational lower bound on the excess. No maximum over the box is used. -/
lemma Projection.excess (h : Projection w A R J) (hw : ∀ i, 0 ≤ w i)
    (hv : Visible T) (ht : Correct w T) (hr : ∀ X, riskAt w T X ≤ B)
    {X : Finset U} (hx : X ∈ A) (hj : 0 ≤ J) (hm : J < riskAt w R X) :
    J + (riskAt w R X - J) ^ 2 / (4 * A.card * riskAt w R X) ≤ B := by
  let M := riskAt w R X
  have hp : 0 < M := hj.trans_lt hm
  have hc : (1 : ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ⟨X, hx⟩
  have hg : 0 ≤ B - J := sub_nonneg.mpr (h.lower hw ⟨X, hx⟩ hv ht hr)
  have hd : distAt w T R X ≤ A.card * (B - J) :=
    (single_le_sum (f := distAt w T R) (fun Y _ => dist_nonneg hw T R Y) hx).trans
      (h.distance hv ht hr)
  let a := (M - J) / (2 * M)
  have ha : 0 < a := div_pos (sub_pos.mpr hm) (by positivity)
  have hu : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity : 0 < 2 * M)]
    linarith only [hp, hj]
  have hh : a * (1 - a) * M ≤ a * J + A.card * (B - J) := by
    have h₁ := compare_error hw T R X a
    have h₂ := mul_le_mul_of_nonneg_left (hr X) ha.le
    have h₃ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hu)
    have h₄ := mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr hc) hg)
    dsimp only [M]
    linarith only [h₁, h₂, h₃, h₄]
  have he : a * (1 - a) * M - a * J = (M - J) ^ 2 / (4 * M) := by
    unfold a
    field_simp
    ring
  have hr' : (M - J) ^ 2 / (4 * M) ≤ A.card * (B - J) := by
    rw [← he]
    exact sub_le_iff_le_add'.mpr hh
  have hc' : (0 : ℝ) < A.card := by linarith
  change J + (M - J) ^ 2 / (4 * (A.card : ℝ) * M) ≤ B
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 4 * (A.card : ℝ) * M)]
  rw [div_le_iff₀ (by positivity : 0 < 4 * M)] at hr'
  linarith only [hr']

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Finding a projection on sign populations

A linear condition on all visible unbiased rules gives a squared-distance
identity. At equality every nonzero observation record in the prior support
has a forced report. In particular the reference risk must be constant.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Weighted error of R against the report of T. -/
def mixed (w : U → ℝ) (R T : Rule U) (X : Finset U) : ℝ :=
  ∑ i, w i * (R (bit X) i - level X) * T (bit X) i

variable {w : U → ℝ} {R T : Rule U} {A : Finset (Finset U)} {J : ℝ}

lemma mixed_self (hw : ∑ i, w i = 1) (hc : Correct w R) (X : Finset U) :
    mixed w R R X = riskAt w R X := by
  have h : ∑ i, w i * (R (bit X) i - level X) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, hc X, one_mul, sub_self]
  calc
    _ = riskAt w R X + (∑ i, w i * (R (bit X) i - level X)) * level X := by
      unfold mixed riskAt
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h, zero_mul, add_zero]

lemma Projection.of_mixed (hw : ∑ i, w i = 1) (hv : Visible R) (hc : Correct w R)
    (h : ∀ T, Visible T → Correct w T → ∑ X ∈ A, mixed w R T X = A.card * J) :
    Projection w A R J := by
  intro T ht hu
  have he (X : Finset U) : riskAt w T X =
      2 * mixed w R T X - mixed w R R X + distAt w T R X := by
    have e : 2 * mixed w R T X - mixed w R R X =
        2 * (mixed w R T X - mixed w R R X) + riskAt w R X := by
      rw [← mixed_self hw hc X]
      ring
    rw [e]
    unfold riskAt mixed distAt
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, h T ht hu, h R hv hc]
  ring

lemma Projection.average (h : Projection w A R J) (hv : Visible R) (hc : Correct w R) :
    ∑ X ∈ A, riskAt w R X = A.card * J := by
  rw [h R hv hc]
  simp [distAt]

/-- No change at a positive-mass omission is possible at the bound, on
any sign population used in the certificate. -/
lemma Projection.rigid (h : Projection w A R J) (hw : ∀ i, 0 < w i)
    (hv : Visible T) (hc : Correct w T) (hr : ∀ X, riskAt w T X ≤ J)
    {X : Finset U} (hx : X ∈ A) : T (bit X) = R (bit X) := by
  have hd : distAt w T R X ≤ 0 := by
    have he := h.distance hv hc hr
    rw [sub_self, mul_zero] at he
    exact (single_le_sum (f := distAt w T R)
      (fun _ _ => dist_nonneg (fun i => (hw i).le) _ _ _) hx).trans he
  ext i
  have hl : w i * (T (bit X) i - R (bit X) i) ^ 2 ≤ 0 :=
    le_trans (single_le_sum (fun j _ => mul_nonneg (hw j).le
      (sq_nonneg (T (bit X) j - R (bit X) j))) (mem_univ i)) hd
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hl (hw i)) (sq_nonneg _)))

lemma Projection.flat (h : Projection w A R J) (hw : ∀ i, 0 < w i)
    (hv : Visible T) (hc : Correct w T) (hr : ∀ X, riskAt w T X ≤ J)
    {X : Finset U} (hx : X ∈ A) : riskAt w R X = J := by
  have hh (Y) (hy : Y ∈ A) : riskAt w T Y = riskAt w R Y := by
    unfold riskAt
    rw [h.rigid hw hv hc hr hy]
  rw [← hh _ hx]
  have hp := h T hv hc
  have he : ∑ Y ∈ A, (J - riskAt w T Y) ≤ 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hp]
    exact sub_nonpos.mpr (le_add_of_nonneg_right
      (sum_nonneg (fun _ _ => dist_nonneg (fun i => (hw i).le) _ _ _)))
  exact le_antisymm (hr X) (sub_nonpos.mp
    ((single_le_sum (fun Y _ => sub_nonneg.mpr (hr Y)) hx).trans he))

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## Transpositions and single-coordinate changes on the sign cube

The prior consists of the populations whose total has a prescribed absolute
value. Its signed second moments in the direction of the total follow from
invariance and one sum over the coordinates.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The sign vectors at the prescribed distance from a tie. -/
def band (r : ℝ) : Finset (Finset U) := univ.filter fun X => |level X| = r

lemma in_band {r : ℝ} {X : Finset U} : X ∈ band r ↔ |level X| = r := by
  simp [band]

lemma band_nonempty (m : ℕ) (hm : m ≤ Fintype.card U) :
    (band (U := U) |2 * (m : ℝ) - Fintype.card U|).Nonempty := by
  obtain ⟨X, _, hx⟩ := exists_subset_card_eq
    (by simpa using hm : m ≤ (univ : Finset U).card)
  exact ⟨X, in_band.mpr (by rw [level_eq, hx])⟩

omit [Fintype U] in
lemma map_sign (σ : Equiv.Perm U) (X : Finset U) (i : U) :
    bit (X.map σ.toEmbedding) (σ i) = bit X i := by
  simp [bit]

lemma map_level (σ : Equiv.Perm U) (X : Finset U) :
    level (X.map σ.toEmbedding) = level X := by rw [level_eq, level_eq, card_map]

omit [Fintype U] [DecidableEq U] in
/-- Apply a permutation of labels to an entire set of signs. -/
private def rename (σ : Equiv.Perm U) : Equiv.Perm (Finset U) where
  toFun X := X.map σ.toEmbedding
  invFun X := X.map σ.symm.toEmbedding
  left_inv X := by ext i; simp
  right_inv X := by ext i; simp

lemma band_perm (r : ℝ) (σ : Equiv.Perm U) (f : Finset U → ℝ) :
    ∑ X ∈ band r, f (X.map σ.toEmbedding) = ∑ X ∈ band r, f X := by
  let g := fun X => if |level X| = r then f X else 0
  have h := Equiv.sum_comp (rename σ) g
  have hr (X : Finset U) : rename σ X = X.map σ.toEmbedding := rfl
  simpa only [hr, g, map_level, band, sum_filter] using h

/-- The sum is independent of the label. Multiplying by the population
size avoids assuming a nonempty index type. -/
theorem band_moment (r : ℝ) (i : U) :
    (Fintype.card U : ℝ) * (∑ X ∈ band r, level X * bit X i) =
      (band (U := U) r).card * r ^ 2 := by
  have hc (j : U) : ∑ X ∈ band r, level X * bit X j =
      ∑ X ∈ band r, level X * bit X i := by
    rw [← band_perm r (Equiv.swap i j) (fun X => level X * bit X j)]
    refine sum_congr rfl fun X _ => ?_
    rw [map_level]
    simpa only [Equiv.swap_apply_left] using
      congrArg (level X * ·) (map_sign (Equiv.swap i j) X i)
  calc
    _ = ∑ j : U, ∑ X ∈ band r, level X * bit X j := by
      simp_rw [hc]
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ _X ∈ band (U := U) r, r ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun X hx => ?_
      rw [← mul_sum]
      change level X * level X = r ^ 2
      rw [← in_band.mp hx, sq_abs, sq]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Reverse exactly one sign. -/
def flipAt (i : U) (X : Finset U) : Finset U :=
  if i ∈ X then X.erase i else insert i X

omit [Fintype U] in
lemma flip_at_self (i : U) (X : Finset U) :
    bit (flipAt i X) i = -bit X i := by
  by_cases h : i ∈ X <;> simp [bit, flipAt, h]

omit [Fintype U] in
lemma flip_at_other (i : U) (X : Finset U) (j : U) (hj : j ≠ i) :
    bit (flipAt i X) j = bit X j := by
  by_cases h : i ∈ X <;> simp [bit, flipAt, h, hj]

omit [Fintype U] in
/-- Pair sign populations that differ only at this label. -/
private def changeSign (i : U) : Equiv.Perm (Finset U) :=
  Function.Involutive.toPerm (flipAt i) (by
    intro X
    by_cases h : i ∈ X
    · simp [flipAt, h, insert_erase h]
    · simp [flipAt, h])

lemma flip_total (i : U) (X : Finset U) :
    level (flipAt i X) = level X - 2 * bit X i := by
  rw [level_eq, level_eq]
  by_cases h : i ∈ X
  · have e : ((X.erase i).card : ℝ) + 1 = X.card := by
      exact_mod_cast card_erase_add_one h
    simp only [flipAt, bit, ite_eq_left h]
    linarith only [e]
  · simp only [flipAt, bit, ite_eq_right h, card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
    ring

lemma sum_flip (i : U) (f : Finset U → ℝ) :
    ∑ X, f (flipAt i X) = ∑ X, f X := Equiv.sum_comp (changeSign i) f

omit [Fintype U] in
lemma hidden_flip {T : Rule U} (ht : Visible T) (i : U) (X : Finset U) :
    T (bit (flipAt i X)) i = T (bit X) i :=
  ht i _ _ (flip_at_other i X)

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## When a quadratic expression is constant on one layer

The cost of a subset is additive up to the square of one sum.
Changing a single member identifies this sum on all remaining subsets.
A second change then restricts all but one of the underlying weights.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- An additive score less the square of a second additive score. -/
def panelScore (a v : U → ℝ) (X : Finset U) : ℝ :=
  (∑ i ∈ X, a i) - (∑ i ∈ X, v i) ^ 2

/-- Constancy on all subsets of a given size. -/
def Flat (t : ℕ) (a v : U → ℝ) : Prop :=
  ∀ X Y : Finset U, X.card = t → Y.card = t → panelScore a v X = panelScore a v Y

/-- At most one exceptional entry. The exceptional label need not be unique. -/
def SingleRate (v : U → ℝ) : Prop := ∃ i q, ∀ j, j ≠ i → v j = q

variable {t : ℕ} {a v : U → ℝ}

omit [Fintype U] [DecidableEq U] in
lemma Flat.exchange (h : Flat t a v) {i j : U} {X : Finset U}
    (hi : i ∉ X) (hj : j ∉ X) (hs : X.card + 1 = t) :
    a i - a j = (v i - v j) * (v i + v j + 2 * ∑ k ∈ X, v k) := by
  classical
  have he := h (insert i X) (insert j X)
    ((card_insert_of_notMem hi).trans hs) ((card_insert_of_notMem hj).trans hs)
  rw [panelScore, panelScore, sum_insert hi, sum_insert hj, sum_insert hi, sum_insert hj] at he
  linarith only [he]

omit [DecidableEq U] in
lemma room_for_four (h : 2 ≤ t) (h' : t + 2 ≤ Fintype.card U) (i j k l : U) :
    ∃ X : Finset U, X.card + 2 = t ∧ i ∉ X ∧ j ∉ X ∧ k ∉ X ∧ l ∉ X := by
  classical
  let Y := (((univ.erase i).erase j).erase k).erase l
  have hy : t - 2 ≤ Y.card := by
    have h₁ := pred_card_le_card_erase (s := (univ : Finset U)) (a := i)
    have h₂ := pred_card_le_card_erase (s := univ.erase i) (a := j)
    have h₃ := pred_card_le_card_erase (s := (univ.erase i).erase j) (a := k)
    have h₄ := pred_card_le_card_erase (s := ((univ.erase i).erase j).erase k) (a := l)
    rw [card_univ] at h₁
    unfold Y
    omega
  obtain ⟨X, hs, he⟩ := exists_subset_card_eq hy
  refine ⟨X, by omega, ?_, ?_, ?_, ?_⟩
  all_goals
    intro hmem
    have hy' := hs hmem
    simp [Y] at hy'

omit [DecidableEq U] in
private lemma outside (h : Flat t a v) (ht : 2 ≤ t) (hu : t + 2 ≤ Fintype.card U)
    {i j : U} (hij : v i ≠ v j) (k l : U)
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) : v k = v l := by
  classical
  obtain ⟨X, hs, hi, hj, hk, hl⟩ := room_for_four ht hu i j k l
  have e (z : U) (zi : z ≠ i) (zj : z ≠ j) (hz : z ∉ X) :
      a i - a j = (v i - v j) * (v i + v j + 2 * (v z + ∑ r ∈ X, v r)) := by
    rw [← sum_insert hz]
    exact h.exchange (by simp [Ne.symm zi, hi]) (by simp [Ne.symm zj, hj])
      (by rw [card_insert_of_notMem hz]; omega)
  have hel := mul_left_cancel₀ (sub_ne_zero.mpr hij)
    ((e k ki kj hk).symm.trans (e l li lj hl))
  linarith only [hel]

omit [DecidableEq U] in
/-- Constancy away from the two outermost subset sizes forces at most one
exceptional weight, regardless of the first additive term. -/
lemma Flat.rigid (h : Flat t a v) (ht : 2 ≤ t) (hu : t + 2 ≤ Fintype.card U) :
    SingleRate v := by
  classical
  have hp : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  by_cases he : ∀ i j, v i = v j
  · obtain ⟨i⟩ := hp
    exact ⟨i, v i, fun j _ => he j i⟩
  push Not at he
  obtain ⟨i, j, hij⟩ := he
  let Z := (univ.erase i).erase j
  have hz : 1 < Z.card := by
    have h₁ := pred_card_le_card_erase (s := (univ : Finset U)) (a := i)
    have h₂ := pred_card_le_card_erase (s := univ.erase i) (a := j)
    rw [card_univ] at h₁
    unfold Z
    omega
  obtain ⟨k, hk⟩ := card_pos.mp (by omega : 0 < Z.card)
  obtain ⟨l, hl, hlk⟩ := exists_mem_ne hz k
  have ki := (mem_erase.mp (mem_erase.mp hk).2).1
  have kj := (mem_erase.mp hk).1
  have li := (mem_erase.mp (mem_erase.mp hl).2).1
  have lj := (mem_erase.mp hl).1
  have hall := outside h ht hu hij
  by_cases h₀ : v i = v k
  · refine ⟨j, v k, ?_⟩
    intro r hr
    by_cases e : r = i
    · rw [e, h₀]
    exact hall r k e hr ki kj
  refine ⟨i, v k, ?_⟩
  intro r hr
  by_cases e : r = j
  · subst r
    have hji : j ≠ i := fun eq => hij (congrArg v eq.symm)
    exact (outside h ht hu h₀ j l hji kj.symm li hlk).trans (hall l k li lj ki kj)
  exact hall r k hr e ki kj

end

end StatLean.ExperimentalDesign.Omission.Center

/-!
## A constraint on each layer of the cube

For a family d of contrasts that sum to zero and do not depend on the
omitted coordinate, contributions from the positive omitted positions sum
to zero on each layer. This does not require a permutation-invariant rule.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission.Center

open ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Sum over positive coordinates at a fixed number of positive signs. -/
private def down (d : Finset U → U → ℝ) (m : ℕ) : ℝ :=
  ∑ X, ∑ i, if X.card = m ∧ i ∈ X then d X i else 0

/-- Sum over negative coordinates at a fixed number of positive signs. -/
private def up (d : Finset U → U → ℝ) (m : ℕ) : ℝ :=
  ∑ X, ∑ i, if X.card = m ∧ i ∉ X then d X i else 0

private lemma balanced {d : Finset U → U → ℝ} (hz : ∀ X, ∑ i, d X i = 0) (m : ℕ) :
    down d m + up d m = 0 := by
  unfold down up
  rw [← sum_add_distrib]
  refine sum_eq_zero fun X _ => ?_
  rw [← sum_add_distrib]
  by_cases he : X.card = m
  · refine Eq.trans ?_ (hz X)
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ X <;> simp [he, hi]
  simp [he]

private lemma step {d : Finset U → U → ℝ}
    (hd : ∀ X i, d (flipAt i X) i = d X i) (m : ℕ) :
    down d (m+1) = up d m := by
  unfold down up
  rw [sum_comm, sum_comm (f := fun X i => if X.card = m ∧ i ∉ X then d X i else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_flip i (fun X => if X.card = m+1 ∧ i ∈ X then d X i else 0)]
  refine sum_congr rfl fun X _ => ?_
  rw [hd]
  by_cases hi : i ∈ X
  · simp [flipAt, hi]
  simp [flipAt, hi]

private lemma cut_zero {d : Finset U → U → ℝ}
    (hz : ∀ X, ∑ i, d X i = 0) (hd : ∀ X i, d (flipAt i X) i = d X i)
    (m : ℕ) : down d m = 0 := by
  induction m with
  | zero =>
    unfold down
    refine sum_eq_zero fun X _ => ?_
    by_cases he : X = ∅
    · simp [he]
    simp [he]
  | succ m ih =>
    have e := balanced hz m
    rw [ih, zero_add] at e
    exact (step hd m).trans e

lemma in_zero_band {k : ℕ} (hk : Fintype.card U = 2 * k) (X : Finset U) :
    X ∈ band 0 ↔ X.card = k := by
  rw [in_band, abs_eq_zero, level_eq, hk]
  push_cast
  constructor
  · intro e
    exact_mod_cast (show (X.card : ℝ) = k by linarith only [e])
  intro e
  rw [e, sub_self]

/-- The signed contribution of any observable mean-zero contrast vanishes
in the central layer. -/
theorem balance_zero {k : ℕ} (hk : Fintype.card U = 2 * k)
    (d : Finset U → U → ℝ) (hz : ∀ X, ∑ i, d X i = 0)
    (hd : ∀ X i, d (flipAt i X) i = d X i) :
    ∑ X ∈ band 0, ∑ i, bit X i * d X i = 0 := by
  have he : ∑ X ∈ band 0, ∑ i, bit X i * d X i = down d k - up d k := by
    have e : band (U := U) 0 = univ.filter fun X : Finset U => X.card = k := by
      ext X
      simp [in_zero_band hk]
    rw [e, sum_filter, down, up, ← sum_sub_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [← sum_sub_distrib]
    by_cases hx : X.card = k
    · rw [ite_eq_left hx]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ X <;> simp [bit, hi, hx]
    simp [hx]
  rw [he, cut_zero hz hd, show up d k = 0 from by
    simpa only [cut_zero hz hd, zero_add] using balanced hz k, sub_self]

end

end StatLean.ExperimentalDesign.Omission.Center
