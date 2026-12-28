import StatLean.ExperimentalDesign.ForMathlib.PMFExpectation

/-!
# The six losses in a fixed sample of four from five

This is the optimization argument for the experiment in FivePeople.
The affine family has an attained minimum. We derive a strict improvement
by varying two previously equal coefficients separately. The argument
does not require a formula for the optimal unrestricted risk.
-/

/-!
## Six risks in the experiment on five people

Three units are in the first group and two in the second. Drop one unit
uniformly within the group chosen. We compare worst squared error for an
affine rule and for a three-parameter family permitting a shared cubic term.
The risks here are divided by the odds of omitting from the first group.
The six rows correspond to the two possible positive sums of the first three
signs and the three possible sums of the last two signs.
-/

open Filter Topology

namespace StatLean.ExperimentalDesign.FivePeople

noncomputable section

/-- Group probabilities for the omitted unit. -/
structure Split where
  /-- Probability of omitting one of the three. -/
  p : ℝ
  /-- Probability of omitting one of the two. -/
  q : ℝ
  /-- Every unit in the first group can be omitted. -/
  hp : 0 < p
  /-- Every unit in the second group can be omitted. -/
  hq : 0 < q
  /-- Exactly one of the two groups is chosen. -/
  total : p + q = 1

variable (s : Split)

/-- Scale converting the six losses back to squared errors. -/
def odds : ℝ := s.p / s.q

lemma odds_pos : 0 < odds s := div_pos s.hp s.hq

lemma odds_mul : s.q * odds s = s.p := by
  rw [odds, mul_div_cancel₀ _ s.hq.ne']

/-- Contribution from an observed sign when the last two signs are opposite. -/
def charge (v : ℝ) : ℝ := s.p * v ^ 2 - 4 * s.q * v + 4 * s.q ^ 2 / s.p

/-- Row with sums three and minus two. -/
def rowA (m v : ℝ) : ℝ := (m + v) ^ 2

/-- Row with sums three and zero. -/
def rowB (m v : ℝ) : ℝ := m ^ 2 + charge s v

/-- Row with sums one and minus two. -/
def rowC (m v w : ℝ) : ℝ :=
  (m / 3 + w) ^ 2 + s.q / 2 * (2 - 2 * m / 3 + w - v) ^ 2

/-- Row with sums one and zero. -/
def rowD (m w : ℝ) : ℝ := m ^ 2 / 9 + 2 * s.q / 9 * (3 - m) ^ 2 + charge s w

/-- Row with sums three and two. -/
def rowE (m v : ℝ) : ℝ := (m - v) ^ 2

/-- Row with sums one and two. -/
def rowF (m v w : ℝ) : ℝ :=
  (m / 3 - w) ^ 2 + s.q / 2 * (2 - 2 * m / 3 + v - w) ^ 2

/-- Worst of the six risks, in units of the odds. -/
def peak (m v w : ℝ) : ℝ :=
  max (rowA m v) (max (rowB s m v) (max (rowC s m v w)
    (max (rowD s m w) (max (rowE m v) (rowF s m v w)))))

variable {s} {m v w z : ℝ}

lemma peak_le :
    peak s m v w ≤ z ↔ rowA m v ≤ z ∧ rowB s m v ≤ z ∧ rowC s m v w ≤ z ∧
      rowD s m w ≤ z ∧ rowE m v ≤ z ∧ rowF s m v w ≤ z := by
  simp only [peak, max_le_iff]

lemma peak_lt :
    peak s m v w < z ↔ rowA m v < z ∧ rowB s m v < z ∧ rowC s m v w < z ∧
      rowD s m w < z ∧ rowE m v < z ∧ rowF s m v w < z := by
  simp only [peak, max_lt_iff]

/-- In the affine slice only the absolute sizes of the parameters need be tested. -/
lemma absolute (s : Split) (m v : ℝ) : peak s |m| |v| |v| ≤ peak s m v v := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := peak_le.mp (le_refl (peak s m v v))
  have hq := s.hq
  have cc : charge s |v| ≤ charge s v := by
    unfold charge
    rw [sq_abs]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self v) hq.le]
  have cm : s.q * (3 - |m|) ^ 2 ≤ s.q * (3 - m) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hq.le
    nlinarith only [le_abs_self m, sq_abs m]
  have h₁ : rowA |m| |v| ≤ peak s m v v := by
    unfold rowA at ha ⊢
    unfold rowE at he
    rw [add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul]
    rcases le_total 0 (m * v) with h | h
    · rw [abs_of_nonneg h]
      linarith only [ha]
    · rw [abs_of_nonpos h]
      linarith only [he]
  have h₂ : rowC s |m| |v| |v| ≤ peak s m v v := by
    unfold rowC at hc ⊢
    unfold rowF at hf
    rw [add_sq, div_pow, sq_abs, sq_abs,
      show 2 * (|m| / 3) * |v| = 2 * |m * v| / 3 by rw [abs_mul]; ring]
    rcases le_total 0 (m * v) with h | h
    · rw [abs_of_nonneg h]
      linarith only [hc, cm]
    · rw [abs_of_nonpos h]
      linarith only [hf, cm]
  refine peak_le.mpr ⟨h₁, ?_, h₂, ?_, ?_, ?_⟩
  · unfold rowB at hb ⊢
    rw [sq_abs]
    linarith only [hb, cc]
  · unfold rowD at hd ⊢
    rw [sq_abs]
    linarith only [hd, cc, cm]
  · unfold rowA at h₁
    unfold rowE
    linarith only [h₁, mul_nonneg (abs_nonneg m) (abs_nonneg v)]
  · unfold rowC at h₂
    unfold rowF
    linarith only [h₂, mul_nonneg (abs_nonneg m) (abs_nonneg v)]

/-- The best value over the symmetric affine family is attained. -/
theorem affine_minimum (s : Split) :
    ∃ m v : ℝ, 0 ≤ m ∧ 0 ≤ v ∧ ∀ x y : ℝ, peak s m v v ≤ peak s x y y := by
  let f := fun a : ℝ × ℝ => peak s a.1 a.2 a.2
  let M := f (0, 0) + 1
  have hf : Continuous f := by
    unfold f peak rowA rowB rowC rowD rowE rowF charge
    fun_prop
  have hM : 0 ≤ M := by
    have h : (0 : ℝ) ≤ f (0, 0) := (sq_nonneg _).trans (peak_le.mp (le_refl (peak s 0 0 0))).1
    exact add_nonneg h zero_le_one
  have h0 : (0, 0) ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (M, M) :=
    ⟨le_rfl, hM, hM⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, h0⟩ hf.continuousOn
  refine ⟨a.1, a.2, ha.1.1, ha.1.2, ?_⟩
  intro x y
  by_cases h : f (0, 0) ≤ peak s x y y
  · exact (hmin h0).trans h
  have hxy := (absolute s x y).trans (le_of_not_ge h)
  have hu : (|x| + |y|) ^ 2 ≤ f (0, 0) := (peak_le.mp hxy).1
  have hxy' : |x| + |y| ≤ M := by
    dsimp only [M]
    nlinarith only [hu, sq_nonneg (|x| + |y| - 1/2)]
  have hh : (|x|, |y|) ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (M, M) :=
    ⟨⟨abs_nonneg x, abs_nonneg y⟩, (le_add_of_nonneg_right (abs_nonneg y)).trans hxy',
      (le_add_of_nonneg_left (abs_nonneg x)).trans hxy'⟩
  exact (hmin hh).trans (absolute s x y)

end

end StatLean.ExperimentalDesign.FivePeople

/-!
## Feasible directions for the six risk constraints

Along a line through an affine point each loss is a quadratic. A direction
with strictly negative derivative on every maximal row contradicts optimality.
The test permits zero derivatives on any strictly smaller row.
-/

open Filter Topology

namespace StatLean.ExperimentalDesign.FivePeople

noncomputable section

private lemma below {f : ℝ → ℝ} (h : Continuous f) {b : ℝ} (hf : f 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < b :=
  (h.continuousWithinAt).eventually (gt_mem_nhds hf)

private lemma falling {f : ℝ → ℝ} {a b e : ℝ} (q : ℝ)
    (eq : ∀ t : ℝ, f t = a + t * (2 * e + t * q)) (h : a ≤ b)
    (he : a = b → e < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < b := by
  rcases h.eq_or_lt with h' | h'
  · have hq := below (f := fun t => 2 * e + t * q) (by fun_prop)
      (b := 0) (by linarith only [he h'])
    filter_upwards [self_mem_nhdsWithin, hq] with t ht hk
    have ht' : 0 < t := ht
    rw [eq t, h']
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht' hk)
  · have ht : Continuous f := by rw [funext eq]; fun_prop
    exact below ht (by rw [eq]; simpa using h')

/-- An affine point is globally optimal even when the two adjustments may differ. -/
def JointMinimum (s : Split) (m l : ℝ) : Prop :=
  ∀ a b c, peak s m l l ≤ peak s a b c

variable {s : Split} {m l : ℝ}

/-- No direction strictly decreases every active row of a joint minimum.
The three real direction components refer to the three free parameters. -/
lemma JointMinimum.obstruction (h : JointMinimum s m l) (x y z : ℝ)
    (ha : rowA m l = peak s m l l → (m + l) * (x + y) < 0)
    (hb : rowB s m l = peak s m l l → m * x - (2 * s.q - s.p * l) * y < 0)
    (hc : rowC s m l l = peak s m l l →
      (m / 3 + l) * (x / 3 + z) + s.q * (1 - m / 3) * (z - y - 2 * x / 3) < 0)
    (hd : rowD s m l = peak s m l l →
      (m - 2 * s.q * (3 - m)) / 9 * x - (2 * s.q - s.p * l) * z < 0)
    (he : rowE m l = peak s m l l → (m - l) * (x - y) < 0)
    (hf : rowF s m l l = peak s m l l →
      (m / 3 - l) * (x / 3 - z) + s.q * (1 - m / 3) * (y - z - 2 * x / 3) < 0) :
    False := by
  obtain ⟨a, b, c, d, e, f⟩ := peak_le.mp (le_refl (peak s m l l))
  have ua := falling (f := fun t => rowA (m + t * x) (l + t * y))
    ((x + y) ^ 2) (fun t => by unfold rowA; ring) a ha
  have ub := falling (f := fun t => rowB s (m + t * x) (l + t * y))
    (x ^ 2 + s.p * y ^ 2) (fun t => by unfold rowB charge; ring) b hb
  have uc := falling (f := fun t => rowC s (m + t * x) (l + t * y) (l + t * z))
    ((x / 3 + z) ^ 2 + s.q / 2 * (z - y - 2 * x / 3) ^ 2)
    (fun t => by unfold rowC; ring) c hc
  have ud := falling (f := fun t => rowD s (m + t * x) (l + t * z))
    (x ^ 2 / 9 + 2 * s.q / 9 * x ^ 2 + s.p * z ^ 2)
    (fun t => by unfold rowD charge; ring) d hd
  have ue := falling (f := fun t => rowE (m + t * x) (l + t * y))
    ((x - y) ^ 2) (fun t => by unfold rowE; ring) e he
  have uf := falling (f := fun t => rowF s (m + t * x) (l + t * y) (l + t * z))
    ((x / 3 - z) ^ 2 + s.q / 2 * (y - z - 2 * x / 3) ^ 2)
    (fun t => by unfold rowF; ring) f hf
  obtain ⟨t, ht⟩ := (ua.and (ub.and (uc.and (ud.and (ue.and uf))))).exists
  exact (not_lt_of_ge (h (m + t * x) (l + t * y) (l + t * z))) (peak_lt.mpr ht)

/-- At a joint minimum in the nonnegative quadrant the second parameter is positive. -/
lemma JointMinimum.positive (h : JointMinimum s m l) (hl : 0 ≤ l) :
    0 < l := by
  by_contra! h0
  obtain rfl := le_antisymm h0 hl
  have hp := s.hp
  have hq := s.hq
  have hcharge : 0 < 4 * s.q ^ 2 / s.p := by positivity
  obtain ⟨_, b, _, d, _, _⟩ := peak_le.mp (le_refl (peak s m 0 0))
  unfold rowB charge at b
  unfold rowD charge at d
  apply h.obstruction 0 1 1
  · intro ha
    unfold rowA at ha
    linarith only [ha, b, hcharge]
  · intro _
    linarith only [hq]
  · intro hc
    unfold rowC at hc
    linarith only [d, hc, hcharge]
  · intro _
    linarith only [hq]
  · intro he
    unfold rowE at he
    linarith only [he, b, hcharge]
  · intro hf
    unfold rowF at hf
    linarith only [d, hf, hcharge]

lemma JointMinimum.below_cap (h : JointMinimum s m l) (hm : 0 ≤ m) (hl : 0 < l) :
    0 < 2 * s.q - s.p * l := by
  by_contra! hn
  have hs : 0 ≤ m * l := mul_nonneg hm hl.le
  have hp := s.hp
  obtain ⟨a, _, c, _, _, _⟩ := peak_le.mp (le_refl (peak s m l l))
  have hn' : rowB s m l = peak s m l l ∨ rowD s m l = peak s m l l →
      2 * s.q - s.p * l < 0 := by
    intro he
    refine lt_of_le_of_ne hn fun hh => ?_
    have hz : charge s l = 0 := by
      calc
        _ = (2 * s.q - s.p * l) ^ 2 / s.p := by
          unfold charge
          field_simp
          ring
        _ = 0 := by rw [hh]; simp
    unfold rowA at a
    unfold rowC at c
    unfold rowB rowD at he
    rw [hz] at he
    rcases he with he | he <;> linarith only [hs, sq_pos_of_pos hl, a, c, he]
  apply h.obstruction 0 (-1) (-1)
  · intro _
    linarith only [hm, hl]
  · intro hb
    linarith only [hn' (.inl hb)]
  · intro _
    linarith only [hm, hl]
  · intro hd
    linarith only [hn' (.inr hd)]
  · intro he
    unfold rowA at a
    unfold rowE at he
    by_cases hm0 : m = 0
    · linarith only [hm0, hl]
    have ht := mul_pos (lt_of_le_of_ne hm (Ne.symm hm0)) hl
    linarith only [he, a, ht]
  · intro hf
    unfold rowC at c
    unfold rowF at hf
    by_cases hm0 : m = 0
    · rw [hm0]
      linarith only [hl]
    have ht := mul_pos (lt_of_le_of_ne hm (Ne.symm hm0)) hl
    linarith only [hf, c, ht]

end

end StatLean.ExperimentalDesign.FivePeople

/-!
## Active populations at an affine point

An interior affine point achieving the overall optimum within the cubic
family must tie three specific risks. This argument uses only a necessary
condition. It does not postulate a fixed set of active rows at a nonlinear
optimum as the design varies.
-/

namespace StatLean.ExperimentalDesign.FivePeople

noncomputable section

variable {s : Split} {m l : ℝ}

lemma JointMinimum.first_pos (h : JointMinimum s m l) (hm : 0 ≤ m) (hl : 0 < l) :
    0 < m := by
  by_contra! hn
  have hz := le_antisymm hn hm
  subst m
  obtain ⟨_, _, c, d, _, _⟩ := peak_le.mp (le_refl (peak s 0 l l))
  unfold rowC at c
  unfold rowD at d
  have hq := s.hq
  apply h.obstruction 1 (-1/3) (-1/3)
  · intro ha
    unfold rowA at ha
    linarith only [ha, c, hq]
  · intro hb
    unfold rowB at hb
    linarith only [hb, d, hq]
  · intro _
    linarith only [hq]
  · intro _
    linarith only [mul_pos s.hp hl]
  · intro _
    linarith only [hl]
  · intro _
    linarith only [hl, hq]

private lemma opposite_slack (s : Split) (hm : 0 < m) (hl : 0 < l) :
    rowE m l < peak s m l l ∧ rowF s m l l < peak s m l l := by
  obtain ⟨a, _, c, _, _, _⟩ := peak_le.mp (le_refl (peak s m l l))
  unfold rowA at a
  unfold rowC at c
  unfold rowE rowF
  constructor <;> linarith only [mul_pos hm hl, a, c]

lemma JointMinimum.middle (h : JointMinimum s m l) (hm : 0 < m) (hl : 0 < l) :
    rowB s m l < rowD s m l := by
  by_contra! hbd
  have hL := h.below_cap hm.le hl
  obtain ⟨he, hf⟩ := opposite_slack s hm hl
  have hA := (peak_le.mp (le_refl (peak s m l l))).1
  let z := (1 - (m - 2 * s.q * (3 - m)) / 9) / (2 * s.q - s.p * l)
  have hz : (2 * s.q - s.p * l) * z = 1 - (m - 2 * s.q * (3 - m)) / 9 := by
    exact mul_div_cancel₀ _ hL.ne'
  apply h.obstruction (-1) 0 z
  · intro _
    linarith only [hm, hl]
  · intro _
    linarith only [hm]
  · intro hc
    unfold rowA at hA
    unfold rowC at hc
    unfold rowB rowD at hbd
    linarith only [hA, hc, hbd, mul_pos hm hl]
  · intro _
    linarith only [hz]
  · exact fun ha => False.elim (he.ne ha)
  · exact fun hc => False.elim (hf.ne hc)

lemma JointMinimum.first_small (h : JointMinimum s m l) (hm : 0 < m) (hl : 0 < l) :
    m < 1 := by
  have hc := h.middle hm hl
  unfold rowB rowD at hc
  have hq : 0 ≤ 1 - s.q := by linarith only [s.total, s.hp]
  by_contra! hn
  nlinarith only [hc, mul_nonneg hq (sq_nonneg (3 - m)), hn, sq_nonneg (m - 1)]

private lemma reduced (h : JointMinimum s m l) (hm : 0 < m) (hl : 0 < l) (x y z : ℝ)
    (ha : rowA m l = peak s m l l → (m + l) * (x + y) < 0)
    (hc : rowC s m l l = peak s m l l →
      (m / 3 + l) * (x / 3 + z) + s.q * (1 - m / 3) * (z - y - 2 * x / 3) < 0)
    (hd : rowD s m l = peak s m l l →
      (m - 2 * s.q * (3 - m)) / 9 * x - (2 * s.q - s.p * l) * z < 0) :
    False := by
  obtain ⟨_, _, _, d, _, _⟩ := peak_le.mp (le_refl (peak s m l l))
  obtain ⟨he, hf⟩ := opposite_slack s hm hl
  have hb := (h.middle hm hl).trans_le d
  exact h.obstruction x y z ha (fun e => False.elim (hb.ne e)) hc hd
    (fun e => False.elim (he.ne e)) (fun e => False.elim (hf.ne e))

lemma JointMinimum.active (h : JointMinimum s m l) (hm : 0 < m) (hl : 0 < l) :
    rowA m l = rowC s m l l ∧ rowC s m l l = rowD s m l := by
  have hL := h.below_cap hm.le hl
  have hA : rowA m l = peak s m l l := by
    by_contra hn
    have hr : 0 < s.q * (1 - m/3) := mul_pos s.hq (by linarith only [h.first_small hm hl])
    let y := 1 + (1 + (m/3 + l)) / (s.q * (1 - m/3))
    have hy : s.q * (1 - m/3) * (y - 1) = 1 + (m/3 + l) := by
      dsimp only [y]
      rw [add_sub_cancel_left]
      exact mul_div_cancel₀ _ hr.ne'
    apply reduced h hm hl 0 y 1
    · exact fun e => False.elim (hn e)
    · intro _
      linarith only [hy]
    · intro _
      linarith only [hL]
  have hC : rowC s m l l = peak s m l l := by
    by_contra hn
    apply reduced h hm hl 0 (-1) 1
    · intro _
      linarith only [hm, hl]
    · exact fun e => False.elim (hn e)
    · intro _
      linarith only [hL]
  have hD : rowD s m l = peak s m l l := by
    by_contra hn
    apply reduced h hm hl 0 (-1) (-1)
    · intro _
      linarith only [hm, hl]
    · intro _
      linarith only [hm, hl]
    · exact fun e => False.elim (hn e)
  exact ⟨hA.trans hC.symm, hC.trans hD.symm⟩

/-- Vary the first parameter while fixing both group means. If the derivative
of the remaining row does not vanish, all three rows admit a descent direction. -/
lemma JointMinimum.balance (h : JointMinimum s m l) (hm : 0 < m) (hl : 0 < l) :
    (3 - 2 * s.p) * m = 3 * s.p * l := by
  by_contra hn
  let L := 2 * s.q - s.p * l
  let J := (m - 2 * s.q * (3 - m)) / 9 + L / 3
  have hj : J ≠ 0 := by
    intro he
    apply hn
    dsimp only [J, L] at he
    linear_combination 9 * he - 2 * m * s.total
  let x := (-(1 + L)) / J
  have hx : J * x = -(1 + L) := mul_div_cancel₀ _ hj
  apply reduced h hm hl x (-x - 1) (-x/3 - 1)
  · intro _
    linarith only [hm, hl]
  · intro _
    linarith only [hm, hl]
  · intro _
    dsimp only [J, L] at hx
    linarith only [hx]

end

end StatLean.ExperimentalDesign.FivePeople

/-!
## Only equal omission probabilities can avoid a strict gain

These calculations concern the six normalized losses. They give a candidate
strictly better than every point in the affine slice, unless the first group
receives mass three fifths. In particular the conclusion is uniform over the
entire affine family for each fixed unequal design.
-/

namespace StatLean.ExperimentalDesign.FivePeople

noncomputable section

variable {s : Split} {m l : ℝ}

private lemma first_equation (he : rowA m l = rowC s m l l)
    (hk : (3 - 2 * s.p) * m = 3 * s.p * l) :
    6 * m ^ 2 = s.p * s.q * (3 - m) ^ 2 := by
  have hx : 4 * m ^ 2 + 6 * m * l = s.q * (3 - m) ^ 2 := by
    unfold rowA rowC at he
    linear_combination 9 / 2 * he
  linear_combination s.p * hx + 2 * m * hk

private lemma second_equation (he : rowC s m l l = rowD s m l)
    (hk : (3 - 2 * s.p) * m = 3 * s.p * l) :
    3 * (3 - 2 * s.p) * m ^ 2 = s.p * (2 * s.q * (3 - m) - m) ^ 2 := by
  have hc : s.p * l * (l + 2 * m / 3) = (2 * s.q - s.p * l) ^ 2 := by
    have hp := s.hp
    have hq : s.p * (4 * s.q ^ 2 / s.p) = 4 * s.q ^ 2 := mul_div_cancel₀ _ hp.ne'
    unfold rowC rowD charge at he
    linear_combination s.p * he + hq
  have hb : (3 - 2 * s.p) * m ^ 2 = 3 * s.p * (2 * s.q - s.p * l) ^ 2 := by
    linear_combination 3 * s.p * hc + (m + s.p * l) * hk
  have hh : 2 * s.q * (3 - m) - m = 3 * (2 * s.q - s.p * l) := by
    linear_combination -hk - 2 * m * s.total
  rw [hh]
  linear_combination 3 * hb

/-- The second algebraic root violates a necessary sign condition. -/
lemma JointMinimum.equal_mass (h : JointMinimum s m l) (hm : 0 ≤ m) (hl : 0 ≤ l) :
    s.p = 3 / 5 := by
  have hv := h.positive hl
  have hu := h.first_pos hm hv
  have ht : 0 < 3 - m := by linarith only [h.first_small hu hv]
  obtain ⟨h₁, h₂⟩ := h.active hu hv
  have hk := h.balance hu hv
  have he := first_equation h₁ hk
  have hf := second_equation h₂ hk
  have hg : 4 * s.p * s.q * (3 - m) = (15 - 17 * s.p) * m := by
    apply mul_right_cancel₀ hu.ne'
    linear_combination hf - 4 * s.q * he + 24 * m ^ 2 * s.total
  have hp : 0 < (15 - 17 * s.p) * m := by
    rw [← hg]
    exact mul_pos (mul_pos (mul_pos (by norm_num) s.hp) s.hq) ht
  have hr : 0 < 15 - 17 * s.p := pos_of_mul_pos_left hp hu.le
  have hh : (5 * s.p - 3) * (77 * s.p - 75) * m ^ 2 = 0 := by
    have hsq := congrArg (fun x : ℝ => x ^ 2) hg
    linear_combination -hsq - 16 * s.p * s.q * he + 96 * s.p * m ^ 2 * s.total
  have hv' := (mul_eq_zero.mp hh).resolve_right (pow_ne_zero 2 hu.ne')
  rcases mul_eq_zero.mp hv' with h₁' | h₂'
  · linarith only [h₁']
  · linarith only [h₂', hr]

/-- One common non-affine choice has strictly smaller worst risk than every
affine choice as long as the omission probabilities are unequal. -/
theorem improve (s : Split) (hne : s.p ≠ 3 / 5) :
    ∃ m v w : ℝ, ∀ a b : ℝ, peak s m v w < peak s a b b := by
  obtain ⟨a, b, ha, hb, h⟩ := affine_minimum s
  have h' : ¬JointMinimum s a b := fun hj => hne (hj.equal_mass ha hb)
  unfold JointMinimum at h'
  push Not at h'
  obtain ⟨m, v, w, hlt⟩ := h'
  exact ⟨m, v, w, fun x y => hlt.trans_le (h x y)⟩

/-- Explicit parameters in a design with unequal omission probabilities. -/
def exampleSplit : Split := ⟨9 / 10, 1 / 10, by norm_num, by norm_num, by norm_num⟩

/-- An exact upper certificate at group probability nine tenths. -/
lemma example_peak :
    odds exampleSplit * peak exampleSplit (1/4) (11/60) (11/108) = 2437/1440 := by
  norm_num [exampleSplit, odds, peak, rowA, rowB, rowC, rowD, rowE, rowF, charge, max_def]

/-- A prior on three risk rows bounds the entire affine slice from below. -/
lemma example_lower (m l : ℝ) :
    578733/337825 ≤ odds exampleSplit * peak exampleSplit m l l := by
  obtain ⟨a, _, c, d, _, _⟩ := peak_le.mp (le_refl (peak exampleSplit m l l))
  let x := m - 4929/13513
  let y := l - 956/13513
  have he :
      9 / 50 * (rowA m l + 19 * rowC exampleSplit m l l + 30 * rowD exampleSplit m l) =
      578733/337825 + 339/250 * (x + 110/113 * y) ^ 2 + (40539/5650) * y ^ 2 := by
    unfold rowA rowC rowD charge x y exampleSplit
    ring
  have ho : odds exampleSplit = 9 := by norm_num [odds, exampleSplit]
  rw [ho]
  linarith only [he, a, c, d, sq_nonneg (x + 110/113 * y), sq_nonneg y]

end

end StatLean.ExperimentalDesign.FivePeople
