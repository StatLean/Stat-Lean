import StatLean.ExperimentalDesign.SurveySampling.OmissionRules
import StatLean.ExperimentalDesign.SurveySampling.SixLosses

/-!
# When does an unbiased nonlinear adjustment help?

Omit one of five units. Each of the first three is omitted with probability
p divided by three and each of the other two with probability (1-p) divided
by two. The comparison is with every sample-dependent affine rule. The target
is the sum and the response box is the symmetric unit cube. We derive a
necessary and sufficient condition for a strict reduction of worst risk
and establish the minimum sizes for a fixed sample.
-/

/-!
## An observable three-parameter rule on five people

Omit exactly one unit. Each of the first three units has omission probability
p/3 and each of the last two q/2. A cubic correction can enter with opposite
signs on observations from the two groups while retaining design unbiasedness
on all real populations.
-/

open Finset

namespace StatLean.ExperimentalDesign.FivePeople

open Omission

noncomputable section

variable (s : Split)

/-- Probability of a specific omission. -/
def mass (i : Fin 5) : ℝ := if i.val < 3 then s.p / 3 else s.q / 2

lemma mass_pos (i : Fin 5) : 0 < mass s i := by
  unfold mass
  split
  · exact div_pos s.hp (by norm_num)
  · exact div_pos s.hq (by norm_num)

/-- Law on omitted indices. -/
def law : PMF (Fin 5) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (mass s i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (mass_pos s i).le)]
    have h : ∑ i, mass s i = 1 := by
      norm_num [Fin.sum_univ_succ, mass]
      linarith only [s.total]
    rw [h, ENNReal.ofReal_one])

lemma atom (i : Fin 5) : law s i = ENNReal.ofReal (mass s i) := by
  rw [law, PMF.ofFintype_apply]

lemma support (i : Fin 5) : i ∈ (law s).support := by
  rw [PMF.mem_support_iff, atom]
  exact (ENNReal.ofReal_pos.mpr (mass_pos s i)).ne'

/-- Omit one unit and observe the other four distinct labels. -/
def survey : SamplingDesign (Fin 5) := experiment (law s)

/-- Every positive-probability sample has size four. -/
lemma sample_size (z : Finset (Fin 5)) (hz : z ∈ (survey s).support) : z.card = 4 := by
  simpa only [Fintype.card_fin] using Omission.size (D := law s) hz

lemma expectation (f : Fin 5 → ℝ) :
    pmfExpect (law s) f =
      s.p / 3 * (f 0 + f 1 + f 2) + s.q / 2 * (f 3 + f 4) := by
  have h (i : Fin 5) : (law s i).toReal = mass s i := by
    rw [atom, ENNReal.toReal_ofReal (mass_pos s i).le]
  simp only [pmfExpect, h]
  norm_num [Fin.sum_univ_succ, mass]
  ring

/-- Total in coordinates. -/
lemma total (y : Fin 5 → ℝ) : populationTotal y = y 0 + y 1 + y 2 + (y 3 + y 4) := by
  norm_num [populationTotal, Fin.sum_univ_succ]
  ring

/-- Half the adjustment of each last-group coefficient in the linear part. -/
def shift (v w : ℝ) : ℝ := (v + 3 * w) / 8

/-- Coefficient of the third-order term on first-group omissions. -/
def cubic (v w : ℝ) : ℝ := 3 * (v - w) / 8

/-- Report when the two observed values of the first group are x and y
and the sum of the other two observations is Z. -/
def first (m v w x y Z : ℝ) : ℝ :=
  (3 - m) / 2 * (x + y) + (1 + shift v w + cubic v w * (x * y)) * Z

/-- Coefficient of the one observed member of the last group. -/
def remaining (v w K : ℝ) : ℝ := 2 - odds s * (2 * shift v w + 2 * cubic v w * K / 3)

/-- Report when all three members of the first group are observed. -/
def second (m v w x y z t : ℝ) : ℝ :=
  (1 + odds s * m / 3) * (x + y + z) + remaining s v w (x * y + x * z + y * z) * t

/-- A family of rules on the five possible samples. Setting v equal to w
removes the cubic terms. -/
def rule (m v w : ℝ) : Rule (Fin 5) := fun y =>
  ![first m v w (y 1) (y 2) (y 3 + y 4), first m v w (y 0) (y 2) (y 3 + y 4),
    first m v w (y 0) (y 1) (y 3 + y 4), second s m v w (y 0) (y 1) (y 2) (y 4),
    second s m v w (y 0) (y 1) (y 2) (y 3)]

lemma visible (m v w : ℝ) : Visible (rule s m v w) := by
  intro i y z h
  fin_cases i
  · simp [rule, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  · simp [rule, h 0 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  · simp [rule, h 0 (by decide), h 1 (by decide), h 3 (by decide), h 4 (by decide)]
  · simp [rule, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 4 (by decide)]
  · simp [rule, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- Weighted cancellation of the third-order terms leaves each response
with coefficient one in expectation, even outside the box. -/
theorem unbiased (m v w : ℝ) (y : Fin 5 → ℝ) :
    pmfExpect (law s) (rule s m v w y) = populationTotal y := by
  rw [expectation, total]
  let X := y 0 + y 1 + y 2
  let Z := y 3 + y 4
  let K := y 0 * y 1 + y 0 * y 2 + y 1 * y 2
  change s.p / 3 * (first m v w (y 1) (y 2) Z + first m v w (y 0) (y 2) Z +
      first m v w (y 0) (y 1) Z) +
      s.q / 2 * (second s m v w (y 0) (y 1) (y 2) (y 4) +
        second s m v w (y 0) (y 1) (y 2) (y 3)) = X + Z
  unfold first second remaining
  dsimp only [X, Z]
  linear_combination (X + Z) * s.total +
    (m / 3 * X - (shift v w + cubic v w * K / 3) * Z) * odds_mul s

end

end StatLean.ExperimentalDesign.FivePeople

/-!
## Recovering the six losses from the observed values

For each group we compute the conditional error mean and the variation
over the possible omissions. This calculation uses all five records. The
three first signs determine their own sum, pair sum and product.
-/

namespace StatLean.ExperimentalDesign.FivePeople

noncomputable section

/-- Conditional mean error after choosing the first group. -/
def offset (m v w X Z K : ℝ) : ℝ :=
  -m / 3 * X + (shift v w + cubic v w * K / 3) * Z

/-- Slope of the centered omission error within the first group. -/
def slope (m v w Z H : ℝ) : ℝ := (3 - m) / 2 - cubic v w * H * Z

/-- Worst-case calculations use the normalized design risk at a sign profile. -/
def profile (s : Split) (m v w X Z K H : ℝ) : ℝ :=
  offset m v w X Z K ^ 2 + s.q * slope m v w Z H ^ 2 * (1 - X ^ 2 / 9) +
    charge s (2 * shift v w + 2 * cubic v w * K / 3) * (1 - Z ^ 2 / 4)

private lemma first_error (m v w x y z Z : ℝ) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hz : z ^ 2 = 1) :
    first m v w y z Z - (x + y + z + Z) =
    offset m v w (x + y + z) Z (x * y + x * z + y * z) +
    slope m v w Z (x * y * z) * ((x + y + z) / 3 - x) := by
  have h : y * z = (x * y + x * z + y * z) / 3 +
      x * y * z * (x - (x + y + z) / 3) := by
    linear_combination -(2 / 3) * (y * z) * hx + (x * z / 3) * hy + (x * y / 3) * hz
  unfold first offset slope
  linear_combination cubic v w * Z * h

private lemma first_three (m v w x y z Z : ℝ) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hz : z ^ 2 = 1) :
    (first m v w y z Z - (x + y + z + Z)) ^ 2 +
    (first m v w x z Z - (x + y + z + Z)) ^ 2 +
    (first m v w x y Z - (x + y + z + Z)) ^ 2 =
    3 * (offset m v w (x + y + z) Z (x * y + x * z + y * z) ^ 2 +
      slope m v w Z (x * y * z) ^ 2 * (1 - (x + y + z) ^ 2 / 9)) := by
  have hb := first_error m v w y x z Z hy hx hz
  have hc := first_error m v w z x y Z hz hx hy
  rw [show y + x + z = x + y + z by ring, show y * x * z = x * y * z by ring,
    show y * x + y * z + x * z = x * y + x * z + y * z by ring] at hb
  rw [show z + x + y = x + y + z by ring, show z * x * y = x * y * z by ring,
    show z * x + z * y + x * y = x * y + x * z + y * z by ring] at hc
  rw [first_error _ _ _ _ _ _ _ hx hy hz, hb, hc]
  generalize offset m v w _ Z _ = a
  generalize slope m v w Z _ = b
  linear_combination b ^ 2 * (hx + hy + hz)

variable (s : Split)

private lemma last_two (m v w x y z a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (second s m v w x y z b - (x + y + z + (a + b))) ^ 2 +
    (second s m v w x y z a - (x + y + z + (a + b))) ^ 2 =
    2 * ((odds s * offset m v w (x + y + z) (a + b) (x * y + x * z + y * z)) ^ 2 +
      remaining s v w (x * y + x * z + y * z) ^ 2 * (1 - (a + b) ^ 2 / 4)) := by
  let g := offset m v w (x + y + z) (a + b) (x * y + x * z + y * z)
  let r := remaining s v w (x * y + x * z + y * z)
  have he (t : ℝ) : second s m v w x y z t - (x + y + z + (a + b)) =
      -(odds s * g) + r * (t - (a + b) / 2) := by
    dsimp only [g, r, second, offset, remaining]
    ring
  rw [he b, he a]
  change _ = 2 * ((odds s * g) ^ 2 + r ^ 2 * (1 - (a + b) ^ 2 / 4))
  linear_combination r ^ 2 * (ha + hb)

private lemma combine (g b c X Z : ℝ) :
    s.p / 3 * (3 * (g ^ 2 + b ^ 2 * (1 - X ^ 2 / 9))) +
      s.q / 2 * (2 * ((odds s * g) ^ 2 + (2 - odds s * c) ^ 2 * (1 - Z ^ 2 / 4))) =
      odds s * (g ^ 2 + s.q * b ^ 2 * (1 - X ^ 2 / 9) + charge s c * (1 - Z ^ 2 / 4)) := by
  have hr : s.p + s.q * odds s ^ 2 = odds s := by
    linear_combination (odds s - 1) * odds_mul s + odds s * s.total
  have hc : s.q * (2 - odds s * c) ^ 2 = odds s * charge s c := by
    have hp := s.hp
    have hq := s.hq
    unfold odds charge
    field_simp
    ring
  linear_combination g ^ 2 * hr + (1 - Z ^ 2 / 4) * hc -
    b ^ 2 * (1 - X ^ 2 / 9) * odds_mul s

/-- Risk for fixed inputs in the five-record experiment. -/
def loss (T : Omission.Rule (Fin 5)) (y : Fin 5 → ℝ) : ℝ :=
  pmfExpect (law s) fun i => (T y i - populationTotal y) ^ 2

/-- Evaluate a rule on a sign population, accounting for the random omission. -/
lemma sign_loss (m v w : ℝ) (y : Fin 5 → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) :
    loss s (rule s m v w) y =
      odds s * profile s m v w (y 0 + y 1 + y 2) (y 3 + y 4)
        (y 0 * y 1 + y 0 * y 2 + y 1 * y 2) (y 0 * y 1 * y 2) := by
  have hs (j) : y j ^ 2 = 1 := by rcases hy j with h | h <;> rw [h] <;> norm_num
  rw [loss, expectation, total]
  simp only [rule, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [first_three _ _ _ _ _ _ _ (hs 0) (hs 1) (hs 2),
    last_two _ _ _ _ _ _ _ _ _ (hs 3) (hs 4)]
  exact combine s _ _ (2 * shift v w + 2 * cubic v w * (y 0 * y 1 + y 0 * y 2 + y 1 * y 2) / 3) _ _

end

end StatLean.ExperimentalDesign.FivePeople

/-!
## All six losses occur

The first three signs give one of four triples of elementary symmetric
functions. Global reflection reduces these four possibilities to two.
Each can be paired with three possible sums of the last two signs.
-/

namespace StatLean.ExperimentalDesign.FivePeople

open Omission RootRisk

noncomputable section

variable (s : Split) (m v w : ℝ)

private lemma atA : profile s m v w 3 (-2) 3 1 = rowA m v := by
  unfold profile offset slope shift cubic rowA
  ring

private lemma atB : profile s m v w 3 0 3 1 = rowB s m v := by
  unfold profile offset slope shift cubic rowB charge
  ring

private lemma atC : profile s m v w 1 (-2) (-1) (-1) = rowC s m v w := by
  unfold profile offset slope shift cubic rowC
  ring

private lemma atD : profile s m v w 1 0 (-1) (-1) = rowD s m w := by
  unfold profile offset slope shift cubic rowD charge
  ring

private lemma atE : profile s m v w 3 2 3 1 = rowE m v := by
  unfold profile offset slope shift cubic rowE
  ring

private lemma atF : profile s m v w 1 2 (-1) (-1) = rowF s m v w := by
  unfold profile offset slope shift cubic rowF
  ring

private lemma flip (X Z K H : ℝ) :
    profile s m v w (-X) (-Z) K (-H) = profile s m v w X Z K H := by
  unfold profile offset slope
  ring

private lemma three {x y z : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) :
    let X := x + y + z
    let K := x * y + x * z + y * z
    let H := x * y * z
    (X = 3 ∧ K = 3 ∧ H = 1) ∨ (X = 1 ∧ K = -1 ∧ H = -1) ∨
    (X = -3 ∧ K = 3 ∧ H = -1) ∨ (X = -1 ∧ K = -1 ∧ H = 1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> norm_num

private lemma two {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a + b = -2 ∨ a + b = 0 ∨ a + b = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Each sign profile is bounded by the six representative rows. -/
lemma profile_le (y : Fin 5 → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) :
    profile s m v w (y 0 + y 1 + y 2) (y 3 + y 4)
      (y 0 * y 1 + y 0 * y 2 + y 1 * y 2) (y 0 * y 1 * y 2) ≤ peak s m v w := by
  have hu (Z : ℝ) (hZ : Z = -2 ∨ Z = 0 ∨ Z = 2) :
      profile s m v w 3 Z 3 1 ≤ peak s m v w ∧
      profile s m v w 1 Z (-1) (-1) ≤ peak s m v w := by
    obtain ⟨ha, hb, hc, hd, he, hf⟩ := peak_le.mp (le_refl (peak s m v w))
    rcases hZ with rfl | rfl | rfl
    · rw [atA, atC]
      exact ⟨ha, hc⟩
    · rw [atB, atD]
      exact ⟨hb, hd⟩
    · rw [atE, atF]
      exact ⟨he, hf⟩
  have hp := hu _ (two (hy 3) (hy 4))
  have hn := hu (-(y 3 + y 4)) (by
    rcases two (hy 3) (hy 4) with h | h | h <;> rw [h] <;> norm_num)
  rcases three (hy 0) (hy 1) (hy 2) with
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [a, b, c]
    exact hp.1
  · rw [a, b, c]
    exact hp.2
  · rw [a, b, c]
    simpa only [neg_neg] using
      (flip s m v w 3 (-(y 3 + y 4)) 3 1).trans_le hn.1
  · rw [a, b, c]
    simpa only [neg_neg] using
      (flip s m v w 1 (-(y 3 + y 4)) (-1) (-1)).trans_le hn.2

/-- The full response box admits the risk bound from the six sign rows. -/
theorem budget : BoxBudget (survey s) 0 1 (odds s * peak s m v w) := by
  apply of_signs (visible s m v w)
  intro y hy
  refine ⟨unbiased s m v w y, ?_⟩
  exact (sign_loss s m v w y hy).trans_le
    (mul_le_mul_of_nonneg_left (profile_le s m v w y hy) (odds_pos s).le)

private lemma witness {T : Rule (Fin 5)} {B : ℝ} (h : Feasible (law s) T B)
    (he : ∀ y, Bounded y → T y = rule s m v w y)
    {y : Fin 5 → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) :
    odds s * profile s m v w (y 0 + y 1 + y 2) (y 3 + y 4)
      (y 0 * y 1 + y 0 * y 2 + y 1 * y 2) (y 0 * y 1 * y 2) ≤ B := by
  have hB : Bounded y := by
    intro i
    rcases hy i with e | e <;> simp [e]
  have hr := (h.2 y hB).2
  rw [he y hB] at hr
  rw [← sign_loss s m v w y hy]
  exact hr

/-- Any feasible rule agreeing with the parametric rule on the box
pays for each of the six specific sign populations. -/
lemma necessary {T : Rule (Fin 5)} {B : ℝ} (h : Feasible (law s) T B)
    (he : ∀ y, Bounded y → T y = rule s m v w y) :
    odds s * peak s m v w ≤ B := by
  have ho := odds_pos s
  rw [mul_comm, ← le_div_iff₀ ho, peak_le]
  simp only [le_div_iff₀ ho, mul_comm _ (odds s)]
  have h0 (y : Fin 5 → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) := witness s m v w h he hy
  have h1 := h0 (y := ![1, 1, 1, -1, -1]) (by
    intro j
    fin_cases j <;> norm_num)
  norm_num at h1
  rw [atA] at h1
  have h2 := h0 (y := ![1, 1, 1, 1, -1]) (by
    intro j
    fin_cases j <;> norm_num)
  norm_num at h2
  rw [atB] at h2
  have h3 := h0 (y := ![1, 1, -1, -1, -1]) (by
    intro j
    fin_cases j <;> norm_num)
  norm_num at h3
  rw [atC] at h3
  have h4 := h0 (y := ![1, 1, -1, 1, -1]) (by
    intro j
    fin_cases j <;> norm_num)
  norm_num at h4
  rw [atD] at h4
  have h5 := h0 (y := ![1, 1, 1, 1, 1]) (by
    intro j
    fin_cases j <;> norm_num)
  norm_num at h5
  rw [atE] at h5
  have h6 := h0 (y := ![1, 1, -1, 1, 1]) (by
    intro j
    fin_cases j <;> norm_num)
  norm_num at h6
  rw [atF] at h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end

end StatLean.ExperimentalDesign.FivePeople

/-!
## Reducing arbitrary samplewise affine competitors

After symmetrization, the diagonal coefficients vanish by observability.
Each of the other coefficients depends only on the two groups. Unbiasedness
determines two of the four numbers from the other two.
-/

open Finset

namespace StatLean.ExperimentalDesign.FivePeople

open Omission

noncomputable section

private lemma swapped {D : PMF (Fin 5)} {i j : Fin 5} (h : D i = D j) (k : Fin 5) :
    D (Equiv.swap i j k) = D k := by
  rw [Equiv.swap_apply_def]
  split
  · subst k
    exact h.symm
  split
  · subst k
    exact h
  rfl

private lemma matching {D : PMF (Fin 5)} {T : Rule (Fin 5)} (ht : Invariant D T)
    {i j a b : Fin 5} (hij : i ≠ j) (hab : a ≠ b) (hi : D i = D a) (hj : D j = D b) :
    T (unitVector j) i = T (unitVector b) a := by
  let σ := Equiv.swap i a
  have ha : σ i = a := Equiv.swap_apply_left i a
  have hn : a ≠ σ j := by rw [← ha]; exact σ.injective.ne hij
  have he : D (σ j) = D b := (swapped hi j).trans hj
  have h := ht.column (σ.trans (Equiv.swap (σ j) b))
    (fun k => (swapped he _).trans (swapped hi k)) i j
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left, ha,
    Equiv.swap_apply_of_ne_of_ne hn hab] at h
  exact h.symm

/-- Coefficients indexed by the omitted group and the observed group.
The diagonal is zero because the dropped response cannot be used. -/
def matrix (a b c d : ℝ) (i j : Fin 5) : ℝ :=
  if i = j then 0 else if i.val < 3 then (if j.val < 3 then a else b)
    else (if j.val < 3 then c else d)

/-- Rule determined by the four common coefficients. -/
def grouped (a b c d : ℝ) : Rule (Fin 5) :=
  fun y i => ∑ j, matrix a b c d i j * y j

variable {s : Split} {T : Rule (Fin 5)} {B : ℝ}

private lemma symmetric_columns (ht : Feasible (law s) T B) (hi : Invariant (law s) T)
    (ho : Reflects T) :
    ∃ a b c d, ∀ i j, T (unitVector j) i = matrix a b c d i j := by
  refine ⟨T (unitVector 1) 0, T (unitVector 3) 0, T (unitVector 0) 3,
    T (unitVector 4) 3, fun i j => ?_⟩
  rw [matrix]
  split
  · subst j
    exact coefficient_diag ho ht.1 _
  next h =>
    by_cases ha : i.val < 3 <;> by_cases hb : j.val < 3 <;> simp only [ha, hb,
      ↓reduceIte] <;> apply matching hi h (by decide) <;> simp [atom, mass, ha, hb]

private lemma constraints {a b c d : ℝ} (ht : Feasible (law s) T B)
    (hc : ∀ i j, T (unitVector j) i = matrix a b c d i j) :
    2 * s.p / 3 * a + s.q * c = 1 ∧ s.p * b + s.q / 2 * d = 1 := by
  have h₁ := (ht.2 _ (unit_bounded 0)).1
  have h₂ := (ht.2 _ (unit_bounded 3)).1
  rw [expectation, total] at h₁ h₂
  simp only [hc] at h₁ h₂
  norm_num [matrix, unitVector] at h₁ h₂
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

lemma diagonal_rule (s : Split) (m l : ℝ) :
    rule s m l l =
      grouped ((3 - m) / 2) (1 + l/2) (1 + odds s * m / 3) (2 - odds s * l) := by
  funext y i
  fin_cases i <;>
    norm_num [rule, grouped, Fin.sum_univ_succ, matrix, first, second, remaining, shift, cubic] <;>
    ring

lemma diagonal_affine (s : Split) (m l : ℝ) : Affine (rule s m l l) := by
  rw [diagonal_rule]
  intro i
  refine ⟨0, matrix ((3 - m) / 2) (1 + l/2) (1 + odds s * m / 3)
    (2 - odds s * l) i, fun y _ => ?_⟩
  rw [grouped, zero_add]

/-- All affine competitors, including rules with intercepts and individual
coefficients on each possible sample, are covered by the two-parameter bound. -/
lemma affine_reduction (h : AffineBox (survey s) B) :
    ∃ m l : ℝ, odds s * peak s m l l ≤ B := by
  obtain ⟨R, hr, ha⟩ := (affine_iff (support s)).mp h
  obtain ⟨F, ht, ho, hi, hF⟩ := symmetrize hr
  obtain ⟨a, b, c, d, hc⟩ := symmetric_columns ht hi ho
  obtain ⟨hx, hz⟩ := constraints ht hc
  have h₁ : c = 1 + odds s * (3 - 2 * a) / 3 := by
    apply mul_left_cancel₀ s.hq.ne'
    linear_combination hx - s.total + (2 * a / 3 - 1) * odds_mul s
  have h₂ : d = 2 - odds s * (2 * b - 2) := by
    apply mul_left_cancel₀ s.hq.ne'
    linear_combination 2 * hz - 2 * s.total + (2 * b - 2) * odds_mul s
  refine ⟨3 - 2 * a, 2 * b - 2, necessary _ _ _ _ ht ?_⟩
  intro y hy
  rw [diagonal_rule, show (3 - (3 - 2 * a)) / 2 = a by ring,
    show 1 + (2 * b - 2) / 2 = b by ring, ← h₁, ← h₂]
  funext i
  rw [expand (hF ha) ho i hy, grouped]
  exact sum_congr rfl fun j _ => by rw [hc]

end

end StatLean.ExperimentalDesign.FivePeople

/-!
## Attainability in the affine class and the equal-probability boundary

For a symmetric affine rule the six risk rows suffice on the whole box.
At equal omission probabilities, symmetry alone gives a lower bound for
every unbiased estimator by considering three positive and two negative signs.
-/

open Finset

namespace StatLean.ExperimentalDesign.FivePeople

open Omission RootRisk

noncomputable section

variable (s : Split)

private lemma grouped_mix (a b c d : ℝ) (y z : Fin 5 → ℝ) (t : ℝ) (i : Fin 5) :
    grouped a b c d (fun j => (1 - t) * y j + t * z j) i =
      (1 - t) * grouped a b c d y i + t * grouped a b c d z i := by
  unfold grouped
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma loss_mix (a b c d : ℝ) (y z : Fin 5 → ℝ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    loss s (grouped a b c d) (fun i => (1 - t) * y i + t * z i) ≤
      (1 - t) * loss s (grouped a b c d) y + t * loss s (grouped a b c d) z := by
  have he : populationTotal (fun i => (1 - t) * y i + t * z i) =
      (1 - t) * populationTotal y + t * populationTotal z := by
    simp only [populationTotal, sum_add_distrib, mul_sum]
  rw [loss, loss, loss, ← pmfExpect_smul, ← pmfExpect_smul, ← pmfExpect_add]
  apply pmfExpect_mono
  intro i
  rw [grouped_mix, he]
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (sq_nonneg ((grouped a b c d y i - populationTotal y) -
      (grouped a b c d z i - populationTotal z)))
  linarith only [h]

lemma diagonal_loss (m l : ℝ) (y : Fin 5 → ℝ) (hy : Bounded y) :
    loss s (rule s m l l) y ≤ odds s * peak s m l l := by
  refine ThinSamples.extend_vertices (loss s (rule s m l l)) ?_ ?_ y hy
  · intro X
    have he (i : Fin 5) : ThinSamples.bit X i = 1 ∨ ThinSamples.bit X i = -1 := by
      by_cases h : i ∈ X <;> simp [ThinSamples.bit, h]
    rw [sign_loss s _ _ _ _ he]
    exact mul_le_mul_of_nonneg_left (profile_le s m l l _ he) (odds_pos s).le
  · rw [diagonal_rule]
    exact loss_mix s _ _ _ _

variable {s} {B : ℝ}

/-- The exact affine optimization is the maximum of six quadratics
in two parameters. No symmetry is required of the competitor. -/
lemma affine_budget_iff :
    AffineBox (survey s) B ↔ ∃ m l : ℝ, odds s * peak s m l l ≤ B := by
  refine ⟨affine_reduction, ?_⟩
  rintro ⟨m, l, h⟩
  refine (affine_iff (support s)).mpr ⟨rule s m l l, ⟨visible s m l l, ?_⟩,
    diagonal_affine s m l⟩
  intro y hy
  exact ⟨unbiased s m l l y, (diagonal_loss s m l y hy).trans h⟩

private lemma uniform (hp : s.p = 3 / 5) (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    law s (σ i) = law s i := by
  have h (j : Fin 5) : mass s j = 1/5 := by
    unfold mass
    split <;> linarith only [hp, s.total]
  rw [atom, atom, h, h]

/-- Three positive and two negative responses. -/
private def nearlyTied : Fin 5 → ℝ := ![1, 1, 1, -1, -1]

private lemma zero_on_tie {T : Rule (Fin 5)} (hp : s.p = 3 / 5)
    (ht : Visible T) (ho : Reflects T) (hi : Invariant (law s) T) :
    T nearlyTied 0 = 0 ∧ T nearlyTied 1 = 0 ∧ T nearlyTied 2 = 0 := by
  let τ := (Equiv.swap (1 : Fin 5) 3).trans (Equiv.swap 2 4)
  have h : T (nearlyTied ∘ τ) 0 = T (-nearlyTied) 0 := by
    apply ht
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    all_goals norm_num [τ, Equiv.swap_apply_def, nearlyTied]
  have he : τ 0 = 0 := by unfold τ; decide
  rw [hi τ (uniform hp τ), he, ho] at h
  have h0 : T nearlyTied 0 = 0 := by linarith
  have h₁ : nearlyTied ∘ Equiv.swap 0 1 = nearlyTied := by
    funext j
    fin_cases j <;> norm_num [Equiv.swap_apply_def, nearlyTied]
  have h₂ : nearlyTied ∘ Equiv.swap 0 2 = nearlyTied := by
    funext j
    fin_cases j <;> norm_num [Equiv.swap_apply_def, nearlyTied]
  have r₁ := hi (Equiv.swap 0 1) (uniform hp _) nearlyTied 0
  have r₂ := hi (Equiv.swap 0 2) (uniform hp _) nearlyTied 0
  rw [h₁, Equiv.swap_apply_left, h0] at r₁
  rw [h₂, Equiv.swap_apply_left, h0] at r₂
  exact ⟨h0, r₁.symm, r₂.symm⟩

/-- A uniform omission forces a worst risk of at least 3/2 for any
observable unbiased rule. -/
lemma uniform_lower (hp : s.p = 3 / 5) (h : BoxBudget (survey s) 0 1 B) :
    3 / 2 ≤ B := by
  obtain ⟨R, hr⟩ := (box_iff (support s)).mp h
  obtain ⟨T, ht, ho, hi, _⟩ := symmetrize hr
  obtain ⟨h₀, h₁, h₂⟩ := zero_on_tie hp ht.1 ho hi
  have hy : Bounded nearlyTied := by intro j; fin_cases j <;> norm_num [nearlyTied]
  obtain ⟨hmean, hrisk⟩ := ht.2 _ hy
  have hy' : populationTotal nearlyTied = 1 := by rw [total]; norm_num [nearlyTied]
  have hq : s.q = 2/5 := by linarith only [hp, s.total]
  rw [expectation, hp, hq, hy', h₀, h₁, h₂] at hmean hrisk
  linarith only [hmean, hrisk, sq_nonneg (T nearlyTied 3 - 5/2),
    sq_nonneg (T nearlyTied 4 - 5/2)]

/-- The sample sum times five fourths attains the lower bound. -/
lemma uniform_budget (hp : s.p = 3 / 5) :
    AffineBox (survey s) B ↔ 3 / 2 ≤ B := by
  constructor
  · rintro ⟨T, ht, hr, _⟩
    exact uniform_lower hp ⟨T, ht, fun y hy => hr y ((bounded_iff y).mp hy)⟩
  intro h
  refine affine_budget_iff.mpr ⟨1/2, 1/2, ?_⟩
  have hq : s.q = 2/5 := by linarith only [hp, s.total]
  have he : odds s * peak s (1/2) (1/2) (1/2) = 3/2 := by
    norm_num [odds, peak, rowA, rowB, rowC, rowD, rowE, rowF, charge, hp, hq, max_def]
  exact he.trans_le h

end

end StatLean.ExperimentalDesign.FivePeople

/-!
## Strict gain from nonlinear design-unbiased estimation at fixed sample size

The population is in [-1,1] to the fifth power. The target is the fixed
population total. The comparison allows arbitrary sample-dependent slopes
and intercepts. The worst squared risk is measured over the entire box,
with the same design and the same unbiasedness constraint for both classes.

Wretman (2007, Statistics in Transition 8, Section 3) studies existence of
nonlinear unbiased estimators. Chen, Valiant and Valiant (arXiv:1911.03605v2,
Fact 1 and Example 4) show a strict gap with a random target and no design
unbiasedness requirement. Here the distinction within the five-person family
is decided exactly by equality of the omission probabilities.
-/

namespace StatLean.ExperimentalDesign.FivePeople

open Omission RootRisk

noncomputable section

/-- The affine minimizer exists even among rules that assign separate
coefficients to every possible sample. -/
theorem affine_attained (s : Split) :
    ∃ m l, IsLeast {b | AffineBox (survey s) b} (odds s * peak s m l l) := by
  obtain ⟨m, l, _, _, h⟩ := affine_minimum s
  refine ⟨m, l, affine_budget_iff.mpr ⟨m, l, le_rfl⟩, ?_⟩
  intro c hc
  obtain ⟨x, y, hxy⟩ := affine_reduction hc
  exact (mul_le_mul_of_nonneg_left (h x y) (odds_pos s).le).trans hxy

/-- For three units with omission chance p/3 and two with q/2, some
unbiased rule strictly improves the worst squared error over every
samplewise affine unbiased rule exactly when p differs from 3/5. -/
theorem advantage_iff (s : Split) : Advantage (survey s) ↔ s.p ≠ 3 / 5 := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩ hp
    exact hab.not_ge (hb _ ((uniform_budget hp).mpr (uniform_lower hp ha)))
  intro hn
  obtain ⟨x, y, h⟩ := affine_attained s
  obtain ⟨m, v, w, hlt⟩ := improve s hn
  exact ⟨_, _, mul_lt_mul_of_pos_left (hlt x y) (odds_pos s), budget s m v w,
    fun _ hc => h.2 hc⟩

/-- The allowed omission probabilities are all positive. The two individual
rates agree precisely at the boundary in the preceding comparison. -/
lemma rate_criterion (s : Split) :
    Advantage (survey s) ↔ mass s 0 ≠ mass s 3 := by
  rw [advantage_iff]
  have h : mass s 0 = mass s 3 ↔ s.p = 3 / 5 := by
    norm_num [mass]
    constructor <;> intro e <;> linarith only [e, s.total]
  exact not_congr h.symm

/-- Exact rational separation with positive probability on all five
four-person samples. No approximation of either optimum is required. -/
theorem strict_example :
    BoxBudget (survey exampleSplit) 0 1 (2437/1440) ∧
    (∀ B, AffineBox (survey exampleSplit) B → 578733/337825 ≤ B) ∧
    (2437 : ℝ)/1440 + 1/50 < 578733/337825 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [← example_peak]
    exact budget _ _ _ _
  intro B hb
  obtain ⟨m, l, h⟩ := affine_reduction hb
  exact (example_lower m l).trans h

/-- The least possible sample and population sizes for strict improvement
are attained simultaneously by one design. -/
theorem sharp_size :
    (∀ {U : Type*} [Fintype U] [DecidableEq U] (P : SamplingDesign U) (n : ℕ),
      (∀ s ∈ P.support, s.card = n) → Advantage P → 4 ≤ n ∧ n < Fintype.card U) ∧
    (∃ P : SamplingDesign (Fin 5), (∀ s ∈ P.support, s.card = 4) ∧ Advantage P) := by
  refine ⟨fun {_} _ _ _ _ hs h => h.size hs, survey exampleSplit,
    sample_size exampleSplit, (advantage_iff _).mpr ?_⟩
  norm_num [exampleSplit]

end

end StatLean.ExperimentalDesign.FivePeople
