import StatLean.ExperimentalDesign.SurveySampling.MeanDesign

/-!
# Least favourable priors on the seven-point design

A finite posterior calibration calculation for the bounded mean
problem of `MeanDesign`. The target of the decision problem is
the population mean on the binary scale.

## Extremal record probabilities in a seven-point sampling problem

The population consists of seven signs. One of the seven lines of a Fano
plane is drawn uniformly and the three labelled signs on it are observed.
Calibration requires the shrinkage report for the population total of signs
to be a posterior mean, including the zero-mass convention expressed without
division. The uniform line probability cancels from these equations.

This section compares priors. It does not vary the sampling design or infer
uniqueness of decision rules from uniqueness of priors.
-/

open Finset

namespace StatLean.ExperimentalDesign.SevenPoint

noncomputable section

/-- A labelled three-sign observation, with true representing the positive sign. -/
abbrev Triple := Bool × Bool × Bool

/-- Population signs. The last four positions are named A, B, C, D in that order. -/
abbrev World := Triple × Bool × Bool × Bool × Bool

/-- The line of the first three points, followed by three matchings of the last four. -/
inductive Line where
  | first | ab | cd | ac | bd | ad | bc
  deriving DecidableEq

/-- Enumeration of the seven possible sampled lines. -/
instance instFintypeLine : Fintype Line where
  elems := {.first, .ab, .cd, .ac, .bd, .ad, .bc}
  complete := by intro s; cases s <;> decide

/-- Observed data in the order used for each line. -/
def observe (s : Line) (w : World) : Triple :=
  let ⟨⟨x, y, z⟩, a, b, c, d⟩ := w
  match s with
  | .first => (x, y, z)
  | .ab => (x, a, b)
  | .cd => (x, c, d)
  | .ac => (y, a, c)
  | .bd => (y, b, d)
  | .ad => (z, a, d)
  | .bc => (z, b, c)

/-- Interpret a Boolean as a sign. -/
def bit (a : Bool) : ℤ := if a then 1 else -1

/-- Sum of the signs on an observed line. -/
def subtotal (z : Triple) : ℤ := bit z.1 + bit z.2.1 + bit z.2.2

/-- The parameter on the signed-total scale. -/
def total (w : World) : ℤ :=
  subtotal w.1 + bit w.2.1 + bit w.2.2.1 + bit w.2.2.2.1 + bit w.2.2.2.2

/-- Exact record indicator. -/
def hit (s : Line) (z : Triple) (w : World) : ℤ :=
  if observe s w = z then 1 else 0

/-- Average against a real mass function. -/
def mean (p f : World → ℝ) : ℝ := ∑ w, p w * f w

/-- Probability of a particular labelled record conditional on choosing line s. -/
def record (p : World → ℝ) (s : Line) (z : Triple) : ℝ :=
  mean p (fun w => (hit s z w : ℝ))

/-- Unnormalised posterior first moment of the true total. -/
def moment (p : World → ℝ) (s : Line) (z : Triple) : ℝ :=
  mean p (fun w => ((hit s z w * total w : ℤ) : ℝ))

/-- Shrinkage multiplier on the signed-total scale. -/
def rho : ℝ := 3 - Real.sqrt 2

/-- A probability mass function for which every shrinkage report is Bayes.
There is no requirement that all observations have positive probability. -/
def Calibrated (p : World → ℝ) : Prop :=
  (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧
  ∀ s z, moment p s z = rho * (subtotal z : ℝ) * record p s z

private lemma sqrt_bounds : 141 / 100 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 142 / 100 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

/-! ## Certificate in the real quadratic field

An atom carries integer coefficients (u,v) for (u + v sqrt(2))/2304.
Separate the certificate from the real-valued interpretation. Only closed
integer and Boolean equalities are passed to the kernel for reduction.
-/

private abbrev Pair := ℤ × ℤ
private abbrev Tail := Bool × Bool × Bool × Bool
private abbrev Atom := World × Pair

private def value (q : Pair) : ℝ := ((q.1 : ℝ) + (q.2 : ℝ) * Real.sqrt 2) / 2304

private def attachTail (z : Triple) (xs : List (Tail × Pair)) : List Atom :=
  xs.map fun r => ((z, r.1), r.2)

private def constantTail (b : Bool) (q : Pair) : List (Tail × Pair) :=
  [((b, b, b, b), q)]

private def exceptionalTail (b : Bool) (q : Pair) : List (Tail × Pair) :=
  [((b, !b, !b, !b), q), ((!b, b, !b, !b), q),
    ((!b, !b, b, !b), q), ((!b, !b, !b, b), q)]

private def minority (x y z : Pair) : List (Tail × Pair) :=
  constantTail false (-76, 72) ++ exceptionalTail true (274, -162) ++
  [((true, true, false, false), x), ((false, false, true, true), x),
   ((true, false, true, false), y), ((false, true, false, true), y),
   ((true, false, false, true), z), ((false, true, true, false), z)] ++
  exceptionalTail false (-122, 90) ++ constantTail true (140, -72)

private def atoms : List Atom :=
  let yes : Pair := (176, -72)
  let no : Pair := (-40, 36)
  attachTail (false, false, false)
    (constantTail false (-1152, 936) ++ constantTail true (576, -360)) ++
  attachTail (true, false, false) (minority yes no no) ++
  attachTail (false, true, false) (minority no yes no) ++
  attachTail (false, false, true) (minority no no yes) ++
  attachTail (true, true, true)
    (constantTail false (324, -216) ++ exceptionalTail true (-198, 162) ++
     exceptionalTail false (414, -234) ++ constantTail true (-900, 792))

private def assemble : List Atom → World → ℝ
  | [], _ => 0
  | a :: l, w => (if w = a.1 then value a.2 else 0) + assemble l w

/-- A finitely supported prior attaining the all-positive record bound. -/
def endpoint : World → ℝ := assemble atoms

private def acc (f : World → ℤ) (c : Pair → ℤ) : List Atom → ℤ
  | [] => 0
  | a :: l => f a.1 * c a.2 + acc f c l

private def coeff (f : World → ℤ) (l : List Atom) : Pair :=
  (acc f Prod.fst l, acc f Prod.snd l)

private lemma mean_coeff (f : World → ℤ) (l : List Atom) :
    mean (assemble l) (fun w => (f w : ℝ)) = value (coeff f l) := by
  induction l with
  | nil => simp [mean, assemble, value, coeff, acc]
  | cons a l ih =>
    have h : mean (assemble (a :: l)) (fun w => (f w : ℝ)) =
        value a.2 * (f a.1 : ℝ) + mean (assemble l) (fun w => (f w : ℝ)) := by
      simp [mean, assemble, add_mul, ite_mul, sum_add_distrib]
    rw [h, ih]
    simp only [value, coeff, acc]
    push_cast
    ring

private lemma assemble_nonneg (l : List Atom)
    (h : ∀ a ∈ l, 0 ≤ 100 * a.2.1 + 141 * a.2.2 ∧
      0 ≤ 100 * a.2.1 + 142 * a.2.2) (w : World) : 0 ≤ assemble l w := by
  induction l with
  | nil => simp [assemble]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    rw [assemble]
    refine add_nonneg ?_ (ih h.2)
    split
    case isFalse => exact le_rfl
    have hl : (0 : ℝ) ≤ 100 * (a.2.1 : ℝ) + 141 * (a.2.2 : ℝ) := by
      exact_mod_cast h.1.1
    have hu : (0 : ℝ) ≤ 100 * (a.2.1 : ℝ) + 142 * (a.2.2 : ℝ) := by
      exact_mod_cast h.1.2
    unfold value
    apply div_nonneg _ (by norm_num)
    rcases le_total 0 (a.2.2 : ℝ) with hb | hb
    · linarith [mul_nonneg hb (sub_nonneg.mpr sqrt_bounds.1)]
    · linarith [mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.mpr sqrt_bounds.2)]

private def scale (k : ℤ) (q : Pair) : Pair :=
  (k * (3 * q.1 - 2 * q.2), k * (3 * q.2 - q.1))

private lemma value_scale (k : ℤ) (q : Pair) :
    value (scale k q) = rho * k * value q := by
  simp only [value, scale, rho]
  push_cast
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination ((k : ℝ) * (q.2 : ℝ) / 2304) * hs

private def row (s : Line) (z : Triple) : Bool :=
  decide (coeff (fun w => hit s z w * total w) atoms =
    scale (subtotal z) (coeff (hit s z) atoms))

private lemma row_first (z : Triple) : row .first z = true := by
  obtain ⟨x, y, u⟩ := z
  cases x <;> cases y <;> cases u <;> decide +kernel

private lemma row_ab (z : Triple) : row .ab z = true := by
  obtain ⟨x, y, u⟩ := z
  cases x <;> cases y <;> cases u <;> decide +kernel

private lemma row_cd (z : Triple) : row .cd z = true := by
  obtain ⟨x, y, u⟩ := z
  cases x <;> cases y <;> cases u <;> decide +kernel

private lemma row_ac (z : Triple) : row .ac z = true := by
  obtain ⟨x, y, u⟩ := z
  cases x <;> cases y <;> cases u <;> decide +kernel

private lemma row_bd (z : Triple) : row .bd z = true := by
  obtain ⟨x, y, u⟩ := z
  cases x <;> cases y <;> cases u <;> decide +kernel

private lemma row_ad (z : Triple) : row .ad z = true := by
  obtain ⟨x, y, u⟩ := z
  cases x <;> cases y <;> cases u <;> decide +kernel

private lemma row_bc (z : Triple) : row .bc z = true := by
  obtain ⟨x, y, u⟩ := z
  cases x <;> cases y <;> cases u <;> decide +kernel

private lemma certificate (s : Line) (z : Triple) :
    coeff (fun w => hit s z w * total w) atoms =
      scale (subtotal z) (coeff (hit s z) atoms) := by
  apply of_decide_eq_true
  change row s z = true
  cases s
  · exact row_first z
  · exact row_ab z
  · exact row_cd z
  · exact row_ac z
  · exact row_bd z
  · exact row_ad z
  · exact row_bc z

/-- Direct verification of all seven posterior laws by integer arithmetic. -/
lemma endpoint_calibrated : Calibrated endpoint := by
  refine ⟨fun w => assemble_nonneg atoms (by decide +kernel) w, ?_, ?_⟩
  · have h : coeff (fun _ => 1) atoms = (2304, 0) := by decide +kernel
    have he := mean_coeff (fun _ => 1) atoms
    rw [h] at he
    simpa [endpoint, mean, value] using he
  · intro s z
    change mean (assemble atoms) (fun w => ((hit s z w * total w : ℤ) : ℝ)) =
      rho * (subtotal z : ℝ) * mean (assemble atoms) (fun w => (hit s z w : ℝ))
    rw [mean_coeff (fun w => hit s z w * total w), mean_coeff (hit s z),
      certificate, value_scale]

private lemma first_table :
    record endpoint .first (true, true, true) = (1 + Real.sqrt 2) / 8 ∧
    record endpoint .first (false, false, false) = (Real.sqrt 2 - 1) / 4 ∧
    record endpoint .first (true, true, false) = 0 ∧
    record endpoint .first (false, false, true) = (3 - Real.sqrt 2) / 8 := by
  have h (z : Triple) : record endpoint .first z =
      value (coeff (hit .first z) atoms) := mean_coeff _ _
  have ha : coeff (hit .first (true, true, true)) atoms = (288, 288) := by decide +kernel
  have hb : coeff (hit .first (false, false, false)) atoms = (-576, 576) := by decide +kernel
  have hc : coeff (hit .first (true, true, false)) atoms = (0, 0) := by decide +kernel
  have hd : coeff (hit .first (false, false, true)) atoms = (864, -288) := by decide +kernel
  rw [h, h, h, h, ha, hb, hc, hd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [value] <;> ring

/-! ## Constraints on every admissible prior -/

private def sx (w : World) : ℝ := bit w.1.1
private def sy (w : World) : ℝ := bit w.1.2.1
private def sz (w : World) : ℝ := bit w.1.2.2
private def full (w : World) : ℝ := total w
private def seen (s : Line) (w : World) : ℝ := subtotal (observe s w)

private lemma rho_pos : 0 < rho := by
  unfold rho
  linarith [sqrt_bounds.2]

private lemma mean_plus (p f g : World → ℝ) :
    mean p (fun w => f w + g w) = mean p f + mean p g := by
  simp [mean, mul_add, sum_add_distrib]

private lemma mean_mul (p f : World → ℝ) (r : ℝ) :
    mean p (fun w => r * f w) = r * mean p f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun w _ => by ring

private lemma mean_one {p : World → ℝ} (hp : Calibrated p) :
    mean p (fun _ => 1) = 1 := by simp [mean, hp.2.1]

private lemma average_by_line (p f : World → ℝ) (s : Line) (g : Triple → ℝ) :
    mean p (fun w => g (observe s w) * f w) =
      ∑ z, g z * mean p (fun w => (hit s z w : ℝ) * f w) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w _
  simp [hit, ite_mul, mul_ite]
  ring

private lemma test_line {p : World → ℝ} (hp : Calibrated p)
    (s : Line) (g : Triple → ℝ) :
    mean p (fun w => g (observe s w) * full w) =
      rho * mean p (fun w => g (observe s w) * seen s w) := by
  have h (z : Triple) : mean p (fun w => (hit s z w : ℝ) * full w) =
      rho * (subtotal z : ℝ) * record p s z := by
    simpa only [moment, Int.cast_mul, full] using hp.2.2 s z
  have he := average_by_line p (fun _ => 1) s (fun z => g z * (subtotal z : ℝ))
  simp only [mul_one] at he
  rw [average_by_line p full s g]
  unfold seen
  rw [he, mul_sum]
  refine sum_congr rfl ?_
  intro z _
  rw [h, record]
  ring

private lemma line_mean {p : World → ℝ} (hp : Calibrated p) (s : Line) :
    mean p full = rho * mean p (seen s) := by
  simpa only [one_mul] using test_line hp s (fun _ => 1)

private lemma sum_seven (w : World) :
    seen .first w + seen .ab w + seen .cd w + seen .ac w + seen .bd w +
      seen .ad w + seen .bc w = 3 * full w := by
  simp only [seen, observe, subtotal, full, total, Int.cast_add]
  ring

private lemma centered {p : World → ℝ} (hp : Calibrated p) :
    mean p full = 0 ∧ ∀ s, mean p (seen s) = 0 := by
  have h := congrArg (mean p) (funext sum_seven)
  simp only [mean_plus, mean_mul] at h
  have hk : 0 < 7 - 3 * rho := by unfold rho; linarith [sqrt_bounds.1]
  have ht : mean p full = 0 := by
    refine (mul_eq_zero.mp (show (7 - 3 * rho) * mean p full = 0 from ?_)).resolve_left hk.ne'
    linear_combination rho * h + line_mean hp .first + line_mean hp .ab +
      line_mean hp .cd + line_mean hp .ac + line_mean hp .bd +
      line_mean hp .ad + line_mean hp .bc
  exact ⟨ht, fun s => (mul_eq_zero.mp ((line_mean hp s).symm.trans ht)).resolve_left
    rho_pos.ne'⟩

private lemma point_moments {p : World → ℝ} (hp : Calibrated p)
    (u : World → ℝ) (s t : Line) (g : Triple → ℝ)
    (h₁ : ∀ w, g (observe .first w) = u w)
    (h₂ : ∀ w, (bit (observe s w).1 : ℝ) = u w)
    (h₃ : ∀ w, (bit (observe t w).1 : ℝ) = u w)
    (hinc : ∀ w, seen .first w + seen s w + seen t w = full w + 2 * u w)
    (hsq : ∀ w, u w ^ 2 = 1) :
    mean p u = 0 ∧ mean p (fun w => u w * seen .first w) = Real.sqrt 2 := by
  constructor
  · have h := congrArg (mean p) (funext hinc)
    simp only [mean_plus, mean_mul, (centered hp).1, (centered hp).2] at h
    linarith
  · have ha := test_line hp .first g
    have hb := test_line hp s (fun z => bit z.1)
    have hc := test_line hp t (fun z => bit z.1)
    simp only [h₁] at ha
    simp only [h₂] at hb
    simp only [h₃] at hc
    have hh : ∀ w, u w * seen .first w + u w * seen s w + u w * seen t w =
        u w * full w + 2 * 1 := by
      intro w
      linear_combination u w * hinc w + 2 * hsq w
    have hd := congrArg (mean p) (funext hh)
    simp only [mean_plus, mean_mul, mean_one hp] at hd
    have hx : (3 - rho) * mean p (fun w => u w * seen .first w) = 2 := by
      apply mul_left_cancel₀ rho_pos.ne'
      linear_combination rho * hd + hb + hc - (2 - rho) * ha
    apply mul_left_cancel₀ (show Real.sqrt 2 ≠ 0 by positivity)
    rw [show 3 - rho = Real.sqrt 2 by unfold rho; ring] at hx
    rw [hx, ← sq, Real.sq_sqrt (by norm_num)]

private lemma bit_square (b : Bool) : (bit b : ℝ) ^ 2 = 1 := by
  cases b <;> norm_num [bit]

private lemma xyz {p : World → ℝ} (hp : Calibrated p) :
    (mean p sx = 0 ∧ mean p (fun w => sx w * seen .first w) = Real.sqrt 2) ∧
    (mean p sy = 0 ∧ mean p (fun w => sy w * seen .first w) = Real.sqrt 2) ∧
    (mean p sz = 0 ∧ mean p (fun w => sz w * seen .first w) = Real.sqrt 2) := by
  refine ⟨point_moments hp sx .ab .cd (fun z => bit z.1) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => bit_square _),
    point_moments hp sy .ac .bd (fun z => bit z.2.1) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => bit_square _),
    point_moments hp sz .ad .bc (fun z => bit z.2.2) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => bit_square _)⟩
  all_goals
    intro w
    simp only [seen, observe, subtotal, full, total, sx, sy, sz, Int.cast_add]
    ring

private lemma records_nonneg {p : World → ℝ} (hp : Calibrated p) (s : Line) (z : Triple) :
    0 ≤ record p s z := by
  unfold record mean
  apply sum_nonneg
  intro w _
  apply mul_nonneg (hp.1 w)
  simp only [hit]
  split <;> norm_num

private lemma pair_plus (w : World) :
    8 * ((hit .first (true, true, true) w : ℝ) + hit .first (true, true, false) w) =
      1 + 2 * sx w + 2 * sy w + sx w * seen .first w +
        sy w * seen .first w + (-1) * (sz w * seen .first w) := by
  obtain ⟨⟨x, y, z⟩, q⟩ := w
  cases x <;> cases y <;> cases z <;> norm_num [hit, observe, sx, sy, sz, seen, subtotal, bit]

private lemma pair_mixed (w : World) :
    8 * ((hit .first (true, true, false) w : ℝ) + hit .first (true, false, false) w) =
      3 * 1 + 2 * sx w + (-2) * sz w + (-1) * (sx w * seen .first w) +
        sy w * seen .first w + (-1) * (sz w * seen .first w) := by
  obtain ⟨⟨x, y, z⟩, q⟩ := w
  cases x <;> cases y <;> cases z <;> norm_num [hit, observe, sx, sy, sz, seen, subtotal, bit]

/-- Two of the exact two-coordinate marginals of every calibrated prior. -/
lemma record_pair_sums {p : World → ℝ} (hp : Calibrated p) :
    record p .first (true, true, true) + record p .first (true, true, false) =
      (1 + Real.sqrt 2) / 8 ∧
    record p .first (true, true, false) + record p .first (true, false, false) =
      (3 - Real.sqrt 2) / 8 := by
  obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hz, hz'⟩ := xyz hp
  have ha := congrArg (mean p) (funext pair_plus)
  have hb := congrArg (mean p) (funext pair_mixed)
  simp only [mean_plus, mean_mul, mean_one hp, hx, hy, hz, hx', hy', hz'] at ha hb
  unfold record
  constructor <;> linarith

/-- Sharp necessary record intervals, one for identical signs and one for mixed signs. -/
lemma record_bounds {p : World → ℝ} (hp : Calibrated p) :
    record p .first (true, true, true) ∈
      Set.Icc ((Real.sqrt 2 - 1) / 4) ((1 + Real.sqrt 2) / 8) ∧
    record p .first (true, true, false) ∈ Set.Icc 0 ((3 - Real.sqrt 2) / 8) := by
  obtain ⟨ha, hb⟩ := record_pair_sums hp
  have h₁ := records_nonneg hp .first (true, true, false)
  have h₂ := records_nonneg hp .first (true, false, false)
  refine ⟨⟨?_, ?_⟩, h₁, ?_⟩ <;> linarith

/-! ## Reflection and all intermediate values -/

private def opposite (z : Triple) : Triple := (!z.1, !z.2.1, !z.2.2)

private lemma opposite_opposite (z : Triple) : opposite (opposite z) = z := by
  simp [opposite]

private def invert (w : World) : World :=
  (opposite w.1, !w.2.1, !w.2.2.1, !w.2.2.2.1, !w.2.2.2.2)

private lemma invert_invert (w : World) : invert (invert w) = w := by
  simp [invert, opposite_opposite]

private def reversal : Equiv.Perm World :=
  ⟨invert, invert, invert_invert, invert_invert⟩

private lemma reverse_mean (p f : World → ℝ) :
    mean (fun w => p (invert w)) f = mean p (fun w => f (invert w)) := by
  unfold mean
  have h := Equiv.sum_comp reversal (fun w => p (invert w) * f w)
  simpa only [show ∀ w, reversal w = invert w from fun _ => rfl, invert_invert] using h.symm

private lemma bit_not (b : Bool) : bit (!b) = -bit b := by cases b <;> norm_num [bit]

private lemma opposite_subtotal (z : Triple) : subtotal (opposite z) = -subtotal z := by
  simp only [subtotal, opposite, bit_not]
  ring

private lemma invert_total (w : World) : total (invert w) = -total w := by
  simp only [total, invert, opposite_subtotal, bit_not]
  ring

private lemma invert_hit (s : Line) (z : Triple) (w : World) :
    hit s z (invert w) = hit s (opposite z) w := by
  have h : observe s (invert w) = opposite (observe s w) := by cases s <;> rfl
  have hi : opposite (observe s w) = z ↔ observe s w = opposite z := by
    constructor
    · intro e
      rw [← e, opposite_opposite]
    · intro e
      rw [e, opposite_opposite]
  simp only [hit, h, hi]

private lemma reverse_record (p : World → ℝ) (s : Line) (z : Triple) :
    record (fun w => p (invert w)) s z = record p s (opposite z) := by
  rw [record, reverse_mean, record]
  simp only [invert_hit]

private lemma reverse_calibrated {p : World → ℝ} (hp : Calibrated p) :
    Calibrated (fun w => p (invert w)) := by
  refine ⟨fun w => hp.1 _, ?_, ?_⟩
  · exact (Equiv.sum_comp reversal p).trans hp.2.1
  · intro s z
    have h : moment (fun w => p (invert w)) s z = -moment p s (opposite z) := by
      rw [moment, reverse_mean, moment]
      simp only [mean, invert_hit, invert_total, mul_neg, Int.cast_neg, sum_neg_distrib]
    rw [h, hp.2.2, reverse_record, opposite_subtotal, Int.cast_neg]
    ring

private def mix (p q : World → ℝ) (t : ℝ) (w : World) : ℝ :=
  (1 - t) * p w + t * q w

private lemma mix_mean (p q : World → ℝ) (t : ℝ) (f : World → ℝ) :
    mean (mix p q t) f = (1 - t) * mean p f + t * mean q f := by
  simp only [mean, mix, add_mul, sum_add_distrib, mul_sum, mul_assoc]

private lemma mix_record (p q : World → ℝ) (t : ℝ) (s : Line) (z : Triple) :
    record (mix p q t) s z = (1 - t) * record p s z + t * record q s z :=
  mix_mean _ _ _ _

private lemma mix_calibrated {p q : World → ℝ} (hp : Calibrated p) (hq : Calibrated q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Calibrated (mix p q t) := by
  refine ⟨fun w => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp.1 w))
    (mul_nonneg ht.1 (hq.1 w)), ?_, ?_⟩
  · simp only [mix, sum_add_distrib, ← mul_sum, hp.2.1, hq.2.1]
    ring
  · intro s z
    have h : moment (mix p q t) s z = (1 - t) * moment p s z + t * moment q s z :=
      mix_mean _ _ _ _
    rw [h, mix_record, hp.2.2, hq.2.2]
    ring

/-- The complete joint feasible set of the probabilities of +++ and ++− on the first
line. Every point is attained, but the two upper endpoints cannot be attained together. -/
theorem exact_record_region (a b : ℝ) :
    (∃ p, Calibrated p ∧ record p .first (true, true, true) = a ∧
      record p .first (true, true, false) = b) ↔
    a + b = (1 + Real.sqrt 2) / 8 ∧ b ∈ Set.Icc 0 ((3 - Real.sqrt 2) / 8) := by
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    exact ⟨(record_pair_sums hp).1, (record_bounds hp).2⟩
  · rintro ⟨hab, hb⟩
    let t := b / ((3 - Real.sqrt 2) / 8)
    have hd : 0 < (3 - Real.sqrt 2) / 8 := by linarith [sqrt_bounds.2]
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hb.1 hd.le, (div_le_one hd).2 hb.2⟩
    let p := mix endpoint (fun w => endpoint (invert w)) t
    have hp : Calibrated p :=
      mix_calibrated endpoint_calibrated (reverse_calibrated endpoint_calibrated) ht
    have he : record p .first (true, true, false) = b := by
      unfold p
      rw [mix_record, reverse_record, first_table.2.2.1]
      change (1 - t) * 0 + t * record endpoint .first (false, false, true) = b
      rw [first_table.2.2.2, mul_zero, zero_add]
      exact div_mul_cancel₀ _ hd.ne'
    exact ⟨p, hp, by linarith [(record_pair_sums hp).1], he⟩

/-! ## From posterior equations to the minimax decision problem -/

/-- An arbitrary deterministic signed-total report, depending only on the labelled line
and its three observed signs. A report u for the signed total corresponds to the
report (7 + u)/14 for the population mean of the zero-one responses. -/
abbrev Rule := Line → Triple → ℝ

/-- Squared error of the zero-one population mean, averaged over seven equiprobable lines. -/
def risk (d : Rule) (w : World) : ℝ :=
  (∑ s, (d s (observe s w) - (total w : ℝ)) ^ 2) / (7 * 14 ^ 2)

/-- The shrinkage rule on the signed-total scale. -/
def shrink : Rule := fun _ z => rho * subtotal z

/-- The candidate minimax risk on the zero-one population-mean scale. -/
def bound : ℝ := rho ^ 2 / 98

/-- Writing the bound with the ordinary shrinkage denominator. -/
lemma bound_eq : bound = 1 / (2 * (3 + Real.sqrt 2) ^ 2) := by
  have h : rho * (3 + Real.sqrt 2) = 7 := by
    unfold rho
    linear_combination -(Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
  rw [eq_div_iff (by positivity)]
  unfold bound
  linear_combination ((rho * (3 + Real.sqrt 2) + 7) / 49) * h

/-- A prior certifies the minimax lower bound if no rule can beat it on average. -/
def Certifies (p : World → ℝ) : Prop :=
  (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧ ∀ d : Rule, bound ≤ mean p (risk d)

private lemma line_sum (f : Line → ℝ) :
    ∑ s, f s = f .first + f .ab + f .cd + f .ac + f .bd + f .ad + f .bc := by
  have h : (univ : Finset Line) = {.first, .ab, .cd, .ac, .bd, .ad, .bc} := by
    decide +kernel
  rw [h]
  simp [add_assoc]

private lemma squares (w : World) :
    (∑ s, seen s w ^ 2) = full w ^ 2 + 14 := by
  rw [line_sum]
  simp only [seen, observe, subtotal, full, total, Int.cast_add]
  linear_combination 2 * bit_square w.1.1 + 2 * bit_square w.1.2.1 +
    2 * bit_square w.1.2.2 + 2 * bit_square w.2.1 + 2 * bit_square w.2.2.1 +
    2 * bit_square w.2.2.2.1 + 2 * bit_square w.2.2.2.2

/-- The design is an equalizer on the entire binary cube. -/
theorem risk_shrink (w : World) : risk shrink w = bound := by
  have h : rho ^ 2 - 6 * rho + 7 = 0 := by
    unfold rho
    linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h₁ := sum_seven w
  have h₂ := squares w
  rw [line_sum] at h₂
  change (∑ s, (rho * seen s w - full w) ^ 2) / (7 * 14 ^ 2) = rho ^ 2 / 98
  rw [line_sum]
  linear_combination (rho ^ 2 / 1372) * h₂ - (2 * rho * full w / 1372) * h₁ +
    (full w ^ 2 / 1372) * h

private lemma mean_shrink {p : World → ℝ} (hm : (∑ w, p w) = 1) :
    mean p (risk shrink) = bound := by
  simp only [mean, risk_shrink, ← sum_mul, hm, one_mul]

private def cell (p : World → ℝ) (s : Line) (z : Triple) (a : ℝ) : ℝ :=
  mean p (fun w => (hit s z w : ℝ) * (a - full w) ^ 2)

private lemma sum_cells (p : World → ℝ) (d : Rule) :
    1372 * mean p (risk d) = ∑ s, ∑ z, cell p s z (d s z) := by
  calc
    _ = ∑ w, ∑ s, p w * (d s (observe s w) - full w) ^ 2 := by
      rw [mean, mul_sum]
      refine sum_congr rfl ?_
      intro w _
      rw [← mul_sum]
      unfold risk full
      ring
    _ = ∑ s, ∑ w, p w * (d s (observe s w) - full w) ^ 2 := sum_comm
    _ = _ := by
      refine sum_congr rfl ?_
      intro s _
      unfold cell mean
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro w _
      simp [hit, mul_ite, ite_mul]

private def residual (p : World → ℝ) (s : Line) (z : Triple) : ℝ :=
  moment p s z - shrink s z * record p s z

private lemma cell_change (p : World → ℝ) (s : Line) (z : Triple) (a : ℝ) :
    cell p s z a - cell p s z (shrink s z) =
      (a - shrink s z) ^ 2 * record p s z -
        2 * (a - shrink s z) * residual p s z := by
  simp only [residual, moment, record, cell, full, mean, mul_sub, mul_sum,
    ← sum_sub_distrib, Int.cast_mul]
  refine sum_congr rfl ?_
  intro w _
  ring

private lemma contrast (p : World → ℝ) (d : Rule) (hm : (∑ w, p w) = 1) :
    1372 * (mean p (risk d) - bound) =
      ∑ s, ∑ z, ((d s z - shrink s z) ^ 2 * record p s z -
        2 * (d s z - shrink s z) * residual p s z) := by
  rw [← mean_shrink hm, mul_sub, sum_cells, sum_cells, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro s _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun z _ => cell_change p s z _

private lemma record_le_one {p : World → ℝ} (hn : ∀ w, 0 ≤ p w)
    (hm : (∑ w, p w) = 1) (s : Line) (z : Triple) : record p s z ≤ 1 := by
  unfold record mean
  calc
    _ ≤ ∑ w, p w := by
      refine sum_le_sum ?_
      intro w _
      simp only [hit]
      split <;> simp [hn w]
    _ = 1 := hm

/-- Equivalence with the decision-theoretic lower bound, including records of mass zero. -/
theorem certifies_iff (p : World → ℝ) : Certifies p ↔ Calibrated p := by
  constructor
  · rintro ⟨hn, hm, hb⟩
    let d : Rule := fun s z => shrink s z + residual p s z
    let gap : Line → Triple → ℝ := fun s z => (residual p s z) ^ 2 * (2 - record p s z)
    have hg (s : Line) (z : Triple) : 0 < 2 - record p s z := by
      linarith [record_le_one hn hm s z]
    have hpos (s : Line) (z : Triple) : 0 ≤ gap s z :=
      mul_nonneg (sq_nonneg _) (hg s z).le
    have hsum : (∑ s, ∑ z, gap s z) ≤ 0 := by
      have h : (∑ s, ∑ z, gap s z) = -(1372 * (mean p (risk d) - bound)) := by
        rw [contrast p d hm, ← sum_neg_distrib]
        refine sum_congr rfl ?_
        intro s _
        rw [← sum_neg_distrib]
        refine sum_congr rfl ?_
        intro z _
        unfold gap d
        ring
      rw [h]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr (hb d)))
    refine ⟨hn, hm, ?_⟩
    intro s z
    have hl : gap s z ≤ 0 := calc
      _ ≤ ∑ u, gap s u := single_le_sum (fun u _ => hpos s u) (mem_univ z)
      _ ≤ ∑ t, ∑ u, gap t u :=
        single_le_sum (fun t _ => sum_nonneg fun u _ => hpos t u) (mem_univ s)
      _ ≤ 0 := hsum
    have hz : residual p s z ^ 2 = 0 :=
      (mul_eq_zero.mp (le_antisymm hl (hpos s z))).resolve_right (hg s z).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro hp
    refine ⟨hp.1, hp.2.1, ?_⟩
    intro d
    have h : 0 ≤ 1372 * (mean p (risk d) - bound) := by
      rw [contrast p d hp.2.1]
      apply sum_nonneg
      intro s _
      apply sum_nonneg
      intro z _
      have he : residual p s z = 0 := sub_eq_zero.mpr (hp.2.2 s z)
      rw [he, mul_zero, sub_zero]
      exact mul_nonneg (sq_nonneg _) (records_nonneg hp s z)
    linarith

/-- No labelled three-sign rule can have risk strictly below the stated value everywhere. -/
lemma exists_risk_ge_bound (d : Rule) : ∃ w, bound ≤ risk d w := by
  have hp := (certifies_iff endpoint).mpr endpoint_calibrated
  obtain ⟨w, _, hw⟩ := exists_max_image (univ : Finset World) (risk d) univ_nonempty
  refine ⟨w, le_trans (hp.2.2 d) ?_⟩
  unfold mean
  calc
    _ ≤ ∑ v, endpoint v * risk d w := sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hw v hv) (hp.1 v)
    _ = risk d w := by rw [← sum_mul, hp.2.1, one_mul]

/-- The sharp joint interval applied to actual least favourable priors for mean risk. -/
theorem least_favourable_records (a b : ℝ) :
    (∃ p, Certifies p ∧ record p .first (true, true, true) = a ∧
      record p .first (true, true, false) = b) ↔
    a + b = (1 + Real.sqrt 2) / 8 ∧ b ∈ Set.Icc 0 ((3 - Real.sqrt 2) / 8) := by
  simpa only [certifies_iff] using exact_record_region a b

end

end StatLean.ExperimentalDesign.SevenPoint
