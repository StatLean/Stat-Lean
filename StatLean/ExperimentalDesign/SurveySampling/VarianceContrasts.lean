import StatLean.ExperimentalDesign.ForMathlib.PMFSupport

/-!
# Two finite variance comparisons for constrained bias

These comparisons use elementary projections under a finite probability
mass function. For the general two-distribution total variation inequality
see Derumigny and Schmidt-Hieber (arXiv:2006.00278v4, Lemma 2.1, equation (1)).
The common observation argument applies that comparison to residuals after
a shared signed component has been removed. The rectangle comparison uses
the probability of distinguishing the two diagonals.
-/

/-!
## A paired variance bound with a common observation

An average signed first moment forces one component of the cost.
The residual statistic still agrees at a specified observation for
the two populations in each pair. This gives a second, additive cost.
All moments refer to the actual finite experiment. The list of pairs
is auxiliary and can contain repetitions.
-/

open Finset

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

variable {Ω : Type*} [Fintype Ω] {D : PMF Ω} {s : Ω} {w p B d : ℝ}

/-- A common record with mass less than one forces variance whenever
the report there differs from its design mean. -/
theorem variance_at_record (hw : (D s).toReal = w) (hw1 : w < 1) (f : Ω → ℝ) :
    w / (1 - w) * (f s - pmfExpect D f) ^ 2 ≤ pmfVar D f := by
  let c := (pmfExpect D f - w * f s) / (1 - w)
  have hs : w * (f s - c) ^ 2 ≤ pmfExpect D (fun u => (f u - c) ^ 2) := by
    have hh (u : Ω) (_ : u ∈ univ) : 0 ≤ (D u).toReal * (f u - c) ^ 2 :=
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hx := single_le_sum hh (mem_univ s)
    rwa [hw] at hx
  have he (u) : (f u - c) ^ 2 = f u ^ 2 - 2 * c * f u + c ^ 2 := by ring
  simp only [he, pmfExpect_add, pmfExpect_sub, pmfExpect_const, pmfExpect_smul] at hs
  rw [pmfVar_eq_expect_sq_sub_sq]
  calc
    _ = w * (f s ^ 2 - 2 * c * f s + c ^ 2) - (pmfExpect D f - c) ^ 2 := by
      have ht := sub_pos.mpr hw1
      dsimp only [c]
      field_simp
      ring
    _ ≤ _ := by linarith only [hs]

/-- The signed moment of a statistic in a specified direction. -/
def signedMoment (D : PMF Ω) (H f : Ω → ℝ) : ℝ :=
  pmfExpect D (fun u => H u * f u)

/-- At the common observation the direction vanishes. It has
a zero mean and known second moment over the whole experiment. -/
structure RecordBound (D : PMF Ω) (s : Ω) (p B : ℝ) (f H : Ω → ℝ) : Prop where
  /-- The signed direction vanishes on the common record. -/
  record : H s = 0
  /-- Subtracting a multiple leaves the mean unchanged. -/
  centered : pmfExpect D H = 0
  /-- Cost per unit squared coefficient. -/
  power : pmfExpect D (fun u => H u ^ 2) = p
  /-- Bound on the variance of the original statistic. -/
  bound : pmfVar D f ≤ B

private lemma residual_at_record (hw : (D s).toReal = w) (hw1 : w < 1)
    {f H : Ω → ℝ} (hf : RecordBound D s p B f H) (t : ℝ) :
    w / (1 - w) * (f s - pmfExpect D f) ^ 2 + 2 * t * signedMoment D H f ≤
      B + t ^ 2 * p := by
  have h := variance_at_record hw hw1 (fun u => f u - t * H u)
  have he (u) : (f u - t * H u) ^ 2 =
      f u ^ 2 - 2 * t * (H u * f u) + t ^ 2 * H u ^ 2 := by ring
  rw [pmfVar_eq_expect_sq_sub_sq] at h
  simp only [he, pmfExpect_add, pmfExpect_sub, pmfExpect_smul,
    hf.record, hf.centered, hf.power, mul_zero, sub_zero] at h
  have hb := hf.bound
  rw [pmfVar_eq_expect_sq_sub_sq] at hb
  unfold signedMoment
  linarith only [h, hb]

private lemma paired_record (hw : (D s).toReal = w) (hw1 : w < 1)
    {f g H K : Ω → ℝ} (hf : RecordBound D s p B f H) (hg : RecordBound D s p B g K)
    (hs : f s = g s) {q : ℝ} (hq : q ≤ (pmfExpect D f - pmfExpect D g) ^ 2) (t : ℝ) :
    w / (1 - w) * q + 4 * t * (signedMoment D H f + signedMoment D K g) ≤
      4 * (B + t ^ 2 * p) := by
  have h₁ := residual_at_record hw hw1 hf t
  have h₂ := residual_at_record hw hw1 hg t
  rw [hs] at h₁
  have hq' : q ≤ 2 * (g s - pmfExpect D f) ^ 2 + 2 * (g s - pmfExpect D g) ^ 2 := by
    linarith only [hq, sq_nonneg (2 * g s - pmfExpect D f - pmfExpect D g)]
  have hw0 : 0 ≤ w := hw ▸ ENNReal.toReal_nonneg
  have hh := mul_le_mul_of_nonneg_left hq' (div_nonneg hw0 (sub_nonneg.mpr hw1.le))
  linarith only [hh, h₁, h₂]

variable {A : Type*}

private lemma sum_two_terms (l : List A) (q r : A → ℝ) (j k v : ℝ)
    (h : ∀ i ∈ l, j * q i + k * r i ≤ v) :
    j * (l.map q).sum + k * (l.map r).sum ≤ l.length * v := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ha := h x (List.mem_cons_self ..)
    have hb := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ha, hb]

/-- An aggregate signed moment of at least d per population forces a
cost of d²/p. At a common record with mass w each pair of separated
means adds a further cost, even for nonlinear reports. The inequality
does not require the signed moment bound separately for each pair. -/
theorem paired_variance (hw : (D s).toReal = w) (hw1 : w < 1)
    (hp : 0 < p) (hd : 0 ≤ d) (l : List A) (f g H K : A → Ω → ℝ) (q : A → ℝ)
    (hf : ∀ i ∈ l, RecordBound D s p B (f i) (H i))
    (hg : ∀ i ∈ l, RecordBound D s p B (g i) (K i))
    (hs : ∀ i ∈ l, f i s = g i s)
    (hq : ∀ i ∈ l, q i ≤ (pmfExpect D (f i) - pmfExpect D (g i)) ^ 2)
    (hc : 2 * l.length * d ≤
      (l.map (fun i => signedMoment D (H i) (f i) + signedMoment D (K i) (g i))).sum) :
    l.length * (d ^ 2 / p) + w / (1 - w) * (l.map q).sum / 4 ≤ l.length * B := by
  let r (i : A) := signedMoment D (H i) (f i) + signedMoment D (K i) (g i)
  have hr := sum_two_terms l q r (w / (1 - w)) (4 * (d / p)) (4 * (B + (d / p) ^ 2 * p))
    (fun i hi => paired_record hw hw1 (hf i hi) (hg i hi) (hs i hi) (hq i hi) _)
  have hx : (d / p) ^ 2 * p = d ^ 2 / p := by field_simp
  have hy : 4 * (d / p) * (2 * l.length * d) = 8 * l.length * (d ^ 2 / p) := by
    field_simp
    ring
  rw [hx] at hr
  have ht : 4 * (d / p) * (2 * l.length * d) ≤ 4 * (d / p) * (l.map r).sum :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  rw [hy] at ht
  linarith only [hr, ht]

end

end StatLean.ExperimentalDesign.ObservationWidth

/-!
## An interaction observable only on a restricted event

For four possible populations use the contrast between the two diagonals.
If the two sums of reports agree off an event, only that event can carry
the contrast. The argument allows an arbitrary target and a common interval
for the biases of the four reports.
-/

namespace StatLean.ExperimentalDesign.ObservationWidth

noncomputable section

variable {Ω : Type*} [Fintype Ω] {D : PMF Ω} {r B d : ℝ}

/-- An event of positive probability r carrying a whole statistic forces
a variance penalty if the statistic has a nonzero mean. -/
theorem variance_from_event (J f : Ω → ℝ)
    (hj : ∀ s, J s = 0 ∨ J s = 1) (hJ : pmfExpect D J = r) (hr : 0 < r)
    (hf : ∀ s ∈ D.support, J s = 0 → f s = 0) :
    (1 - r) * pmfExpect D f ^ 2 ≤ r * pmfVar D f := by
  let m := pmfExpect D f
  have hc : pmfExpect D (fun s => J s * f s) = m := by
    refine pmfExpect_congr_on_support D (fun s hs => ?_)
    rcases hj s with he | he
    · rw [he, hf s hs he, mul_zero]
    rw [he, one_mul]
  have he (s) : (r * f s - m * J s) ^ 2 =
      r ^ 2 * f s ^ 2 - 2 * r * m * (J s * f s) + m ^ 2 * J s := by
    rcases hj s with h | h <;> rw [h] <;> ring
  have hs := pmfExpect_nonneg D (fun s => sq_nonneg (r * f s - m * J s))
  simp only [he, pmfExpect_add, pmfExpect_sub, pmfExpect_smul, hJ, hc] at hs
  rw [pmfVar_eq_expect_sq_sub_sq]
  apply le_of_mul_le_mul_left _ hr
  dsimp only [m] at hs
  linarith only [hs]

private lemma contrast_square (a b c e : ℝ) :
    (1 / 4 * (a + b - c - e)) ^ 2 ≤ 1 / 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
  linarith only [sq_nonneg (a - b), sq_nonneg (c - e), sq_nonneg (a + b + c + e)]

private lemma diagonal_cost (f g h k : Ω → ℝ)
    (hf : pmfVar D f ≤ B) (hg : pmfVar D g ≤ B)
    (hh : pmfVar D h ≤ B) (hk : pmfVar D k ≤ B) :
    pmfVar D (fun s => 1 / 4 * (f s + g s - h s - k s)) ≤ B := by
  let a (q : Ω → ℝ) (s : Ω) := q s - pmfExpect D q
  let u (s : Ω) := 1 / 4 * (f s + g s - h s - k s)
  have he (s) : u s - pmfExpect D u = 1 / 4 * (a f s + a g s - a h s - a k s) := by
    simp only [u, a, pmfExpect_smul, pmfExpect_sub, pmfExpect_add]
    ring
  change pmfExpect D (fun s => (u s - pmfExpect D u) ^ 2) ≤ B
  simp only [he]
  apply (pmfExpect_mono D
    (fun s => contrast_square (a f s) (a g s) (a h s) (a k s))).trans
  simp only [pmfExpect_smul, pmfExpect_add]
  change 1 / 4 * (pmfVar D f + pmfVar D g + pmfVar D h + pmfVar D k) ≤ B
  linarith only [hf, hg, hh, hk]

/-- Four populations can certify a lower bound for the worst variance.
Only observations where the two diagonals can be distinguished count
toward r. The four expectations need not equal their targets. -/
theorem rectangle_variance (J f g h k : Ω → ℝ) {a b F G H K : ℝ}
    (hj : ∀ s, J s = 0 ∨ J s = 1) (hJ : pmfExpect D J = r) (hr : 0 < r)
    (hs : ∀ s ∈ D.support, J s = 0 → f s + g s = h s + k s)
    (hf : pmfExpect D f - F ∈ Set.Icc a b) (hg : pmfExpect D g - G ∈ Set.Icc a b)
    (hh : pmfExpect D h - H ∈ Set.Icc a b) (hk : pmfExpect D k - K ∈ Set.Icc a b)
    (vf : pmfVar D f ≤ B) (vg : pmfVar D g ≤ B) (vh : pmfVar D h ≤ B) (vk : pmfVar D k ≤ B)
    (hd : 0 ≤ d) (hl : d ≤ (F + G - H - K) / 4 - (b - a) / 2) :
    (1 - r) * d ^ 2 ≤ r * B := by
  let q (s : Ω) := 1 / 4 * (f s + g s - h s - k s)
  have hc : d ≤ pmfExpect D q := by
    simp only [q, pmfExpect_smul, pmfExpect_sub, pmfExpect_add]
    linarith only [hf.1, hg.1, hh.2, hk.2, hl]
  have hu : r ≤ 1 := by
    rw [← hJ, ← pmfExpect_const D 1]
    exact pmfExpect_mono D (fun s => (hj s).elim (fun h => h.le.trans zero_le_one) Eq.le)
  have hv := variance_from_event J q hj hJ hr (by
    intro s h₁ h₂
    dsimp only [q]
    rw [hs s h₁ h₂]
    ring)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hc 2) (sub_nonneg.mpr hu)).trans
    (hv.trans (mul_le_mul_of_nonneg_left (diagonal_cost f g h k vf vg vh vk) hr.le))

end

end StatLean.ExperimentalDesign.ObservationWidth
