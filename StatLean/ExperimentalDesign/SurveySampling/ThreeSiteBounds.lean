import StatLean.ExperimentalDesign.SurveySampling.SiteLoads

/-!
# Integer visit bounds and equality conditions at three sites

For a sample size divisible by six, support inequalities give lower bounds on
expected visits. These use integer loads and identify candidate equality sets.
The final part specializes the moment and support conditions to capacities
differing by one individual.

The general discrete moment approach is in G. Mádi-Nagy and A. Prékopa,
Mathematics of Operations Research (2004), equations (1.1)–(1.3).
The supporting polynomials and contact conditions below are our derivations.
-/

/-!
## Six supporting inequalities for a three-site survey of size 6t

Each inequality selects a distinguished site and a direction. At equality
an imbalanced two-site load can only differ by one from the balanced split.
The direction determines whether the distinguished site gains or loses one.
All inequalities are pointwise on integer loads, with no distributional
or exchangeability hypothesis.
-/

namespace StatLean.ExperimentalDesign.SixVisits

noncomputable section

/-- The two orientations of a supporting inequality. -/
def Direction (a : ℝ) : Prop := a = 1 ∨ a = -1

/-- Count visited sites, charging one per distinct location. -/
def visits (x y z : ℕ) : ℝ :=
  (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) + (if z = 0 then 0 else 1)

/-- A quadratic vanishing at zero and at the balanced two-site load. -/
def contrast (t x : ℕ) : ℝ := (x : ℝ) * (x - 3 * (t : ℝ))

/-- The slack of the chosen supporting plane at one realized load.
Here u is the contrast at the distinguished site and C their sum. -/
def gap (t : ℕ) (a k u C : ℝ) : ℝ :=
  (9 * (t : ℝ) + a) * (C + 6 * (t : ℝ) ^ 2 * (k - 2)) - 2 * a * (3 * u - C)

/-- Contact set on the support of a fixed-size law. In the two-visit case
the distinguished site, if present, may also take the shifted load. -/
def Tight (t : ℕ) (a : ℝ) (x y z : ℕ) : Prop :=
  (visits x y z = 3 ∧ x = 2 * t ∧ y = 2 * t ∧ z = 2 * t) ∨
    (visits x y z = 2 ∧
      ((x = 0 ∧ y = z) ∨ x = 3 * t ∨ (x : ℝ) = 3 * (t : ℝ) + a))

private lemma coeff {t : ℕ} {a : ℝ} (ht : 1 ≤ t) (ha : Direction a) :
    0 < (t : ℝ) ∧ 0 < 9 * (t : ℝ) + 3 * a ∧ 0 ≤ 3 * (t : ℝ) - 3 * a ∧
    0 < 9 * (t : ℝ) + 4 * a ∧ 0 < 9 * (t : ℝ) - 5 * a := by
  have h : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rcases ha with rfl | rfl <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma ladder (x k : ℕ) (a : ℝ) (ha : Direction a) :
    0 ≤ ((x : ℝ) - k) * (x - (k : ℝ) - a) := by
  rcases ha with rfl | rfl
  · by_cases h : x ≤ k
    · have h' : (x : ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (k : ℝ) + 1 ≤ x := by exact_mod_cast (show k + 1 ≤ x by omega)
      exact mul_nonneg (by linarith) (by linarith)
  · by_cases h : k ≤ x
    · have h' : (k : ℝ) ≤ x := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have h' : (x : ℝ) + 1 ≤ k := by exact_mod_cast (show x + 1 ≤ k by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private lemma three_identity (t x y z : ℕ) (a : ℝ) (hm : x + y + z = 6 * t) :
    let u := (x : ℝ) - 2 * t
    let v := (y : ℝ) - 2 * t
    let w := (z : ℝ) - 2 * t
    gap t a 3 (contrast t x) (contrast t x + contrast t y + contrast t z) =
      (9 * (t : ℝ) + 3 * a) * (v ^ 2 + w ^ 2) +
      ((3 * (t : ℝ) - 3 * a) * u ^ 2 + 6 * (t : ℝ) * (u * (u - a))) := by
  have hs : (x : ℝ) + y + z = 6 * (t : ℝ) := by exact_mod_cast hm
  dsimp only [gap, contrast]
  linear_combination ((9 * (t : ℝ) + 3 * a) * t) * hs

private lemma three_tight {t x y z : ℕ} {a : ℝ} (ht : 1 ≤ t) (ha : Direction a)
    (hm : x + y + z = 6 * t) (hk : visits x y z = 3) :
    let G := gap t a (visits x y z) (contrast t x) (contrast t x + contrast t y + contrast t z)
    0 ≤ G ∧ (G = 0 ↔ Tight t a x y z) := by
  let u := (x : ℝ) - 2 * t
  let v := (y : ℝ) - 2 * t
  let w := (z : ℝ) - 2 * t
  obtain ⟨h, hp, hn, _, _⟩ := coeff ht ha
  have hl : 0 ≤ u * (u - a) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, u] using ladder x (2 * t) a ha
  have hvw := add_nonneg (sq_nonneg v) (sq_nonneg w)
  have h1 := mul_nonneg hp.le hvw
  have h2 := add_nonneg (mul_nonneg hn (sq_nonneg u))
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) h.le) hl)
  dsimp only
  rw [hk, three_identity t x y z a hm]
  refine ⟨add_nonneg h1 h2, ?_, ?_⟩
  · intro he
    have h0 : (9 * (t : ℝ) + 3 * a) * (v ^ 2 + w ^ 2) = 0 :=
      le_antisymm (by linarith only [he, h2]) h1
    have hh := (mul_eq_zero.mp h0).resolve_left hp.ne'
    have hy : v = 0 := sq_eq_zero_iff.mp (by linarith only [hh, sq_nonneg w, sq_nonneg v])
    have hz : w = 0 := sq_eq_zero_iff.mp (by linarith only [hh, sq_nonneg w, sq_nonneg v])
    have hy' : y = 2 * t := by exact_mod_cast sub_eq_zero.mp hy
    have hz' : z = 2 * t := by exact_mod_cast sub_eq_zero.mp hz
    exact Or.inl ⟨hk, by omega, hy', hz'⟩
  · rintro (⟨_, rfl, rfl, rfl⟩ | ⟨hk', _⟩)
    · push_cast
      ring
    · linarith only [hk, hk']

private lemma absent_tight {t y z : ℕ} {a : ℝ} (ht : 1 ≤ t) (ha : Direction a)
    (hm : y + z = 6 * t) (hk : visits 0 y z = 2) :
    let G := gap t a (visits 0 y z) (contrast t 0) (contrast t 0 + contrast t y + contrast t z)
    0 ≤ G ∧ (G = 0 ↔ Tight t a 0 y z) := by
  obtain ⟨_, hp, _, _, _⟩ := coeff ht ha
  have hs : (y : ℝ) + z = 6 * (t : ℝ) := by exact_mod_cast hm
  have hd : 0 < 2 * (9 * (t : ℝ) + 3 * a) := by positivity
  have hg : gap t a 2 (contrast t 0) (contrast t 0 + contrast t y + contrast t z) =
      2 * (9 * (t : ℝ) + 3 * a) * ((y : ℝ) - 3 * t) ^ 2 := by
    unfold gap contrast
    rw [Nat.cast_zero, show (z : ℝ) = 6 * t - y by linarith only [hs]]
    ring
  dsimp only
  rw [hk, hg]
  refine ⟨mul_nonneg hd.le (sq_nonneg _), ?_, ?_⟩
  · intro he
    have h := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hd.ne'))
    have hy : y = 3 * t := by exact_mod_cast h
    exact Or.inr ⟨hk, Or.inl ⟨rfl, by omega⟩⟩
  · rintro (⟨hk', _⟩ | ⟨_, (⟨_, h⟩ | h | h)⟩)
    · linarith only [hk, hk']
    · have hy : (y : ℝ) = 3 * (t : ℝ) := by exact_mod_cast (show y = 3 * t by omega)
      rw [hy, sub_self]
      ring
    · omega
    · have hh : (1 : ℝ) ≤ t := by exact_mod_cast ht
      rw [Nat.cast_zero] at h
      rcases ha with rfl | rfl <;> linarith

private lemma present_tight {t x y z : ℕ} {a : ℝ} (ht : 1 ≤ t) (ha : Direction a)
    (hm : x + y + z = 6 * t) (hk : visits x y z = 2)
    (hx : x ≠ 0) (he : y = 0 ∨ z = 0) :
    let G := gap t a (visits x y z) (contrast t x) (contrast t x + contrast t y + contrast t z)
    0 ≤ G ∧ (G = 0 ↔ Tight t a x y z) := by
  let j := (x : ℝ) - 3 * (t : ℝ)
  have h := (coeff ht ha).1
  have hd : 0 < 18 * (t : ℝ) := by positivity
  have hl : 0 ≤ j * (j - a) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, j] using ladder x (3 * t) a ha
  have hs : (x : ℝ) + y + z = 6 * (t : ℝ) := by exact_mod_cast hm
  have hg : gap t a 2 (contrast t x) (contrast t x + contrast t y + contrast t z) =
      18 * (t : ℝ) * (j * (j - a)) := by
    unfold gap contrast j
    rcases he with rfl | rfl
    · rw [Nat.cast_zero] at hs ⊢
      rw [show (z : ℝ) = 6 * t - x by linarith only [hs]]
      ring
    · rw [Nat.cast_zero] at hs ⊢
      rw [show (y : ℝ) = 6 * t - x by linarith only [hs]]
      ring
  dsimp only
  rw [hk, hg]
  refine ⟨mul_nonneg hd.le hl, ?_, ?_⟩
  · intro h₀
    have h₁ := (mul_eq_zero.mp h₀).resolve_left hd.ne'
    refine Or.inr ⟨hk, Or.inr ?_⟩
    rcases mul_eq_zero.mp h₁ with he | he
    · have hx' : (x : ℝ) = 3 * (t : ℝ) := sub_eq_zero.mp he
      exact Or.inl (by exact_mod_cast hx')
    · exact Or.inr (by unfold j at he; linarith only [he])
  · rintro (⟨hk', _⟩ | ⟨_, (⟨hx', _⟩ | hx' | hx')⟩)
    · linarith only [hk, hk']
    · exact (hx hx').elim
    · have hj : j = 0 := by simp only [j, hx', Nat.cast_mul, Nat.cast_ofNat, sub_self]
      rw [hj, zero_mul, mul_zero]
    · have hj : j = a := by unfold j; linarith only [hx']
      rw [hj, sub_self, mul_zero, mul_zero]

private lemma single_pos {t : ℕ} {a : ℝ} (ht : 1 ≤ t) (ha : Direction a) :
    0 < gap t a 1 (contrast t (6 * t)) (contrast t (6 * t)) ∧
      0 < gap t a 1 0 (contrast t (6 * t)) := by
  obtain ⟨h, _, _, h₁, h₂⟩ := coeff ht ha
  have hp : 0 < 12 * (t : ℝ) ^ 2 := by positivity
  unfold gap contrast
  push_cast
  constructor
  · exact (mul_pos hp h₂).trans_eq (by ring)
  · exact (mul_pos hp h₁).trans_eq (by ring)

private lemma single_tight {t x y z : ℕ} {a : ℝ} (ht : 1 ≤ t) (ha : Direction a)
    (hk : visits x y z = 1)
    (he : (x = 6 * t ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 6 * t ∧ z = 0) ∨
      (x = 0 ∧ y = 0 ∧ z = 6 * t)) :
    let G := gap t a (visits x y z) (contrast t x) (contrast t x + contrast t y + contrast t z)
    0 ≤ G ∧ (G = 0 ↔ Tight t a x y z) := by
  have h₀ : contrast t 0 = 0 := by simp [contrast]
  obtain ⟨h, h'⟩ := single_pos ht ha
  have hp : 0 < gap t a (visits x y z) (contrast t x)
      (contrast t x + contrast t y + contrast t z) := by
    rw [hk]
    rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa only [h₀, add_zero] using h
    · simpa only [h₀, add_zero, zero_add] using h'
    · simpa only [h₀, zero_add] using h'
  refine ⟨hp.le, fun heq => (hp.ne' heq).elim, ?_⟩
  rintro (⟨hk', _⟩ | ⟨hk', _⟩) <;> linarith only [hk, hk']

/-- Integer strengthening of the visits versus load-square bound at sample
size `6 * t`. Each choice of the first coordinate and of sign gives a bound.
The equality criterion retains the direction of a one-person displacement. -/
lemma gap_nonneg_and_eq_iff {t x y z : ℕ} {a : ℝ} (ht : 1 ≤ t) (ha : Direction a)
    (hm : x + y + z = 6 * t) :
    let G := gap t a (visits x y z) (contrast t x) (contrast t x + contrast t y + contrast t z)
    0 ≤ G ∧ (G = 0 ↔ Tight t a x y z) := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · have hz : z ≠ 0 := by omega
      exact single_tight ht ha (by norm_num [visits, hy, hz]) (Or.inr (Or.inr ⟨rfl, hy, by omega⟩))
    by_cases hz : z = 0
    · exact single_tight ht ha (by norm_num [visits, hy, hz]) (Or.inr (Or.inl ⟨rfl, by omega, hz⟩))
    exact absent_tight ht ha (by omega) (by norm_num [visits, hy, hz])
  by_cases hy : y = 0
  · by_cases hz : z = 0
    · exact single_tight ht ha (by norm_num [visits, hx, hy, hz]) (Or.inl ⟨by omega, hy, hz⟩)
    exact present_tight ht ha hm (by norm_num [visits, hx, hy, hz]) hx (Or.inl hy)
  by_cases hz : z = 0
  · exact present_tight ht ha hm (by norm_num [visits, hx, hy, hz]) hx (Or.inr hz)
  exact three_tight ht ha hm (by norm_num [visits, hx, hy, hz])

/-! ## Discrete separation away from equality -/

variable {t x y z : ℕ} {a : ℝ}

private lemma nz_square (k x : ℕ) (hne : x ≠ k) : 1 ≤ ((x : ℝ) - k) ^ 2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hl : (x : ℝ) + 1 ≤ k := by exact_mod_cast (show x + 1 ≤ k by omega)
    nlinarith [sq_nonneg ((x : ℝ) - k + 1)]
  · have hl : (k : ℝ) + 1 ≤ x := by exact_mod_cast (show k + 1 ≤ x by omega)
    nlinarith [sq_nonneg ((x : ℝ) - k - 1)]

private lemma nz_integer {v : ℝ} (h : 0 < v) (hi : ∃ n : ℤ, v = n) : 1 ≤ v := by
  obtain ⟨n, rfl⟩ := hi
  have hn : 0 < n := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ n by omega)

private lemma two_gap (ht : 1 ≤ t) (ha : Direction a)
    (hm : x + y + z = 6 * t) (hk : visits x y z = 2)
    (hno : ¬ Tight t a x y z) :
    12 * (t : ℝ) ≤ gap t a (visits x y z) (contrast t x)
      (contrast t x + contrast t y + contrast t z) := by
  let C := contrast t x + contrast t y + contrast t z
  have h : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨hu, he⟩ := gap_nonneg_and_eq_iff ht ha hm
  have hp := lt_of_le_of_ne hu (Ne.symm (mt he.mp hno))
  have hs : (x : ℝ) + y + z = 6 * (t : ℝ) := by exact_mod_cast hm
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 3 * t := fun e => hno (Or.inr ⟨hk, Or.inl ⟨rfl, by omega⟩⟩)
    have hs' : (z : ℝ) = 6 * t - y := by
      rw [Nat.cast_zero] at hs
      linarith only [hs]
    have hs₁ : (1 : ℝ) ≤ (y - 3 * (t : ℝ)) ^ 2 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using nz_square _ _ hy
    have hl : 12 * (t : ℝ) ≤ 2 * (9 * t + 3 * a) := by
      rcases ha with rfl | rfl <;> linarith only [h]
    rw [hk]
    calc
      _ ≤ 2 * (9 * (t : ℝ) + 3 * a) := hl
      _ ≤ 2 * (9 * (t : ℝ) + 3 * a) * (y - 3 * (t : ℝ)) ^ 2 :=
        le_mul_of_one_le_right (by linarith only [hl, h]) hs₁
      _ = _ := by unfold gap contrast; rw [Nat.cast_zero, hs']; ring
  have he₀ : y = 0 ∨ z = 0 := by
    by_contra! h
    norm_num [visits, hx, h.1, h.2] at hk
  let j := (x : ℝ) - 3 * (t : ℝ)
  have hg : gap t a (visits x y z) (contrast t x) C = 18 * (t : ℝ) * (j * (j - a)) := by
    rw [hk]
    unfold gap C contrast j
    rcases he₀ with rfl | rfl
    · rw [Nat.cast_zero] at hs ⊢
      rw [show (z : ℝ) = 6 * t - x by linarith only [hs]]
      ring
    · rw [Nat.cast_zero] at hs ⊢
      rw [show (y : ℝ) = 6 * t - x by linarith only [hs]]
      ring
  have ht' : 0 < 18 * (t : ℝ) := by linarith only [h]
  change 0 < gap t a (visits x y z) (contrast t x) C at hp
  rw [hg, mul_pos_iff_of_pos_left ht'] at hp
  have hj := nz_integer hp (by
    rcases ha with rfl | rfl
    · refine ⟨((x : ℤ) - 3 * t) * (x - 3 * (t : ℤ) - 1), ?_⟩
      simp [j]
    · refine ⟨((x : ℤ) - 3 * t) * (x - 3 * (t : ℤ) - -1), ?_⟩
      simp [j])
  exact (show 12 * (t : ℝ) ≤ 18 * t by linarith only [h]).trans
    ((le_mul_of_one_le_right ht'.le hj).trans_eq hg.symm)

private lemma three_gap (ht : 1 ≤ t) (ha : Direction a) (hm : x + y + z = 6 * t)
    (hk : visits x y z = 3) (hno : ¬ Tight t a x y z) :
    12 * (t : ℝ) ≤ gap t a (visits x y z) (contrast t x)
      (contrast t x + contrast t y + contrast t z) := by
  obtain ⟨h, hp, hn, _, _⟩ := coeff ht ha
  let u := (x : ℝ) - 2 * t
  let v := (y : ℝ) - 2 * t
  let w := (z : ℝ) - 2 * t
  have hl : 0 ≤ u * (u - a) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, u] using ladder x (2 * t) a ha
  have hz : 0 ≤ 6 * (t : ℝ) * (u * (u - a)) :=
    mul_nonneg (by positivity) hl
  have hsq (i : ℕ) (hi : i ≠ 2 * t) :
      (1 : ℝ) ≤ (i - 2 * (t : ℝ)) ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using nz_square _ _ hi
  have hno' : ¬(x = 2 * t ∧ y = 2 * t ∧ z = 2 * t) := fun e => hno (Or.inl ⟨hk, e⟩)
  rw [hk, three_identity t x y z a hm]
  by_cases he : x = 2 * t
  · have hw : 2 ≤ v ^ 2 + w ^ 2 :=
      (show (2 : ℝ) = 1 + 1 by norm_num).le.trans
        (add_le_add (hsq y (by omega)) (hsq z (by omega)))
    have hy := mul_le_mul_of_nonneg_left hw hp.le
    have hlo : 12 * (t : ℝ) ≤ (9 * t + 3 * a) * 2 := by
      have hc : (1 : ℝ) ≤ t := by exact_mod_cast ht
      rcases ha with rfl | rfl <;> linarith only [hc]
    exact (hlo.trans hy).trans (le_add_of_nonneg_right
      (add_nonneg (mul_nonneg hn (sq_nonneg u)) hz))
  have hw : 1 ≤ v ^ 2 + w ^ 2 := by
    by_cases hy : y = 2 * t
    · exact (hsq z (by omega)).trans (le_add_of_nonneg_left (sq_nonneg v))
    exact (hsq y hy).trans (le_add_of_nonneg_right (sq_nonneg w))
  have hright := (le_mul_of_one_le_right hn (hsq x he)).trans (le_add_of_nonneg_right hz)
  rw [show 12 * (t : ℝ) = (9 * t + 3 * a) + (3 * t - 3 * a) by ring]
  exact add_le_add (le_mul_of_one_le_right hp.le hw) hright

private lemma one_gap (ht : 1 ≤ t) (ha : Direction a) (hm : x + y + z = 6 * t)
    (hk : visits x y z = 1) :
    12 * (t : ℝ) ≤ gap t a (visits x y z) (contrast t x)
      (contrast t x + contrast t y + contrast t z) := by
  have h : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht' : 0 < (t : ℝ) := by linarith
  have aux (b : ℝ) (hb : -5 ≤ b) :
      12 * (t : ℝ) ≤ 12 * (t : ℝ) ^ 2 * (9 * t + b) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (by linarith only [h, hb]))
    nlinarith [sq_nonneg ((t : ℝ) - 1)]
  have he : (x = 6 * t ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 6 * t ∧ z = 0) ∨
      (x = 0 ∧ y = 0 ∧ z = 6 * t) := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
      norm_num [visits, hx, hy, hz] at hk <;> omega
  have hu := aux (-5 * a) (by rcases ha with rfl | rfl <;> norm_num)
  have hv := aux (4 * a) (by rcases ha with rfl | rfl <;> norm_num)
  rw [hk]
  unfold gap contrast
  rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hu.trans_eq (by push_cast; ring)
  · exact hv.trans_eq (by push_cast; ring)
  · exact hv.trans_eq (by push_cast; ring)

/-- Every noncontact integer load has unnormalized slack at least `12 * t`.
In particular, the bound is uniform over all capacities. -/
lemma off_face_gap (ht : 1 ≤ t) (ha : Direction a) (hm : x + y + z = 6 * t)
    (hno : ¬ Tight t a x y z) :
    12 * (t : ℝ) ≤ gap t a (visits x y z) (contrast t x)
      (contrast t x + contrast t y + contrast t z) := by
  have hk : visits x y z = 1 ∨ visits x y z = 2 ∨ visits x y z = 3 := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
      norm_num [visits, hx, hy, hz]
    omega
  rcases hk with h | h | h
  · exact one_gap ht ha hm h
  · exact two_gap ht ha hm h hno
  · exact three_gap ht ha hm h hno

end

end StatLean.ExperimentalDesign.SixVisits

/-!
## Cost bounds for three labelled unequal sites

The expectation of a support inequality involves one first and one second
moment per site. No assumption of symmetry within a site is made in the
converse. Names 0, 1 and 2 can be assigned in any order.
-/

open Finset

namespace StatLean.ExperimentalDesign.SixVisits

noncomputable section

variable {Ω : Type*} [Fintype Ω] {t : ℕ} {a : ℝ}

/-- Nonnegative support costs have zero mean exactly when they vanish on the support. -/
lemma support_bound (P : PMF Ω) (f : Ω → ℝ)
    (hf : ∀ w ∈ P.support, 0 ≤ f w) :
    0 ≤ pmfExpect P f ∧ (pmfExpect P f = 0 ↔ ∀ w ∈ P.support, f w = 0) := by
  have hn (w : Ω) (_ : w ∈ univ) : 0 ≤ (P w).toReal * f w := by
    by_cases hw : P w = 0
    · simp [hw]
    exact mul_nonneg ENNReal.toReal_nonneg (hf w hw)
  refine ⟨sum_nonneg hn, ?_, ?_⟩
  · intro h w hw
    have he := (sum_eq_zero_iff_of_nonneg hn).mp h w (mem_univ _)
    have hp := ENNReal.toReal_pos ((P.mem_support_iff w).mp hw) (P.apply_ne_top w)
    exact (mul_eq_zero.mp he).resolve_left hp.ne'
  · intro h
    exact (pmfExpect_congr_on_support P (g := fun _ => 0) h).trans (pmfExpect_const P 0)

/-- Moment lower bound from one of the six supporting planes. -/
def floorAt (t : ℕ) (a u v w : ℝ) : ℝ :=
  2 + (2 * a * (3 * u - (u + v + w)) - (9 * (t : ℝ) + a) * (u + v + w)) /
    (6 * (t : ℝ) ^ 2 * (9 * t + a))

private lemma scale_pos (ht : 1 ≤ t) (ha : Direction a) :
    0 < 6 * (t : ℝ) ^ 2 * (9 * t + a) := by
  have h : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < 9 * (t : ℝ) + a := by rcases ha with rfl | rfl <;> linarith
  have ht' : 0 < (t : ℝ) := by linarith
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ht')) hp

private lemma expect_gap (P : PMF Ω) (ht : 1 ≤ t) (ha : Direction a)
    (k u v w : Ω → ℝ) :
    pmfExpect P (fun s => gap t a (k s) (u s) (u s + v s + w s)) =
    6 * (t : ℝ) ^ 2 * (9 * t + a) *
      (pmfExpect P k - floorAt t a (pmfExpect P u) (pmfExpect P v) (pmfExpect P w)) := by
  have he := (scale_pos ht ha).ne'
  simp only [gap, pmfExpect_sub, pmfExpect_add, pmfExpect_smul, pmfExpect_const]
  unfold floorAt
  conv_rhs => rw [mul_sub, mul_add _ (2 : ℝ), mul_div_cancel₀ _ he]
  ring

/-- A finite law with a fixed total has at least the stated mean cost.
Equality requires every positive-probability outcome to lie on the
corresponding face. Unused outcomes can have arbitrary assigned loads. -/
lemma mean_visits (P : PMF Ω) (ht : 1 ≤ t) (ha : Direction a) (x y z : Ω → ℕ)
    (hm : ∀ s ∈ P.support, x s + y s + z s = 6 * t) :
    let V := floorAt t a (pmfExpect P (fun s => contrast t (x s)))
      (pmfExpect P (fun s => contrast t (y s))) (pmfExpect P (fun s => contrast t (z s)))
    let K := pmfExpect P (fun s => visits (x s) (y s) (z s))
    V ≤ K ∧ (K = V ↔ ∀ s ∈ P.support, Tight t a (x s) (y s) (z s)) := by
  let g (s : Ω) := gap t a (visits (x s) (y s) (z s)) (contrast t (x s))
    (contrast t (x s) + contrast t (y s) + contrast t (z s))
  have hv (s : Ω) (hs : s ∈ P.support) := gap_nonneg_and_eq_iff ht ha (hm s hs)
  have h := support_bound P g fun s hs => (hv s hs).1
  have he := expect_gap P ht ha (fun s => visits (x s) (y s) (z s))
    (fun s => contrast t (x s)) (fun s => contrast t (y s)) (fun s => contrast t (z s))
  unfold g at h
  rw [he, mul_nonneg_iff_of_pos_left (scale_pos ht ha), sub_nonneg,
    mul_eq_zero, or_iff_right (scale_pos ht ha).ne', sub_eq_zero] at h
  exact ⟨h.1, h.2.trans (forall_congr' fun s =>
    forall_congr' fun hs => (hv s hs).2)⟩


/-- Probability assigned to integer loads outside the corresponding face. -/
def outside (P : PMF Ω) (t : ℕ) (a : ℝ) (x y z : Ω → ℕ) : ℝ :=
  open scoped Classical in
  pmfExpect P (fun s => if Tight t a (x s) (y s) (z s) then 0 else 1)

/-- Near-optimality controls how often the design violates the six
contact patterns. The bound holds even if the plane itself is unattainable. -/
lemma outside_le (P : PMF Ω) (ht : 1 ≤ t) (ha : Direction a) (x y z : Ω → ℕ)
    (hm : ∀ s ∈ P.support, x s + y s + z s = 6 * t) :
    let V := floorAt t a (pmfExpect P (fun s => contrast t (x s)))
      (pmfExpect P (fun s => contrast t (y s))) (pmfExpect P (fun s => contrast t (z s)))
    let K := pmfExpect P (fun s => visits (x s) (y s) (z s))
    outside P t a x y z ≤ (t : ℝ) * (9 * t + a) / 2 * (K - V) := by
  classical
  let k (s : Ω) := visits (x s) (y s) (z s)
  let u (s : Ω) := contrast t (x s)
  let v (s : Ω) := contrast t (y s)
  let w (s : Ω) := contrast t (z s)
  let g (s : Ω) := gap t a (k s) (u s) (u s + v s + w s)
  let f (s : Ω) : ℝ := if Tight t a (x s) (y s) (z s) then 0 else 1
  have h (s : Ω) (hs : s ∈ P.support) : 0 ≤ g s - 12 * (t : ℝ) * f s := by
    rw [sub_nonneg]
    dsimp only [f]
    split
    · rw [mul_zero]
      exact (gap_nonneg_and_eq_iff ht ha (hm s hs)).1
    · rename_i he
      rw [mul_one]
      exact off_face_gap ht ha (hm s hs) he
  have h₁ := (support_bound P (fun s => g s - 12 * (t : ℝ) * f s) h).1
  have he : pmfExpect P g = _ := expect_gap P ht ha k u v w
  rw [pmfExpect_sub, pmfExpect_smul, he, sub_nonneg] at h₁
  have hp : (0 : ℝ) < 12 * (t : ℝ) := by
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  refine (mul_le_mul_iff_right₀ hp).mp ?_
  exact h₁.trans_eq (by dsimp only [k, u, v, w]; ring)

open SiteSampling

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Required second contrast at a site, for the uniform precision constraint. -/
def target (c : U → Fin 3) (t : ℕ) (g : Fin 3) : ℝ :=
  let b : ℝ := #(frame c g)
  b * (b - 1) * secondRate U (6 * t) - (3 * (t : ℝ) - 1) * (b * firstRate U (6 * t))

omit [DecidableEq U] in
private lemma expect_contrast {c : U → Fin 3} {P : PMF Ω} {L : Ω → Fin 3 → ℕ}
    (he : Matches c (6 * t) P L) (g : Fin 3) :
    pmfExpect P (fun s => contrast t (L s g)) = target c t g := by
  have h := he.2 g g
  simp only [↓reduceIte] at h
  have hx (x : ℕ) : contrast t x =
      x * ((x : ℝ) - 1) - (3 * (t : ℝ) - 1) * x := by
    unfold contrast
    ring
  simp_rw [hx]
  rw [pmfExpect_sub, pmfExpect_smul P (3 * (t : ℝ) - 1), h, he.1]
  rfl

/-- Number of locations observed, with one charge per nonempty location. -/
def bill (c : U → Fin 3) (s : Finset U) : ℝ :=
  visits (counts c s 0) (counts c s 1) (counts c s 2)

/-- Cost and equality criterion for any fixed-size sample whose ordinary
mean is unbiased and no less precise than SRS on every real population.
The site in position zero chooses a direction of comparison. -/
theorem design_bound (c : U → Fin 3) {D : SamplingDesign U} (ht : 1 ≤ t)
    (hm : 6 * t ≤ Fintype.card U) (ha : Direction a) (hs : HasSampleSize D (6 * t))
    (hd : PreservesSRS D (6 * t) hm) :
    let V := floorAt t a (target c t 0) (target c t 1) (target c t 2)
    V ≤ pmfExpect D (bill c) ∧
      (pmfExpect D (bill c) = V ↔
        ∀ s ∈ D.support, Tight t a (counts c s 0) (counts c s 1) (counts c s 2)) := by
  have hr := matches_of_preservesSRS c hm (by omega) hs hd
  have htot (s : Finset U) (hw : s ∈ D.support) :
      counts c s 0 + counts c s 1 + counts c s 2 = 6 * t := by
    have h₀ : counts c s ∈ profiles c (6 * t) :=
      mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hs s hw⟩)
    have h₁ := ((mem_profiles_iff _ _ _).mp h₀).2
    simpa only [Fin.sum_univ_three] using h₁
  have h := mean_visits D ht ha (fun s => counts c s 0)
    (fun s => counts c s 1) (fun s => counts c s 2) htot
  dsimp only at h
  rw [expect_contrast hr 0, expect_contrast hr 1, expect_contrast hr 2] at h
  exact h

end

end StatLean.ExperimentalDesign.SixVisits

/-!
## Five moment checks for three sites

The frame has one site of size b+1 and two others of size b. We draw
6t different people. Two antisymmetric moments control the two possible
orientations at the smaller sites. Agreement on the five scalar moments
recovers every first, factorial second and cross moment. The reduction
uses the fixed total on the support, even for laws without any symmetry.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SiteSampling SixVisits

noncomputable section

/-- Capacities in order, with their total recorded for rate calculations. -/
def Sized {U : Type*} [Fintype U] (c : U → Fin 3) (b : ℕ) : Prop :=
  #(frame c 0) = b + 1 ∧ #(frame c 1) = b ∧ #(frame c 2) = b ∧
    Fintype.card U = 3 * b + 1

/-- Admissible labeled loads in the fixed-size sample. -/
def Fits (t b : ℕ) (l : Fin 3 → ℕ) : Prop :=
  l 0 ≤ b + 1 ∧ l 1 ≤ b ∧ l 2 ≤ b ∧ l 0 + l 1 + l 2 = 6 * t

/-- The excess mean count of the larger site over the equal split. -/
def excess (t b : ℕ) : ℝ := 4 * (t : ℝ) / (3 * b + 1)

/-- Displacement at the larger site. -/
def shift (t : ℕ) (l : Fin 3 → ℕ) : ℝ := (l 0 : ℝ) - 2 * t

/-- A quadratic vanishing at both the equal split and an unvisited first site. -/
def loadProduct (t : ℕ) (l : Fin 3 → ℕ) : ℝ := l 0 * shift t l

/-- Large-site contrast against the two smaller sites together. -/
def imbalance (t : ℕ) (l : Fin 3 → ℕ) : ℝ :=
  2 * contrast t (l 0) - contrast t (l 1) - contrast t (l 2)

/-- Orientation of the two small sites. -/
def skew (l : Fin 3 → ℕ) : ℝ := (l 1 : ℝ) - l 2

/-- Second contrast between the small sites. -/
def skewContrast (t : ℕ) (l : Fin 3 → ℕ) : ℝ := contrast t (l 1) - contrast t (l 2)

/-- Five observable moment equations. They do not impose exchangeability. -/
def Moments {Ω : Type*} [Fintype Ω] (t b : ℕ) (P : PMF Ω) (L : Ω → Fin 3 → ℕ) : Prop :=
  pmfExpect P (fun w => shift t (L w)) = excess t b ∧
  pmfExpect P (fun w => loadProduct t (L w)) = excess t b * ((b : ℝ) + 1) ∧
  pmfExpect P (fun w => imbalance t (L w)) = excess t b * (3 * (t : ℝ) + 1) ∧
  pmfExpect P (fun w => skew (L w)) = 0 ∧
  pmfExpect P (fun w => skewContrast t (L w)) = 0

variable {t b : ℕ} {U Ω : Type*} [Fintype U] [Fintype Ω]
  {c : U → Fin 3} {P : PMF Ω} {L : Ω → Fin 3 → ℕ}

/-- The concrete notion of a row agrees with the general site implementation. -/
lemma fits_iff (hc : Sized c b) (l : Fin 3 → ℕ) :
    Fits t b l ↔ l ∈ profiles c (6 * t) := by
  rw [mem_profiles_iff, Fin.sum_univ_three]
  constructor
  · rintro ⟨hx, hy, hz, hs⟩
    refine ⟨?_, hs⟩
    intro i
    have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl
    · simpa only [hc.1] using hx
    · simpa only [hc.2.1] using hy
    · simpa only [hc.2.2.1] using hz
  rintro ⟨h, hs⟩
  exact ⟨by simpa only [hc.1] using h 0, by simpa only [hc.2.1] using h 1,
    by simpa only [hc.2.2.1] using h 2, hs⟩

private lemma third (t x : ℕ) :
    contrast t x = x * ((x : ℝ) - 1) - (3 * (t : ℝ) - 1) * x := by
  unfold contrast
  ring

private lemma product_formula (t : ℕ) (l : Fin 3 → ℕ) :
    loadProduct t l = contrast t (l 0) + (t : ℝ) * l 0 := by
  unfold loadProduct contrast shift
  ring

private lemma eval_contrast (he : Matches c (6 * t) P L) (j : Fin 3) :
    pmfExpect P (fun w => contrast t (L w j)) = target c t j := by
  have h := he.2 j j
  simp only [↓reduceIte] at h
  simp_rw [third]
  rw [pmfExpect_sub, pmfExpect_smul P (3 * (t : ℝ) - 1), h, he.1]
  rfl

/-- Necessity of the five moment equations. -/
lemma moments_of_matches (hc : Sized c b) (hb : 0 < b) (he : Matches c (6 * t) P L) :
    Moments t b P L := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < 3 * b + 1 := by positivity
  simp only [Moments, shift, skew, skewContrast, imbalance, product_formula,
    pmfExpect_add, pmfExpect_sub, pmfExpect_smul, pmfExpect_const,
    eval_contrast he, he.1, target, firstRate, secondRate, excess, hc.1, hc.2.1,
    hc.2.2.1, hc.2.2.2, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_, by ring, by ring⟩ <;> field_simp <;> ring

private lemma mean_sum (hi : ∀ w ∈ P.support, Fits t b (L w)) :
    pmfExpect P (fun w => (L w 0 : ℝ)) + pmfExpect P (fun w => (L w 1 : ℝ)) +
      pmfExpect P (fun w => (L w 2 : ℝ)) = 6 * (t : ℝ) := by
  rw [← pmfExpect_add, ← pmfExpect_add, ← pmfExpect_const P (6 * (t : ℝ))]
  exact pmfExpect_congr_on_support P fun w hw => by exact_mod_cast (hi w hw).2.2.2

variable {Ω' : Type*} [Fintype Ω'] {Q : PMF Ω'} {M : Ω' → Fin 3 → ℕ}

private lemma same_means (hi : ∀ w ∈ P.support, Fits t b (L w))
    (hj : ∀ w ∈ Q.support, Fits t b (M w)) (hp : Moments t b P L) (hq : Moments t b Q M)
    (i : Fin 3) :
    pmfExpect P (fun w => (L w i : ℝ)) = pmfExpect Q (fun w => (M w i : ℝ)) := by
  have ha := hp.1.trans hq.1.symm
  have hd := hp.2.2.2.1.trans hq.2.2.2.1.symm
  have hs := (mean_sum hi).trans (mean_sum hj).symm
  simp only [shift, skew, pmfExpect_sub, pmfExpect_const] at ha hd
  fin_cases i <;> norm_num <;> linarith only [ha, hd, hs]

private lemma same_contrasts (hi : ∀ w ∈ P.support, Fits t b (L w))
    (hj : ∀ w ∈ Q.support, Fits t b (M w)) (hp : Moments t b P L) (hq : Moments t b Q M)
    (i : Fin 3) :
    pmfExpect P (fun w => contrast t (L w i)) = pmfExpect Q (fun w => contrast t (M w i)) := by
  have ha := hp.2.1.trans hq.2.1.symm
  have hd := hp.2.2.2.2.trans hq.2.2.2.2.symm
  have hs := hp.2.2.1.trans hq.2.2.1.symm
  simp only [product_formula, imbalance, skewContrast, pmfExpect_add, pmfExpect_sub,
    pmfExpect_smul, same_means hi hj hp hq] at ha hd hs
  fin_cases i <;> norm_num <;> linarith only [ha, hd, hs]

private lemma off_diagonal (hi : ∀ w ∈ P.support, Fits t b (L w)) (i j k : Fin 3)
    (hs : ∀ l : Fin 3 → ℕ, l i + l j + l k = l 0 + l 1 + l 2) :
    pmfExpect P (fun w => (L w i : ℝ) * L w j) =
    1 / 2 * (pmfExpect P (fun w => contrast t (L w k)) -
      pmfExpect P (fun w => contrast t (L w i)) -
      pmfExpect P (fun w => contrast t (L w j))) +
    3 * t * (pmfExpect P (fun w => (L w i : ℝ)) + pmfExpect P (fun w => (L w j : ℝ))) -
    9 * (t : ℝ) ^ 2 := by
  have aux (w : Ω) (hw : w ∈ P.support) :
      (L w i : ℝ) * L w j =
      1 / 2 * (contrast t (L w k) - contrast t (L w i) - contrast t (L w j)) +
      3 * t * ((L w i : ℝ) + L w j) - 9 * (t : ℝ) ^ 2 := by
    have e : (L w i : ℝ) + L w j + L w k = 6 * (t : ℝ) := by
      exact_mod_cast (hs (L w)).trans (hi w hw).2.2.2
    unfold contrast
    rw [show (L w k : ℝ) = 6 * (t : ℝ) - L w i - L w j by linarith only [e]]
    ring
  have h := pmfExpect_congr_on_support P aux
  simpa only [pmfExpect_sub, pmfExpect_add, pmfExpect_smul, pmfExpect_const] using h

private lemma same_pairs (hi : ∀ w ∈ P.support, Fits t b (L w))
    (hj : ∀ w ∈ Q.support, Fits t b (M w)) (hp : Moments t b P L) (hq : Moments t b Q M)
    (i j : Fin 3) :
    pmfExpect P (fun w => (L w i : ℝ) * ((L w j : ℝ) - if i = j then 1 else 0)) =
    pmfExpect Q (fun w => (M w i : ℝ) * ((M w j : ℝ) - if i = j then 1 else 0)) := by
  by_cases h : i = j
  · subst j
    have ha := same_contrasts hi hj hp hq i
    simp only [third, pmfExpect_sub, pmfExpect_smul, same_means hi hj hp hq] at ha
    simp only [↓reduceIte]
    linarith only [ha]
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ l : Fin 3 → ℕ, l i + l j + l k = l 0 + l 1 + l 2 := by
    have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;> first
      | exact (h rfl).elim
      | exact ⟨0, fun _ => by ring1⟩
      | exact ⟨1, fun _ => by ring1⟩
      | exact ⟨2, fun _ => by ring1⟩
  simp only [ite_eq_right h, sub_zero, off_diagonal hi i j k hk, off_diagonal hj i j k hk,
    same_means hi hj hp hq, same_contrasts hi hj hp hq]

/-- A sample of this size on this frame always has feasible counts. -/
lemma counts_fit (hc : Sized c b) {s : Finset U} (hs : s.card = 6 * t) :
    Fits t b (counts c s) :=
  (fits_iff hc _).mpr (mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hs⟩))


/-- The simple random design provides a comparison law on real units. -/
lemma srs_preserves [DecidableEq U] (hm : 6 * t ≤ Fintype.card U) (ht : 1 ≤ t) :
    PreservesSRS (simpleRandomSampling (6 * t) hm) (6 * t) hm :=
  fun y => ⟨srs_sampleMean_unbiased _ hm (by omega) y, le_rfl⟩

/-- Necessity and sufficiency. The law can use arbitrary auxiliary randomness. -/
lemma matches_iff_moments (hc : Sized c b) (hb : 0 < b) (ht : 1 ≤ t)
    (hm : 6 * t ≤ Fintype.card U) (hi : ∀ w ∈ P.support, Fits t b (L w)) :
    Matches c (6 * t) P L ↔ Moments t b P L := by
  classical
  refine ⟨moments_of_matches hc hb, fun h => ?_⟩
  have hs : HasSampleSize (simpleRandomSampling (6 * t) hm) (6 * t) :=
    fun _ hw => mem_support_simpleRandomSampling.mp hw
  have hj := fun s hw => counts_fit hc (hs s hw)
  have hd := matches_of_preservesSRS c hm (by omega) hs (srs_preserves hm ht)
  have he := moments_of_matches hc hb hd
  exact ⟨fun i => (same_means hi hj h he i).trans (hd.1 i),
    fun i j => (same_pairs hi hj h he i j).trans (hd.2 i j)⟩

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## Integer dual certificates for three nearly equal sites

The two-site polynomial has one integral root and a second real root.
A capacity can exclude its entire negative interval. For three occupied
sites the same polynomial splits into three nonnegative one-dimensional
terms. This gives the equality cases without a continuous relaxation.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SiteSampling SixVisits

noncomputable section

/-- A second integral root exists only when the first row is an edge row. -/
def Edge (t : ℕ) (i : Option ℕ) (x : ℕ) : Prop :=
  ∃ a, i = some a ∧ x = 3 * t + a

/-- A full split or a one-person transfer from either of the smaller sites. -/
def Interior (t : ℕ) (i : Option ℕ) (x y z : ℕ) : Prop :=
  (x = 2 * t ∧ y = 2 * t ∧ z = 2 * t) ∨
    (i = none ∧ x = 2 * t + 1 ∧
      ((y + 1 = 2 * t ∧ z = 2 * t) ∨ (z + 1 = 2 * t ∧ y = 2 * t)))

/-- All points of contact with the candidate cost bound. -/
def Contact (t : ℕ) (i : Option ℕ) (j x y z : ℕ) : Prop :=
  (visits x y z = 3 ∧ Interior t i x y z) ∨
    (visits x y z = 2 ∧ ((x = 0 ∧ y = z) ∨ x = 3 * t + j ∨ Edge t i x))

/-- Scale on the visit count. -/
def slope (t k l w : ℝ) : ℝ := k + l - 2 * t - 5 * t * w / 2

/-- Linear coefficient in the three-site decomposition. -/
def drift (t k l w : ℝ) : ℝ := 4 * t - k - l + 2 * t * w

/-- A dual certificate can be checked using two roots and the capacity of
the first site. The parameter i is absent when an interior transfer is used. -/
structure Plane (t b : ℕ) (i : Option ℕ) (j : ℕ) where
  /-- The second root of the supporting polynomial on a two-site edge. -/
  l : ℝ
  /-- Weight assigned to the contribution of the smaller sites. -/
  w : ℝ
  /-- The polynomial agrees at the balanced omission. -/
  balance : (3 * (t : ℝ) + j) * l = 9 * (t : ℝ) ^ 2 * w
  /-- The weight is positive and smaller than two. -/
  weight : 0 < w ∧ w < 2
  /-- The coefficient of the visit count is strictly positive. -/
  increasing : 0 < slope t (3 * (t : ℝ) + j) l w
  /-- The linear drift lies in the interval from minus one up to one. -/
  range : -1 ≤ drift t (3 * (t : ℝ) + j) l w ∧ drift t (3 * (t : ℝ) + j) l w < 1
  /-- The lower endpoint selects the interior transfer. -/
  inner : drift t (3 * (t : ℝ) + j) l w = -1 ↔ i = none
  /-- The edge polynomial is nonnegative with precisely the selected integer contacts. -/
  roots : ∀ x : ℕ, x ≤ b + 1 →
    let p := ((x : ℝ) - (3 * (t : ℝ) + j)) * ((x : ℝ) - l)
    0 ≤ p ∧ (p = 0 ↔ x = 3 * t + j ∨ Edge t i x)
  /-- A sample taken entirely at a small site has positive slack. -/
  small : 0 < (3 * (t : ℝ) + j) * l - 2 * t * slope t (3 * (t : ℝ) + j) l w
  /-- A sample confined to the large site has positive slack whenever feasible. -/
  large : 6 * t ≤ b + 1 →
    0 < (6 * (t : ℝ) - (3 * (t : ℝ) + j)) * (6 * (t : ℝ) - l) -
      2 * t * slope t (3 * (t : ℝ) + j) l w

variable {t b j x y z : ℕ} {i : Option ℕ}

/-- Unscaled residual at a load with visit count K. -/
def residual (t k l w : ℝ) (x y z : ℕ) (K : ℝ) : ℝ :=
  ((x : ℝ) - k) * (x - l) - w * y * z + 2 * t * (K - 2) * slope t k l w

/-- Product of the centered count and its displacement by the proposed slope. -/
private def step (t x : ℕ) (h : ℝ) : ℝ :=
  ((x : ℝ) - 2 * t) * (x - 2 * (t : ℝ) + h)

private lemma step_bound (t x : ℕ) (h : ℝ) (hl : -1 ≤ h) (hu : h ≤ 1) :
    0 ≤ step t x h ∧ (step t x h = 0 ↔
      x = 2 * t ∨ (x = 2 * t + 1 ∧ h = -1) ∨ (x + 1 = 2 * t ∧ h = 1)) := by
  unfold step
  rcases lt_trichotomy x (2 * t) with a | a | a
  · have he : (x : ℝ) + 1 ≤ 2 * t := by exact_mod_cast (show x + 1 ≤ 2 * t by omega)
    have hn : (x : ℝ) - 2 * t < 0 := by linarith only [he]
    refine ⟨mul_nonneg_of_nonpos_of_nonpos hn.le (by linarith only [he, hu]), ?_⟩
    rw [mul_eq_zero, or_iff_right hn.ne]
    constructor
    · intro hz
      exact .inr (.inr ⟨by exact_mod_cast (show (x : ℝ) + 1 = 2 * t by linarith),
        by linarith⟩)
    rintro (e | ⟨e, _⟩ | ⟨e, rfl⟩)
    · omega
    · omega
    have h' : (x : ℝ) + 1 = 2 * t := by exact_mod_cast e
    linarith only [h']
  · subst x
    simp [Nat.cast_mul]
  have he : 2 * (t : ℝ) + 1 ≤ x := by exact_mod_cast (show 2 * t + 1 ≤ x by omega)
  have hn : 0 < (x : ℝ) - 2 * t := by linarith only [he]
  refine ⟨mul_nonneg hn.le (by linarith only [he, hl]), ?_⟩
  rw [mul_eq_zero, or_iff_right hn.ne']
  constructor
  · intro hz
    exact .inr (.inl ⟨by exact_mod_cast (show (x : ℝ) = 2 * t + 1 by linarith),
      by linarith⟩)
  rintro (e | ⟨e, rfl⟩ | ⟨e, _⟩)
  · omega
  · have h' : (x : ℝ) = 2 * t + 1 := by exact_mod_cast e
    linarith only [h']
  omega

private lemma interior_identity (k l w : ℝ) (he : k * l = 9 * (t : ℝ) ^ 2 * w)
    (hm : x + y + z = 6 * t) :
    let h := drift t k l w
    residual t k l w x y z 3 = (1 - w / 2) * step t x h +
      w / 2 * (step t y (-h) + step t z (-h)) := by
  have hs : (z : ℝ) = 6 * (t : ℝ) - x - y := by
    have e : (x : ℝ) + y + z = 6 * (t : ℝ) := by exact_mod_cast hm
    linarith only [e]
  dsimp only [residual, slope, step, drift]
  rw [hs]
  linear_combination he

private lemma interior_bound (p : Plane t b i j) (hm : x + y + z = 6 * t) :
    let g := residual t (3 * (t : ℝ) + j) p.l p.w x y z 3
    0 ≤ g ∧ (g = 0 ↔ Interior t i x y z) := by
  have ha : 0 < 1 - p.w / 2 := by linarith only [p.weight.2]
  have hd : 0 < p.w / 2 := half_pos p.weight.1
  let h := drift t (3 * (t : ℝ) + j) p.l p.w
  have hl : -1 ≤ h := p.range.1
  have hu : h < 1 := p.range.2
  have ex := step_bound t x h hl hu.le
  have ey := step_bound t y (-h) (by linarith) (by linarith)
  have ez := step_bound t z (-h) (by linarith) (by linarith)
  have hx : step t x h = 0 ↔ x = 2 * t ∨ (x = 2 * t + 1 ∧ i = none) := by
    rw [ex.2, or_iff_left (show ¬ (x + 1 = 2 * t ∧ h = 1) from fun a => hu.ne a.2)]
    rw [show h = -1 ↔ i = none from p.inner]
  have hy (a : ℕ) (he : 0 ≤ step t a (-h) ∧ (step t a (-h) = 0 ↔
      a = 2 * t ∨ (a = 2 * t + 1 ∧ -h = -1) ∨ (a + 1 = 2 * t ∧ -h = 1))) :
      step t a (-h) = 0 ↔ a = 2 * t ∨ (a + 1 = 2 * t ∧ i = none) := by
    rw [he.2, or_iff_right (show ¬ (a = 2 * t + 1 ∧ -h = -1) from
      fun e => hu.ne (by linarith only [e.2]))]
    rw [show -h = 1 ↔ i = none by
      rw [← p.inner]; change -h = 1 ↔ h = -1; constructor <;> intro <;> linarith]
  dsimp only
  rw [interior_identity _ _ _ p.balance hm]
  have hyz := add_nonneg ey.1 ez.1
  refine ⟨add_nonneg (mul_nonneg ha.le ex.1) (mul_nonneg hd.le hyz), ?_⟩
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg ha.le ex.1) (mul_nonneg hd.le hyz),
    mul_eq_zero, or_iff_right ha.ne', mul_eq_zero, or_iff_right hd.ne',
    add_eq_zero_iff_of_nonneg ey.1 ez.1, hx, hy y ey, hy z ez]
  unfold Interior
  by_cases e : i = none
  · simp only [e, and_true, true_and]
    omega
  simp only [e, and_false, false_and, or_false]

private lemma absent_bound (p : Plane t b i j) (ht : 1 ≤ t) (hm : y + z = 6 * t)
    (hk : visits 0 y z = 2) :
    let g := residual t (3 * (t : ℝ) + j) p.l p.w 0 y z 2
    0 ≤ g ∧ (g = 0 ↔ Contact t i j 0 y z) := by
  have he : residual t (3 * (t : ℝ) + j) p.l p.w 0 y z 2 =
      p.w / 4 * ((y : ℝ) - z) ^ 2 := by
    have hw : (z : ℝ) = 6 * (t : ℝ) - y := by
      have e : (y : ℝ) + z = 6 * (t : ℝ) := by exact_mod_cast hm
      linarith only [e]
    unfold residual
    rw [hw, Nat.cast_zero]
    linear_combination p.balance
  have hp : 0 < p.w / 4 := div_pos p.weight.1 (by norm_num)
  have hn : ¬ Edge t i 0 := by
    rintro ⟨_, _, h⟩
    omega
  dsimp only
  rw [he]
  refine ⟨mul_nonneg hp.le (sq_nonneg _), ?_⟩
  norm_num [Contact, hk, hn, mul_eq_zero, hp.ne', sub_eq_zero, show 0 ≠ 3 * t + j by omega]

private lemma paired_bound (p : Plane t b i j) (hx : x ≤ b + 1) (hne : x ≠ 0)
    (hk : visits x y z = 2) (hz : y = 0 ∨ z = 0) :
    let g := residual t (3 * (t : ℝ) + j) p.l p.w x y z 2
    0 ≤ g ∧ (g = 0 ↔ Contact t i j x y z) := by
  have he : p.w * y * z = 0 := by rcases hz with h | h <;> simp [h]
  have h := p.roots x hx
  norm_num [Contact, hne, hk, he, residual]
  dsimp only at h
  simpa only [mul_eq_zero] using h

private lemma one_bound (p : Plane t b i j) (hm : x + y + z = 6 * t) (hx : x ≤ b + 1)
    (hk : visits x y z = 1) (ho : x = 0 ∨ (y = 0 ∧ z = 0)) (hz : y = 0 ∨ z = 0) :
    let g := residual t (3 * (t : ℝ) + j) p.l p.w x y z 1
    0 ≤ g ∧ (g = 0 ↔ Contact t i j x y z) := by
  have he : p.w * y * z = 0 := by rcases hz with h | h <;> simp [h]
  have hp : 0 < residual t (3 * (t : ℝ) + j) p.l p.w x y z 1 := by
    unfold residual
    rw [he]
    rcases ho with h | h
    · rw [h, Nat.cast_zero]
      linarith only [p.small]
    rw [show x = 6 * t by omega, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [p.large (by omega)]
  exact ⟨hp.le, iff_of_false hp.ne' (by norm_num [Contact, hk])⟩

/-- Full integer dual bound, with all equality cases. Neither symmetry
nor a positive probability at any particular load is required. -/
lemma Plane.certifies (p : Plane t b i j) (ht : 1 ≤ t) (hm : x + y + z = 6 * t)
    (hx : x ≤ b + 1) :
    let g := residual t (3 * (t : ℝ) + j) p.l p.w x y z (visits x y z)
    0 ≤ g ∧ (g = 0 ↔ Contact t i j x y z) := by
  dsimp only
  by_cases h₀ : x = 0
  · subst x
    by_cases h₁ : y = 0
    · have hk : visits 0 y z = 1 := by norm_num [visits, h₁, show z ≠ 0 by omega]
      rw [hk]
      exact one_bound p hm hx hk (.inl rfl) (.inl h₁)
    by_cases h₂ : z = 0
    · have hk : visits 0 y z = 1 := by norm_num [visits, h₁, h₂]
      rw [hk]
      exact one_bound p hm hx hk (.inl rfl) (.inr h₂)
    have hk : visits 0 y z = 2 := by norm_num [visits, h₁, h₂]
    rw [hk]
    exact absent_bound p ht (by omega) hk
  by_cases h₁ : y = 0
  · by_cases h₂ : z = 0
    · have hk : visits x y z = 1 := by norm_num [visits, h₀, h₁, h₂]
      rw [hk]
      exact one_bound p hm hx hk (.inr ⟨h₁, h₂⟩) (.inl h₁)
    have hk : visits x y z = 2 := by norm_num [visits, h₀, h₁, h₂]
    rw [hk]
    exact paired_bound p hx h₀ hk (.inl h₁)
  by_cases h₂ : z = 0
  · have hk : visits x y z = 2 := by norm_num [visits, h₀, h₁, h₂]
    rw [hk]
    exact paired_bound p hx h₀ hk (.inr h₂)
  have hk : visits x y z = 3 := by norm_num [visits, h₀, h₁, h₂]
  rw [hk]
  norm_num [Contact, hk]
  exact interior_bound p hm

/-- On fixed-size rows the residual is linear in the visit count and
the three symmetric moments. -/
lemma Plane.cost_identity (p : Plane t b i j) {r : Fin 3 → ℕ} (hr : Fits t b r) (K : ℝ) :
    let k := 3 * (t : ℝ) + j
    residual t k p.l p.w (r 0) (r 1) (r 2) K =
    (1 + p.w / 2) * loadProduct t r - p.w / 2 * imbalance t r -
      slope t k p.l p.w * (shift t r + 2 * t * (3 - K)) := by
  have he : (r 2 : ℝ) = 6 * (t : ℝ) - r 0 - r 1 := by
    have h : (r 0 : ℝ) + r 1 + r 2 = 6 * (t : ℝ) := by exact_mod_cast hr.2.2.2
    linarith only [h]
  dsimp only [residual, loadProduct, shift, imbalance, contrast, slope]
  rw [he]
  linear_combination p.balance

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## Six labeled rows at equality

For fixed total 6t, contact with each plane is equivalent to support
on two symmetric loads and two pairs of oriented loads. The second
member of each pair exchanges the two smaller locations. The result
identifies the support before any symmetry is imposed on its masses.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SixVisits

noncomputable section

/-- Equal split across three locations. -/
def center (t : ℕ) : Fin 3 → ℕ := ![2 * t, 2 * t, 2 * t]

/-- Equal split between the two smaller locations. -/
def missed (t : ℕ) : Fin 3 → ℕ := ![0, 3 * t, 3 * t]

/-- A shifted two-site draw. -/
def side (t j : ℕ) : Fin 3 → ℕ := ![3 * t + j, 3 * t - j, 0]

/-- A shift on the boundary or a one-person transfer in the interior. -/
def first (t : ℕ) : Option ℕ → Fin 3 → ℕ
  | some a => side t a
  | none => ![2 * t + 1, 2 * t - 1, 2 * t]

/-- Exchange the two small locations. -/
def turn (r : Fin 3 → ℕ) : Fin 3 → ℕ := ![r 0, r 2, r 1]

/-- A row or its reflection. -/
def EitherSide (l r : Fin 3 → ℕ) : Prop := l = r ∨ l = turn r

/-- Support on two fixed and two reflected pairs. -/
def OnRows (t : ℕ) (r s l : Fin 3 → ℕ) : Prop :=
  l = center t ∨ l = missed t ∨ EitherSide l r ∨ EitherSide l s

/-- Admissible shifts on the two-site boundary. -/
def Room (t b : ℕ) (i : Option ℕ) (j : ℕ) : Prop :=
  1 ≤ t ∧ 3 * t ≤ b ∧ j ≤ 2 ∧ 3 * t + j ≤ b + 1 ∧
    ∀ a, i = some a → a ≤ 2 ∧ 3 * t + a ≤ b + 1

variable {t b j : ℕ} {i : Option ℕ} {l r : Fin 3 → ℕ}

private lemma row (l : Fin 3 → ℕ) (x y z : ℕ) (hx : l 0 = x)
    (hy : l 1 = y) (hz : l 2 = z) : l = ![x, y, z] := by
  funext a
  fin_cases a
  · exact hx
  · exact hy
  exact hz

private lemma along (ht : 1 ≤ t) (hm : l 0 + l 1 + l 2 = 6 * t)
    (hx : l 0 = 3 * t + j) (hk : visits (l 0) (l 1) (l 2) = 2) :
    EitherSide l (side t j) := by
  by_cases hz : l 2 = 0
  · exact .inl (row l _ _ _ hx (by omega) hz)
  by_cases hy : l 1 = 0
  · exact .inr (row l (3 * t + j) 0 (3 * t - j) hx hy (by omega))
  norm_num [visits, hy, hz, show l 0 ≠ 0 by omega] at hk

private lemma labeled (ht : 1 ≤ t) (hm : l 0 + l 1 + l 2 = 6 * t)
    (h : Contact t i j (l 0) (l 1) (l 2)) :
    OnRows t (first t i) (side t j) l := by
  rcases h with ⟨_, h⟩ | ⟨hk, h⟩
  · rcases h with ⟨hx, hy, hz⟩ | ⟨rfl, hx, h⟩
    · exact .inl (row l _ _ _ hx hy hz)
    right
    right
    left
    rcases h with ⟨hy, hz⟩ | ⟨hz, hy⟩
    · exact .inl (row l _ (2 * t - 1) _ hx (by omega) hz)
    exact .inr (row l _ _ (2 * t - 1) hx hy (by omega))
  right
  rcases h with ⟨hx, hy⟩ | hx | ⟨a, rfl, hx⟩
  · exact .inl (row l 0 (3 * t) (3 * t) hx (by omega) (by omega))
  · exact .inr (.inr (along ht hm hx hk))
  exact .inr (.inl (along ht hm hx hk))

private lemma on_side {a : ℕ} (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (ha : a ≤ 2) (hr : 3 * t + a ≤ b + 1)
    (he : a = j ∨ i = some a) (h : EitherSide l (side t a)) :
    Fits t b l ∧ Contact t i j (l 0) (l 1) (l 2) := by
  have h₂ : 3 * t - a ≠ 0 := by omega
  have h₃ : 3 * t + a = 3 * t + j ∨ Edge t i (3 * t + a) := by
    rcases he with rfl | e
    · exact .inl rfl
    exact .inr ⟨a, e, rfl⟩
  rcases h with rfl | rfl
  · refine ⟨?_, .inr ⟨?_, .inr h₃⟩⟩
    · simp [Fits, side]
      omega
    norm_num [visits, side, show t ≠ 0 by omega, h₂]
  refine ⟨?_, .inr ⟨?_, .inr h₃⟩⟩
  · simp [Fits, side, turn]
    omega
  norm_num [visits, side, turn, show t ≠ 0 by omega, h₂]

private lemma on_inner (ht : 1 ≤ t) (hb : 3 * t ≤ b)
    (h : EitherSide l (first t none)) :
    Fits t b l ∧ Contact t none j (l 0) (l 1) (l 2) := by
  have e : 2 * t ≠ 0 := by omega
  have e' : 2 * t - 1 ≠ 0 := by omega
  rcases h with rfl | rfl
  · refine ⟨?_, .inl ⟨?_, .inr ⟨rfl, rfl, .inl ⟨?_, rfl⟩⟩⟩⟩
    · simp [Fits, first]
      omega
    · norm_num [visits, first, e, e']
    change 2 * t - 1 + 1 = 2 * t
    omega
  refine ⟨?_, .inl ⟨?_, .inr ⟨rfl, rfl, .inr ⟨?_, rfl⟩⟩⟩⟩
  · simp [Fits, first, turn]
    omega
  · norm_num [visits, first, turn, e, e']
  change 2 * t - 1 + 1 = 2 * t
  omega

/-- Every listed row fits in the frame and has zero residual. -/
lemma row_properties (hr : Room t b i j) (h : OnRows t (first t i) (side t j) l) :
    Fits t b l ∧ Contact t i j (l 0) (l 1) (l 2) := by
  obtain ⟨ht, hb, hj, he, hi⟩ := hr
  rcases h with rfl | rfl | h | h
  · refine ⟨?_, .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · simp [Fits, center]
      omega
    norm_num [visits, center, show 2 * t ≠ 0 by omega]
  · refine ⟨?_, .inr ⟨?_, .inl ⟨rfl, rfl⟩⟩⟩
    · simp [Fits, missed]
      omega
    norm_num [visits, missed, show 3 * t ≠ 0 by omega]
  · cases i with
    | none => exact on_inner ht hb h
    | some a => exact on_side ht hb (hi a rfl).1 (hi a rfl).2 (.inr rfl) h
  exact on_side ht hb hj he (.inl rfl) h

/-- The dual certificate cuts out exactly the six labeled rows. -/
lemma contact_iff (hr : Room t b i j) (hl : Fits t b l) :
    Contact t i j (l 0) (l 1) (l 2) ↔ OnRows t (first t i) (side t j) l :=
  ⟨labeled hr.1 hl.2.2.2, fun h => (row_properties hr h).2⟩

/-- An admissible row excluded by all four faces, witnessing strict savings. -/
lemma strict_row (hr : Room t b i j) :
    ∃ l, Fits t b l ∧ ¬ Contact t i j (l 0) (l 1) (l 2) := by
  have ht := hr.1
  have hb := hr.2.1
  refine ⟨![2 * t - 1, 2 * t, 2 * t + 1], ?_, ?_⟩
  · simp [Fits]
    omega
  have hk : visits (2 * t - 1) (2 * t) (2 * t + 1) = 3 := by
    norm_num [visits, show 2 * t - 1 ≠ 0 by omega, show 2 * t ≠ 0 by omega]
  norm_num [Contact, hk, Interior]

end

end StatLean.ExperimentalDesign.CloseSites
