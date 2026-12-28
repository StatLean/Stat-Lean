import StatLean.ExperimentalDesign.SurveySampling.ThreeSiteDesign

/-!
# Inserting an additional load at fixed survey precision

We perturb the positive law on six loads using a signed representation of
an additional column. Every sufficiently small prescribed mass works. Uniform
implementation within a load class realizes the perturbation on individuals.

This is the elementary change of nonbasic mass for a finite moment program.
For general background see Mádi-Nagy and Prékopa, Mathematics of Operations
Research (2004), equations (1.1)–(1.3). We use the particular basis constructed in
`ThreeSiteDesign` and prove existence of the sampling designs explicitly.
-/

/-!
## Adding any seventh load while preserving the five moments

A signed representation on the six rows is enough. Only the perturbed
probabilities need be positive, and arbitrarily small nonzero shifts suffice.
The original sample sizes and all first and pair inclusion constraints
are retained. No change of frame or relaxation to continuous loads is used.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SiteSampling SixVisits

noncomputable section

variable {t b j : ℕ} {i : Option ℕ} {r s : Fin 3 → ℕ} {u v : ℝ}

/-- Evaluate a statistic using six signed coefficients in the same order
as the positive weights of the proposed design. -/
def affineValue (t : ℕ) (r s : Fin 3 → ℕ) (a : Fin 6 → ℝ)
    (F : (Fin 3 → ℕ) → ℝ) : ℝ :=
  ∑ h, a h * F (choices t r s h)

private lemma two_moments {a b c d : ℝ} (he : a * d - b * c ≠ 0) (p q : ℝ) :
    ∃ h k : ℝ, h * a + k * b = p ∧ h * c + k * d = q := by
  refine ⟨(p * d - q * b) / (a * d - b * c), (q * a - p * c) / (a * d - b * c),
    ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff he] <;> ring

/-- Barycentric coordinates reproduce all five constrained functions
as well as the total mass. The new load need not be a contact point. -/
lemma signed_column (ht : 1 ≤ t) (hi : IndependentRows t r s) (l : Fin 3 → ℕ) :
    ∃ a : Fin 6 → ℝ, ∑ h, a h = 1 ∧
      affineValue t r s a (shift t) = shift t l ∧
      affineValue t r s a (loadProduct t) = loadProduct t l ∧
      affineValue t r s a (imbalance t) = imbalance t l ∧
      affineValue t r s a skew = skew l ∧
      affineValue t r s a (skewContrast t) = skewContrast t l := by
  obtain ⟨h, k, hu, hv⟩ := two_moments hi.1 (loadProduct t l) (imbalance t l)
  obtain ⟨p, q, hp, hq⟩ := two_moments hi.2 (skew l) (skewContrast t l)
  let z := (h * shift t r + k * shift t s - shift t l) / (2 * t)
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have he : z * (2 * t) = h * shift t r + k * shift t s - shift t l :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨![1 - z - h - k, z, (h + p) / 2, (h - p) / 2, (k + q) / 2, (k - q) / 2],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    ring
  · simp [affineValue, Fin.sum_univ_succ, choices, shift, center, missed, turn]
    unfold shift at he
    linarith only [he]
  · simp [affineValue, Fin.sum_univ_succ, choices, loadProduct, shift, center, missed, turn]
    unfold loadProduct shift at hu
    linarith only [hu]
  · simp [affineValue, Fin.sum_univ_succ, choices, imbalance, contrast, center, missed, turn]
    unfold imbalance contrast at hv
    linarith only [hv]
  · simp [affineValue, Fin.sum_univ_succ, choices, skew, center, missed, turn]
    unfold skew at hp
    linarith only [hp]
  simp [affineValue, Fin.sum_univ_succ, choices, skewContrast, contrast, center, missed, turn]
  unfold skewContrast contrast at hq
  linarith only [hq]

private lemma room_to_move {w : Fin 6 → ℝ} (hw : ∀ h, 0 < w h) (a : Fin 6 → ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ h, 0 < w h - e * a h := by
  let bound (h : Fin 6) := w h / (|a h| + 1)
  obtain ⟨i, _, hi⟩ := exists_min_image univ bound univ_nonempty
  have hb : 0 < bound i := div_pos (hw i) (by positivity)
  refine ⟨bound i, hb, fun h => sub_pos.mpr ?_⟩
  calc
    _ < bound i * (|a h| + 1) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self _) (by linarith)) hb
    _ ≤ w h := (le_div_iff₀ (by positivity : 0 < |a h| + 1)).mp (hi h (mem_univ h))

/-- Any sufficiently small seventh mass and adjusted masses on all six old rows.
The expectation identity applies also to nonquadratic costs. -/
lemma seventh_mass (P : PMF (Fin 6)) (hp : ∀ h, 0 < (P h).toReal)
    (a : Fin 6 → ℝ) (ha : ∑ h, a h = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ e, 0 ≤ e → e ≤ R →
      ∃ Q : PMF (Option (Fin 6)),
      ∀ F : Option (Fin 6) → ℝ, pmfExpect Q F =
        pmfExpect P (fun h => F (some h)) + e * (F none - ∑ h, a h * F (some h)) := by
  obtain ⟨R, hR, hw⟩ := room_to_move hp a
  refine ⟨R, hR, fun e he hle => ?_⟩
  let w : Option (Fin 6) → ℝ
    | none => e
    | some h => (P h).toReal - e * a h
  have hn (i) : 0 ≤ w i := by
    cases i with
    | none => exact he
    | some h =>
      have h₀ := hw h
      by_cases hp' : 0 ≤ a h
      · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hle hp').trans
          (sub_pos.mp h₀).le)
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos he
        (le_of_not_ge hp')).trans (hp h).le)
  have ht : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    simp only [w, sum_sub_distrib, ← mul_sum, ha, sum_pmf_toReal]
    ring
  let Q := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i), ht, ENNReal.ofReal_one])
  refine ⟨Q, fun F => ?_⟩
  have eq (i) : (Q i).toReal = w i := ENNReal.toReal_ofReal (hn i)
  simp only [pmfExpect, eq, Fintype.sum_option, w, sub_mul, mul_assoc, sum_sub_distrib,
    ← mul_sum]
  ring

end

end StatLean.ExperimentalDesign.CloseSites

/-!
## Necessary as well as sufficient tests for changes of cost

Start with the proposed six-row law. The tariff can be any function
of the counts. When a single load violates the supporting polynomial,
there is a fixed-size sample of people with the same precision and
strictly smaller expected cost. Equality on a seventh load gives a
second optimizer whenever the supporting polynomial is valid.
-/

open Finset

namespace StatLean.ExperimentalDesign.CloseSites

open SiteSampling SixVisits

noncomputable section

variable {t b j : ℕ} {i : Option ℕ} {r s l : Fin 3 → ℕ} {u v : ℝ}

/-- Realize a perturbation on a small auxiliary sample space. -/
lemma replace_row (ht : 1 ≤ t) (hi : IndependentRows t r s)
    (h : Weights t b r s u v) (l : Fin 3 → ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ e, 0 ≤ e → e ≤ R →
      ∃ Q : PMF (Option (Fin 6)),
      let L := fun o : Option (Fin 6) => o.elim l (choices t r s)
      Moments t b Q L ∧
      ∀ F : (Fin 3 → ℕ) → ℝ, (∀ z, OnRows t r s z → F z = 0) →
        pmfExpect Q (fun o => F (L o)) = e * F l := by
  let R := choices t r s
  let L (o : Option (Fin 6)) := o.elim l R
  let P := h.law ht
  have hp (d : Fin 6) : 0 < (P d).toReal := by
    change 0 < (ENNReal.ofReal (probabilities t b r s u v d)).toReal
    rw [ENNReal.toReal_ofReal (h.positive ht d).le]
    exact h.positive ht d
  obtain ⟨a, ha, h₁, h₂, h₃, h₄, h₅⟩ := signed_column ht hi l
  obtain ⟨δ, hδ, hn'⟩ := seventh_mass P hp a ha
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  obtain ⟨Q, hQ⟩ := hn' e he hle
  have heq (F : (Fin 3 → ℕ) → ℝ) : pmfExpect Q (fun o => F (L o)) =
      pmfExpect P (fun d => F (R d)) + e * (F l - affineValue t r s a F) :=
    hQ (fun o => F (L o))
  have agree (F : (Fin 3 → ℕ) → ℝ) (hf : affineValue t r s a F = F l) :
      pmfExpect Q (fun o => F (L o)) = pmfExpect P (fun d => F (R d)) := by
    rw [heq, hf, sub_self, mul_zero, add_zero]
  have hm : Moments t b P R := h.moments (h.expect ht)
  refine ⟨Q, ⟨(agree _ h₁).trans hm.1, (agree _ h₂).trans hm.2.1,
    (agree _ h₃).trans hm.2.2.1, (agree _ h₄).trans hm.2.2.2.1,
    (agree _ h₅).trans hm.2.2.2.2⟩, ?_⟩
  intro F hf
  have hz (d : Fin 6) : F (choices t r s d) = 0 :=
    hf _ (choices_on_rows _ _ _ _)
  change pmfExpect Q (fun o => F (L o)) = _
  rw [heq]
  simp [affineValue, pmfExpect, R, hz]

variable {U : Type*} [Fintype U] [DecidableEq U] {c : U → Fin 3}

/-- An interval of possible seventh masses, implemented by sampling individuals
with no change to the size or precision constraints. -/
theorem insert_interval (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (hr : Room t b i j) (hi : IndependentRows t (first t i) (side t j))
    (hw : Weights t b (first t i) (side t j) u v) (hl : Fits t b l) :
    ∃ R : ℝ, 0 < R ∧ ∀ e, 0 ≤ e → e ≤ R →
      ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
      PreservesSRS D (6 * t) hm ∧ ∀ F : (Fin 3 → ℕ) → ℝ,
        (∀ z, OnRows t (first t i) (side t j) z → F z = 0) →
        pmfExpect D (fun a => F (counts c a)) = e * F l := by
  have ht := hr.1
  have hb := hr.2.1
  obtain ⟨R, hR, hn'⟩ := replace_row ht hi hw l
  refine ⟨R, hR, fun e he hle => ?_⟩
  obtain ⟨Q, hQ⟩ := hn' e he hle
  let L := fun o : Option (Fin 6) => o.elim l (choices t (first t i) (side t j))
  have hL (o) : Fits t b (L o) := by
    cases o with
    | none => exact hl
    | some d => exact (row_properties hr (choices_on_rows _ _ _ d)).1
  let W := fun o => (⟨L o, (fits_iff hc _).mp (hL o)⟩ : ↥(profiles c (6 * t)))
  let P := Q.map W
  have eq (F : (Fin 3 → ℕ) → ℝ) :
      pmfExpect P (fun z => F z.val) = pmfExpect Q (fun o => F (L o)) := by
    rw [show P = Q.map W from rfl, pmfExpect_map]
  have pf : Moments t b P Subtype.val := by
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hQ.1
    exact ⟨(eq _).trans e₁, (eq _).trans e₂, (eq _).trans e₃, (eq _).trans e₄,
      (eq _).trans e₅⟩
  have ha : Matches c (6 * t) P Subtype.val :=
    (matches_iff_moments hc (by omega) ht hm (fun a _ => (fits_iff hc _).mpr a.property)).mpr pf
  obtain ⟨D, hs, hd, hD⟩ := (implementation_iff hm (by omega) P).mpr ha
  exact ⟨D, hs, hd, fun F hf => (hD F).trans ((eq F).trans (hQ.2 F hf))⟩

/-- The seventh load can be inserted in a sampling design on individuals,
preserving all precision constraints. -/
lemma insert_load (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (hr : Room t b i j) (hi : IndependentRows t (first t i) (side t j))
    (hw : Weights t b (first t i) (side t j) u v) (hl : Fits t b l) :
    ∃ e : ℝ, 0 < e ∧ ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
      PreservesSRS D (6 * t) hm ∧ ∀ F : (Fin 3 → ℕ) → ℝ,
        (∀ z, OnRows t (first t i) (side t j) z → F z = 0) →
        pmfExpect D (fun a => F (counts c a)) = e * F l := by
  obtain ⟨R, hR, h⟩ := insert_interval hc hm hr hi hw hl
  exact ⟨R, hR, h R hR.le le_rfl⟩

/-- Expected cost of a charge depending on the labeled counts. -/
def charge (c : U → Fin 3) (D : SamplingDesign U) (F : (Fin 3 → ℕ) → ℝ) : ℝ :=
  pmfExpect D (fun s => F (counts c s))

/-- A constant expectation on all admissible designs, for example
the expectation of a polynomial of degree at most two in the loads. -/
def FixedMean (c : U → Fin 3) (t : ℕ) (hm : 6 * t ≤ Fintype.card U)
    (H : (Fin 3 → ℕ) → ℝ) (z : ℝ) : Prop :=
  ∀ D : SamplingDesign U, HasSampleSize D (6 * t) → PreservesSRS D (6 * t) hm →
    charge c D H = z

/-- Quadratic prices have fixed expectation under every competing design. -/
lemma fixed_polynomial (hc : Sized c b) (hm : 6 * t ≤ Fintype.card U)
    (ht : 1 ≤ t) (hb : 3 * t ≤ b) (a d e f g k : ℝ) :
    FixedMean c t hm (evalRow t a d e f g k)
      (a + d * excess t b + e * (excess t b * ((b : ℝ) + 1)) +
        f * (excess t b * (3 * (t : ℝ) + 1))) := by
  intro D hs hd
  have h := moments_of_matches hc (by omega) (matches_of_preservesSRS c hm (by omega) hs hd)
  simp only [charge, evalRow, pmfExpect_add, pmfExpect_smul, pmfExpect_const, h.1, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2, mul_zero, add_zero]

variable {F H : (Fin 3 → ℕ) → ℝ} {z : ℝ} {hm : 6 * t ≤ Fintype.card U}

/-- Any strict violation gives a strict improvement. A tie outside the six
rows gives a genuinely different distribution with the same cost. -/
lemma price_move (hc : Sized c b) (hr : Room t b i j)
    (hi : IndependentRows t (first t i) (side t j))
    (hw : Weights t b (first t i) (side t j) u v)
    (hh : FixedMean c t hm H z)
    (hf : ∀ y, OnRows t (first t i) (side t j) y → H y = F y)
    (hl : Fits t b l) :
    ∃ e : ℝ, 0 < e ∧ ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
      PreservesSRS D (6 * t) hm ∧ charge c D F = z + e * (F l - H l) ∧
      (¬OnRows t (first t i) (side t j) l →
        charge c D (fun y => if y = l then 1 else 0) = e) := by
  obtain ⟨e, he, D, hs, hd, hD⟩ := insert_load hc hm hr hi hw hl
  refine ⟨e, he, D, hs, hd, ?_, fun hl' => ?_⟩
  · have ha := hD (fun y => F y - H y) (fun y hy => sub_eq_zero.mpr (hf y hy).symm)
    rw [pmfExpect_sub] at ha
    change charge c D F - charge c D H = _ at ha
    rw [hh D hs hd] at ha
    linarith
  have hg (y) (hy : OnRows t (first t i) (side t j) y) :
      (if y = l then (1 : ℝ) else 0) = 0 := by
    exact ite_eq_right (fun h : y = l => hl' (h ▸ hy))
  simpa [charge] using hD (fun y => if y = l then 1 else 0) hg

/-- A tariff preserves optimality precisely when every load passes.
The comparison is against all admissible sampling designs on people. -/
lemma price_iff (hc : Sized c b) (hr : Room t b i j)
    (hi : IndependentRows t (first t i) (side t j))
    (hw : Weights t b (first t i) (side t j) u v)
    (hh : FixedMean c t hm H z)
    (hf : ∀ y, OnRows t (first t i) (side t j) y → H y = F y) :
    IsLeast {x | ∃ D : SamplingDesign U, HasSampleSize D (6 * t) ∧
      PreservesSRS D (6 * t) hm ∧ charge c D F = x} z ↔
      ∀ l, Fits t b l → H l ≤ F l := by
  constructor
  · intro h l hl
    obtain ⟨e, he, D, hs, hd, eq, _⟩ := price_move hc hr hi hw hh hf hl
    have hn : z ≤ charge c D F := h.2 ⟨D, hs, hd, rfl⟩
    exact le_of_sub_nonneg ((mul_nonneg_iff_of_pos_left he).mp (by linarith only [hn, eq]))
  intro hb
  obtain ⟨D, hs, hd, hD⟩ := implement hc hm hr hw
  refine ⟨⟨D, hs, hd, ?_⟩, ?_⟩
  · have e (G : (Fin 3 → ℕ) → ℝ) :
        charge c D G = pmfExpect (hw.law hr.1)
          (fun a => G (choices t (first t i) (side t j) a)) :=
      (hD G).trans (hw.expect _ G).symm
    rw [← hh D hs hd, e F, e H]
    exact pmfExpect_congr_on_support _ fun a _ => (hf _ (choices_on_rows _ _ _ a)).symm
  rintro _ ⟨P, hp, hd', rfl⟩
  have e := support_bound P (fun s => F (counts c s) - H (counts c s))
    (fun s h => sub_nonneg.mpr (hb _ (counts_fit hc (hp s h))))
  have h := e.1
  rw [pmfExpect_sub] at h
  rw [← hh P hp hd']
  exact sub_nonneg.mp h

end

end StatLean.ExperimentalDesign.CloseSites
