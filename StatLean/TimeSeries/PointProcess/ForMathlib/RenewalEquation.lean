import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The renewal equation on the half-line, for `[0, ∞]`-valued functions

For `h, m : ℝ → [0, ∞]` the **half-line convolution** is

`(h ⋆ m)(t) = ∫_{(0, t)} h(t - s) m(s) ds`  (`MeasureTheory.halfConv`),

and the **renewal equation** with data `ν, h` is `m = ν + h ⋆ m` on `(0, ∞)`. It is the equation
satisfied by the mean intensity of a Hawkes process (Brémaud (12.12)); when `ρ = ∫₀^∞ h < 1` it
is a *defective* renewal equation in the terminology of Brémaud §4.1. This file collects what
is needed about it, with all integrals in `[0, ∞]` so that no integrability side conditions
appear:

* Tonelli identities for `∫ h ⋆ m` over `(0, T]` and over `(0, ∞)`;
* the a priori bound `∫₀ᵀ m ≤ (∫₀ᵀ ν) / (1 - ρ)` for locally integrable sub-solutions, and
  the identity `∫₀^∞ m = (∫₀^∞ ν) / (1 - ρ)` for locally integrable solutions;
* the Picard iterates `renewalIter ν h n` and their supremum `renewalSol ν h`, which is the
  smallest solution, and the only locally integrable one when `ρ < 1`;
* exponential tilting: `(e^{β·} h) ⋆ (e^{β·} m) = e^{β·} (h ⋆ m)`;
* for a constant `ν ≡ c`, the solution `renewalSol` is bounded by `c / (1 - ρ)` and converges
  to it at infinity.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §4.1 (renewal equations,
defective case) and §12.2, equation (12.12) with the two displays after Theorem 12.2.1.
(`Br §4.1`, `Br §12.2`.)

**Proof formalization notes.**
* The book treats the renewal equation for locally bounded real functions through the renewal
  function and the key renewal theorem. Here only the first-moment consequences are needed, and
  they follow from Tonelli's theorem and monotone convergence in `[0, ∞]`.
* `∫₀ᵀ h ⋆ m = ∫₀ᵀ m(s) (∫₀^{T-s} h) ds ≤ ρ ∫₀ᵀ m`; with `M = ∫₀ᵀ m < ∞` a sub-solution gives
  `M ≤ V + ρ M`, hence `M ≤ V / (1 - ρ)`.
* For constant `ν ≡ c` the Picard iterates are non-decreasing in `t`, so the solution has a
  limit `L` at infinity, and monotone convergence in `m(t) = c + ∫₀ᵗ h(u) m(t - u) du` gives
  `L = c + ρ L`.

**Bibliographic comments.** The limit `c / (1 - ρ)` is the mean intensity `λ₀ / (1 - ν_α(E))` of
the stationary branching (Hawkes) process, Brémaud Definition 12.1.2 and
A. G. Hawkes, *Spectra of some self-exciting and mutually exciting point processes*,
Biometrika 58 (1971).
-/

open MeasureTheory Set Filter

open scoped ENNReal Topology

namespace MeasureTheory

variable {ν h m : ℝ → ℝ≥0∞}

/-- The **half-line convolution** of two `[0, ∞]`-valued functions on the line:
`(h ⋆ m)(t) = ∫_{(0, t)} h(t - s) m(s) ds`. For `t ≤ 0` the domain of integration is empty and
the value is `0`. This is the convolution appearing in the renewal equation (12.12) of
Brémaud. -/
noncomputable def halfConv (h m : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo 0 t, h (t - s) * m s

lemma halfConv_of_nonpos (h m : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ≤ 0) : halfConv h m t = 0 := by
  rw [halfConv, Ioo_eq_empty (not_lt.2 ht), Measure.restrict_empty, lintegral_zero_measure]

/-- The region `{(t, s) | 0 < s < t, t ∈ B}` over which the Tonelli identities for the half-line
convolution integrate. -/
private def halfConvRegion (B : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2} ∩ ({p | p.2 < p.1} ∩ Prod.fst ⁻¹' B)

private lemma mem_halfConvRegion {B : Set ℝ} {t s : ℝ} :
    (t, s) ∈ halfConvRegion B ↔ 0 < s ∧ s < t ∧ t ∈ B := Iff.rfl

private lemma measurableSet_halfConvRegion {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (halfConvRegion B) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter (measurable_fst hB))

private lemma measurable_comp_sub_left (hh : Measurable h) (t : ℝ) :
    Measurable fun s => h (t - s) :=
  hh.comp (measurable_id'.const_sub t)

private lemma measurable_comp_sub_right (hh : Measurable h) (s : ℝ) :
    Measurable fun t => h (t - s) :=
  hh.comp (measurable_id'.sub_const s)

lemma measurable_halfConv (hh : Measurable h) (hm : Measurable m) :
    Measurable (halfConv h m) := by
  have hK : Measurable ((halfConvRegion univ).indicator
      fun p : ℝ × ℝ => h (p.1 - p.2) * m p.2) :=
    ((hh.comp (measurable_fst.sub measurable_snd)).mul (hm.comp measurable_snd)).indicator
      (measurableSet_halfConvRegion MeasurableSet.univ)
  have key : halfConv h m = fun t => ∫⁻ s, (halfConvRegion univ).indicator
      (fun p : ℝ × ℝ => h (p.1 - p.2) * m p.2) (t, s) := by
    funext t
    rw [halfConv, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs,
        indicator_of_mem (mem_halfConvRegion.2 ⟨hs.1, hs.2, mem_univ t⟩)]
    · have hs' : (t, s) ∉ halfConvRegion univ := fun hc =>
        hs ⟨(mem_halfConvRegion.1 hc).1, (mem_halfConvRegion.1 hc).2.1⟩
      rw [indicator_of_notMem hs, indicator_of_notMem hs']
  rw [key]
  exact hK.lintegral_prod_right'

lemma halfConv_mono_right (h : ℝ → ℝ≥0∞) {m₁ m₂ : ℝ → ℝ≥0∞} {t : ℝ}
    (hle : ∀ s ∈ Ioo 0 t, m₁ s ≤ m₂ s) : halfConv h m₁ t ≤ halfConv h m₂ t := by
  unfold halfConv
  exact setLIntegral_mono' measurableSet_Ioo fun s hs => mul_le_mul' le_rfl (hle s hs)

/-- The half-line convolution at `t` only depends on the second function on `(0, t)`. -/
lemma halfConv_congr_right (h : ℝ → ℝ≥0∞) {m₁ m₂ : ℝ → ℝ≥0∞} {t : ℝ}
    (heq : ∀ s ∈ Ioo 0 t, m₁ s = m₂ s) : halfConv h m₁ t = halfConv h m₂ t :=
  le_antisymm (halfConv_mono_right h fun s hs => (heq s hs).le)
    (halfConv_mono_right h fun s hs => (heq s hs).ge)

lemma halfConv_add_right (hh : Measurable h) {m₁ m₂ : ℝ → ℝ≥0∞} (hm₁ : Measurable m₁)
    (t : ℝ) : halfConv h (fun s => m₁ s + m₂ s) t = halfConv h m₁ t + halfConv h m₂ t := by
  unfold halfConv
  simp only [mul_add]
  exact lintegral_add_left ((measurable_comp_sub_left hh t).mul hm₁) _

/-- Monotone convergence for the half-line convolution. -/
lemma halfConv_iSup_right (hh : Measurable h) {m : ℕ → ℝ → ℝ≥0∞} (hm : ∀ n, Measurable (m n))
    (hmono : Monotone m) (t : ℝ) :
    halfConv h (fun s => ⨆ n, m n s) t = ⨆ n, halfConv h (m n) t := by
  unfold halfConv
  simp only [ENNReal.mul_iSup]
  exact lintegral_iSup (fun n => (measurable_comp_sub_left hh t).mul (hm n))
    fun i j hij s => mul_le_mul' le_rfl (hmono hij s)

/-- Lebesgue measure on the line is invariant under the reflection `s ↦ t - s`; no
measurability of the integrand is needed. -/
private lemma lintegral_sub_left_real (f : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s, f (t - s) = ∫⁻ u, f u := by
  have : (volume : Measure ℝ).IsNegInvariant := by
    refine ⟨?_⟩
    have hmap := Real.map_volume_mul_left (a := -1) (by norm_num)
    have h1 : ENNReal.ofReal |(-1 : ℝ)⁻¹| = 1 := by norm_num
    have h2 : (fun x : ℝ => -1 * x) = Neg.neg := by funext x; simp
    rw [h1, one_smul, h2] at hmap
    exact hmap
  exact lintegral_sub_left_eq_self f t

/-- Translation of the variable in a set integral over the line. -/
private lemma setLIntegral_comp_sub_right (f : ℝ → ℝ≥0∞) {C D : Set ℝ} (hC : MeasurableSet C)
    (hD : MeasurableSet D) (s : ℝ) (hCD : ∀ t, t ∈ C ↔ t - s ∈ D) :
    ∫⁻ t in C, f (t - s) = ∫⁻ u in D, f u := by
  calc ∫⁻ t in C, f (t - s) = ∫⁻ t, D.indicator f (t - s) := by
        rw [← lintegral_indicator hC]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ C
        · rw [indicator_of_mem ht, indicator_of_mem ((hCD t).1 ht)]
        · rw [indicator_of_notMem ht, indicator_of_notMem fun hc => ht ((hCD t).2 hc)]
    _ = ∫⁻ u, D.indicator f u := lintegral_sub_right_eq_self (D.indicator f) s
    _ = ∫⁻ u in D, f u := lintegral_indicator hD f

/-- The half-line convolution as an integral over the lag `u = t - s`. -/
lemma halfConv_eq_lintegral_lag (h m : ℝ → ℝ≥0∞) (t : ℝ) :
    halfConv h m t = ∫⁻ u in Ioo 0 t, h u * m (t - u) := by
  calc halfConv h m t
      = ∫⁻ s, (Ioo 0 t).indicator (fun u => h u * m (t - u)) (t - s) := by
        rw [halfConv, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ Ioo 0 t
        · have hs' : t - s ∈ Ioo 0 t := ⟨sub_pos.2 hs.2, sub_lt_self t hs.1⟩
          simp only [indicator_of_mem hs, indicator_of_mem hs', sub_sub_cancel]
        · have hs' : t - s ∉ Ioo 0 t := fun hc =>
            hs ⟨(sub_lt_self_iff t).1 hc.2, sub_pos.1 hc.1⟩
          simp only [indicator_of_notMem hs, indicator_of_notMem hs']
    _ = ∫⁻ u, (Ioo 0 t).indicator (fun u => h u * m (t - u)) u :=
        lintegral_sub_left_real _ t
    _ = ∫⁻ u in Ioo 0 t, h u * m (t - u) := lintegral_indicator measurableSet_Ioo _

/-- **Tonelli for the half-line convolution over a measurable set of times**:
`∫_B (h ⋆ m)(t) dt = ∫₀^∞ m(s) (∫_{B ∩ (s, ∞)} h(t - s) dt) ds`. -/
private lemma setLIntegral_halfConv_tonelli (hh : Measurable h) (hm : Measurable m) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ t in B, halfConv h m t = ∫⁻ s in Ioi 0, m s * ∫⁻ t in B ∩ Ioi s, h (t - s) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ × ℝ → ℝ≥0∞,
      K = (halfConvRegion B).indicator fun p => h (p.1 - p.2) * m p.2 := ⟨_, rfl⟩
  have hKm : Measurable K := by
    rw [hK]
    exact ((hh.comp (measurable_fst.sub measurable_snd)).mul (hm.comp measurable_snd)).indicator
      (measurableSet_halfConvRegion hB)
  have hK1 : ∀ t s, 0 < s → s < t → t ∈ B → K (t, s) = h (t - s) * m s := by
    intro t s h0 hst ht
    rw [hK]
    exact indicator_of_mem (mem_halfConvRegion.2 ⟨h0, hst, ht⟩) _
  have hK0 : ∀ t s, ¬(0 < s ∧ s < t ∧ t ∈ B) → K (t, s) = 0 := by
    intro t s hn
    rw [hK]
    exact indicator_of_notMem (fun hc => hn (mem_halfConvRegion.1 hc)) _
  have h1 : ∀ t, B.indicator (halfConv h m) t = ∫⁻ s, K (t, s) := by
    intro t
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht, halfConv, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Ioo 0 t
      · rw [indicator_of_mem hs, hK1 t s hs.1 hs.2 ht]
      · rw [indicator_of_notMem hs, hK0 t s fun hc => hs ⟨hc.1, hc.2.1⟩]
    · have hz : ∀ s, K (t, s) = 0 := fun s => hK0 t s fun hc => ht hc.2.2
      rw [indicator_of_notMem ht]
      simp only [hz, lintegral_zero]
  have h2 : ∀ s, ∫⁻ t, K (t, s) =
      (Ioi 0).indicator (fun s => m s * ∫⁻ t in B ∩ Ioi s, h (t - s)) s := by
    intro s
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs]
      calc ∫⁻ t, K (t, s)
          = ∫⁻ t, (B ∩ Ioi s).indicator (fun t => h (t - s)) t * m s := by
            refine lintegral_congr fun t => ?_
            by_cases ht : t ∈ B ∩ Ioi s
            · rw [indicator_of_mem ht, hK1 t s hs ht.2 ht.1]
            · rw [indicator_of_notMem ht, zero_mul, hK0 t s fun hc => ht ⟨hc.2.2, hc.2.1⟩]
        _ = (∫⁻ t, (B ∩ Ioi s).indicator (fun t => h (t - s)) t) * m s :=
            lintegral_mul_const _
              ((measurable_comp_sub_right hh s).indicator (hB.inter measurableSet_Ioi))
        _ = m s * ∫⁻ t in B ∩ Ioi s, h (t - s) := by
            rw [lintegral_indicator (hB.inter measurableSet_Ioi), mul_comm]
    · have hz : ∀ t, K (t, s) = 0 := fun t => hK0 t s fun hc => hs hc.1
      rw [indicator_of_notMem hs]
      simp only [hz, lintegral_zero]
  calc ∫⁻ t in B, halfConv h m t
      = ∫⁻ t, ∫⁻ s, K (t, s) := by
        rw [← lintegral_indicator hB]
        exact lintegral_congr h1
    _ = ∫⁻ s, ∫⁻ t, K (t, s) := lintegral_lintegral_swap hKm.aemeasurable
    _ = ∫⁻ s in Ioi 0, m s * ∫⁻ t in B ∩ Ioi s, h (t - s) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        exact lintegral_congr h2

/-- **Tonelli for the half-line convolution on a bounded interval**:
`∫₀ᵀ (h ⋆ m)(t) dt = ∫₀ᵀ m(s) (∫₀^{T-s} h(u) du) ds`. -/
theorem setLIntegral_Ioc_halfConv
    -- LEAN-ONLY: `h` and `m` are measurable
    (hh : Measurable h) (hm : Measurable m) (T : ℝ) :
    ∫⁻ t in Ioc 0 T, halfConv h m t = ∫⁻ s in Ioc 0 T, m s * ∫⁻ u in Ioc 0 (T - s), h u := by
  rw [setLIntegral_halfConv_tonelli hh hm measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · have hs0 : 0 < s := hs
    have hsub : ∫⁻ t in Ioc 0 T ∩ Ioi s, h (t - s) = ∫⁻ u in Ioc 0 (T - s), h u := by
      refine setLIntegral_comp_sub_right h (measurableSet_Ioc.inter measurableSet_Ioi)
        measurableSet_Ioc s fun t => ⟨?_, ?_⟩
      · rintro ⟨⟨-, htT⟩, hst⟩
        have hst' : s < t := hst
        exact ⟨sub_pos.2 hst', by linarith⟩
      · rintro ⟨h0, htT⟩
        have hst : s < t := sub_pos.1 h0
        exact ⟨⟨hs0.trans hst, by linarith⟩, hst⟩
    rw [indicator_of_mem hs, hsub]
    by_cases hsT : s ≤ T
    · have hsT' : s ∈ Ioc 0 T := ⟨hs0, hsT⟩
      rw [indicator_of_mem hsT']
    · have hsT' : s ∉ Ioc 0 T := fun hc => hsT hc.2
      have hTs : ¬(0 : ℝ) < T - s := fun hc => hsT (sub_pos.1 hc).le
      rw [indicator_of_notMem hsT', Ioc_eq_empty hTs, Measure.restrict_empty,
        lintegral_zero_measure, mul_zero]
  · have hs' : s ∉ Ioc 0 T := fun hc => hs hc.1
    rw [indicator_of_notMem hs, indicator_of_notMem hs']

/-- `∫₀ᵀ h ⋆ m ≤ (∫₀^∞ h) (∫₀ᵀ m)`. -/
theorem setLIntegral_Ioc_halfConv_le
    -- LEAN-ONLY: `h` and `m` are measurable
    (hh : Measurable h) (hm : Measurable m) (T : ℝ) :
    ∫⁻ t in Ioc 0 T, halfConv h m t ≤ (∫⁻ u in Ioi 0, h u) * ∫⁻ s in Ioc 0 T, m s := by
  rw [setLIntegral_Ioc_halfConv hh hm T, mul_comm, ← lintegral_mul_const _ hm]
  exact lintegral_mono fun s =>
    mul_le_mul' le_rfl (lintegral_mono_set Ioc_subset_Ioi_self)

/-- **Tonelli for the half-line convolution on the half-line**:
`∫₀^∞ h ⋆ m = (∫₀^∞ h) (∫₀^∞ m)`. -/
theorem setLIntegral_Ioi_halfConv
    -- LEAN-ONLY: `h` and `m` are measurable
    (hh : Measurable h) (hm : Measurable m) :
    ∫⁻ t in Ioi 0, halfConv h m t = (∫⁻ u in Ioi 0, h u) * ∫⁻ s in Ioi 0, m s := by
  rw [setLIntegral_halfConv_tonelli hh hm measurableSet_Ioi, mul_comm,
    ← lintegral_mul_const _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  have hsub : ∫⁻ t in Ioi 0 ∩ Ioi s, h (t - s) = ∫⁻ u in Ioi 0, h u := by
    refine setLIntegral_comp_sub_right h (measurableSet_Ioi.inter measurableSet_Ioi)
      measurableSet_Ioi s fun t => ⟨?_, ?_⟩
    · rintro ⟨-, hst⟩
      have hst' : s < t := hst
      exact sub_pos.2 hst'
    · intro h0
      have hst : s < t := sub_pos.1 h0
      exact ⟨hs0.trans hst, hst⟩
  simp only [hsub]

/-- From `I ≤ a + ρ I` with `I < ∞` and `ρ < 1` deduce `I ≤ a / (1 - ρ)`. -/
private lemma le_div_one_sub_of_le_add_mul {I a ρ : ℝ≥0∞} (hI : I ≠ ∞) (hρ : ρ < 1)
    (hle : I ≤ a + ρ * I) : I ≤ a / (1 - ρ) := by
  have h1 : 1 - ρ ≠ 0 := (tsub_pos_iff_lt.2 hρ).ne'
  have h2 : 1 - ρ ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl h1) (Or.inl h2), ENNReal.mul_sub (fun _ _ => hI),
    mul_one, tsub_le_iff_right, mul_comm I ρ]
  exact hle

/-- From `c + ρ L ≤ L` deduce `c / (1 - ρ) ≤ L`, for every `ρ` (if `ρ ≥ 1` and `L < ∞` the
hypothesis forces `c = 0`). -/
private lemma div_one_sub_le_of_add_mul_le {L c ρ : ℝ≥0∞} (hle : c + ρ * L ≤ L) :
    c / (1 - ρ) ≤ L := by
  by_cases hL : L = ∞
  · rw [hL]
    exact le_top
  have h2 : 1 - ρ ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hρL : ρ * L ≠ ∞ := ne_top_of_le_ne_top hL (le_add_self.trans hle)
  rw [ENNReal.div_le_iff_le_mul (Or.inr hL) (Or.inl h2), ENNReal.mul_sub (fun _ _ => hL),
    mul_one, mul_comm L ρ]
  exact ENNReal.le_sub_of_add_le_right hρL hle

/-- The integral over the half-line is the supremum of the integrals over `(0, n]`. -/
private lemma setLIntegral_Ioi_eq_iSup_Ioc (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, f t = ⨆ n : ℕ, ∫⁻ t in Ioc 0 (n : ℝ), f t := by
  have hmono : Monotone fun n : ℕ => Ioc (0 : ℝ) (n : ℝ) := fun i j hij =>
    Ioc_subset_Ioc_right (Nat.cast_le.2 hij)
  rw [← setLIntegral_iUnion_of_directed f hmono.directed_le,
    iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ => exists_nat_ge x]

/-- **A priori bound for the defective renewal inequality** (Brémaud §12.2, the proof of the
display after Theorem 12.2.1). If `m ≤ ν + h ⋆ m` on `(0, T]`, `m` is integrable on `(0, T]` and
`ρ = ∫₀^∞ h < 1`, then `∫₀ᵀ m ≤ (∫₀ᵀ ν) / (1 - ρ)`. -/
theorem setLIntegral_Ioc_le_div_of_le_add_halfConv
    -- LEAN-ONLY: `h` and `m` are measurable
    (hh : Measurable h) (hm : Measurable m) {T : ℝ}
    -- USER-INPUT: `m` is a sub-solution of the renewal equation on `(0, T]`; Br (12.12)
    (hle : ∀ t ∈ Ioc 0 T, m t ≤ ν t + halfConv h m t)
    -- USER-INPUT: `m` is integrable on `(0, T]`; Br §12.2 (`λ` is locally bounded)
    (hfin : ∫⁻ t in Ioc 0 T, m t ≠ ∞)
    -- USER-INPUT: the equation is defective, `∫₀^∞ h < 1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    ∫⁻ t in Ioc 0 T, m t ≤ (∫⁻ t in Ioc 0 T, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  refine le_div_one_sub_of_le_add_mul hfin hρ ?_
  calc ∫⁻ t in Ioc 0 T, m t
      ≤ ∫⁻ t in Ioc 0 T, (ν t + halfConv h m t) := setLIntegral_mono' measurableSet_Ioc hle
    _ = (∫⁻ t in Ioc 0 T, ν t) + ∫⁻ t in Ioc 0 T, halfConv h m t :=
        lintegral_add_right _ (measurable_halfConv hh hm)
    _ ≤ (∫⁻ t in Ioc 0 T, ν t) + (∫⁻ u in Ioi 0, h u) * ∫⁻ t in Ioc 0 T, m t :=
        add_le_add le_rfl (setLIntegral_Ioc_halfConv_le hh hm T)

/-- **Total mass of a solution of the defective renewal equation** (Brémaud §12.2, the display
after Theorem 12.2.1). If `m = ν + h ⋆ m` on `(0, ∞)`, `m` is locally integrable and
`ρ = ∫₀^∞ h < 1`, then `∫₀^∞ m = (∫₀^∞ ν) / (1 - ρ)`. -/
theorem setLIntegral_Ioi_eq_div_of_eq_add_halfConv
    -- LEAN-ONLY: `h` and `m` are measurable
    (hh : Measurable h) (hm : Measurable m)
    -- USER-INPUT: `m` solves the renewal equation on `(0, ∞)`; Br (12.12)
    (heq : ∀ t ∈ Ioi (0 : ℝ), m t = ν t + halfConv h m t)
    -- USER-INPUT: `m` is locally integrable; Br §12.2 (`λ` is locally bounded)
    (hfin : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, m t ≠ ∞)
    -- USER-INPUT: the equation is defective, `∫₀^∞ h < 1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    ∫⁻ t in Ioi 0, m t = (∫⁻ t in Ioi 0, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  refine le_antisymm ?_ (div_one_sub_le_of_add_mul_le ?_)
  · rw [setLIntegral_Ioi_eq_iSup_Ioc m]
    refine iSup_le fun n => ?_
    refine (setLIntegral_Ioc_le_div_of_le_add_halfConv hh hm
      (fun t ht => (heq t ht.1).le) (hfin n) hρ).trans ?_
    exact ENNReal.div_le_div_right (lintegral_mono_set Ioc_subset_Ioi_self) _
  · have hI : ∫⁻ t in Ioi 0, m t =
        (∫⁻ t in Ioi 0, ν t) + (∫⁻ u in Ioi 0, h u) * ∫⁻ t in Ioi 0, m t := by
      rw [← setLIntegral_Ioi_halfConv hh hm, ← lintegral_add_right _ (measurable_halfConv hh hm)]
      exact setLIntegral_congr_fun measurableSet_Ioi heq
    exact hI.ge

/-- **Exponential tilting of the half-line convolution**:
`(e^{β·} h) ⋆ (e^{β·} m) = e^{β·} (h ⋆ m)`. This turns the light-tail condition (12.8) of Brémaud
into a statement about a tilted renewal equation. -/
theorem halfConv_exp_mul (β : ℝ) (h m : ℝ → ℝ≥0∞) (t : ℝ) :
    halfConv (fun u => ENNReal.ofReal (Real.exp (β * u)) * h u)
        (fun s => ENNReal.ofReal (Real.exp (β * s)) * m s) t =
      ENNReal.ofReal (Real.exp (β * t)) * halfConv h m t := by
  unfold halfConv
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  have hadd : β * (t - s) + β * s = β * t := by ring
  have hexp : ENNReal.ofReal (Real.exp (β * (t - s))) * ENNReal.ofReal (Real.exp (β * s)) =
      ENNReal.ofReal (Real.exp (β * t)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hadd]
  rw [← hexp]
  ring

/-! ### The Picard iterates and the minimal solution -/

/-- The **Picard iterates** of the renewal equation `m = ν + h ⋆ m`: `m₀ = 0` and
`m_{n+1} = ν + h ⋆ mₙ`. The `n`-th iterate is `∑_{k < n} h^{⋆k} ⋆ ν`, the mean intensity of the
first `n` generations of a branching point process (Brémaud Definition 12.1.2). -/
noncomputable def renewalIter (ν h : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ≥0∞
  | 0 => fun _ => 0
  | n + 1 => fun t => ν t + halfConv h (renewalIter ν h n) t

/-- The **minimal solution** of the renewal equation `m = ν + h ⋆ m`: the supremum of the
Picard iterates, `∑_{k ≥ 0} h^{⋆k} ⋆ ν`. It takes the value `∞` where the series diverges. -/
noncomputable def renewalSol (ν h : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ n, renewalIter ν h n t

@[simp] lemma renewalIter_zero (ν h : ℝ → ℝ≥0∞) : renewalIter ν h 0 = fun _ => 0 := rfl

lemma renewalIter_succ (ν h : ℝ → ℝ≥0∞) (n : ℕ) :
    renewalIter ν h (n + 1) = fun t => ν t + halfConv h (renewalIter ν h n) t := rfl

lemma measurable_renewalIter (hν : Measurable ν) (hh : Measurable h) (n : ℕ) :
    Measurable (renewalIter ν h n) := by
  induction n with
  | zero =>
    rw [renewalIter_zero]
    exact measurable_const
  | succ n ih =>
    rw [renewalIter_succ]
    exact hν.add (measurable_halfConv hh ih)

lemma monotone_renewalIter (ν h : ℝ → ℝ≥0∞) : Monotone (renewalIter ν h) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    intro t
    rw [renewalIter_zero]
    exact zero_le
  | succ n ih =>
    intro t
    change ν t + halfConv h (renewalIter ν h n) t ≤ ν t + halfConv h (renewalIter ν h (n + 1)) t
    exact add_le_add le_rfl (halfConv_mono_right h fun s _ => ih s)

lemma measurable_renewalSol (hν : Measurable ν) (hh : Measurable h) :
    Measurable (renewalSol ν h) :=
  Measurable.iSup fun n => measurable_renewalIter hν hh n

/-- The supremum of the Picard iterates solves the renewal equation. -/
theorem renewalSol_eq
    -- LEAN-ONLY: `ν` and `h` are measurable
    (hν : Measurable ν) (hh : Measurable h) (t : ℝ) :
    renewalSol ν h t = ν t + halfConv h (renewalSol ν h) t := by
  have h1 : halfConv h (renewalSol ν h) t = ⨆ n, halfConv h (renewalIter ν h n) t :=
    halfConv_iSup_right (m := renewalIter ν h) hh (fun n => measurable_renewalIter hν hh n)
      (monotone_renewalIter ν h) t
  have hmono : Monotone fun n => renewalIter ν h n t := fun i j hij =>
    monotone_renewalIter ν h hij t
  calc renewalSol ν h t = ⨆ n, renewalIter ν h (n + 1) t := (hmono.iSup_nat_add 1).symm
    _ = ⨆ n, (ν t + halfConv h (renewalIter ν h n) t) := rfl
    _ = ν t + ⨆ n, halfConv h (renewalIter ν h n) t := (ENNReal.add_iSup _).symm
    _ = ν t + halfConv h (renewalSol ν h) t := by rw [h1]

/-- The supremum of the Picard iterates lies below every super-solution on `(0, ∞)`. -/
theorem renewalSol_le_of_add_halfConv_le
    -- LEAN-ONLY: `m` is a super-solution of the renewal equation on `(0, ∞)`
    (hle : ∀ t ∈ Ioi (0 : ℝ), ν t + halfConv h m t ≤ m t) :
    ∀ t ∈ Ioi (0 : ℝ), renewalSol ν h t ≤ m t := by
  have key : ∀ n, ∀ t ∈ Ioi (0 : ℝ), renewalIter ν h n t ≤ m t := by
    intro n
    induction n with
    | zero =>
      intro t _
      rw [renewalIter_zero]
      exact zero_le
    | succ n ih =>
      intro t ht
      refine le_trans ?_ (hle t ht)
      change ν t + halfConv h (renewalIter ν h n) t ≤ ν t + halfConv h m t
      exact add_le_add le_rfl (halfConv_mono_right h fun s hs => ih s hs.1)
  intro t ht
  exact iSup_le fun n => key n t ht

/-- **Uniqueness for the defective renewal equation.** If `ρ = ∫₀^∞ h < 1`, a locally integrable
solution of `m = ν + h ⋆ m` on `(0, ∞)` is the supremum of the Picard iterates. -/
theorem eq_renewalSol_of_eq_add_halfConv
    -- LEAN-ONLY: `ν`, `h` and `m` are measurable
    (hν : Measurable ν) (hh : Measurable h) (hm : Measurable m)
    -- USER-INPUT: `m` solves the renewal equation on `(0, ∞)`; Br (12.12)
    (heq : ∀ t ∈ Ioi (0 : ℝ), m t = ν t + halfConv h m t)
    -- USER-INPUT: `m` is locally integrable; Br §12.2 (`λ` is locally bounded)
    (hfin : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, m t ≠ ∞)
    -- USER-INPUT: the equation is defective, `∫₀^∞ h < 1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    ∀ t ∈ Ioi (0 : ℝ), m t = renewalSol ν h t := by
  have hrm : Measurable (renewalSol ν h) := measurable_renewalSol hν hh
  have hr_le : ∀ t ∈ Ioi (0 : ℝ), renewalSol ν h t ≤ m t :=
    renewalSol_le_of_add_halfConv_le fun t ht => (heq t ht).ge
  -- the defect `d = m - renewalSol`
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ≥0∞, d = fun t => m t - renewalSol ν h t := ⟨_, rfl⟩
  have hdm : Measurable d := by
    rw [hd]
    exact hm.sub hrm
  have hdt : ∀ t, d t = m t - renewalSol ν h t := fun t => by rw [hd]
  -- `m = renewalSol + h ⋆ d` on `(0, ∞)`
  have hmd : ∀ t ∈ Ioi (0 : ℝ), m t = renewalSol ν h t + halfConv h d t := by
    intro t ht
    have hsplit : ∀ s ∈ Ioo 0 t, m s = renewalSol ν h s + d s := fun s hs => by
      rw [hdt s, add_tsub_cancel_of_le (hr_le s hs.1)]
    have hc := halfConv_congr_right h hsplit
    rw [heq t ht, hc, halfConv_add_right hh hrm, ← add_assoc, ← renewalSol_eq hν hh t]
  -- hence `d ≤ h ⋆ d`, and the a priori bound gives `∫₀ᵀ d = 0`
  have hd_le : ∀ T : ℝ, ∀ t ∈ Ioc 0 T, d t ≤ 0 + halfConv h d t := by
    intro T t ht
    rw [zero_add, hdt t, tsub_le_iff_left]
    exact (hmd t ht.1).le
  have hd_fin : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, d t ≠ ∞ := fun T =>
    ne_top_of_le_ne_top (hfin T) (lintegral_mono fun t => (hdt t).le.trans tsub_le_self)
  have hd_zero : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, d t = 0 := by
    intro T
    have hbound := setLIntegral_Ioc_le_div_of_le_add_halfConv (ν := fun _ => 0) hh hdm
      (hd_le T) (hd_fin T) hρ
    rw [lintegral_zero, ENNReal.zero_div] at hbound
    exact le_antisymm hbound zero_le
  intro t ht
  have hd0 : halfConv h d t = 0 := by
    have h0 : ∫⁻ s in Ioo 0 t, d s = 0 :=
      le_antisymm ((lintegral_mono_set Ioo_subset_Ioc_self).trans (hd_zero t).le) zero_le
    have hae : d =ᵐ[volume.restrict (Ioo 0 t)] 0 := (lintegral_eq_zero_iff hdm).1 h0
    have hint : (fun s => h (t - s) * d s) =ᵐ[volume.restrict (Ioo 0 t)] fun _ => 0 := by
      filter_upwards [hae] with s hs
      simp only [hs, Pi.zero_apply, mul_zero]
    rw [halfConv, lintegral_congr_ae hint, lintegral_zero]
  rw [hmd t ht, hd0, add_zero]

/-- The iterated half-line convolutions of a measurable function are measurable. -/
private lemma measurable_iterate_halfConv (hν : Measurable ν) (hh : Measurable h) (k : ℕ) :
    Measurable ((halfConv h)^[k] ν) := by
  induction k with
  | zero => exact hν
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact measurable_halfConv hh ih

/-- The half-line convolution commutes with finite sums in the second argument. -/
private lemma halfConv_finset_sum (hh : Measurable h) {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) (t : ℝ) :
    halfConv h (fun u => ∑ i ∈ s, f i u) t = ∑ i ∈ s, halfConv h (f i) t := by
  unfold halfConv
  simp only [Finset.mul_sum]
  exact lintegral_finsetSum s fun i hi => (measurable_comp_sub_left hh t).mul (hf i hi)

/-- The `n`-th Picard iterate is the sum of the first `n` terms of the Neumann series:
`mₙ = ∑_{k < n} h^{⋆k} ⋆ ν`. The `k`-th term is the mean intensity of the `k`-th generation of
a branching point process (Brémaud Definition 12.1.2: `ν_k = ν_{k-1} ∗ ν_α`). -/
theorem renewalIter_eq_sum
    -- LEAN-ONLY: `ν` and `h` are measurable
    (hν : Measurable ν) (hh : Measurable h) (n : ℕ) (t : ℝ) :
    renewalIter ν h n t = ∑ k ∈ Finset.range n, (halfConv h)^[k] ν t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have ihf : renewalIter ν h n = fun s => ∑ k ∈ Finset.range n, (halfConv h)^[k] ν s :=
      funext ih
    change ν t + halfConv h (renewalIter ν h n) t = _
    rw [ihf, halfConv_finset_sum hh _ fun k _ => measurable_iterate_halfConv hν hh k,
      Finset.sum_range_succ', add_comm]
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]

/-- The Picard iterates of the exponentially tilted renewal equation are the tilted Picard
iterates. -/
theorem renewalIter_exp_mul (β : ℝ) (ν h : ℝ → ℝ≥0∞) (n : ℕ) (t : ℝ) :
    renewalIter (fun s => ENNReal.ofReal (Real.exp (β * s)) * ν s)
        (fun u => ENNReal.ofReal (Real.exp (β * u)) * h u) n t =
      ENNReal.ofReal (Real.exp (β * t)) * renewalIter ν h n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have ihf : renewalIter (fun s => ENNReal.ofReal (Real.exp (β * s)) * ν s)
        (fun u => ENNReal.ofReal (Real.exp (β * u)) * h u) n =
        fun s => ENNReal.ofReal (Real.exp (β * s)) * renewalIter ν h n s := funext ih
    simp only [renewalIter_succ]
    rw [ihf, halfConv_exp_mul, mul_add]

/-- The minimal solution of the exponentially tilted renewal equation is the tilted minimal
solution. -/
theorem renewalSol_exp_mul (β : ℝ) (ν h : ℝ → ℝ≥0∞) (t : ℝ) :
    renewalSol (fun s => ENNReal.ofReal (Real.exp (β * s)) * ν s)
        (fun u => ENNReal.ofReal (Real.exp (β * u)) * h u) t =
      ENNReal.ofReal (Real.exp (β * t)) * renewalSol ν h t := by
  rw [renewalSol, renewalSol, ENNReal.mul_iSup]
  exact iSup_congr fun n => renewalIter_exp_mul β ν h n t

/-- The recursion step of the geometric partial sums. -/
private lemma add_mul_geom (a ρ : ℝ≥0∞) (n : ℕ) :
    a + ρ * (a * ∑ k ∈ Finset.range n, ρ ^ k) = a * ∑ k ∈ Finset.range (n + 1), ρ ^ k := by
  have h1 : ∑ k ∈ Finset.range (n + 1), ρ ^ k = 1 + ρ * ∑ k ∈ Finset.range n, ρ ^ k := by
    rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
    simp only [pow_succ']
  rw [h1, mul_add, mul_one, mul_left_comm]

/-- A sequence with `s₀ = 0` and `s_{n+1} ≤ a + ρ sₙ` is bounded by the geometric partial
sums `a (1 + ρ + ⋯ + ρ^{n-1})`. -/
private lemma geom_rec_le {s : ℕ → ℝ≥0∞} {a ρ : ℝ≥0∞} (h0 : s 0 = 0)
    (hs : ∀ n, s (n + 1) ≤ a + ρ * s n) (n : ℕ) :
    s n ≤ a * ∑ k ∈ Finset.range n, ρ ^ k := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    refine (hs n).trans ?_
    rw [← add_mul_geom]
    exact add_le_add le_rfl (mul_le_mul' le_rfl ih)

/-- A sequence with `s₀ = 0` and `s_{n+1} = a + ρ sₙ` is the sequence of geometric partial
sums `a (1 + ρ + ⋯ + ρ^{n-1})`. -/
private lemma geom_rec_eq {s : ℕ → ℝ≥0∞} {a ρ : ℝ≥0∞} (h0 : s 0 = 0)
    (hs : ∀ n, s (n + 1) = a + ρ * s n) (n : ℕ) :
    s n = a * ∑ k ∈ Finset.range n, ρ ^ k := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [hs n, ih, add_mul_geom]

private lemma mul_sum_geom_le (a ρ : ℝ≥0∞) (n : ℕ) :
    a * ∑ k ∈ Finset.range n, ρ ^ k ≤ a / (1 - ρ) := by
  rw [div_eq_mul_inv, ← ENNReal.tsum_geometric]
  exact mul_le_mul' le_rfl (ENNReal.sum_le_tsum _)

private lemma iSup_mul_sum_geom (a ρ : ℝ≥0∞) :
    ⨆ n, a * ∑ k ∈ Finset.range n, ρ ^ k = a / (1 - ρ) := by
  rw [div_eq_mul_inv, ← ENNReal.tsum_geometric, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]

/-- **A priori bound for the minimal solution.** With `ρ = ∫₀^∞ h`, the minimal solution of the
renewal equation satisfies `∫₀ᵀ m ≤ (∫₀ᵀ ν) / (1 - ρ)`. No integrability is assumed: the
`n`-th Picard iterate has integral at most `(∫₀ᵀ ν) (1 + ρ + ⋯ + ρ^{n-1})`. -/
theorem setLIntegral_Ioc_renewalSol_le
    -- LEAN-ONLY: `ν` and `h` are measurable
    (hν : Measurable ν) (hh : Measurable h) (T : ℝ) :
    ∫⁻ t in Ioc 0 T, renewalSol ν h t ≤
      (∫⁻ t in Ioc 0 T, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  have hsup : ∫⁻ t in Ioc 0 T, renewalSol ν h t =
      ⨆ n, ∫⁻ t in Ioc 0 T, renewalIter ν h n t :=
    lintegral_iSup (fun n => measurable_renewalIter hν hh n) (monotone_renewalIter ν h)
  rw [hsup]
  refine iSup_le fun n => ?_
  refine (geom_rec_le (s := fun n => ∫⁻ t in Ioc 0 T, renewalIter ν h n t)
    (a := ∫⁻ t in Ioc 0 T, ν t) (ρ := ∫⁻ u in Ioi 0, h u) ?_ ?_ n).trans
    (mul_sum_geom_le _ _ n)
  · simp
  · intro k
    change ∫⁻ t in Ioc 0 T, (ν t + halfConv h (renewalIter ν h k) t) ≤ _
    rw [lintegral_add_right _ (measurable_halfConv hh (measurable_renewalIter hν hh k))]
    exact add_le_add le_rfl
      (setLIntegral_Ioc_halfConv_le hh (measurable_renewalIter hν hh k) T)

/-- **Total mass of the minimal solution** (Brémaud §12.2, the display after Theorem 12.2.1,
and Definition 12.1.1). With `ρ = ∫₀^∞ h`, the minimal solution of the renewal equation has
`∫₀^∞ m = (∫₀^∞ ν) / (1 - ρ)`, as an identity in `[0, ∞]`: the `n`-th Picard iterate has
integral `(∫₀^∞ ν) (1 + ρ + ⋯ + ρ^{n-1})`. -/
theorem setLIntegral_Ioi_renewalSol
    -- LEAN-ONLY: `ν` and `h` are measurable
    (hν : Measurable ν) (hh : Measurable h) :
    ∫⁻ t in Ioi 0, renewalSol ν h t =
      (∫⁻ t in Ioi 0, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  have hsup : ∫⁻ t in Ioi 0, renewalSol ν h t =
      ⨆ n, ∫⁻ t in Ioi 0, renewalIter ν h n t :=
    lintegral_iSup (fun n => measurable_renewalIter hν hh n) (monotone_renewalIter ν h)
  have hrec : ∀ n, ∫⁻ t in Ioi 0, renewalIter ν h n t =
      (∫⁻ t in Ioi 0, ν t) * ∑ k ∈ Finset.range n, (∫⁻ u in Ioi 0, h u) ^ k := by
    refine geom_rec_eq (s := fun n => ∫⁻ t in Ioi 0, renewalIter ν h n t) ?_ ?_
    · simp
    · intro k
      change ∫⁻ t in Ioi 0, (ν t + halfConv h (renewalIter ν h k) t) = _
      rw [lintegral_add_right _ (measurable_halfConv hh (measurable_renewalIter hν hh k)),
        setLIntegral_Ioi_halfConv hh (measurable_renewalIter hν hh k)]
  rw [hsup, ← iSup_mul_sum_geom]
  exact iSup_congr hrec

/-! ### Constant forcing term -/

/-- The half-line convolution with a constant is at most the total mass times the constant. -/
private lemma halfConv_const_le (hh : Measurable h) (B : ℝ≥0∞) (t : ℝ) :
    halfConv h (fun _ => B) t ≤ (∫⁻ u in Ioi 0, h u) * B := by
  rw [halfConv_eq_lintegral_lag, lintegral_mul_const _ hh]
  exact mul_le_mul' (lintegral_mono_set Ioo_subset_Ioi_self) le_rfl

/-- For a constant forcing term `c` the minimal solution is bounded by `c / (1 - ρ)`. -/
theorem renewalSol_const_le
    -- LEAN-ONLY: `h` is measurable
    (hh : Measurable h) (c : ℝ≥0∞) (t : ℝ) :
    renewalSol (fun _ => c) h t ≤ c / (1 - ∫⁻ u in Ioi 0, h u) := by
  have key : ∀ n : ℕ, ∀ t, renewalIter (fun _ => c) h n t ≤
      c * ∑ k ∈ Finset.range n, (∫⁻ u in Ioi 0, h u) ^ k := by
    intro n
    induction n with
    | zero =>
      intro t
      simp
    | succ n ih =>
      intro t
      rw [← add_mul_geom]
      change c + halfConv h (renewalIter (fun _ => c) h n) t ≤ _
      exact add_le_add le_rfl
        ((halfConv_mono_right h fun s _ => ih s).trans (halfConv_const_le hh _ t))
  exact iSup_le fun n => (key n t).trans (mul_sum_geom_le _ _ n)

/-- For a constant forcing term the minimal solution is non-decreasing in time. -/
theorem monotone_renewalSol_const (h : ℝ → ℝ≥0∞) (c : ℝ≥0∞) :
    Monotone (renewalSol (fun _ => c) h) := by
  have key : ∀ n : ℕ, Monotone (renewalIter (fun _ => c) h n) := by
    intro n
    induction n with
    | zero =>
      intro a b _
      simp
    | succ n ih =>
      intro a b hab
      change c + halfConv h (renewalIter (fun _ => c) h n) a ≤
        c + halfConv h (renewalIter (fun _ => c) h n) b
      rw [halfConv_eq_lintegral_lag, halfConv_eq_lintegral_lag]
      refine add_le_add le_rfl ?_
      calc ∫⁻ u in Ioo 0 a, h u * renewalIter (fun _ => c) h n (a - u)
          ≤ ∫⁻ u in Ioo 0 a, h u * renewalIter (fun _ => c) h n (b - u) :=
            lintegral_mono fun u => mul_le_mul' le_rfl (ih (sub_le_sub_right hab u))
        _ ≤ ∫⁻ u in Ioo 0 b, h u * renewalIter (fun _ => c) h n (b - u) :=
            lintegral_mono_set (Ioo_subset_Ioo_right hab)
  intro a b hab
  exact iSup_mono fun n => key n hab

/-- **Limit of the solution for a constant forcing term.** The solution of `m = c + h ⋆ m`
converges to `c / (1 - ρ)` at infinity, where `ρ = ∫₀^∞ h`. For `ρ < 1` this is the mean
intensity `λ₀ / (1 - ν_α(E))` of the stationary branching process of Brémaud Definition 12.1.2;
for `ρ ≥ 1` and `c > 0` the limit is `∞`. -/
theorem tendsto_renewalSol_const
    -- LEAN-ONLY: `h` is measurable
    (hh : Measurable h) (c : ℝ≥0∞) :
    Tendsto (renewalSol (fun _ => c) h) atTop (𝓝 (c / (1 - ∫⁻ u in Ioi 0, h u))) := by
  have hmono := monotone_renewalSol_const h c
  have hL : (⨆ t, renewalSol (fun _ => c) h t) = c / (1 - ∫⁻ u in Ioi 0, h u) := by
    refine le_antisymm (iSup_le fun t => renewalSol_const_le hh c t)
      (div_one_sub_le_of_add_mul_le ?_)
    rw [setLIntegral_Ioi_eq_iSup_Ioc h, ENNReal.iSup_mul, ENNReal.add_iSup]
    refine iSup_le fun N => ?_
    rw [ENNReal.mul_iSup, ENNReal.add_iSup]
    refine iSup_le fun s => ?_
    have hpos : (N : ℝ) < max s 1 + N := by
      have h1 : (0 : ℝ) < max s 1 := lt_of_lt_of_le one_pos (le_max_right s 1)
      linarith
    refine le_trans ?_ (le_iSup (renewalSol (fun _ => c) h) (max s 1 + N))
    rw [renewalSol_eq measurable_const hh (max s 1 + N), halfConv_eq_lintegral_lag]
    refine add_le_add le_rfl ?_
    calc (∫⁻ u in Ioc 0 (N : ℝ), h u) * renewalSol (fun _ => c) h s
        = ∫⁻ u in Ioc 0 (N : ℝ), h u * renewalSol (fun _ => c) h s :=
          (lintegral_mul_const _ hh).symm
      _ ≤ ∫⁻ u in Ioc 0 (N : ℝ), h u * renewalSol (fun _ => c) h (max s 1 + N - u) :=
          setLIntegral_mono' measurableSet_Ioc fun u hu =>
            mul_le_mul' le_rfl (hmono (by linarith [hu.2, le_max_left s 1]))
      _ ≤ ∫⁻ u in Ioo 0 (max s 1 + N), h u * renewalSol (fun _ => c) h (max s 1 + N - u) :=
          lintegral_mono_set fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hpos⟩
  rw [← hL]
  exact tendsto_atTop_iSup hmono

end MeasureTheory
