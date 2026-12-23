import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import StatLean.TimeSeries.PointProcess.LocallyFinite
import StatLean.TimeSeries.PointProcess.Poisson.Mapping

/-!
# Poisson processes on the half-line

A **homogeneous Poisson process of rate `γ`** is a Poisson process on `ℝ₊ = [0, ∞)` whose
intensity measure is `γ` times Lebesgue measure (Last–Penrose §7.1). Here it is a Poisson
process on `ℝ` with intensity measure `γ • volume.restrict (Set.Ici 0)`. This file connects
point processes with the classical time-indexed description: for the **counting process**
`N_t := η([0, t])`,

* the increments `N_t - N_s` over disjoint time intervals are independent — for any Poisson
  process on `ℝ` whose intensity measure is finite on bounded intervals;
* in the homogeneous case `N_t - N_s` has the Poisson distribution with parameter `γ (t - s)`,
  the process is locally finite and stationary, and the first point exceeds `t` with
  probability `e^{-γ t}`.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §7.1, the definitions of a
homogeneous Poisson process and of stationarity preceding Theorem 7.2, and the first step
`P(T₁ > t) = P(η[0, t] = 0) = e^{-γ t}` of its proof. (`LP §7.1`.)

**Proof formalization notes.**
* The counting process is real valued, `N_t = (η [0, t]).toReal`, so that its increments are
  defined by subtraction and Mathlib's `ProbabilityTheory.HasIndepIncrements` applies; time is
  `t : ℝ≥0`.
* The interval theorem (Theorem 7.2: independent exponential inter-arrival times) is not part
  of this file; it requires the multivariate Mecke equation.

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 3: "The Poisson process
on the non-negative half-line was discovered several times"; Erlang "introduced the Poisson
process to model a stream of incoming telephone calls", and "Bateman, Erlang and Lundberg all
based their analysis on an (implicit) assumption of independent increments."
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X} {P : Measure Ω}

/-- A Poisson process whose intensity measure is finite on bounded sets is a locally finite
point process. -/
theorem IsPoissonProcess.isLocallyFinite [PseudoMetricSpace X] {η : Ω → Measure X}
    {Λ : Measure X}
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P)
    -- USER-INPUT: `Λ` is finite on bounded sets; LP Def 2.11
    (hΛ : IsBoundedlyFinite Λ) : IsLocallyFinite η P := by
  intro B hB hBb
  exact hη.ae_apply_lt_top hB (hΛ B hB hBb).ne

/-- The **counting process** `N_t = η([0, t])`, `t ≥ 0`, of a point process `η` on the real
line, as a real number (`0` if `η([0, t]) = ∞`). -/
noncomputable def countingProcess (η : Ω → Measure ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (η ω (Icc 0 (t : ℝ))).toReal

/-- The intensity measure of the homogeneous Poisson process of rate `γ` on `[0, ∞)`:
`γ` times Lebesgue measure on `[0, ∞)` (Last–Penrose §7.1). -/
noncomputable def homogeneousIntensity (γ : ℝ≥0) : Measure ℝ :=
  (γ : ℝ≥0∞) • (volume : Measure ℝ).restrict (Ici 0)

lemma homogeneousIntensity_Icc (γ : ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) :
    homogeneousIntensity γ (Icc s t) = γ * ENNReal.ofReal (t - s) := by
  have hsub : Icc s t ⊆ Ici 0 := fun x hx => Set.mem_Ici.2 (hs.trans hx.1)
  rw [homogeneousIntensity, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.2 hsub, Real.volume_Icc, smul_eq_mul]

lemma homogeneousIntensity_Ioc (γ : ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) :
    homogeneousIntensity γ (Ioc s t) = γ * ENNReal.ofReal (t - s) := by
  have hsub : Ioc s t ⊆ Ici 0 := fun x hx => Set.mem_Ici.2 (hs.trans hx.1.le)
  rw [homogeneousIntensity, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 hsub, Real.volume_Ioc, smul_eq_mul]

lemma isBoundedlyFinite_homogeneousIntensity (γ : ℝ≥0) :
    IsBoundedlyFinite (homogeneousIntensity γ) := by
  intro B _ hBb
  rw [homogeneousIntensity, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    ((Measure.restrict_apply_le _ _).trans_lt hBb.measure_lt_top)

private lemma homogeneousIntensity_Icc_zero_ne_top (γ : ℝ≥0) (t : ℝ≥0) :
    homogeneousIntensity γ (Icc 0 (t : ℝ)) ≠ ∞ := by
  rw [homogeneousIntensity_Icc γ (s := 0) le_rfl]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

private lemma homogeneousIntensity_map_sub_restrict (γ : ℝ≥0) (t : ℝ≥0) :
    ((homogeneousIntensity γ).map fun a => a - (t : ℝ)).restrict (Ici 0) =
      homogeneousIntensity γ := by
  have hf : Measurable fun a : ℝ => a - (t : ℝ) := measurable_sub_const _
  ext B hB
  have hS : MeasurableSet (B ∩ Ici (0 : ℝ)) := hB.inter measurableSet_Ici
  have hsub : (fun a : ℝ => a - (t : ℝ)) ⁻¹' (B ∩ Ici 0) ⊆ Ici 0 := fun a ha =>
    Set.mem_Ici.2 (le_trans t.coe_nonneg (sub_nonneg.1 ha.2))
  have hfun : (fun a : ℝ => a - (t : ℝ)) = fun a => a + -(t : ℝ) :=
    funext fun a => sub_eq_add_neg a _
  rw [Measure.restrict_apply hB, Measure.map_apply hf hS, homogeneousIntensity,
    Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply (hf hS),
    Measure.restrict_apply hB, Set.inter_eq_left.2 hsub, hfun,
    measure_preimage_add_right]

section General

variable {η : Ω → Measure ℝ} {Λ : Measure ℝ}

/-- Almost surely the increment `N_t - N_s` of the counting process is the number of points in
`(s, t]`. -/
lemma IsPoissonProcess.ae_countingProcess_sub (hη : IsPoissonProcess η Λ P)
    (hΛ : ∀ t : ℝ≥0, Λ (Icc 0 (t : ℝ)) ≠ ∞) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, countingProcess η t ω - countingProcess η s ω =
      (η ω (Ioc (s : ℝ) t)).toReal := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  filter_upwards [hη.ae_apply_lt_top measurableSet_Icc (hΛ t)] with ω hω
  have hdisj : Disjoint (Icc 0 (s : ℝ)) (Ioc (s : ℝ) t) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)
  have hu : η ω (Icc 0 (t : ℝ)) = η ω (Icc 0 (s : ℝ)) + η ω (Ioc (s : ℝ) t) := by
    rw [← Set.Icc_union_Ioc_eq_Icc s.coe_nonneg hst', measure_union hdisj measurableSet_Ioc]
  rw [hu] at hω
  have h1 : η ω (Icc 0 (s : ℝ)) ≠ ∞ := (lt_of_le_of_lt le_self_add hω).ne
  have h2 : η ω (Ioc (s : ℝ) t) ≠ ∞ := (lt_of_le_of_lt le_add_self hω).ne
  simp only [countingProcess]
  rw [hu, ENNReal.toReal_add h1 h2]
  ring

/-- **Independent increments.** The counting process `N_t = η([0, t])` of a Poisson process on
the real line whose intensity measure is finite on bounded intervals has independent
increments. -/
theorem IsPoissonProcess.hasIndepIncrements_countingProcess
    -- USER-INPUT: `η` is a Poisson process on `ℝ` with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P)
    -- USER-INPUT: `Λ[0, t] < ∞` for all `t`; LP Def 2.11
    (hΛ : ∀ t : ℝ≥0, Λ (Icc 0 (t : ℝ)) ≠ ∞) :
    HasIndepIncrements (countingProcess η) P := by
  intro n t ht
  let B : Fin n → Set ℝ := fun i => Ioc ((t i.castSucc : ℝ≥0) : ℝ) (t i.succ)
  have key : ∀ i j : Fin n, i < j → Disjoint (B i) (B j) := by
    intro i j h
    have hle : ((t i.succ : ℝ≥0) : ℝ) ≤ t j.castSucc :=
      NNReal.coe_le_coe.2 (ht (Fin.succ_le_castSucc_iff.2 h))
    exact Set.disjoint_left.2 fun x hx hx' => absurd (hx.2.trans hle) (not_le.2 hx'.1)
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hind : iIndepFun (fun i ω => η ω (B i)) P :=
    hη.isCompletelyIndependent n B (fun _ => measurableSet_Ioc) hdisj
  have hind' := hind.comp (fun _ x => ENNReal.toReal x) (fun _ => ENNReal.measurable_toReal)
  refine (iIndepFun_congr fun i => ?_).1 hind'
  filter_upwards [hη.ae_countingProcess_sub hΛ (ht (Fin.castSucc_le_succ i))] with ω hω
  exact hω.symm

/-- The increment `N_t - N_s` of the counting process of a Poisson process has the Poisson
distribution with parameter `Λ((s, t])`. -/
theorem IsPoissonProcess.hasLaw_countingProcess_sub
    -- USER-INPUT: `η` is a Poisson process on `ℝ` with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P)
    -- USER-INPUT: `Λ[0, t] < ∞` for all `t`; LP Def 2.11
    (hΛ : ∀ t : ℝ≥0, Λ (Icc 0 (t : ℝ)) ≠ ∞) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => countingProcess η t ω - countingProcess η s ω)
      ((poissonMeasure (Λ (Ioc (s : ℝ) t)).toNNReal).map (Nat.cast : ℕ → ℝ)) P := by
  have hΛ' : Λ (Ioc (s : ℝ) t) ≠ ∞ :=
    ne_top_of_le_ne_top (hΛ t) (measure_mono Set.Ioc_subset_Icc_self |>.trans
      (measure_mono (Set.Icc_subset_Icc_left s.coe_nonneg)))
  have hN := hη.hasLaw_apply _ (measurableSet_Ioc (a := (s : ℝ)) (b := (t : ℝ)))
  rw [ePoissonMeasure_of_ne_top hΛ'] at hN
  set r := (Λ (Ioc (s : ℝ) t)).toNNReal
  have hY : HasLaw ENNReal.toReal
      (((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞))).map ENNReal.toReal)
      ((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞))) :=
    hasLaw_map ENNReal.measurable_toReal.aemeasurable
  have hcomp := hY.comp hN
  have hfun : ENNReal.toReal ∘ (fun n : ℕ => (n : ℝ≥0∞)) = (Nat.cast : ℕ → ℝ) :=
    funext fun n => ENNReal.toReal_natCast n
  rw [Measure.map_map ENNReal.measurable_toReal measurable_from_nat, hfun] at hcomp
  refine hcomp.congr ?_
  filter_upwards [hη.ae_countingProcess_sub hΛ hst] with ω hω
  exact hω

end General

section Homogeneous

variable {η : Ω → Measure ℝ} {γ : ℝ≥0}

/-- A homogeneous Poisson process is locally finite (Last–Penrose §7.1). -/
theorem IsPoissonProcess.isLocallyFinite_of_homogeneous
    -- USER-INPUT: `η` is a homogeneous Poisson process of rate `γ`; LP §7.1
    (hη : IsPoissonProcess η (homogeneousIntensity γ) P) : IsLocallyFinite η P := by
  exact hη.isLocallyFinite (isBoundedlyFinite_homogeneousIntensity γ)

/-- The number of points of a homogeneous Poisson process of rate `γ` in `(s, t]`,
`0 ≤ s ≤ t`, is Poisson with parameter `γ (t - s)`. (For `t < s` the interval is empty and the
parameter is `0`, so no ordering of `s` and `t` is assumed.) -/
theorem IsPoissonProcess.hasLaw_apply_Ioc_of_homogeneous
    -- USER-INPUT: `η` is a homogeneous Poisson process of rate `γ`; LP §7.1
    (hη : IsPoissonProcess η (homogeneousIntensity γ) P) {s t : ℝ}
    -- USER-INPUT: the interval `(s, t]` lies in the half-line `[0, ∞)`; LP §7.1
    (hs : 0 ≤ s) :
    HasLaw (fun ω => η ω (Ioc s t)) (ePoissonMeasure (γ * ENNReal.ofReal (t - s))) P := by
  have h := hη.hasLaw_apply _ (measurableSet_Ioc (a := s) (b := t))
  rwa [homogeneousIntensity_Ioc γ hs] at h

/-- The counting process of a homogeneous Poisson process has independent increments. -/
theorem IsPoissonProcess.hasIndepIncrements_countingProcess_of_homogeneous
    -- USER-INPUT: `η` is a homogeneous Poisson process of rate `γ`; LP §7.1
    (hη : IsPoissonProcess η (homogeneousIntensity γ) P) :
    HasIndepIncrements (countingProcess η) P := by
  exact hη.hasIndepIncrements_countingProcess (homogeneousIntensity_Icc_zero_ne_top γ)

/-- **Stationary Poisson increments.** For a homogeneous Poisson process of rate `γ`, the
increment `N_t - N_s`, `s ≤ t`, has the Poisson distribution with parameter `γ (t - s)`. -/
theorem IsPoissonProcess.hasLaw_countingProcess_sub_of_homogeneous
    -- USER-INPUT: `η` is a homogeneous Poisson process of rate `γ`; LP §7.1
    (hη : IsPoissonProcess η (homogeneousIntensity γ) P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => countingProcess η t ω - countingProcess η s ω)
      ((poissonMeasure (γ * (t - s))).map (Nat.cast : ℕ → ℝ)) P := by
  have h := hη.hasLaw_countingProcess_sub (homogeneousIntensity_Icc_zero_ne_top γ) hst
  rwa [homogeneousIntensity_Ioc γ s.coe_nonneg,
    ← NNReal.coe_sub hst, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul,
    ENNReal.toNNReal_coe] at h

/-- **Stationarity** (Last–Penrose §7.1): shifting a homogeneous Poisson process on `[0, ∞)`
by `t ≥ 0` — `θ_t η(B) = η(B + t)` — gives a homogeneous Poisson process of the same rate. -/
theorem IsPoissonProcess.shift_of_homogeneous
    -- USER-INPUT: `η` is a homogeneous Poisson process of rate `γ`; LP §7.1
    (hη : IsPoissonProcess η (homogeneousIntensity γ) P) (t : ℝ≥0) :
    IsPoissonProcess (fun ω => ((η ω).map fun a => a - (t : ℝ)).restrict (Ici 0))
      (homogeneousIntensity γ) P := by
  have h := (hη.map (measurable_sub_const (t : ℝ))).restrict
    (measurableSet_Ici (a := (0 : ℝ)))
  rw [homogeneousIntensity_map_sub_restrict] at h
  exact h

/-- A homogeneous Poisson process is stationary: the shifted process has the same
distribution (Last–Penrose §7.1). -/
theorem IsPoissonProcess.map_shift_of_homogeneous
    -- USER-INPUT: `η` is a homogeneous Poisson process of rate `γ`; LP §7.1
    (hη : IsPoissonProcess η (homogeneousIntensity γ) P) (t : ℝ≥0) :
    P.map (fun ω => ((η ω).map fun a => a - (t : ℝ)).restrict (Ici 0)) = P.map η := by
  exact (hη.shift_of_homogeneous t).map_eq_map hη

/-- **The first arrival time is exponential.** For a homogeneous Poisson process of rate `γ`,
`P(η[0, t] = 0) = e^{-γ t}`: the first point lies beyond `t` with probability `e^{-γ t}`
(Last–Penrose, proof of Theorem 7.2). -/
theorem IsPoissonProcess.measure_apply_Icc_eq_zero_of_homogeneous
    -- USER-INPUT: `η` is a homogeneous Poisson process of rate `γ`; LP §7.1
    (hη : IsPoissonProcess η (homogeneousIntensity γ) P) (t : ℝ≥0) :
    P {ω | η ω (Icc 0 (t : ℝ)) = 0} = ENNReal.ofReal (Real.exp (-(γ * t))) := by
  rw [hη.measure_apply_eq_zero measurableSet_Icc, homogeneousIntensity_Icc γ (s := 0) le_rfl,
    sub_zero, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, expNeg_coe, NNReal.coe_mul]

end Homogeneous

end StatLean.TimeSeries.PointProcess
