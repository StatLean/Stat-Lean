import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import StatLean.TimeSeries.PointProcess.Poisson.LaplaceFunctional

/-!
# Second moments of a Poisson process

For a Poisson process `η` with intensity measure `λ` and measurable sets `B₁, B₂`:
$$ \mathbf E[\eta(B_1)\,\eta(B_2)] \;=\; \lambda(B_1\cap B_2) + \lambda(B_1)\,\lambda(B_2), $$
so that `Cov(η(B₁), η(B₂)) = λ(B₁ ∩ B₂)` when `λ(B₁), λ(B₂) < ∞` (Last–Penrose
Exercise 3.11) and `Var(η(B)) = λ(B)`. More generally, for measurable `u, v ≥ 0`,
$$ \mathbf E\Bigl[\int u\,d\eta \int v\,d\eta\Bigr]
   \;=\; \int u\,v\,d\lambda + \int u\,d\lambda \int v\,d\lambda . $$

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §3.4, Exercise 3.11; the product
formula is equation (4.26) of §4.4, the case `m = 2` of the factorial moment formulas of that
section. (`LP §3.4 Exercise 3.11; §4.4 (4.26)`.)

**Proof formalization notes.**
* The set version follows from the definition: `η(B₁ ∩ B₂)`, `η(B₁ \ B₂)`, `η(B₂ \ B₁)` are
  independent Poisson random variables, and the second moment of `Po(γ)` is `γ + γ²`, also for
  `γ = ∞`. The version for functions follows by bilinearity and monotone convergence. No
  assumption on the intensity measure is needed.
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}
  {η : Ω → Measure X} {Λ : Measure X} {P : Measure Ω}

private lemma measurable_mul_fun {α : Type*} {_ : MeasurableSpace α} {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a * g a :=
  hf.mul hg

private lemma measurable_add_fun {α : Type*} {_ : MeasurableSpace α} {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a + g a :=
  hf.add hg

/-- The second moment of the number of points: `E[η(B)²] = Λ(B) + Λ(B)²`. -/
theorem IsPoissonProcess.lintegral_apply_sq
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P) {B : Set X} (hB : MeasurableSet B) :
    ∫⁻ ω, η ω B ^ 2 ∂P = Λ B + Λ B ^ 2 := by
  rw [← lintegral_sq_ePoissonMeasure]
  exact (hη.hasLaw_apply B hB).lintegral_comp (f := fun x => x ^ 2)
    (measurable_id.pow_const 2).aemeasurable

/-- Counts of disjoint sets are uncorrelated: `E[η(B₁) η(B₂)] = Λ(B₁) Λ(B₂)`. -/
theorem IsPoissonProcess.lintegral_apply_mul_apply_of_disjoint
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Exercise 3.11
    (hη : IsPoissonProcess η Λ P) {B₁ B₂ : Set X}
    -- USER-INPUT: `B₁` and `B₂` are disjoint measurable sets; LP Def 3.1 (ii)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hdisj : Disjoint B₁ B₂) :
    ∫⁻ ω, η ω B₁ * η ω B₂ ∂P = Λ B₁ * Λ B₂ := by
  have hd : Pairwise (Function.onFun Disjoint ![B₁, B₂]) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hij | exact hdisj | exact hdisj.symm
  have hm : ∀ i, MeasurableSet (![B₁, B₂] i) := fun i => by
    fin_cases i
    exacts [hB₁, hB₂]
  have hind : IndepFun (fun ω => η ω B₁) (fun ω => η ω B₂) P :=
    (hη.isCompletelyIndependent 2 ![B₁, B₂] hm hd).indepFun (i := 0) (j := 1) (by decide)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hη.isPointProcess.measurable_apply hB₁).aemeasurable
    (hη.isPointProcess.measurable_apply hB₂).aemeasurable hind,
    hη.lintegral_apply hB₁, hη.lintegral_apply hB₂]

/-- The mixed second moment of the counts of a Poisson process:
`E[η(B₁) η(B₂)] = Λ(B₁ ∩ B₂) + Λ(B₁) Λ(B₂)` (Last–Penrose Exercise 3.11). -/
theorem IsPoissonProcess.lintegral_apply_mul_apply
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Exercise 3.11
    (hη : IsPoissonProcess η Λ P) {B₁ B₂ : Set X}
    -- USER-INPUT: `B₁` and `B₂` are measurable; LP Exercise 3.11
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    ∫⁻ ω, η ω B₁ * η ω B₂ ∂P = Λ (B₁ ∩ B₂) + Λ B₁ * Λ B₂ := by
  have hm : ∀ {A : Set X}, MeasurableSet A → Measurable fun ω => η ω A :=
    fun hA => hη.isPointProcess.measurable_apply hA
  have h12 : MeasurableSet (B₁ \ B₂) := hB₁.diff hB₂
  have hi : MeasurableSet (B₁ ∩ B₂) := hB₁.inter hB₂
  have h21 : MeasurableSet (B₂ \ B₁) := hB₂.diff hB₁
  have hsplit : ∀ μ : Measure X, μ B₁ = μ (B₁ \ B₂) + μ (B₁ ∩ B₂) ∧
      μ B₂ = μ (B₁ ∩ B₂) + μ (B₂ \ B₁) := by
    intro μ
    refine ⟨(measure_sdiff_add_inter _ hB₂).symm, ?_⟩
    rw [add_comm, Set.inter_comm]
    exact (measure_sdiff_add_inter _ hB₁).symm
  have hpt : ∀ ω, η ω B₁ * η ω B₂ =
      ((η ω (B₁ \ B₂) * η ω (B₁ ∩ B₂) + η ω (B₁ \ B₂) * η ω (B₂ \ B₁)) +
        η ω (B₁ ∩ B₂) ^ 2) + η ω (B₁ ∩ B₂) * η ω (B₂ \ B₁) := by
    intro ω
    rw [(hsplit (η ω)).1, (hsplit (η ω)).2]
    ring
  have d1 : Disjoint (B₁ \ B₂) (B₁ ∩ B₂) :=
    Disjoint.mono_right Set.inter_subset_right disjoint_sdiff_self_left
  have d2 : Disjoint (B₁ \ B₂) (B₂ \ B₁) := disjoint_sdiff_sdiff
  have d3 : Disjoint (B₁ ∩ B₂) (B₂ \ B₁) :=
    Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right
  rw [lintegral_congr hpt,
    lintegral_add_left (measurable_add_fun (measurable_add_fun
      (measurable_mul_fun (hm h12) (hm hi)) (measurable_mul_fun (hm h12) (hm h21)))
      ((hm hi).pow_const 2)),
    lintegral_add_left (measurable_add_fun
      (measurable_mul_fun (hm h12) (hm hi)) (measurable_mul_fun (hm h12) (hm h21))),
    lintegral_add_left (measurable_mul_fun (hm h12) (hm hi)),
    hη.lintegral_apply_mul_apply_of_disjoint h12 hi d1,
    hη.lintegral_apply_mul_apply_of_disjoint h12 h21 d2,
    hη.lintegral_apply_sq hi,
    hη.lintegral_apply_mul_apply_of_disjoint hi h21 d3,
    (hsplit Λ).1, (hsplit Λ).2]
  ring

/-- The identity `E[(∫ u dη)(∫ v dη)] = ∫ u v dΛ + (∫ u dΛ)(∫ v dΛ)` for one pair `(u, v)`. -/
private def MomentEq (η : Ω → Measure X) (Λ : Measure X) (P : Measure Ω) (u v : X → ℝ≥0∞) :
    Prop :=
  ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * (∫⁻ x, v x ∂(η ω)) ∂P =
    ∫⁻ x, u x * v x ∂Λ + (∫⁻ x, u x ∂Λ) * ∫⁻ x, v x ∂Λ

private lemma momentEq_comm {u v : X → ℝ≥0∞} (h : MomentEq η Λ P u v) :
    MomentEq η Λ P v u := by
  unfold MomentEq at *
  rw [lintegral_congr fun ω => mul_comm (∫⁻ x, v x ∂(η ω)) (∫⁻ x, u x ∂(η ω)),
    lintegral_congr fun x => mul_comm (v x) (u x), mul_comm (∫⁻ x, v x ∂Λ)]
  exact h

private lemma momentEq_add (hη : IsPointProcess η) {f g v : X → ℝ≥0∞} (hf : Measurable f)
    (hv : Measurable v) (h1 : MomentEq η Λ P f v)
    (h2 : MomentEq η Λ P g v) : MomentEq η Λ P (f + g) v := by
  unfold MomentEq at *
  simp only [Pi.add_apply]
  have e : ∀ ω, (∫⁻ x, f x + g x ∂(η ω)) * (∫⁻ x, v x ∂(η ω)) =
      (∫⁻ x, f x ∂(η ω)) * (∫⁻ x, v x ∂(η ω)) + (∫⁻ x, g x ∂(η ω)) * (∫⁻ x, v x ∂(η ω)) :=
    fun ω => by rw [lintegral_add_left hf, add_mul]
  rw [lintegral_congr e,
    lintegral_add_left
      (measurable_mul_fun (hη.measurable_lintegral hf) (hη.measurable_lintegral hv)), h1, h2]
  simp_rw [add_mul]
  rw [lintegral_add_left (measurable_mul_fun hf hv), lintegral_add_left hf]
  ring

private lemma momentEq_iSup (hη : IsPointProcess η) {f : ℕ → X → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hmono : Monotone f) {v : X → ℝ≥0∞} (hv : Measurable v)
    (h : ∀ n, MomentEq η Λ P (f n) v) : MomentEq η Λ P (fun x => ⨆ n, f n x) v := by
  unfold MomentEq at *
  have e1 : ∀ ω, (∫⁻ x, ⨆ n, f n x ∂(η ω)) * (∫⁻ x, v x ∂(η ω)) =
      ⨆ n, (∫⁻ x, f n x ∂(η ω)) * (∫⁻ x, v x ∂(η ω)) :=
    fun ω => by rw [lintegral_iSup hf hmono, ENNReal.iSup_mul]
  have hm1 : Monotone fun n => ∫⁻ x, f n x * v x ∂Λ := fun m n hmn =>
    lintegral_mono fun x => mul_le_mul_left (hmono hmn x) _
  have hm2 : Monotone fun n => (∫⁻ x, f n x ∂Λ) * ∫⁻ x, v x ∂Λ := fun m n hmn =>
    mul_le_mul_left (lintegral_mono fun x => hmono hmn x) _
  rw [lintegral_congr e1,
    lintegral_iSup (fun n => measurable_mul_fun (hη.measurable_lintegral (hf n))
        (hη.measurable_lintegral hv))
      fun m n hmn ω => mul_le_mul_left (lintegral_mono fun x => hmono hmn x) _]
  simp_rw [h]
  rw [← ENNReal.iSup_add_iSup_of_monotone hm1 hm2]
  simp_rw [ENNReal.iSup_mul]
  rw [lintegral_iSup (fun n => measurable_mul_fun (hf n) hv)
      fun m n hmn x => mul_le_mul_left (hmono hmn x) _,
    lintegral_iSup hf hmono, ENNReal.iSup_mul]

private lemma momentEq_indicator (hη : IsPoissonProcess η Λ P) (c d : ℝ≥0∞) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MomentEq η Λ P (s.indicator fun _ => c) (t.indicator fun _ => d) := by
  unfold MomentEq
  have hpt : ∀ x, s.indicator (fun _ => c) x * t.indicator (fun _ => d) x =
      (s ∩ t).indicator (fun _ => c * d) x := by
    intro x
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]
  have hω : ∀ ω, (∫⁻ x, s.indicator (fun _ => c) x ∂(η ω)) *
      (∫⁻ x, t.indicator (fun _ => d) x ∂(η ω)) = (c * d) * (η ω s * η ω t) := by
    intro ω
    rw [lintegral_indicator_const hs, lintegral_indicator_const ht]
    ring
  rw [lintegral_congr hω, lintegral_const_mul _ (measurable_mul_fun
      (hη.isPointProcess.measurable_apply hs) (hη.isPointProcess.measurable_apply ht)),
    hη.lintegral_apply_mul_apply hs ht,
    lintegral_congr hpt, lintegral_indicator_const (hs.inter ht), lintegral_indicator_const hs,
    lintegral_indicator_const ht]
  ring

/-- The mixed second moment of integrals with respect to a Poisson process:
`E[(∫ u dη)(∫ v dη)] = ∫ u v dΛ + (∫ u dΛ)(∫ v dΛ)` for measurable `u, v ≥ 0`. -/
theorem IsPoissonProcess.lintegral_lintegral_mul_lintegral
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP §4.4
    (hη : IsPoissonProcess η Λ P) {u v : X → ℝ≥0∞}
    -- USER-INPUT: `u` and `v` are measurable
    (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * (∫⁻ x, v x ∂(η ω)) ∂P =
      ∫⁻ x, u x * v x ∂Λ + (∫⁻ x, u x ∂Λ) * ∫⁻ x, v x ∂Λ := by
  have hpp := hη.isPointProcess
  have step1 : ∀ (c : ℝ≥0∞) {s : Set X}, MeasurableSet s → ∀ {w : X → ℝ≥0∞}, Measurable w →
      MomentEq η Λ P (s.indicator fun _ => c) w := by
    intro c s hs w hw
    have hcs : Measurable (s.indicator fun _ => c) := measurable_const.indicator hs
    refine Measurable.ennreal_induction (motive := fun w => MomentEq η Λ P _ w) ?_ ?_ ?_ hw
    · intro d t ht
      exact momentEq_indicator hη c d hs ht
    · intro f g _ hf _ h1 h2
      exact momentEq_comm (momentEq_add hpp hf hcs (momentEq_comm h1) (momentEq_comm h2))
    · intro f hf hmono h
      exact momentEq_comm (momentEq_iSup hpp hf hmono hcs fun n => momentEq_comm (h n))
  have step2 : MomentEq η Λ P u v := by
    refine Measurable.ennreal_induction (motive := fun w => MomentEq η Λ P w v) ?_ ?_ ?_ hu
    · intro c s hs
      exact step1 c hs hv
    · intro f g _ hf _ h1 h2
      exact momentEq_add hpp hf hv h1 h2
    · intro f hf hmono h
      exact momentEq_iSup hpp hf hmono hv h
  exact step2

/-- The second moment of an integral with respect to a Poisson process:
`E[(∫ u dη)²] = ∫ u² dΛ + (∫ u dΛ)²`. -/
theorem IsPoissonProcess.lintegral_lintegral_sq
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP §4.4
    (hη : IsPoissonProcess η Λ P) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP §4.4
    (hu : Measurable u) :
    ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) ^ 2 ∂P = ∫⁻ x, u x ^ 2 ∂Λ + (∫⁻ x, u x ∂Λ) ^ 2 := by
  simp only [sq]
  exact hη.lintegral_lintegral_mul_lintegral hu hu

/-- The number of points of a Poisson process in a set of finite intensity has mean `Λ(B)`. -/
theorem IsPoissonProcess.integral_toReal_apply
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P) {B : Set X}
    -- USER-INPUT: `B` is measurable with `Λ(B) < ∞`; LP Def 3.1
    (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞) : ∫ ω, (η ω B).toReal ∂P = (Λ B).toReal := by
  rw [integral_toReal (hη.isPointProcess.measurable_apply hB).aemeasurable
    (hη.ae_apply_lt_top hB hΛB), hη.lintegral_apply hB]

/-- The number of points of a Poisson process in a set of finite intensity is square
integrable. -/
theorem IsPoissonProcess.memLp_two_toReal_apply
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P) {B : Set X}
    -- USER-INPUT: `B` is measurable with `Λ(B) < ∞`; LP Def 3.1
    (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞) : MemLp (fun ω => (η ω B).toReal) 2 P := by
  have hm := hη.isPointProcess.measurable_apply hB
  rw [memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable]
  have h := integrable_toReal_of_lintegral_ne_top (hm.pow_const 2).aemeasurable
    (by
      rw [hη.lintegral_apply_sq hB]
      exact ENNReal.add_ne_top.2 ⟨hΛB, ENNReal.pow_ne_top hΛB⟩)
  simpa only [ENNReal.toReal_pow] using h

/-- The variance of the number of points of a Poisson process: `Var(η(B)) = Λ(B)`. -/
theorem IsPoissonProcess.variance_toReal_apply
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P) {B : Set X} (hB : MeasurableSet B)
    -- USER-INPUT: `Λ(B) < ∞`
    (hΛB : Λ B ≠ ∞) : Var[fun ω => (η ω B).toReal; P] = (Λ B).toReal := by
  have hP := hη.isProbabilityMeasure
  have hm := hη.isPointProcess.measurable_apply hB
  have hsq : ∫ ω, (η ω B).toReal ^ 2 ∂P = (Λ B + Λ B ^ 2).toReal := by
    simp_rw [← ENNReal.toReal_pow]
    rw [← hη.lintegral_apply_sq hB]
    exact integral_toReal (hm.pow_const 2).aemeasurable
      ((hη.ae_apply_lt_top hB hΛB).mono fun ω hω => ENNReal.pow_lt_top hω)
  rw [variance_eq_sub (hη.memLp_two_toReal_apply hB hΛB)]
  simp only [Pi.pow_apply]
  rw [hsq, hη.integral_toReal_apply hB hΛB, ENNReal.toReal_add hΛB (ENNReal.pow_ne_top hΛB),
    ENNReal.toReal_pow]
  ring

/-- **Last–Penrose Exercise 3.11.** For a Poisson process `η` and measurable sets `B₁`, `B₂` of
finite intensity, `Cov(η(B₁), η(B₂)) = Λ(B₁ ∩ B₂)`. -/
theorem IsPoissonProcess.covariance_toReal_apply
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Exercise 3.11
    (hη : IsPoissonProcess η Λ P) {B₁ B₂ : Set X}
    -- USER-INPUT: `B₁` and `B₂` are measurable; LP Exercise 3.11
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    -- USER-INPUT: `Λ(B₁) < ∞` and `Λ(B₂) < ∞`; LP Exercise 3.11
    (hΛB₁ : Λ B₁ ≠ ∞) (hΛB₂ : Λ B₂ ≠ ∞) :
    cov[fun ω => (η ω B₁).toReal, fun ω => (η ω B₂).toReal; P] = (Λ (B₁ ∩ B₂)).toReal := by
  have hP := hη.isProbabilityMeasure
  have hm₁ := hη.isPointProcess.measurable_apply hB₁
  have hm₂ := hη.isPointProcess.measurable_apply hB₂
  have hi : Λ (B₁ ∩ B₂) ≠ ∞ :=
    ((measure_mono Set.inter_subset_left).trans_lt hΛB₁.lt_top).ne
  have hprod : ∫ ω, (η ω B₁).toReal * (η ω B₂).toReal ∂P =
      (Λ (B₁ ∩ B₂) + Λ B₁ * Λ B₂).toReal := by
    simp_rw [← ENNReal.toReal_mul]
    rw [← hη.lintegral_apply_mul_apply hB₁ hB₂]
    exact integral_toReal (measurable_mul_fun hm₁ hm₂).aemeasurable
      (((hη.ae_apply_lt_top hB₁ hΛB₁).and (hη.ae_apply_lt_top hB₂ hΛB₂)).mono
        fun ω hω => ENNReal.mul_lt_top hω.1 hω.2)
  rw [covariance_eq_sub (hη.memLp_two_toReal_apply hB₁ hΛB₁)
    (hη.memLp_two_toReal_apply hB₂ hΛB₂)]
  simp only [Pi.mul_apply]
  rw [hprod, hη.integral_toReal_apply hB₁ hΛB₁, hη.integral_toReal_apply hB₂ hΛB₂,
    ENNReal.toReal_add hi (ENNReal.mul_ne_top hΛB₁ hΛB₂), ENNReal.toReal_mul]
  ring

end StatLean.TimeSeries.PointProcess
