import StatLean.ExperimentalDesign.SurveySampling.RootBudget
import StatLean.ExperimentalDesign.SurveySampling.ThinSamples

/-!
# Affine comparison and experiments omitting one unit

The affine competitor may choose an intercept and a coefficient vector
separately on each supported sample. The design can be described either
by the observed set or by the omitted label. We relate these descriptions
while keeping observability and unbiasedness throughout the box.
-/

/-!
## Estimating a total when one unit is left out

Represent the observation by the omitted index and all the other responses.
The design is an arbitrary probability law on that index. This section gives the
convexity and reflection arguments on the symmetric unit box. A rule may have
different affine coefficients on each observation set.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission

open RootRisk

noncomputable section

variable {U : Type*}

/-- A rule is evaluated on a population and the index left out. -/
abbrev Rule (U : Type*) := (U → ℝ) → U → ℝ

/-- The coordinate at the omitted index cannot affect the answer. -/
def Visible (T : Rule U) : Prop :=
  ∀ i y z, (∀ j, j ≠ i → y j = z j) → T y i = T z i

/-- A population in the symmetric unit box. -/
def Bounded (y : U → ℝ) : Prop := ∀ i, |y i| ≤ 1

variable [Fintype U]

/-- One affine function for each possible omission, on the box. -/
def Affine (T : Rule U) : Prop :=
  ∀ i, ∃ a : ℝ, ∃ b : U → ℝ, ∀ y, Bounded y → T y i = a + ∑ j, b j * y j

/-- Feasibility for a law with full support on omissions. -/
def Feasible (D : PMF U) (T : Rule U) (B : ℝ) : Prop :=
  Visible T ∧ ∀ y, Bounded y → Meets D (T y) (populationTotal y) B

/-- Negating the population negates the report. -/
def Reflects (T : Rule U) : Prop := ∀ y i, T (-y) i = -T y i

/-- Odd part of each response function. -/
def reflection (T : Rule U) : Rule U := fun y i => (T y i - T (-y) i) / 2

variable {D : PMF U} {B : ℝ} {T : Rule U}

omit [Fintype U] in
lemma reflection_odd (T : Rule U) : Reflects (reflection T) := by
  intro y i
  simp only [reflection, neg_neg]
  ring

omit [Fintype U] in
lemma Bounded.negate {y : U → ℝ} (h : Bounded y) : Bounded (-y) := by
  intro i
  simpa only [Pi.neg_apply, abs_neg] using h i

/-- Enforcing sign symmetry preserves any worst squared error budget. -/
lemma Feasible.reflect (ht : Feasible D T B) : Feasible D (reflection T) B := by
  refine ⟨?_, fun y hy => ?_⟩
  · intro i y z h
    have hn : ∀ j, j ≠ i → (-y) j = (-z) j := fun j hj => congrArg Neg.neg (h j hj)
    simp only [reflection, ht.1 i y z h, ht.1 i _ _ hn]
  have hp := ht.2 y hy
  have hn := ht.2 _ hy.negate
  have he : populationTotal (-y) = -populationTotal y := by
    simp [populationTotal]
  rw [he] at hn
  constructor
  · change pmfExpect D (fun i => (T y i - T (-y) i) / 2) = populationTotal y
    simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    rw [pmfExpect_smul, pmfExpect_sub, hp.1, hn.1]
    ring
  let L := fun (a b : ℝ) => (a - b) ^ 2
  calc
    _ ≤ pmfExpect D (fun i => (1 / 2 : ℝ) *
        (L (T y i) (populationTotal y) + L (T (-y) i) (-populationTotal y))) := by
      apply pmfExpect_mono
      intro i
      dsimp only [L, reflection]
      nlinarith only [sq_nonneg (T y i + T (-y) i)]
    _ ≤ B := by
      rw [pmfExpect_smul, pmfExpect_add]
      dsimp only [L]
      linarith only [hp.2, hn.2]

lemma Affine.reflect (ha : Affine T) : Affine (reflection T) := by
  intro i
  obtain ⟨a, b, h⟩ := ha i
  refine ⟨0, b, fun y hy => ?_⟩
  simp only [reflection, h y hy, h _ hy.negate, Pi.neg_apply, mul_neg, sum_neg_distrib]
  ring

private lemma commute {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF X) (Q : PMF Y)
    (f : X → Y → ℝ) :
    pmfExpect P (fun x => pmfExpect Q (f x)) =
      pmfExpect Q (fun y => pmfExpect P fun x => f x y) := by
  simp only [pmfExpect, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma jensen {A : Type*} [Fintype A] (P : PMF A) (f : A → ℝ) (t : ℝ) :
    (pmfExpect P f - t) ^ 2 ≤ pmfExpect P (fun i => (f i - t) ^ 2) := by
  let a := pmfExpect P f
  have h : pmfExpect P (fun i => 2 * (a - t) * f i + (t ^ 2 - a ^ 2)) ≤
      pmfExpect P (fun i => (f i - t) ^ 2) := by
    apply pmfExpect_mono
    intro i
    nlinarith only [sq_nonneg (f i - a)]
  rw [pmfExpect_add, pmfExpect_smul, pmfExpect_const] at h
  dsimp only [a] at h
  linarith only [h]

variable {A : Type*} [Fintype A]

/-- Average after the observation, over any fixed auxiliary probability law. -/
def average (P : PMF A) (f : A → Rule U) : Rule U :=
  fun y i => pmfExpect P (fun a => f a y i)

/-- Averaging feasible rules preserves observability, the mean and the risk bound. -/
lemma feasible_average (P : PMF A) (f : A → Rule U) (h : ∀ a, Feasible D (f a) B) :
    Feasible D (average P f) B := by
  refine ⟨?_, fun y hy => ?_⟩
  · intro i y z he
    unfold average
    exact congrArg (pmfExpect P) (funext fun a => (h a).1 i y z he)
  constructor
  · unfold average
    rw [commute D P (fun i a => f a y i)]
    simp only [fun a => ((h a).2 y hy).1, pmfExpect_const]
  calc
    _ ≤ pmfExpect D (fun i => pmfExpect P (fun a =>
        (f a y i - populationTotal y) ^ 2)) := by
      apply pmfExpect_mono
      exact fun i => jensen P (fun a => f a y i) _
    _ ≤ B := by
      rw [commute D P (fun i a => (f a y i - populationTotal y) ^ 2)]
      exact (pmfExpect_mono P (g := fun _ => B) (fun a => ((h a).2 y hy).2)).trans_eq
        (pmfExpect_const P B)

lemma affine_average (P : PMF A) (f : A → Rule U) (h : ∀ a, Affine (f a)) :
    Affine (average P f) := by
  intro i
  choose c b hc using fun a => h a i
  refine ⟨pmfExpect P c, fun j => pmfExpect P (fun a => b a j), fun y hy => ?_⟩
  simp only [average, fun a => hc a y hy, pmfExpect_add]
  rw [pmfExpect_sum _ _ (fun j a => b a j * y j)]
  apply congrArg (pmfExpect P c + ·)
  exact sum_congr rfl fun j _ => by
    simpa only [mul_comm (y j)] using pmfExpect_smul P (y j) (fun a => b a j)

omit [Fintype U] in
lemma reflects_average (P : PMF A) (f : A → Rule U) (h : ∀ a, Reflects (f a)) :
    Reflects (average P f) := by
  intro y i
  simp only [average, fun a => h a y i, pmfExpect, mul_neg, sum_neg_distrib]

end

end StatLean.ExperimentalDesign.Omission

/-!
## Invariance for an arbitrary law on the omitted unit

All relabelings preserving the omission probabilities are allowed. Averaging
over this finite family does not assume the original estimator is invariant.
For an affine competitor, reflection also eliminates the intercepts.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U] {D : PMF U} {B : ℝ} {T : Rule U}

/-- A change of labels preserving the probability of every omitted unit. -/
abbrev Symmetry (D : PMF U) := {σ : Equiv.Perm U // ∀ i, D (σ i) = D i}

/-- A symmetric rule agrees under simultaneous relabeling of observations. -/
def Invariant (D : PMF U) (T : Rule U) : Prop :=
  ∀ σ : Equiv.Perm U, (∀ i, D (σ i) = D i) → ∀ y i, T (y ∘ σ) i = T y (σ i)

/-- Express a decision in the original coordinates after changing labels. -/
def relabel (σ : Equiv.Perm U) (T : Rule U) : Rule U :=
  fun y i => T (y ∘ σ) (σ.symm i)

omit [DecidableEq U] in
private lemma unchanged (σ : Symmetry D) (f : U → ℝ) :
    pmfExpect D (fun i => f (σ.val.symm i)) = pmfExpect D f := by
  unfold pmfExpect
  rw [← Equiv.sum_comp σ.val (fun i => (D i).toReal * f (σ.val.symm i))]
  simp only [σ.property, Equiv.symm_apply_apply]

omit [DecidableEq U] in
lemma Feasible.relabelled (ht : Feasible D T B) (σ : Symmetry D) :
    Feasible D (relabel σ.val T) B := by
  refine ⟨?_, fun y hy => ?_⟩
  · intro i y z h
    apply ht.1
    intro j hj
    exact h _ (fun he => hj (σ.val.eq_symm_apply.mpr he))
  obtain ⟨hm, hr⟩ := ht.2 (y ∘ σ.val) (fun i => hy (σ.val i))
  have he : populationTotal (y ∘ σ.val) = populationTotal y := Equiv.sum_comp σ.val y
  rw [he] at hm hr
  exact ⟨(unchanged σ (T (y ∘ σ.val))).trans hm,
    (unchanged σ (fun i => (T (y ∘ σ.val) i - populationTotal y) ^ 2)).trans_le hr⟩

omit [DecidableEq U] in
private lemma affine_relabel (ha : Affine T) (σ : Equiv.Perm U) :
    Affine (relabel σ T) := by
  intro i
  obtain ⟨a, b, h⟩ := ha (σ.symm i)
  refine ⟨a, b ∘ σ.symm, fun y hy => ?_⟩
  rw [relabel, h (y ∘ σ) (fun j => hy (σ j))]
  rw [← Equiv.sum_comp σ (fun j => (b ∘ σ.symm) j * y j)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

omit [Fintype U] [DecidableEq U] in
private lemma reflects_relabel (ho : Reflects T) (σ : Equiv.Perm U) :
    Reflects (relabel σ T) := by
  intro y i
  exact ho (y ∘ σ) _

/-- Composition by a fixed permutation preserving the omission law. -/
private def leftShift (τ : Equiv.Perm U) (hτ : ∀ i, D (τ i) = D i) :
    Equiv.Perm (Symmetry D) where
  toFun σ := ⟨σ.val.trans τ, fun j => (hτ _).trans (σ.property j)⟩
  invFun σ := ⟨σ.val.trans τ.symm, fun j => by
    change D (τ.symm (σ.val j)) = D j
    rw [← hτ (τ.symm _), Equiv.apply_symm_apply, σ.property]⟩
  left_inv σ := by
    apply Subtype.ext
    ext i
    exact τ.symm_apply_apply (σ.val i)
  right_inv σ := by
    apply Subtype.ext
    ext i
    exact τ.apply_symm_apply (σ.val i)

private lemma invariant_average [Nonempty (Symmetry D)] (T : Rule U) :
    Invariant D (average (PMF.uniform (Symmetry D)) (fun σ => relabel σ.val T)) := by
  intro τ ht y i
  unfold average
  rw [pmfExpect_uniformOfFintype, pmfExpect_uniformOfFintype,
    ← Equiv.sum_comp (leftShift τ ht)
      (fun σ : Symmetry D => relabel σ.val T y (τ i))]
  congr 1
  apply sum_congr rfl
  intro σ _
  change T ((y ∘ τ) ∘ σ.val) (σ.val.symm i) =
    T (y ∘ (σ.val.trans τ)) (σ.val.symm (τ.symm (τ i)))
  rw [Equiv.symm_apply_apply]
  rfl

omit [DecidableEq U] in
/-- One can simultaneously impose reflection and design symmetry and retain
any feasible risk budget. This reduction also preserves the affine class. -/
theorem symmetrize (ht : Feasible D T B) :
    ∃ R, Feasible D R B ∧ Reflects R ∧ Invariant D R ∧ (Affine T → Affine R) := by
  classical
  let : Nonempty (Symmetry D) := ⟨⟨Equiv.refl _, fun _ => rfl⟩⟩
  let P := PMF.uniform (Symmetry D)
  let f := fun σ : Symmetry D => relabel σ.val (reflection T)
  exact ⟨average P f, feasible_average P f (fun σ => ht.reflect.relabelled σ),
    reflects_average P f (fun σ => reflects_relabel (reflection_odd T) σ.val),
    invariant_average _, fun ha => affine_average P f (fun σ => affine_relabel ha.reflect σ.val)⟩

/-- An indicator population used to identify one coefficient. -/
def unitVector (j : U) : U → ℝ := fun k => if k = j then 1 else 0

omit [Fintype U] in
lemma unit_bounded (j : U) : Bounded (unitVector j) := by
  intro k
  unfold unitVector
  split <;> norm_num

omit [Fintype U] [DecidableEq U] in
lemma Reflects.zero (ho : Reflects T) (i : U) : T 0 i = 0 := by
  have h := ho 0 i
  rw [neg_zero] at h
  linarith

omit [Fintype U] in
lemma coefficient_diag (ho : Reflects T) (hv : Visible T) (i : U) :
    T (unitVector i) i = 0 := by
  rw [← ho.zero i]
  exact hv _ _ _ fun j hj => by simp [unitVector, hj]

omit [Fintype U] in
lemma Invariant.column (hi : Invariant D T) (σ : Equiv.Perm U)
    (hσ : ∀ i, D (σ i) = D i) (i j : U) :
    T (unitVector (σ j)) (σ i) = T (unitVector j) i := by
  rw [← hi σ hσ]
  have e : unitVector (σ j) ∘ σ = unitVector j := by
    funext k
    simp [unitVector]
  rw [e]

/-- On the unit box the affine rule is recovered from the unit columns. -/
lemma expand (ha : Affine T) (ho : Reflects T) (i : U) {y : U → ℝ} (hy : Bounded y) :
    T y i = ∑ j, T (unitVector j) i * y j := by
  obtain ⟨a, b, h⟩ := ha i
  have hz := h 0 (by intro j; simp)
  have ha0 : a = 0 := by simpa [ho.zero] using hz.symm
  have hb (j : U) : T (unitVector j) i = b j := by
    rw [h _ (unit_bounded _)]
    simp [unitVector, ha0]
  simp only [h y hy, hb, ha0, zero_add]

end

end StatLean.ExperimentalDesign.Omission

/-!
## Omission probabilities as a fixed-size survey design

The sample identifies the omitted unit. Hence finite rules indexed by that
unit can be interpreted as sample-observable estimators with the very same
mean and squared error at each population.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission

open RootRisk

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Possible for a design-unbiased rule that is affine on each supported sample.
The estimator may use a different intercept and slope vector on each one. -/
def AffineBox (P : SamplingDesign U) (B : ℝ) : Prop :=
  ∃ T, IsUnbiasedSurveyTotal P 0 1 T ∧
    (∀ y, Bounded y → surveyRisk P T y ≤ B) ∧
    ∀ s ∈ P.support, ∃ a : ℝ, ∃ b : U → ℝ, ∀ y, Bounded y → T y s = a + ∑ j, b j * y j

/-- All units except the one indicated. -/
def panel (i : U) : Finset U := univ.erase i

/-- Choose one unit to omit, then observe the remaining units. -/
def experiment (D : PMF U) : SamplingDesign U := D.map panel

lemma mem_panel {i j : U} : j ∈ panel i ↔ j ≠ i := by simp [panel]

lemma panel_injective : Function.Injective (panel : U → Finset U) := by
  intro i j he
  by_contra hn
  have h := mem_panel.mpr hn
  rw [← he] at h
  exact mem_panel.mp h rfl

/-- The omission model always takes a fixed number of distinct units. -/
lemma size (D : PMF U) {s : Finset U} (hs : s ∈ (experiment D).support) :
    s.card = Fintype.card U - 1 := by
  obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  simp [panel]

variable [Nonempty U]

/-- A rule indexed by the omitted person is evaluated by decoding the sample. -/
def lift (T : Rule U) (y : U → ℝ) (s : Finset U) : ℝ := T y (Function.invFun panel s)

lemma lift_apply (T : Rule U) (y : U → ℝ) (i : U) :
    lift T y (panel i) = T y i := by
  rw [lift, Function.leftInverse_invFun panel_injective]

variable {D : PMF U} {B : ℝ} {T : Rule U}

lemma lift_observable (D : PMF U) (hv : Visible T) :
    IsSampleObservable (experiment D) (lift T) := by
  intro s hs y z h
  obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  rw [lift_apply, lift_apply]
  exact hv i y z fun j hj => h j (mem_panel.mpr hj)

lemma lift_meets {y : U → ℝ} (h : Meets D (T y) (populationTotal y) B) :
    Meets (experiment D) (lift T y) (populationTotal y) B := by
  simpa only [Meets, experiment, pmfExpect_map, lift_apply] using h

omit [Fintype U] [DecidableEq U] [Nonempty U] in
lemma bounded_iff (y : U → ℝ) :
    (∀ i, |y i - (0 : U → ℝ) i| ≤ (1 : U → ℝ) i) ↔ Bounded y := by
  simp [Bounded]

lemma Feasible.lifted (ht : Feasible D T B) :
    IsUnbiasedSurveyTotal (experiment D) 0 1 (lift T) ∧
    ∀ y, Bounded y → surveyRisk (experiment D) (lift T) y ≤ B := by
  exact ⟨⟨lift_observable D ht.1, fun y hy =>
    (lift_meets (ht.2 y ((bounded_iff y).mp hy))).1⟩,
    fun y hy => (lift_meets (ht.2 y hy)).2⟩

omit [Nonempty U] in
private lemma recover (hd : ∀ i, i ∈ D.support)
    {R : (U → ℝ) → Finset U → ℝ} (hu : IsUnbiasedSurveyTotal (experiment D) 0 1 R)
    (hr : ∀ y, Bounded y → surveyRisk (experiment D) R y ≤ B) :
    Feasible D (fun y i => R y (panel i)) B := by
  have hs (i) : panel i ∈ (experiment D).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨i, hd i, rfl⟩
  refine ⟨fun i y z h => hu.1 _ (hs i) y z (fun j hj => h j (mem_panel.mp hj)), ?_⟩
  intro y hy
  have hm := hu.2 y ((bounded_iff y).mpr hy)
  have hb := hr y hy
  rw [experiment, pmfExpect_map] at hm
  rw [surveyRisk, experiment, pmfExpect_map] at hb
  exact ⟨hm, hb⟩

/-- Risk feasibility in the ordinary design and the omission model agree. -/
theorem box_iff (hd : ∀ i, i ∈ D.support) :
    BoxBudget (experiment D) 0 1 B ↔ ∃ T, Feasible D T B := by
  constructor
  · rintro ⟨R, h, hb⟩
    exact ⟨_, recover hd h (fun y hy => hb y ((bounded_iff y).mpr hy))⟩
  rintro ⟨T, ht⟩
  exact ⟨_, ht.lifted.1, fun y hy => ht.lifted.2 y ((bounded_iff y).mp hy)⟩

/-- The equivalence also holds with the samplewise affine restriction. -/
theorem affine_iff (hd : ∀ i, i ∈ D.support) :
    AffineBox (experiment D) B ↔ ∃ T, Feasible D T B ∧ Affine T := by
  constructor
  · rintro ⟨R, h, hb, ha⟩
    refine ⟨_, recover hd h hb, fun i => ha (panel i) ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨i, hd i, rfl⟩
  rintro ⟨T, ht, ha⟩
  exact ⟨_, ht.lifted.1, ht.lifted.2, fun s _ => ha (Function.invFun panel s)⟩

/-- An observable table need only be verified on sign populations. -/
lemma of_signs (hv : Visible T)
    (h : ∀ y : U → ℝ, (∀ i, y i = 1 ∨ y i = -1) → Meets D (T y) (populationTotal y) B) :
    BoxBudget (experiment D) 0 1 B := by
  apply (box_iff_table _ _ _ (fun _ => zero_le_one) _).mpr
  refine ⟨fun x => lift T (surveyVertex 0 1 x), ?_, fun x => lift_meets (h _ ?_)⟩
  · exact fun s hs x z he => lift_observable D hv s hs _ _ he
  intro i
  cases hx : x i <;> simp [surveyVertex, hx]

end

end StatLean.ExperimentalDesign.Omission

/-!
## When a nonlinear advantage is impossible

The estimand is the total on the symmetric unit box. Every estimator is
unbiased on that whole box. If distinct samples overlap in at most two
positions, replacing an unrestricted estimator by a linear one preserves
any feasible upper risk bound.
-/

open Finset

namespace StatLean.ExperimentalDesign.Omission

open RootRisk ThinSamples

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Strict separation of the two attainable risk sets by a positive gap. -/
def Advantage (P : SamplingDesign U) : Prop :=
  ∃ a b : ℝ, a < b ∧ BoxBudget P 0 1 a ∧ ∀ c, AffineBox P c → b ≤ c

omit [DecidableEq U] in
/-- Affine feasibility implies unrestricted feasibility. -/
lemma forget_affine {P : SamplingDesign U} {B : ℝ} (h : AffineBox P B) :
    BoxBudget P 0 1 B := by
  obtain ⟨T, ht, hr, _⟩ := h
  exact ⟨T, ht, fun y hy => hr y ((bounded_iff y).mp hy)⟩

/-- The support may contain samples of different sizes. Only intersections
between distinct positive-probability samples enter the condition. -/
theorem small_intersections (P : SamplingDesign U)
    (h : ∀ s ∈ P.support, ∀ t ∈ P.support, s ≠ t → (s ∩ t).card ≤ 2)
    (B : ℝ) : BoxBudget P 0 1 B ↔ AffineBox P B := by
  classical
  refine ⟨?_, forget_affine⟩
  rintro ⟨T, hu, hr⟩
  let S : P.support → Finset U := Subtype.val
  let w : P.support → ℝ := fun s => (P s.val).toReal
  let F : P.support → (U → ℝ) → ℝ := fun s y => T y s.val
  have ho : Reads S F := fun s y z => hu.1 s.val s.property y z
  have hi : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 2 :=
    fun i j hij => h i.val i.property j.val j.property (fun e => hij (Subtype.ext e))
  have hw (i : P.support) : 0 < w i :=
    ENNReal.toReal_pos ((P.mem_support_iff i.val).mp i.property) (P.apply_ne_top _)
  have exp (f : Finset U → ℝ) :
      pmfExpect P f = ∑ i : P.support, w i * f i.val := by
    refine sum_congr_set P.support (fun s => (P s).toReal * f s)
      (fun i => w i * f i.val) (fun _ _ => rfl) ?_
    intro s hs
    rw [((P.apply_eq_zero_iff _).mpr hs), ENNReal.toReal_zero, zero_mul]
  have signs (X : Finset U) : Bounded (bit X) := by
    intro i
    by_cases he : i ∈ X <;> simp [bit, he]
  have tot (X : Finset U) : target (fun _ => 1) X = populationTotal (bit X) := by
    simp [target, populationTotal]
  have ht (X : Finset U) : ∑ i, w i * F i (bit X) = target (fun _ => 1) X := by
    rw [tot]
    dsimp only [F]
    rw [← exp (T (bit X))]
    exact hu.2 _ ((bounded_iff _).mpr (signs X))
  have hb (X : Finset U) : ∑ i, w i * (F i (bit X) - target (fun _ => 1) X) ^ 2 ≤ B := by
    have hh := hr _ ((bounded_iff _).mpr (signs X))
    rw [surveyRisk, exp] at hh
    rw [tot]
    exact hh
  obtain ⟨q, _, hq, _, hx, hB, _⟩ := box_replacement ho hi hw ht hb
  let R := fun (y : U → ℝ) (s : Finset U) =>
    if hs : s ∈ P.support then linear (q ⟨s, hs⟩) y else 0
  have eq (y) (i : P.support) : R y i.val = linear (q i) y := by
    exact dite_eq_left i.property
  have he (y : U → ℝ) : linear (fun _ => 1) y = populationTotal y := by
    simp [linear, populationTotal]
  refine ⟨R, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs y z hz
    simp only [R, hs, ↓reduceDIte]
    exact hq ⟨s, hs⟩ y z hz
  · intro y _
    rw [exp, ← he, ← hx y]
    exact sum_congr rfl fun i _ => by rw [eq]
  · intro y hy
    rw [surveyRisk, exp, ← he]
    simp only [eq]
    exact hB y hy
  intro s hs
  refine ⟨0, q ⟨s, hs⟩, fun y _ => ?_⟩
  exact (eq y ⟨s, hs⟩).trans (zero_add _).symm

/-- A strict gain needs a common triple in two distinct possible samples. -/
lemma Advantage.overlap {P : SamplingDesign U} (h : Advantage P) :
    ∃ s ∈ P.support, ∃ t ∈ P.support, s ≠ t ∧ 3 ≤ (s ∩ t).card := by
  by_contra! hn
  obtain ⟨a, b, hab, ha, hb⟩ := h
  apply hab.not_ge
  refine hb a ((small_intersections _ ?_ _).mp ha)
  intro s hs t ht he
  exact Nat.le_of_lt_succ (hn s hs t ht he)

omit [DecidableEq U] in
/-- A fixed-size sample permitting strict improvement needs at least four
observations and must leave at least one person unobserved. -/
lemma Advantage.size {P : SamplingDesign U} (h : Advantage P) {n : ℕ}
    (hs : ∀ s ∈ P.support, s.card = n) : 4 ≤ n ∧ n < Fintype.card U := by
  classical
  obtain ⟨a, ha, b, hb, hne, ht⟩ := h.overlap
  have ea := hs a ha
  have eb := hs b hb
  constructor
  · by_contra! hn
    have ex : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ey : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (ex.symm.trans ey)
  · by_contra! hn
    have ex : a = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, ea]; exact hn)
    have ey : b = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, eb]; exact hn)
    exact hne (ex.trans ey.symm)

end

end StatLean.ExperimentalDesign.Omission
