import StatLean.ExperimentalDesign.ForMathlib.PMFSupport
import StatLean.ExperimentalDesign.SurveySampling.VarianceTables

/-!
# Which observations reduce the bias of a variance report?

The response vector is fixed. We estimate the design variance of the
Horvitz--Thompson total using any real function of the sample and observed
responses. An interval for the bias must work for the whole response box.

Aronow and Samii (2013), Section 2, Proposition 1 gives the missing-pair
bias formula. Harshaw, Middleton and Sävje (arXiv:2112.01709v3, Proposition 1)
characterize unbiased estimability of a quadratic form. We use the former
formula and the variance-bias API to compare positive achievable widths.
-/

/-!
## Observation sets can change the optimal variance-bias width

Four subdivided arms have centre 8, inner vertices 0 to 3 and leaves 4 to 7.
Only the eight edges of this tree are missing pairs. Both designs sample
every nonedge with positive probability. The second also allows four sets
of size four and has a strictly smaller optimal width. For arbitrary designs
with this same graph a single appropriate four-element observation suffices.

The lower bound pairs two finite lists of populations. Every possible sample
sees the same multiset of responses on both lists. No polynomial, continuity
or symmetry restriction is placed on the competing rule.
-/

open Finset

namespace StatLean.ExperimentalDesign
namespace ObservationWidth

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The bias fits into a prescribed interval on the centred unit box. -/
def Fits (D : SamplingDesign U) (a b : ℝ) : Prop :=
  ∃ T, IsSampleObservable D T ∧ ∀ y : U → ℝ, (∀ i, |y i| ≤ 1) →
    htVarianceBias D T y ∈ Set.Icc a b

/-- All achievable widths of containing intervals, allowing translation. -/
def widths (D : SamplingDesign U) : Set ℝ :=
  {w | ∃ a b, Fits D a b ∧ w = b - a}

/-- A correction achievable in expectation by some observable rule. -/
def Available (D : SamplingDesign U) (f : (U → ℝ) → ℝ) : Prop :=
  ∃ R, IsSampleObservable D R ∧ ∀ y, pmfExpect D (R y) = f y

variable {D : SamplingDesign U} {f g : (U → ℝ) → ℝ}

omit [DecidableEq U] in
/-- The sum of two observable corrections in expectation is available. -/
lemma available_add (hf : Available D f) (hg : Available D g) :
    Available D (fun y => f y + g y) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, k⟩ := hg
  refine ⟨fun y s => F y s + G y s, ?_, ?_⟩
  · exact fun s hs y z he => congrArg₂ (· + ·) (hF s hs y z he) (hG s hs y z he)
  intro y
  rw [pmfExpect_add, h, k]

omit [DecidableEq U] in
/-- Real multiples of available corrections are available. -/
lemma available_mul (r : ℝ) (hf : Available D f) :
    Available D (fun y => r * f y) := by
  obtain ⟨F, hF, h⟩ := hf
  refine ⟨fun y s => r * F y s, ?_, fun y => ?_⟩
  · exact fun s hs y z he => congrArg (r * ·) (hF s hs y z he)
  rw [pmfExpect_smul, h]

omit [DecidableEq U] in
/-- A term using just one supported panel can be rescaled by its mass. -/
lemma available_single (s : Finset U) (hs : s ∈ D.support)
    (h : ∀ y z, (∀ i ∈ s, y i = z i) → f y = f z) : Available D f := by
  classical
  have p := ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s)
  refine ⟨fun y t => if s = t then f y / (D s).toReal else 0, ?_, fun y => ?_⟩
  · intro t _ y z hy
    by_cases e : s = t
    · subst t
      simp only [h y z hy]
    simp only [ite_eq_right e]
  simpa [pmfExpect, mul_ite] using mul_div_cancel₀ (f y) p.ne'

private lemma meets_of_available (hp : ∀ i, 0 < inclusionProb D i)
    (hf : Available D f) (r : ℝ)
    (h : ∀ y : U → ℝ, (∀ i, |y i| ≤ 1) → |missingPairSum D y + f y| ≤ r) :
    Fits D (-r) r := by
  obtain ⟨R, hR, hr⟩ := hf
  refine ⟨fun y s => htVarianceEstimate D 0 y s + R y s, ?_, ?_⟩
  · intro s hs y z hy
    exact congrArg₂ (· + ·) (isSampleObservable_htVarianceEstimate D 0 s hs y z hy)
      (hR s hs y z hy)
  intro y hy
  have hb := htVarianceBias_estimate D 0 y hp
  rw [sub_zero, htVarianceBias] at hb
  rw [htVarianceBias, pmfExpect_add, hr, add_sub_right_comm, hb]
  exact abs_le.mp (h y hy)

section Certificate

variable {A : Type*}

/-- Move the sum over a list of possibly repeated populations through expectation. -/
lemma expect_list (D : PMF A) [Fintype A] {X : Type*}
    (F : X → A → ℝ) (l : List X) :
    (l.map (fun x => pmfExpect D (F x))).sum =
      pmfExpect D (fun s => (l.map (fun x => F x s)).sum) := by
  induction l with
  | nil => simp [pmfExpect_const]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, pmfExpect_add, ih]

omit [Fintype U] in
private lemma equal_projection {l : List A} {P Q : A → U → ℤ}
    (s : List U) {v : Finset U} (hv : v ⊆ s.toFinset) (hs : v ∈ D.support)
    (he : List.Perm (l.map (fun x => s.map (P x))) (l.map (fun x => s.map (Q x))))
    (R : (U → ℝ) → Finset U → ℝ) (hR : IsSampleObservable D R) :
    (l.map (fun x => R (fun i => (P x i : ℝ)) v)).sum =
    (l.map (fun x => R (fun i => (Q x i : ℝ)) v)).sum := by
  classical
  let k : List ℤ → ℝ := fun ys =>
    if h : ∃ y : U → ℤ, s.map y = ys then
      R (fun i => (h.choose i : ℝ)) v else 0
  have hk (z : U → ℤ) : k (s.map z) = R (fun i => (z i : ℝ)) v := by
    have e : ∃ y : U → ℤ, s.map y = s.map z := ⟨z, rfl⟩
    dsimp only [k]
    rw [dite_eq_left e]
    apply hR _ hs
    intro i hi
    exact congrArg Int.cast (List.map_eq_map_iff.mp e.choose_spec i (List.mem_toFinset.mp (hv hi)))
  have hh := (he.map k).sum_eq
  simpa only [List.map_map, Function.comp_def, hk] using hh

private lemma sum_difference_le (l : List A) (x y v w : A → ℝ) (b : ℝ)
    (h : ∀ i ∈ l, x i - y i + v i - w i ≤ b) :
    (l.map (fun i => x i - y i)).sum + (l.map v).sum - (l.map w).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h1, h2]
/-- A bias certificate can retain an arbitrary additional mean correction
without assuming it is observable on the common design. -/
lemma bias_list_adjusted (hp : ∀ i, 0 < inclusionProb D i) (l : List A)
    (P Q : A → U → ℤ)
    (hbox : ∀ x ∈ l, ∀ i, |(P x i : ℝ)| ≤ 1 ∧ |(Q x i : ℝ)| ≤ 1)
    (he : ∀ s ∈ D.support, ∃ t : List U, s ⊆ t.toFinset ∧
      List.Perm (l.map (fun x => t.map (P x))) (l.map (fun x => t.map (Q x))))
    {a b : ℝ} (F : (U → ℝ) → ℝ) {T : (U → ℝ) → Finset U → ℝ}
    (hT : IsSampleObservable D T)
    (ht : ∀ y : U → ℝ, (∀ i, |y i| ≤ 1) → htVarianceBias D T y + F y ∈ Set.Icc a b) :
    (l.map (fun x => missingPairSum D (fun i => P x i) + F (fun i => P x i) -
      (missingPairSum D (fun i => Q x i) + F (fun i => Q x i)))).sum ≤ l.length * (b - a) := by
  let R := fun y s => T y s - htVarianceEstimate D 0 y s
  have hR : IsSampleObservable D R :=
    fun s hs y z hy => congrArg₂ (· - ·) (hT s hs y z hy)
      (isSampleObservable_htVarianceEstimate D 0 s hs y z hy)
  let v (x : A) := fun i => (P x i : ℝ)
  let w (x : A) := fun i => (Q x i : ℝ)
  have hr : (l.map (fun x => pmfExpect D (R (v x)))).sum =
      (l.map (fun x => pmfExpect D (R (w x)))).sum := by
    rw [expect_list D (fun x => R (v x)), expect_list D (fun x => R (w x))]
    apply pmfExpect_congr_on_support
    intro s hs
    obtain ⟨t, ht, h⟩ := he s hs
    exact equal_projection t ht hs h R hR
  have hb (y : U → ℝ) :
      htVarianceBias D T y + F y = missingPairSum D y + F y + pmfExpect D (R y) := by
    have h := htVarianceBias_estimate D 0 y hp
    unfold R
    rw [sub_zero, htVarianceBias] at h
    rw [htVarianceBias, pmfExpect_sub, ← h]
    ring
  have bound (x : A) (hx : x ∈ l) :
      missingPairSum D (v x) + F (v x) - (missingPairSum D (w x) + F (w x)) +
        pmfExpect D (R (v x)) - pmfExpect D (R (w x)) ≤ b - a := by
    have h1 := (ht (v x) (fun i => (hbox x hx i).1)).2
    have h2 := (ht (w x) (fun i => (hbox x hx i).2)).1
    rw [hb] at h1 h2
    linarith only [h1, h2]
  have h := sum_difference_le l (fun x => missingPairSum D (v x) + F (v x))
    (fun x => missingPairSum D (w x) + F (w x)) (fun x => pmfExpect D (R (v x)))
    (fun x => pmfExpect D (R (w x))) (b - a) bound
  rw [hr, add_sub_cancel_right] at h
  exact h

/-- Equal projected response multisets remove every observable correction
from an averaged bias difference, yielding an unrestricted lower bound. -/
theorem bias_list_bound (hp : ∀ i, 0 < inclusionProb D i) (l : List A)
    (P Q : A → U → ℤ)
    (hbox : ∀ x ∈ l, ∀ i, |(P x i : ℝ)| ≤ 1 ∧ |(Q x i : ℝ)| ≤ 1)
    (he : ∀ s ∈ D.support, ∃ t : List U, s ⊆ t.toFinset ∧
      List.Perm (l.map (fun x => t.map (P x))) (l.map (fun x => t.map (Q x))))
    {a b : ℝ} (hf : Fits D a b) :
    (l.map (fun x => missingPairSum D (fun i => P x i) -
      missingPairSum D (fun i => Q x i))).sum ≤ l.length * (b - a) := by
  obtain ⟨T, hT, ht⟩ := hf
  simpa only [add_zero] using
    bias_list_adjusted hp l P Q hbox he (a := a) (b := b) (fun _ => 0) hT (by simpa using ht)

end Certificate

/-- The four inner units, their four leaves, and the center, in this order. -/
abbrev Site := Fin 9

/-- All observable pairs in the example, with one ordering per pair. -/
private def pairs : List (List Site) :=
  [[0, 1], [0, 2], [0, 3], [0, 5], [0, 6], [0, 7], [1, 2],
    [1, 3], [1, 4], [1, 6], [1, 7], [2, 3], [2, 4], [2, 5],
    [2, 7], [3, 4], [3, 5], [3, 6], [4, 5], [4, 6], [4, 7],
    [4, 8], [5, 6], [5, 7], [5, 8], [6, 7], [6, 8], [7, 8]]

/-- Four added observations with one leaf and three inner vertices. -/
private def quartets : List (List Site) :=
  [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 3, 6], [0, 1, 2, 7]]

/-- Two candidate supports before passing from lists to sets. -/
private def panels (b : Bool) : List (List Site) :=
  if b then pairs ++ quartets else pairs

/-- The support of the corresponding uniform design. -/
private def pool (b : Bool) : Finset (Finset Site) :=
  ((panels b).map List.toFinset).toFinset

private lemma populated (b : Bool) : (pool b).Nonempty := by
  refine ⟨{0, 1}, ?_⟩
  cases b <;> decide +kernel

/-- The pair-only design and the design that adds four panels. -/
noncomputable def treeDesign (b : Bool) : SamplingDesign Site :=
  PMF.uniformOn (pool b) (populated b)

private lemma support (b : Bool) (s : Finset Site) :
    s ∈ (treeDesign b).support ↔ ∃ t ∈ panels b, List.toFinset t = s := by
  rw [treeDesign, PMF.mem_support_uniformOn_iff]
  simp [pool]

/-- Eight missing unordered pairs form a subdivided star. -/
def blocked (i j : Site) : Prop :=
  (i.val < 4 ∧ (j.val = 8 ∨ j.val = i.val + 4)) ∨
  (j.val < 4 ∧ (i.val = 8 ∨ i.val = j.val + 4))

local instance (i j : Site) : Decidable (blocked i j) := by unfold blocked; infer_instance

private lemma incidence :
    ∀ (b : Bool) (i j : Site), (∃ t ∈ panels b, i ∈ t ∧ j ∈ t) ↔ ¬blocked i j := by
  decide +kernel

/-- A nonzero joint probability is equivalent to support on a containing panel. -/
lemma pair_supported (D : SamplingDesign U) (i j : U) :
    pairInclusionProb D i j ≠ 0 ↔ ∃ s ∈ D.support, i ∈ s ∧ j ∈ s := by
  constructor
  · intro h
    by_contra ha
    apply h
    rw [pairInclusionProb, ← pmfExpect_const D 0]
    apply pmfExpect_congr_on_support
    intro s hs
    by_cases he : i ∈ s
    · have hj : j ∉ s := fun hj => ha ⟨s, hs, he, hj⟩
      simp [inclusionIndicator, hj]
    simp [inclusionIndicator, he]
  rintro ⟨s, hs, hi, hj⟩
  have hp : 0 < (D s).toReal :=
    ENNReal.toReal_pos ((D.mem_support_iff s).mp hs) (D.apply_ne_top s)
  let F := fun t => (D t).toReal * (inclusionIndicator i t * inclusionIndicator j t)
  have nonneg (t) (_ : t ∈ (univ : Finset (Finset U))) : 0 ≤ F t := by
    unfold F inclusionIndicator
    split_ifs <;> simp
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (single_le_sum nonneg (mem_univ s))
  simpa [F, inclusionIndicator, hi, hj] using hp

/-- The zero joint-inclusion pattern is exactly the same for both designs. -/
lemma tree_missing (b : Bool) (i j : Site) :
    pairInclusionProb (treeDesign b) i j = 0 ↔ blocked i j := by
  apply not_iff_not.mp
  rw [← ne_eq, pair_supported, ← incidence b]
  constructor
  · rintro ⟨s, hs, hi, hj⟩
    obtain ⟨t, ht, rfl⟩ := (support b s).mp hs
    exact ⟨t, ht, List.mem_toFinset.mp hi, List.mem_toFinset.mp hj⟩
  rintro ⟨t, ht, hi, hj⟩
  exact ⟨t.toFinset, (support b _).mpr ⟨t, ht, rfl⟩,
    List.mem_toFinset.mpr hi, List.mem_toFinset.mpr hj⟩

/-- There are no unseen units. -/
lemma tree_positive (b : Bool) (i : Site) : 0 < inclusionProb (treeDesign b) i := by
  apply lt_of_le_of_ne (inclusionProb_nonneg _ _)
  intro he
  have hn : ¬blocked i i := by unfold blocked; omega
  exact hn ((tree_missing _ i i).mp ((pairInclusionProb_self _ _).trans he.symm))

/-- Raw ordered-pair expression, over either the integers or the reals. -/
def score {R : Type*} [CommRing R] (y : Site → R) : R :=
  2 * (y 8 * (y 0 + y 1 + y 2 + y 3) +
    (y 0 * y 4 + y 1 * y 5 + y 2 * y 6 + y 3 * y 7))

/-- Four arm signs followed by a choice at the central vertex. -/
private abbrev Atom := ℤ × ℤ × ℤ × ℤ × ℤ

/-- Eight rows with an odd number of plus signs on the arms. -/
private def odd : List Atom :=
  [(1, -1, -1, -1, -1), (-1, 1, -1, -1, -1), (-1, -1, 1, -1, -1), (1, 1, 1, -1, 1),
    (-1, -1, -1, 1, -1), (1, 1, -1, 1, 1), (1, -1, 1, 1, 1), (-1, 1, 1, 1, 1)]

/-- Eight further rows with even parity and a possible zero at the center. -/
private def even : List Atom :=
  [(-1, -1, -1, -1, -1), (1, 1, -1, -1, 0), (1, -1, 1, -1, 0), (-1, 1, 1, -1, 0),
    (1, -1, -1, 1, 0), (-1, 1, -1, 1, 0), (-1, -1, 1, 1, 0), (1, 1, 1, 1, 1)]

/-- Rows used to certify the lower bound for each choice of support. -/
private def atoms (b : Bool) := if b then odd ++ even else odd

/-- The two populations used for one row differ on the leaves and center. -/
private def values (d : ℤ) (x : Atom) (i : Site) : ℤ :=
  match i.val with
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | 3 => x.2.2.2.1
  | 4 => d * x.1
  | 5 => d * x.2.1
  | 6 => d * x.2.2.1
  | 7 => d * x.2.2.2.1
  | _ => d * x.2.2.2.2

private lemma within_box :
    ∀ (b : Bool), ∀ x ∈ atoms b, ∀ i : Site, |values 1 x i| ≤ 1 ∧ |values (-1) x i| ≤ 1 := by
  decide +kernel

private lemma separation :
    ∀ b : Bool, ((atoms b).map (fun x => score (values 1 x) - score (values (-1) x))).sum =
      (atoms b).length * (if b then 22 else 24 : ℤ) := by
  decide +kernel

/-- Even panels and the set of leaves with the center. -/
private def neutral : List (List Site) :=
  [[4, 5, 6, 7], [0, 1, 6, 7], [0, 5, 2, 7], [4, 1, 2, 7],
   [0, 5, 6, 3], [4, 1, 6, 3], [4, 5, 2, 3], [0, 1, 2, 3],
   [4, 5, 6, 7, 8]]

/-- The eight ordered lists specify sets, independent of the order of observation. -/
def decisive : List (List Site) :=
  [[0, 5, 6, 7], [4, 1, 6, 7], [4, 5, 2, 7], [0, 1, 2, 7],
   [4, 5, 6, 3], [0, 1, 6, 3], [0, 5, 2, 3], [4, 1, 2, 3]]

/-- At least one panel sees three inner and one outer vertex, or one inner
and three outer vertices, using a different arm for each vertex. -/
def HasDecisivePanel (D : SamplingDesign Site) : Prop :=
  ∃ s ∈ D.support, ∃ t ∈ decisive, t.toFinset ⊆ s

/-- Observation sets sufficient for comparing the projected lists. -/
private def cover (b : Bool) := if b then neutral ++ decisive else neutral

private lemma proper :
    ∀ t ∈ decisive, ∀ i ∈ t, ∃ u ∈ neutral, ∀ k ∈ t, k ≠ i → k ∈ u := by
  decide +kernel

private lemma mixed_projection :
    ∀ b : Bool, ∀ s ∈ cover b,
      List.Perm ((atoms b).map (fun x => s.map (values 1 x)))
        ((atoms b).map (fun x => s.map (values (-1) x))) := by
  decide +kernel

variable {P : SamplingDesign Site}

/-- The absent-pair graph here has no missing diagonal entries. -/
lemma star_positive
    (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j) (i : Site) :
    0 < inclusionProb P i := by
  apply lt_of_le_of_ne (inclusionProb_nonneg _ _)
  intro he
  have hn : ¬blocked i i := by unfold blocked; omega
  exact hn ((h i i).mp ((pairInclusionProb_self _ _).trans he.symm))

/-- The bias of the canonical report depends only on the eight absent pairs. -/
lemma star_score
    (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j) (y : Site → ℝ) :
    missingPairSum P y = score y := by
  simp only [missingPairSum, h]
  norm_num [Site, Fin.sum_univ_succ, blocked, score]
  ring

private lemma inside_cover
    (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j)
    (s : Finset Site) (hs : s ∈ P.support) :
    ∃ t ∈ cover true, s ⊆ t.toFinset := by
  have forbidden (i j : Site) (hb : blocked i j) (hi : i ∈ s) (hj : j ∈ s) : False :=
    (pair_supported P i j).mpr ⟨s, hs, hi, hj⟩ ((h i j).mpr hb)
  by_cases hc : (8 : Site) ∈ s
  · refine ⟨[4, 5, 6, 7, 8], by decide, ?_⟩
    intro i hi
    fin_cases i
    · exact (forbidden 0 8 (by decide) hi hc).elim
    · exact (forbidden 1 8 (by decide) hi hc).elim
    · exact (forbidden 2 8 (by decide) hi hc).elim
    · exact (forbidden 3 8 (by decide) hi hc).elim
    all_goals decide
  let pick (i j : Site) := if i ∈ s then i else j
  let t := [pick 0 4, pick 1 5, pick 2 6, pick 3 7]
  have ht : t ∈ cover true := by
    unfold t pick
    split_ifs <;> decide
  refine ⟨t, ht, ?_⟩
  have left (i j : Site) (he : i ∈ s) : i = pick i j := by simp [pick, he]
  have right (i j : Site) (hb : blocked i j) (he : j ∈ s) : j = pick i j := by
    have hi : i ∉ s := fun r => forbidden i j hb r he
    simp [pick, hi]
  intro i hi
  apply List.mem_toFinset.mpr
  simp only [t, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases i
  · exact Or.inl (left 0 4 hi)
  · exact Or.inr (Or.inl (left 1 5 hi))
  · exact Or.inr (Or.inr (Or.inl (left 2 6 hi)))
  · exact Or.inr (Or.inr (Or.inr (left 3 7 hi)))
  · exact Or.inl (right 0 4 (by decide) hi)
  · exact Or.inr (Or.inl (right 1 5 (by decide) hi))
  · exact Or.inr (Or.inr (Or.inl (right 2 6 (by decide) hi)))
  · exact Or.inr (Or.inr (Or.inr (right 3 7 (by decide) hi)))
  exact (hc hi).elim

private lemma choose_cover
    (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j) (b : Bool)
    (hb : HasDecisivePanel P ↔ b = true) (s : Finset Site) (hs : s ∈ P.support) :
    ∃ t ∈ cover b, s ⊆ t.toFinset := by
  cases b
  case true => exact inside_cover h s hs
  obtain ⟨t, ht, ht'⟩ := inside_cover h s hs
  simp only [cover, ite_true, List.mem_append] at ht
  rcases ht with hn | hd
  · exact ⟨t, hn, ht'⟩
  have hn : ¬t.toFinset ⊆ s := fun e => Bool.false_ne_true (hb.mp ⟨s, hs, t, hd, e⟩)
  obtain ⟨i, hi, he⟩ := Finset.not_subset.mp hn
  obtain ⟨u, hu, hf⟩ := proper t hd i (List.mem_toFinset.mp hi)
  refine ⟨u, hu, ?_⟩
  intro k hk
  have hki : k ≠ i := fun e => he (e ▸ hk)
  exact List.mem_toFinset.mpr (hf k (List.mem_toFinset.mp (ht' hk)) hki)

/-- Lower bound against every rule for every design with the specified missing pairs. -/
lemma star_lower
    (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j) (b : Bool)
    (hb : HasDecisivePanel P ↔ b = true) {u v : ℝ} (hf : Fits P u v) :
    (if b then 22 else 24 : ℝ) ≤ v - u := by
  have hl := bias_list_bound (star_positive h) (atoms b) (values 1) (values (-1))
    (fun x hx i => by exact_mod_cast within_box b x hx i)
    (fun s hs => by
      obtain ⟨t, ht, hsub⟩ := choose_cover h b hb s hs
      exact ⟨t, hsub, mixed_projection b t ht⟩) hf
  have cast (y : Site → ℤ) : missingPairSum P (fun i => y i) = ((score y : ℤ) : ℝ) := by
    rw [star_score h]
    simp [score]
  have he (l : List Atom) :
      (l.map (fun x => missingPairSum P (fun i => values 1 x i) -
        missingPairSum P (fun i => values (-1) x i))).sum =
      (((l.map (fun x => score (values 1 x) - score (values (-1) x))).sum : ℤ) : ℝ) := by
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_sub]
      rw [cast, cast]
  rw [he, separation] at hl
  have hn : (0 : ℝ) < (atoms b).length := by
    cases b <;> norm_num [atoms, odd, even]
  cases b <;> push_cast at hl <;> exact le_of_mul_le_mul_left hl hn

/-- A quadratic correction which only uses co-observable products. -/
noncomputable def basic (y : Site → ℝ) : ℝ :=
  (-1 / 2) * (y 0 * y 5 + y 0 * y 6 + y 0 * y 7 +
    y 1 * y 4 + y 1 * y 6 + y 1 * y 7 +
    y 2 * y 4 + y 2 * y 5 + y 2 * y 7 +
    y 3 * y 4 + y 3 * y 5 + y 3 * y 6)

/-- The quadratic correction is available under every design with this graph. -/
lemma available_basic (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j) :
    Available P basic := by
  have prod (i j : Site) (hn : ¬blocked i j) : Available P (fun y => y i * y j) := by
    have hp : pairInclusionProb P i j ≠ 0 := fun e => hn ((h i j).mp e)
    obtain ⟨s, hs, hi, hj⟩ := (pair_supported P i j).mp hp
    apply available_single s hs
    intro y z hy
    rw [hy i hi, hy j hj]
  unfold basic
  apply available_mul
  refine available_add ?_ (prod 3 6 (by decide))
  refine available_add ?_ (prod 3 5 (by decide))
  refine available_add ?_ (prod 3 4 (by decide))
  refine available_add ?_ (prod 2 7 (by decide))
  refine available_add ?_ (prod 2 5 (by decide))
  refine available_add ?_ (prod 2 4 (by decide))
  refine available_add ?_ (prod 1 7 (by decide))
  refine available_add ?_ (prod 1 6 (by decide))
  refine available_add ?_ (prod 1 4 (by decide))
  refine available_add ?_ (prod 0 7 (by decide))
  refine available_add ?_ (prod 0 6 (by decide))
  exact prod 0 5 (by decide)

/-- The additional term uses all four responses of a decisive panel. -/
noncomputable def monomial (l : List Site) (y : Site → ℝ) : ℝ := (l.map y).prod

private lemma available_panel {s : Finset Site} {l : List Site} (hs : s ∈ P.support)
    (hl : l.toFinset ⊆ s) : Available P (monomial l) := by
  apply available_single s hs
  intro y z hy
  exact congrArg List.prod
    (List.map_eq_map_iff.mpr fun i hi => hy i (hl (List.mem_toFinset.mpr hi)))

/-- Coefficient of one arm including its possible cubic correction. -/
private noncomputable def row (k x y z t : ℝ) : ℝ := 2 * x - (y + z + t) / 2 + k * (y * z * t)

/-- An endpoint of the response interval. -/
private def endpt (x : ℝ) := x = 1 ∨ x = -1

private lemma endpoint_step {x : ℝ} (hx : |x| ≤ 1) (f : ℝ → ℝ) (d : ℝ)
    (he : 2 * f x = (1 + x) * f 1 + (1 - x) * f (-1))
    (hh : ∀ y, endpt y → |f y| ≤ d) : |f x| ≤ d := by
  have h₁ := abs_le.mp (hh 1 (Or.inl rfl))
  have h₂ := abs_le.mp (hh (-1) (Or.inr rfl))
  have a : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have b : 0 ≤ 1 - x := sub_nonneg.mpr (abs_le.mp hx).2
  apply abs_le.mpr
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_left h₁.1 a, mul_le_mul_of_nonneg_left h₂.1 b]
  linarith only [he, mul_le_mul_of_nonneg_left h₁.2 a, mul_le_mul_of_nonneg_left h₂.2 b]


/-- Residual bias after using the available products of observed responses. -/
private noncomputable def quad (k : ℝ) (rev : Bool) (g p q r s x y z t : ℝ) : ℝ :=
  (if rev then 0 else 2 * (x + y + z + t) * g) +
    ((if rev then 2 * g else 0) + row k x y z t) * p +
    ((if rev then 2 * g else 0) + row 0 y x z t) * q +
    ((if rev then 2 * g else 0) + row 0 z x y t) * r +
    ((if rev then 2 * g else 0) + row 0 t x y z) * s

/-- A bound obtained by maximizing over four coordinates of the response. -/
private noncomputable def totalAbs (k : ℝ) (rev : Bool) (g x y z t : ℝ) : ℝ :=
  |if rev then 0 else 2 * (x + y + z + t) * g| +
    |(if rev then 2 * g else 0) + row k x y z t| +
    |(if rev then 2 * g else 0) + row 0 y x z t| +
    |(if rev then 2 * g else 0) + row 0 z x y t| +
    |(if rev then 2 * g else 0) + row 0 t x y z|

private lemma plain_signs {g x y z t : ℝ} (hg : endpt g) (hx : endpt x) (hy : endpt y)
    (hz : endpt z) (ht : endpt t) : totalAbs 0 false g x y z t ≤ 12 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    rcases ht with rfl | rfl <;> rcases hg with rfl | rfl <;> norm_num [totalAbs, row]

private lemma front_signs {g x y z t : ℝ} (hg : endpt g) (hx : endpt x) (hy : endpt y)
    (hz : endpt z) (ht : endpt t) : totalAbs 1 false g x y z t ≤ 11 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    rcases ht with rfl | rfl <;> rcases hg with rfl | rfl <;> norm_num [totalAbs, row]

private lemma back_signs {g x y z t : ℝ} (hg : endpt g) (hx : endpt x) (hy : endpt y)
    (hz : endpt z) (ht : endpt t) : totalAbs 1 true g x y z t ≤ 11 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    rcases ht with rfl | rfl <;> rcases hg with rfl | rfl <;> norm_num [totalAbs, row]

private lemma quad_bound (k : ℝ) (rev : Bool) (d : ℝ)
    (hv : ∀ {g x y z t}, endpt g → endpt x → endpt y → endpt z → endpt t →
      totalAbs k rev g x y z t ≤ d)
    {g p q r s x y z t : ℝ}
    (hg : |g| ≤ 1) (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (ht : |t| ≤ 1) :
    |quad k rev g p q r s x y z t| ≤ d := by
  apply endpoint_step hg (fun u => quad k rev u p q r s x y z t) d
    (by cases rev <;> simp only [quad, Bool.false_eq_true, ite_false, ite_true, row] <;> ring)
  intro a ha
  let F := quad k rev a p q r s
  apply endpoint_step hx (fun u => F u y z t) d (by unfold F quad row; split_ifs <;> ring)
  intro i hi
  apply endpoint_step hy (fun u => F i u z t) d (by unfold F quad row; split_ifs <;> ring)
  intro j hj
  apply endpoint_step hz (fun u => F i j u t) d (by unfold F quad row; split_ifs <;> ring)
  intro l hl
  apply endpoint_step ht (fun u => F i j l u) d (by unfold F quad row; split_ifs <;> ring)
  intro w hw
  have hm (c v : ℝ) (h : |v| ≤ 1) : |c * v| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) h
  have add (c v : ℝ) (h : |v| ≤ 1) {b d : ℝ} (he : |b| ≤ d) :
      |b + c * v| ≤ d + |c| :=
    (abs_add_le _ _).trans (add_le_add he (hm c v h))
  unfold F quad
  apply le_trans _ (hv ha hi hj hl hw)
  unfold totalAbs
  exact add _ _ hs (add _ _ hr (add _ _ hq (add _ _ hp le_rfl)))

/-- The pair correction alone gives radius twelve on the full box. -/
lemma unaugmented (y : Site → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    |score y + basic y| ≤ 12 := by
  have e : score y + basic y =
      quad 0 false (y 8) (y 4) (y 5) (y 6) (y 7) (y 0) (y 1) (y 2) (y 3) := by
    simp [score, basic, quad, row]
    ring
  rw [e]
  exact quad_bound _ _ _ plain_signs (hy 8) (hy 4) (hy 5) (hy 6) (hy 7) (hy 0) (hy 1) (hy 2) (hy 3)

/-- Adding one decisive product gives radius eleven on the full box. -/
lemma augmented (y : Site → ℝ) (hy : ∀ i, |y i| ≤ 1)
    (t : List Site) (ht : t ∈ decisive) : |score y + (basic y + monomial t y)| ≤ 11 := by
  simp only [decisive, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e : score y + (basic y + monomial [0, 5, 6, 7] y) =
        quad 1 true (y 8) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) := by
      simp [score, basic, monomial, quad, row]
      ring
    rw [e]
    exact quad_bound _ _ _ back_signs (hy 8) (hy 0) (hy 1) (hy 2) (hy 3)
      (hy 4) (hy 5) (hy 6) (hy 7)
  · have e : score y + (basic y + monomial [4, 1, 6, 7] y) =
        quad 1 true (y 8) (y 1) (y 0) (y 2) (y 3) (y 5) (y 4) (y 6) (y 7) := by
      simp [score, basic, monomial, quad, row]
      ring
    rw [e]
    exact quad_bound _ _ _ back_signs (hy 8) (hy 1) (hy 0) (hy 2) (hy 3)
      (hy 5) (hy 4) (hy 6) (hy 7)
  · have e : score y + (basic y + monomial [4, 5, 2, 7] y) =
        quad 1 true (y 8) (y 2) (y 0) (y 1) (y 3) (y 6) (y 4) (y 5) (y 7) := by
      simp [score, basic, monomial, quad, row]
      ring
    rw [e]
    exact quad_bound _ _ _ back_signs (hy 8) (hy 2) (hy 0) (hy 1) (hy 3)
      (hy 6) (hy 4) (hy 5) (hy 7)
  · have e : score y + (basic y + monomial [0, 1, 2, 7] y) =
        quad 1 false (y 8) (y 7) (y 4) (y 5) (y 6) (y 3) (y 0) (y 1) (y 2) := by
      simp [score, basic, monomial, quad, row]
      ring
    rw [e]
    exact quad_bound _ _ _ front_signs (hy 8) (hy 7) (hy 4) (hy 5) (hy 6)
      (hy 3) (hy 0) (hy 1) (hy 2)
  · have e : score y + (basic y + monomial [4, 5, 6, 3] y) =
        quad 1 true (y 8) (y 3) (y 0) (y 1) (y 2) (y 7) (y 4) (y 5) (y 6) := by
      simp [score, basic, monomial, quad, row]
      ring
    rw [e]
    exact quad_bound _ _ _ back_signs (hy 8) (hy 3) (hy 0) (hy 1) (hy 2)
      (hy 7) (hy 4) (hy 5) (hy 6)
  · have e : score y + (basic y + monomial [0, 1, 6, 3] y) =
        quad 1 false (y 8) (y 6) (y 4) (y 5) (y 7) (y 2) (y 0) (y 1) (y 3) := by
      simp [score, basic, monomial, quad, row]
      ring
    rw [e]
    exact quad_bound _ _ _ front_signs (hy 8) (hy 6) (hy 4) (hy 5) (hy 7)
      (hy 2) (hy 0) (hy 1) (hy 3)
  · have e : score y + (basic y + monomial [0, 5, 2, 3] y) =
        quad 1 false (y 8) (y 5) (y 4) (y 6) (y 7) (y 1) (y 0) (y 2) (y 3) := by
      simp [score, basic, monomial, quad, row]
      ring
    rw [e]
    exact quad_bound _ _ _ front_signs (hy 8) (hy 5) (hy 4) (hy 6) (hy 7)
      (hy 1) (hy 0) (hy 2) (hy 3)
  · have e : score y + (basic y + monomial [4, 1, 2, 3] y) =
        quad 1 false (y 8) (y 4) (y 5) (y 6) (y 7) (y 0) (y 1) (y 2) (y 3) := by
      simp [score, basic, monomial, quad, row]
      ring
    rw [e]
    exact quad_bound _ _ _ front_signs (hy 8) (hy 4) (hy 5) (hy 6) (hy 7)
      (hy 0) (hy 1) (hy 2) (hy 3)

/-- With these eight missing pairs the optimum width is 22 when any
decisive panel can be sampled and 24 otherwise. Support probabilities
need not be equal. The interval covers the entire real response box. -/
theorem four_arm_minimum (P : SamplingDesign Site)
    (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j) (b : Bool)
    (hb : HasDecisivePanel P ↔ b = true) :
    IsLeast (widths P) (if b then 22 else 24) := by
  constructor
  · cases b
    case false =>
      refine ⟨-12, 12, ?_, by norm_num⟩
      apply meets_of_available (star_positive h) (available_basic h)
      intro y hy
      rw [star_score h]
      exact unaugmented y hy
    obtain ⟨s, hs, t, ht, hf⟩ := hb.mpr rfl
    refine ⟨-11, 11, ?_, by norm_num⟩
    apply meets_of_available (star_positive h)
      (available_add (available_basic h) (available_panel hs hf))
    intro y hy
    rw [star_score h]
    exact augmented y hy t ht
  rintro _ ⟨a, d, hf, rfl⟩
  exact star_lower h b hb hf

private lemma detects (b : Bool) : HasDecisivePanel (treeDesign b) ↔ b = true := by
  cases b
  · constructor
    · rintro ⟨s, hs, t, ht, h⟩
      obtain ⟨u, hu, rfl⟩ := (support false s).mp hs
      have hn : ∀ a ∈ panels false, ∀ v ∈ decisive, ¬v.toFinset ⊆ a.toFinset := by
        decide +kernel
      exact (hn _ hu _ ht h).elim
    intro h
    cases h
  constructor
  · exact fun _ => rfl
  intro _
  refine ⟨[1, 2, 3, 4].toFinset, ?_, [4, 1, 2, 3], by decide, by decide⟩
  exact (support true _).mpr ⟨[1, 2, 3, 4], by decide, rfl⟩

/-- A missing pair graph, even a tree, does not determine the optimal width. -/
theorem same_missing_different_widths :
    (∀ i, 0 < inclusionProb (treeDesign false) i ∧ 0 < inclusionProb (treeDesign true) i) ∧
    (∀ i j, pairInclusionProb (treeDesign false) i j = 0 ↔
      pairInclusionProb (treeDesign true) i j = 0) ∧
    IsLeast (widths (treeDesign false)) 24 ∧ IsLeast (widths (treeDesign true)) 22 := by
  refine ⟨fun i => ⟨tree_positive false i, tree_positive true i⟩,
    fun i j => (tree_missing false i j).trans (tree_missing true i j).symm, ?_, ?_⟩
  · exact four_arm_minimum _ (tree_missing false) false (detects false)
  exact four_arm_minimum _ (tree_missing true) true (detects true)

/-!
## Information carried by the auxiliary populations

On the eight rows with odd sign parity the two population lists attain
opposite scores. Every endpoint record of a decisive panel occurs on
one of the two lists, with its parity determining which one. If the
mean adjustment is bounded in magnitude and substantially narrows
the interval, its value must therefore be large on each such record.
-/

/-- All ordered sign vectors of the given length. -/
private def signRows : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (signRows n).map (1 :: ·) ++ (signRows n).map ((-1) :: ·)

private lemma signs_covered :
    ∀ l ∈ decisive, ∀ u ∈ signRows 4, ∃ x ∈ odd,
      (l.map (values 1 x) = u ∧ u.prod = -1) ∨
      (l.map (values (-1) x) = u ∧ u.prod = 1) := by
  decide +kernel

private lemma encode (v : List ℝ) (hv : ∀ x ∈ v, x = 1 ∨ x = -1) :
    ∃ u ∈ signRows v.length, u.map (fun x : ℤ => (x : ℝ)) = v := by
  induction v with
  | nil => exact ⟨[], by simp [signRows]⟩
  | cons a t ih =>
    obtain ⟨u, hu, he⟩ := ih fun x hx => hv x (List.mem_cons_of_mem a hx)
    rw [List.length_cons, signRows]
    rcases hv a (List.mem_cons_self ..) with rfl | rfl
    · exact ⟨1 :: u, List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩), by simp [he]⟩
    · exact ⟨(-1) :: u, List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩), by simp [he]⟩

private lemma cast_product (u : List ℤ) :
    (u.map (fun x : ℤ => (x : ℝ))).prod = (u.prod : ℤ) := by
  induction u <;> simp_all

/-- Real responses associated with a certificate row and orientation. -/
private noncomputable def rowSigns (v : ℤ) (x : Atom) (i : Site) : ℝ := values v x i

private lemma sign_box {x : Atom} (hx : x ∈ odd) (i : Site) :
    |rowSigns 1 x i| ≤ 1 ∧ |rowSigns (-1) x i| ≤ 1 := by
  unfold rowSigns
  exact_mod_cast within_box false x hx i

private lemma single_score
    (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j) {x : Atom} (hx : x ∈ odd) :
    missingPairSum P (rowSigns 1 x) = 12 ∧ missingPairSum P (rowSigns (-1) x) = -12 := by
  have hc : ∀ r ∈ odd, score (values 1 r) = 12 ∧ score (values (-1) r) = -12 := by
    decide +kernel
  have he (v : ℤ) : missingPairSum P (rowSigns v x) = (score (values v x) : ℤ) := by
    rw [star_score h]
    simp [score, rowSigns]
  rw [he, he, (hc x hx).1, (hc x hx).2]
  norm_num

/-- A sample containing a decisive panel cannot contain any additional unit. -/
lemma decisive_exact
    (h : ∀ i j, pairInclusionProb P i j = 0 ↔ blocked i j)
    {s : Finset Site} (hs : s ∈ P.support) {l : List Site}
    (hl : l ∈ decisive) (he : l.toFinset ⊆ s) : s = l.toFinset := by
  have hm : ∀ v ∈ decisive, ∀ t ∈ cover true, v.toFinset ⊆ t.toFinset →
      t.toFinset ⊆ v.toFinset := by
    decide +kernel
  obtain ⟨t, ht, hst⟩ := inside_cover h s hs
  exact Subset.antisymm (hst.trans (hm l hl t ht (he.trans hst))) he

private lemma sum_member {A : Type*} (l : List A) (f : A → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, c ≤ f x) : (l.length : ℝ) * c ≤ (l.map f).sum ∧
      ∀ x ∈ l, f x + ((l.length : ℝ) - 1) * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨h₁, h₂⟩ := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha := h a (List.mem_cons_self ..)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    refine ⟨by linarith only [h₁, ha], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · linarith only [h₁]
    · linarith only [h₂ x hx, ha]

private lemma scaled_sum {A : Type*} (l : List A) (f : A → ℝ) (j : ℝ) :
    (l.map (fun x => j * f x)).sum = j * (l.map f).sum := by
  induction l <;> simp_all [mul_add]

/-- If the common design has no decisive panel, a correction narrowing
its interval must contribute in the required direction on a completion
of every decisive endpoint record. The scale factor j can be zero. -/
lemma panel_pressure
    (h : ∀ i k, pairInclusionProb P i k = 0 ↔ blocked i k) (ho : ¬HasDecisivePanel P)
    {a b d j M : ℝ} (hw : b - a ≤ 24 - 2 * d) (hj : 0 ≤ j)
    {T : (Site → ℝ) → Finset Site → ℝ} (ht : IsSampleObservable P T)
    (F : (Site → ℝ) → ℝ)
    (hf : ∀ y, (∀ i, |y i| ≤ 1) → htVarianceBias P T y + F y ∈ Set.Icc a b)
    (hm : ∀ y, (∀ i, |y i| ≤ 1) → |j * F y| ≤ M)
    {l : List Site} (hl : l ∈ decisive) (y : Site → ℝ)
    (hy : ∀ i ∈ l.toFinset, y i = 1 ∨ y i = -1) :
    ∃ z : Site → ℝ, (∀ i, |z i| ≤ 1) ∧ (∀ i ∈ l.toFinset, z i = y i) ∧
      monomial l y ^ 2 = 1 ∧ 16 * (j * d) - 15 * M ≤ j * monomial l y * F z := by
  let G (x : Atom) := missingPairSum P (rowSigns 1 x) + F (rowSigns 1 x) -
    (missingPairSum P (rowSigns (-1) x) + F (rowSigns (-1) x))
  have hs : (odd.map G).sum ≤ odd.length * (b - a) :=
    bias_list_adjusted (star_positive h) odd (values 1) (values (-1))
      (fun x hx => sign_box hx) (fun s hs => by
        obtain ⟨v, hv, he⟩ := choose_cover h false (by simp [ho]) s hs
        exact ⟨v, he, mixed_projection false v hv⟩) F ht hf
  have low (x : Atom) (hx : x ∈ odd) : 24 * j - 2 * M ≤ j * G x := by
    obtain ⟨hp, hn⟩ := single_score h hx
    dsimp only [G]
    rw [hp, hn]
    linarith only [(abs_le.mp (hm _ (fun i => (sign_box hx i).1))).1,
      (abs_le.mp (hm _ (fun i => (sign_box hx i).2))).2]
  have high (x : Atom) (hx : x ∈ odd) :
      j * F (rowSigns 1 x) ≤ 15 * M - 16 * (j * d) ∧
      16 * (j * d) - 15 * M ≤ j * F (rowSigns (-1) x) := by
    have hh := (sum_member odd (fun x => j * G x) _ low).2 x hx
    rw [scaled_sum odd G j] at hh
    have hk := hh.trans (mul_le_mul_of_nonneg_left hs hj)
    have he : (odd.length : ℝ) = 8 := by norm_num [odd]
    rw [he] at hk
    dsimp only [G] at hk
    rw [(single_score h hx).1, (single_score h hx).2] at hk
    have hjw := mul_le_mul_of_nonneg_left hw hj
    constructor
    · linarith only [hk, hjw, (abs_le.mp (hm _ (fun i => (sign_box hx i).2))).2]
    · linarith only [hk, hjw, (abs_le.mp (hm _ (fun i => (sign_box hx i).1))).1]
  have len : ∀ v ∈ decisive, v.length = 4 := by decide
  obtain ⟨u, hu, he⟩ := encode (l.map y) (by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact hy i (List.mem_toFinset.mpr hi))
  rw [List.length_map, len l hl] at hu
  obtain ⟨x, hx, hrow⟩ := signs_covered l hl u hu
  have eq (v : ℤ) (hv : l.map (values v x) = u) : ∀ i ∈ l.toFinset, rowSigns v x i = y i := by
    have hh : l.map (rowSigns v x) = l.map y := by
      rw [← he, ← hv, List.map_map]
      rfl
    exact fun i hi => List.map_eq_map_iff.mp hh i (List.mem_toFinset.mp hi)
  have hm' : monomial l y = (u.prod : ℤ) := by rw [monomial, ← he, cast_product]
  rcases hrow with ⟨hv, hp⟩ | ⟨hv, hp⟩
  · refine ⟨rowSigns 1 x, fun i => (sign_box hx i).1, eq 1 hv, ?_⟩
    rw [hm', hp]
    norm_num
    linarith only [(high x hx).1]
  · refine ⟨rowSigns (-1) x, fun i => (sign_box hx i).2, eq (-1) hv, ?_⟩
    rw [hm', hp]
    norm_num
    linarith only [(high x hx).2]

/-- Two lists of populations with identical records on the ordinary samples. -/
def anchors : List ((Site → ℤ) × (Site → ℤ)) :=
  odd.map (fun x => (values 1 x, values (-1) x))

private lemma sum_offsets (l : List Atom) (f g : Atom → ℝ)
    (h : ∀ i ∈ l, f i + g i = 24) : (l.map f).sum + (l.map g).sum = 24 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ha := h x (List.mem_cons_self ..)
    have hb := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ha, hb]

/-- The required width reduction forces a signed mean contrast across the
sixteen anchor populations. No pointwise bound on the adjustment is needed. -/
lemma anchor_contrast
    (h : ∀ i k, pairInclusionProb P i k = 0 ↔ blocked i k) (ho : ¬HasDecisivePanel P)
    {a b d : ℝ} (hw : b - a ≤ 24 - 2 * d)
    {T : (Site → ℝ) → Finset Site → ℝ} (ht : IsSampleObservable P T)
    (F : (Site → ℝ) → ℝ)
    (hf : ∀ y, (∀ i, |y i| ≤ 1) → htVarianceBias P T y + F y ∈ Set.Icc a b) :
    16 * d ≤ (anchors.map (fun x => F (fun i => x.2 i) - F (fun i => x.1 i))).sum := by
  let G (x : Atom) := missingPairSum P (rowSigns 1 x) + F (rowSigns 1 x) -
    (missingPairSum P (rowSigns (-1) x) + F (rowSigns (-1) x))
  let L (x : Atom) := F (rowSigns (-1) x) - F (rowSigns 1 x)
  have hs : (odd.map G).sum ≤ odd.length * (b - a) :=
    bias_list_adjusted (star_positive h) odd (values 1) (values (-1))
      (fun x hx => sign_box hx) (fun s hs => by
        obtain ⟨v, hv, he⟩ := choose_cover h false (by simp [ho]) s hs
        exact ⟨v, he, mixed_projection false v hv⟩) F ht hf
  have hg := sum_offsets odd G L (by
    intro x hx
    dsimp only [G, L]
    rw [(single_score h hx).1, (single_score h hx).2]
    ring)
  have he : (odd.length : ℝ) = 8 := by norm_num [odd]
  rw [he] at hs hg
  rw [anchors, List.map_map]
  change 16 * d ≤ (odd.map L).sum
  linarith only [hs, hg, hw]

end ObservationWidth
end StatLean.ExperimentalDesign
