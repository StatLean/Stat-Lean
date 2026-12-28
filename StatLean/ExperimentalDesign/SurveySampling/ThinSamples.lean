import StatLean.ExperimentalDesign.Core.FinitePopulation

/-!
# Intersection size and affine replacement

Wretman (Statistics in Transition, 2007, p. 542) studies existence of
nonlinear unbiased estimators. Our question concerns how well they can
perform under squared error. Here small intersections of possible samples
suffice to replace a rule on a box by a linear one with the same budget.

## Unbiased estimation on observation sets with small intersections

Each draw i reveals the signs indexed by S i. The target is a linear contrast
of all signs. The estimator may be an arbitrary real table on the observed
signs. If two distinct draws see at most two common signs, taking the odd
part of any unbiased estimator produces a linear estimator. The maximum
squared risk cannot increase, and symmetric range constraints are preserved.

The proof uses four evaluations of a first difference. It requires no
representation theorem about functions on the discrete cube.
-/

open Finset

namespace StatLean.ExperimentalDesign.ThinSamples

noncomputable section

variable {U I : Type*} [DecidableEq U]

/-- A sign vector, represented by the positions at which the sign is positive. -/
def bit (X : Finset U) (a : U) : ℝ := if a ∈ X then 1 else -1

/-- Reports are required to use only the signs revealed by each draw. -/
def Observable (S : I → Finset U) (T : I → Finset U → ℝ) : Prop :=
  ∀ i X Y, (∀ k ∈ S i, k ∈ X ↔ k ∈ Y) → T i X = T i Y

/-- Difference between a positive and a negative sign at a, given X elsewhere. -/
def increment (F : Finset U → ℝ) (a : U) (X : Finset U) : ℝ :=
  F (insert a X) - F X

variable {S : I → Finset U} {T : I → Finset U → ℝ}

private lemma agree_inc (h : Observable S T) (i : I) (a : U) {X Y : Finset U}
    (ha : ∀ k ∈ S i, k ∈ X ↔ k ∈ Y) :
    increment (T i) a X = increment (T i) a Y := by
  unfold increment
  rw [h i X Y ha, h i (insert a X) (insert a Y) (by
    intro k hk
    simp only [mem_insert, ha k hk])]

private lemma hidden_zero (h : Observable S T) (i : I) (a : U) (ha : a ∉ S i)
    (X : Finset U) : increment (T i) a X = 0 := by
  apply sub_eq_zero.mpr
  refine h i _ _ fun k hk => ?_
  have hka : k ≠ a := fun e => ha (e ▸ hk)
  simp [hka]

private lemma only_one {i j : I} {a b c : U} (hi : (S i ∩ S j).card ≤ 2)
    (ha : a ∈ S i ∩ S j) (hb : b ∈ S i ∩ S j) (hc : c ∈ S i ∩ S j)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  by_contra h
  have hs : ({a,b,c} : Finset U) ⊆ S i ∩ S j := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have h₃ := (card_le_card hs).trans hi
  have haa : a ∉ ({b,c} : Finset U) := by simp [hba.symm, hca.symm]
  have hbb : b ∉ ({c} : Finset U) := by simp [h]
  rw [card_insert_of_notMem haa, card_insert_of_notMem hbb, card_singleton] at h₃
  exact absurd h₃ (by decide)

/-- The two inputs X and L \\ X split the other observed positive labels.
Any other draw sees at most one sign of L, so this sum is constant. -/
private lemma cancel_other (ho : Observable S T)
    {i j : I} (hij : (S i ∩ S j).card ≤ 2) {a : U} (ha : a ∈ S i)
    (X : Finset U) (hx : X ⊆ (S i).erase a) :
    increment (T j) a X + increment (T j) a ((S i).erase a \ X) =
      increment (T j) a ∅ + increment (T j) a ((S i).erase a) := by
  by_cases hj : a ∈ S j
  · have h₁ (b : U) (hb : b ∈ S j) (hx' : b ∈ X)
        (c : U) (hc : c ∈ S j) (hl : c ∈ (S i).erase a) : b = c := by
      obtain ⟨hba, hbi⟩ := mem_erase.mp (hx hx')
      obtain ⟨hca, hci⟩ := mem_erase.mp hl
      exact only_one hij (mem_inter.mpr ⟨ha, hj⟩) (mem_inter.mpr ⟨hbi,hb⟩)
        (mem_inter.mpr ⟨hci,hc⟩) hba hca
    by_cases he : ∃ b ∈ S j, b ∈ X
    · obtain ⟨b, hb, hv⟩ := he
      have h₂ : ∀ k ∈ S j, k ∈ X ↔ k ∈ (S i).erase a := by
        intro k hk
        exact ⟨fun h => hx h, fun h => h₁ b hb hv k hk h ▸ hv⟩
      have h₃ : ∀ k ∈ S j, k ∈ (S i).erase a \ X ↔ k ∈ (∅ : Finset U) := by
        intro k hk
        simp [h₂ k hk]
      rw [agree_inc ho j a h₂, agree_inc ho j a h₃, add_comm]
    · have h₂ : ∀ k ∈ S j, k ∈ X ↔ k ∈ (∅ : Finset U) := by
        intro k hk
        have hn : k ∉ X := fun h => he ⟨k,hk,h⟩
        simp [hn]
      have h₃ : ∀ k ∈ S j, k ∈ (S i).erase a \ X ↔ k ∈ (S i).erase a := by
        intro k hk
        have hn : k ∉ X := fun h => he ⟨k,hk,h⟩
        simp [hn]
      rw [agree_inc ho j a h₂, agree_inc ho j a h₃]
  · simp only [hidden_zero ho j a hj]

variable [Fintype U]

/-- Population contrast with arbitrary real coefficients. -/
def target (p : U → ℝ) (X : Finset U) : ℝ := ∑ k, p k * bit X k

/-- Average a report against its sign-reversed copy. -/
def oddPart (T : I → Finset U → ℝ) (i : I) (X : Finset U) : ℝ :=
  (T i X - T i Xᶜ) / 2

private lemma target_compl (p : U → ℝ) (X : Finset U) :
    target p Xᶜ = - target p X := by
  rw [target, target, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases e : k ∈ X <;> simp [bit, e]

private lemma target_step (p : U → ℝ) (a : U) (X : Finset U) (ha : a ∉ X) :
    target p (insert a X) - target p X = 2*p a := by
  rw [target, target, ← sum_sub_distrib, sum_eq_single_of_mem a (mem_univ a)]
  · simp [bit, ha]
    ring
  intro k _ hk
  simp [bit, hk]

private lemma odd_compl (T : I → Finset U → ℝ) (i : I) (X : Finset U) :
    oddPart T i Xᶜ = -oddPart T i X := by
  rw [oddPart, oddPart, compl_compl]
  ring

private lemma odd_obs (h : Observable S T) : Observable S (oddPart T) := by
  intro i X Y hxy
  have e : ∀ k ∈ S i, k ∈ Xᶜ ↔ k ∈ Yᶜ := fun k hk => by simp [hxy k hk]
  rw [oddPart, oddPart, h i X Y hxy, h i Xᶜ Yᶜ e]

private lemma cancel_self (ho : Observable S T)
    (hs : ∀ i X, T i Xᶜ = -T i X)
    {i : I} {a : U} (X : Finset U) (hx : a ∉ X) :
    increment (T i) a ((S i).erase a \ X) = increment (T i) a X := by
  let Y := (S i).erase a \ X
  have he : T i (insert a Y) = T i Xᶜ := by
    refine ho i _ _ fun k hk => ?_
    by_cases h : k = a
    · subst k; simp [hx]
    · simp [Y, hk, h]
  have hg : T i Y = T i (insert a X)ᶜ := by
    refine ho i _ _ fun k hk => ?_
    simp [Y, hk]
  change T i (insert a Y) - T i Y = T i (insert a X) - T i X
  rw [he, hg, hs, hs]
  ring

variable [Fintype I] {w : I → ℝ} {p : U → ℝ}

/-- Design-unbiasedness at every sign vector. -/
def Exact (w : I → ℝ) (p : U → ℝ) (T : I → Finset U → ℝ) : Prop :=
  ∀ X, ∑ i, w i * T i X = target p X

private lemma odd_exact (h : Exact w p T) : Exact w p (oddPart T) := by
  intro X
  simp only [oddPart, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib,
    h X, h Xᶜ, target_compl]
  ring

private lemma inc_sum (h : Exact w p T) (a : U) (X : Finset U) (ha : a ∉ X) :
    ∑ j, w j * increment (T j) a X = 2*p a := by
  simp only [increment, mul_sub, sum_sub_distrib, h (insert a X), h X]
  exact target_step p a X ha

/-- For a positive-weight observation, the first difference at a seen
coordinate does not depend on the other seen coordinates. -/
lemma constant_increment (ho : Observable S T)
    (hs : ∀ i X, T i Xᶜ = -T i X) (ht : Exact w p T)
    (hi : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 2)
    (i : I) (hw : 0 < w i) {a : U} (ha : a ∈ S i)
    (X : Finset U) (hx : X ⊆ (S i).erase a) :
    increment (T i) a X = increment (T i) a ∅ := by
  let L := (S i).erase a
  let e (j : I) := increment (T j) a X + increment (T j) a (L \ X) -
    (increment (T j) a ∅ + increment (T j) a L)
  have hl : a ∉ L := notMem_erase _ _
  have h₁ : a ∉ X := fun h => hl (hx h)
  have h₂ : a ∉ L \ X := fun h => hl (mem_sdiff.mp h).1
  have hz : ∑ j, w j * e j = 0 := by
    simp only [e, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib,
      inc_sum ht a X h₁, inc_sum ht a _ h₂, inc_sum ht a ∅ (notMem_empty _),
      inc_sum ht a L hl, sub_self]
  have he : ∑ j, w j * e j = w i * e i := by
    refine sum_eq_single_of_mem i (mem_univ i) fun j _ hj => ?_
    have eq : e j = 0 := sub_eq_zero.mpr (cancel_other ho (hi i j hj.symm) ha X hx)
    rw [eq, mul_zero]
  have h₃ := (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hw.ne'
  have h₄ : increment (T i) a L = increment (T i) a ∅ := by
    simpa only [sdiff_empty] using
      (cancel_self ho hs (i := i) (a := a) ∅ (notMem_empty _))
  have h₅ : increment (T i) a (L \ X) = increment (T i) a X := cancel_self ho hs X h₁
  unfold e at h₃
  linarith only [h₃, h₄, h₅]

/-- The coefficient at a label is half the observed first difference at
the all-negative population. Unobserved labels have zero coefficient. -/
def coefficients (T : I → Finset U → ℝ) (i : I) (a : U) : ℝ :=
  increment (T i) a ∅ / 2

private lemma inc_any (ho : Observable S T)
    (hs : ∀ i X, T i Xᶜ = -T i X) (ht : Exact w p T)
    (hi : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 2)
    (i : I) (hw : 0 < w i) (a : U) (X : Finset U) (hx : a ∉ X) :
    increment (T i) a X = increment (T i) a ∅ := by
  by_cases ha : a ∈ S i
  · have e : ∀ k ∈ S i, k ∈ X ↔ k ∈ X ∩ S i := by
      intro k hk
      simp [hk]
    rw [agree_inc ho i a e]
    refine constant_increment ho hs ht hi i hw ha _ fun k hk => ?_
    obtain ⟨hkx, hki⟩ := mem_inter.mp hk
    exact mem_erase.mpr ⟨fun he => hx (he ▸ hkx), hki⟩
  · rw [hidden_zero ho i a ha, hidden_zero ho i a ha]

/-- If the rule is odd, it is linear on the sign vertices. -/
theorem odd_linear (ho : Observable S T)
    (hs : ∀ i X, T i Xᶜ = -T i X) (ht : Exact w p T)
    (hi : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 2)
    (i : I) (hw : 0 < w i) (X : Finset U) :
    T i X = target (coefficients T i) X := by
  let q := coefficients T i
  have hsame (Y : Finset U) : T i Y - target q Y = T i ∅ - target q ∅ := by
    induction Y using Finset.induction_on with
    | empty => rfl
    | @insert a Y ha ih =>
      have he := inc_any ho hs ht hi i hw a Y ha
      have hv : 2*q a = increment (T i) a ∅ := by unfold q coefficients; ring
      have hm := target_step q a Y ha
      unfold increment at he hv
      linarith only [he, hv, hm, ih]
  have hx := (hsame X).trans (hsame Xᶜ).symm
  rw [hs, target_compl] at hx
  change T i X = target q X
  linarith only [hx]

/-- Squared risk for a weighted table of observations. -/
def squareRisk (w : I → ℝ) (p : U → ℝ) (T : I → Finset U → ℝ) (X : Finset U) : ℝ :=
  ∑ i, w i * (T i X - target p X)^2

/-- The odd part is at least as good as the average over a sign-reversal
pair. This is an inequality between risks at the relevant vertices. -/
lemma odd_risk (w : I → ℝ) (p : U → ℝ) (T : I → Finset U → ℝ)
    (hw : ∀ i, 0 ≤ w i) (X : Finset U) :
    2 * squareRisk w p (oddPart T) X ≤ squareRisk w p T X + squareRisk w p T Xᶜ := by
  unfold squareRisk
  rw [mul_sum, ← sum_add_distrib, target_compl]
  refine sum_le_sum fun i _ => ?_
  unfold oddPart
  linarith only [mul_nonneg (hw i) (sq_nonneg (T i X + T i Xᶜ))]

omit [Fintype I] in
/-- A symmetric range constraint survives sign symmetrization. -/
lemma odd_range {B : ℝ} (h : ∀ i X, |T i X| ≤ B) (i : I) (X : Finset U) :
    |oddPart T i X| ≤ B := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h i X)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (h i Xᶜ)
  unfold oddPart
  exact abs_le.mpr ⟨by linarith only [h₁, h₄], by linarith only [h₂, h₃]⟩

/-- A matrix is supported on its actual observation sets. -/
def Supported (S : I → Finset U) (q : I → U → ℝ) : Prop :=
  ∀ i a, a ∉ S i → q i a = 0

/-- Entrywise conservation is forced by pointwise unbiasedness. -/
lemma column_identity (ht : Exact w p T) (a : U) :
    ∑ i, w i * coefficients T i a = p a := by
  simp only [coefficients, ← mul_div_assoc, ← sum_div,
    inc_sum ht a ∅ (notMem_empty _)]
  ring

/-- An unbiased table yields a supported matrix with the right column means
and no larger maximum risk. No response outside the sign cube is involved. -/
lemma replace_by_linear (ho : Observable S T) (ht : Exact w p T)
    (hi : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 2)
    (hw : ∀ i, 0 < w i) {B : ℝ} (hr : ∀ X, squareRisk w p T X ≤ B) :
    ∃ q : I → U → ℝ, Supported S q ∧ (∀ a, ∑ i, w i * q i a = p a) ∧
      (∀ i X, target (q i) X = oddPart T i X) ∧
      (∀ X, squareRisk w p (fun i => target (q i)) X ≤ B) ∧
      ∀ L, (∀ i X, |T i X| ≤ L) → ∀ i X, |target (q i) X| ≤ L := by
  let q := coefficients (oddPart T)
  have hs := odd_obs ho
  have he := odd_exact ht
  have hx (i X) : target (q i) X = oddPart T i X :=
    (odd_linear hs (odd_compl T) he hi i (hw i) X).symm
  refine ⟨q, ?_, column_identity he, hx, ?_, ?_⟩
  · intro i a ha
    unfold q coefficients
    rw [hidden_zero hs i a ha, zero_div]
  · intro X
    have hh : (fun i => target (q i)) = oddPart T := funext fun i => funext (hx i)
    rw [hh]
    linarith only [odd_risk w p T (fun i => (hw i).le) X, hr X, hr Xᶜ]
  · intro L h i X
    rw [hx]
    exact odd_range h i X

section Continuous

omit [Fintype I] [Fintype U] in
/-- Repeated interpolation of the two endpoints. Only a two-point mixing
inequality for the function is required. -/
lemma extend_vertices [Finite U] (F : (U → ℝ) → ℝ) {B : ℝ}
    (hv : ∀ X : Finset U, F (bit X) ≤ B)
    (hm : ∀ (x y : U → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      F (fun i => (1-t)*x i + t*y i) ≤ (1-t)*F x + t*F y)
    (y : U → ℝ) (hy : ∀ i, |y i| ≤ 1) : F y ≤ B := by
  let := Fintype.ofFinite U
  have aux (A : Finset U) (z : U → ℝ) (hz : ∀ i, |z i| ≤ 1)
      (ha : ∀ i ∉ A, z i = -1 ∨ z i = 1) : F z ≤ B := by
    induction A using Finset.induction_on generalizing z with
    | empty =>
      let X := univ.filter (fun i => z i = 1)
      have he : z = bit X := by
        ext i
        rcases ha i (notMem_empty i) with h | h <;> simp [bit, X, h]
      rw [he]
      exact hv X
    | @insert a A han ih =>
      have hw (c : ℝ) (hc : c = -1 ∨ c = 1) : F (Function.update z a c) ≤ B := by
        refine ih _ ?_ ?_
        · intro i
          by_cases he : i = a
          · subst i; rcases hc with rfl | rfl <;> simp
          rw [Function.update_of_ne he]
          exact hz i
        intro i hi
        by_cases he : i = a
        · subst i; simpa using hc
        rw [Function.update_of_ne he]
        exact ha i (by simp [he, hi])
      let t := (1+z a)/2
      obtain ⟨hl, hu⟩ := abs_le.mp (hz a)
      have hp : 0 ≤ t := by unfold t; linarith only [hl]
      have hq : t ≤ 1 := by unfold t; linarith only [hu]
      have he : (fun i => (1-t)*Function.update z a (-1) i +
          t*Function.update z a 1 i) = z := by
        ext i
        by_cases hi : i = a
        · subst i; simp only [Function.update_self, t]; ring
        simp only [Function.update_of_ne hi]
        ring
      have h := hm (Function.update z a (-1)) (Function.update z a 1) t hp hq
      rw [he] at h
      exact h.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (hw _ (.inl rfl)) (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left (hw _ (.inr rfl)) hp)).trans_eq (by ring))
  exact aux univ y hy (fun i hi => False.elim (hi (mem_univ i)))

/-- A linear report evaluated at a real population. -/
def linear (q z : U → ℝ) : ℝ := ∑ a, q a * z a

omit [Fintype I] [DecidableEq U] in
private lemma linear_mix (q x y : U → ℝ) (t : ℝ) :
    linear q (fun i => (1-t)*x i + t*y i) = (1-t)*linear q x + t*linear q y := by
  rw [linear, linear, linear, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq U] in
private lemma linear_average (q : I → U → ℝ)
    (hc : ∀ a, ∑ i, w i * q i a = p a) (z : U → ℝ) :
    ∑ i, w i * linear (q i) z = linear p z := by
  simp only [linear, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul, hc]

omit [Fintype I] in
private lemma linear_range (q : U → ℝ) {L : ℝ}
    (h : ∀ X, |target q X| ≤ L) (z : U → ℝ) (hz : ∀ a, |z a| ≤ 1) :
    |linear q z| ≤ L := by
  apply abs_le.mpr
  constructor
  · have h₀ (X : Finset U) : -linear q (bit X) ≤ L :=
      neg_le.mp (abs_le.mp (h X)).1
    have he : -linear q z ≤ L :=
      extend_vertices (fun y => -linear q y) h₀
        (fun x y t _ _ => by
          rw [linear_mix]
          exact le_of_eq (by ring)) z hz
    linarith only [he]
  refine extend_vertices (linear q) (fun X => (abs_le.mp (h X)).2) ?_ z hz
  intro x y t _ _
  exact (linear_mix q x y t).le

/-- The risk of the linear report on an arbitrary response vector. -/
def risk (w : I → ℝ) (p : U → ℝ) (q : I → U → ℝ) (z : U → ℝ) : ℝ :=
  ∑ i, w i * (linear (q i) z - linear p z)^2

omit [DecidableEq U] in
private lemma risk_mix (w : I → ℝ) (p : U → ℝ) (q : I → U → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x y : U → ℝ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    risk w p q (fun i => (1-t)*x i + t*y i) ≤ (1-t)*risk w p q x + t*risk w p q y := by
  unfold risk
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [linear_mix, linear_mix]
  have h := mul_nonneg (mul_nonneg (hw i) (mul_nonneg ht (sub_nonneg.mpr ht')))
    (sq_nonneg ((linear (q i) x - linear p x) - (linear (q i) y - linear p y)))
  linarith only [h]

/-- Observability for real populations, without regularity assumptions. -/
def Reads (S : I → Finset U) (F : I → (U → ℝ) → ℝ) : Prop :=
  ∀ i z v, (∀ a ∈ S i, z a = v a) → F i z = F i v

omit [Fintype I] [DecidableEq U] in
private lemma linear_reads {q : I → U → ℝ} (hs : Supported S q) :
    Reads S (fun i => linear (q i)) := by
  intro i z v h
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S i
  · rw [h a ha]
  · rw [hs i a ha, zero_mul, zero_mul]

/-- Matching the column means is the linear rule's exact unbiasedness criterion.
The forward direction needs only the sign populations. -/
lemma linear_exact {q : I → U → ℝ} :
    Exact w p (fun i => target (q i)) ↔ ∀ a, ∑ i, w i * q i a = p a := by
  constructor
  · intro he a
    have hk := column_identity he a
    have hu (i : I) :
        coefficients (fun i => target (q i)) i a = q i a := by
      change (target (q i) (insert a ∅) - target (q i) ∅) / 2 = q i a
      rw [target_step _ _ _ (notMem_empty _)]
      ring
    simpa only [hu] using hk
  · intro hc X
    exact linear_average q hc (bit X)

/-- Linear replacement, with the same domain of observations and with
unbiasedness for all real populations. A box bound on risk is inherited
from the sign vertices alone. Symmetric range guarantees are simultaneous. -/
theorem box_replacement {F : I → (U → ℝ) → ℝ} (ho : Reads S F)
    (hi : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 2) (hw : ∀ i, 0 < w i)
    (ht : ∀ X, ∑ i, w i * F i (bit X) = target p X)
    {B : ℝ} (hr : ∀ X, ∑ i, w i * (F i (bit X) - target p X) ^ 2 ≤ B) :
    ∃ q : I → U → ℝ, Supported S q ∧ Reads S (fun i => linear (q i)) ∧
      (∀ a, ∑ i, w i * q i a = p a) ∧
      (∀ z, ∑ i, w i * linear (q i) z = linear p z) ∧
      (∀ z, (∀ a, |z a| ≤ 1) → risk w p q z ≤ B) ∧
      ∀ L, (∀ i X, |F i (bit X)| ≤ L) → ∀ i z, (∀ a, |z a| ≤ 1) → |linear (q i) z| ≤ L := by
  let T : I → Finset U → ℝ := fun i X => F i (bit X)
  have he : Observable S T := by
    intro i X Y h
    refine ho i _ _ fun k hk => ?_
    simp [bit, h k hk]
  obtain ⟨q, hs, hc, _, hb, hl⟩ :=
    replace_by_linear he (p := p) (w := w) ht hi hw (B := B) hr
  refine ⟨q, hs, linear_reads hs, hc, linear_average q hc, ?_, ?_⟩
  · intro z hz
    exact extend_vertices (risk w p q) (fun X => hb X)
      (risk_mix w p q (fun i => (hw i).le)) z hz
  intro L h i z hz
  exact linear_range (q i) (hl L h i) z hz

end Continuous

end

end StatLean.ExperimentalDesign.ThinSamples
