import StatLean.ExperimentalDesign.ForMathlib.PMFSupport
import StatLean.ExperimentalDesign.SurveySampling.MeanPrecision

/-!
# Survey designs with prescribed site loads

Partition a finite population by site. For a positive fixed sample size, the ordinary
sample mean must be unbiased for every real response and have variance at most that
under simple random sampling without replacement. We characterize which laws on
integer site counts can be realized by sampling individuals. Any real cost depending
only on counts can then be optimized in this smaller space. For nonnegative site
fees and at least three populated sites we also characterize strict savings.

The reduction and uniform sampling within each load class follow P. Lahiri and
R. Mukerjee, "On a Simplification of the Linear Programming Approach to Controlled
Sampling", Statistica Sinica 10 (2000), 1171–1178, Lemma 2 and Theorem 1.
See also C. A. León, SSC 2011, Lemma 1 for two classes. We handle arbitrary finite
site labels and count costs and give the single-site trade used in the savings test.
-/

open Finset

namespace StatLean.ExperimentalDesign
namespace SiteSampling

variable {U G : Type*} [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]

/-- The frame at one site, possibly empty. -/
def frame (c : U → G) (g : G) : Finset U := univ.filter (fun i => c i = g)

/-- Number sampled at each site. -/
def counts (c : U → G) (s : Finset U) (g : G) : ℕ := #(s.filter (fun i => c i = g))

/-- Only the finitely many attainable vectors enter the optimization. -/
def profiles (c : U → G) (m : ℕ) : Finset (G → ℕ) :=
  (powersetCard m univ).image (counts c)

variable {m : ℕ} {c : U → G}

omit [Fintype G] [DecidableEq U] in
private lemma in_frame {u : U} {g : G} : u ∈ frame c g ↔ c u = g := by
  simp [frame]

omit [Fintype U] [DecidableEq U] in
private lemma count_total (c : U → G) (s : Finset U) :
    ∑ g, counts c s g = s.card :=
  (card_eq_sum_card_fiberwise (f := c) (t := univ) (s := s) (fun _ _ => mem_univ _)).symm

omit [DecidableEq U] in
/-- A vector is attainable exactly when the site capacities and budget hold. -/
lemma mem_profiles_iff (c : U → G) (m : ℕ) (l : G → ℕ) :
    l ∈ profiles c m ↔ (∀ g, l g ≤ #(frame c g)) ∧ ∑ g, l g = m := by
  classical
  simp only [profiles, mem_image, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun _ => card_le_card (fun i hi => in_frame.mpr (mem_filter.mp hi).2),
      (count_total c s).trans hs⟩
  rintro ⟨hl, hsum⟩
  have hsub (g : G) : ∃ t : Finset U, t ⊆ frame c g ∧ t.card = l g := by
    obtain ⟨t, ht⟩ := powersetCard_nonempty.mpr (hl g)
    exact ⟨t, mem_powersetCard.mp ht⟩
  choose t ht using hsub
  let s := univ.filter (fun i => i ∈ t (c i))
  have hc : counts c s = l := by
    funext g
    have hf : s.filter (fun i => c i = g) = t g := by
      ext i
      simp only [s, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hi, e⟩ => e ▸ hi,
        fun hi => by
          have e := in_frame.mp ((ht g).1 hi)
          exact ⟨by rwa [e], e⟩⟩
    exact (congrArg card hf).trans (ht g).2
  exact ⟨s, by rw [← count_total c, hc, hsum], hc⟩

/-- Fraction of the frame selected. -/
noncomputable def firstRate (U : Type*) [Fintype U] (m : ℕ) : ℝ :=
  (m : ℝ) / Fintype.card U

/-- Ordered two-unit sampling fraction. For one unit no pair needs this rate. -/
noncomputable def secondRate (U : Type*) [Fintype U] (m : ℕ) : ℝ :=
  (m : ℝ) * (m - 1) / ((Fintype.card U : ℝ) * (Fintype.card U - 1))

variable {Ω : Type*} [Fintype Ω]

/-- First and second factorial moments, including cross-site moments.
For different labels the subtracted term is zero. -/
def Matches (c : U → G) (m : ℕ) (P : PMF Ω) (L : Ω → G → ℕ) : Prop :=
  (∀ g, pmfExpect P (fun w => (L w g : ℝ)) = #(frame c g) * firstRate U m) ∧
  ∀ g h, pmfExpect P (fun w => (L w g : ℝ) * ((L w h : ℝ) - if g = h then 1 else 0)) =
    #(frame c g) * ((#(frame c h) : ℝ) - if g = h then 1 else 0) * secondRate U m

omit [Fintype G] in
private lemma counts_indicators (c : U → G) (s : Finset U) (g : G) :
    (counts c s g : ℝ) = ∑ i ∈ frame c g, inclusionIndicator i s := by
  have hf : (frame c g).filter (fun i => i ∈ s) = s.filter (fun i => c i = g) := by
    ext i
    simp [in_frame, and_comm]
  simp only [inclusionIndicator, sum_boole, hf, counts]

variable {D : SamplingDesign U}

omit [Fintype G] in
private lemma counts_first (D : SamplingDesign U) (c : U → G) (g : G) (p : ℝ)
    (hd : ∀ i ∈ frame c g, pairInclusionProb D i i = p) :
    pmfExpect D (fun s => (counts c s g : ℝ)) = #(frame c g) * p := by
  simp_rw [counts_indicators]
  rw [pmfExpect_sum D (frame c g) inclusionIndicator]
  have hf (i : U) (hi : i ∈ frame c g) : pmfExpect D (inclusionIndicator i) = p := by
    rw [← hd i hi, pairInclusionProb_self]
    rfl
  rw [sum_congr rfl hf, sum_const, nsmul_eq_mul]

omit [Fintype G] in
private lemma counts_second (D : SamplingDesign U) (c : U → G) (g h : G) (r : ℝ)
    (ho : ∀ i ∈ frame c g, ∀ j ∈ frame c h, i ≠ j → pairInclusionProb D i j = r) :
    pmfExpect D (fun s =>
      (counts c s g : ℝ) * ((counts c s h : ℝ) - if g = h then 1 else 0)) =
    #(frame c g) * ((#(frame c h) : ℝ) - if g = h then 1 else 0) * r := by
  let F (i : U) (s : Finset U) :=
    inclusionIndicator i s * ((counts c s h : ℝ) - if g = h then 1 else 0)
  have hr (i : U) (hi : i ∈ frame c g) :
      pmfExpect D (F i) = ((#(frame c h) : ℝ) - if g = h then 1 else 0) * r := by
    have he (s : Finset U) :
        F i s = ∑ j ∈ (frame c h).erase i, inclusionIndicator i s * inclusionIndicator j s := by
      unfold F
      rw [counts_indicators, ← mul_sum]
      by_cases e : g = h
      · subst h
        rw [ite_eq_left rfl, mul_sub, mul_one, ← sum_erase_add _ _ hi, mul_add,
          inclusionIndicator_mul_self, add_sub_cancel_right]
      rw [ite_eq_right e, sub_zero, erase_eq_of_notMem (fun hj =>
        e ((in_frame.mp hi).symm.trans (in_frame.mp hj)))]
    have hc : (#((frame c h).erase i) : ℝ) =
        (#(frame c h) : ℝ) - if g = h then 1 else 0 := by
      by_cases e : g = h
      · subst h
        rw [ite_eq_left rfl, card_erase_of_mem hi,
          Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
      rw [ite_eq_right e, sub_zero, erase_eq_of_notMem (fun hj =>
        e ((in_frame.mp hi).symm.trans (in_frame.mp hj)))]
    rw [funext he]
    rw [pmfExpect_sum D _ (fun j s => inclusionIndicator i s * inclusionIndicator j s)]
    change ∑ j ∈ (frame c h).erase i, pairInclusionProb D i j = _
    rw [sum_congr rfl (fun j hj => ho i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm),
      sum_const, nsmul_eq_mul, hc]
  have he (s : Finset U) :
      (counts c s g : ℝ) * ((counts c s h : ℝ) - if g = h then 1 else 0) =
        ∑ i ∈ frame c g, F i s := by
    unfold F
    rw [← sum_mul, counts_indicators c s g]
  simp_rw [he]
  rw [pmfExpect_sum, sum_congr rfl hr, sum_const, nsmul_eq_mul, mul_assoc]

omit [Fintype G] in
/-- The moment constraints apply even when the design is not exchangeable. -/
lemma matches_of_preservesSRS (c : U → G) (hm : m ≤ Fintype.card U) (hp : 0 < m)
    (hs : HasSampleSize D m) (hd : PreservesSRS D m hm) : Matches c m D (counts c) := by
  have e := (preservesSRS_iff_pairs D m hm hp hs).mp hd
  constructor
  · intro g
    apply counts_first
    intro i _
    rw [e, pairInclusionProb_self, srs_inclusionProb]
    rfl
  intro g h
  apply counts_second
  intro i _ j _ hij
  rw [e, srs_pairInclusionProb m hm hij]
  rfl

/-- Dependence on site labels and equality of the two units only. -/
def WithinSites (c : U → G) (D : SamplingDesign U) : Prop :=
  ∀ i j x y, c i = c x → c j = c y → (i = j ↔ x = y) →
    pairInclusionProb D i j = pairInclusionProb D x y

omit [Fintype G] in
/-- Recover both individual rates from matched load moments and within-site
symmetry. A site of capacity one never requires division by zero. -/
lemma preservesSRS_of_withinSites (hm : m ≤ Fintype.card U) (hp : 0 < m)
    (hs : HasSampleSize D m) (he : WithinSites c D) (ht : Matches c m D (counts c)) :
    PreservesSRS D m hm := by
  apply (preservesSRS_iff_pairs D m hm hp hs).mpr
  intro i j
  have hi : i ∈ frame c (c i) := in_frame.mpr rfl
  have hi' : (0 : ℝ) < #(frame c (c i)) := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  by_cases hij : i = j
  · subst j
    rw [pairInclusionProb_self (simpleRandomSampling m hm), srs_inclusionProb]
    have e := counts_first D c (c i) (pairInclusionProb D i i)
      (fun a ha => he a a i i (in_frame.mp ha) (in_frame.mp ha) (iff_of_true rfl rfl))
    exact mul_left_cancel₀ hi'.ne' (e.symm.trans (ht.1 _))
  rw [srs_pairInclusionProb m hm hij]
  have e := counts_second D c (c i) (c j) (pairInclusionProb D i j)
    (fun a ha b hb h => he a b i j (in_frame.mp ha) (in_frame.mp hb) (iff_of_false h hij))
  have hj : j ∈ frame c (c j) := in_frame.mpr rfl
  have hc : (0 : ℝ) < (#(frame c (c j)) : ℝ) - if c i = c j then 1 else 0 := by
    split
    next h =>
      apply sub_pos.mpr
      exact_mod_cast one_lt_card.mpr ⟨i, in_frame.mpr h, j, hj, hij⟩
    next =>
      rw [sub_zero]
      exact_mod_cast card_pos.mpr ⟨j, hj⟩
  exact mul_left_cancel₀ (mul_pos hi' hc).ne' (e.symm.trans (ht.2 _ _))

/-- The finite set of samples with the specified load at every site. -/
private def fibre (c : U → G) (l : G → ℕ) : Finset (Finset U) :=
  univ.filter (fun s => counts c s = l)

omit [DecidableEq U] in
private lemma fibre_nonempty (l : ↥(profiles c m)) : (fibre c l.val).Nonempty := by
  obtain ⟨s, _, h⟩ := mem_image.mp l.property
  exact ⟨s, mem_filter.mpr ⟨mem_univ _, h⟩⟩

/-- Uniform distribution on samples sharing the given site counts. -/
private noncomputable def conditional (l : ↥(profiles c m)) : SamplingDesign U :=
  PMF.uniformOn (fibre c l.val) (fibre_nonempty l)

omit [DecidableEq U] in
private lemma conditional_support (l : ↥(profiles c m)) (s : Finset U) :
    s ∈ (conditional l).support ↔ counts c s = l.val := by
  simp only [conditional, PMF.mem_support_uniformOn_iff, fibre, mem_filter, mem_univ, true_and]

omit [Fintype U] [Fintype G] [DecidableEq G] in
private lemma swap_label {a b : U} (h : c a = c b) (x : U) : c (Equiv.swap a b x) = c x := by
  by_cases ha : x = a
  · subst x
    rw [Equiv.swap_apply_left, h]
  by_cases hb : x = b
  · subst x
    rw [Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

omit [Fintype U] [Fintype G] [DecidableEq U] [DecidableEq G] in
private lemma label_perm (i j x y : U) (hx : c i = c x) (hy : c j = c y)
    (he : i = j ↔ x = y) :
    ∃ p : Equiv.Perm U, (∀ u, c (p u) = c u) ∧ p i = x ∧ p j = y := by
  classical
  let e := Equiv.swap i x
  have h : ∀ u, c (e u) = c u := swap_label hx
  have hi : e i = x := Equiv.swap_apply_left _ _
  by_cases eq : i = j
  · exact ⟨e, h, hi, by rw [← eq, hi, he.mp eq]⟩
  refine ⟨e.trans (Equiv.swap (e j) y), fun u => ?_, ?_, Equiv.swap_apply_left _ _⟩
  · rw [Equiv.trans_apply, swap_label ((h j).trans hy), h]
  rw [Equiv.trans_apply, hi,
    Equiv.swap_apply_of_ne_of_ne (show x ≠ e j from hi ▸ e.injective.ne eq) (mt he.mpr eq)]

omit [Fintype U] [Fintype G] in
private lemma image_loads (p : Equiv.Perm U) (hc : ∀ i, c (p i) = c i) (s : Finset U) :
    counts c (s.image p) = counts c s := by
  funext g
  unfold counts
  rw [filter_image, card_image_of_injective _ p.injective]
  simp_rw [hc]

private lemma symmetric_conditional (l : ↥(profiles c m)) : WithinSites c (conditional l) := by
  intro i j x y hx hy he
  obtain ⟨p, h, rfl, rfl⟩ := label_perm i j x y hx hy he
  have mem (s : Finset U) (u : U) : p u ∈ s.image p ↔ u ∈ s := by
    simp only [mem_image, p.injective.eq_iff, exists_eq_right]
  have hi : Function.Injective (fun s : Finset U => s.image p) := by
    intro s t e
    change s.image p = t.image p at e
    ext u
    rw [← mem s u, ← mem t u, e]
  have hf : (fibre c l.val).image (fun s => s.image p) = fibre c l.val := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective _ hi).ge
    refine image_subset_iff.mpr (fun s hs => mem_filter.mpr ⟨mem_univ _, ?_⟩)
    exact (image_loads p h s).trans (mem_filter.mp hs).2
  rw [pairInclusionProb, pairInclusionProb, conditional, pmfExpect_uniformOfFinset,
    pmfExpect_uniformOfFinset]
  congr 1
  conv_rhs => rw [← hf, sum_image hi.injOn]
  simp only [inclusionIndicator, mem]

/-- First sample a load vector, then choose uniformly from all subsets with these loads. -/
noncomputable def realize (P : PMF ↥(profiles c m)) : SamplingDesign U :=
  P.bind conditional

private lemma expect_bind {V : Type*} [Fintype V] (P : PMF Ω) (Q : Ω → PMF V) (f : V → ℝ) :
    pmfExpect (P.bind Q) f = pmfExpect P (fun w => pmfExpect (Q w) f) := by
  have h (x : V) : (P.bind Q x).toReal = ∑ w, (P w).toReal * (Q w x).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    exact fun w _ => ENNReal.mul_ne_top (P.apply_ne_top w) ((Q w).apply_ne_top x)
  simp only [pmfExpect, h, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

omit [DecidableEq U] in
/-- The implementation has exactly the prescribed number of observations. -/
lemma realize_hasSampleSize (P : PMF ↥(profiles c m)) : HasSampleSize (realize P) m := by
  intro s hs
  obtain ⟨l, _, hl⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
  rw [← count_total c s, (conditional_support l s).mp hl]
  exact ((mem_profiles_iff _ _ _).mp l.property).2

omit [DecidableEq U] in
/-- The load distribution is recovered, also for nonlinear or site-dependent costs. -/
lemma realize_expect (P : PMF ↥(profiles c m)) (f : (G → ℕ) → ℝ) :
    pmfExpect (realize P) (fun s => f (counts c s)) = pmfExpect P (fun l => f l.val) := by
  rw [realize, expect_bind]
  apply pmfExpect_congr_on_support
  intro l _
  rw [← pmfExpect_const (conditional l) (f l.val)]
  exact pmfExpect_congr_on_support _ (fun s hs => congrArg f ((conditional_support l s).mp hs))

private lemma realize_symmetric (P : PMF ↥(profiles c m)) : WithinSites c (realize P) := by
  intro i j x y hx hy he
  rw [pairInclusionProb, pairInclusionProb, realize, expect_bind, expect_bind]
  exact pmfExpect_congr_on_support _ (fun l _ => symmetric_conditional l i j x y hx hy he)

variable {V : Type*} [Fintype V]

omit [DecidableEq U] [Fintype G] in
private lemma transfer {P : PMF Ω} {Q : PMF V} {L : Ω → G → ℕ} {M : V → G → ℕ}
    (law : ∀ f : (G → ℕ) → ℝ, pmfExpect P (fun w => f (L w)) =
      pmfExpect Q (fun v => f (M v))) (ht : Matches c m P L) : Matches c m Q M := by
  constructor
  · intro g
    exact (law (fun a => a g)).symm.trans (ht.1 g)
  intro g h
  exact (law (fun a => (a g : ℝ) * ((a h : ℝ) - if g = h then 1 else 0))).symm.trans
    (ht.2 g h)

/-- Necessary and sufficient moment constraints for the load law. The proof
constructs the uniform conditional implementation in the reverse direction. -/
theorem implementation_iff (hm : m ≤ Fintype.card U) (hp : 0 < m) (P : PMF ↥(profiles c m)) :
    (∃ D : SamplingDesign U, HasSampleSize D m ∧ PreservesSRS D m hm ∧
      ∀ f : (G → ℕ) → ℝ, pmfExpect D (fun s => f (counts c s)) =
        pmfExpect P (fun l => f l.val)) ↔ Matches c m P Subtype.val := by
  constructor
  · rintro ⟨D, hs, hd, law⟩
    exact transfer law (matches_of_preservesSRS c hm hp hs hd)
  intro ht
  exact ⟨realize P, realize_hasSampleSize P, preservesSRS_of_withinSites hm hp
    (realize_hasSampleSize P) (realize_symmetric P)
    (transfer (fun f => (realize_expect P f).symm) ht), realize_expect P⟩

/-- Exact finite reduction for any real site cost. A feasible distribution
has the same objective as some unit design and conversely. -/
theorem cost_attainable_iff (c : U → G) (hm : m ≤ Fintype.card U) (hp : 0 < m)
    (f : (G → ℕ) → ℝ) (z : ℝ) :
    (∃ D : SamplingDesign U, HasSampleSize D m ∧ PreservesSRS D m hm ∧
      pmfExpect D (fun s => f (counts c s)) = z) ↔
    ∃ P : PMF ↥(profiles c m), Matches c m P Subtype.val ∧
      pmfExpect P (fun l => f l.val) = z := by
  constructor
  · rintro ⟨D, hs, hd, rfl⟩
    have hex : (profiles c m).Nonempty := by
      obtain ⟨s, h⟩ := powersetCard_nonempty.mpr
        (show m ≤ #(univ : Finset U) by simpa using hm)
      exact ⟨_, mem_image_of_mem _ h⟩
    let t : Finset U → ↥(profiles c m) := fun s =>
      if h : counts c s ∈ profiles c m then ⟨counts c s, h⟩ else ⟨hex.choose, hex.choose_spec⟩
    have law (b : (G → ℕ) → ℝ) :
        pmfExpect D (fun s => b (counts c s)) = pmfExpect (D.map t) (fun l => b l.val) := by
      rw [pmfExpect_map]
      apply pmfExpect_congr_on_support
      intro s h
      have hl : counts c s ∈ profiles c m :=
        mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hs s h⟩)
      simp only [t, dite_eq_left hl]
    exact ⟨D.map t, (implementation_iff hm hp _).mp ⟨D, hs, hd, law⟩, (law f).symm⟩
  rintro ⟨P, ht, rfl⟩
  obtain ⟨D, hs, hd, law⟩ := (implementation_iff hm hp P).mpr ht
  exact ⟨D, hs, hd, law f⟩

/-- A real cost per visited site, allowing unequal prices and unused labels. -/
noncomputable def visitBill (price : G → ℝ) (l : G → ℕ) : ℝ :=
  ∑ g, if l g = 0 then 0 else price g

/-- A quadratic minorant for the objective uses only the constrained moments. -/
noncomputable def quadratic (b : ℝ) (a : G → ℝ) (d : G → G → ℝ) (l : G → ℕ) : ℝ :=
  b + ∑ g, (a g * (l g : ℝ) +
    ∑ h, d g h * ((l g : ℝ) * ((l h : ℝ) - if g = h then 1 else 0)))

omit [DecidableEq U] in
private lemma eval_quadratic {P : PMF Ω} {L : Ω → G → ℕ}
    (ht : Matches c m P L) (b : ℝ) (a : G → ℝ) (d : G → G → ℝ) :
    pmfExpect P (fun w => quadratic b a d (L w)) =
    b + ∑ g, (a g * (#(frame c g) * firstRate U m) +
      ∑ h, d g h * (#(frame c g) * ((#(frame c h) : ℝ) -
        if g = h then 1 else 0) * secondRate U m)) := by
  unfold quadratic
  rw [pmfExpect_add, pmfExpect_const, pmfExpect_sum]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [pmfExpect_add, pmfExpect_smul, ht.1, pmfExpect_sum]
  congr 1
  exact sum_congr rfl fun h _ => by rw [pmfExpect_smul, ht.2]

/-- A lower quadratic bound on every feasible load with equality on the
proposed support certifies optimality against *all* admissible designs. -/
theorem optimal_of_quadratic (hm : m ≤ Fintype.card U) (hp : 0 < m)
    (P : PMF ↥(profiles c m)) (ht : Matches c m P Subtype.val)
    (f : (G → ℕ) → ℝ) (b : ℝ) (a : G → ℝ) (d : G → G → ℝ)
    (bound : ∀ l ∈ profiles c m, quadratic b a d l ≤ f l)
    (tight : ∀ l ∈ P.support, quadratic b a d l.val = f l.val) :
    IsLeast {z | ∃ D : SamplingDesign U, HasSampleSize D m ∧ PreservesSRS D m hm ∧
      pmfExpect D (fun s => f (counts c s)) = z} (pmfExpect P (fun l => f l.val)) := by
  refine ⟨(cost_attainable_iff c hm hp f _).mpr ⟨P, ht, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨Q, hQ, rfl⟩ := (cost_attainable_iff c hm hp f z).mp hz
  calc
    _ = pmfExpect P (fun l => quadratic b a d l.val) :=
      pmfExpect_congr_on_support P (fun l hl => (tight l hl).symm)
    _ = pmfExpect Q (fun l => quadratic b a d l.val) :=
      (eval_quadratic ht b a d).trans (eval_quadratic hQ b a d).symm
    _ ≤ _ := pmfExpect_mono Q (fun l => bound l.val l.property)

/-! ## An eight-sample exchange

Hwang (1986), J. Statist. Plann. Inference 13, 179–191. See also Ghorbani et
al., arXiv:1810.02296v2, Lemma 4, for the classical product construction.
We select the three outside units from at least two sites. This protects
the entire marginal load law of each site other than the one being improved.
-/

namespace Exchange


/-- Indices selecting the inside member of each of three exchange pairs. -/
private abbrev Mask := Finset (Fin 3)

/-- Parity weight of the sample indexed by a mask. -/
private noncomputable def signOf (b : Mask) : ℝ := (-1) ^ b.card

/-- Interchange the two members of a single pair. -/
private def toggle (i : Fin 3) (b : Mask) : Mask :=
  if i ∈ b then b.erase i else insert i b

private lemma twice (i : Fin 3) (b : Mask) : toggle i (toggle i b) = b := by
  by_cases hi : i ∈ b <;> simp [toggle, hi]

private lemma mem_toggle (i j : Fin 3) (b : Mask) (h : j ≠ i) :
    j ∈ toggle i b ↔ j ∈ b := by
  by_cases hi : i ∈ b <;> simp [toggle, hi, h]

private lemma sign_flip (i : Fin 3) (b : Mask) : signOf (toggle i b) = -signOf b := by
  by_cases hi : i ∈ b
  · have h := card_erase_add_one hi
    rw [toggle, ite_eq_left hi, signOf, signOf, ← h, pow_succ]
    ring
  simp [toggle, hi, signOf, pow_succ]

private lemma sign_choices (b : Mask) : signOf b = 1 ∨ signOf b = -1 := by
  have aux (k : ℕ) : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h <;> simp [h]
  exact aux _

private lemma cancel (i : Fin 3) (f : Mask → ℝ) (hf : ∀ b, f (toggle i b) = -f b) :
    ∑ b, f b = 0 := by
  let e : Mask ≃ Mask := ⟨toggle i, toggle i, twice i, twice i⟩
  have h : ∑ b, f (toggle i b) = ∑ b, f b := e.sum_comp f
  simp only [hf, sum_neg_distrib] at h
  linarith only [h]

private lemma cancel_independent (i : Fin 3) (f : Mask → ℝ)
    (hf : ∀ b, f (toggle i b) = f b) : ∑ b, signOf b * f b = 0 := by
  apply cancel i
  intro b
  rw [sign_flip, hf, neg_mul]

/-- Send each negative block to the positive block across the first pair. -/
private noncomputable def route (w : Mask → Finset U) (s : Finset U) : Finset U :=
  if h : ∃ b, w b = s then
    if signOf h.choose = -1 then w (toggle 0 h.choose) else s
  else s

omit [Fintype U] in
private lemma route_hit (w : Mask → Finset U) (hw : Function.Injective w) (b : Mask) :
    route w (w b) = if signOf b = -1 then w (toggle 0 b) else w b := by
  have h : ∃ a, w a = w b := ⟨_, rfl⟩
  rw [route, dite_eq_left h, hw h.choose_spec]

omit [Fintype U] in
private lemma route_out (w : Mask → Finset U) (s : Finset U) (h : ¬ ∃ a, w a = s) :
    route w s = s := by rw [route, dite_eq_right h]

omit [Fintype U] in
private lemma route_sum (w : Mask → Finset U) (hw : Function.Injective w)
    {S : Finset (Finset U)} (hS : ∀ b, w b ∈ S) (f : Finset U → ℝ) :
    (∑ s ∈ S, f (route w s)) - (∑ s ∈ S, f s) =
      ∑ b, signOf b * f (w b) := by
  let g (s : Finset U) := f (route w s) - f s
  have small : ∑ s ∈ S, g s = ∑ b, g (w b) := by
    rw [← sum_image hw.injOn]
    symm
    refine sum_subset (image_subset_iff.mpr fun i _ => hS i) ?_
    intro s _ hs
    have h : ¬ ∃ b, w b = s := by simpa only [mem_image, mem_univ, true_and] using hs
    simp [g, route_out w s h]
  rw [← sum_sub_distrib, small]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  apply cancel 0
  intro b
  unfold g
  rw [route_hit w hw, route_hit w hw, twice, sign_flip]
  rcases sign_choices b with h | h <;> norm_num [h]

/-- Push simple random sampling through the mass transfer on the eight samples. -/
private noncomputable def redesign (hm : m ≤ Fintype.card U) (w : Mask → Finset U) :
    SamplingDesign U := (simpleRandomSampling m hm).map (route w)

private lemma fixed (hm : m ≤ Fintype.card U) {w : Mask → Finset U}
    (hc : ∀ b, (w b).card = m) : HasSampleSize (redesign hm w) m := by
  intro s hs
  rw [redesign, PMF.support_map] at hs
  obtain ⟨a, ha, rfl⟩ := hs
  have ha' := mem_support_simpleRandomSampling.mp ha
  rw [route]
  split
  · split
    · exact hc _
    exact ha'
  exact ha'

private lemma shift (hm : m ≤ Fintype.card U) {w : Mask → Finset U}
    (hw : Function.Injective w) (hc : ∀ b, (w b).card = m) (f : Finset U → ℝ) :
    pmfExpect (redesign hm w) f - pmfExpect (simpleRandomSampling m hm) f =
      (Nat.choose (Fintype.card U) m : ℝ)⁻¹ * ∑ b, signOf b * f (w b) := by
  have hi (b) : w b ∈ powersetCard m univ := mem_powersetCard.mpr ⟨subset_univ _, hc b⟩
  rw [redesign, pmfExpect_map, simpleRandomSampling, pmfExpect_uniformOfFinset,
    pmfExpect_uniformOfFinset, ← mul_sub, card_powersetCard, card_univ]
  exact congrArg (_ * ·) (route_sum w hw hi f)

/-- Three pairs and a common remainder for the single-site perturbation. -/
private structure Kit (c : U → G) (g : G) (m : ℕ) where
  /-- Three distinct people at the site of interest. -/
  x : Fin 3 ↪ U
  /-- Their three distinct partners at other sites. -/
  y : Fin 3 ↪ U
  /-- The subset common to the eight possible samples. -/
  core : Finset U
  /-- All first members belong to the designated site. -/
  inside : ∀ i, c (x i) = g
  /-- No partner belongs to that site. -/
  outside : ∀ i, c (y i) ≠ g
  /-- The first two partners come from different sites. -/
  separate : c (y 0) ≠ c (y 1)
  /-- The common subset misses the designated site. -/
  avoids : ∀ u ∈ core, c u ≠ g
  /-- No partner is already in the common subset. -/
  fresh : ∀ i, y i ∉ core
  /-- Adding one member from each pair meets the sample size. -/
  size : core.card + 3 = m

namespace Kit

variable {g : G}

/-- The individual selected from the indicated pair. -/
private def pick (a : Kit c g m) (b : Mask) (i : Fin 3) : U :=
  if i ∈ b then a.x i else a.y i

/-- The size-m sample for the chosen mask. -/
private def block (a : Kit c g m) (b : Mask) : Finset U :=
  a.core ∪ univ.image (a.pick b)

omit [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G] in
private lemma different (a : Kit c g m) (i j : Fin 3) : a.x i ≠ a.y j := by
  intro h
  apply a.outside j
  rw [← h, a.inside]

omit [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G] in
private lemma disjoint_index (a : Kit c g m) {i j : Fin 3} (h : i ≠ j) (b t : Mask) :
    a.pick b i ≠ a.pick t j := by
  unfold pick
  split <;> split
  · exact fun e => h (a.x.injective e)
  · exact a.different i j
  · exact (a.different j i).symm
  · exact fun e => h (a.y.injective e)

omit [Fintype U] [Fintype G] [DecidableEq G] in
private lemma size_block (a : Kit c g m) (b : Mask) : (a.block b).card = m := by
  have hi : Function.Injective (a.pick b) := by
    intro i j h
    by_contra e
    exact a.disjoint_index e b b h
  have hd : Disjoint a.core (univ.image (a.pick b)) := by
    apply disjoint_left.mpr
    intro u hu he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    unfold pick at hu
    split at hu
    · exact a.avoids _ hu (a.inside i)
    exact a.fresh _ hu
  rw [block, card_union_of_disjoint hd, card_image_of_injective _ hi,
    card_univ, Fintype.card_fin, a.size]

omit [Fintype U] [Fintype G] [DecidableEq G] in
private lemma see_x (a : Kit c g m) (b : Mask) (i : Fin 3) :
    a.x i ∈ a.block b ↔ i ∈ b := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · exact (a.avoids _ h (a.inside i)).elim
    obtain ⟨j, _, he⟩ := mem_image.mp h
    unfold pick at he
    split at he
    next hj =>
      rw [← a.x.injective he]
      exact hj
    exact (a.different i j he.symm).elim
  intro h
  exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, ite_eq_left h⟩)

omit [Fintype U] [Fintype G] [DecidableEq G] in
private lemma injective (a : Kit c g m) : Function.Injective a.block := by
  intro b t h
  ext i
  rw [← a.see_x, ← a.see_x, h]

omit [Fintype U] [Fintype G] [DecidableEq G] in
private lemma unaffected (a : Kit c g m) {u : U} {i : Fin 3} (hx : a.x i ≠ u)
    (hy : a.y i ≠ u) (b : Mask) : u ∈ a.block (toggle i b) ↔ u ∈ a.block b := by
  simp only [block, mem_union, mem_image, mem_univ, true_and]
  apply or_congr_right
  apply exists_congr
  intro j
  by_cases h : j = i
  · subst j
    unfold pick
    split <;> split <;> simp [hx, hy]
  simp only [pick, mem_toggle i j b h]

omit [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G] in
private lemma exception (a : Kit c g m) (u : U) :
    ∃ r : Fin 3, ∀ i, i ≠ r → a.x i ≠ u ∧ a.y i ≠ u := by
  by_cases h : ∃ i, a.x i = u ∨ a.y i = u
  · obtain ⟨r, he⟩ := h
    refine ⟨r, fun i hi => ?_⟩
    rcases he with rfl | rfl
    · exact ⟨fun ha => hi (a.x.injective ha), (a.different r i).symm⟩
    exact ⟨a.different i r, fun ha => hi (a.y.injective ha)⟩
  push Not at h
  exact ⟨0, fun i _ => h i⟩

omit [Fintype U] [Fintype G] [DecidableEq G] in
private lemma unchanged_pair (a : Kit c g m) (u v : U) :
    ∑ b, signOf b * (inclusionIndicator u (a.block b) * inclusionIndicator v (a.block b)) = 0 := by
  obtain ⟨r, hr⟩ := a.exception u
  obtain ⟨s, hs⟩ := a.exception v
  obtain ⟨i, hi, hj⟩ : ∃ i : Fin 3, i ≠ r ∧ i ≠ s := by
    fin_cases r <;> fin_cases s <;> decide
  apply cancel_independent i
  intro b
  simp only [inclusionIndicator, a.unaffected (hr i hi).1 (hr i hi).2,
    a.unaffected (hs i hj).1 (hs i hj).2]

omit [Fintype U] [Fintype G] in
private lemma unchanged_load (a : Kit c g m) {h : G} (hh : h ≠ g) (f : ℕ → ℝ) :
    ∑ b, signOf b * f (counts c (a.block b) h) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, c (a.y i) ≠ h := by
    by_contra! he
    exact a.separate ((he 0).trans (he 1).symm)
  apply cancel_independent i
  intro b
  apply congrArg f
  apply congrArg card
  ext u
  by_cases e : c u = h
  · have hx : a.x i ≠ u := by intro r; exact hh (e.symm.trans (r ▸ a.inside i))
    have hy : a.y i ≠ u := by intro r; exact hi ((congrArg c r).trans e)
    simp only [mem_filter, a.unaffected hx hy, e]
  simp [e]

omit [Fintype U] [Fintype G] in
private lemma target_missed (a : Kit c g m) (b : Mask) :
    counts c (a.block b) g = 0 ↔ b = ∅ := by
  rw [counts, card_eq_zero]
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hx : a.x i ∈ (a.block b).filter (fun u => c u = g) :=
      mem_filter.mpr ⟨(a.see_x b i).mpr hi, a.inside i⟩
    rw [h] at hx
    exact notMem_empty _ hx
  rintro rfl
  ext u
  simp only [mem_filter, notMem_empty, iff_false]
  rintro ⟨hu, hg⟩
  rcases mem_union.mp hu with hu | hu
  · exact a.avoids u hu hg
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  exact a.outside i (by simpa [pick] using hg)

end Kit

omit [DecidableEq U] [Fintype U] in
/-- Embed three distinct individuals in the population. -/
private def triple (a b d : U) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    Fin 3 ↪ U where
  toFun := ![a, b, d]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, had, hbd, hab.symm, had.symm, hbd.symm]

omit [DecidableEq U] in
private lemma setup (c : U → G) (hs : Function.Surjective c)
    (hg : 3 ≤ Fintype.card G) (g : G)
    (hm : 3 ≤ m) (hx : 3 ≤ #(frame c g)) (hy : m ≤ Fintype.card U - #(frame c g)) :
    Nonempty (Kit c g m) := by
  classical
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := two_lt_card_iff.mp hx
  let x := triple a b d hab had hbd
  have hx' (i : Fin 3) : c (x i) = g := by
    fin_cases i
    · exact in_frame.mp ha
    · exact in_frame.mp hb
    exact in_frame.mp hd
  have h2 : 1 < #(univ.erase g) := by rw [card_erase_of_mem (mem_univ g), card_univ]; omega
  obtain ⟨k, l, hk, hl, hkl⟩ := one_lt_card_iff.mp h2
  obtain ⟨r, hr⟩ := hs k
  obtain ⟨s, hs'⟩ := hs l
  have hrg : c r ≠ g := by rw [hr]; exact (mem_erase.mp hk).1
  have hsg : c s ≠ g := by rw [hs']; exact (mem_erase.mp hl).1
  have crs : c r ≠ c s := by rw [hr, hs']; exact hkl
  have hrs : r ≠ s := fun he => crs (congrArg c he)
  let S := univ \ frame c g
  have hS : m ≤ S.card := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    exact hy
  obtain ⟨t, ht⟩ : (S \ {r, s}).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    have hle := card_le_card (sdiff_eq_empty_iff_subset.mp he)
    rw [card_pair hrs] at hle
    omega
  have htg := (mem_sdiff.mp (mem_sdiff.mp ht).1).2
  have htg' : c t ≠ g := fun e => htg (in_frame.mpr e)
  have hn := (mem_sdiff.mp ht).2
  simp only [mem_insert, mem_singleton, not_or] at hn
  let y := triple r s t hrs (Ne.symm hn.1) (Ne.symm hn.2)
  have hy' (i : Fin 3) : c (y i) ≠ g := by
    fin_cases i
    · exact hrg
    · exact hsg
    exact htg'
  have hys : univ.image y ⊆ S := by
    rintro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact mem_sdiff.mpr ⟨mem_univ _, fun hi => hy' i (in_frame.mp hi)⟩
  have hroom : m - 3 ≤ #(S \ univ.image y) := by
    rw [card_sdiff_of_subset hys, card_image_of_injective _ y.injective,
      card_univ, Fintype.card_fin]
    omega
  obtain ⟨C, hC⟩ := powersetCard_nonempty.mpr hroom
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hC
  refine ⟨⟨x, y, C, hx', hy', crs, ?_, ?_, by omega⟩⟩
  · intro u hu e
    exact (mem_sdiff.mp (mem_sdiff.mp (hsub hu)).1).2 (in_frame.mpr e)
  intro i hi
  exact (mem_sdiff.mp (hsub hi)).2 (mem_image_of_mem _ (mem_univ i))

/-- One unit of SRS sample mass can be removed from the visit probability
of a chosen site, preserving every other site's load distribution. -/
theorem one_site_change (c : U → G) (hs : Function.Surjective c)
    (hg : 3 ≤ Fintype.card G) (g : G) (hm : m ≤ Fintype.card U)
    (hp : 3 ≤ m) (hx : 3 ≤ #(frame c g)) (hy : m ≤ Fintype.card U - #(frame c g)) :
    ∃ D : SamplingDesign U, HasSampleSize D m ∧ PreservesSRS D m hm ∧
      (∀ h, h ≠ g → ∀ f : ℕ → ℝ, pmfExpect D (fun s => f (counts c s h)) =
        pmfExpect (simpleRandomSampling m hm) (fun s => f (counts c s h))) ∧
      pmfExpect D (fun s => if counts c s g = 0 then 1 else 0) =
        pmfExpect (simpleRandomSampling m hm) (fun s => if counts c s g = 0 then 1 else 0) +
          (Nat.choose (Fintype.card U) m : ℝ)⁻¹ := by
  obtain ⟨a⟩ := setup c hs hg g hp hx hy
  have hfixed := fixed hm a.size_block
  have he := shift hm a.injective a.size_block
  refine ⟨redesign hm a.block, hfixed, ?_, ?_, ?_⟩
  · apply (preservesSRS_iff_pairs _ _ _ (by omega) hfixed).mpr
    intro u v
    apply sub_eq_zero.mp
    rw [pairInclusionProb, pairInclusionProb, he, a.unchanged_pair, mul_zero]
  · intro h hh f
    apply sub_eq_zero.mp
    rw [he, a.unchanged_load hh, mul_zero]
  apply sub_eq_iff_eq_add'.mp
  rw [he]
  simp [a.target_missed, signOf, mul_ite]

end Exchange

section StrictSavings

/-- Cost contributed by one site when the sample is drawn. -/
private noncomputable def charge (c : U → G) (p : G → ℝ) (g : G) (s : Finset U) : ℝ :=
  if counts c s g = 0 then 0 else p g

omit [DecidableEq U] in
private lemma bill_sum (c : U → G) (p : G → ℝ) (D : SamplingDesign U) :
    pmfExpect D (fun s => visitBill p (counts c s)) =
      ∑ g, pmfExpect D (charge c p g) :=
  pmfExpect_sum D univ (charge c p)

omit [Fintype G] [DecidableEq U] in
private lemma bill_forced (hs : HasSampleSize D m)
    (g : G) (p : G → ℝ) (h : Fintype.card U - #(frame c g) < m) :
    pmfExpect D (charge c p g) = p g := by
  classical
  have he : pmfExpect D (charge c p g) = pmfExpect D (fun _ => p g) := by
    apply pmfExpect_congr_on_support
    intro s hD
    have hp : counts c s g ≠ 0 := by
      intro hn
      have hsub : s ⊆ univ \ frame c g := by
        intro u hu
        refine mem_sdiff.mpr ⟨mem_univ _, fun hx => ?_⟩
        have hi : u ∈ s.filter (fun x => c x = g) := mem_filter.mpr ⟨hu, in_frame.mp hx⟩
        exact (card_pos.mpr ⟨u, hi⟩).ne' hn
      have hle := card_le_card hsub
      rw [hs s hD, card_sdiff_of_subset (subset_univ _), card_univ] at hle
      exact h.not_ge hle
    exact ite_eq_right hp
  rw [he, pmfExpect_const]

omit [DecidableEq U] [Fintype G] in
private lemma bill_small (hs : HasSampleSize D m) (hM : Matches c m D (counts c))
    (g : G) (p : G → ℝ) (h : m ≤ 2 ∨ #(frame c g) ≤ 2) :
    pmfExpect D (charge c p g) =
      p g * (#(frame c g) * firstRate U m -
        (1 / 2) * (#(frame c g) * ((#(frame c g) : ℝ) - 1) * secondRate U m)) := by
  let L (s : Finset U) : ℝ := counts c s g
  have he : pmfExpect D (charge c p g) =
      pmfExpect D (fun s => p g * (L s - (1 / 2) * (L s * (L s - 1)))) := by
    apply pmfExpect_congr_on_support
    intro s hD
    have hl : counts c s g ≤ 2 := by
      rcases h with h | h
      · exact (card_filter_le _ _).trans ((hs s hD).le.trans h)
      exact (card_le_card (show s.filter (fun x => c x = g) ⊆ frame c g from
        fun u hu => in_frame.mpr (mem_filter.mp hu).2)).trans h
    change (if counts c s g = 0 then 0 else p g) = _
    unfold L
    have ht : counts c s g = 0 ∨ counts c s g = 1 ∨ counts c s g = 2 := by omega
    rcases ht with e | e | e <;> rw [e] <;> norm_num
  have hh := hM.2 g g
  simp only [↓reduceIte] at hh
  rw [he, pmfExpect_smul, pmfExpect_sub, pmfExpect_smul]
  unfold L
  rw [hM.1, hh]

/-- At least three labelled nonempty sites. An exact threshold for strict savings
under uniform precision with arbitrary nonnegative prices and capacities. -/
theorem strict_visit_saving_iff (c : U → G) (hc : Function.Surjective c)
    (hg : 3 ≤ Fintype.card G) (p : G → ℝ) (hp : ∀ g, 0 ≤ p g)
    (hm : m ≤ Fintype.card U) (hm' : 0 < m) :
    (∃ D : SamplingDesign U, HasSampleSize D m ∧ PreservesSRS D m hm ∧
      pmfExpect D (fun s => visitBill p (counts c s)) <
        pmfExpect (simpleRandomSampling m hm) (fun s => visitBill p (counts c s))) ↔
    3 ≤ m ∧ ∃ g, 0 < p g ∧ 3 ≤ #(frame c g) ∧ m ≤ Fintype.card U - #(frame c g) := by
  let S := simpleRandomSampling m hm
  have hS : HasSampleSize S m := fun _ h => mem_support_simpleRandomSampling.mp h
  have hP : PreservesSRS S m hm :=
    (preservesSRS_iff_pairs _ _ hm hm' hS).mpr (fun _ _ => rfl)
  have hM := matches_of_preservesSRS c hm hm' hS hP
  constructor
  · rintro ⟨D, hD, hd, hlt⟩
    have hN := matches_of_preservesSRS c hm hm' hD hd
    by_contra h
    apply hlt.ne
    rw [bill_sum, bill_sum]
    apply sum_congr rfl
    intro g _
    by_cases h0 : p g = 0
    · have he : charge c p g = fun _ => 0 := by
        funext s
        simp [charge, h0]
      rw [he, pmfExpect_const, pmfExpect_const]
    by_cases hu : m ≤ Fintype.card U - #(frame c g)
    · have hs : m ≤ 2 ∨ #(frame c g) ≤ 2 := by
        by_contra! he
        exact h ⟨he.1, g, (hp g).lt_of_ne (Ne.symm h0), he.2, hu⟩
      exact (bill_small hD hN g p hs).trans (bill_small hS hM g p hs).symm
    exact (bill_forced hD g p (lt_of_not_ge hu)).trans
      (bill_forced hS g p (lt_of_not_ge hu)).symm
  rintro ⟨h3, g, hw, hi, ho⟩
  obtain ⟨D, hD, hd, rest, hs⟩ := Exchange.one_site_change c hc hg g hm h3 hi ho
  refine ⟨D, hD, hd, ?_⟩
  have eq (h) (he : h ≠ g) : pmfExpect D (charge c p h) = pmfExpect S (charge c p h) :=
    rest h he (fun l => if l = 0 then 0 else p h)
  have drop : pmfExpect D (charge c p g) < pmfExpect S (charge c p g) := by
    have e (P : SamplingDesign U) : pmfExpect P (charge c p g) =
        p g - p g * pmfExpect P (fun s => if counts c s g = 0 then 1 else 0) := by
      have he (s : Finset U) : charge c p g s =
          p g - p g * (if counts c s g = 0 then 1 else 0) := by
        unfold charge
        split <;> ring
      rw [funext he]
      rw [pmfExpect_sub, pmfExpect_const, pmfExpect_smul]
    have hc' : 0 < (Nat.choose (Fintype.card U) m : ℝ) := by
      exact_mod_cast Nat.choose_pos hm
    rw [e, e, hs]
    unfold S
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (lt_add_of_pos_right _ (inv_pos.mpr hc')) hw) _
  rw [bill_sum, bill_sum]
  apply sum_lt_sum
  · intro h _
    by_cases he : h = g
    · subst h
      exact drop.le
    exact (eq h he).le
  exact ⟨g, mem_univ _, drop⟩

end StrictSavings

end SiteSampling
end StatLean.ExperimentalDesign
