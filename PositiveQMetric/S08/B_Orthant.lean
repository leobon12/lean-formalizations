import PositiveQMetric.Prelim.E23ReflectedSites
import PositiveQMetric.S08.InwardGrid

/-!
# SV-08.11: inward orthants, reflected labels and the ambient-face reduction (PR-SV-08-B)

Proposition 8.2, boundary details, paper text lines 1736–1754 (PDF pp. 32–33): "Shift each lattice
inward by an integer `a ≥ 8` of its mesh steps ... Reflect the site labels across each inward grid
boundary to find lattice routes, then fold the routes and use the original interior edge paths. A
site has at most `2^d` reflected copies ... A reflected connected bad component folds into one old
bad component, and its diameter changes by at most a dimensional factor. ... If a buffer touches an
ambient face, enlarge the obstacle by a fixed factor and move that coordinate of its center to the
face. Repeat in the other coordinates; at most `d` enlargements occur. At the sufficiently fine block
scales used later, opposite faces cannot both be encountered. This gives only finitely many orthant
geometries."

Blueprint SV-08.11 ("Proof, reflection and tail"; "Proof, reduction from an ambient cube"):

* `inwardFold` — the signed partial fold about the inward grid boundary `b`: a clipped coordinate
  `x_i` goes to `b_i + s_i |x_i - b_i|`, an unclipped coordinate is unchanged. It fixes the allowed
  inward region, maps into it, and maps adjacent sites to adjacent or equal sites
  (`inwardFold_mem`, `inwardFold_of_mem`, `inwardFold_sAdj`).
* `inwardFold_card_fiber_le` — at most `2^d` reflected copies of a site.
* `inwardFold_diameter` — a star-connected set loses at most a factor two of max-norm diameter.
* `s08_inward_reflected_bad_sites` — the reflected-label component tail: for labels with the
  finite-range product bound and small marginals (Lemma 2.8's hypotheses, `ProductBound`), the
  probability that a connected set of sites with **reflected** bad labels meets `A` and has
  max-norm diameter `> 4m` is at most `|A| 2^{-m}`. The original (unreflected) component estimate is
  applied to the folded component; **no** finite-range independence is claimed for the reflected
  field (its copies can be identical at large distance).
* `ambientFaceReduction` — after at most `d` fixed-factor enlargements, a box in an ambient box has
  every coordinate either interior with clearance `λ r'` from both faces, or centred on exactly one
  face with clearance from the opposite face (the "no opposite faces" scale hypothesis), i.e. one of
  `3^d` signed/interior configurations (`cfg : Fin d → Fin 3`).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-! ### The signed partial fold about the inward boundary -/

/-- Signs are `±1`. -/
def IsSignVec (clipped : Finset (Fin d)) (s : Fin d → ℤ) : Prop :=
  ∀ i ∈ clipped, s i = 1 ∨ s i = -1

/-- The allowed inward region: `s_i (x_i - b_i) ≥ 0` in clipped coordinates. -/
def inwardRegion (clipped : Finset (Fin d)) (s b : Fin d → ℤ) : Set (Zd d) :=
  {x | ∀ i ∈ clipped, 0 ≤ s i * (x i - b i)}

/-- Reflection of a site across the inward grid boundary in its clipped coordinates. -/
def inwardFold (clipped : Finset (Fin d)) (s b : Fin d → ℤ) (x : Zd d) : Zd d :=
  fun i => if i ∈ clipped then b i + s i * |x i - b i| else x i

theorem inwardFold_mem {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    (x : Zd d) : inwardFold clipped s b x ∈ inwardRegion clipped s b := by
  intro i hi
  simp only [inwardFold, hi, if_true, add_sub_cancel_left]
  rcases hs i hi with h | h <;> rw [h] <;> simp [abs_nonneg]

theorem inwardFold_of_mem {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    {x : Zd d} (hx : x ∈ inwardRegion clipped s b) : inwardFold clipped s b x = x := by
  funext i
  by_cases hi : i ∈ clipped
  · simp only [inwardFold, hi, if_true]
    have h := hx i hi
    rcases hs i hi with h1 | h1 <;> rw [h1] at h ⊢
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  · simp [inwardFold, hi]

/-- Coordinatewise the fold is `1`-Lipschitz. -/
theorem inwardFold_coord_le {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    (x y : Zd d) (i : Fin d) :
    |inwardFold clipped s b x i - inwardFold clipped s b y i| ≤ |x i - y i| := by
  by_cases hi : i ∈ clipped
  · simp only [inwardFold, hi, if_true, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    have hs1 : |s i| = 1 := by rcases hs i hi with h | h <;> rw [h] <;> norm_num
    rw [hs1, one_mul]
    calc |(|x i - b i| - |y i - b i|)| ≤ |(x i - b i) - (y i - b i)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |x i - y i| := by ring_nf
  · simp [inwardFold, hi]

/-- Folding maps adjacent sites to adjacent or equal sites. -/
theorem inwardFold_sAdj {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    {x y : Zd d} (hxy : SAdj x y) :
    inwardFold clipped s b x = inwardFold clipped s b y ∨
      SAdj (inwardFold clipped s b x) (inwardFold clipped s b y) := by
  by_cases he : inwardFold clipped s b x = inwardFold clipped s b y
  · exact Or.inl he
  · exact Or.inr ⟨he, fun i => (inwardFold_coord_le hs x y i).trans (hxy.2 i)⟩

/-- **At most `2^d` reflected copies.** Every fold fiber is contained in the image of the finite set
of sign choices `σ ∈ {±1}^d` acting by reflection about `b`. -/
theorem inwardFold_card_fiber_le {clipped : Finset (Fin d)} {s b : Fin d → ℤ}
    (hs : IsSignVec clipped s) (y : Zd d) :
    ∃ T : Finset (Zd d), T.card ≤ 2 ^ d ∧ ∀ x, inwardFold clipped s b x = y → x ∈ T := by
  classical
  -- a site in the fiber is determined by the side of the boundary in each clipped coordinate
  let g : (Fin d → Bool) → Zd d := fun σ i =>
    if i ∈ clipped then (if σ i then b i + s i * (y i - b i) else b i - s i * (y i - b i)) else y i
  refine ⟨Finset.univ.image g, ?_, fun x hx => ?_⟩
  · calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin d → Bool)).card :=
          Finset.card_image_le
      _ = 2 ^ d := by simp
  · rw [Finset.mem_image]
    refine ⟨fun i => decide (b i ≤ x i), Finset.mem_univ _, ?_⟩
    funext i
    have hxi := congrFun hx i
    simp only [inwardFold] at hxi
    simp only [g]
    by_cases hi : i ∈ clipped
    · simp only [hi, if_true] at hxi ⊢
      by_cases hpos : b i ≤ x i
      · simp only [hpos, decide_true, if_true]
        rw [abs_of_nonneg (by omega)] at hxi
        rcases hs i hi with h1 | h1 <;> rw [h1] at hxi ⊢ <;> linarith
      · simp only [hpos, decide_false]
        rw [abs_of_neg (by omega)] at hxi
        rcases hs i hi with h1 | h1 <;> rw [h1] at hxi ⊢ <;> simp <;> linarith
    · simp only [hi, if_false] at hxi ⊢
      exact hxi.symm

/-- **Folded diameter.** For a star-connected set, the max-norm diameter is at most twice the
diameter of its fold. Connectivity is essential (a clipped coordinate may change side). -/
theorem inwardFold_diameter {clipped : Finset (Fin d)} {s b : Fin d → ℤ}
    (hs : IsSignVec clipped s) {S : Set (Zd d)} (hS : ConnIn S SAdj) {D : ℤ} (hD : 0 ≤ D)
    (hfold : ∀ x ∈ S, ∀ y ∈ S,
      WithinInf D (inwardFold clipped s b x) (inwardFold clipped s b y)) :
    ∀ x ∈ S, ∀ y ∈ S, WithinInf (2 * D) x y := by
  intro x hx y hy i
  have hxy := hfold x hx y hy i
  by_cases hi : i ∈ clipped
  · have hs1 : |s i| = 1 := by rcases hs i hi with h | h <;> rw [h] <;> norm_num
    have hfd : ∀ u ∈ S, ∀ v ∈ S, |(|u i - b i| - |v i - b i|)| ≤ D := by
      intro u hu v hv
      have h := hfold u hu v hv i
      simp only [inwardFold, hi, if_true, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hs1,
        one_mul] at h
      exact h
    have hzero (hlo : min (x i) (y i) ≤ b i) (hhi : b i ≤ max (x i) (y i)) :
        |x i - y i| ≤ 2 * D := by
      obtain ⟨z, hz, hzb⟩ := exists_mem_apply_eq_of_reflTransGen
        (fun _ _ h => h.2) hx (hS x hx y hy) i (b i) hlo hhi
      have hxD : |x i - b i| ≤ D := by simpa [hzb] using hfd x hx z hz
      have hyD : |y i - b i| ≤ D := by simpa [hzb] using hfd y hy z hz
      calc |x i - y i| = |(x i - b i) - (y i - b i)| := by ring_nf
        _ ≤ |x i - b i| + |y i - b i| := abs_sub _ _
        _ ≤ D + D := add_le_add hxD hyD
        _ = 2 * D := by ring
    have h' := hfd x hx y hy
    rcases le_total (b i) (x i) with hx0 | hx0 <;>
      rcases le_total (b i) (y i) with hy0 | hy0
    · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ x i - b i),
        abs_of_nonneg (by omega : (0 : ℤ) ≤ y i - b i)] at h'
      calc |x i - y i| = |(x i - b i) - (y i - b i)| := by ring_nf
        _ ≤ D := h'
        _ ≤ 2 * D := by omega
    · exact hzero (by omega) (by omega)
    · exact hzero (by omega) (by omega)
    · rw [abs_of_nonpos (by omega : x i - b i ≤ 0), abs_of_nonpos (by omega : y i - b i ≤ 0)] at h'
      calc |x i - y i| = |-(x i - b i) - -(y i - b i)| := by
            rw [show -(x i - b i) - -(y i - b i) = -(x i - y i) by ring, abs_neg]
        _ ≤ D := h'
        _ ≤ 2 * D := by omega
  · simp only [inwardFold, hi, if_false] at hxy
    exact hxy.trans (by omega)

/-- **Reflected-label component tail (SV-08.11, `orthant_records_tail`).** Let the original labels
`bad` satisfy the hypotheses of Lemma 2.8 (finite-range product bound and small marginals). For the
labels reflected across the inward grid boundary (`bad (inwardFold … y)` at site `y`), the probability
that a star-connected reflected-bad set meets the finite set `A` and has max-norm diameter `> 4m` is at
most `|A| 2^{-m}`. The proof folds the component into one original bad component and applies the
original estimate; no independence is asserted for the reflected field. -/
theorem s08_inward_reflected_bad_sites {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (bad : Zd d → Set Ω) (R : ℕ) (hind : ProductBound μ bad R)
    (hbad : ∀ x, μ (bad x) ≤ ((2 * (3 : ℝ≥0∞) ^ d)⁻¹) ^ ((R + 1) ^ d))
    {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    (A : Finset (Zd d)) (m : ℕ) :
    μ {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧
      (∀ y ∈ S, ω ∈ bad (inwardFold clipped s b y)) ∧
      (∃ z ∈ S, z ∈ A) ∧ ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf (4 * (m : ℤ)) y y'} ≤
      (A.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by
  classical
  let fold := inwardFold clipped s b
  have hsub : {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧
      (∀ y ∈ S, ω ∈ bad (fold y)) ∧
      (∃ z ∈ S, z ∈ A) ∧ ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf (4 * (m : ℤ)) y y'} ⊆
      {ω | ∃ T : Set (Zd d), ConnIn T SAdj ∧ (∀ y ∈ T, ω ∈ bad y) ∧
      (∃ z ∈ T, z ∈ A.image fold) ∧
      ∃ y ∈ T, ∃ y' ∈ T, ¬ WithinInf (2 * (m : ℤ)) y y'} := by
    rintro ω ⟨S, hconn, hS, ⟨z, hzS, hzA⟩, y, hy, y', hy', hfar⟩
    refine ⟨fold '' S, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
      exact reflTransGen_stepIn_map fold (fun x hx => Set.mem_image_of_mem _ hx)
        (fun _ _ h => inwardFold_sAdj hs h) (hconn x hx x' hx')
    · rintro _ ⟨x, hx, rfl⟩
      exact hS x hx
    · exact ⟨fold z, Set.mem_image_of_mem _ hzS, Finset.mem_image_of_mem _ hzA⟩
    · by_contra h
      push Not at h
      have hfold : ∀ x ∈ S, ∀ x' ∈ S, WithinInf (2 * (m : ℤ)) (fold x) (fold x') :=
        fun x hx x' hx' => h _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hx')
      have hsmall := inwardFold_diameter hs hconn (by positivity) hfold y hy y' hy'
      exact hfar (by simpa only [← mul_assoc, show (2 : ℤ) * 2 = 4 by norm_num] using hsmall)
  calc
    μ _ ≤ μ _ := measure_mono hsub
    _ ≤ ((A.image fold).card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m :=
      e23_sparse_bad_sites μ bad R hind hbad (A.image fold) m
    _ ≤ (A.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m :=
      mul_le_mul_left (by exact_mod_cast (Finset.card_image_le (s := A) (f := fold))) _

/-- On the allowed inward region the reflected labels are the original labels, so a reflected
route through allowed sites uses only original labels. -/
theorem inwardFold_label_eq {clipped : Finset (Fin d)} {s b : Fin d → ℤ}
    (hs : IsSignVec clipped s) {α : Type*} (lab : Zd d → α) {x : Zd d}
    (hx : x ∈ inwardRegion clipped s b) : lab (inwardFold clipped s b x) = lab x := by
  rw [inwardFold_of_mem hs hx]

/-! ### The ambient-face reduction -/

/-- A coordinate `i` of the box `(c, r)` is interior-cleared in the ambient box `[lo, hi]` with
buffer `λ`. -/
def FaceCleared (lo hi c : Fin d → ℝ) (r lam : ℝ) (i : Fin d) : Prop :=
  lo i + lam * r ≤ c i - r ∧ c i + r + lam * r ≤ hi i

/-- One enlargement-and-move round, iterated (the induction behind `ambientFaceReduction`). -/
theorem ambientFaceReduction_aux (lo hi c₀ : Fin d → ℝ) {r₀ lam : ℝ} (hr₀ : 0 < r₀)
    (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (F : Finset (Fin d)) (c : Fin d → ℝ) (r : ℝ), Fᶜ.card = n →
      r₀ ≤ r → r ≤ (2 + lam) ^ F.card * r₀ →
      (∀ i ∈ F, c i = lo i ∨ c i = hi i) → (∀ i, lo i ≤ c i ∧ c i ≤ hi i) →
      (∀ x : Fin d → ℝ, (∀ i, |x i - c₀ i| ≤ r₀) → ∀ i, |x i - c i| ≤ r) →
      ∃ (F' : Finset (Fin d)) (c' : Fin d → ℝ) (r' : ℝ),
        r₀ ≤ r' ∧ r' ≤ (2 + lam) ^ F'.card * r₀ ∧
        (∀ i ∈ F', c' i = lo i ∨ c' i = hi i) ∧ (∀ i, lo i ≤ c' i ∧ c' i ≤ hi i) ∧
        (∀ x : Fin d → ℝ, (∀ i, |x i - c₀ i| ≤ r₀) → ∀ i, |x i - c' i| ≤ r') ∧
        ∀ i ∉ F', FaceCleared lo hi c' r' lam i := by
  intro n
  induction n with
  | zero =>
    intro F c r hn hr0 hr hF hc hbox
    refine ⟨F, c, r, hr0, hr, hF, hc, hbox, fun i hi => ?_⟩
    have : i ∈ Fᶜ := Finset.mem_compl.mpr hi
    rw [Finset.card_eq_zero.mp hn] at this
    exact absurd this (Finset.notMem_empty i)
  | succ n ih =>
    intro F c r hn hr0 hr hF hc hbox
    classical
    by_cases hall : ∀ i ∉ F, FaceCleared lo hi c r lam i
    · exact ⟨F, c, r, hr0, hr, hF, hc, hbox, hall⟩
    push Not at hall
    obtain ⟨i, hiF, hnot⟩ := hall
    have hrpos : 0 < r := hr₀.trans_le hr0
    -- move coordinate `i` onto the face it is too close to, and enlarge by `2 + λ`
    let target : ℝ := if c i + r + lam * r ≤ hi i then lo i else hi i
    have htarget : |c i - target| ≤ (1 + lam) * r ∧ (target = lo i ∨ target = hi i) := by
      unfold FaceCleared at hnot
      simp only [target]
      split_ifs with h
      · have h' : c i - r < lo i + lam * r := by
          by_contra hc'; push Not at hc'; exact hnot ⟨by linarith, h⟩
        refine ⟨?_, Or.inl rfl⟩
        rw [abs_of_nonneg (by linarith [(hc i).1])]
        linarith
      · push Not at h
        refine ⟨?_, Or.inr rfl⟩
        rw [abs_of_nonpos (by linarith [(hc i).2])]
        linarith
    let c' : Fin d → ℝ := Function.update c i target
    have hcard : (insert i F)ᶜ.card = n := by
      have h1 : (insert i F)ᶜ = Fᶜ.erase i := by
        ext j; simp [Finset.mem_compl]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_compl.mpr hiF), hn]
      rfl
    have h2l : (1 : ℝ) ≤ 2 + lam := by linarith
    refine ih (insert i F) c' ((2 + lam) * r) hcard ?_ ?_ ?_ ?_ ?_
    · nlinarith
    · rw [Finset.card_insert_of_notMem hiF, pow_succ]
      calc (2 + lam) * r ≤ (2 + lam) * ((2 + lam) ^ F.card * r₀) :=
            mul_le_mul_of_nonneg_left hr (by linarith)
        _ = (2 + lam) ^ F.card * (2 + lam) * r₀ := by ring
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [c', Function.update_self]; exact htarget.2
      · have hji : j ≠ i := fun h => hiF (h ▸ hj)
        simp only [c', Function.update_of_ne hji]; exact hF j hj
    · intro j
      by_cases hji : j = i
      · subst hji
        simp only [c', Function.update_self]
        rcases htarget.2 with h | h <;> rw [h] <;>
          exact ⟨by linarith [(hc j).1, (hc j).2], by linarith [(hc j).1, (hc j).2]⟩
      · simp only [c', Function.update_of_ne hji]; exact hc j
    · intro x hx j
      have hxj := hbox x hx j
      by_cases hji : j = i
      · subst hji
        simp only [c', Function.update_self]
        calc |x j - target| = |(x j - c j) + (c j - target)| := by ring_nf
          _ ≤ |x j - c j| + |c j - target| := abs_add_le _ _
          _ ≤ r + (1 + lam) * r := add_le_add hxj htarget.1
          _ = (2 + lam) * r := by ring
      · simp only [c', Function.update_of_ne hji]
        nlinarith

/-- **SV-08.11, ambient-face reduction (`ambientFaceReduction`).** Let a box `(c, r)` lie in an
ambient box `[lo, hi]` (center inside), and assume the *no-opposite-face* scale condition
`(1 + λ)(2 + λ)^d r < hi_i - lo_i` in every coordinate. Then after at most `d` enlargements by the
fixed factor `2 + λ` there are a new center `c'` (inside the ambient box) and radius
`r ≤ r' ≤ (2+λ)^d r`, with `(c, r) ⊆ (c', r')`, such that every coordinate is in one of three
configurations `cfg i ∈ Fin 3`: `0` interior, with clearance `λ r'` from both faces; `1` centred on the
lower face, with clearance `λ r'` from the upper face; `2` centred on the upper face, with clearance
`λ r'` from the lower face. Hence there are at most `3^d` signed/interior configurations, each a
clipped orthant case with one half-space constraint per affected coordinate. -/
theorem ambientFaceReduction (lo hi c : Fin d → ℝ) {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hc : ∀ i, lo i ≤ c i ∧ c i ≤ hi i)
    (hscale : ∀ i, (1 + lam) * ((2 + lam) ^ d * r) < hi i - lo i) :
    ∃ (c' : Fin d → ℝ) (r' : ℝ) (cfg : Fin d → Fin 3),
      r ≤ r' ∧ r' ≤ (2 + lam) ^ d * r ∧ (∀ i, lo i ≤ c' i ∧ c' i ≤ hi i) ∧
      (∀ x : Fin d → ℝ, (∀ i, |x i - c i| ≤ r) → ∀ i, |x i - c' i| ≤ r') ∧
      ∀ i, (cfg i = 0 ∧ FaceCleared lo hi c' r' lam i) ∨
        (cfg i = 1 ∧ c' i = lo i ∧ c' i + r' + lam * r' ≤ hi i) ∨
        (cfg i = 2 ∧ c' i = hi i ∧ lo i + lam * r' ≤ c' i - r') := by
  classical
  obtain ⟨F, c', r', hr0, hr', hF, hc', hbox, hclear⟩ :=
    ambientFaceReduction_aux lo hi c hr hlam (∅ : Finset (Fin d))ᶜ.card ∅ c r
      rfl le_rfl (by simp) (by simp) hc (fun x hx => hx)
  have h2l : (1 : ℝ) ≤ 2 + lam := by linarith
  have hr'd : r' ≤ (2 + lam) ^ d * r := by
    refine hr'.trans (mul_le_mul_of_nonneg_right ?_ hr.le)
    exact pow_le_pow_right₀ h2l (by simpa using Finset.card_le_univ F)
  have hopp : ∀ i, (1 + lam) * r' < hi i - lo i := fun i =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr'd (by linarith)) (hscale i)
  refine ⟨c', r', fun i => if i ∈ F then (if c' i = lo i then 1 else 2) else 0, hr0, hr'd, hc',
    hbox, fun i => ?_⟩
  by_cases hiF : i ∈ F
  · by_cases hlo : c' i = lo i
    · right; left
      refine ⟨by simp [hiF, hlo], hlo, ?_⟩
      have := hopp i; rw [hlo]; nlinarith
    · right; right
      have hhi : c' i = hi i := (hF i hiF).resolve_left hlo
      refine ⟨by simp [hiF, hlo], hhi, ?_⟩
      have := hopp i; rw [hhi]; nlinarith
  · left
    exact ⟨by simp [hiF], hclear i hiF⟩

end PositiveQMetric

#print axioms PositiveQMetric.inwardFold_sAdj
#print axioms PositiveQMetric.inwardFold_card_fiber_le
#print axioms PositiveQMetric.inwardFold_diameter
#print axioms PositiveQMetric.s08_inward_reflected_bad_sites
#print axioms PositiveQMetric.ambientFaceReduction
