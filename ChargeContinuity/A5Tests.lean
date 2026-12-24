import PositiveQMetric.Appendix.A12Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# `StA5`, part 3: tests at all pairs of times; first and last hits

`Y` is a topological space of records (metrics, codes in `LSC(F × F)`, weights, balls), `G : Y × (X × X) → [0,∞]` a distance function which is jointly lsc, `f : C([0,1], X)`.

* `isClosed_forall_le`: "`G(f(u),f(v)) ≤ c ℓ (v-u)` for ALL `u ≤ v`" is closed;
* `measurableSet_forall_ge`: "`ℓ (v-u) ≤ K G_i(f(u),f(v))` for all `u ≤ v` with `f(u), f(v) ∈ F'` and all `i`" is Borel. This is "`K`-quasigeodesic in `F'`". ALL times, no rational times and no regularity of `G`: the violations with a fixed gap are the
  projection of a closed set along the compact square `[0,1]²`. With `G_i = D(·,·;F_i)`, `F_i` an exhaustion of an open set `U`, it is "quasigeodesic in `U`";
* `hitAfter A f u`, `hitBefore A f v`: first hit of `A` at or after the time `u` (value `1` without a hit), last hit at or before `v` (value `0` without a hit); lsc and usc in the path, the time AND the closed set (`A` = section of a closed set `C ⊆ Y × X`, for instance a ball with
  random centre and radius), so Borel;
* `lsc_iInf_hit`: `inf {G(f(t)) : f(t) ∈ A}` is lsc.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

theorem lsc_const_mul {T : Type*} [TopologicalSpace T] {G : T → ℝ≥0∞} (hG : LowerSemicontinuous G) {K : ℝ≥0∞} (hK : K ≠ ∞) : LowerSemicontinuous fun t => K * G t :=
  (ENNReal.continuous_const_mul hK).comp_lowerSemicontinuous hG fun _ _ h => mul_le_mul' le_rfl h

/-- `{G ≤ g}` is closed for `G` lsc and `g` continuous. -/
theorem isClosed_le_lsc {T : Type*} [TopologicalSpace T] {G g : T → ℝ≥0∞} (hG : LowerSemicontinuous G) (hg : Continuous g) : IsClosed {t | G t ≤ g t} :=
  hG.isClosed_epigraph.preimage (f := fun t => (t, g t)) (continuous_id.prodMk hg)

theorem lt_iff_exists_gap {a b : ℝ≥0∞} (hb : b ≠ ∞) : a < b ↔ ∃ n : ℕ, a + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ b := by
  constructor
  · intro h
    have h1 : Tendsto (fun n : ℕ => a + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (a + ENNReal.ofReal 0)) :=
      tendsto_const_nhds.add (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero, add_zero] at h1
    exact ((h1.eventually_lt_const h).exists).imp fun _ h => h.le
  · rintro ⟨n, h⟩
    have ha : a ≠ ∞ := ne_top_of_le_ne_top hb (le_self_add.trans h)
    exact (ENNReal.lt_add_right ha (ENNReal.ofReal_pos.2 (by positivity)).ne').trans_le h

theorem continuous_eval_left (u : Y → I) (f : Y → C(I, X)) (hu : Continuous u) (hf : Continuous f) : Continuous fun y => f y (u y) :=
  continuous_eval.comp (hf.prodMk hu)

/-- **"`G(f(u),f(v)) ≤ c ℓ (v-u)` for all `u ≤ v`" is a closed condition.** -/
theorem isClosed_forall_le {G : Y × (X × X) → ℝ≥0∞} (hG : LowerSemicontinuous G) (c : ℝ) :
    IsClosed {q : Y × (C(I, X) × ℝ) | ∀ u v : I, u ≤ v → G (q.1, (q.2.1 u, q.2.1 v)) ≤ ENNReal.ofReal (c * (q.2.2 * (v - u)))} := by
  simp only [ofPred_forall]
  refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
  refine isClosed_le_lsc (hG.comp (g := fun q : Y × (C(I, X) × ℝ) => (q.1, (q.2.1 u, q.2.1 v))) ?_) (ENNReal.continuous_ofReal.comp (by fun_prop))
  exact continuous_fst.prodMk (((continuous_eval_const u).comp (by fun_prop)).prodMk ((continuous_eval_const v).comp (by fun_prop)))

/-- **"`K`-quasigeodesic" is a Borel condition.** -/
theorem measurableSet_forall_ge [MeasurableSpace (Y × (C(I, X) × ℝ))] [OpensMeasurableSpace (Y × (C(I, X) × ℝ))] {ι : Type*} [Countable ι] {G : ι → Y × (X × X) → ℝ≥0∞}
    (hG : ∀ i, LowerSemicontinuous (G i)) {K : ℝ≥0∞} (hK : K ≠ ∞) {F : Set X} (hF : IsClosed F) :
    MeasurableSet {q : Y × (C(I, X) × ℝ) | ∀ u v : I, u ≤ v → q.2.1 u ∈ F → q.2.1 v ∈ F → ∀ i, ENNReal.ofReal (q.2.2 * (v - u)) ≤ K * G i (q.1, (q.2.1 u, q.2.1 v))} := by
  let C : ι → ℕ → Set ((Y × (C(I, X) × ℝ)) × (I × I)) := fun i n =>
    {p | p.2.1 ≤ p.2.2} ∩ {p | p.1.2.1 p.2.1 ∈ F} ∩ {p | p.1.2.1 p.2.2 ∈ F} ∩
      {p | K * G i (p.1.1, (p.1.2.1 p.2.1, p.1.2.1 p.2.2)) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ENNReal.ofReal (p.1.2.2 * (p.2.2 - p.2.1))}
  have h1 : Continuous fun p : (Y × (C(I, X) × ℝ)) × (I × I) => p.1.2.1 p.2.1 := continuous_eval.comp (by fun_prop : Continuous fun p : (Y × (C(I, X) × ℝ)) × (I × I) => (p.1.2.1, p.2.1))
  have h2 : Continuous fun p : (Y × (C(I, X) × ℝ)) × (I × I) => p.1.2.1 p.2.2 := continuous_eval.comp (by fun_prop : Continuous fun p : (Y × (C(I, X) × ℝ)) × (I × I) => (p.1.2.1, p.2.2))
  have hC : ∀ i n, IsClosed (C i n) := fun i n => by
    refine (((isClosed_le (by fun_prop) (by fun_prop)).inter (hF.preimage h1)).inter (hF.preimage h2)).inter (isClosed_le_lsc ?_ (ENNReal.continuous_ofReal.comp (by fun_prop)))
    exact ((lsc_const_mul (hG i) hK).comp (g := fun p : (Y × (C(I, X) × ℝ)) × (I × I) => (p.1.1, (p.1.2.1 p.2.1, p.1.2.1 p.2.2))) (continuous_fst.fst.prodMk (h1.prodMk h2))).add
      continuous_const.lowerSemicontinuous
  have h3 : MeasurableSet (⋃ (i : ι) (n : ℕ), Prod.fst '' C i n) := .iUnion fun i => .iUnion fun n => (isClosedMap_fst_of_compactSpace _ (hC i n)).measurableSet
  convert h3.compl using 1
  ext q
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · rintro h i n ⟨⟨q', u, v⟩, ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, rfl⟩
    exact absurd (h u v h4 h5 h6 i) (not_le.2 ((lt_iff_exists_gap ENNReal.ofReal_ne_top).2 ⟨n, h7⟩))
  · intro h u v h4 h5 h6 i
    by_contra h7
    obtain ⟨n, hn⟩ := (lt_iff_exists_gap ENNReal.ofReal_ne_top).1 (not_le.1 h7)
    exact h i n ⟨(q, u, v), ⟨⟨⟨h4, h5⟩, h6⟩, hn⟩, rfl⟩

/-! ### First and last hits -/

/-- **first hit of `A` at or after the time `u`**, `1` if there is none -/
def hitAfter (A : Set X) (f : C(I, X)) (u : ℝ) : ℝ := sInf (insert 1 {s | ∃ h : s ∈ I, u ≤ s ∧ f ⟨s, h⟩ ∈ A})

/-- **last hit of `A` at or before the time `v`**, `0` if there is none -/
def hitBefore (A : Set X) (f : C(I, X)) (v : ℝ) : ℝ := sSup (insert 0 {s | ∃ h : s ∈ I, s ≤ v ∧ f ⟨s, h⟩ ∈ A})

theorem isClosed_hits {A : Set X} (hA : IsClosed A) (f : C(I, X)) {J : Set ℝ} (hJ : IsClosed J) : IsClosed {s | ∃ h : s ∈ I, s ∈ J ∧ f ⟨s, h⟩ ∈ A} := by
  have h : IsClosed ((↑) '' ({s : I | (s : ℝ) ∈ J} ∩ f ⁻¹' A) : Set ℝ) := isClosed_Icc.isClosedMap_subtype_val _ ((hJ.preimage continuous_subtype_val).inter (hA.preimage f.continuous))
  convert h using 1
  ext s
  exact ⟨fun ⟨h, h1, h2⟩ => ⟨⟨s, h⟩, ⟨h1, h2⟩, rfl⟩, fun ⟨t, h, e⟩ => e ▸ ⟨t.2, h.1, h.2⟩⟩

variable {A : Set X} {f : C(I, X)} {u v : ℝ}

theorem hitAfter_mem_insert (hA : IsClosed A) : hitAfter A f u ∈ insert 1 {s | ∃ h : s ∈ I, u ≤ s ∧ f ⟨s, h⟩ ∈ A} := by
  refine IsClosed.csInf_mem ?_ (insert_nonempty _ _) ⟨0, ?_⟩
  · exact isClosed_singleton.union (isClosed_hits hA f (isClosed_Ici (a := u)))
  · rintro s (rfl | ⟨h, -⟩); exacts [zero_le_one, h.1]

theorem hitBefore_mem_insert (hA : IsClosed A) : hitBefore A f v ∈ insert 0 {s | ∃ h : s ∈ I, s ≤ v ∧ f ⟨s, h⟩ ∈ A} := by
  refine IsClosed.csSup_mem ?_ (insert_nonempty _ _) ⟨1, ?_⟩
  · exact isClosed_singleton.union (isClosed_hits hA f (isClosed_Iic (a := v)))
  · rintro s (rfl | ⟨h, -⟩); exacts [zero_le_one, h.2]

theorem hitAfter_le {s : I} (hs : u ≤ s) (h : f s ∈ A) : hitAfter A f u ≤ s :=
  csInf_le ⟨0, by rintro s (rfl | ⟨h, -⟩); exacts [zero_le_one, h.1]⟩ (mem_insert_of_mem _ ⟨s.2, hs, h⟩)

theorem le_hitBefore {s : I} (hs : s ≤ v) (h : f s ∈ A) : s ≤ hitBefore A f v :=
  le_csSup ⟨1, by rintro s (rfl | ⟨h, -⟩); exacts [zero_le_one, h.2]⟩ (mem_insert_of_mem _ ⟨s.2, hs, h⟩)

theorem hitAfter_mem_I (hA : IsClosed A) : hitAfter A f u ∈ I := by
  rcases hitAfter_mem_insert (f := f) (u := u) hA with h | ⟨h, -⟩
  · rw [h]; exact ⟨zero_le_one, le_rfl⟩
  · exact h

theorem hitBefore_mem_I (hA : IsClosed A) : hitBefore A f v ∈ I := by
  rcases hitBefore_mem_insert (f := f) (v := v) hA with h | ⟨h, -⟩
  · rw [h]; exact ⟨le_rfl, zero_le_one⟩
  · exact h

/-- if there is a hit, `hitAfter` is one -/
theorem hitAfter_spec (hA : IsClosed A) {s : I} (hs : u ≤ s) (h : f s ∈ A) : u ≤ hitAfter A f u ∧ f ⟨hitAfter A f u, hitAfter_mem_I hA⟩ ∈ A := by
  rcases hitAfter_mem_insert (f := f) (u := u) hA with h1 | ⟨h1, h2, h3⟩
  · have h2 : s = 1 := le_antisymm s.2.2 (h1.symm.le.trans (hitAfter_le hs h))
    have h3 : (⟨hitAfter A f u, hitAfter_mem_I hA⟩ : I) = s := Subtype.ext (by rw [h2]; exact h1)
    exact ⟨h1 ▸ hs.trans s.2.2, h3 ▸ h⟩
  · exact ⟨h2, h3⟩

theorem hitBefore_spec (hA : IsClosed A) {s : I} (hs : s ≤ v) (h : f s ∈ A) : hitBefore A f v ≤ v ∧ f ⟨hitBefore A f v, hitBefore_mem_I hA⟩ ∈ A := by
  rcases hitBefore_mem_insert (f := f) (v := v) hA with h1 | ⟨h1, h2, h3⟩
  · have h2 : s = 0 := le_antisymm ((le_hitBefore hs h).trans h1.le) s.2.1
    have h3 : (⟨hitBefore A f v, hitBefore_mem_I hA⟩ : I) = s := Subtype.ext (by rw [h2]; exact h1)
    exact ⟨h1 ▸ s.2.1.trans hs, h3 ▸ h⟩
  · exact ⟨h2, h3⟩

/-- **The first hit is lsc in the closed set, the path and the starting time.** -/
theorem lsc_hitAfter {C : Set (Y × X)} (hC : IsClosed C) : LowerSemicontinuous fun q : Y × (C(I, X) × ℝ) => hitAfter {x | (q.1, x) ∈ C} q.2.1 q.2.2 := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  have hs : ∀ y, IsClosed {x | (y, x) ∈ C} := fun y => hC.preimage (by fun_prop)
  by_cases hc : 1 ≤ c
  · convert isClosed_univ using 1
    exact eq_univ_of_forall fun q => (hitAfter_mem_I (hs q.1)).2.trans hc
  · have h1 : IsClosed {p : (Y × (C(I, X) × ℝ)) × I | (p.1.1, p.1.2.1 p.2) ∈ C ∧ p.1.2.2 ≤ p.2 ∧ (p.2 : ℝ) ≤ c} :=
      (hC.preimage (continuous_fst.fst.prodMk (continuous_eval.comp (by fun_prop : Continuous fun p : (Y × (C(I, X) × ℝ)) × I => (p.1.2.1, p.2))))).inter
        ((isClosed_le (f := fun p : (Y × (C(I, X) × ℝ)) × I => p.1.2.2) (g := fun p => (p.2 : ℝ)) (by fun_prop) (by fun_prop)).inter
          (isClosed_le (f := fun p : (Y × (C(I, X) × ℝ)) × I => (p.2 : ℝ)) (g := fun _ => c) (by fun_prop) (by fun_prop)))
    convert isClosedMap_fst_of_compactSpace _ h1 using 1
    ext q
    constructor
    · intro h
      rcases hitAfter_mem_insert (f := q.2.1) (u := q.2.2) (hs q.1) with h2 | ⟨h2, h3, h4⟩
      · exact absurd (h2 ▸ h) hc
      · exact ⟨(q, ⟨_, h2⟩), ⟨h4, h3, h⟩, rfl⟩
    · rintro ⟨⟨q', s⟩, ⟨h2, h3, h4⟩, rfl⟩
      exact (hitAfter_le (A := {x | (q'.1, x) ∈ C}) h3 h2).trans h4

/-- **The last hit is usc in the closed set, the path and the final time.** -/
theorem usc_hitBefore {C : Set (Y × X)} (hC : IsClosed C) : UpperSemicontinuous fun q : Y × (C(I, X) × ℝ) => hitBefore {x | (q.1, x) ∈ C} q.2.1 q.2.2 := by
  refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  have hs : ∀ y, IsClosed {x | (y, x) ∈ C} := fun y => hC.preimage (by fun_prop)
  by_cases hc : c ≤ 0
  · convert isClosed_univ using 1
    exact eq_univ_of_forall fun q => hc.trans (hitBefore_mem_I (hs q.1)).1
  · have h1 : IsClosed {p : (Y × (C(I, X) × ℝ)) × I | (p.1.1, p.1.2.1 p.2) ∈ C ∧ p.2 ≤ p.1.2.2 ∧ c ≤ (p.2 : ℝ)} :=
      (hC.preimage (continuous_fst.fst.prodMk (continuous_eval.comp (by fun_prop : Continuous fun p : (Y × (C(I, X) × ℝ)) × I => (p.1.2.1, p.2))))).inter
        ((isClosed_le (f := fun p : (Y × (C(I, X) × ℝ)) × I => (p.2 : ℝ)) (g := fun p => p.1.2.2) (by fun_prop) (by fun_prop)).inter
          (isClosed_le (f := fun _ : (Y × (C(I, X) × ℝ)) × I => c) (g := fun p => (p.2 : ℝ)) (by fun_prop) (by fun_prop)))
    convert isClosedMap_fst_of_compactSpace _ h1 using 1
    ext q
    constructor
    · intro h
      rcases hitBefore_mem_insert (f := q.2.1) (v := q.2.2) (hs q.1) with h2 | ⟨h2, h3, h4⟩
      · exact absurd (h2 ▸ h) hc
      · exact ⟨(q, ⟨_, h2⟩), ⟨h4, h3, h⟩, rfl⟩
    · rintro ⟨⟨q', s⟩, ⟨h2, h3, h4⟩, rfl⟩
      exact h4.trans (le_hitBefore (A := {x | (q'.1, x) ∈ C}) h3 h2)

/-- **`inf {G(y, f(t)) : t ∈ [0,1], (y, f(t)) ∈ C}` is lsc** in the record `y` and the path. -/
theorem lsc_iInf_hit {C : Set (Y × X)} (hC : IsClosed C) {G : Y × X → ℝ≥0∞} (hG : LowerSemicontinuous G) :
    LowerSemicontinuous fun q : Y × C(I, X) => ⨅ t : I, ⨅ _ : (q.1, q.2 t) ∈ C, G (q.1, q.2 t) := by
  have h1 : Continuous fun p : (Y × C(I, X)) × I => (p.1.1, p.1.2 p.2) := continuous_fst.fst.prodMk (continuous_eval.comp (by fun_prop : Continuous fun p : (Y × C(I, X)) × I => (p.1.2, p.2)))
  refine Appendix.lowerSemicontinuous_iInf_compact_parameter (f := fun p : (Y × C(I, X)) × I => ⨅ _ : (p.1.1, p.1.2 p.2) ∈ C, G (p.1.1, p.1.2 p.2)) ?_
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  by_cases hc : c = ∞
  · subst hc; convert isClosed_univ using 1; exact eq_univ_of_forall fun p => (le_top : (⨅ _ : (p.1.1, p.1.2 p.2) ∈ C, G (p.1.1, p.1.2 p.2)) ≤ ∞)
  · convert (hC.preimage h1).inter ((hG.comp h1).isClosed_preimage c) using 1
    ext p
    by_cases hp : (p.1.1, p.1.2 p.2) ∈ C <;> simp [hp, hc]

end ChargeContinuity.A5
