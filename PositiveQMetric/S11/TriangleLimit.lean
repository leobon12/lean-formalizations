import PositiveQMetric.S11.Triangle
import PositiveQMetric.S11.Events
import PositiveQMetric.S11.Geodesics

/-!
# SV-11.8: the triangle inequality by cheap annular gluing

Proposition 12.3, paper §12.2 pp. 41–42, text lines 2262–2285 (the paragraph
"It remains to check the triangle inequality"). The limiting distance `D` is an
arbitrary nonnegative extended function on pairs; only its two epigraph clauses
(1.1)–(1.2) relative to the smooth prelimit length metrics are used. The annular
input is the all-point successful-annulus conclusion of SV-11.3 on the fixed
realization, and the prelimit input is the all-arm connector event of
Proposition 11.2 (SV-11.1), which holds eventually for each successful retained
annulus because its retained bit is eventually equal to its limit (SV-11.2).

No triangle-shaped hypothesis on the limit is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- The lower epigraph clause of `LSCTendsto`, read in `ENNReal`. -/
theorem lscTendsto_lower {α : Type*} [TopologicalSpace α]
    {F : ℕ → α × α → ℝ≥0∞} {f : α × α → ℝ≥0∞}
    (h : SupercriticalLQGUniqueness.LSCTendsto (fun n p => (F n p : EReal))
      (fun p => (f p : EReal)))
    {p : ℕ → α × α} {q : α × α} (hp : Tendsto p atTop (𝓝 q)) :
    f q ≤ liminf (fun n => F n (p n)) atTop := by
  have hm : Monotone ((↑) : ℝ≥0∞ → EReal) := EReal.coe_ennreal_strictMono.monotone
  have hmi : ((liminf (fun n => F n (p n)) atTop : ℝ≥0∞) : EReal) =
      liminf (fun n => (F n (p n) : EReal)) atTop :=
    hm.map_liminf_of_continuousAt _ continuous_coe_ennreal_ereal.continuousAt
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
  rw [hmi]
  exact h.1 p q hp

/-- The recovery clause of `LSCTendsto`, read in `ENNReal`. -/
theorem lscTendsto_recovery {α : Type*} [TopologicalSpace α]
    {F : ℕ → α × α → ℝ≥0∞} {f : α × α → ℝ≥0∞}
    (h : SupercriticalLQGUniqueness.LSCTendsto (fun n p => (F n p : EReal))
      (fun p => (f p : EReal))) (q : α × α) :
    ∃ p : ℕ → α × α, Tendsto p atTop (𝓝 q) ∧
      Tendsto (fun n => F n (p n)) atTop (𝓝 (f q)) := by
  obtain ⟨p, hp, hFp⟩ := h.2 q
  exact ⟨p, hp, by simpa only [Function.comp_def, EReal.toENNReal_coe] using
    EReal.continuous_toENNReal.continuousAt.tendsto.comp hFp⟩

/-- The epigraph limit of separating metrics vanishes on the diagonal. -/
theorem lscTendsto_self {α : Type*} [TopologicalSpace α]
    {Dn : ℕ → ExtMetric α} {f : α × α → ℝ≥0∞}
    (h : SupercriticalLQGUniqueness.LSCTendsto (fun n p => (Dn n p : EReal))
      (fun p => (f p : EReal))) (x : α) : f (x, x) = 0 := by
  have hl := lscTendsto_lower h (tendsto_const_nhds (x := ((x, x) : α × α)))
  simpa only [ExtMetric.self, liminf_const, nonpos_iff_eq_zero] using hl

/-- A metric path viewed as a curve on `[0,1]` in the ambient carrier. -/
def pathCurve {α : Type*} (E : ExtMetric α) {x y : α} (γ : Path (E.pt x) (E.pt y)) :
    ℝ → α := fun t => E.val (γ.extend t)

theorem pathCurve_isCurve {α : Type*} (E : ExtMetric α) {x y : α}
    (γ : Path (E.pt x) (E.pt y)) : E.IsCurve (pathCurve E γ) 0 1 :=
  ⟨zero_le_one, γ.continuous_extend.continuousOn⟩

theorem pathCurve_len {α : Type*} (E : ExtMetric α) {x y : α}
    (γ : Path (E.pt x) (E.pt y)) : E.len (pathCurve E γ) 0 1 = pathLength γ := rfl

@[simp] theorem pathCurve_zero {α : Type*} (E : ExtMetric α) {x y : α}
    (γ : Path (E.pt x) (E.pt y)) : pathCurve E γ 0 = x := by
  simp only [pathCurve, Path.extend_zero]; rfl

@[simp] theorem pathCurve_one {α : Type*} (E : ExtMetric α) {x y : α}
    (γ : Path (E.pt x) (E.pt y)) : pathCurve E γ 1 = y := by
  simp only [pathCurve, Path.extend_one]; rfl

/-- A length metric has near-minimizing metric paths at every finite distance. -/
theorem exists_near_minimizer {α : Type*} (E : ExtMetric α) (hE : E.IsLength)
    (x y : α) (hxy : E (x, y) < ∞) {η : ℝ} (hη : 0 < η) :
    ∃ γ : Path (E.pt x) (E.pt y), pathLength γ < E (x, y) + ENNReal.ofReal η := by
  obtain ⟨γ, hγ, _⟩ := E.exists_lipschitz_near_minimizer hE x y hxy hη
  exact ⟨γ, hγ⟩

/-- A working set inside the coordinate cube `obox z r` confines the whole
closed outer cube (convex-hull geometry of the band, proved in B_23). -/
theorem outer_closedSet_subset_obox {d : ℕ} (hd : 0 < d) (I O : RationalCube d)
    (hIO : closure I.openSet ⊆ O.openSet) {K : Set (Space d)}
    (hband : B_band I O ⊆ K) {z : Space d} {r : ℝ}
    (hK : K ⊆ HigherDimLFPP.DGZ.obox z r) :
    O.closedSet ⊆ HigherDimLFPP.DGZ.obox z r :=
  (B_outer_subset_band_hull hd I O hIO).trans
    ((convexHull_mono hband).trans (convexHull_min hK (HigherDimLFPP.DGZ.convex_obox z r)))

/-- Two distinct points admit a positive coordinate radius around the second
point whose coordinate cube avoids the first. -/
theorem exists_obox_avoiding {d : ℕ} {x z : Space d} (hxz : x ≠ z) :
    ∃ r : ℝ, 0 < r ∧ ∀ s, s ≤ r → x ∉ HigherDimLFPP.DGZ.obox z s := by
  have hcoord : ∃ j : Fin d, x j ≠ z j := by
    by_contra h
    push Not at h
    exact hxz (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hcoord
  refine ⟨|x j - z j|, abs_pos.mpr (sub_ne_zero.mpr hj), fun s hs hx => ?_⟩
  exact (not_lt_of_ge hs) (hx j)

/-- Choose an integer number of annuli making the gluing excess small. -/
theorem exists_nat_mul_div_lt {T ε : ℝ≥0∞} (hT : T ≠ ∞) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ T / N < ε := by
  by_cases hT0 : T = 0
  · exact ⟨1, one_pos, by simpa only [hT0, ENNReal.zero_div] using hε⟩
  have hq : ε / T ≠ 0 := (ENNReal.div_pos hε.ne' hT).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hq
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      simp only [Nat.cast_zero, ENNReal.inv_zero] at hN
      exact (not_top_lt hN).elim
    · exact h
  refine ⟨N, hNpos, ?_⟩
  rw [div_eq_mul_inv]
  calc T * (N : ℝ≥0∞)⁻¹ < T * (ε / T) :=
        ENNReal.mul_lt_mul_right hT0 hT hN
    _ = ε := ENNReal.mul_div_cancel hT0 hT

/-- SV-11.8: the epigraph limit of the prelimit smooth length metrics satisfies
the triangle inequality on the fixed realization. The annular density and the
eventual prelimit connector events are the SV-11.3 and SV-11.1/11.2 outputs; the
gluing itself is the deterministic estimate `prelimit_cheap_annular_gluing`. -/
theorem epiLimit_triangle {d : ℕ} {A : Type*} (hd : 0 < d)
    (Dn : ℕ → ExtMetric (Space d)) (hLen : ∀ n, (Dn n).IsLength)
    (hfinite : ∀ n x y, Dn n (x, y) < ∞) (hval : ∀ n, Continuous (Dn n).val)
    (D : Space d × Space d → ℝ≥0∞)
    (hD : SupercriticalLQGUniqueness.LSCTendsto (fun n p => (Dn n p : EReal))
      (fun p => (D p : EReal)))
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hConn : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitConnectorEvent (Dn n) (inner ann) (outer ann) (work ann) C0)
    (x z y : Space d) : D (x, y) ≤ D (x, z) + D (z, y) := by
  classical
  have hdiag := lscTendsto_self hD
  by_cases hxz : x = z
  · subst hxz; rw [hdiag, zero_add]
  by_cases hzy : z = y
  · subst hzy; rw [hdiag, add_zero]
  by_cases hLtop : D (x, z) + D (z, y) = ∞
  · rw [hLtop]; exact le_top
  set L := D (x, z) + D (z, y) with hLdef
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
  have hCL : (C0 : ℝ≥0∞) * L ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hLtop
  obtain ⟨N, hN, hNsmall⟩ := exists_nat_mul_div_lt hCL hε'
  -- Annuli around z avoiding x and y.
  obtain ⟨r1, hr1, hx1⟩ := exists_obox_avoiding hxz
  obtain ⟨r2, hr2, hy2⟩ := exists_obox_avoiding (Ne.symm hzy)
  set r := min r1 r2 with hr
  have hrpos : 0 < r := lt_min hr1 hr2
  obtain ⟨ann, hsucc, hinner, hwork, hdisj⟩ := hDensity z N r hrpos
  have hout (i : Fin N) : (outer (ann i)).closedSet ⊆ HigherDimLFPP.DGZ.obox z r :=
    outer_closedSet_subset_obox hd _ _ (hIO (ann i)) (hband (ann i)) (hwork i)
  have hxout (i : Fin N) : x ∉ (outer (ann i)).closedSet := fun h =>
    hx1 r (min_le_left _ _) (hout i h)
  have hyout (i : Fin N) : y ∉ (outer (ann i)).closedSet := fun h =>
    hy2 r (min_le_right _ _) (hout i h)
  -- Recovery endpoints for the two finite distances.
  obtain ⟨p, hp, hpD⟩ := lscTendsto_recovery hD (x, z)
  obtain ⟨q, hq, hqD⟩ := lscTendsto_recovery hD (z, y)
  have hp1 : Tendsto (fun n => (p n).1) atTop (𝓝 x) := hp.fst_nhds
  have hp2 : Tendsto (fun n => (p n).2) atTop (𝓝 z) := hp.snd_nhds
  have hq1 : Tendsto (fun n => (q n).1) atTop (𝓝 z) := hq.fst_nhds
  have hq2 : Tendsto (fun n => (q n).2) atTop (𝓝 y) := hq.snd_nhds
  -- Near-minimizing prelimit paths.
  have hη (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose γ hγ using fun n => exists_near_minimizer (Dn n) (hLen n) (p n).1 (p n).2
    (hfinite n _ _) (hη n)
  choose ρ hρ using fun n => exists_near_minimizer (Dn n) (hLen n) (q n).1 (q n).2
    (hfinite n _ _) (hη n)
  -- The eventual prelimit bound.
  let S : ℕ → ℝ≥0∞ := fun n =>
    Dn n (p n) + Dn n (q n) + 2 * ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hev : ∀ᶠ n in atTop, Dn n ((p n).1, (q n).2) ≤
      S n + (C0 : ℝ≥0∞) * (S n / N) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    have hall : ∀ᶠ n in atTop, ∀ i : Fin N,
        (p n).1 ∉ (outer (ann i)).closedSet ∧ (p n).2 ∈ (inner (ann i)).openSet ∧
        (q n).1 ∈ (inner (ann i)).openSet ∧ (q n).2 ∉ (outer (ann i)).closedSet ∧
        S11PrelimitConnectorEvent (Dn n) (inner (ann i)) (outer (ann i)) (work (ann i)) C0 := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [hp1.eventually ((outer (ann i)).isCompact_closedSet.isClosed.isOpen_compl.mem_nhds
          (hxout i)),
        hp2.eventually ((inner (ann i)).isOpen.mem_nhds (hinner i)),
        hq1.eventually ((inner (ann i)).isOpen.mem_nhds (hinner i)),
        hq2.eventually ((outer (ann i)).isCompact_closedSet.isClosed.isOpen_compl.mem_nhds
          (hyout i)),
        hConn (ann i) (hsucc i)] with n h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    filter_upwards [hall] with n hn
    let E := Dn n
    let P := pathCurve E (γ n)
    let R := pathCurve E (ρ n)
    have hPfin : E.len P 0 1 < ∞ := by
      rw [pathCurve_len]
      exact (hγ n).trans (ENNReal.add_lt_top.mpr ⟨hfinite n _ _, ENNReal.ofReal_lt_top⟩)
    have hRfin : E.len R 0 1 < ∞ := by
      rw [pathCurve_len]
      exact (hρ n).trans (ENNReal.add_lt_top.mpr ⟨hfinite n _ _, ENNReal.ofReal_lt_top⟩)
    have hglue := prelimit_cheap_annular_gluing hN E (hval n) P R
      (pathCurve_isCurve E (γ n)) (pathCurve_isCurve E (ρ n)) hPfin hRfin
      inner outer work ann (fun i => hIO (ann i)) (fun i => hband (ann i)) hdisj
      (fun i => by simpa only [P, pathCurve_one] using (hn i).2.1)
      (fun i h => by
        simp only [P, pathCurve_zero] at h
        exact (hn i).1 ((outer (ann i)).closure_subset_closedSet (subset_closure h)))
      (fun i => by simpa only [R, pathCurve_zero] using (hn i).2.2.1)
      (fun i h => by
        simp only [R, pathCurve_one] at h
        exact (hn i).2.2.2.1 ((outer (ann i)).closure_subset_closedSet (subset_closure h)))
      C0 (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      (fun i a b c e harmP harmR => by
        obtain ⟨s, hs, t, ht, β, hβK, hβlen⟩ :=
          (hn i).2.2.2.2 P R a b c e harmP harmR _ (hη n)
        exact ⟨s, hs, t, ht, β, hβK, hβlen⟩)
    have hPR : E.len P 0 1 + E.len R 0 1 ≤ S n := by
      rw [pathCurve_len, pathCurve_len]
      calc pathLength (γ n) + pathLength (ρ n)
          ≤ (Dn n (p n) + ENNReal.ofReal (1 / ((n : ℝ) + 1))) +
            (Dn n (q n) + ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by
            gcongr
            · exact (hγ n).le
            · exact (hρ n).le
        _ = S n := by simp only [S, two_mul]; ac_rfl
    simp only [P, R, pathCurve_zero, pathCurve_one] at hglue
    calc Dn n ((p n).1, (q n).2) ≤ _ := hglue
      _ ≤ S n + (C0 : ℝ≥0∞) * (S n / N) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        gcongr
  -- Pass to the limit.
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : Tendsto S atTop (𝓝 L) := by
    have h := (hpD.add hqD).add (ENNReal.Tendsto.const_mul hzero (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
    simpa only [mul_zero, add_zero, hLdef] using h
  have hbound : Tendsto (fun n => S n + (C0 : ℝ≥0∞) * (S n / N) +
      ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (L + (C0 : ℝ≥0∞) * (L / N) + 0)) := by
    refine (hS.add ?_).add hzero
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.div_const hS
      (Or.inr (by exact_mod_cast hN.ne'))) (Or.inr ENNReal.coe_ne_top)
  have hlow := lscTendsto_lower hD (hp1.prodMk_nhds hq2)
  have hlim : liminf (fun n => Dn n ((p n).1, (q n).2)) atTop ≤
      L + (C0 : ℝ≥0∞) * (L / N) := by
    have h := liminf_le_liminf hev
    rw [hbound.liminf_eq, add_zero] at h
    exact h
  calc D (x, y) ≤ L + (C0 : ℝ≥0∞) * (L / N) := hlow.trans hlim
    _ ≤ L + ε := by
      gcongr
      rw [← mul_div_assoc]
      exact hNsmall.le

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.epiLimit_triangle
