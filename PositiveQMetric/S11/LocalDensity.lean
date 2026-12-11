import PositiveQMetric.S11.RationalPairs
import PositiveQMetric.S11.BoundaryDistances

/-!
# SV-11.16: local intrinsic rational density and one nonsingular component

Proposition 12.7, paper §12.3 p. 43–44, text lines 2316–2352 (the paragraph "Next let x be
nonsingular").

Route. Take a geodesic from the nonsingular point `x` to a distinct finite-distance point,
realized as the uniform limit of the original constant-speed prelimit near-minimizers
(SV-11.14, `exists_geodesic_with_prelimit_of_confinement`). The prelimit initial segments of
time length `t` have length at most `t L_n`; they cross one successful annulus around `x` whose
outer cube avoids the geodesic point at time `t`. The all-arm attachment event of the annulus
(Proposition 11.2) joins the crossing to its finite rational menu at cost at most `C0` times the
crossing length. Along a subsequence on which the menu vertex is a fixed rational `q`, the lower
epigraph clause (12.5) gives `D(x,q) ≤ (1 + C0) t L`.

SIMPLER than the paper's final paragraph: rather than extracting a limiting path from the
attached prelimit paths, we take the geodesic from `x` to `q` itself (SV-11.14). A path of length
below the positive compact-separation constant of `{x}` and the sphere of radius `a` cannot leave
the closed ball of radius `a` (Euclidean continuity of metric paths from bounded metric balls,
SV-11.15/.17). This gives the required path inside a compact subset of `U`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- Length of an initial segment of a Lipschitz metric path, read as a curve. -/
theorem pathCurve_len_le_of_lipschitz {α : Type*} (E : ExtMetric α) {x y : α}
    (γ : Path (E.pt x) (E.pt y)) {K : ℝ≥0} (hγ : LipschitzWith K γ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    E.len (pathCurve E γ) 0 t ≤ (K : ℝ≥0∞) * ENNReal.ofReal t := by
  have hL : LipschitzOnWith K γ.extend (Icc 0 t) := by
    intro s hs s' hs'
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht1⟩
    have hs'I : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.trans ht1⟩
    rw [Path.extend_apply γ hsI, Path.extend_apply γ hs'I]
    exact hγ ⟨s, hsI⟩ ⟨s', hs'I⟩
  calc E.len (pathCurve E γ) 0 t = eVariationOn (γ.extend ∘ id) (Icc 0 t) := rfl
    _ ≤ K * eVariationOn id (Icc (0 : ℝ) t) := hL.comp_eVariationOn_le (mapsTo_id _)
    _ = (K : ℝ≥0∞) * ENNReal.ofReal t := by rw [eVariationOn_id_Icc, sub_zero]

/-- A metric path whose endpoint-to-point distances are controlled stays near its start: if it
is Euclidean continuous and every point at Euclidean distance exactly `a` from the start has
distance at least `b` from it, a path of length `< b` stays in the closed ball of radius `a`. -/
theorem path_mem_closedBall_of_short {X : Type*} [MetricSpace X] (E : ExtMetric X)
    {x y : X} (γ : Path (E.pt x) (E.pt y)) (hγc : Continuous (E.val ∘ γ)) {a : ℝ} {b : ℝ≥0∞}
    (hsep : ∀ z, dist z x = a → b ≤ E (x, z)) (hlen : pathLength γ < b) (ha : 0 ≤ a) :
    ∀ t, E.val (γ t) ∈ closedBall x a := by
  intro t
  by_contra hout
  rw [mem_closedBall, not_le] at hout
  let f : unitInterval → ℝ := fun s => dist (E.val (γ s)) x
  have hf : Continuous f := hγc.dist continuous_const
  have h0 : f 0 = 0 := by
    simp only [f, Path.source]; exact dist_self x
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hf ⟨h0 ▸ ha, hout.le⟩
  have hb := hsep (E.val (γ s)) hs
  have hle : E (x, E.val (γ s)) ≤ pathLength γ := by
    have h := edist_path_apply_le_length γ 0 s
    rwa [Path.source] at h
  exact (not_lt_of_ge (hb.trans hle)) hlen

/-- The core estimate of SV-11.16: a nonsingular point has rational points at arbitrarily
small limiting distance. -/
theorem exists_rational_dist_lt {d : ℕ} {A : Type*} (hd : 0 < d)
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val)
    (hconfine : ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K)
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0)
    {x : Space d} (hx : D.toExtMetric.Nonsingular x) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ q : Fin d → ℚ, D (x, HigherDimLFPP.ratPt q) < θ := by
  classical
  obtain ⟨y, hyx, hxy⟩ := hx
  obtain ⟨xn, yn, γ, φ, δ, hφ, hxn, -, hlen, hunif, -, hspeed, -, hnear, hγlip⟩ :=
    exists_geodesic_with_prelimit_of_confinement D Dn hD hLen hfinite hval hconfine x y hxy
  set L := D (x, y) with hLdef
  have hLtop : L ≠ ∞ := hxy.ne
  have hLpos : 0 < L.toReal := ENNReal.toReal_pos
    (fun h => hyx ((D.toExtMetric.eq_zero_iff x y).mp h).symm) hLtop
  -- A target strictly below θ, as a positive real.
  set θr : ℝ := (min θ 1).toReal with hθr
  have hθr0 : 0 < θr := ENNReal.toReal_pos (lt_min hθ one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hθrθ : ENNReal.ofReal θr ≤ θ := by
    rw [hθr, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  set c : ℝ := (1 + (C0 : ℝ)) * L.toReal with hc
  have hcpos : 0 < c := by positivity
  set t : ℝ := min 1 (θr / (2 * c)) with htdef
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hct : c * t < θr := by
    have h1 : t ≤ θr / (2 * c) := min_le_right _ _
    have h2 : c * t ≤ c * (θr / (2 * c)) := mul_le_mul_of_nonneg_left h1 hcpos.le
    have h3 : c * (θr / (2 * c)) = θr / 2 := by field_simp
    linarith
  let tI : unitInterval := ⟨t, ht0.le, ht1⟩
  -- The geodesic point at time t differs from x, coordinatewise.
  have hδt : D.toExtMetric.val (δ tI) ≠ x := by
    intro h
    have hs := hspeed 0 tI
    rw [Path.source, h] at hs
    change D (x, x) = L * edist (0 : unitInterval) tI at hs
    rw [show D (x, x) = 0 from D.toExtMetric.self x] at hs
    have hpos : 0 < L * edist (0 : unitInterval) tI := by
      refine ENNReal.mul_pos (ENNReal.toReal_pos_iff.mp hLpos).1.ne' ?_
      exact (edist_pos.mpr (fun h0 => ht0.ne' (congrArg Subtype.val h0).symm)).ne'
    exact hpos.ne hs
  obtain ⟨r, hr, havoid⟩ := exists_obox_avoiding hδt
  obtain ⟨ann, hsucc, hinner, hwork, -⟩ := hDensity x 1 r hr
  let a0 := ann 0
  have hout : (outer a0).closedSet ⊆ HigherDimLFPP.DGZ.obox x r :=
    outer_closedSet_subset_obox hd _ _ (hIO a0) (hband a0) (hwork 0)
  have hδout : D.toExtMetric.val (δ tI) ∉ (outer a0).closedSet := fun h =>
    havoid r le_rfl (hout h)
  -- Eventual prelimit estimate along φ.
  let B : ℕ → ℝ≥0∞ := fun n => (1 + (C0 : ℝ≥0∞)) * ((pathLength (γ (φ n))).toNNReal *
    ENNReal.ofReal t) + ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hη (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hev : ∀ᶠ n in atTop, ∃ v ∈ menu a0,
      Dn (φ n) (xn (φ n), HigherDimLFPP.ratPt v) ≤ B n := by
    filter_upwards [(hxn.comp hφ.tendsto_atTop).eventually
        ((inner a0).isOpen.mem_nhds (hinner 0)),
      (hunif.tendsto_at tI).eventually
        ((outer a0).isCompact_closedSet.isClosed.isOpen_compl.mem_nhds hδout),
      hφ.tendsto_atTop.eventually (hAttach a0 (hsucc 0))] with n hin hfar hevent
    let m := φ n
    let E := Dn m
    let P := pathCurve E (γ m)
    have hP : E.IsCurve P 0 t := ⟨ht0.le, (γ m).continuous_extend.continuousOn⟩
    have hPe : ContinuousOn P (Icc 0 t) := (hval m).comp_continuousOn hP.2
    have hPlen : E.len P 0 t ≤ (pathLength (γ m)).toNNReal * ENNReal.ofReal t :=
      pathCurve_len_le_of_lipschitz E (γ m) (hγlip m) ht0.le ht1
    have hPfin : E.len P 0 t < ∞ := hPlen.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    have hP0 : P 0 ∈ (inner a0).openSet := by
      rw [show P 0 = xn m from pathCurve_zero E (γ m)]; exact hin
    have hPt : P t ∉ (outer a0).openSet := by
      intro h
      apply hfar
      have : P t = (Dn (φ n)).val (γ (φ n) tI) := by
        simp only [P, pathCurve, Path.extend_apply (γ m) (⟨ht0.le, ht1⟩ : t ∈ Icc (0 : ℝ) 1)]
        rfl
      exact this ▸ (outer a0).closure_subset_closedSet (subset_closure h)
    obtain ⟨s, s', hs, hss', hs't, hArm⟩ := B_extract_arm E hP hPe hPfin (inner a0) (outer a0)
      (hIO a0) ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ hP0 hPt
    obtain ⟨τ, hτ, v, hv, β, -, hβ⟩ := hevent P s s' hArm _ (hη n)
    refine ⟨v, hv, ?_⟩
    have hτI : τ ∈ Icc 0 t := ⟨hs.trans hτ.1, hτ.2.trans hs't⟩
    have harm : E.len P s s' ≤ E.len P 0 t := curveLength_mono (E.pt ∘ P) hs hs't
    have hpre : E (P 0, P τ) ≤ E.len P 0 t := dist_le_len_of_mem E P ⟨le_rfl, ht0.le⟩ hτI
    have hatt : E (P τ, HigherDimLFPP.ratPt v) ≤
        (C0 : ℝ≥0∞) * E.len P 0 t + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (edist_le_pathLength β).trans (hβ.trans (by gcongr))
    have hx0 : P 0 = xn m := pathCurve_zero E (γ m)
    calc Dn m (xn m, HigherDimLFPP.ratPt v) = E (P 0, HigherDimLFPP.ratPt v) := by rw [hx0]
      _ ≤ E (P 0, P τ) + E (P τ, HigherDimLFPP.ratPt v) := E.triangle _ _ _
      _ ≤ E.len P 0 t + ((C0 : ℝ≥0∞) * E.len P 0 t + ENNReal.ofReal (1 / ((n : ℝ) + 1))) :=
        add_le_add hpre hatt
      _ = (1 + (C0 : ℝ≥0∞)) * E.len P 0 t + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by ring
      _ ≤ B n := by dsimp only [B]; gcongr
  -- A single menu vertex occurs frequently.
  have hfreq : ∃ v ∈ menu a0, ∃ᶠ n in atTop,
      Dn (φ n) (xn (φ n), HigherDimLFPP.ratPt v) ≤ B n := by
    by_contra hno
    push Not at hno
    have hall : ∀ᶠ n in atTop, ∀ v ∈ menu a0,
        ¬ Dn (φ n) (xn (φ n), HigherDimLFPP.ratPt v) ≤ B n :=
      (menu a0).eventually_all.mpr fun v hv => by
        exact (hno v hv).mono fun n hn => not_le.mpr hn
    obtain ⟨n, hn1, hn2⟩ := (hev.and hall).exists
    obtain ⟨v, hv, hle⟩ := hn1
    exact hn2 v hv hle
  obtain ⟨v, -, hv⟩ := hfreq
  obtain ⟨ψ, hψ, hψv⟩ := extraction_of_frequently_atTop hv
  refine ⟨v, ?_⟩
  -- Lower clause along the subsequence φ ∘ ψ.
  have hσ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hlow := lscTendsto_lower (hD.comp_strictMono hσ)
    (p := fun k => (xn (φ (ψ k)), HigherDimLFPP.ratPt v))
    (((hxn.comp hσ.tendsto_atTop)).prodMk_nhds tendsto_const_nhds)
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hfinγ (n : ℕ) : pathLength (γ n) ≠ ∞ := ne_of_lt
    ((hnear n).trans (ENNReal.add_lt_top.mpr ⟨hfinite n _ _, ENNReal.ofReal_lt_top⟩))
  have hlenφ : Tendsto (fun n => ((pathLength (γ (φ n))).toNNReal : ℝ≥0∞)) atTop (𝓝 L) := by
    refine (hlen.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
    exact (ENNReal.coe_toNNReal (hfinγ (φ n))).symm
  have hB : Tendsto B atTop (𝓝 ((1 + (C0 : ℝ≥0∞)) * (L * ENNReal.ofReal t) + 0)) := by
    refine Tendsto.add ?_ hzero
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hlenφ
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr (by simp))
  have hup : liminf (fun k => Dn ((φ ∘ ψ) k) (xn (φ (ψ k)), HigherDimLFPP.ratPt v)) atTop ≤
      (1 + (C0 : ℝ≥0∞)) * (L * ENNReal.ofReal t) := by
    have h := (liminf_le_liminf (Eventually.of_forall hψv)).trans_eq
      (hB.comp hψ.tendsto_atTop).liminf_eq
    simpa only [add_zero, Function.comp_def] using h
  have hval_eq : (1 + (C0 : ℝ≥0∞)) * (L * ENNReal.ofReal t) = ENNReal.ofReal (c * t) := by
    rw [hc, ← ENNReal.ofReal_toReal hLtop, show (1 : ℝ≥0∞) + (C0 : ℝ≥0∞) =
      ENNReal.ofReal (1 + (C0 : ℝ)) by
        rw [ENNReal.ofReal_add zero_le_one C0.coe_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_coe_nnreal],
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg, mul_assoc]
  calc D (x, HigherDimLFPP.ratPt v) ≤ _ := hlow
    _ ≤ (1 + (C0 : ℝ≥0∞)) * (L * ENNReal.ofReal t) := hup
    _ = ENNReal.ofReal (c * t) := hval_eq
    _ < ENNReal.ofReal θr := (ENNReal.ofReal_lt_ofReal_iff hθr0).mpr hct
    _ ≤ θ := hθrθ

/-- SV-11.16 (Proposition 12.7, local intrinsic rational density): for a nonsingular `x`, an
open `U ∋ x` and `η > 0`, there is a rational `q ∈ U` and an actual metric path from `x` to `q`
inside a compact subset of `U` of length `< η`; in particular `Int D U x q < η`. -/
theorem local_intrinsic_rational_density {d : ℕ} {A : Type*} (hd : 0 < d)
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val)
    (hconfine : ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K)
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0)
    {x : Space d} (hx : D.toExtMetric.Nonsingular x) {U : Set (Space d)} (hU : IsOpen U)
    (hxU : x ∈ U) {η : ℝ} (hη : 0 < η) :
    ∃ q : Fin d → ℚ, ∃ hq : HigherDimLFPP.ratPt q ∈ U, ∃ K : Set (Space d),
      IsCompact K ∧ K ⊆ U ∧
      ∃ γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt (HigherDimLFPP.ratPt q)),
        (∀ t, D.toExtMetric.val (γ t) ∈ K) ∧ pathLength γ < ENNReal.ofReal η ∧
        D.toExtMetric.internal U (⟨x, hxU⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) <
          ENNReal.ofReal η := by
  obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  set a : ℝ := ε0 / 2 with ha
  have ha0 : 0 < a := by positivity
  have hKU : closedBall x a ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  have hsep0 := LSCMetric.compact_set_distance_pos D (isCompact_singleton (x := x))
    (isCompact_sphere x a) (by
      refine Set.disjoint_left.mpr fun z hz hzs => ?_
      rw [mem_singleton_iff] at hz
      subst hz
      rw [mem_sphere, dist_self] at hzs
      exact ha0.ne hzs)
  set b0 := ⨅ (u ∈ ({x} : Set (Space d))) (z ∈ sphere x a), D (u, z) with hb0
  have hsep : ∀ z, dist z x = a → b0 ≤ D.toExtMetric (x, z) := fun z hz =>
    iInf_le_of_le x (iInf_le_of_le (mem_singleton x)
      (iInf_le_of_le z (iInf_le_of_le (mem_sphere.mpr hz) le_rfl)))
  have hθ : 0 < min b0 (ENNReal.ofReal η) := lt_min hsep0 (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨q, hq⟩ := exists_rational_dist_lt hd D Dn hD hLen hfinite hval hconfine inner outer
    work success menu C0 hIO hband hDensity hAttach hx hθ
  obtain ⟨-, -, -, -, δ, -, -, -, -, -, hδc, -, hδlen, -, -⟩ :=
    exists_geodesic_with_prelimit_of_confinement D Dn hD hLen hfinite hval hconfine x
      (HigherDimLFPP.ratPt q) (hq.trans_le (min_le_right _ _) |>.trans ENNReal.ofReal_lt_top)
  have hδshort : pathLength δ < b0 := hδlen ▸ hq.trans_le (min_le_left _ _)
  have hδK := path_mem_closedBall_of_short D.toExtMetric δ hδc hsep hδshort ha0.le
  have hqU : HigherDimLFPP.ratPt q ∈ U := by
    have h := hKU (hδK 1)
    rwa [Path.target] at h
  have hδη : pathLength δ < ENNReal.ofReal η := hδlen ▸ hq.trans_le (min_le_right _ _)
  refine ⟨q, hqU, closedBall x a, isCompact_closedBall x a, hKU, δ, hδK, hδη, ?_⟩
  change internalEDist (D.toExtMetric.pt '' U) (D.toExtMetric.pt x)
    (D.toExtMetric.pt (HigherDimLFPP.ratPt q)) < ENNReal.ofReal η
  exact (internalEDist_le_pathLength (Y := D.toExtMetric.pt '' U) δ
    (fun t => (⟨D.toExtMetric.val (δ t), hKU (hδK t), rfl⟩ :
      δ t ∈ D.toExtMetric.pt '' U))).trans_lt hδη

/-- SV-11.16, component clause: every nonsingular point is at finite distance from every
rational point, given the finite rational pairwise distances of SV-11.10. Hence the nonsingular
points form a single finite-distance component containing all rational points. -/
theorem nonsingular_finite_to_rational {d : ℕ} {A : Type*} (hd : 0 < d)
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val)
    (hconfine : ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K)
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0)
    (hrat : ∀ p q : Fin d → ℚ, D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞)
    {x : Space d} (hx : D.toExtMetric.Nonsingular x) (p : Fin d → ℚ) :
    D (x, HigherDimLFPP.ratPt p) < ∞ := by
  obtain ⟨q, hq⟩ := exists_rational_dist_lt hd D Dn hD hLen hfinite hval hconfine inner outer
    work success menu C0 hIO hband hDensity hAttach hx one_pos
  exact (D.toExtMetric.triangle _ _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hq.trans ENNReal.one_lt_top, hrat q p⟩)

/-- SV-11.16, rational points are nonsingular (there are distinct rational points). -/
theorem rational_nonsingular {d : ℕ} (hd : 0 < d) (D : LSCMetric (Space d))
    (hrat : ∀ p q : Fin d → ℚ, D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞)
    (p : Fin d → ℚ) : D.toExtMetric.Nonsingular (HigherDimLFPP.ratPt p) := by
  classical
  let i : Fin d := ⟨0, hd⟩
  let p' : Fin d → ℚ := Function.update p i (p i + 1)
  show ∃ y, y ≠ HigherDimLFPP.ratPt p ∧ D (HigherDimLFPP.ratPt p, y) < ∞
  refine ⟨HigherDimLFPP.ratPt p', fun h => ?_, hrat p p'⟩
  have hi := congrArg (fun z : Space d => z i) h
  simp only [HigherDimLFPP.ratPt, p', Function.update_self] at hi
  have : ((p i + 1 : ℚ) : ℝ) = (p i : ℝ) := by exact_mod_cast hi
  norm_num at this

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.exists_rational_dist_lt
#print axioms PositiveQMetric.S11.local_intrinsic_rational_density
#print axioms PositiveQMetric.S11.nonsingular_finite_to_rational
#print axioms PositiveQMetric.S11.rational_nonsingular
