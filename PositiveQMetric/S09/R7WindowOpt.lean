import PositiveQMetric.S09.R7WindowUnif

/-!
# Round 7: section data only for marks with a nonempty affected set

`mark_penalty_increment_le` asks, for every mark, a window `J ⊇ Eset` of positive length over which the
kept core `K'` has a section with a level tail. At a target face perpendicular to the mark's coordinate the
affected set `Eset` is empty (the box misses `[left, right]`), but §8's closed-orthant core may lie in that
face, so no positive-length section of `K'` exists. Then the penalty does not increase at all; the data
can be taken on the **new mark itself** (`J` a short piece of `[left, right]`, a constant level).

* `MarkPenData`: the section/tail data of one mark (the hypotheses of `mark_penalty_increment_le`).
* `mark_penalty_empty`: `Eset = ∅` gives `dpen = 0` with no data.
* `network_refresh_log_increment_opt`, `conv_active_increment_net_free_opt`,
  `conv_active_increment_s08_face_unif_opt`: copies of the `…_win` statements of `R7Window`/`R7WindowUnif`
  asking, per mark, `Eset i = ∅ ∨ MarkPenData …` (and `0 < δ`).
-/

noncomputable section

open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The section/tail data of mark `i` over a window `J ⊇ Eset` (the hypotheses of
`mark_penalty_increment_le`). -/
def MarkPenData {d : ℕ} (T : NetworkGeometry d) (i : Fin 2) (Eset J : Set ℝ) (δ : ℝ) (Zc : ℝ → ℝ)
    (Aamp c : ℝ) (Kc : Set (Space d)) (Z' : Space d → ℝ) : Prop :=
  Eset ⊆ J ∧ MeasurableSet J ∧ volume J < ⊤ ∧ 0 < volume.real J ∧
    volume.real J ≤ δ * (T.right i - T.left i) ∧ Measurable Zc ∧ (∀ t ∈ J, 0 ≤ Zc t) ∧ 1 ≤ Aamp ∧
    (∀ u ≥ 0, volume.real {t | t ∈ J ∧ u < Zc t} ≤
      volume.real J * min 1 (Aamp * Real.exp (-c * u))) ∧
    (∀ t ∈ J, ∃ y ∈ Kc, T.coord i y = t ∧ Z' y ≤ Zc t)

/-- **An empty affected set needs no section data**: the penalty does not increase. -/
theorem mark_penalty_empty {d : ℕ} {T : NetworkGeometry d} (G G' : MarkedPolygonalNetwork T)
    (i : Fin 2) (Z Z' : NetworkBarrier d) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    {U : Set (Space d)} (hU : U ⊆ obox v r₀) (hZloc : ∀ x ∉ U, Z'.val x = Z.val x)
    (hret : (G.mark i).trace \ obox v r₁ ⊆ (G'.mark i).trace)
    (x : ℝ → Space d) (Nset : Set ℝ) (hN : volume Nset = 0)
    (hx : ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset → x t ∈ (G.mark i).trace ∧
      T.coord i (x t) = t ∧ ∀ y ∈ (G.mark i).trace, T.coord i y = t → Z.val (x t) ≤ Z.val y)
    {Eset : Set ℝ} (hEset : Eset = {t | t ∈ Icc (T.left i) (T.right i) ∧ x t ∈ obox v r₁})
    (hE : Eset = ∅) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    G'.penalty Z' i ≤ G.penalty Z i := by
  have hab := T.interval_pos i
  have hba : 0 < T.right i - T.left i := sub_pos.mpr hab
  obtain ⟨M, hM⟩ := (G'.mark i).isCompact_trace.exists_bound_of_continuousOn
    (Z'.val.continuous.continuousOn (s := (G'.mark i).trace))
  set Mp := max M 0 with hMp
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  set J := Icc (T.left i) (T.left i + δ' * (T.right i - T.left i)) with hJ
  have hJsub : J ⊆ Icc (T.left i) (T.right i) := by
    intro t ht
    refine ⟨ht.1, ht.2.trans ?_⟩
    nlinarith
  have hJlen : volume.real J = δ' * (T.right i - T.left i) := by
    rw [hJ, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have hJpos : 0 < volume.real J := by rw [hJlen]; positivity
  have h := mark_penalty_increment_le G G' i Z Z' v hr hU hZloc (G'.mark i) hret
    (Or.inr subset_rfl) x Nset hN hx hEset
    (by rw [hE]; exact MeasurableSet.empty) (by rw [hE]; exact empty_subset _) measurableSet_Icc
    measure_Icc_lt_top hJpos (δ := δ)
    (by rw [hJlen]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hba.le)
    (fun _ => Mp) measurable_const (fun _ _ => le_max_right _ _) hc
    (Aamp := Real.exp (c * Mp)) (Real.one_le_exp (by positivity))
    (by
      intro u hu
      by_cases huM : u < Mp
      · have h1 : 1 ≤ Real.exp (c * Mp) * Real.exp (-c * u) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        rw [min_eq_left h1, mul_one]
        exact measureReal_mono (fun t ht => ht.1) measure_Icc_lt_top.ne
      · have : {t | t ∈ J ∧ u < Mp} = ∅ := by
          ext t; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun _ => huM
        rw [this, measureReal_empty]
        exact mul_nonneg ENNReal.toReal_nonneg (le_min zero_le_one (by positivity)))
    (by
      intro t ht
      obtain ⟨y, hy, hyt⟩ := G'.covers i (hJsub ht)
      refine ⟨y, hy, hyt, ?_⟩
      have := hM y hy
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _)))
  obtain ⟨h1, -, h3, -, -⟩ := h
  have hℓ : volume.real Eset / (T.right i - T.left i) = 0 := by
    rw [hE, measureReal_empty, zero_div]
  have := h3 hℓ
  linarith

section Det

variable {d : ℕ} {T : NetworkGeometry d}

/-- **SV-09.19 from surgery outputs, refined window, section data only where needed** (copy of
`network_refresh_log_increment_win`). -/
theorem network_refresh_log_increment_opt (G : MarkedPolygonalNetwork T)
    (w w' : NetworkDensity d) (Z Z' : Fin 2 → NetworkBarrier d) (C : Scale)
    (lam : NetworkPenaltyParameter) {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : G.objective w Z C lam ≤ networkF T w Z C lam + ε)
    (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁) {U : Set (Space d)} (hU : U ⊆ obox v r₀)
    (hwloc : ∀ x ∉ U, w'.val x = w.val x) (hZloc : ∀ i, ∀ x ∉ U, (Z' i).val x = (Z i).val x)
    {A Kg : Set (Space d)} {Bg : ℝ≥0∞} (hBg : Bg ≠ ⊤)
    (hglob : SurgeryOut G.graph v r₀ r₁ A Kg (fun x => ENNReal.ofReal (w.val x)) Bg)
    (hA : A ⊆ T.ambient) (hAU : Disjoint A U)
    (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞)
    (hB : ∀ i, B i ≠ ⊤)
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (SurgeryOut (G.mark i) v r₀ r₁ (A' i) (K' i).trace (fun x => ENNReal.ofReal (w.val x)) (B i) ∧
        A' i ⊆ T.target i ∧ Disjoint (A' i) U ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ∩ Icc (T.left i) (T.right i) ⊆
          T.coord i '' (K' i).trace))
    (hlong : ∀ i, 2 * r₁ ≤ T.right i - T.left i)
    (x : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ) (hN : ∀ i, volume (Nset i) = 0)
    (hx : ∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → x i t ∈ (G.mark i).trace ∧
      T.coord i (x i t) = t ∧
      ∀ y ∈ (G.mark i).trace, T.coord i y = t → (Z i).val (x i t) ≤ (Z i).val y)
    (Eset J : Fin 2 → Set ℝ)
    (hEset : ∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧ x i t ∈ obox v r₁})
    (hEm : ∀ i, MeasurableSet (Eset i)) {δ : ℝ} (hδ : 0 < δ)
    (Zc : Fin 2 → ℝ → ℝ) (Aamp : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ i, Eset i = ∅ ∨
      MarkPenData T i (Eset i) (J i) δ (Zc i) (Aamp i) c (K' i).trace (Z' i).val) :
    ∃ dpen : Fin 2 → ℝ,
      (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
        (0 < volume.real (Eset i) / (T.right i - T.left i) →
          dpen i ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
            ((1 + Real.log (Aamp i)) +
              Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
        volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
      max (Real.log (networkF T w' Z' C lam) - Real.log (networkF T w Z C lam)) 0 ≤
        Real.log (1 + (Bg + (B 0 + B 1)).toReal / networkF T w Z C lam) +
          lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * C.val)) := by
  set W : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (w.val x) with hW
  obtain ⟨G', hG'U, _, hMret, _, hMor, _, hmass⟩ :=
    marked_exterior_surgery_win G v hr W hU hglob hA hAU A' (fun i => (K' i).trace) B hmark hlong
  have hpen : ∀ i, ∃ dp : ℝ, G'.penalty (Z' i) i ≤ G.penalty (Z i) i + dp ∧ 0 ≤ dp ∧
      (volume.real (Eset i) / (T.right i - T.left i) = 0 → dp = 0) ∧
      (0 < volume.real (Eset i) / (T.right i - T.left i) →
        dp ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
          ((1 + Real.log (Aamp i)) +
            Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
      volume.real (Eset i) / (T.right i - T.left i) ≤ δ := by
    intro i
    rcases hpd i with hE | ⟨hEJ, hJ, hJfin, hJpos, hJδ, hZcm, hZc0, hAamp, htail, hcrossK⟩
    · have hle := mark_penalty_empty G G' i (Z i) (Z' i) v hr hU (hZloc i) (hMret i) (x i)
        (Nset i) (hN i) (hx i) (hEset i) hE hδ hc
      have hℓ : volume.real (Eset i) / (T.right i - T.left i) = 0 := by
        rw [hE, measureReal_empty, zero_div]
      refine ⟨0, by linarith, le_rfl, fun _ => rfl, fun hpos => absurd hpos (by rw [hℓ]; exact lt_irrefl 0),
        by rw [hℓ]; exact hδ.le⟩
    · exact ⟨_, mark_penalty_increment_le G G' i (Z i) (Z' i) v hr hU (hZloc i) (K' i)
        (hMret i) (hMor i) (x i) (Nset i) (hN i) (hx i) (hEset i) (hEm i) hEJ hJ hJfin hJpos
        hJδ (Zc i) hZcm hZc0 hc hAamp htail hcrossK⟩
  choose dpen hdpen using hpen
  refine ⟨dpen, fun i => ⟨(hdpen i).2.1, (hdpen i).2.2.1, (hdpen i).2.2.2.1,
    (hdpen i).2.2.2.2⟩, ?_⟩
  have hmass' : G'.graph.mass (fun x => ENNReal.ofReal (w'.val x)) = G'.graph.mass W := by
    unfold PolygonalTrace.mass
    apply setLIntegral_congr_fun G'.graph.measurableSet_trace
    intro y hy
    simp only [hW]
    rw [hwloc y (fun hyU => Set.disjoint_left.mp hG'U hy hyU)]
  set X : ℝ≥0∞ := Bg + (B 0 + B 1) with hX
  have hGfin : G.graph.mass W < ⊤ := G.density_mass_lt_top w
  have hXfin : X ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hBg, ENNReal.add_ne_top.mpr ⟨hB 0, hB 1⟩⟩
  have hmassR : (G'.graph.mass (fun x => ENNReal.ofReal (w'.val x))).toReal ≤
      (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal + X.toReal := by
    rw [hmass', ← ENNReal.toReal_add hGfin.ne hXfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGfin.ne, hXfin⟩) hmass
  exact log_network_refresh_posPart_le_nearMin G G' w w' Z Z' C lam ENNReal.toReal_nonneg
    (hdpen 0).2.1 (hdpen 1).2.1 hε hnear hmassR (hdpen 0).1 (hdpen 1).1

end Det

variable {d : ℕ} [NeZero d]

/-- **SV-09.19 at an active cell, global surgery from a core-free net attaching arms inside `O`, refined mark
window** (copy of `conv_active_increment_net_free_win`, section data only where `Eset ≠ ∅`). -/
theorem conv_active_increment_net_free_opt (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ) {K Mb n m : ℕ} (hmK : m ≤ K)
    (T : NetworkGeometry d) (ξ α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter)
    (h : Coord) (x : CellIdx d K Mb → Coord) (S : CellIdx d K Mb) (z' : Coord)
    {V : Set (Space d)} (hV : IsOpen V)
    (hfoot : ∀ t ∈ V, ∀ p ∈ cellRegion d K Mb S, 0 < p.1 →
      p.1 * Rk + (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ ‖t - p.2‖)
    (hgood : ∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (cellConfig d K Mb h x))
    (hgood' : ∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (cellConfig d K Mb h (Function.update x S z')))
    {ε : ℝ} (hε : 0 ≤ ε) (G : MarkedPolygonalNetwork T)
    (hnear : G.objective
      (s06_fieldDensity ξ (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2)
      (fun i => s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
        (T.center i) α) Cs lam ≤
      networkF T (s06_fieldDensity ξ (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2)
        (fun i => s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
          (T.center i) α) Cs lam + ε)
    (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁) (hU : Vᶜ ⊆ obox v r₀)
    {A O : Set (Space d)} {coef Kmass : ℝ≥0∞}
    (hnet : NetAttachesFree O (fun y => ENNReal.ofReal ((s06_fieldDensity ξ
      (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)) v r₀ r₁ A coef Kmass)
    (hGO : G.graph.trace ∩ (cbox v r₁ \ obox v r₀) ⊆ O)
    (hBg : coef * ∫⁻ y in G.graph.trace ∩ (cbox v r₁ \ obox v r₀), ENNReal.ofReal ((s06_fieldDensity ξ
      (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)
        ∂(Measure.hausdorffMeasure 1) + Kmass ≠ ⊤)
    (hA : A ⊆ T.ambient) (hAU : Disjoint A Vᶜ)
    (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞)
    (hB : ∀ i, B i ≠ ⊤)
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (SurgeryOut (G.mark i) v r₀ r₁ (A' i) (K' i).trace (fun y => ENNReal.ofReal ((s06_fieldDensity ξ
        (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)) (B i) ∧
        A' i ⊆ T.target i ∧ Disjoint (A' i) Vᶜ ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ∩ Icc (T.left i) (T.right i) ⊆
          T.coord i '' (K' i).trace))
    (hlong : ∀ i, 2 * r₁ ≤ T.right i - T.left i)
    (xs : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ) (hN : ∀ i, volume (Nset i) = 0)
    (hx : ∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → xs i t ∈ (G.mark i).trace ∧
      T.coord i (xs i t) = t ∧
      ∀ y ∈ (G.mark i).trace, T.coord i y = t →
        (s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
          (T.center i) α).val (xs i t) ≤
        (s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
          (T.center i) α).val y)
    (Eset J : Fin 2 → Set ℝ)
    (hEset : ∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧ xs i t ∈ obox v r₁})
    (hEm : ∀ i, MeasurableSet (Eset i)) {δ : ℝ} (hδ : 0 < δ)
    (Zc : Fin 2 → ℝ → ℝ) (Aamp : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ i, Eset i = ∅ ∨ MarkPenData T i (Eset i) (J i) δ (Zc i) (Aamp i) c (K' i).trace
      (s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb)
        (Function.update x S z'))).1 m n (T.center i) α).val) :
    ∃ dpen : Fin 2 → ℝ,
      (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
        (0 < volume.real (Eset i) / (T.right i - T.left i) →
          dpen i ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
            ((1 + Real.log (Aamp i)) +
              Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
        volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
      max (s06_logRatioF T ξ α m n Cs lam
          (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))) -
        s06_logRatioF T ξ α m n Cs lam (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x))) 0 ≤
        Real.log (1 + ((coef * ∫⁻ y in G.graph.trace ∩ (cbox v r₁ \ obox v r₀),
            ENNReal.ofReal ((s06_fieldDensity ξ
              (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)
              ∂(Measure.hausdorffMeasure 1) + Kmass) + (B 0 + B 1)).toReal /
            networkF T (s06_fieldDensity ξ (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2)
              (fun i => s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m
                n (T.center i) α) Cs lam) +
          lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * Cs.val)) := by
  obtain ⟨hHk, hXn⟩ := convRc_refresh_eqOn (n := n) Kn hK ρ hRρ hρ h x S z' hV hfoot hgood hgood'
  set HX := convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x) with hHX
  set HX' := convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))
    with hHX'
  have hwloc : ∀ y ∉ Vᶜ, (s06_fieldDensity ξ HX'.2).val y = (s06_fieldDensity ξ HX.2).val y := by
    intro y hy
    rw [Set.notMem_compl_iff] at hy
    change Real.exp (ξ * HX'.2 y) = Real.exp (ξ * HX.2 y)
    rw [hXn hy]
  have hZloc : ∀ i, ∀ y ∉ Vᶜ, (s06_fieldBarrier HX'.1 m n (T.center i) α).val y =
      (s06_fieldBarrier HX.1 m n (T.center i) α).val y := by
    intro i y hy
    rw [Set.notMem_compl_iff] at hy
    change s06_barrier (fun k => ⇑(HX'.1 k)) m n (T.center i) α y =
      s06_barrier (fun k => ⇑(HX.1 k)) m n (T.center i) α y
    unfold s06_barrier
    congr 1
    funext j
    have e1 : HX'.1 (m + j) y = HX.1 (m + j) y := hHk (m + j) hy
    have e2 : HX'.1 m (T.center i) = HX.1 m (T.center i) :=
      congrArg (fun F : C(Space d, ℝ) => F (T.center i)) (convRc_coarse_eq Kn ρ hmK h _ _)
    show max (HX'.1 (m + j) y - HX'.1 m (T.center i) - α * (j : ℝ) * Real.log 2) 0 =
      max (HX.1 (m + j) y - HX.1 m (T.center i) - α * (j : ℝ) * Real.log 2) 0
    rw [e1, e2]
  have hglob := surgeryOut_of_netAttachesFree G.graph G.graph_connected v hr _ hnet hGO
  have hinc := network_refresh_log_increment_opt G (s06_fieldDensity ξ HX.2)
    (s06_fieldDensity ξ HX'.2) (fun i => s06_fieldBarrier HX.1 m n (T.center i) α)
    (fun i => s06_fieldBarrier HX'.1 m n (T.center i) α) Cs lam hε hnear v hr hU hwloc hZloc hBg
    hglob hA hAU A' K' B hB hmark hlong xs Nset hN hx Eset J hEset hEm hδ Zc Aamp hc hpd
  obtain ⟨dpen, hd, hmain⟩ := hinc
  refine ⟨dpen, hd, ?_⟩
  rw [s06_logRatioF_sub]
  exact hmain

/-- **Section data only where needed** (copy of `conv_active_increment_s08_face_unif_win`; from its source, the mark window asked only on
`[left, right]`). **SV-09.19 at every active cell near an ambient face, uniform over finitely many templates
and all orthants.** `conv_active_increment_s08_face` with one set of constants `L₀ C c Y` for every template
`t` (radii `r₀ t, r₁ t, η t`, shift bound `sh t`) and every clipped orthant, a.s. simultaneously; the
template and orthant of a cell are chosen after the almost-sure statement (e.g. by `face_reduction`). -/
theorem conv_active_increment_s08_face_unif_opt (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ιT : Type} [Fintype ιT] [Nonempty ιT] (r₀ r₁ η sh : ιT → ℝ) (hr₀ : ∀ t, 0 < r₀ t)
    (hr : ∀ t, r₀ t < r₁ t) (hη : ∀ t, 0 < η t) (hηr : ∀ t, η t ≤ r₀ t)
    {τ : ℝ} (hτ : 0 < τ) (hbig : ∀ t, sh t + τ + (1 / 2 + RK + Rρ) < r₀ t - η t) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L m : ℕ), m ≤ K → K ≤ n → L₀ ≤ L →
      ∀ (x₀ : Space d) (Sbox Rosc : ℝ), (∀ t, r₁ t + η t + Rρ ≤ Rosc) →
      ∀ (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d),
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧
        ∀ (tt : ιT) (clipped : Finset (Fin d)) (sg : Fin d → ℤ), IsSignVec clipped sg →
        ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}), vc z ∈ Osc.box x₀ Sbox →
        (∀ j, |vc z j - cellCenter K z.1 j| ≤ (dyadicScale (K : ℝ≥0)).1 * sh tt) →
        ∀ (T : NetworkGeometry d) (α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ},
        0 ≤ ε → ∀ (G : MarkedPolygonalNetwork T),
        G.objective (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam ≤
          networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam + ε →
        blockHomothety (vc z) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => vc z + x) '' (s08Band (r₀ tt - η tt - τ) (r₁ tt + η tt + τ) ∩ s08OrthantInt clipped sg)) ⊆
          T.ambient →
        T.ambient ∩ cbox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁ tt) ⊆
          blockHomothety (vc z) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => vc z + x) '' s08OrthantInt clipped sg) →
        ∀ {δ₀ : ℝ}, 0 < δ₀ →
        ∀ (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞),
        (∀ i, B i ≠ ⊤) →
        (∀ i, (G.mark i).trace ∩ obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ tt) = ∅ ∨
          (SurgeryOut (G.mark i) (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ tt)
              ((dyadicScale (K : ℝ≥0)).1 * r₁ tt) (A' i) (K' i).trace
              (fun y => ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)) (B i) ∧
            A' i ⊆ T.target i ∧
            Disjoint (A' i) (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ∧
            Ioo ((vc z) (T.coordinate i) - (dyadicScale (K : ℝ≥0)).1 * r₁ tt)
                ((vc z) (T.coordinate i) + (dyadicScale (K : ℝ≥0)).1 * r₁ tt) ∩
                Icc (T.left i) (T.right i) ⊆
              T.coord i '' (K' i).trace)) →
        (∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * r₁ tt) ≤ T.right i - T.left i) →
        ∀ (xs : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ), (∀ i, volume (Nset i) = 0) →
        (∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → xs i t ∈ (G.mark i).trace ∧
          T.coord i (xs i t) = t ∧
          ∀ y ∈ (G.mark i).trace, T.coord i y = t →
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val (xs i t) ≤
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val y) →
        ∀ (Eset J : Fin 2 → Set ℝ),
        (∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧
          xs i t ∈ obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁ tt)}) →
        (∀ i, MeasurableSet (Eset i)) → ∀ {δ : ℝ}, 0 < δ →
        ∀ (Zc : Fin 2 → ℝ → ℝ) (Aamp : Fin 2 → ℝ) {cp : ℝ}, 0 < cp →
        (∀ i, Eset i = ∅ ∨ MarkPenData T i (Eset i) (J i) δ (Zc i) (Aamp i) cp (K' i).trace
          (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val) →
        ∃ dpen : Fin 2 → ℝ,
          (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
            (0 < volume.real (Eset i) / (T.right i - T.left i) →
              dpen i ≤ cp⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
                ((1 + Real.log (Aamp i)) +
                  Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
            volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
          max (s06_logRatioF T ξ α m n Cs lam (convNew Kn ρ Mb n K (some z) q) -
            s06_logRatioF T ξ α m n Cs lam (convOld Kn ρ Mb n K q)) 0 ≤
            Real.log (1 + ((ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
                  Real.exp (-(c * Real.log 2) * L)) *
                ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 -
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))))⁻¹ *
                ∫⁻ y in G.graph.trace ∩ (cbox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁ tt) \
                    obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ tt)),
                  ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
                  ∂(Measure.hausdorffMeasure 1) +
              (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (vc z) (Y (n - K) L) q.2)) + ENNReal.ofReal δ₀)) + (B 0 + B 1)).toReal /
              networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
                (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam) +
              lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * Cs.val)) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hnets⟩ :=
    s08_cell_nets_orth_unif hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall
      r₀ r₁ η hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, ?_⟩
  intro K Mb n L m hmK hKn hL x₀ Sbox Rosc hRosc vc
  -- finiteness of the cell budgets
  obtain ⟨C2, _, hm2⟩ := hmom 2 one_lt_two
  have hfin : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
        cellBudget K Mb (vc z) (Y (n - K) L) ω < ⊤ := by
    intro z
    have hmeas := measurable_cellBudget K Mb (vc z) (hYm (n - K) L)
    have hlt : ∫⁻ ω, cellBudget K Mb (vc z) (Y (n - K) L) ω ^ (2 : ℝ)
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm2 K Mb (n - K) L (vc z) hL)
    filter_upwards [ae_lt_top (hmeas.pow_const (2 : ℝ)) hlt] with ω hω
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos two_pos] at hω
    exact lt_irrefl _ hω
  have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hfin' : ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
        cellBudget K Mb (vc z) (Y (n - K) L) q.2 < ⊤ :=
    ae_of_ae_map hsnd.measurable.aemeasurable (by
      rw [hsnd.map_eq]; exact ae_all_iff.2 hfin)
  filter_upwards [hnets K Mb n L hKn hL vc, hfin'] with q hq hqfin
  obtain ⟨hgood, hnet⟩ := hq
  refine ⟨hgood, ?_⟩
  intro tt clipped sg hsg z hz hvc T α Cs lam ε hε G hnear hA hAO δ₀ hδ₀ A' K' B hB hmark hlong xs Nset
    hN hx Eset J hEset hEm δ hδ Zc Aamp cp hcp hpd
  have hr₀t := hr₀ tt
  have hrt := hr tt
  have hηt := hη tt
  have hηrt := hηr tt
  set v := vc z with hv
  set r := (dyadicScale (K : ℝ≥0)).1 with hrdef
  have hr0 : 0 < r := (dyadicScale (K : ℝ≥0)).2
  have hrK : r = rscale K := dyadicScale_nat K
  have hnK : (dyadicScale (n : ℝ≥0)).1 ≤ rscale K := by
    rw [dyadicScale_nat, rscale, rscale]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn
  set Xc := cellCoarseField Kn K Mb v q.1
  set Gq := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1
  have hosc := cell_coarse_osc_le (Mb := Mb) Kn ρ hρ hRρ hKn x₀ (hRosc tt) (by linarith) hz q.1
  obtain ⟨core, hcore, -⟩ := hnet tt clipped (fun j => decide (sg j = 1)) z Xc Gq hosc
  rw [s08Orthant_sgOf hsg] at hcore
  -- the old density of the regularized realization is the one of `convRc`
  have e2 : (convOldFields Kn ρ Mb n K q).2 = (convOld Kn ρ Mb n K q).2 :=
    congrArg Prod.snd (convRcR_of_mem (n := n) _ hgood.2.1)
  rw [e2] at hcore
  -- the footprint lies in the inner boxes around the cell centre, hence around the moved centre
  have hfoot_in : ∀ {ρ' : ℝ}, r * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < ρ' →
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox (cellCenter K z.1) ρ' := by
    intro ρ' h'
    rw [hrK] at h'
    exact convFree_compl_subset_obox hRK z h'
  have hsmallfoot : r * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < r * (r₀ tt - η tt - τ) - r * sh tt := by
    have h1 : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ r * Rρ := by
      rw [hrK]; exact mul_le_mul_of_nonneg_right hnK hRρ
    have h2 : r * (sh tt + τ + (1 / 2 + RK + Rρ)) < r * (r₀ tt - η tt) := mul_lt_mul_of_pos_left (hbig tt) hr0
    nlinarith
  have hfoot' : (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆
      obox v (r * (r₀ tt - η tt - τ)) := by
    intro t ht j
    have h1 : |t j - cellCenter K z.1 j| < r * (r₀ tt - η tt - τ) - r * sh tt := hfoot_in hsmallfoot ht j
    have h2 : |v j - cellCenter K z.1 j| ≤ r * sh tt := hvc j
    have h3 := abs_sub_le (t j) (cellCenter K z.1 j) (v j)
    rw [abs_sub_comm (cellCenter K z.1 j) (v j)] at h3
    linarith
  have hU : (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox v (r * r₀ tt) :=
    fun t ht i => lt_of_lt_of_le (hfoot' ht i)
      (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
  have hAU : Disjoint (blockHomothety v r '' ((fun x => v + x) ''
        (s08Band (r₀ tt - η tt - τ) (r₁ tt + η tt + τ) ∩ s08OrthantInt clipped sg)))
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ :=
    ((band_disjoint_obox v hr0).mono_left
      (Set.image_mono (Set.image_mono Set.inter_subset_left))).mono_right hfoot'
  have hGO : G.graph.trace ∩ (cbox v (r * r₁ tt) \ obox v (r * r₀ tt)) ⊆
      blockHomothety v r '' ((fun x => v + x) '' s08OrthantInt clipped sg) :=
    fun y hy => hAO ⟨G.graph_subset hy.1, hy.2.1⟩
  -- push §8's closed-orthant net off the face
  have hfree := netAttachesFree_of_push
    (f := fun y => (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
    (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val.continuous hcore
    (Set.image_mono (Set.image_mono (s08OrthantInt_subset clipped sg))) (orthDir clipped sg)
    (mul_pos hr0 hτ) (fun x hx t ht htle => orth_push_mem hsg hr0 hx (Or.inl ht) ht.le htle)
    (fun x hx t ht htle => orth_push_mem hsg hr0 hx.1 (Or.inr hx.2) ht htle) hδ₀
  have hBg : ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
        Real.exp (-(c * Real.log 2) * L)) *
      ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) * (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ *
      ∫⁻ y in G.graph.trace ∩ (cbox v (r * r₁ tt) \ obox v (r * r₀ tt)),
        ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
        ∂(Measure.hausdorffMeasure 1) +
      (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) *
        (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
          cellBudget K Mb v (Y (n - K) L) q.2)) + ENNReal.ofReal δ₀) ≠ ⊤ := by
    have hinv : (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (by simpa using Real.exp_pos (ξ * (Xc - Gq)))
    have hband : ∫⁻ y in G.graph.trace ∩ (cbox v (r * r₁ tt) \ obox v (r * r₀ tt)),
        ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
        ∂(Measure.hausdorffMeasure 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (G.density_mass_lt_top (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)).ne
        (lintegral_mono_set inter_subset_left)
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hinv) hband, ?_⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hqfin z).ne)),
      ENNReal.ofReal_ne_top⟩
  exact conv_active_increment_net_free_opt Kn hK ρ hRρ hρ hmK T ξ α Cs lam q.1 (fun j => copyZ j q.2)
    (some z) (copyZ' (some z) q.2) (isOpen_convFree d K Mb RK _ (some z))
    (fun t ht => convFree_foot ht) hgood.1.1 (hgood.1.2 (some z)) hε G hnear v
    (mul_lt_mul_of_pos_left (hr tt) hr0) hU hfree hGO hBg hA hAU A' K' B hB hmark hlong xs Nset hN hx Eset J
    hEset hEm hδ Zc Aamp hcp hpd

end PositiveQMetric

#print axioms PositiveQMetric.mark_penalty_empty
#print axioms PositiveQMetric.network_refresh_log_increment_opt
#print axioms PositiveQMetric.conv_active_increment_net_free_opt
#print axioms PositiveQMetric.conv_active_increment_s08_face_unif_opt
