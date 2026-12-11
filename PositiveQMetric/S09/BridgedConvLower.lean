import PositiveQMetric.S09.BridgedConvZ
import PositiveQMetric.S09.BridgedConvActiveS08

/-!
# The lower bound of the network mass at an active cell (bridged, Lemma 5.2 at cell scale)

A connected polygonal network that meets the inner box `cbox v (r ρᵢ)` of a cell and leaves the open box
`obox v (r ρₒ)` has mass at least `r e^{ξ c} · across(ψ)` whenever `c + ψ(u) ≤ φ(v + r u)` on the unit
shell (`ψ` the reference field read at the cell, `c` a lower level of the coarse field):

* `mass_ge_across_of_spans` (HigherDimLQGMetric's `acrossDist_le_lfppLength_of_crossing`,
  `acrossDist_smul_add`, `acrossDist_le_mul_of_exp_le`, §6's `exists_lfppPath_le_mass`);
* `network_leaves_obox`: a marked network leaves every box of half-width `≤ (right − left)/2`;
* `active_meets_inner`: an active cell's network meets its inner box.
-/

noncomputable section

open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (acrossDist acrossDist_le_lfppLength_of_crossing acrossDist_smul_add
  acrossDist_le_mul_of_exp_le)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **Mass lower bound of a spanning network.** -/
theorem mass_ge_across_of_spans (G : PolygonalTrace (Space d)) (hG : IsConnected G.trace)
    {ξ : ℝ} {φ ψ : Space d → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (v : Space d)
    {r ρi ρo cl : ℝ} (hr : 0 < r) (hρ : ρi < ρo) {x y : Space d} (hx : x ∈ G.trace)
    (hxin : x ∈ cbox v (r * ρi)) (hy : y ∈ G.trace) (hyout : y ∉ obox v (r * ρo))
    (hlow : ∀ u ∈ cbox (0 : Space d) ρo \ obox (0 : Space d) ρi,
      Real.exp (ξ * cl) * Real.exp (ξ * ψ u) ≤ Real.exp (ξ * φ (v + r • u))) :
    ENNReal.ofReal (r * Real.exp (ξ * cl) * acrossDist ξ ψ 0 ρo ρi) ≤
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
  obtain ⟨P, hP, -, hlen⟩ := G.exists_lfppPath_le_mass hG.isPreconnected ξ hφ hx hy
  have hP' : HigherDimLFPP.IsPcwC1Path P x y := hP
  have hcross := acrossDist_le_lfppLength_of_crossing (ξ := ξ) (c := v) hφ
    (mul_lt_mul_of_pos_left hρ hr) hP' (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ (by rw [hP'.source]; exact hxin) (by rw [hP'.target]; exact hyout)
  have hscale := acrossDist_smul_add (x₀ := v) (ξ := ξ) (φ := φ) hr (0 : Space d) ρo ρi
  simp only [smul_zero, add_zero] at hscale
  have hTc : Continuous fun z : Space d => φ (v + r • z) :=
    hφ.comp (continuous_const.add (continuous_const_smul r))
  have hpos : 0 < Real.exp (ξ * cl) := Real.exp_pos _
  have hcmp := acrossDist_le_mul_of_exp_le (ξ := ξ) (c := (0 : Space d)) hψ hTc hρ
    (C := (Real.exp (ξ * cl))⁻¹) (inv_nonneg.2 hpos.le) (fun u hu => by
      rw [le_inv_mul_iff₀ hpos]
      exact hlow u hu)
  have hreal : r * Real.exp (ξ * cl) * acrossDist ξ ψ 0 ρo ρi ≤
      HigherDimLFPP.lfppLength ξ φ P := by
    calc r * Real.exp (ξ * cl) * acrossDist ξ ψ 0 ρo ρi
        ≤ r * Real.exp (ξ * cl) * ((Real.exp (ξ * cl))⁻¹ *
            acrossDist ξ (fun z => φ (v + r • z)) 0 ρo ρi) := by gcongr
      _ = r * acrossDist ξ (fun z => φ (v + r • z)) 0 ρo ρi := by
          field_simp
      _ = acrossDist ξ φ v (r * ρo) (r * ρi) := hscale.symm
      _ ≤ HigherDimLFPP.lfppLength ξ φ P := hcross
  calc ENNReal.ofReal (r * Real.exp (ξ * cl) * acrossDist ξ ψ 0 ρo ρi)
      ≤ ENNReal.ofReal (HigherDimLFPP.lfppLength ξ φ P) := ENNReal.ofReal_le_ofReal hreal
    _ = weightedLength ξ φ P := (HigherDimLQGMetric.lfppLen_eq_ofReal hφ hP).symm
    _ ≤ _ := hlen

/-- **A marked network leaves every box narrower than its target intervals.** -/
theorem network_leaves_obox {T : NetworkGeometry d} (G : MarkedPolygonalNetwork T) (i : Fin 2)
    (v : Space d) {a : ℝ} (hlong : 2 * a ≤ T.right i - T.left i) :
    ∃ y ∈ G.graph.trace, y ∉ obox v a := by
  have hle : T.left i ≤ T.right i := (T.interval_pos i).le
  obtain ⟨y₁, hy₁, hc₁⟩ := G.covers i ⟨le_rfl, hle⟩
  obtain ⟨y₂, hy₂, hc₂⟩ := G.covers i ⟨hle, le_rfl⟩
  by_contra hall
  push Not at hall
  have h1 := hall y₁ (G.mark_subset_graph i hy₁) (T.coordinate i)
  have h2 := hall y₂ (G.mark_subset_graph i hy₂) (T.coordinate i)
  have e1 : y₁ (T.coordinate i) = T.left i := hc₁
  have e2 : y₂ (T.coordinate i) = T.right i := hc₂
  rw [e1] at h1
  rw [e2] at h2
  have := abs_sub_lt_iff.1 h1
  have := abs_sub_lt_iff.1 h2
  linarith

variable [NeZero d]

omit [NeZero d] in
/-- **An active cell's network meets its inner box.** -/
theorem active_meets_inner {K Mb : ℕ} {Rk a : ℝ} (hRk : 0 ≤ Rk)
    (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) {ρ' : ℝ}
    (hρ' : rscale K * (1 / 2 + Rk) + a < ρ') {A : Set (Space d)}
    (hact : ¬ A ⊆ convFree d K Mb Rk a (some z)) :
    ∃ x ∈ A, x ∈ cbox (cellCenter K z.1) ρ' := by
  obtain ⟨x, hxA, hxF⟩ := Set.not_subset.1 hact
  exact ⟨x, hxA, fun i => (convFree_compl_subset_obox hRk z hρ' hxF i).le⟩

omit [NeZero d] in
/-- **The mass of a near-minimizer is at most `F`** (when `ε ≤ 2C`: the two penalty terms are `≥ C` each). -/
theorem mass_toReal_le_networkF_of_near {T : NetworkGeometry d} (G : MarkedPolygonalNetwork T)
    (w : NetworkDensity d) (Z : Fin 2 → NetworkBarrier d) (Cs : Scale)
    (lam : NetworkPenaltyParameter) {ε : ℝ} (hε : ε ≤ 2 * Cs.val)
    (hG : G.objective w Z Cs lam ≤ networkF T w Z Cs lam + ε) :
    (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal ≤ networkF T w Z Cs lam := by
  have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
  have h0 : 1 ≤ Real.exp (lam.val * G.penalty (Z 0) 0) :=
    Real.one_le_exp (mul_nonneg hlam (G.penalty_nonneg (Z 0) 0))
  have h1 : 1 ≤ Real.exp (lam.val * G.penalty (Z 1) 1) :=
    Real.one_le_exp (mul_nonneg hlam (G.penalty_nonneg (Z 1) 1))
  have hp0 := mul_le_mul_of_nonneg_left h0 Cs.property.le
  have hp1 := mul_le_mul_of_nonneg_left h1 Cs.property.le
  unfold MarkedPolygonalNetwork.objective at hG
  linarith

/-- **The copy-space split at the cell centres.** A.s. on the copy space, at countably many centres, the
old convolution field is the coarse mollification plus the reference field read at `cellPoint`. -/
theorem cell_split_copy (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    {ι : Type*} [Countable ι] (zc : ι → Space d) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb ∧ ∀ (i : ι) (u : Space d),
        (convOldFields Kn ρ Mb n K p).2 (zc i + (dyadicScale (K : ℝ≥0)).1 • u) =
          coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)))
            (zc i + (dyadicScale (K : ℝ≥0)).1 • u) +
          srcX ρ (refFine Kn) (n - K) (cellPoint K Mb (zc i) p) u := by
  have hs := cellSplit_spec d K Mb
  obtain ⟨Fd, hF, hae⟩ := coordField_conv_eq_stationary hs.orth hs.complete Kn ρ
  have hHK := isSharpVersion_coordField hs.orth hs.complete Kn K
  have hmp := measurePreserving_copyOldPoint (d := d) K Mb
  have hcoord : ∀ i, ∀ᵐ y ∂stdP, ∀ u : Space d,
      coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y
          (zc i + (dyadicScale (K : ℝ≥0)).1 • u) =
        coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) y)
            (zc i + (dyadicScale (K : ℝ≥0)).1 • u) +
          srcX ρ (refFine Kn) (n - K)
            (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K) y) u := by
    intro i
    filter_upwards [srcX_cell_split (isWhiteNoise_coordLim hs.orth hs.complete) Kn hF ρ hKn hHK
      (zc i), hae] with y hy hyae u
    have e : coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y = srcX ρ Fd n y := hyae n
    rw [e]
    exact hy u
  have hall : ∀ i, ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))), ∀ u : Space d,
      coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p)
          (zc i + (dyadicScale (K : ℝ≥0)).1 • u) =
        coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (copyOldPoint p))
            (zc i + (dyadicScale (K : ℝ≥0)).1 • u) +
          srcX ρ (refFine Kn) (n - K)
            (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K) (copyOldPoint p)) u :=
    fun i => ae_of_ae_map hmp.measurable.aemeasurable (by
      rw [hmp.map_eq]
      exact hcoord i)
  filter_upwards [ae_all_iff.2 hall, ae_iff.2 (convActiveGood_full Kn ρ K Mb).2] with p hp hgood
  refine ⟨hgood, fun i u => ?_⟩
  have e1 : coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (copyOldPoint p) =
      coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)) :=
    coarse_field_indepG (cellSplit_spec d K Mb) Kn le_rfl _ _ _
  rw [convOldFields_snd_eq hgood, ← e1]
  exact hp i u

/-- **Lemma 5.2's lower bound at an active cell (old configuration).** A.s. on the copy space, at every
cell with centre in the working box, every connected polygonal trace meeting the inner box
`cbox(v, 2^{-K} ρᵢ)` and leaving `obox(v, 2^{-K} ρₒ)` has old mass
`≥ 2^{-K} e^{ξ(X_S − G)} · across(X^{ref}_{n-K}(y_S); 0, ρₒ, ρᵢ)`. -/
theorem conv_active_mass_lower (Kn : NoiseKernel d) (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (hRρ : 0 ≤ Rρ) {K Mb n : ℕ} (hKn : K ≤ n)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (x₀ : Space d) {Sbox Rosc ρi ρo : ℝ} (hρio : ρi < ρo) (hρo : 0 ≤ ρo)
    (hRosc : ρo + Rρ ≤ Rosc) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb ∧
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, cellCenter K z.1 ∈ Osc.box x₀ Sbox →
      ∀ (A : PolygonalTrace (Space d)), IsConnected A.trace →
      ∀ x ∈ A.trace, x ∈ cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * ρi) →
      ∀ y ∈ A.trace, y ∉ obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * ρo) →
        ENNReal.ofReal ((dyadicScale (K : ℝ≥0)).1 *
            Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 -
              coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1)) *
            acrossDist ξ (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb (cellCenter K z.1) p))
              0 ρo ρi) ≤
          A.mass (fun x => ENNReal.ofReal
            ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) := by
  filter_upwards [cell_split_copy (Mb := Mb) Kn ρ hKn
    (fun z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} => cellCenter K z.1)] with p hp
  refine ⟨hp.1, fun z hz A hA x hx hxin y hy hyout => ?_⟩
  set v := cellCenter K z.1
  set r := (dyadicScale (K : ℝ≥0)).1
  have hr : 0 < r := (dyadicScale (K : ℝ≥0)).2
  set ψ := srcX ρ (refFine Kn) (n - K) (cellPoint K Mb v p)
  set φ := (convOldFields Kn ρ Mb n K p).2
  have hlow : ∀ u ∈ cbox (0 : Space d) ρo \ obox (0 : Space d) ρi,
      Real.exp (ξ * (cellCoarseField Kn K Mb v p.1 -
          coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1)) *
        Real.exp (ξ * ψ u) ≤ Real.exp (ξ * φ (v + r • u)) := by
    intro u hu
    have hu' : u ∈ cbox (0 : Space d) (ρo + 0) := by rw [add_zero]; exact hu.1
    have hosc := cell_coarse_osc_le (Mb := Mb) Kn ρ hρ hRρ hKn x₀ (Sbox := Sbox) (Rosc := Rosc) (r₁ := ρo) (η := 0)
      (by linarith) (by linarith) hz p.1 u hu'
    have hsplit := hp.2 z u
    rw [← Real.exp_add, hsplit]
    apply Real.exp_le_exp.2
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hξ
    have := (abs_le.1 hosc).1
    linarith
  exact mass_ge_across_of_spans A hA φ.continuous ψ.continuous v hr hρio hx hxin hy hyout hlow

/-- **The core budget over `F` at an active cell** (the `1` branch of SV-09.20's `min`). A.s. on the copy
space, at every active cell with centre in the working box, for every `ε`-near-minimizer (`ε ≤ 2C`) of the
old objective whose geometry has a target interval of length `≥ 2^{1-K} ρₒ`, a core budget
`2^{-K} e^{ξ(X_S+G)} b Y` divided by `F` is at most `e^{2ξG} (b/𝓔_{n-K}) Y Z_S`, with `Z_S` the `h`-free cell
crossing variable `cellZconv` (moments: `cellZconv_moment`). -/
theorem conv_active_core_div_F (Kn : NoiseKernel d) (ρ : Mollifier d) {Rk Rρ : ℝ} (hRk : 0 ≤ Rk)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (hRρ : 0 ≤ Rρ) {K Mb n : ℕ} (hKn : K ≤ n)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (x₀ : Space d) {Sbox Rosc ρi ρo : ℝ} (hρio : ρi < ρo)
    (hRosc : ρo + Rρ ≤ Rosc) (hinner : 1 / 2 + Rk + Rρ < ρi)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {R : ℕ} (hR : 0 < R) (chiA eta : ℝ) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb ∧
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, cellCenter K z.1 ∈ Osc.box x₀ Sbox →
      ∀ (T : NetworkGeometry d) (α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ},
      ε ≤ 2 * Cs.val → ∀ (G : MarkedPolygonalNetwork T),
      G.objective (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
        networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam + ε →
      ¬ G.graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z) →
      ∀ i : Fin 2, 2 * ((dyadicScale (K : ℝ≥0)).1 * ρo) ≤ T.right i - T.left i →
      ∀ (b : ℝ) (Yb : ℝ≥0∞), 0 ≤ b →
        (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 +
              coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1))) *
              (ENNReal.ofReal b * Yb))).toReal /
          networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
            (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
        Real.exp (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1) *
          (b / crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
            (chiA - eta) (n - K)) * Yb.toReal *
          cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) p.2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hρi0 : 0 ≤ ρi := by linarith
  have hZall : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
        refZ Kn ρ ξ p₀ R chiA eta 0 ρo ρi (n - K) (cellPoint K Mb (cellCenter K z.1) p) =
          cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) p.2 :=
    ae_all_iff.2 fun z => ae_refZ_eq_cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi hKn (cellCenter K z.1)
  filter_upwards [conv_active_mass_lower (Mb := Mb) Kn ρ hρ hRρ hKn hξ x₀ hρio (by linarith) hRosc,
    hZall] with p hp hZ
  refine ⟨hp.1, fun z hz T α m Cs lam ε hε G hG hact i hlong b Yb hb => ?_⟩
  set v := cellCenter K z.1
  set r := (dyadicScale (K : ℝ≥0)).1 with hr_def
  have hr : 0 < r := (dyadicScale (K : ℝ≥0)).2
  set Xc := cellCoarseField Kn K Mb v p.1
  set Gq := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1
  set ψ := srcX ρ (refFine Kn) (n - K) (cellPoint K Mb v p)
  set A := acrossDist ξ ψ 0 ρo ρi with hA_def
  have hA : 0 < A := HigherDimLQGMetric.DGZ.acrossDist_pos hd ψ.continuous hρi0 hρio
  set env := crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
    (chiA - eta) (n - K)
  have henv : 0 < env := crossingEnvelope_pos (fun N => lowCrossingQuantile_pos hd stdP
    (convField ρ (refFine Kn)) (fun N => measurable_sourceStationary ρ (refFine_spec Kn).measurable
      (N : ℝ≥0)) ξ hp₀ hp₁ hR N) _ _
  set F := networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
    (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam
  -- the network spans the cell's shell
  have hrK : r = rscale K := dyadicScale_nat K
  have hrn : (dyadicScale (n : ℝ≥0)).1 ≤ r := by
    rw [hrK, dyadicScale_nat n]; exact rscale_le_of_le hKn
  have hin : rscale K * (1 / 2 + Rk) + (dyadicScale (n : ℝ≥0)).1 * Rρ < r * ρi := by
    rw [← hrK]
    have : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ r * Rρ := mul_le_mul_of_nonneg_right hrn hRρ
    nlinarith
  obtain ⟨x, hx, hxin⟩ := active_meets_inner hRk z hin hact
  obtain ⟨y, hy, hyout⟩ := network_leaves_obox G i v hlong
  have hmassle := hp.2 z hz G.graph G.graph_connected x hx hxin y hy hyout
  have hmfin := G.density_mass_lt_top (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
  have hM : r * Real.exp (ξ * (Xc - Gq)) * A ≤ F := by
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hmfin.ne).1 hmassle
    exact h1.trans (mass_toReal_le_networkF_of_near G _ _ Cs lam hε hG)
  have hMpos : 0 < r * Real.exp (ξ * (Xc - Gq)) * A := by positivity
  have hZv : cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n v p.2 = env / A := by
    rw [← hZ z]; rfl
  rw [hZv]
  have htr : (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) *
      (ENNReal.ofReal b * Yb))).toReal = r * (Real.exp (ξ * (Xc + Gq)) * (b * Yb.toReal)) := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hb]
  rw [htr]
  have hnum : 0 ≤ r * (Real.exp (ξ * (Xc + Gq)) * (b * Yb.toReal)) := by positivity
  calc r * (Real.exp (ξ * (Xc + Gq)) * (b * Yb.toReal)) / F
      ≤ r * (Real.exp (ξ * (Xc + Gq)) * (b * Yb.toReal)) / (r * Real.exp (ξ * (Xc - Gq)) * A) :=
        div_le_div_of_nonneg_left hnum hMpos hM
    _ = Real.exp (2 * ξ * Gq) * (b / env) * Yb.toReal * (env / A) := by
        have he : Real.exp (ξ * (Xc + Gq)) = Real.exp (2 * ξ * Gq) * Real.exp (ξ * (Xc - Gq)) := by
          rw [← Real.exp_add]; ring_nf
        rw [he]
        field_simp

omit [NeZero d] in
/-- **The outer cell is never active inside the block box.** Every set inside
`obox(0, Mb + 1 − Rk − a)` avoids the closed refresh footprint of the outer cell `none`. -/
theorem subset_convFree_none {K Mb : ℕ} {Rk a : ℝ} (hRk : 0 ≤ Rk) {U : Set (Space d)}
    (hU : U ⊆ obox (0 : Space d) ((Mb : ℝ) + 1 - Rk - a)) :
    U ⊆ convFree d K Mb Rk a none := by
  have hcK : cutoffScale K = rscale K := by
    unfold cutoffScale rscale
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
  have hrK1 : rscale K ≤ 1 := rscale_le_one K
  have hr2 : rscale K * (2 : ℝ) ^ K = 1 := by
    unfold rscale; rw [← mul_pow]; norm_num
  set c : ℝ := (Mb : ℝ) + 1 - Rk - a
  have hsub : convFootprint d K Mb Rk a none ⊆ ⋃ i : Fin d, {t : Space d | c ≤ |t i|} := by
    rintro t ⟨p, ⟨hp1, hp2⟩, hp0, hpt⟩
    rcases hp2 with hneg | hout
    · exact absurd hp0 (not_lt.2 hneg)
    · set q := p.2
      have hz : armCellIndex K q ∉ fineBlockBox d K Mb := fun hz =>
        (Set.mem_iInter₂.1 hout (armCellIndex K q) hz) (mem_armDyadicCell_index K q)
      simp only [fineBlockBox, HigherDimLFPP.Perc.boxF, Fintype.mem_piFinset, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      have hq := mem_armDyadicCell_index K q i
      have hti : |t i - q i| ≤ ‖t - q‖ := by
        have := PiLp.norm_apply_le (t - q) i
        simpa [Real.norm_eq_abs] using this
      have hp1' : p.1 < rscale K := by rw [← hcK]; exact hp1
      have hpR : p.1 * Rk ≤ Rk := by
        have := mul_le_mul_of_nonneg_right (hp1'.le.trans hrK1) hRk
        linarith
      have hqi : (Mb : ℝ) + 1 ≤ |q i| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
        simp only [Pi.zero_apply, zero_sub, zero_add] at hi
        have hN : ((((Mb + 1) * 2 ^ K : ℕ) : ℤ) : ℝ) = ((Mb : ℝ) + 1) * (2 : ℝ) ^ K := by
          push_cast; ring
        rcases hi with hlo | hhi
        · have h1 : ((armCellIndex K q i : ℤ) : ℝ) + 1 ≤ -((((Mb + 1) * 2 ^ K : ℕ) : ℤ) : ℝ) := by
            have : (armCellIndex K q i : ℤ) + 1 ≤ -(((Mb + 1) * 2 ^ K : ℕ) : ℤ) := by omega
            exact_mod_cast this
          rw [hN] at h1
          have h2 : q i < rscale K * (((armCellIndex K q i : ℤ) : ℝ) + 1) := hq.2
          have h3 : rscale K * (((armCellIndex K q i : ℤ) : ℝ) + 1) ≤
              rscale K * (-(((Mb : ℝ) + 1) * (2 : ℝ) ^ K)) :=
            mul_le_mul_of_nonneg_left h1 (rscale_pos K).le
          have h4 : rscale K * (-(((Mb : ℝ) + 1) * (2 : ℝ) ^ K)) = -((Mb : ℝ) + 1) := by
            rw [show rscale K * (-(((Mb : ℝ) + 1) * (2 : ℝ) ^ K)) =
              -(((Mb : ℝ) + 1) * (rscale K * (2 : ℝ) ^ K)) by ring, hr2, mul_one]
          rw [abs_of_neg (by linarith [h2, h3, h4] : q i < 0)]
          linarith
        · have h1 : ((((Mb + 1) * 2 ^ K : ℕ) : ℤ) : ℝ) ≤ ((armCellIndex K q i : ℤ) : ℝ) := by
            exact_mod_cast hhi.le
          rw [hN] at h1
          have h2 : rscale K * ((armCellIndex K q i : ℤ) : ℝ) ≤ q i := hq.1
          have h3 : rscale K * (((Mb : ℝ) + 1) * (2 : ℝ) ^ K) ≤
              rscale K * ((armCellIndex K q i : ℤ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (rscale_pos K).le
          have h4 : rscale K * (((Mb : ℝ) + 1) * (2 : ℝ) ^ K) = (Mb : ℝ) + 1 := by
            rw [show rscale K * (((Mb : ℝ) + 1) * (2 : ℝ) ^ K) =
              ((Mb : ℝ) + 1) * (rscale K * (2 : ℝ) ^ K) by ring, hr2, mul_one]
          have hMb : (0 : ℝ) ≤ (Mb : ℝ) + 1 := by positivity
          rw [abs_of_nonneg (by linarith)]
          linarith
      show c ≤ |t i|
      have htri : |q i| ≤ |t i| + |t i - q i| := by
        have := abs_sub_abs_le_abs_sub (q i) (t i)
        rw [abs_sub_comm (q i) (t i)] at this
        linarith
      simp only [c]
      linarith
  have hclosed : IsClosed (⋃ i : Fin d, {t : Space d | c ≤ |t i|}) :=
    isClosed_iUnion_of_finite fun i =>
      isClosed_le continuous_const (continuous_abs.comp ((PiLp.continuous_apply 2 _ i)))
  have hcl := closure_minimal hsub hclosed
  intro t ht htF
  have ht' : t ∈ closure (convFootprint d K Mb Rk a none) := by
    simpa [convFree] using htF
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcl ht')
  have := hU ht i
  simp only [PiLp.zero_apply, sub_zero] at this
  exact absurd hi (not_le.2 this)

/-- **The localized Lemma 5.2 lower bound.** A connected polygonal trace crossing the shell
`cbox c r₁ \ obox c r₂` has, **inside the shell**, mass at least the across-distance. Proof: §6's path
bound for the penalized fields `φ − k·dist(·, shell)` (equal to `φ` on the shell, so the across-distance is
unchanged), then monotone convergence `k → ∞` (`lintegral_iInf`). -/
theorem shell_mass_ge_across (G : PolygonalTrace (Space d)) (hG : IsConnected G.trace)
    {ξ : ℝ} (hξ : 0 < ξ) {φ : Space d → ℝ} (hφ : Continuous φ) (c : Space d) {r₁ r₂ : ℝ}
    (hr₂ : 0 ≤ r₂) (hr : r₂ < r₁) {x y : Space d} (hx : x ∈ G.trace) (hxin : x ∈ cbox c r₂)
    (hy : y ∈ G.trace) (hyout : y ∉ obox c r₁) :
    ENNReal.ofReal (acrossDist ξ φ c r₁ r₂) ≤
      ∫⁻ z in G.trace ∩ (cbox c r₁ \ obox c r₂), ENNReal.ofReal (Real.exp (ξ * φ z))
        ∂(Measure.hausdorffMeasure 1) := by
  set S := cbox c r₁ \ obox c r₂ with hS_def
  have hSc : IsClosed S :=
    (HigherDimLFPP.DGZ.isClosed_cbox c r₁).sdiff (HigherDimLFPP.DGZ.isOpen_obox c r₂)
  have hr1 : 0 ≤ r₁ := hr₂.trans hr.le
  have hne : S.Nonempty := by
    refine ⟨c + r₁ • EuclideanSpace.single (0 : Fin d) (1 : ℝ), ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · subst hi
        simp [abs_of_nonneg hr1]
      · simp [hi]
        exact hr1
    · intro h
      have := h 0
      simp [abs_of_nonneg hr1] at this
      linarith
  set g : Space d → ℝ := fun z => Metric.infDist z S with hg_def
  have hg : Continuous g := Metric.continuous_infDist_pt S
  have hg0 : ∀ z, 0 ≤ g z := fun z => Metric.infDist_nonneg
  let φk : ℕ → Space d → ℝ := fun k z => φ z - k * g z
  have hφk : ∀ k, Continuous (φk k) := fun k => hφ.sub (continuous_const.mul hg)
  let f : ℕ → Space d → ℝ≥0∞ := fun k z => ENNReal.ofReal (Real.exp (ξ * φk k z))
  have hfm : ∀ k, Measurable (f k) := fun k =>
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (hφk k)))).measurable
  have hanti : Antitone f := by
    intro a b hab z
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ hξ.le
    have : (a : ℝ) * g z ≤ b * g z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (hg0 z)
    simp only [φk]
    linarith
  have hbound : ∀ k, ENNReal.ofReal (acrossDist ξ φ c r₁ r₂) ≤ G.mass (f k) := by
    intro k
    obtain ⟨P, hP, -, hlen⟩ := G.exists_lfppPath_le_mass hG.isPreconnected ξ (hφk k) hx hy
    have hP' : HigherDimLFPP.IsPcwC1Path P x y := hP
    have h1 : acrossDist ξ φ c r₁ r₂ ≤ 1 * acrossDist ξ (φk k) c r₁ r₂ :=
      acrossDist_le_mul_of_exp_le hφ (hφk k) hr zero_le_one (fun u hu => by
        have : g u = 0 := Metric.infDist_zero_of_mem hu
        simp [φk, this])
    have h2 := acrossDist_le_lfppLength_of_crossing (ξ := ξ) (c := c) (hφk k) hr hP'
      (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (by rw [hP'.source]; exact hxin) (by rw [hP'.target]; exact hyout)
    calc ENNReal.ofReal (acrossDist ξ φ c r₁ r₂)
        ≤ ENNReal.ofReal (HigherDimLFPP.lfppLength ξ (φk k) P) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = weightedLength ξ (φk k) P := (HigherDimLQGMetric.lfppLen_eq_ofReal (hφk k) hP).symm
      _ ≤ _ := hlen
  have hfin : ∫⁻ z in G.trace, f 0 z ∂(Measure.hausdorffMeasure 1) ≠ ⊤ :=
    (G.mass_ofReal_lt_top
      ((Real.continuous_exp.comp (continuous_const.mul (hφk 0))).continuousOn)).ne
  have hinf := lintegral_iInf (μ := (Measure.hausdorffMeasure 1).restrict G.trace) hfm hanti hfin
  have hpt : ∀ z, ⨅ k, f k z ≤ S.indicator (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      refine (iInf_le _ 0).trans (le_of_eq ?_)
      simp [f, φk]
    · rw [Set.indicator_of_notMem hz]
      have hgpos : 0 < g z := (hSc.notMem_iff_infDist_pos hne).1 hz
      have hq : Real.exp (-(ξ * g z)) < 1 :=
        (Real.exp_lt_exp.2 (by nlinarith : -(ξ * g z) < 0)).trans_eq Real.exp_zero
      have hfk : ∀ k : ℕ, f k z =
          ENNReal.ofReal (Real.exp (ξ * φ z) * Real.exp (-(ξ * g z)) ^ k) := by
        intro k
        simp only [f, φk]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
        ring
      have htend : Filter.Tendsto (fun k : ℕ => f k z) Filter.atTop (nhds 0) := by
        rw [show (fun k : ℕ => f k z) = fun k : ℕ =>
          ENNReal.ofReal (Real.exp (ξ * φ z) * Real.exp (-(ξ * g z)) ^ k) from funext hfk]
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq).const_mul
          (Real.exp (ξ * φ z))
        rw [mul_zero] at h1
        have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
        rw [ENNReal.ofReal_zero] at h2
        exact h2
      exact ge_of_tendsto' htend (fun k => iInf_le _ k)
  calc ENNReal.ofReal (acrossDist ξ φ c r₁ r₂)
      ≤ ⨅ k, G.mass (f k) := le_iInf hbound
    _ = ∫⁻ z in G.trace, ⨅ k, f k z ∂(Measure.hausdorffMeasure 1) := by
        unfold PolygonalTrace.mass
        exact hinf.symm
    _ ≤ ∫⁻ z in G.trace, S.indicator (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) z
          ∂(Measure.hausdorffMeasure 1) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_indicator hSc.measurableSet, Measure.restrict_restrict hSc.measurableSet,
          Set.inter_comm]

omit [NeZero d] in
/-- The scaling and level comparison of the across-distance (deterministic). -/
theorem across_scaled_ge {ξ : ℝ} {φ ψ : Space d → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (v : Space d) {r ρi ρo cl : ℝ} (hr : 0 < r) (hρ : ρi < ρo)
    (hlow : ∀ u ∈ cbox (0 : Space d) ρo \ obox (0 : Space d) ρi,
      Real.exp (ξ * cl) * Real.exp (ξ * ψ u) ≤ Real.exp (ξ * φ (v + r • u))) :
    r * Real.exp (ξ * cl) * acrossDist ξ ψ 0 ρo ρi ≤ acrossDist ξ φ v (r * ρo) (r * ρi) := by
  have hscale := acrossDist_smul_add (x₀ := v) (ξ := ξ) (φ := φ) hr (0 : Space d) ρo ρi
  simp only [smul_zero, add_zero] at hscale
  have hTc : Continuous fun z : Space d => φ (v + r • z) :=
    hφ.comp (continuous_const.add (continuous_const_smul r))
  have hpos : 0 < Real.exp (ξ * cl) := Real.exp_pos _
  have hcmp := acrossDist_le_mul_of_exp_le (ξ := ξ) (c := (0 : Space d)) hψ hTc hρ
    (C := (Real.exp (ξ * cl))⁻¹) (inv_nonneg.2 hpos.le) (fun u hu => by
      rw [le_inv_mul_iff₀ hpos]
      exact hlow u hu)
  calc r * Real.exp (ξ * cl) * acrossDist ξ ψ 0 ρo ρi
      ≤ r * Real.exp (ξ * cl) * ((Real.exp (ξ * cl))⁻¹ *
          acrossDist ξ (fun z => φ (v + r • z)) 0 ρo ρi) := by gcongr
    _ = r * acrossDist ξ (fun z => φ (v + r • z)) 0 ρo ρi := by field_simp
    _ = acrossDist ξ φ v (r * ρo) (r * ρi) := hscale.symm

/-- **The localized lower bound at an active cell (old configuration).** As
`conv_active_mass_lower`, with the old mass **inside the cell's shell**
`cbox(v, 2^{-K}ρₒ) \ obox(v, 2^{-K}ρᵢ)`. -/
theorem conv_active_shell_lower (Kn : NoiseKernel d) (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (hRρ : 0 ≤ Rρ) {K Mb n : ℕ} (hKn : K ≤ n)
    {ξ : ℝ} (hξ : 0 < ξ) (x₀ : Space d) {Sbox Rosc ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρio : ρi < ρo)
    (hRosc : ρo + Rρ ≤ Rosc) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb ∧
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, cellCenter K z.1 ∈ Osc.box x₀ Sbox →
      ∀ (A : PolygonalTrace (Space d)), IsConnected A.trace →
      ∀ x ∈ A.trace, x ∈ cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * ρi) →
      ∀ y ∈ A.trace, y ∉ obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * ρo) →
        ENNReal.ofReal ((dyadicScale (K : ℝ≥0)).1 *
            Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 -
              coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1)) *
            acrossDist ξ (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb (cellCenter K z.1) p))
              0 ρo ρi) ≤
          ∫⁻ x in A.trace ∩ (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * ρo) \
              obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * ρi)),
            ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)
            ∂(Measure.hausdorffMeasure 1) := by
  filter_upwards [cell_split_copy (Mb := Mb) Kn ρ hKn
    (fun z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} => cellCenter K z.1)] with p hp
  refine ⟨hp.1, fun z hz A hA x hx hxin y hy hyout => ?_⟩
  set v := cellCenter K z.1
  set r := (dyadicScale (K : ℝ≥0)).1
  have hr : 0 < r := (dyadicScale (K : ℝ≥0)).2
  set ψ := srcX ρ (refFine Kn) (n - K) (cellPoint K Mb v p)
  set φ := (convOldFields Kn ρ Mb n K p).2
  have hlow : ∀ u ∈ cbox (0 : Space d) ρo \ obox (0 : Space d) ρi,
      Real.exp (ξ * (cellCoarseField Kn K Mb v p.1 -
          coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1)) *
        Real.exp (ξ * ψ u) ≤ Real.exp (ξ * φ (v + r • u)) := by
    intro u hu
    have hu' : u ∈ cbox (0 : Space d) (ρo + 0) := by rw [add_zero]; exact hu.1
    have hosc := cell_coarse_osc_le (Mb := Mb) Kn ρ hρ hRρ hKn x₀ (Sbox := Sbox) (Rosc := Rosc)
      (r₁ := ρo) (η := 0) (by linarith) (by linarith) hz p.1 u hu'
    have hsplit := hp.2 z u
    rw [← Real.exp_add, hsplit]
    apply Real.exp_le_exp.2
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hξ.le
    have := (abs_le.1 hosc).1
    linarith
  have h1 := across_scaled_ge φ.continuous ψ.continuous v hr hρio hlow
  have h2 := shell_mass_ge_across A hA hξ φ.continuous v (mul_nonneg hr.le hρi)
    (mul_lt_mul_of_pos_left hρio hr) hx hxin hy hyout
  exact (ENNReal.ofReal_le_ofReal h1).trans h2

omit [NeZero d] in
open Classical in
/-- **Bounded overlap of the cell boxes.** A point lies in at most `(⌈2ρₒ⌉₊ + 1)^d` of the boxes
`cbox(centre_S, 2^{-K} ρₒ)`. -/
theorem card_cells_near_le (K Mb : ℕ) (ρo : ℝ) (t : Space d) :
    (Finset.univ.filter (fun z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} =>
      t ∈ cbox (cellCenter K z.1) (rscale K * ρo))).card ≤ (⌈2 * ρo⌉₊ + 1) ^ d := by
  classical
  have hr := rscale_pos K
  set r := rscale K
  let a : Fin d → ℝ := fun i => t i / r - 1 / 2
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun i => Finset.Icc ⌈a i - ρo⌉ ⌊a i + ρo⌋
  have hsub : (Finset.univ.filter (fun z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} =>
      t ∈ cbox (cellCenter K z.1) (r * ρo))).map (Function.Embedding.subtype _) ⊆ box := by
    intro w hw
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [Fintype.mem_piFinset]
    intro i
    have h := hz i
    have hci : (cellCenter K z.1) i = r * ((z.1 i : ℝ) + 1 / 2) := rfl
    rw [hci, abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · apply Int.ceil_le.2
      have : t i / r ≤ (z.1 i : ℝ) + 1 / 2 + ρo := by
        rw [div_le_iff₀ hr]; nlinarith
      simp only [a]
      linarith
    · apply Int.le_floor.2
      have : (z.1 i : ℝ) + 1 / 2 - ρo ≤ t i / r := by
        rw [le_div_iff₀ hr]; nlinarith
      simp only [a]
      linarith
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ i, (Finset.Icc ⌈a i - ρo⌉ ⌊a i + ρo⌋).card
      ≤ (⌈2 * ρo⌉₊ + 1) ^ (Finset.univ : Finset (Fin d)).card := by
        apply Finset.prod_le_pow_card
        intro i _
        rw [Int.card_Icc]
        apply Int.toNat_le.2
        have h1 := Int.floor_le (a i + ρo)
        have h2 := Int.le_ceil (a i - ρo)
        have h3 := Nat.le_ceil (2 * ρo)
        have : ((⌊a i + ρo⌋ - ⌈a i - ρo⌉ : ℤ) : ℝ) ≤ ((⌈2 * ρo⌉₊ : ℤ) : ℝ) := by
          push_cast
          linarith
        have h4 : ⌊a i + ρo⌋ - ⌈a i - ρo⌉ ≤ (⌈2 * ρo⌉₊ : ℤ) := by exact_mod_cast this
        push_cast
        linarith
    _ = (⌈2 * ρo⌉₊ + 1) ^ d := by rw [Finset.card_univ, Fintype.card_fin]

omit [NeZero d] in
/-- **The shell masses of all cells add up to at most `(⌈2ρₒ⌉₊+1)^d` times the mass.** -/
theorem sum_cell_mass_le (K Mb : ℕ) (ρo : ℝ) (A : Set (Space d)) {w : Space d → ℝ≥0∞}
    (hw : Measurable w) (μ : Measure (Space d))
    (B : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Set (Space d))
    (hBm : ∀ z, MeasurableSet (B z)) (hB : ∀ z, B z ⊆ cbox (cellCenter K z.1) (rscale K * ρo))
    (s : Finset {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) :
    ∑ z ∈ s, ∫⁻ x in A ∩ B z, w x ∂μ ≤ ((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) * ∫⁻ x in A, w x ∂μ := by
  classical
  have e1 : ∀ z, ∫⁻ x in A ∩ B z, w x ∂μ = ∫⁻ x in A, (B z).indicator w x ∂μ := by
    intro z
    rw [lintegral_indicator (hBm z), Measure.restrict_restrict (hBm z), Set.inter_comm]
  simp_rw [e1]
  rw [← lintegral_finsetSum _ (fun z _ => hw.indicator (hBm z)), ← lintegral_const_mul _ hw]
  apply lintegral_mono
  intro x
  show ∑ z ∈ s, (B z).indicator w x ≤ (((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) : ℝ≥0∞) * w x
  have e2 : ∑ z ∈ s, (B z).indicator w x = ∑ z ∈ s.filter (fun z => x ∈ B z), w x := by
    rw [Finset.sum_filter]
    rfl
  rw [e2, Finset.sum_const, nsmul_eq_mul]
  gcongr
  have hsub : s.filter (fun z => x ∈ B z) ⊆ Finset.univ.filter (fun z :
      {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} => x ∈ cbox (cellCenter K z.1) (rscale K * ρo)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hB z hz.2
  exact_mod_cast (Finset.card_le_card hsub).trans (card_cells_near_le K Mb ρo x)

/-- **The summed core budgets over `F`** (the sum clause of SV-09.20). A.s. on the copy space, for every
`ε`-near-minimizer (`ε ≤ 2C`) of the old objective whose geometry has a target interval of length
`≥ 2^{1-K} ρₒ`, and every finite family `s` of active cells with centres in the working box, the summed
core budgets `2^{-K} e^{ξ(X_S+G)} b Y_S` over `F` are at most `(⌈2ρₒ⌉₊+1)^d e^{2ξG} (b/𝓔_{n-K}) max Fx`, for
every `Fx ≥ 0` dominating `Y_S Z_S` (`Z_S = cellZconv`). Proof: the localized lower bound
`conv_active_shell_lower` in every active cell, the bounded overlap `sum_cell_mass_le`, and
`mass ≤ F` for near-minimizers. -/
theorem conv_active_core_sum_div_F (Kn : NoiseKernel d) (ρ : Mollifier d) {Rk Rρ : ℝ}
    (hRk : 0 ≤ Rk) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (hRρ : 0 ≤ Rρ) {K Mb n : ℕ}
    (hKn : K ≤ n) {ξ : ℝ} (hξ : 0 < ξ) (x₀ : Space d) {Sbox Rosc ρi ρo : ℝ} (hρio : ρi < ρo)
    (hRosc : ρo + Rρ ≤ Rosc) (hinner : 1 / 2 + Rk + Rρ < ρi)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {R : ℕ} (hR : 0 < R) (chiA eta : ℝ) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb ∧
      ∀ (T : NetworkGeometry d) (α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ},
      ε ≤ 2 * Cs.val → ∀ (G : MarkedPolygonalNetwork T),
      G.objective (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
        networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam + ε →
      ∀ i : Fin 2, 2 * ((dyadicScale (K : ℝ≥0)).1 * ρo) ≤ T.right i - T.left i →
      ∀ s : Finset {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      (∀ z ∈ s, cellCenter K z.1 ∈ Osc.box x₀ Sbox ∧
        ¬ G.graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z)) →
      ∀ (b : ℝ) (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → ℝ≥0∞)
        (Fx : CellIdx d K Mb → ℝ), 0 ≤ b → (∀ S, 0 ≤ Fx S) →
      (∀ z, (Yb z).toReal *
          cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) p.2 ≤ Fx (some z)) →
        ∑ z ∈ s, (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 +
              coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1))) *
              (ENNReal.ofReal b * Yb z))).toReal /
          networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
            (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
        (((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) : ℝ) *
          (Real.exp (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1) *
            (b / crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
              (chiA - eta) (n - K)) * Finset.univ.sup' Finset.univ_nonempty Fx) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hρi0 : 0 ≤ ρi := by linarith
  have hZall : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
        refZ Kn ρ ξ p₀ R chiA eta 0 ρo ρi (n - K) (cellPoint K Mb (cellCenter K z.1) p) =
          cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) p.2 :=
    ae_all_iff.2 fun z => ae_refZ_eq_cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi hKn (cellCenter K z.1)
  filter_upwards [conv_active_shell_lower (Mb := Mb) Kn ρ hρ hRρ hKn hξ x₀ (Sbox := Sbox)
    hρi0 hρio hRosc, hZall] with p hp hZ
  refine ⟨hp.1, fun T α m Cs lam ε hε G hG i hlong s hs b Yb Fx hb hFx0 hFx => ?_⟩
  set r := (dyadicScale (K : ℝ≥0)).1 with hr_def
  have hr : 0 < r := (dyadicScale (K : ℝ≥0)).2
  set Gq := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1
  set env := crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
    (chiA - eta) (n - K)
  have henv : 0 < env := crossingEnvelope_pos (fun N => lowCrossingQuantile_pos hd stdP
    (convField ρ (refFine Kn)) (fun N => measurable_sourceStationary ρ (refFine_spec Kn).measurable
      (N : ℝ≥0)) ξ hp₀ hp₁ hR N) _ _
  set F := networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
    (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam
  have hFpos : 0 < F := networkF_pos _ _ _ _ _
  set Nd : ℕ := (⌈2 * ρo⌉₊ + 1) ^ d
  let w : Space d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)
  have hwm : Measurable w := (ENNReal.continuous_ofReal.comp
    (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val.continuous).measurable
  let shell : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Set (Space d) := fun z =>
    cbox (cellCenter K z.1) (r * ρo) \ obox (cellCenter K z.1) (r * ρi)
  let A : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → ℝ := fun z =>
    acrossDist ξ (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb (cellCenter K z.1) p)) 0 ρo ρi
  have hA : ∀ z, 0 < A z := fun z =>
    HigherDimLQGMetric.DGZ.acrossDist_pos hd (srcX ρ (refFine Kn) (n - K)
      (cellPoint K Mb (cellCenter K z.1) p)).continuous hρi0 hρio
  let ℓ : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → ℝ := fun z =>
    r * Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 - Gq)) * A z
  have hℓ0 : ∀ z, 0 ≤ ℓ z := fun z =>
    mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le) (hA z).le
  let mz : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → ℝ≥0∞ := fun z =>
    ∫⁻ x in G.graph.trace ∩ shell z, w x ∂(Measure.hausdorffMeasure 1)
  have hmass_fin := G.density_mass_lt_top (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
  have hmz_fin : ∀ z, mz z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top hmass_fin.ne (lintegral_mono_set Set.inter_subset_left)
  have hrK : r = rscale K := dyadicScale_nat K
  have hrn : (dyadicScale (n : ℝ≥0)).1 ≤ r := by
    rw [hrK, dyadicScale_nat n]; exact rscale_le_of_le hKn
  have hin : rscale K * (1 / 2 + Rk) + (dyadicScale (n : ℝ≥0)).1 * Rρ < r * ρi := by
    rw [← hrK]
    have : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ r * Rρ := mul_le_mul_of_nonneg_right hrn hRρ
    nlinarith
  have hℓ : ∀ z ∈ s, ℓ z ≤ (mz z).toReal := by
    intro z hz
    obtain ⟨hzbox, hact⟩ := hs z hz
    obtain ⟨x, hx, hxin⟩ := active_meets_inner hRk z hin hact
    obtain ⟨y, hy, hyout⟩ := network_leaves_obox G i (cellCenter K z.1) hlong
    exact (ENNReal.ofReal_le_iff_le_toReal (hmz_fin z)).1
      (hp.2 z hzbox G.graph G.graph_connected x hx hxin y hy hyout)
  have hsum_m : ∑ z ∈ s, mz z ≤ ((Nd : ℕ) : ℝ≥0∞) * G.graph.mass w :=
    sum_cell_mass_le K Mb ρo G.graph.trace hwm _ shell
      (fun z => (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet.diff
        (HigherDimLFPP.DGZ.isOpen_obox _ _).measurableSet)
      (fun z => by simp only [shell]; rw [← hrK]; exact Set.sdiff_subset) s
  have hsum_real : ∑ z ∈ s, ℓ z ≤ (Nd : ℝ) * F := by
    calc ∑ z ∈ s, ℓ z ≤ ∑ z ∈ s, (mz z).toReal := Finset.sum_le_sum hℓ
      _ = (∑ z ∈ s, mz z).toReal := (ENNReal.toReal_sum (fun z _ => hmz_fin z)).symm
      _ ≤ (((Nd : ℕ) : ℝ≥0∞) * G.graph.mass w).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hmass_fin.ne) hsum_m
      _ = (Nd : ℝ) * (G.graph.mass w).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      _ ≤ (Nd : ℝ) * F := by
          gcongr
          exact mass_toReal_le_networkF_of_near G _ _ Cs lam hε hG
  set Mx := Finset.univ.sup' Finset.univ_nonempty Fx
  have hMx0 : 0 ≤ Mx := (hFx0 none).trans (Finset.le_sup' Fx (Finset.mem_univ none))
  have hc0 : 0 ≤ Real.exp (2 * ξ * Gq) * (b / env) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hb henv.le)
  have hterm : ∀ z ∈ s, (ENNReal.ofReal r *
      (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 + Gq))) *
        (ENNReal.ofReal b * Yb z))).toReal ≤ Real.exp (2 * ξ * Gq) * (b / env) * Mx * ℓ z := by
    intro z _
    have htr : (ENNReal.ofReal r *
        (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 + Gq))) *
          (ENNReal.ofReal b * Yb z))).toReal =
        r * (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 + Gq)) *
          (b * (Yb z).toReal)) := by
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hb]
    rw [htr]
    have hZz : cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) p.2 = env / A z := by
      rw [← hZ z]; rfl
    have hYZ : (Yb z).toReal * (env / A z) ≤ Mx := by
      rw [← hZz]; exact (hFx z).trans (Finset.le_sup' Fx (Finset.mem_univ _))
    have he : Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 + Gq)) =
        Real.exp (2 * ξ * Gq) *
          Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 - Gq)) := by
      rw [← Real.exp_add]; ring_nf
    have hAz := (hA z).ne'
    have hid : r * (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 + Gq)) *
        (b * (Yb z).toReal)) =
        Real.exp (2 * ξ * Gq) * (b / env) * ((Yb z).toReal * (env / A z)) * ℓ z := by
      rw [he]
      simp only [ℓ]
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYZ hc0) (hℓ0 z)
  rw [← Finset.sum_div, div_le_iff₀ hFpos]
  calc ∑ z ∈ s, (ENNReal.ofReal r *
        (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 + Gq))) *
          (ENNReal.ofReal b * Yb z))).toReal
      ≤ ∑ z ∈ s, Real.exp (2 * ξ * Gq) * (b / env) * Mx * ℓ z := Finset.sum_le_sum hterm
    _ = Real.exp (2 * ξ * Gq) * (b / env) * Mx * ∑ z ∈ s, ℓ z := by rw [Finset.mul_sum]
    _ ≤ Real.exp (2 * ξ * Gq) * (b / env) * Mx * ((Nd : ℝ) * F) :=
        mul_le_mul_of_nonneg_left hsum_real (mul_nonneg hc0 hMx0)
    _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.mass_ge_across_of_spans
#print axioms PositiveQMetric.network_leaves_obox
#print axioms PositiveQMetric.active_meets_inner
#print axioms PositiveQMetric.mass_toReal_le_networkF_of_near
#print axioms PositiveQMetric.cell_split_copy
#print axioms PositiveQMetric.conv_active_mass_lower
#print axioms PositiveQMetric.conv_active_core_div_F
#print axioms PositiveQMetric.subset_convFree_none
#print axioms PositiveQMetric.shell_mass_ge_across
#print axioms PositiveQMetric.across_scaled_ge
#print axioms PositiveQMetric.conv_active_shell_lower
#print axioms PositiveQMetric.card_cells_near_le
#print axioms PositiveQMetric.sum_cell_mass_le
#print axioms PositiveQMetric.conv_active_core_sum_div_F
