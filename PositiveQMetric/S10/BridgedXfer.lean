import PositiveQMetric.S10.B2_Endpoint
import PositiveQMetric.Interfaces.TransferInputs
import PositiveQMetric.Interfaces.I06Close
import PositiveQMetric.Interfaces.I03Pinned
import PositiveQMetric.Interfaces.I03FiniteCutoff
import PositiveQMetric.Interfaces.I02Reference
import PositiveQMetric.Interfaces.I01Normalizer

/-!
# Theorem 11.1 (1)–(3) in S11's form: XFER-1's inputs `I1`, `I2c`, `I3`

Packet PR-SV-10 (round 3). `Interfaces.XferS11Inputs p` (`Interfaces/TransferInputs.lean`) bundles
the §§8, 10–11 inputs of `S11.s11_lfpp_construction` in pinned units (`fieldLaw p = normLGFLaw`,
pinned median `a p ε`, every physical scale `ε`). Here its three Theorem 11.1 components are
derived from I06's output `UniformEstimates p` (Theorem 11.1 items 1–3 in pinned units for every
`ε ≤ 1`):

* `I1 = S11NormalizerRatioLFPP` (Theorem 11.1(1)) — `s10x_normalizerRatio`: from the all-real
  ratios, `2^j a_{ε/2^j}/a_ε ≥ C⁻¹ 2^{j(1-χ-η)} = C⁻¹ 2^{j(ξQ-η)}`, since `χ = 1 - ξQ`;
* `I2c = S11InverseCrossingLFPP` (Theorem 11.1(2)) — `s10x_inverseCrossing`: for nested
  rational cubes `cl V ⊆ W`, the boundary value dominates the normalized crossing of the
  concentric annulus about `V`'s center with radii `r_V < r' = min_i (r_W - |c_{V,i} - c_{W,i}|)`
  (`acrossDist_le_lfppDistOn`; every point of `∂W` lies outside the open box of radius `r'`);
* `I3 = S11InternalPointMomentLFPP` ((12.1) = Theorem 11.1(3)) — `s10x_internalPointMoment`.

`UniformEstimates p` itself comes from PR-SV-10-B2's landed chain (8a76d3a6b):
`S10B2LocalInputs p` → `s10b2_i06Section10Input_local'` → I06's `i06_stationaryOutput_of_s10`
(with I02's proved `i02_exponent`) → the XR-F01 transfer `i06_inputs_of_stationary` → the four
pinned I06 inputs → `s10x_uniformEstimates_of_pinned` (I01's `i01_holds` for the normalizer).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces S11

/-- **I06's output `UniformEstimates` from its four pinned inputs** (the body of I06's
`i06_holds`, which uses only the normalizer statement among its other premises). -/
theorem s10x_uniformEstimates_of_pinned (p : Parameters)
    (hI : I06IntegerNormalizerRatiosInput p) (hF : I06FractionalNormalizerBridgeInput p)
    (hInv : I06InverseCrossingMomentsInput p) (hE : I06EndpointMomentsInput p) :
    UniformEstimates p := by
  have hfin : ∀ K : ℝ≥0∞, K < ⊤ → K ≤ ENNReal.ofReal (K.toReal + 1) := fun K hK =>
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨i06_real_normalizer_ratios p (i01_holds p) hI hF, ?_, ?_⟩
  · intro A q hq
    obtain ⟨K, hK, hbound⟩ := hInv A q hq
    refine ⟨K.toReal + 1, by positivity, fun ε hε => ?_⟩
    obtain ⟨t, rfl⟩ := i06_exists_dyadicScale ε hε
    exact (hbound t).trans (hfin K hK)
  · obtain ⟨q, β, hq, hβ, hpoint, hlocal⟩ := hE
    refine ⟨q, β, hq, hβ, ?_, ?_⟩
    · intro U hU x y hx hy
      obtain ⟨K, hK, hbound⟩ := hpoint U hU x y hx hy
      refine ⟨K.toReal + 1, by positivity, fun ε hε => ?_⟩
      obtain ⟨t, rfl⟩ := i06_exists_dyadicScale ε hε
      exact (hbound t).trans (hfin K hK)
    · intro U hU K hK hKU
      obtain ⟨C, r, hC, hr, hbound⟩ := hlocal U hU K hK hKU
      exact ⟨C, r, hC, hr, fun ε hε x hx y hy hxy => by
        obtain ⟨t, rfl⟩ := i06_exists_dyadicScale ε hε
        exact hbound t x hx y hy hxy⟩

/-- **Theorem 11.1 items 1–3 in pinned units for the actual LFPP, from PR-SV-10-B2's bundle.** -/
theorem s10x_uniformEstimates (p : Parameters) (hQ : 0 < Q p) (hloc : S10B2LocalInputs p) :
    UniformEstimates p := by
  obtain ⟨hI, hF, hInv, hE⟩ := i06_inputs_of_stationary p
    (i06_stationaryOutput_of_s10 p hQ (i02_exponent p) (s10b2_i06Section10Input_local' p hloc))
  exact s10x_uniformEstimates_of_pinned p hI hF hInv hE

/-- Physical scales at most one are eventually reached along `smallScales`. -/
theorem s10x_eventually_le_one : ∀ᶠ ε : Scale in smallScales, ε.1 ≤ 1 :=
  tendsto_comap.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))

/-- **`I1 = S11NormalizerRatioLFPP` (Theorem 11.1(1)) from `UniformEstimates`.** -/
theorem s10x_normalizerRatio (p : Parameters) (hU : UniformEstimates p) :
    S11NormalizerRatioLFPP p := by
  obtain ⟨hrat, -, -⟩ := hU
  intro η hη
  obtain ⟨c, C, hc, hC, hr⟩ := hrat η hη
  refine ⟨C⁻¹, inv_pos.mpr hC, fun j => ?_⟩
  filter_upwards [s10x_eventually_le_one] with ε hε
  obtain ⟨t, rfl⟩ := i06_exists_dyadicScale ε hε
  have hdiv : divScale (dyadicScale t) (twoPowScale j) = dyadicScale (t + j) := by
    apply Subtype.ext
    change (2 : ℝ) ^ (-(t : ℝ)) / (2 : ℝ) ^ j = (2 : ℝ) ^ (-(((t + j : ℝ≥0)) : ℝ))
    rw [NNReal.coe_add, NNReal.coe_natCast, neg_add, Real.rpow_add (by norm_num),
      Real.rpow_neg (by norm_num) (j : ℝ), Real.rpow_natCast, div_eq_mul_inv]
  rw [hdiv]
  have h := (hr t (t + j) le_self_add).2
  have hsub : ((t + j : ℝ≥0) : ℝ) - (t : ℝ) = j := by
    rw [NNReal.coe_add, NNReal.coe_natCast]; ring
  rw [hsub] at h
  have hat := S11.a_pos p (dyadicScale t)
  have hatj := S11.a_pos p (dyadicScale (t + j))
  rw [div_le_iff₀ hatj] at h
  -- `2^j a_{t+j} / a_t ≥ C⁻¹ 2^{j(ξQ-η)}`
  have hpow : (2 : ℝ) ^ ((j : ℝ) * (p.ξ.1 * Q p - η)) * (2 : ℝ) ^ ((χ p + η) * (j : ℝ)) =
      (2 : ℝ) ^ j := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
    congr 1
    unfold χ; ring
  rw [le_div_iff₀ hat]
  have hX : 0 < (2 : ℝ) ^ ((j : ℝ) * (p.ξ.1 * Q p - η)) := by positivity
  calc C⁻¹ * (2 : ℝ) ^ ((j : ℝ) * (p.ξ.1 * Q p - η)) * a p (dyadicScale t)
      ≤ C⁻¹ * (2 : ℝ) ^ ((j : ℝ) * (p.ξ.1 * Q p - η)) *
          (C * (2 : ℝ) ^ ((χ p + η) * (j : ℝ)) * a p (dyadicScale (t + j))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2 : ℝ) ^ ((j : ℝ) * (p.ξ.1 * Q p - η)) * (2 : ℝ) ^ ((χ p + η) * (j : ℝ)) *
          a p (dyadicScale (t + j)) := by
        field_simp
    _ = (2 : ℝ) ^ j * a p (dyadicScale (t + j)) := by rw [hpow]

/-- The concentric outer radius for nested rational cubes: `r_V < r'` and `∂W` lies outside the
open box `obox(c_V, r')`. -/
theorem s10x_nested_radius {d : ℕ} (hd : 0 < d) (V W : RationalCube d)
    (hVW : closure V.openSet ⊆ W.openSet) :
    ∃ r' : ℝ, ((V.2 : ℚ) : ℝ) < r' ∧
      ∀ v ∈ frontier W.openSet, v ∉ obox (HigherDimLFPP.ratPt V.1) r' := by
  classical
  set cV := HigherDimLFPP.ratPt V.1 with hcV
  set cW := HigherDimLFPP.ratPt W.1 with hcW
  set rV : ℝ := ((V.2 : ℚ) : ℝ) with hrV
  set rW : ℝ := ((W.2 : ℚ) : ℝ) with hrW
  have hrV0 : 0 < rV := by rw [hrV]; exact_mod_cast V.2.2
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne (fun i => rW - |cV i - cW i|), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro i _
    -- the corner of `cbox(c_V, r_V)` in the direction of `c_V - c_W`
    set s : ℝ := if cW i ≤ cV i then 1 else -1 with hs
    set x : Space d := cV + (s * rV) • EuclideanSpace.single i (1 : ℝ) with hx
    have hxj : ∀ j, x j - cV j = if j = i then s * rV else 0 := by
      intro j
      simp only [hx, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
      split_ifs <;> ring
    have hsabs : |s| = 1 := by rw [hs]; split_ifs <;> simp
    have hxl : x ∈ HigherDimLQGMetric.DGZ.lsph cV rV := by
      refine ⟨fun j => ?_, fun hxo => ?_⟩
      · rw [hxj j]; split_ifs
        · rw [abs_mul, hsabs, one_mul, abs_of_pos hrV0]
        · simp [hrV0.le]
      · have := hxo i
        rw [hxj i, if_pos rfl, abs_mul, hsabs, one_mul, abs_of_pos hrV0] at this
        exact lt_irrefl _ this
    have hxW : x ∈ W.openSet :=
      hVW (frontier_subset_closure (i03_lsph_subset_frontier cV hrV0 hxl))
    have hi := hxW i
    have hxi : x i - cW i = (cV i - cW i) + s * rV := by
      have := hxj i; rw [if_pos rfl] at this; linarith
    change |x i - cW i| < rW at hi
    rw [hxi] at hi
    have key : |cV i - cW i + s * rV| = |cV i - cW i| + rV := by
      rw [hs]
      split_ifs with hc
      · rw [one_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      · push Not at hc
        rw [neg_one_mul, abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
    rw [key] at hi
    linarith
  · intro v hv hvo
    have hvl := i03_frontier_subset_lsph rW cW hv
    apply hvl.2
    intro j
    have h1 := hvo j
    have h2 : Finset.univ.inf' hne (fun i => rW - |cV i - cW i|) ≤ rW - |cV j - cW j| :=
      Finset.inf'_le _ (Finset.mem_univ j)
    have h3 : |v j - cW j| ≤ |v j - cV j| + |cV j - cW j| := by
      have := abs_add_le (v j - cV j) (cV j - cW j); ring_nf at this ⊢; linarith
    change |v j - cW j| < rW
    linarith

/-- **`I2c = S11InverseCrossingLFPP` (Theorem 11.1(2)) from `UniformEstimates`.** -/
theorem s10x_inverseCrossing (p : Parameters) (hU : UniformEstimates p) :
    S11InverseCrossingLFPP p := by
  obtain ⟨-, hinv, -⟩ := hU
  intro V W hVW q hq
  have hd : 0 < p.d := by have := p.dimension; omega
  obtain ⟨r', hr'V, hr'W⟩ := s10x_nested_radius hd V W hVW
  have hrV0 : (0 : ℝ) < ((V.2 : ℚ) : ℝ) := by exact_mod_cast V.2.2
  let A : Annulus p.d := ⟨HigherDimLFPP.ratPt V.1, ⟨((V.2 : ℚ) : ℝ), hrV0⟩,
    ⟨r', hrV0.trans hr'V⟩, hr'V⟩
  obtain ⟨C, hC, hbd⟩ := hinv A q hq
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [s10x_eventually_le_one] with ε hε
  refine le_trans (lintegral_mono fun h => ?_) (hbd ε hε)
  -- the boundary value dominates the normalized annular crossing
  have ha := S11.a_pos p ε
  set X := crossing p ε A h with hXdef
  have hYB : ENNReal.ofReal (a p ε)⁻¹ * X ≤ boundaryVal p ε V W h := by
    rw [boundaryVal_eq]
    refine le_iInf₂ fun z hz => ?_
    unfold normalizedLFPP
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [hXdef, i03_crossing_eq]
    change ENNReal.ofReal (acrossDist p.ξ.1 (mollify p.ρ ε h) (HigherDimLFPP.ratPt V.1) r'
      ((V.2 : ℚ) : ℝ)) ≤ weightedDistanceIn p.ξ.1 (mollify p.ρ ε h) univ z.1 z.2
    rw [weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify p.ρ ε h) (pcwJoined_univ z.1 z.2)]
    apply ENNReal.ofReal_le_ofReal
    exact acrossDist_le_lfppDistOn (continuous_mollify p.ρ ε h) hr'V
      (i03_frontier_subset_lsph _ _ hz.1).1 (hr'W z.2 hz.2) (pcwJoined_univ z.1 z.2)
  -- antitone negative power
  have hinv' : (ENNReal.ofReal (a p ε)⁻¹ * X)⁻¹ = ENNReal.ofReal (a p ε) / X := by
    rw [ENNReal.mul_inv (Or.inl (by simp [ha])) (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_inv_of_pos ha, inv_inv, div_eq_mul_inv]
  calc boundaryVal p ε V W h ^ (-q) = (boundaryVal p ε V W h ^ q)⁻¹ := ENNReal.rpow_neg _ _
    _ ≤ ((ENNReal.ofReal (a p ε)⁻¹ * X) ^ q)⁻¹ :=
        ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hYB hq.le)
    _ = (ENNReal.ofReal (a p ε) / X) ^ q := by
        rw [← ENNReal.inv_rpow, hinv']

/-- **`I3 = S11InternalPointMomentLFPP` ((12.1) = Theorem 11.1(3)) from `UniformEstimates`.** -/
theorem s10x_internalPointMoment (p : Parameters) (hU : UniformEstimates p) :
    S11InternalPointMomentLFPP p := by
  obtain ⟨-, -, q, β, hq, hβ, -, hloc⟩ := hU
  intro U H hUo hUc hH hHU
  obtain ⟨C, r, hC, hr, hbd⟩ := hloc ⟨U, hUo⟩ hUc H hH hHU
  refine ⟨q, β, C, r, 1, hq, hβ, hC.le, hr, one_pos, fun x hx y hy _ hxy ε _ hε1 => ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  exact hbd ε hε1 x hx y hy hxy

/-- **XFER-1's Theorem 11.1 components from PR-SV-10-B2's bundle.** -/
theorem s10x_theorem_11_1_S11 (p : Parameters) (hQ : 0 < Q p) (hloc : S10B2LocalInputs p) :
    S11NormalizerRatioLFPP p ∧ S11InverseCrossingLFPP p ∧ S11InternalPointMomentLFPP p := by
  have hU := s10x_uniformEstimates p hQ hloc
  exact ⟨s10x_normalizerRatio p hU, s10x_inverseCrossing p hU, s10x_internalPointMoment p hU⟩

/-- **XFER-1's bundle `XferS11Inputs p`** with its Theorem 11.1 components (`I1`, `I2c`, `I3`)
proved from PR-SV-10-B2's bundle `S10B2LocalInputs p`. Proposition 11.2 (`I2`) and Proposition
8.2 / Theorem 11.1(4) (`I8`) in S11's pinned, every-sample forms are carried. -/
theorem s10x_xferS11Inputs (p : Parameters) (hQ : 0 < Q p) (hloc : S10B2LocalInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11Inputs p := by
  obtain ⟨h1, h2, h3⟩ := s10x_theorem_11_1_S11 p hQ hloc
  exact ⟨hQ, h1, h2, h3, hI2, hI8⟩

end PositiveQMetric

#print axioms PositiveQMetric.s10x_uniformEstimates_of_pinned
#print axioms PositiveQMetric.s10x_uniformEstimates
#print axioms PositiveQMetric.s10x_eventually_le_one
#print axioms PositiveQMetric.s10x_normalizerRatio
#print axioms PositiveQMetric.s10x_nested_radius
#print axioms PositiveQMetric.s10x_inverseCrossing
#print axioms PositiveQMetric.s10x_internalPointMoment
#print axioms PositiveQMetric.s10x_theorem_11_1_S11
#print axioms PositiveQMetric.s10x_xferS11Inputs
