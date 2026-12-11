import LBMHigherDim.ConeLBM.Palm.Clock

/-!
# The two-point symmetry and the transport on the image (blueprint L6, Proposition L6.14 (b), Corollary L6.15)

For an exactly covariant GMC functional `𝔐` (`IsCovGMC`) and an s-finite measure `𝕄` on `𝒟'(ℝ^d) × C(ℝ, ℝ^d)`:
* `measurableSet_goodM`: the good pairs form a Borel set (Lemma L6.4 (a));
* `map_campbell_swap` (**Proposition L6.14 (b)**): if the Campbell measure `𝕄𝕄 = Υ_#(𝕄 ⊗ Leb)`, `Υ(x, U) = (x, F_x⁻¹(U))`
  (Proposition L6.14 (c)), is given by GMCTilings' two-point formula `twoPointLint α 𝔏` with a translation-invariant `𝔏`
  (Proposition L6.14 (a), Lemma L6.13 (c)), then `Θ(x, s) = (ρ_s x, −s)` preserves it (GMCTilings' `symm_twoPointLint`);
* `map_piM_transport` (**Corollary L6.15**): then `J(y, U) = (ρ_U y, −U)` preserves `Π_#𝕄 ⊗ Leb` (GMCTilings'
  `transport_of_twoPoint`, with Lemma L6.4 (d), (e)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne
open HigherDimLFPP (Rd)

variable {d : ℕ} {𝔐 : DistRd d → Measure (Euc d)}

/-- The good pairs form a Borel set (blueprint L6, Lemma L6.4 (a); GMCTilings' `measurableSet_goodE`). -/
theorem IsCovGMC.measurableSet_goodM (h𝔐 : IsCovGMC 𝔐) : MeasurableSet (goodM 𝔐) := by
  have h0 : MeasurableSet {x : DistRd d × PathR d | x.2 0 = 0} :=
    measurableSet_eq_fun ((measurable_evalR 0).comp measurable_snd) measurable_const
  have hclk : ∀ q : ℝ, Measurable fun x : DistRd d × PathR d => clkR (𝔐 x.1) x.2 q := fun q => h𝔐.measurable_clkM_left q
  have happ : ∀ (q : ℝ) (k : ℕ), Measurable fun x : DistRd d × PathR d => approxR (𝔐 x.1) (dya k) x.2 q := fun q k =>
    Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => approxR (𝔐 p.2.1) (dya k) p.2.2 p.1)
      (f := fun x : DistRd d × PathR d => (q, x)) (h𝔐.measurable_approxR (dya_pos k)) (measurable_const.prodMk measurable_id)
  have h1 : MeasurableSet (⋂ q : ℚ, {x : DistRd d × PathR d |
      ∃ L, Tendsto (fun k => approxR (𝔐 x.1) (dya k) x.2 q) atTop (𝓝 L)}) :=
    MeasurableSet.iInter fun q => measurableSet_exists_tendsto fun k => happ q k
  have h2 : MeasurableSet (⋂ (q : ℚ) (q' : ℚ), {x : DistRd d × PathR d |
      q < q' → clkR (𝔐 x.1) x.2 q < clkR (𝔐 x.1) x.2 q'}) := by
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
    by_cases hq : q < q'
    · simpa [hq] using measurableSet_lt (hclk q) (hclk q')
    · simp [hq]
  have h3 : MeasurableSet (⋂ (m : ℕ) (n : ℕ), ⋃ l : ℕ, ⋂ (q : ℚ) (q' : ℚ), {x : DistRd d × PathR d |
      |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m → |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) →
        |clkR (𝔐 x.1) x.2 q - clkR (𝔐 x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)}) := by
    refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun l =>
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
    by_cases hc : |(q : ℝ)| ≤ m ∧ |(q' : ℝ)| ≤ m ∧ |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1)
    · have : {x : DistRd d × PathR d | |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m → |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) →
          |clkR (𝔐 x.1) x.2 q - clkR (𝔐 x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)} =
          {x : DistRd d × PathR d | |clkR (𝔐 x.1) x.2 q - clkR (𝔐 x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)} := by
        ext x
        simp only [mem_ofPred_eq]
        exact ⟨fun h => h hc.1 hc.2.1 hc.2.2, fun h _ _ _ => h⟩
      rw [this]
      exact measurableSet_le ((hclk q).sub (hclk q')).abs measurable_const
    · have : {x : DistRd d × PathR d | |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m → |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) →
          |clkR (𝔐 x.1) x.2 q - clkR (𝔐 x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)} = univ := by
        ext x
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact fun a b c => absurd ⟨a, b, c⟩ hc
      rw [this]
      exact MeasurableSet.univ
  have h4 : MeasurableSet (⋂ n : ℕ, ⋃ q : ℚ, {x : DistRd d × PathR d | (n : ℝ) < clkR (𝔐 x.1) x.2 q}) :=
    MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (hclk q)
  have h5 : MeasurableSet (⋂ n : ℕ, ⋃ q : ℚ, {x : DistRd d × PathR d | clkR (𝔐 x.1) x.2 q < -(n : ℝ)}) :=
    MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_lt (hclk q) measurable_const
  have heq : goodM 𝔐 = {x | x.2 0 = 0} ∩ ((⋂ q : ℚ, {x : DistRd d × PathR d |
      ∃ L, Tendsto (fun k => approxR (𝔐 x.1) (dya k) x.2 q) atTop (𝓝 L)}) ∩
      ((⋂ (q : ℚ) (q' : ℚ), {x : DistRd d × PathR d | q < q' → clkR (𝔐 x.1) x.2 q < clkR (𝔐 x.1) x.2 q'}) ∩
      ((⋂ (m : ℕ) (n : ℕ), ⋃ l : ℕ, ⋂ (q : ℚ) (q' : ℚ), {x : DistRd d × PathR d |
        |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m → |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) →
          |clkR (𝔐 x.1) x.2 q - clkR (𝔐 x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)}) ∩
      ((⋂ n : ℕ, ⋃ q : ℚ, {x : DistRd d × PathR d | (n : ℝ) < clkR (𝔐 x.1) x.2 q}) ∩
        (⋂ n : ℕ, ⋃ q : ℚ, {x : DistRd d × PathR d | clkR (𝔐 x.1) x.2 q < -(n : ℝ)}))))) := by
    ext x
    simp only [goodM, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨b, g⟩
      exact ⟨b, g.limit, fun q q' hq => g.strict q q' (by exact_mod_cast hq), g.unif, g.top, g.bot⟩
    · rintro ⟨b, g1, g2, g3, g4, g5⟩
      exact ⟨b, ⟨g1, fun q q' hq => g2 q q' (by exact_mod_cast hq), g3, g4, g5⟩⟩
  rw [heq]
  exact h0.inter (h1.inter (h2.inter (h3.inter (h4.inter h5))))

/-- **Proposition L6.14 (b)** from (a): the Campbell measure `Υ_#(𝕄 ⊗ Leb)` is invariant under `Θ(x, s) = (ρ_s x, −s)`
(GMCTilings' `twoPoint_map_swap`, for `𝔐`). -/
theorem IsCovGMC.map_campbell_swap (h𝔐 : IsCovGMC 𝔐) (hd : 1 ≤ d) (α : ℝ) {𝕄 : Measure (DistRd d × PathR d)} [SFinite 𝕄]
    {𝔏 : Measure (DistRd d)} [SFinite 𝔏] (h𝔏 : ∀ z : Euc d, 𝔏.map (affineComp 1 z) = 𝔏)
    (hF : ∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
      ∫⁻ x, ∫⁻ U, Ψ (x, invM 𝔐 x U) ∂(volume : Measure ℝ) ∂𝕄 = twoPointLint α 𝔏 Ψ) :
    ((𝕄.prod volume).map fun p : (DistRd d × PathR d) × ℝ => (p.1, invM 𝔐 p.1 p.2)).map
        (fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2)) =
      (𝕄.prod volume).map fun p : (DistRd d × PathR d) × ℝ => (p.1, invM 𝔐 p.1 p.2) := by
  have hΞ : Measurable fun p : (DistRd d × PathR d) × ℝ => (p.1, invM 𝔐 p.1 p.2) :=
    measurable_fst.prodMk h𝔐.measurable_invM
  have hSw : Measurable fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2) :=
    measurable_rerootX_uncurry.prodMk measurable_snd.neg
  refine Measure.ext fun E hE => ?_
  have hind : Measurable (E.indicator (1 : (DistRd d × PathR d) × ℝ → ℝ≥0∞)) := measurable_one.indicator hE
  have hform : ∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
      ∫⁻ p, Ψ p ∂((𝕄.prod volume).map fun p : (DistRd d × PathR d) × ℝ => (p.1, invM 𝔐 p.1 p.2)) =
        twoPointLint α 𝔏 Ψ := by
    intro Ψ hΨ
    rw [lintegral_map hΨ hΞ, lintegral_prod (fun a : (DistRd d × PathR d) × ℝ => Ψ (a.1, invM 𝔐 a.1 a.2))
      (hΨ.comp hΞ).aemeasurable]
    exact hF Ψ hΨ
  rw [Measure.map_apply hSw hE, ← lintegral_indicator_one (hSw hE), ← lintegral_indicator_one hE, hform _ hind]
  have e : ((fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2)) ⁻¹' E).indicator
      (1 : (DistRd d × PathR d) × ℝ → ℝ≥0∞) =
      fun p => E.indicator (1 : (DistRd d × PathR d) × ℝ → ℝ≥0∞) (rerootX p.2 p.1, -p.2) := by
    funext p
    rfl
  have hm2 : Measurable fun p : (DistRd d × PathR d) × ℝ =>
      E.indicator (1 : (DistRd d × PathR d) × ℝ → ℝ≥0∞) (rerootX p.2 p.1, -p.2) := hind.comp hSw
  rw [e, hform _ hm2]
  exact symm_twoPointLint hd α h𝔏 hind

/-- **Corollary L6.15** (first sentence): `J(y, U) = (ρ_U y, −U)` preserves `Π_#𝕄 ⊗ Leb`, from the `Θ`-invariance of the
Campbell measure and the goodness of `𝕄`-a.e. pair (GMCTilings' `transport_of_twoPoint`). -/
theorem IsCovGMC.map_piM_transport (h𝔐 : IsCovGMC 𝔐) {𝕄 : Measure (DistRd d × PathR d)} [SFinite 𝕄]
    (hgood : ∀ᵐ x ∂𝕄, x ∈ goodM 𝔐)
    (hsym : ((𝕄.prod volume).map fun p : (DistRd d × PathR d) × ℝ => (p.1, invM 𝔐 p.1 p.2)).map
        (fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2)) =
      (𝕄.prod volume).map fun p : (DistRd d × PathR d) × ℝ => (p.1, invM 𝔐 p.1 p.2)) :
    ((𝕄.map (piM 𝔐)).prod volume).map (fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2)) =
      (𝕄.map (piM 𝔐)).prod volume := by
  have hT : Measurable fun p : (DistRd d × PathR d) × ℝ => rerootX p.2 p.1 := measurable_rerootX_uncurry
  exact transport_of_twoPoint (𝕄 := 𝕄) (F := clkM 𝔐) (inv := invM 𝔐) (M := fun x s => rerootX s x) (π := piM 𝔐)
    (R := rerootX) h𝔐.measurable_clkM h𝔐.measurable_invM hT h𝔐.measurable_piM hT
    (by
      filter_upwards [hgood] with x hx
      exact ⟨h𝔐.clkM_invM hx, h𝔐.clkM_rerootX_neg hx, h𝔐.piM_rerootX hx⟩)
    hsym

end LBMHigherDim
