import GMCTilings.Rerooting.Good

/-!
# The clock on `(field, two-sided path)`, and the mass transport (block F)

On `E = DistRd d × C(ℝ, ℝ^d)`: `clkE α x s`, `invE α x U` (jointly Borel), `piR α x = (x.1, X)`, and the Borel set `goodE α` of pairs with a good clock. On `goodE`, the rerooting at the Brownian time `s` is, in the
image `(field, LBM path)`, the rerooting at the LBM time `F(s)`: `piR_rerootX`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The clock of `(g, w)`. -/
noncomputable def clkE (α : ℝ) (x : DistRd d × PathR d) (s : ℝ) : ℝ := clkR (gmc α x.1) x.2 s

/-- Its inverse. -/
noncomputable def invE (α : ℝ) (x : DistRd d × PathR d) (U : ℝ) : ℝ := invR (gmc α x.1) x.2 U

/-- `(g, w) ↦ (g, X)`. -/
noncomputable def piR (α : ℝ) (x : DistRd d × PathR d) : DistRd d × PathR d := piX α (x.1, (posR x.2, negR x.2))

section Measurability

variable (α : ℝ)

theorem measurable_mollDens_gmc {ε : ℝ} (hε : 0 < ε) : Measurable fun p : Euc d × DistRd d => mollDens (gmc α p.2) ε p.1 := by
  have h : Measurable (Function.uncurry fun (x : Euc d) (g : DistRd d) => mollDens (gmc α g) ε x) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun g => ?_) fun x => ?_
    · have := isLocallyFiniteMeasure_gmc α g
      exact continuous_mollDens _ hε
    · have hm : Measurable fun ν : Measure (Euc d) => ∫⁻ y, ENNReal.ofReal (mollTest ε x y) ∂ν :=
        Measure.measurable_lintegral (mollTest ε x).continuous.measurable.ennreal_ofReal
      have he : (fun g : DistRd d => mollDens (gmc α g) ε x) = fun g => (∫⁻ y, ENNReal.ofReal (mollTest ε x y) ∂(gmc α g)).toReal := by
        funext g
        unfold mollDens
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => mollTest_nonneg hε x y) (mollTest ε x).continuous.aestronglyMeasurable
      rw [he]
      exact (hm.comp (measurable_gmc α)).ennreal_toReal
  exact h

/-- The interval integral of a jointly measurable function is measurable in the parameter. -/
theorem measurable_intervalIntegral_param {Y : Type*} [MeasurableSpace Y] {h : Y × ℝ → ℝ} (hh : Measurable h) (s : ℝ) :
    Measurable fun y => ∫ u in (0 : ℝ)..s, h (y, u) := by
  have h1 : ∀ S : Set ℝ, Measurable fun y => ∫ u in S, h (y, u) := fun S =>
    (hh.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict S)).measurable
  simp only [intervalIntegral]
  exact (h1 _).sub (h1 _)

theorem measurable_approxR_gmc {ε : ℝ} (hε : 0 < ε) : Measurable fun p : ℝ × (DistRd d × PathR d) => approxR (gmc α p.2.1) ε p.2.2 p.1 := by
  have hj : Measurable fun q : (DistRd d × PathR d) × ℝ => mollDens (gmc α q.1.1) ε (q.1.2 q.2) := by
    have h1 : Measurable fun q : (DistRd d × PathR d) × ℝ => ((q.1.2 q.2, q.1.1) : Euc d × DistRd d) :=
      (measurable_evalPathTime.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk (measurable_fst.comp measurable_fst)
    exact Measurable.comp (g := fun p : Euc d × DistRd d => mollDens (gmc α p.2) ε p.1)
      (f := fun q : (DistRd d × PathR d) × ℝ => ((q.1.2 q.2, q.1.1) : Euc d × DistRd d)) (measurable_mollDens_gmc α hε) h1
  have h : Measurable (Function.uncurry fun (s : ℝ) (x : DistRd d × PathR d) => approxR (gmc α x.1) ε x.2 s) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun x => ?_) fun s => ?_
    · have := isLocallyFiniteMeasure_gmc α x.1
      exact continuous_approxR hε x.2
    · exact measurable_intervalIntegral_param (h := fun q : (DistRd d × PathR d) × ℝ => mollDens (gmc α q.1.1) ε (q.1.2 q.2)) hj s
  exact h

theorem measurable_clkE : Measurable fun p : (DistRd d × PathR d) × ℝ => clkE α p.1 p.2 := by
  refine Measurable.limsup fun k => ?_
  exact Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => approxR (gmc α p.2.1) (dya k) p.2.2 p.1)
    (f := fun p : (DistRd d × PathR d) × ℝ => (p.2, p.1)) (measurable_approxR_gmc α (dya_pos k)) (measurable_snd.prodMk measurable_fst)

theorem measurable_clkE_left (s : ℝ) : Measurable fun x : DistRd d × PathR d => clkE α x s :=
  Measurable.comp (g := fun p : (DistRd d × PathR d) × ℝ => clkE α p.1 p.2) (f := fun x : DistRd d × PathR d => (x, s))
    (measurable_clkE α) (measurable_id.prodMk measurable_const)

theorem measurable_invE : Measurable fun p : (DistRd d × PathR d) × ℝ => invE α p.1 p.2 := by
  refine (Measurable.iSup fun q : ℚ => ?_).ereal_toReal
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le ((measurable_clkE_left α (q : ℝ)).comp measurable_fst) measurable_snd

theorem measurable_posR : Measurable (posR (d := d)) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => measurable_evalR _

theorem measurable_negR : Measurable (negR (d := d)) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => measurable_evalR _

theorem measurable_piR (hL : MeasurableLBMInput) : Measurable (piR (d := d) α) := by
  have h1 : Measurable fun x : DistRd d × PathR d => ((x.1, (posR x.2, negR x.2)) : DistRd d × (BrownianPath d × BrownianPath d)) :=
    measurable_fst.prodMk ((measurable_posR.comp measurable_snd).prodMk (measurable_negR.comp measurable_snd))
  exact Measurable.comp (g := piX α) (f := fun x : DistRd d × PathR d => ((x.1, (posR x.2, negR x.2)) : DistRd d × (BrownianPath d × BrownianPath d)))
    (measurable_piX hL (measurable_gmc α)) h1

theorem measurable_rerootX_uncurry : Measurable fun p : (DistRd d × PathR d) × ℝ => rerootX p.2 p.1 := by
  refine Measurable.prodMk ?_ (measurable_toPathR fun t => ?_)
  · have h : Measurable fun p : (DistRd d × PathR d) × ℝ => ((p.1.2 p.2, p.1.1) : Euc d × DistRd d) :=
      (measurable_evalPathTime.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk (measurable_fst.comp measurable_fst)
    exact Measurable.comp (g := fun p : Euc d × DistRd d => affineComp 1 p.1 p.2)
      (f := fun p : (DistRd d × PathR d) × ℝ => ((p.1.2 p.2, p.1.1) : Euc d × DistRd d)) measurable_affineComp_one h
  · have h1 : Measurable fun p : (DistRd d × PathR d) × ℝ => p.1.2 (p.2 + t) :=
      measurable_evalPathTime.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.add_const t))
    have h2 : Measurable fun p : (DistRd d × PathR d) × ℝ => p.1.2 p.2 :=
      measurable_evalPathTime.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact h1.sub h2

end Measurability

/-- `T_V T_U = T_{U+V}`, exactly. -/
theorem rerootX_rerootX (U V : ℝ) (x : DistRd d × PathR d) : rerootX V (rerootX U x) = rerootX (U + V) x := by
  refine Prod.ext ?_ ?_
  · show affineComp 1 (x.2 (U + V) - x.2 U) (affineComp 1 (x.2 U) x.1) = affineComp 1 (x.2 (U + V)) x.1
    rw [affineComp_affineComp]
    simp
  · ext s i
    simp [rerootX, add_assoc]

/-- (D1) at `r = 1`: the GMC of the translated field. -/
theorem gmc_affineComp_one {α : ℝ} {g : DistRd d} (hg : ∃ μ, IsGMCLimit α g μ) (z : Euc d) :
    IsGMCLimit α (affineComp 1 z g) (transR z (gmc α g)) := by
  have h := isGMCLimit_coneMove (β := α) (Q := 0) z one_pos 0 g hg
  have e1 : GMCTilings.coneMove 0 z 1 0 g = affineComp 1 z g := by
    simp [GMCTilings.coneMove, addConst_zero]
  have e2 : (fun x : Euc d => (1 : ℝ)⁻¹ • (x - z)) = fun x => x - z := by
    funext x
    simp
  rw [e1, e2] at h
  simpa [transR] using h

/-- The good pairs. -/
def goodE (α : ℝ) : Set (DistRd d × PathR d) :=
  {x | (∃ μ, IsGMCLimit α x.1 μ) ∧ x.2 0 = 0 ∧ GoodQ (gmc α x.1) x.2}

section Good

variable {α : ℝ} {x : DistRd d × PathR d}

theorem goodE.isGoodClock (hx : x ∈ goodE α) : IsGoodClock (gmc α x.1) x.2 :=
  have := isLocallyFiniteMeasure_gmc α x.1
  hx.2.2.isGoodClock

theorem clkE_invE (hx : x ∈ goodE α) (U : ℝ) : clkE α x (invE α x U) = U :=
  have := isLocallyFiniteMeasure_gmc α x.1
  ((goodE.isGoodClock hx).invR_spec U).1

/-- The GMC of the rerooted pair. -/
theorem gmc_rerootX (hx : x ∈ goodE α) (s : ℝ) : gmc α (rerootX s x).1 = transR (x.2 s) (gmc α x.1) :=
  gmc_eq_of_isGMCLimit (gmc_affineComp_one hx.1 _)

theorem clkE_rerootX (hx : x ∈ goodE α) (s u : ℝ) : clkE α (rerootX s x) u = clkE α x (s + u) - clkE α x s := by
  have := isLocallyFiniteMeasure_gmc α x.1
  simp only [clkE]
  rw [gmc_rerootX hx]
  exact (goodE.isGoodClock hx).clkR_shift s u

theorem clkE_rerootX_neg (hx : x ∈ goodE α) (s : ℝ) : clkE α (rerootX s x) (-s) = -clkE α x s := by
  have := isLocallyFiniteMeasure_gmc α x.1
  rw [clkE_rerootX hx, add_neg_cancel]
  have : clkE α x 0 = 0 := (goodE.isGoodClock hx).clkR_zero
  rw [this, zero_sub]

/-- The LBM path of a good pair. -/
theorem piR_eq (hx : IsGoodClock (gmc α x.1) x.2) [IsLocallyFiniteMeasure (gmc α x.1)] :
    piR α x = (x.1, ⟨fun t => x.2 (invR (gmc α x.1) x.2 t), x.2.continuous.comp hx.continuous_invR⟩) := by
  have hX : twoSidedLBM (gmc α x.1) (posR x.2) (negR x.2) = fun t => x.2 (invR (gmc α x.1) x.2 t) := funext hx.twoSided_eq
  have hc : Continuous (twoSidedLBM (gmc α x.1) (posR x.2) (negR x.2)) := by
    rw [hX]
    exact x.2.continuous.comp hx.continuous_invR
  simp only [piR, piX]
  rw [extR_of_continuous hc]
  congr 2

/-- **The rerooting at the Brownian time `s` is the rerooting at the LBM time `F(s)`.** -/
theorem piR_rerootX (hx : x ∈ goodE α) (s : ℝ) : piR α (rerootX s x) = rerootX (clkE α x s) (piR α x) := by
  have hlf := isLocallyFiniteMeasure_gmc α x.1
  have hg := goodE.isGoodClock hx
  have hgs := hg.shift s
  have hgm : gmc α (rerootX s x).1 = transR (x.2 s) (gmc α x.1) := gmc_rerootX hx s
  have hg' : IsGoodClock (gmc α (rerootX s x).1) (rerootX s x).2 := by
    rw [hgm]
    exact hgs
  have hlf' := isLocallyFiniteMeasure_gmc α (rerootX s x).1
  rw [piR_eq hg', piR_eq hg]
  have hval : x.2 (invR (gmc α x.1) x.2 (clkR (gmc α x.1) x.2 s)) = x.2 s := by
    rw [(hg.invR_spec 0).2]
  refine Prod.ext ?_ ?_
  · show affineComp 1 (x.2 s) x.1 = affineComp 1 (x.2 (invR (gmc α x.1) x.2 (clkR (gmc α x.1) x.2 s))) x.1
    rw [hval]
  · ext1 t
    show shiftR s x.2 (invR (gmc α (rerootX s x).1) (rerootX s x).2 t) =
      x.2 (invR (gmc α x.1) x.2 (clkR (gmc α x.1) x.2 s + t)) - x.2 (invR (gmc α x.1) x.2 (clkR (gmc α x.1) x.2 s))
    rw [hval]
    have e : invR (gmc α (rerootX s x).1) (rerootX s x).2 t = invR (gmc α x.1) x.2 (clkR (gmc α x.1) x.2 s + t) - s := by
      rw [hgm]
      exact hg.invR_shift s t
    rw [e, shiftR_apply]
    congr 2
    ring

end Good

theorem measurableSet_goodE (α : ℝ) : MeasurableSet (goodE (d := d) α) := by
  have hE : MeasurableSet {x : DistRd d × PathR d | ∃ μ, IsGMCLimit α x.1 μ} := measurable_fst (measurableSet_gmcExists α)
  have h0 : MeasurableSet {x : DistRd d × PathR d | x.2 0 = 0} :=
    measurableSet_eq_fun ((measurable_evalR 0).comp measurable_snd) measurable_const
  have hclk : ∀ q : ℝ, Measurable fun x : DistRd d × PathR d => clkR (gmc α x.1) x.2 q := fun q => measurable_clkE_left α q
  have happ : ∀ (q : ℝ) (k : ℕ), Measurable fun x : DistRd d × PathR d => approxR (gmc α x.1) (dya k) x.2 q := fun q k =>
    Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => approxR (gmc α p.2.1) (dya k) p.2.2 p.1)
      (f := fun x : DistRd d × PathR d => (q, x)) (measurable_approxR_gmc α (dya_pos k)) (measurable_const.prodMk measurable_id)
  have h1 : MeasurableSet (⋂ q : ℚ, {x : DistRd d × PathR d | ∃ L, Tendsto (fun k => approxR (gmc α x.1) (dya k) x.2 q) atTop (𝓝 L)}) :=
    MeasurableSet.iInter fun q => measurableSet_exists_tendsto fun k => happ q k
  have h2 : MeasurableSet (⋂ (q : ℚ) (q' : ℚ), {x : DistRd d × PathR d | q < q' → clkR (gmc α x.1) x.2 q < clkR (gmc α x.1) x.2 q'}) := by
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
    by_cases hq : q < q'
    · simpa [hq] using measurableSet_lt (hclk q) (hclk q')
    · simp [hq]
  have h3 : MeasurableSet (⋂ (m : ℕ) (n : ℕ), ⋃ l : ℕ, ⋂ (q : ℚ) (q' : ℚ), {x : DistRd d × PathR d | |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m →
      |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) → |clkR (gmc α x.1) x.2 q - clkR (gmc α x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)}) := by
    refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun l => MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
    by_cases hc : |(q : ℝ)| ≤ m ∧ |(q' : ℝ)| ≤ m ∧ |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1)
    · have : {x : DistRd d × PathR d | |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m → |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) →
          |clkR (gmc α x.1) x.2 q - clkR (gmc α x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)} =
          {x : DistRd d × PathR d | |clkR (gmc α x.1) x.2 q - clkR (gmc α x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)} := by
        ext x
        simp only [mem_ofPred_eq]
        exact ⟨fun h => h hc.1 hc.2.1 hc.2.2, fun h _ _ _ => h⟩
      rw [this]
      exact measurableSet_le ((hclk q).sub (hclk q')).abs measurable_const
    · have : {x : DistRd d × PathR d | |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m → |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) →
          |clkR (gmc α x.1) x.2 q - clkR (gmc α x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)} = univ := by
        ext x
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact fun a b c => absurd ⟨a, b, c⟩ hc
      rw [this]
      exact MeasurableSet.univ
  have h4 : MeasurableSet (⋂ n : ℕ, ⋃ q : ℚ, {x : DistRd d × PathR d | (n : ℝ) < clkR (gmc α x.1) x.2 q}) :=
    MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (hclk q)
  have h5 : MeasurableSet (⋂ n : ℕ, ⋃ q : ℚ, {x : DistRd d × PathR d | clkR (gmc α x.1) x.2 q < -(n : ℝ)}) :=
    MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_lt (hclk q) measurable_const
  have heq : goodE (d := d) α = {x | ∃ μ, IsGMCLimit α x.1 μ} ∩ ({x | x.2 0 = 0} ∩ ((⋂ q : ℚ, {x : DistRd d × PathR d | ∃ L, Tendsto (fun k => approxR (gmc α x.1) (dya k) x.2 q) atTop (𝓝 L)}) ∩
      ((⋂ (q : ℚ) (q' : ℚ), {x : DistRd d × PathR d | q < q' → clkR (gmc α x.1) x.2 q < clkR (gmc α x.1) x.2 q'}) ∩
      ((⋂ (m : ℕ) (n : ℕ), ⋃ l : ℕ, ⋂ (q : ℚ) (q' : ℚ), {x : DistRd d × PathR d | |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m →
        |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) → |clkR (gmc α x.1) x.2 q - clkR (gmc α x.1) x.2 q'| ≤ 1 / ((n : ℝ) + 1)}) ∩
      ((⋂ n : ℕ, ⋃ q : ℚ, {x : DistRd d × PathR d | (n : ℝ) < clkR (gmc α x.1) x.2 q}) ∩
        (⋂ n : ℕ, ⋃ q : ℚ, {x : DistRd d × PathR d | clkR (gmc α x.1) x.2 q < -(n : ℝ)})))))) := by
    ext x
    simp only [goodE, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨a, b, g⟩
      exact ⟨a, b, g.limit, fun q q' hq => g.strict q q' (by exact_mod_cast hq), g.unif, g.top, g.bot⟩
    · rintro ⟨a, b, g1, g2, g3, g4, g5⟩
      exact ⟨a, b, ⟨g1, fun q q' hq => g2 q q' (by exact_mod_cast hq), g3, g4, g5⟩⟩
  rw [heq]
  exact hE.inter (h0.inter (h1.inter (h2.inter (h3.inter (h4.inter h5)))))

/-- **The Campbell formula at the level of the rooted measure.** The law of `𝕄(dg, dw) dF_{g,w}(s)`, for a translation invariant `𝔏`. -/
def RootedCampbellInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ → ∃ 𝔏 : Measure (DistRd d), SFinite 𝔏 ∧ (∀ z : Euc d, 𝔏.map (affineComp 1 z) = 𝔏) ∧
    ∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
      ∫⁻ x, ∫⁻ U, Ψ (x, invE (alpha d γ) x U) ∂(volume : Measure ℝ) ∂(rootedMeasure d (alpha d γ) (bmR d)) = twoPointLint (alpha d γ) 𝔏 Ψ

section Invariance

variable {α : ℝ} {𝔏 : Measure (DistRd d)} [SFinite 𝔏]

theorem sFinite_rootedMeasure (hd : 2 ≤ d) : SFinite (rootedMeasure d α (bmR d)) := by
  have := isProbabilityMeasure_lgfRadialLaw (d := d) hd
  have := isProbabilityMeasure_sphericalLaw (d := d) hd
  unfold rootedMeasure
  infer_instance

/-- The two-point measure is invariant under the swap, from the Campbell formula. -/
theorem twoPoint_map_swap [SFinite (rootedMeasure d α (bmR d))] (hd : 1 ≤ d) (h𝔏 : ∀ z : Euc d, 𝔏.map (affineComp 1 z) = 𝔏)
    (hF : ∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
      ∫⁻ x, ∫⁻ U, Ψ (x, invE α x U) ∂(volume : Measure ℝ) ∂(rootedMeasure d α (bmR d)) = twoPointLint α 𝔏 Ψ) :
    (((rootedMeasure d α (bmR d)).prod volume).map fun p : (DistRd d × PathR d) × ℝ => (p.1, invE α p.1 p.2)).map
        (fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2)) =
      ((rootedMeasure d α (bmR d)).prod volume).map fun p : (DistRd d × PathR d) × ℝ => (p.1, invE α p.1 p.2) := by
  have hΞ : Measurable fun p : (DistRd d × PathR d) × ℝ => (p.1, invE α p.1 p.2) := measurable_fst.prodMk (measurable_invE α)
  have hSw : Measurable fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2) := measurable_rerootX_uncurry.prodMk measurable_snd.neg
  refine Measure.ext fun E hE => ?_
  have hind : Measurable (E.indicator (1 : (DistRd d × PathR d) × ℝ → ℝ≥0∞)) := measurable_one.indicator hE
  have hform : ∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
      ∫⁻ p, Ψ p ∂(((rootedMeasure d α (bmR d)).prod volume).map fun p : (DistRd d × PathR d) × ℝ => (p.1, invE α p.1 p.2)) = twoPointLint α 𝔏 Ψ := by
    intro Ψ hΨ
    rw [lintegral_map hΨ hΞ, lintegral_prod (fun a : (DistRd d × PathR d) × ℝ => Ψ (a.1, invE α a.1 a.2)) (hΨ.comp hΞ).aemeasurable]
    exact hF Ψ hΨ
  rw [Measure.map_apply hSw hE, ← lintegral_indicator_one (hSw hE), ← lintegral_indicator_one hE, hform _ hind]
  have e : ((fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2)) ⁻¹' E).indicator (1 : (DistRd d × PathR d) × ℝ → ℝ≥0∞) =
      fun p => E.indicator (1 : (DistRd d × PathR d) × ℝ → ℝ≥0∞) (rerootX p.2 p.1, -p.2) := by
    funext p
    rfl
  have hm2 : Measurable fun p : (DistRd d × PathR d) × ℝ => E.indicator (1 : (DistRd d × PathR d) × ℝ → ℝ≥0∞) (rerootX p.2 p.1, -p.2) := hind.comp hSw
  rw [e, hform _ hm2]
  exact symm_twoPointLint hd α h𝔏 hind

/-- **The rerooting preserves the image of `𝕄`.** -/
theorem map_piR_rerootX [SFinite (rootedMeasure d α (bmR d))] (hd : 1 ≤ d) (hL : MeasurableLBMInput) (h𝔏 : ∀ z : Euc d, 𝔏.map (affineComp 1 z) = 𝔏)
    (hF : ∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
      ∫⁻ x, ∫⁻ U, Ψ (x, invE α x U) ∂(volume : Measure ℝ) ∂(rootedMeasure d α (bmR d)) = twoPointLint α 𝔏 Ψ)
    (hgood : ∀ᵐ x ∂rootedMeasure d α (bmR d), x ∈ goodE α) (t : ℝ) :
    ((rootedMeasure d α (bmR d)).map (piR α)).map (rerootX t) = (rootedMeasure d α (bmR d)).map (piR α) := by
  have hT : Measurable fun p : (DistRd d × PathR d) × ℝ => rerootX p.2 p.1 := measurable_rerootX_uncurry
  have hMT := transport_of_twoPoint (𝕄 := rootedMeasure d α (bmR d)) (F := clkE α) (inv := invE α) (M := fun x s => rerootX s x) (π := piR α) (R := rerootX)
    (measurable_clkE α) (measurable_invE α) hT (measurable_piR α hL) hT
    (by
      filter_upwards [hgood] with x hx
      exact ⟨clkE_invE hx, clkE_rerootX_neg hx, piR_rerootX hx⟩)
    (twoPoint_map_swap hd h𝔏 hF)
  exact map_eq_of_transport (𝕄 := (rootedMeasure d α (bmR d)).map (piR α)) (T := rerootX) hT hMT
    (fun U V => Eventually.of_forall fun x => rerootX_rerootX U V x) t

end Invariance

end Rerooting
end GMCTilings
