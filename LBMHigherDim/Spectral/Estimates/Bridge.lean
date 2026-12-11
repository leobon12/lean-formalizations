import LBMHigherDim.PCAF.Unconditional
import LBMHigherDim.PCAF.Reversal
import LBMHigherDim.Brownian.Bridge
import LBMHigherDim.Brownian.BridgeDensity
import LBMHigherDim.Prototype.Spectral

/-!
# Block SPEC, part 2: bridges and the clock at the midpoint (blueprint L3, Lemmas L3.10, 5.20 Step 1)

* `SpecEst.lintegral_bridge_eq_of_pathSigma`: (Br1) for functions: for `s < t` and `𝓕⁰_s`-measurable `G ≥ 0`,
  `E_{x,y,t}[G] = E_x[G p_{t−s}(B_s,y)/p_t(x,y)]`; `SpecEst.lintegral_bridge_half_le`: for `x = y`, `s = t/2`,
  `E_{x,x,t}[G] ≤ 2^{d/2} E_x[G]`.
* **The midpoint sandwich, for every path** (`SpecEst.pcafClock_le_add_rev`, `SpecEst.pcafClock_rev_le`): with
  `ω̂^t(s) = ω((t−s)₊)`, `F_t(ω) ≤ F_{t−s}(ω) + F_s(ω̂^t)` and `F_s(ω̂^t) ≤ F_t(ω)` for `s ≤ t` (limsup clock, any
  locally finite `ν`). Together with `F_{t−s}(ω) ≤ F_t(ω)` this replaces Proposition L3.7 (D4) in Lemmas L3.10, 5.20 and
  L3.11: no bridge-a.s. convergence of the approximations is needed (DEVIATION, same statements).
* **Lemma L3.10** (`tendsto_bridge_pcafClock_le_one`, `specMoment_zero_eq_top`): for `ν ∈ 𝒦_pb` (strict increase is not
  needed), `P_{x,x,t}(F_t ≤ 1) → 1` as `t ↓ 0`, and `m_{ν,0}(x) = ∞` for every `x`, every `d ≥ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

namespace SpecEst

/-- Subadditivity of `limsup` for `[0,∞]`-valued sequences. -/
theorem limsup_add_le_nat (u v : ℕ → ℝ≥0∞) : limsup (u + v) atTop ≤ limsup u atTop + limsup v atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat]
  rw [ENNReal.iInf_add_iInf fun i j => ⟨max i j, add_le_add (biSup_mono fun k hk => (le_max_left i j).trans hk)
    (biSup_mono fun k hk => (le_max_right i j).trans hk)⟩]
  refine iInf_mono fun n => iSup₂_le fun k hk => ?_
  exact add_le_add (le_iSup₂ (f := fun i (_ : i ≥ n) => u i) k hk) (le_iSup₂ (f := fun i (_ : i ≥ n) => v i) k hk)

theorem nnreal_sub_half (t : ℝ≥0) : t - t / 2 = t / 2 :=
  tsub_eq_of_eq_add (add_halves t).symm

theorem revPath_eq (T : ℝ≥0) (ω : BrownianPath d) : PCAF.revPath T ω = revPath T ω := rfl

variable {ν : Measure (Euc d)}

/-- `F_t(ω) ≤ F_{t−s}(ω) + F_s(ω̂^t)` for every path and `s ≤ t`. -/
theorem pcafClock_le_add_rev [IsLocallyFiniteMeasure ν] (ω : BrownianPath d) {s t : ℝ≥0} (hst : s ≤ t) :
    pcafClock ν ω t ≤ pcafClock ν ω (t - s) + pcafClock ν (revPath t ω) s := by
  unfold pcafClock
  refine le_trans (le_of_eq ?_) (limsup_add_le_nat _ _)
  congr 1
  funext k
  have hk : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have h := PCAF.clockApprox_revPath (ν := ν) hk ω hst
  have h1 := GMCTilings.clockApprox_nonneg ν hk ω (t - s)
  have h2 := GMCTilings.clockApprox_nonneg ν hk (revPath t ω) s
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add h1 h2, ← revPath_eq, ← h]
  ring_nf

/-- `F_s(ω̂^t) ≤ F_t(ω)` for every path and `s ≤ t`. -/
theorem pcafClock_rev_le [IsLocallyFiniteMeasure ν] (ω : BrownianPath d) {s t : ℝ≥0} (hst : s ≤ t) :
    pcafClock ν (revPath t ω) s ≤ pcafClock ν ω t := by
  unfold pcafClock
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
  have hk : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have h := PCAF.clockApprox_revPath (ν := ν) hk ω hst
  have h1 := GMCTilings.clockApprox_nonneg ν hk ω (t - s)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← revPath_eq, ← h]
  linarith

/-- **(Br1) for functions**: for `s < t` and `𝓕⁰_s`-measurable `G ≥ 0`, `E_{x,y,t}[G] = E_x[G p_{t−s}(B_s,y)/p_t(x,y)]`. -/
theorem lintegral_bridge_eq_of_pathSigma (x y : Euc d) {s t : ℝ≥0} (hst : s < t) {G : BrownianPath d → ℝ≥0∞}
    (hG : Measurable[pathSigma d s] G) :
    ∫⁻ ω, G ω ∂(bridge x y t) = ∫⁻ ω, G ω * ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) ∂(bm x) := by
  have hm : pathSigma d s ≤ (inferInstance : MeasurableSpace (BrownianPath d)) := pathSigma_le d s
  have hev : Measurable[pathSigma d s] fun ω : BrownianPath d => ω s := measurable_eval_pathSigma le_rfl
  have hh : Measurable fun z : Euc d => ENNReal.ofReal (heat (t - s) z y / heat t x y) := by
    have := (measurable_heat_uncurry ((t : ℝ) - s)).comp (measurable_id.prodMk (measurable_const (a := y)))
    exact ENNReal.measurable_ofReal.comp (this.div_const _)
  set D : BrownianPath d → ℝ≥0∞ := fun ω => ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) with hD
  have hDm : Measurable[pathSigma d s] D := hh.comp hev
  have htrim : (bridge x y t).trim hm = ((bm x).withDensity D).trim hm := by
    refine @Measure.ext _ (pathSigma d s) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA)]
    exact bridge_eq_withDensity' x y hst hA
  calc ∫⁻ ω, G ω ∂(bridge x y t) = ∫⁻ ω, G ω ∂((bridge x y t).trim hm) := (lintegral_trim hm hG).symm
    _ = ∫⁻ ω, G ω ∂(((bm x).withDensity D).trim hm) := by rw [htrim]
    _ = ∫⁻ ω, G ω ∂((bm x).withDensity D) := lintegral_trim hm hG
    _ = ∫⁻ ω, D ω * G ω ∂(bm x) :=
        lintegral_withDensity_eq_lintegral_mul _ (hDm.mono hm le_rfl) (hG.mono hm le_rfl)
    _ = _ := by simp_rw [mul_comm (D _)]; rfl

/-- The bridge density at the midpoint is at most `2^{d/2}` when `x = y`. -/
theorem bridge_density_half_le (x z : Euc d) {t : ℝ≥0} (ht : 0 < t) :
    ENNReal.ofReal (heat ((t : ℝ) - ((t / 2 : ℝ≥0) : ℝ)) z x / heat t x x) ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hhalf : (t : ℝ) - ((t / 2 : ℝ≥0) : ℝ) = (t : ℝ) / 2 := by
    rw [NNReal.coe_div]; push_cast; ring
  have hxx : heat (t : ℝ) x x = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    unfold heat Copy.heatK; simp
  have hpos : 0 < (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by positivity
  rw [hhalf, hxx, div_le_iff₀ hpos]
  refine (heat_le (by positivity) z x).trans (le_of_eq ?_)
  have e1 : (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.pi * t) ^ (-(d : ℝ) / 2) := by
    rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
  have e2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [e1, show 2 * Real.pi * ((t : ℝ) / 2) = Real.pi * t by ring, ← mul_assoc, e2, one_mul]

/-- `E_{x,x,t}[G] ≤ 2^{d/2} E_x[G]` for `𝓕⁰_{t/2}`-measurable `G ≥ 0` ((Br1) at `r = t/2`). -/
theorem lintegral_bridge_half_le (x : Euc d) {t : ℝ≥0} (ht : 0 < t) {G : BrownianPath d → ℝ≥0∞}
    (hG : Measurable[pathSigma d (t / 2)] G) :
    ∫⁻ ω, G ω ∂(bridge x x t) ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ∫⁻ ω, G ω ∂(bm x) := by
  rw [lintegral_bridge_eq_of_pathSigma x x (half_lt_self ht) hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [mul_comm (ENNReal.ofReal _)]
  refine mul_le_mul' le_rfl ?_
  exact bridge_density_half_le x (ω (t / 2)) ht

/-- `P_{x,x,t}(A) ≤ 2^{d/2} P_x(A)` for `A ∈ 𝓕⁰_{t/2}` ((Br1) at `r = t/2`). -/
theorem bridge_half_le (x : Euc d) {t : ℝ≥0} (ht : 0 < t) {A : Set (BrownianPath d)}
    (hA : MeasurableSet[pathSigma d (t / 2)] A) :
    bridge x x t A ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * bm x A := by
  rw [bridge_eq_withDensity' x x (half_lt_self ht) hA, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun ω _ => ?_
  exact bridge_density_half_le x (ω (t / 2)) ht

/-- `∫_{(0,t₀)} t^r dt = ∞` for `r ≤ −1`. -/
theorem lintegral_Ioo_rpow_eq_top {r : ℝ} (hr : r ≤ -1) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∫⁻ t in Ioo (0 : ℝ) t₀, ENNReal.ofReal (t ^ r) = ⊤ := by
  by_contra h
  have hint := (lintegral_ofReal_ne_top_iff_integrable (measurable_id.pow_const r).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => Real.rpow_nonneg ht.1.le r)).mp h
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff ht₀).mp hint
  linarith

end SpecEst

open SpecEst

variable {ν : Measure (Euc d)}

/-- `P_x(F_s > 1/2) → 0` as `s → 0` (continuity of the clock at `0` from every start). -/
theorem tendsto_bm_pcafClock_gt (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) {c : ℝ≥0∞} (hc : c ≠ 0) :
    Tendsto (fun s : ℝ≥0 => bm x {ω | c < pcafClock ν ω s}) (𝓝 0) (𝓝 0) := by
  have := hν.1
  obtain ⟨Λ, hΛm, hΛ, -, hΛp⟩ := (kato_isStrictPCAF hd hν).1.defining
  have hmeas : ∀ s, MeasurableSet {ω : BrownianPath d | c < pcafClock ν ω s} := fun s =>
    measurableSet_lt measurable_const (PCAF.measurable_pcafClock s)
  have hae : ∀ᵐ ω ∂(bm x), ω ∈ Λ := by
    rw [ae_iff]; simpa only [Classical.not_not, ← compl_ofPred, ofPred_mem_eq] using hΛ x
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := bm x) (l := 𝓝 (0 : ℝ≥0))
    (F := fun s => {ω : BrownianPath d | c < pcafClock ν ω s}.indicator 1) (f := 0) 1
    (Eventually.of_forall fun s => measurable_one.indicator (hmeas s))
    (Eventually.of_forall fun s => Eventually.of_forall fun ω => by
      unfold indicator; split_ifs <;> simp) (by simp) ?_
  · simpa [lintegral_indicator (hmeas _)] using h
  · filter_upwards [hae] with ω hω
    obtain ⟨h0, -, hcont, -, -⟩ := hΛp ω hω
    have ht : Tendsto (pcafClock ν ω) (𝓝 0) (𝓝 0) := h0 ▸ hcont.tendsto 0
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), pcafClock ν ω s < c := ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hc))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with s hs
    simp [indicator_of_notMem (show ω ∉ {ω : BrownianPath d | c < pcafClock ν ω s} from not_lt.mpr hs.le)]

/-- **Lemma L3.10, first part** (blueprint L3): for `ν ∈ 𝒦_pb`, `P_{x,x,t}(F_t > 1) → 0` as `t ↓ 0`. -/
theorem tendsto_bridge_pcafClock_gt_one (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) :
    Tendsto (fun t : ℝ≥0 => bridge x x t {ω | 1 < pcafClock ν ω t}) (𝓝[>] 0) (𝓝 0) := by
  have := hν.1
  set K : ℝ≥0∞ := 2 * ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) with hK
  have hhalf : Tendsto (fun t : ℝ≥0 => t / 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ≥0 => t / 2) (𝓝 0) (𝓝 (0 / 2)) := (continuous_id.div_const 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun t : ℝ≥0 => K * bm x {ω | 2⁻¹ < pcafClock ν ω (t / 2)}) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul ((tendsto_bm_pcafClock_gt hd hν x (c := 2⁻¹) (by norm_num)).comp hhalf)
      (Or.inr (by simp [hK, ENNReal.mul_eq_top]) : (0 : ℝ≥0∞) ≠ 0 ∨ K ≠ ⊤)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hmeasH : MeasurableSet[pathSigma d (t / 2)] {ω : BrownianPath d | 2⁻¹ < pcafClock ν ω (t / 2)} :=
    measurableSet_lt measurable_const (PCAF.measurable_pcafClock_pathSigma (t / 2))
  have hsub : {ω : BrownianPath d | 1 < pcafClock ν ω t} ⊆ {ω | 2⁻¹ < pcafClock ν ω (t / 2)} ∪
      revPath t ⁻¹' {ω | 2⁻¹ < pcafClock ν ω (t / 2)} := by
    intro ω hω
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, mem_preimage, not_or, not_lt] at hn
    have h1 := pcafClock_le_add_rev (ν := ν) ω (NNReal.half_le_self t)
    rw [nnreal_sub_half] at h1
    have : pcafClock ν ω t ≤ 1 := h1.trans ((add_le_add hn.1 hn.2).trans (by rw [ENNReal.inv_two_add_inv_two]))
    exact absurd hω (not_lt.mpr this)
  have hrev : bridge x x t (revPath t ⁻¹' {ω | 2⁻¹ < pcafClock ν ω (t / 2)}) =
      bridge x x t {ω | 2⁻¹ < pcafClock ν ω (t / 2)} := by
    rw [← Measure.map_apply (measurable_revPath t) (pathSigma_le d _ _ hmeasH), bridge_map_revPath x x ht]
  have hB : bridge x x t {ω | 2⁻¹ < pcafClock ν ω (t / 2)} ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * bm x {ω | 2⁻¹ < pcafClock ν ω (t / 2)} := bridge_half_le x ht hmeasH
  calc bridge x x t {ω | 1 < pcafClock ν ω t}
      ≤ bridge x x t {ω | 2⁻¹ < pcafClock ν ω (t / 2)} +
          bridge x x t (revPath t ⁻¹' {ω | 2⁻¹ < pcafClock ν ω (t / 2)}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ K * bm x {ω | 2⁻¹ < pcafClock ν ω (t / 2)} := by
        rw [hrev, ← two_mul, hK, mul_assoc]
        exact mul_le_mul' le_rfl hB

/-- **Lemma L3.10** (blueprint L3): for `ν ∈ 𝒦_pb`, `P_{x,x,t}(F_t ≤ 1) → 1` as `t ↓ 0`. -/
theorem tendsto_bridge_pcafClock_le_one (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) :
    Tendsto (fun t : ℝ≥0 => bridge x x t {ω | pcafClock ν ω t ≤ 1}) (𝓝[>] 0) (𝓝 1) := by
  have := hν.1
  have h := ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_bridge_pcafClock_gt_one hd hν x)
    (Or.inl ENNReal.one_ne_top) (a := (1 : ℝ≥0∞))
  rw [tsub_zero] at h
  refine h.congr fun t => ?_
  rw [← prob_compl_eq_one_sub (measurableSet_lt measurable_const (PCAF.measurable_pcafClock t))]
  congr 1
  ext ω
  simp

/-- `p_t(x,x) = (2πt)^{−d/2}`. -/
theorem heat_self (t : ℝ) (x : Euc d) : heat t x x = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  unfold heat Copy.heatK; simp

/-- **Lemma L3.10** (blueprint L3; case (2.14) of the paper for every `x` and every `d ≥ 2`): for `ν ∈ 𝒦_pb`,
`m_{ν,0}(x) = ∞` for every `x`. -/
theorem specMoment_zero_eq_top (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) : specMoment ν 0 x x = ⊤ := by
  have := hν.1
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), bridge x x t {ω | 1 < pcafClock ν ω t} ≤ 2⁻¹ :=
    (tendsto_bridge_pcafClock_gt_one hd hν x).eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  have ht₀' : (0 : ℝ) < t₀ := by exact_mod_cast (show (0 : ℝ≥0) < t₀ from ht₀)
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1)) * 2⁻¹ with hc
  have hc0 : c ≠ 0 := by simp [hc, Real.exp_pos]
  -- the inner bridge expectation is at least `c` for `t ∈ (0, t₀)`
  have hinner : ∀ t ∈ Ioo (0 : ℝ) t₀, c ≤ ∫⁻ ω, psiChi 0 (pcafClock ν ω t.toNNReal).toReal ∂(bridge x x t.toNNReal) := by
    intro t ht
    set τ := t.toNNReal
    have hτ : τ ∈ Ioc (0 : ℝ≥0) t₀ := ⟨Real.toNNReal_pos.mpr ht.1, Real.toNNReal_le_iff_le_coe.mpr ht.2.le⟩
    have hP : bridge x x τ {ω | 1 < pcafClock ν ω τ} ≤ 2⁻¹ := hsub hτ
    have hmeas : MeasurableSet {ω : BrownianPath d | pcafClock ν ω τ ≤ 1} :=
      measurableSet_le (PCAF.measurable_pcafClock τ) measurable_const
    have hle1 : 2⁻¹ ≤ bridge x x τ {ω | pcafClock ν ω τ ≤ 1} := by
      have hc' := prob_compl_eq_one_sub (μ := bridge x x τ) (measurableSet_lt measurable_const
        (PCAF.measurable_pcafClock (ν := ν) τ) : MeasurableSet {ω : BrownianPath d | 1 < pcafClock ν ω τ})
      have heq : {ω : BrownianPath d | 1 < pcafClock ν ω τ}ᶜ = {ω | pcafClock ν ω τ ≤ 1} := by ext; simp
      rw [heq] at hc'
      rw [hc']
      calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := by rw [ENNReal.one_sub_inv_two]
        _ ≤ 1 - bridge x x τ {ω | 1 < pcafClock ν ω τ} := tsub_le_tsub_left hP 1
    calc c = ENNReal.ofReal (Real.exp (-1)) * 2⁻¹ := rfl
      _ ≤ ENNReal.ofReal (Real.exp (-1)) * bridge x x τ {ω | pcafClock ν ω τ ≤ 1} := mul_le_mul' le_rfl hle1
      _ = ∫⁻ ω, {ω | pcafClock ν ω τ ≤ 1}.indicator (fun _ => ENNReal.ofReal (Real.exp (-1))) ω ∂(bridge x x τ) := by
          rw [lintegral_indicator_const hmeas]
      _ ≤ ∫⁻ ω, psiChi 0 (pcafClock ν ω τ).toReal ∂(bridge x x τ) := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ {ω : BrownianPath d | pcafClock ν ω τ ≤ 1}
          · rw [indicator_of_mem hω]
            unfold psiChi
            rw [Real.rpow_zero, one_mul]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
            have h1 : pcafClock ν ω τ ≤ 1 := hω
            have hne : pcafClock ν ω τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
            simpa using (ENNReal.toReal_le_toReal hne ENNReal.one_ne_top).mpr h1
          · rw [indicator_of_notMem hω]; exact bot_le
  have hdiv : ∫⁻ t in Ioo (0 : ℝ) t₀, ENNReal.ofReal (t ^ (-(d : ℝ) / 2)) = ⊤ :=
    SpecEst.lintegral_Ioo_rpow_eq_top (by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith) ht₀'
  have hK : ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine eq_top_iff.mpr ?_
  calc (⊤ : ℝ≥0∞) = c * ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ∫⁻ t in Ioo (0 : ℝ) t₀, ENNReal.ofReal (t ^ (-(d : ℝ) / 2)) := by
        rw [hdiv, ENNReal.mul_top (mul_ne_zero hc0 hK)]
    _ = ∫⁻ t in Ioo (0 : ℝ) t₀, c * ENNReal.ofReal (heat t x x) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
          ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [heat_self, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow (by positivity) ht.1.le]
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) t₀, (∫⁻ ω, psiChi 0 (pcafClock ν ω t.toNNReal).toReal ∂(bridge x x t.toNNReal)) *
          ENNReal.ofReal (heat t x x) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul' (hinner t ht) le_rfl
    _ ≤ specMoment ν 0 x x := lintegral_mono_set Ioo_subset_Ioi_self

end LBMHigherDim
