import CriticalCase.Chaos.Rooting

/-!
# Rooted inward path (inward BES³) and rooted topology (packet ROOT-A, plan `planning/PACKETS-CD.md`)

Source: CD l. 817–832 (§5.1, completion at the root), CD-C §5.3. Graph nodes `cd.s5.1.root-completion#inward-bes3` and
`cd.s5.1.root-completion#rooted-topology` (contracts `…@crit-1`). Report: `planning/reports/P-CD-ROOT-A.md`.

* **Headline.** The plan's `rootBand_self` (ProbeR l. 412, hypothesis `0 ≤ s`) is FALSE at `s = 0`:
  `bandKer 0 0 = 0` (Mathlib `deriv` of the kink `s ↦ G_s(0) = max s 0`), so `rootBand γ x F X 0 x = F 0 x`
  (`rootBand_self_zero`), refuted by `not_rootBand_self_zero` / `not_rootBand_self_statement`. Proved repairs (GCR in the
  report): `rootBand_self_of_pos` (`0 < s`) and `rootBand_self_of_eq` (`0 ≤ s`, `F 0 x = X 0`).
* **Inward BES³** (`inward_bes3`, `inward_bes3_band`): under `Q_L` (`IsQL L Q`), almost surely the inward deficit
  `L + γ_c t − H_t(x)` of the field rooted at `x` is `L − b_t` for all `t ≥ 0`, i.e. the inward radial law is `Q_L`
  (`L − b` a BES³ from `L`). Unconditional: it needs only CH-ROOT's definitions and P-QL's `IsQL`.
* **Rooted topology** (`rooted_topology_of`, early start under the CH-ROOT headline `CHRootStatement`): a property that holds
  a.s. at `Z^L`-a.e. point of the unrooted field holds for the field rooted at Lebesgue-a.e. `x`, `Q_L ⊗ P`-a.s.;
  ω-marginal null-set transfer `rooted_topology_fst` / `ae_prod_of_ae_fst` (unconditional).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

variable {d : ℕ}

open ConformalDimension.Chaos (bandG bandField)
open CriticalCase.Chaos (bandKer radialProj rootBand bandPathFun IsBarrierLimit)

/-! ## 1. The rooted band path at the root -/

/-- `κ(s, 0) = k(0) = 1`. -/
theorem kap_zero_right (s : ℝ) : CriticalCase.Chaos.Rooting.kap s (0 : Rd d) = 1 := by
  rw [CriticalCase.Chaos.Rooting.kap, smul_zero, ConformalDimension.Field.kk_zero]

/-- `∂_s κ(s, 0) = Dk(0) 0 = 0`. -/
theorem kapD_zero_right (s : ℝ) : CriticalCase.Chaos.Rooting.kapD s (0 : Rd d) = 0 := by
  rw [CriticalCase.Chaos.Rooting.kapD, smul_zero, ConformalDimension.Field.fderiv_kk_zero]
  rfl

/-- `G_s(0) = s` for `s ≥ 0` (`k(0) = 1`). -/
theorem bandG_zero_right {s : ℝ} (hs : 0 ≤ s) : bandG s (0 : Rd d) = s := by
  rw [CriticalCase.Chaos.Rooting.bandG_eq_integral_kap hs]
  simp only [kap_zero_right, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- `G_s(0) = max s 0` for every `s`. -/
theorem bandG_zero_right_eq_max (s : ℝ) : bandG s (0 : Rd d) = max s 0 := by
  rcases le_total s 0 with h | h
  · rw [ConformalDimension.Chaos.bandG_of_nonpos h, max_eq_right h]
  · rw [bandG_zero_right h, max_eq_left h]

/-- **The convention at the kink**: `bandKer 0 0 = 0`. The map `s ↦ G_s(0) = max s 0` is not differentiable at `0`, so
the Mathlib `deriv` defining `bandKer` is `0` there (not the one-sided value `k(0) = 1`). This is why the plan's headline
`rootBand_self` fails at `s = 0` (`not_rootBand_self_zero`). -/
theorem bandKer_zero_zero : bandKer 0 (0 : Rd d) = 0 := by
  rw [bandKer]
  refine deriv_zero_of_not_differentiableAt fun h => ?_
  have e : (fun v => bandG v (0 : Rd d)) = fun v => max v 0 := funext bandG_zero_right_eq_max
  rw [e] at h
  have habs : (abs : ℝ → ℝ) = fun v => 2 * max v 0 - v := by
    funext v
    rcases le_total v 0 with hv | hv
    · rw [max_eq_right hv, abs_of_nonpos hv]; ring
    · rw [max_eq_left hv, abs_of_nonneg hv]; ring
  apply not_differentiableAt_abs_zero
  rw [habs]
  exact (h.const_mul 2).sub differentiableAt_id

/-- At the root, the radial projection returns the path: `radialProj x x c s = c s` for `s > 0`. -/
theorem radialProj_self_of_pos (x : Rd d) (c : ℝ → ℝ) {s : ℝ} (hs : 0 < s) : radialProj x x c s = c s := by
  rw [CriticalCase.Chaos.Rooting.radialProj_of_pos x x c hs, sub_self, kap_zero_right]
  simp only [kapD_zero_right, mul_zero, intervalIntegral.integral_zero, sub_zero, one_mul]

/-- At scale `0` the radial projection at the root vanishes (`bandKer 0 0 = 0`). -/
theorem radialProj_self_zero (x : Rd d) (c : ℝ → ℝ) : radialProj x x c 0 = 0 := by
  rw [CriticalCase.Chaos.Rooting.radialProj_zero, sub_self, bandKer_zero_zero, zero_mul]

/-- **Repaired ROOT-A headline** (`s > 0`): at the root the rooted band path is `γ s + X_s`, for every `γ`. -/
theorem rootBand_self_of_pos (γ : ℝ) (x : Rd d) (F : ℝ → Rd d → ℝ) (X : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    rootBand γ x F X s x = γ * s + X s := by
  simp only [rootBand, sub_self, bandG_zero_right hs.le, radialProj_self_of_pos x _ hs]
  ring

/-- At scale `0` the rooted band path at the root is the unrooted value `F 0 x` (not `X 0`). -/
theorem rootBand_self_zero (γ : ℝ) (x : Rd d) (F : ℝ → Rd d → ℝ) (X : ℝ → ℝ) :
    rootBand γ x F X 0 x = F 0 x := by
  simp only [rootBand, sub_self, ConformalDimension.Chaos.bandG_of_nonpos le_rfl, radialProj_self_zero]
  ring

/-- **Repaired ROOT-A headline** (`s ≥ 0`, matched start `F 0 x = X 0`; in every use both are `0`). -/
theorem rootBand_self_of_eq (γ : ℝ) (x : Rd d) (F : ℝ → Rd d → ℝ) (X : ℝ → ℝ) (h0 : F 0 x = X 0) {s : ℝ}
    (hs : 0 ≤ s) : rootBand γ x F X s x = γ * s + X s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [rootBand_self_zero, h0, mul_zero, zero_add]
  · exact rootBand_self_of_pos γ x F X hs

/-- **The plan's headline is false at `s = 0`**: with `F ≡ 0`, `X ≡ 1` the left side is `0` and the right side `1`. -/
theorem not_rootBand_self_zero (x : Rd d) :
    ¬ CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x (fun _ _ => 0) (fun _ => 1) 0 x =
      Real.sqrt (2 * d) * 0 + 1 := by
  rw [rootBand_self_zero]
  norm_num

/-- The plan's headline statement `rootBand_self` (PACKETS-CD ROOT-A, ProbeR l. 412), as a proposition, is refuted. -/
theorem not_rootBand_self_statement :
    ¬ ∀ (x : Rd d) (F : ℝ → Rd d → ℝ) (X : ℝ → ℝ) {s : ℝ} (_hs : 0 ≤ s),
      CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x F X s x = Real.sqrt (2 * d) * s + X s :=
  fun h => not_rootBand_self_zero (0 : Rd d) (h 0 _ _ le_rfl)

/-! ## 2. Node `cd.s5.1.root-completion#inward-bes3`: the inward deficit under `Q_L` -/

/-- `Q_L`-paths start at `0` (inherited from the Wiener measure through `IsQL` at time `0`). -/
theorem ae_zero_of_isQL {L : ℝ} {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) : ∀ᵐ b ∂Q, b 0 = 0 := by
  set S : Set C(ℝ≥0, ℝ) := {b | b 0 ≠ 0} with hSdef
  have hS : MeasurableSet S := (ContinuousMap.measurable_eval 0) (measurableSet_singleton (0 : ℝ)).compl
  have e := hQ.2 0 (S.indicator 1) (measurable_one.indicator hS) (fun b b' h => by
    have h0 := h 0 le_rfl
    simp only [S, Set.indicator, Set.mem_ofPred_eq, h0, Pi.one_apply])
  rw [lintegral_indicator_one hS] at e
  rw [ae_iff]
  change Q S = 0
  rw [e]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw
  simp [S, hw]

/-- Pathwise inward deficit at the root: if the radial path starts at the unrooted value, the deficit
`L + γ t − (rooted field)_t(x)` equals `L − b_t` for every `t ≥ 0`. -/
theorem inwardDeficit_eq (γ L : ℝ) (x : Rd d) (F : ℝ → Rd d → ℝ) (b : C(ℝ≥0, ℝ)) (hF : F 0 x = b 0) (t : ℝ≥0) :
    L + γ * t - rootBand γ x F (fun u => b u.toNNReal) t x = L - b t := by
  have h0 : F 0 x = (fun u : ℝ => b u.toNNReal) 0 := by simp only [Real.toNNReal_zero]; exact hF
  rw [rootBand_self_of_eq γ x F (fun u => b u.toNNReal) h0 (NNReal.coe_nonneg t), Real.toNNReal_coe]
  ring

/-- **Node `cd.s5.1.root-completion#inward-bes3`** (contract `cd.s5.1.root-completion#inward-bes3@crit-1`; CD
l. 821–822), pathwise form. Let `L > 0` and `Q` be the law `Q_L` of Lemma 7.1 (`IsQL L Q`: `L − b` is a BES³ from `L`).
For every root `x` and every unrooted band path `F` with `F_0(x) = 0`, `Q`-almost surely the inward deficit
`L + γ_c t − H_t(x)` of the field rooted at `x` with radial path `b` is `L − b_t` for all `t ≥ 0`: the inward radial law at
the root is `Q_L`, i.e. the inward deficit is a BES³ started at `L`. (Holds at every root, hence at a.e. sampled root.) -/
theorem inward_bes3 {L : ℝ} {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) (x : Rd d)
    (F : ℝ → Rd d → ℝ) (hF : F 0 x = 0) :
    ∀ᵐ b ∂Q, ∀ t : ℝ≥0, L + Real.sqrt (2 * d) * t - rootBand (Real.sqrt (2 * d)) x F (fun u => b u.toNNReal) t x =
      L - b t := by
  filter_upwards [ae_zero_of_isQL hQ] with b hb t
  exact inwardDeficit_eq _ L x F b (by rw [hF, hb]) t

/-- The band field vanishes at scale `0`, so the band path of the white noise always starts at `0` at every root. -/
theorem bandPathFun_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) (x : Rd d) :
    bandPathFun P W ω 0 x = 0 :=
  ConformalDimension.Chaos.bandField_of_nonpos le_rfl x ω

/-- Inward BES³ for the rooted white-noise band field, jointly: `P ⊗ Q_L`-a.s. the inward deficit of the field rooted at
`x` is `L − b`. -/
theorem inward_bes3_band {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (W : WN d → Ω → ℝ)
    {L : ℝ} {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) (x : Rd d) :
    ∀ᵐ q ∂(P.prod Q), ∀ t : ℝ≥0,
      L + Real.sqrt (2 * d) * t -
          rootBand (Real.sqrt (2 * d)) x (bandPathFun P W q.1) (fun u => q.2 u.toNNReal) t x = L - q.2 t := by
  have := hQ.1
  have h := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae (ae_zero_of_isQL hQ)
  filter_upwards [h] with q hq t
  exact inwardDeficit_eq _ L x _ q.2 (by rw [bandPathFun_zero, hq]) t

/-! ## 3. Node `cd.s5.1.root-completion#rooted-topology`: null-set transfer -/

/-- Null-set transfer through the `ω`-marginal: a `P`-a.s. property of `ω` holds `P ⊗ Q`-a.s. -/
theorem ae_prod_of_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite ν] {p : α → Prop} (h : ∀ᵐ a ∂μ, p a) : ∀ᵐ q ∂(μ.prod ν), p q.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

/-- Null-set transfer through the path marginal: a `Q`-a.s. property of the path holds `P ⊗ Q`-a.s. -/
theorem ae_prod_of_ae_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {p : β → Prop} (h : ∀ᵐ b ∂ν, p b) : ∀ᵐ q ∂(μ.prod ν), p q.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

/-- The CH-ROOT headline `CriticalCase.Chaos.lintegral_rooting_crit` (PACKETS-CD §2.1 CH-ROOT, ProbeC), copied verbatim as a
proposition (section variables `{d} [NeZero d] {Ω} [MeasurableSpace Ω] {P} {W}` of ProbeC bound in front; `Ω, 𝒰 : Type`,
ruling CR17), plus the premise `2 ≤ d` that CH-ROOT's landed form `lintegral_rooting_crit_of` carries (Rooting.lean,
same position, after `[NeZero d]`). The extra premise only weakens this hypothesis, so both the plan's form and CH-ROOT's
form plug in. Early-start hypothesis (plan rule D-6): the orchestrator plugs in `lintegral_rooting_crit` when it lands. -/
def CHRootStatement : Prop :=
  ∀ {d : ℕ} [NeZero d], 2 ≤ d → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (_hW : IsWhiteNoise P W) {γ : ℝ} (_hγ : 0 < γ)
    (_hγd : γ ^ 2 = 2 * d) {L : ℝ} (_hL : 0 < L) {Z : Ω → Measure (Rd d)} (_hZm : Measurable Z)
    (_hZ : ∀ᵐ ω ∂P, IsBarrierLimit d γ L (bandPathFun P W ω) (Z ω)) {Q : Measure C(ℝ≥0, ℝ)}
    (_hQ : CriticalCase.Prob.IsQL L Q)
    {𝒰 : Type} [MeasurableSpace 𝒰] {U : Ω → 𝒰} (_hU : Measurable U)
    (_hUind : ProbabilityTheory.Indep (MeasurableSpace.comap U inferInstance)
      (⨆ p : ℝ × Rd d, MeasurableSpace.comap (ConformalDimension.Chaos.bandField P W p.1 p.2) inferInstance) P)
    {Φ : Rd d → (ℝ × Rd d → ℝ) → 𝒰 → ℝ≥0∞}
    (_hΦ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × 𝒰 => Φ p.1 p.2.1 p.2.2),
    ∫⁻ ω, ∫⁻ x, Φ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω) (U ω) ∂(Z ω) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ∫⁻ b, ∫⁻ ω,
        Φ x (fun p => rootBand γ x (bandPathFun P W ω) (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume

/-- The rooting identity specialised to `Φ` not depending on the mark (`𝒰 = Unit`, a constant is independent of
everything). -/
theorem rooting_noMark_of (hROOT : CHRootStatement) [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {L : ℝ} (hL : 0 < L)
    {Z : Ω → Measure (Rd d)} (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, IsBarrierLimit d (Real.sqrt (2 * d)) L (bandPathFun P W ω) (Z ω)) {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : CriticalCase.Prob.IsQL L Q) {Φ : Rd d → (ℝ × Rd d → ℝ) → ℝ≥0∞}
    (hΦ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) => Φ p.1 p.2) :
    ∫⁻ ω, ∫⁻ x, Φ x (fun p => bandField P W p.1 p.2 ω) ∂(Z ω) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ∫⁻ b, ∫⁻ ω,
        Φ x (fun p => rootBand (Real.sqrt (2 * d)) x (bandPathFun P W ω) (fun u => b u.toNNReal) p.1 p.2)
          ∂P ∂Q ∂volume := by
  have hγ : 0 < Real.sqrt (2 * d) :=
    Real.sqrt_pos.2 (mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))))
  have hγd : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hind : ProbabilityTheory.Indep (MeasurableSpace.comap (fun _ : Ω => ()) (inferInstance : MeasurableSpace Unit))
      (⨆ p : ℝ × Rd d, MeasurableSpace.comap (bandField P W p.1 p.2) inferInstance) P := by
    rw [MeasurableSpace.comap_const]
    exact ProbabilityTheory.indep_bot_left _
  exact hROOT (Φ := fun x f _ => Φ x f) hd hW hγ hγd hL hZm hZ hQ measurable_const hind
    (hΦ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- **Node `cd.s5.1.root-completion#rooted-topology`** (contract `cd.s5.1.root-completion#rooted-topology@crit-1`;
CD l. 822–825), early-start conditional form (hypothesis: the CH-ROOT headline). Under truncated critical rooting (7.5):
every property `E` of (root, field) that holds, almost surely, at `Z^L`-almost every point of the unrooted field (e.g. a
probability-one continuity property of the unrooted metric, which holds at every point) holds for the field rooted at
Lebesgue-a.e. root `x`, `Q_L ⊗ P`-almost surely. The transfer is the absolute continuity in the finite rooting identity. -/
theorem rooted_topology_of (hROOT : CHRootStatement) [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {L : ℝ} (hL : 0 < L)
    {Z : Ω → Measure (Rd d)} (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, IsBarrierLimit d (Real.sqrt (2 * d)) L (bandPathFun P W ω) (Z ω)) {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : CriticalCase.Prob.IsQL L Q) {E : Rd d → (ℝ × Rd d → ℝ) → Prop}
    (hE : MeasurableSet {p : Rd d × (ℝ × Rd d → ℝ) | E p.1 p.2})
    (hEP : ∀ᵐ ω ∂P, ∀ᵐ x ∂(Z ω), E x (fun p => bandField P W p.1 p.2 ω)) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(Q.prod P),
      E x (fun p => rootBand (Real.sqrt (2 * d)) x (bandPathFun P W q.2) (fun u => q.1 u.toNNReal) p.1 p.2) := by
  have := hQ.1
  set S : Set (Rd d × (ℝ × Rd d → ℝ)) := {p | E p.1 p.2} with hSdef
  set Φ : Rd d → (ℝ × Rd d → ℝ) → ℝ≥0∞ := fun x f => Sᶜ.indicator 1 (x, f) with hΦdef
  have hΦ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) => Φ p.1 p.2 := measurable_one.indicator hE.compl
  have hR := rooting_noMark_of hROOT hd hW hL hZm hZ hQ hΦ
  have hL0 : ∫⁻ ω, ∫⁻ x, Φ x (fun p => bandField P W p.1 p.2 ω) ∂(Z ω) ∂P = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hEP] with ω hω
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hω] with x hx
    have hmem : (x, fun p => bandField P W p.1 p.2 ω) ∉ Sᶜ := fun h => h hx
    simp only [Φ, Set.indicator_of_notMem hmem]
  rw [hL0, eq_comm, mul_eq_zero, ENNReal.ofReal_eq_zero] at hR
  have hR' := hR.resolve_left (not_le.2 hL)
  -- joint measurability through `rootE`/`bandE` (definitionally the rooted band field)
  set g : Rd d → C(ℝ≥0, ℝ) × Ω → ℝ≥0∞ := fun x q =>
    Φ x (fun p => rootBand (Real.sqrt (2 * d)) x (bandPathFun P W q.2) (fun u => q.1 u.toNNReal) p.1 p.2) with hgdef
  have hgm : Measurable fun r : Rd d × C(ℝ≥0, ℝ) × Ω => g r.1 r.2 := by
    have h1 := CriticalCase.Chaos.Rooting.measurable_rootE_bandE (Real.sqrt (2 * d)) P W
    exact hΦ.comp (measurable_fst.prodMk h1)
  have hgm2 : Measurable fun r : (Rd d × C(ℝ≥0, ℝ)) × Ω => g r.1.1 (r.1.2, r.2) :=
    hgm.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hgx : ∀ x, Measurable (g x) := fun x => hgm.comp (measurable_const.prodMk measurable_id)
  have hprod : ∀ x, ∫⁻ b, ∫⁻ ω, g x (b, ω) ∂P ∂Q = ∫⁻ q, g x q ∂(Q.prod P) := fun x =>
    (lintegral_prod _ (hgx x).aemeasurable).symm
  have hR'' : ∫⁻ x, ∫⁻ q, g x q ∂(Q.prod P) = 0 := by
    rw [← hR']
    exact lintegral_congr fun x => (hprod x).symm
  have hmx : Measurable fun x => ∫⁻ q, g x q ∂(Q.prod P) := hgm.lintegral_prod_right'
  rw [lintegral_eq_zero_iff hmx] at hR''
  filter_upwards [hR''] with x hx
  rw [Pi.zero_apply, lintegral_eq_zero_iff (hgx x)] at hx
  filter_upwards [hx] with q hq
  by_contra hne
  have hmem : (x, fun p => rootBand (Real.sqrt (2 * d)) x (bandPathFun P W q.2) (fun u => q.1 u.toNNReal) p.1 p.2) ∈
      Sᶜ := hne
  have : g x q = 1 := by simp only [g, Φ, Set.indicator_of_mem hmem, Pi.one_apply]
  rw [Pi.zero_apply] at hq
  exact one_ne_zero (this.symm.trans hq)

/-- **Rooted topology, ω-marginal form** (the plan's second deliverable): a `P`-almost-sure property of the punctured
environment `ω` holds `P ⊗ Q_L`-almost surely on the rooted sample space `Ω × C(ℝ≥0, ℝ)` of `rootMetric`. -/
theorem rooted_topology_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : CriticalCase.Prob.IsQL L Q) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂(P.prod Q), p q.1 := by
  have := hQ.1
  exact ae_prod_of_ae_fst h

end CriticalCase.CD.Rooting
