import AlmostSureLFPP.SkelChC

/-!
# Derivations of Part C at the charge

The rigidity theorems C1 (`c1_of_ch`, `d ≥ 3`) and C2 (`c2_of_ch`, `d = 2`), and the convergence in probability C5' (`c5p_of_ch`), from the statements `StXXc` ("`q` is the charge", `IsCh d ψ q`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

theorem c1_of_ch [NeZero d] (h0 : StC0 d) (hL : StB0L d) (h9 : StC9 d) (hb : StC10bc d) (hng : StB9 d) (h8 : StB8c d) (ha : StC10ac d) : StC1 d := by
  intro hd3 hd k
  obtain ⟨K, θ, hK⟩ : ∃ (K : NoiseKernel d) (θ : Bool), k = if θ then none else some K := by
    obtain ⟨K₀⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
    rcases k with - | K
    · exact ⟨K₀, true, rfl⟩
    · exact ⟨K, false, rfl⟩
  obtain ⟨p₉, hp₉, h9⟩ := h9 hd3 K
  obtain ⟨p₈, hp₈, h8⟩ := h8 hd k
  obtain ⟨p₇, hp₇, ha⟩ := ha hd k
  refine ⟨min p₉ (min p₈ p₇), lt_min hp₉ (lt_min hp₈ hp₇), fun ψ q D s hψ hc hq hD hs hs' hDN Λ hΛ Ω _ P _ W hW o ρ v hS => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hS.top.eventually (eventually_ge_atTop (0 : ℝ)))
  refine ConvSeq.of_tail N ?_
  have hS := hS.subseq (t := fun n => n + N) fun a b h => Nat.add_lt_add_right h N
  have hv : ∀ n, 0 ≤ v (n + N) := fun n => hN _ (by omega)
  set o' := fun n => o (n + N)
  set v' := fun n => v (n + N)
  set ρ' := fun n => ρ (n + N)
  have hΛ0 : 0 < Λ := by linarith
  have hpos : ∀ n ε, 0 < W.med (o' n) ψ s ε := fun n => (h0 hd ψ s hs P W _ _ (hS.fam n).adm).1
  -- the world of a noise with the same kernel
  obtain ⟨Ω', _, P', _, S, hSj, -⟩ := exists_noise hd3 K
  have hk : W.ker = (wld S hd3 hSj θ).ker := by rw [hW, hK]; cases θ <;> rfl
  have hS' : (wld S hd3 hSj θ).Seq o' ψ (fun n => (wld S hd3 hSj θ).med (o' n) ψ s) D Λ p₉ ρ' v' := by
    refine ⟨hS.top, hS.rad, fun n => ⟨adm_congr hk (hS.fam n).adm, (h0 hd ψ s hs P' _ _ _ (adm_congr hk (hS.fam n).adm)).1, fun w hw => ?_⟩⟩
    have h1 := hb hd ψ q D hψ hc hD P P' W _ hk (o' n) _ (hS.fam n).adm w ((vk_nonneg _).trans hw.1)
    exact ((h1.2 _ _ (hpos n _) (h1.1 s)).1 Λ _ ((hS.fam n).pkg w hw)).mono hΛ0 le_rfl (min_le_left _ _)
  obtain ⟨C₉, hC₉, h9'⟩ := h9 ψ q D s hψ hc (hq.resolve_left (by omega)) hD hs hs' hDN Λ hΛ
  have hA' := h9' P' S hSj θ o' ρ' v' hS'
  have hA : W.AvgLm o' ψ (fun n => W.med (o' n) ψ s) D v' := fun B cap η ζ hB hcap hη hζ c c' hc₁ hcc hc' => by
    refine (hA' B cap η ζ hB hcap hη hζ c c' hc₁ hcc hc').congr fun n => ?_
    refine congrArg (· / v' n) (Finset.sum_congr rfl fun j hj => ?_)
    have h2 : (j : ℝ) ≤ c' * v' n := (Nat.cast_le.2 (Finset.mem_Icc.1 hj).2).trans (Nat.floor_le (mul_nonneg (by linarith) (hv n)))
    have h3 : 0 ≤ v' n - j := by have := hv n; change 0 ≤ v' n at this; nlinarith
    have h1 := hb hd ψ q D hψ hc hD P P' W _ hk (o' n) _ (hS.fam n).adm _ h3
    exact congrArg ENNReal.toReal ((h1.2 _ _ (hpos n _) (h1.1 s)).2 _ B).symm
  have hh : IsNormalizedLGF W.h P := W.isNormalizedLGF
  have hG : NoGain P (fun ω => D (W.h ω)) fun n => W.T (o' n) ψ (W.med (o' n) ψ s) (v' n) := by
    refine hng hd ψ q D hc hD s hs hs' hDN P W.h hh _ (fun n => ?_) fun n => lowerMed_nfld W (o' n) hψ (hpos n _)
    exact ((hL hd P P W W rfl (o' n) _ (hS.fam n).adm (dep (v' n)) (.inr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (hv n))))).1.snd).sub_const _
  refine ha ψ q D hψ hc hD Λ hΛ P W hW o' _ ρ' v' (hS.mono hΛ0 ((min_le_right _ _).trans (min_le_right _ _))) fun u hu => ?_
  obtain ⟨α, γ, hα, hγ, h8⟩ := h8 ψ q D hc hD Λ u hΛ hu
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun n => (2 : ℝ) ^ (-(c * v' n))) atTop (𝓝 0) := fun c hc =>
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp (hS.top.const_mul_atTop hc))
  refine ⟨_, hexp α hα, fun R M hR hM => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using ENNReal.tendsto_ofReal (hexp γ hγ)) (Eventually.of_forall fun _ => zero_le)
    (h8 P W hW o' ρ' _ v' hS.top hS.rad (fun n => (hS.fam n).mono hΛ0 le_rfl ((min_le_right _ _).trans (min_le_left _ _)) le_rfl) hA hG R M hR hM)

theorem c2_of_ch (h0 : StC0 2) (h11 : StC11) (h12 : StC12c) (h13 : StC13) (hD1 : StD1c 2) (hD2 : StD2 2) : StC2 := by
  intro _ k
  obtain ⟨p₀, hp₀, h11⟩ := h11
  refine ⟨p₀, hp₀, fun ψ q D s hψ hc _ hD hs hs' hDN Λ hΛ Ω _ P _ W hW o ρ v hS u hu => ?_⟩
  cases W with
  | noise hd => omega
  | field h hh =>
  -- the members are convolutions
  have hκ : ∀ n, ∃ κ : Mollifier 2, o n = some κ := fun n => by
    have h1 := (hS.fam n).adm
    cases ho : o n with
    | none => rw [ho] at h1; exact h1.elim
    | some κ => exact ⟨κ, rfl⟩
  choose κ hκ using hκ
  obtain rfl : o = fun n => some (κ n) := funext hκ
  have hpos : ∀ n ε, 0 < (World.field h hh).med (some (κ n)) ψ s ε := fun n => (h0 le_rfl ψ s hs P (World.field h hh) _ _ (hS.fam n).adm).1
  obtain ⟨C, hC, h11⟩ := h11 ψ q D hψ hc hD Λ hΛ
  obtain ⟨t, E, ht, hE, hL⟩ := h11 P h hh κ _ ρ v hS u hu
  have hut := hu.comp ht
  have hsupp : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n) := fun n => (hS.fam n).adm
  have hρ : ∀ n, 0 ≤ ρ n := fun n => by
    by_contra hneg
    have h1 : tsupport (κ n).1 = ∅ := subset_empty_iff.1 ((hsupp n).trans (Metric.closedBall_eq_empty.2 (not_le.1 hneg)).subset)
    have h2 := (κ n).2.2.2
    have h3 : ∀ x, (κ n).1 x = 0 := fun x => image_eq_zero_of_notMem_tsupport (by rw [h1]; exact notMem_empty x)
    simp [h3] at h2
  obtain ⟨𝓔, hcore, h𝓔⟩ := h12 ψ q C D E hψ hc hD hE hC (fun n => κ (u (t n))) (fun n => ρ (u (t n))) (fun n => v (u (t n))) (fun n => (World.field h hh).med (some (κ (u (t n)))) ψ s (dep (v (u (t n))))) (fun n => hsupp _) (hS.top.comp hut.tendsto_atTop)
    ((rad_small hρ hS.top hS.rad).comp hut.tendsto_atTop) (fun n => hpos _ _) P h hh hL
  have hq : ∃ hψ' : ψ ∈ Ioi (0 : ℝ), SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ'⟩ q := by
    rcases hc with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  obtain ⟨hψ', hq⟩ := hq
  -- `E(h) = c D(h)`
  obtain ⟨c, hc0, hcE⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ p, E (h ω) p = ENNReal.ofReal c * D (h ω) p := by
    cases hD with
    | higher _ hd => omega
    | @plane _ 𝓓 h𝓓 =>
    have hw := h13 ψ hψ' q C 𝓓 𝓔 h𝓓 hcore hC P h hh (by filter_upwards [hL, h𝓔] with ω h1 h2; rw [h2]; exact h1.1)
    obtain ⟨c, hc0, hu⟩ := SupercriticalLQGUniqueness.Implementation.weakLQGMetric_unique_impl ⟨ψ, hψ'⟩ q hq 𝓔 𝓓 hw (SupercriticalLQGUniqueness.B2.Strong.isWeakLQGMetric_of_isStrongLQGMetric h𝓓)
    refine ⟨c, hc0, ?_⟩
    filter_upwards [h𝓔, hu P _ (ST.isGFFPlusCont_toPlane hh)] with ω h1 h2 p
    rw [← h1]
    exact h2 _ _
  -- convergence without weights
  have hT : ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => lfppDist ψ ((World.field h hh).φ (some (κ (u (t n)))) ψ ((World.field h hh).med (some (κ (u (t n)))) ψ s) (v (u (t n))) ω) p) (E (h ω)) := by
    filter_upwards [hL] with ω h1
    have h2 := h1.2.2 0 ⟨0, fun x => by simp⟩
    have h3 : expWeight ψ (0 : C(Space 2, ℝ)) (E (h ω)) = E (h ω) := ST.expWeight_zero ψ h1.2.1
    rw [h3] at h2
    simp only [add_zero] at h2
    exact h2
  -- `c = 1` by the medians
  have hc1 : c = 1 := by
    set m : ℕ → ℝ := fun n => (World.field h hh).med (some (κ (u (t n)))) ψ s (dep (v (u (t n)))) with hm
    have hmp : ∀ n, 0 < m n := fun n => hpos _ _
    let cut : ℕ → Ω → C(Space 2, ℝ) := fun n ω => mollifiedField (κ (u (t n))) (dep (v (u (t n)))) (h ω)
    have hGm : Measurable fun g => crossT (D g) s (2 * s) := Nzr.measurable_setDist hD (isCompact_cbox 0 s) (isCompact_lsph 0 _)
    have hmeas : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (c⁻¹ * (m n)⁻¹) * crossT (lfppDist ψ (cut n ω)) s (2 * s)) P := fun n =>
      ((ST.measurable_crossT_lfppDist ψ (κ (u (t n))) s (dep (v (u (t n))))).comp hh.1.measurable).aemeasurable.const_mul _
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal (c⁻¹ * (m n)⁻¹) * crossT (lfppDist ψ (cut n ω)) s (2 * s)) atTop (𝓝 (crossT (D (h ω)) s (2 * s))) := by
      filter_upwards [hT, hcE, hD1 le_rfl ψ q D hc hD P h hh s (2 * s) hs (by linarith)] with ω h1 h2 h3
      refine epi_crossT (by norm_num) (fun n => mul_pos (inv_pos.2 hc0) (inv_pos.2 (hmp n))) ?_ hs (by linarith) h3
      have h4 := epi_const_mul h1 (ENNReal.ofReal_ne_top (r := c⁻¹))
      have e1 : (fun p => ENNReal.ofReal c⁻¹ * E (h ω) p) = D (h ω) := funext fun p => by
        rw [h2 p, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc0).le, inv_mul_cancel₀ hc0.ne', ENNReal.ofReal_one, one_mul]
      have e2 : ∀ n p, ENNReal.ofReal (c⁻¹ * (m n)⁻¹) * lfppDist ψ (cut n ω) p = ENNReal.ofReal c⁻¹ * lfppDist ψ (nfld ψ (m n) (cut n ω)) p := fun n p => by
        rw [lfppDist_nfld hψ (hmp n), ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc0).le]
      rw [e1] at h4
      simp only [e2]
      exact h4
    have hun : UniqMed P fun ω => crossT (D (h ω)) s (2 * s) := by
      obtain ⟨hP, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl
      have e : (fun g => shell s (AllChargeCovariance.intDist (D g).toExtMetric)) =ᵐ[normLGFLaw 2] fun g => crossT (D g) s (2 * s) := by
        filter_upwards [ST.ae_isLength hD (normLGFLaw 2) id hid] with g hg
        exact congrArg (fun F => crossT F s (2 * s)) (funext fun p => ST.intDist_univ hg p.1 p.2)
      exact uniqMed_comp le_rfl hh hGm.aemeasurable ((hD2 le_rfl ψ q D (shell s) hc hD (.shell hs hs') (hGm.aemeasurable.congr e.symm)).congr e)
    have h5 := med_tendsto hmeas hlim hun
    have h6 : ∀ n, lowerMed P (fun ω => ENNReal.ofReal (c⁻¹ * (m n)⁻¹) * crossT (lfppDist ψ (cut n ω)) s (2 * s)) = ENNReal.ofReal c⁻¹ := fun n => by
      have h7 : lowerMed P (fun ω => crossT (lfppDist ψ (cut n ω)) s (2 * s)) = ENNReal.ofReal (m n) := (ENNReal.ofReal_toReal fun h8 => (hmp n).ne' (by
        show (lowerMed P (fun ω => crossT (lfppDist ψ (cut n ω)) s (2 * s))).toReal = 0
        rw [h8]; rfl)).symm
      rw [lowerMed_mul (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 hc0) (inv_pos.2 (hmp n)))).ne' ENNReal.ofReal_ne_top, h7, ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 hc0) (inv_pos.2 (hmp n))).le, mul_assoc, inv_mul_cancel₀ (hmp n).ne', mul_one]
    simp only [h6] at h5
    have h8 : lowerMed P (fun ω => crossT (D (h ω)) s (2 * s)) = 1 := (lowerMed_comp' le_rfl hh hGm.aemeasurable).trans hDN
    have h9 := tendsto_nhds_unique tendsto_const_nhds h5
    rw [h8, ENNReal.ofReal_eq_one] at h9
    exact inv_eq_one.1 h9
  refine ⟨t, ht, ?_⟩
  filter_upwards [hT, hcE] with ω h1 h2
  have h3 : E (h ω) = D (h ω) := Subtype.ext (funext fun p => by simpa [hc1] using h2 p)
  rw [h3] at h1
  exact h1

theorem c5p_of_near_ch [NeZero d] (hd : 2 ≤ d) (h0 : StC0 d) (h0u : StC0uc d) (hR : Rig d) (h3 : StB3c d) {ψ q : ℝ} (hψ : 0 < ψ) (hc : IsCh d ψ q) (hq : d = 2 ∨ q ≤ 0) (ϱ : Mollifier d) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / (100 * √d)) {D : Distribution d → LSCMetric (Space d)}
    (hD : IsLQGMetric ψ q D) (hDN : IsNormalized s D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) {b : Scale → ℝ} (hb : ∀ ε, 0 < b ε) (hbN : NrmOn b 0) {CE : ℝ} (hCE : 1 ≤ CE)
    (hN : ∀ v : ℕ → ℝ, Tendsto v atTop atTop → Near P ψ CE f (fun ω => D (h ω)) fun n ω => nfld ψ (b (dep (v n))) (mollifiedField ϱ (dep (v n)) (h ω))) :
    ConvP P ψ (aEps ψ ϱ s) (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D (h ω) := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_support ϱ
  obtain ⟨p₁, hp₁, hR⟩ := hR hd none
  obtain ⟨p₂, hp₂, h0u⟩ := h0u hd none
  obtain ⟨p₃, hp₃, -, h3⟩ := h3 hd none
  have hp : 0 < min p₁ (min p₂ p₃) := lt_min hp₁ (lt_min hp₂ hp₃)
  let W : World (d := d) P := .field h hh
  have hA : W.Adm (some ϱ) ρ₀ := hρ₀
  obtain ⟨Λ, hΛ, hF⟩ := h3 ψ q D hc hD f hf _ CE hp ((min_le_right _ _).trans (min_le_right _ _)) hCE P W rfl (some ϱ) ρ₀ hA b hb (hbN.anti (vk_nonneg ρ₀)) hN
  obtain ⟨Λ', hΛ', h0u⟩ := h0u ψ q D s hψ hc hD hs hs' _ Λ hp ((min_le_right _ _).trans (min_le_left _ _)) hΛ
  have hmed : W.med (some ϱ) ψ s = aEps ψ ϱ s := funext fun ε => med_field hd h hh ϱ ψ s ε
  have hpos := (h0 hd ψ s hs P W (some ϱ) ρ₀ hA).1
  rw [← hmed]
  refine convP_of_seq hψ hpos fun v hv => ?_
  obtain ⟨ρ', hS⟩ := h0u P W rfl (fun _ => some ϱ) (fun _ => b) (fun _ => ρ₀) v ⟨hv, tendsto_const_nhds.div_atTop hv, fun n => hF (v n)⟩
  exact hR ψ q D s hψ hc hq hD hs hs' hDN Λ' hΛ' P W rfl _ _ _ (hS.mono (by linarith) (min_le_left _ _))

theorem c5p_three_ch [NeZero d] (hd : 3 ≤ d) (h0 : StC0 d) (h0u : StC0uc d) (h1 : StC1 d) (h3a : StC3a d) (hCU : StCU3 d) (h4 : StC4ac d) (h5 : StC5ac d) (hg : StJ20g d) (h3 : StB3c d) (hD5 : StD5 d)
    {ψ q : ℝ} (hψ : 0 < ψ) (hc : IsCh d ψ q) (hq : q ≤ 0) (ϱ : Mollifier d) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / (100 * √d)) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hDN : IsNormalized s D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ConvP P ψ (aEps ψ ϱ s) (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D (h ω) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨K, L, h5⟩ := h5 hd ϱ
  obtain ⟨Ω', _, P', _, S, hS, hW'⟩ := exists_noise hd K
  set W' : World (d := d) P' := .noise hd K S hS with hWd
  have hqK : AllChargeCovariance.setCharge K ψ = q := by
    rcases hc with ⟨-, h⟩ | ⟨h, -⟩
    · exact h K
    · omega
  -- the sharp cutoff converges: Theorem A of the library
  have hsh : ConvP P' ψ (W'.med none ψ s) (W'.cut none) fun ω => D (W'.h ω) := sharp_start hd hψ (hqK ▸ hq) hs hs' P' S (hqK ▸ hD) hDN
  obtain ⟨Λ, k₀, -, h3a⟩ := h3a hd K ϱ ψ q D s hψ hc hq hD hs hs' hDN 1 one_pos
  obtain ⟨k₁, hCU⟩ := hCU hd K ϱ ψ q D s hψ hc hq hD hs hs' hDN
  have hM := (h3a (max k₀ k₁) (le_max_left _ _) P' W' hW').2
  obtain ⟨hpos, hnr⟩ := h0 hd2 ψ s hs P' W' none 0 trivial
  obtain ⟨CE, hCE, hN⟩ := near_of_rows (h4 hd K ϱ ψ q D s hψ hc hD hs hs' hDN (max k₀ k₁) P' W' hW' hM) (h5 ψ q D s hψ hc hD hs hs' hDN P' W' hW' hsh) hpos (hD5 hd2 ψ q D hc hD P' W' none 0 trivial _ hpos hsh)
    (hW' ▸ hCU _ (le_max_right _ _))
  obtain ⟨f, hf⟩ := hg hd2 none
  exact c5p_of_near_ch hd2 h0 h0u (h1 hd) h3 hψ hc (.inr hq) ϱ hs hs' hD hDN P h hh hf.dir hpos hnr hCE fun v hv => hN P h hh f hf.bdd v hv

theorem c5p_two_ch (h0 : StC0 2) (h0u : StC0uc 2) (h2 : StC2) (h12 : StJ12b) (h3b : StC3b) (hCU : StCU2) (h4 : StC4bc) (h5 : StC5bc) (hg : StJ20g 2) (h3 : StB3c 2) (hD5 : StD5 2)
    {ψ q : ℝ} (hψ : 0 < ψ) (hc : IsCh 2 ψ q) (ϱ : Mollifier 2) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / (100 * √(2 : ℕ))) {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) (hDN : IsNormalized s D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) : ConvP P ψ (aEps ψ ϱ s) (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D (h ω) := by
  obtain ⟨⟨κ, hκ, hlow⟩, κ', hκ', hhigh⟩ := h12 ϱ
  let W' : World (d := 2) P := .field h hh
  obtain ⟨Λ, k₀, -, hM⟩ := h3b κ hκ ψ q D s hψ hc hD hs hs' hDN 1 one_pos
  obtain ⟨Λ', k₀', -, hZ⟩ := h3b κ' hκ' ψ q D s hψ hc hD hs hs' hDN 1 one_pos
  obtain ⟨k₁, hCU⟩ := hCU κ κ' hκ hκ' ψ q D s hψ hc hD hs hs' hDN
  let k := max (max k₀ k₀') k₁
  obtain ⟨L, hL⟩ := hhigh k
  obtain ⟨ρ', hρ'⟩ := exists_support (κ' k)
  have hM := (hM k ((le_max_left _ _).trans (le_max_left _ _)) P W' rfl).2
  have hZ := (hZ k ((le_max_right _ _).trans (le_max_left _ _)) P W' rfl).2
  obtain ⟨hpos, hnr⟩ := h0 le_rfl ψ s hs P W' (some (κ' k)) ρ' hρ'
  obtain ⟨CE, hCE, hN⟩ := near_of_rows (h4 ϱ (κ k) k (hlow k) ψ q D s hψ hc hD hs hs' hDN P W' rfl hM) (h5 ϱ (κ' k) L hL ψ q D s hψ hc hD hs hs' hDN P W' rfl hZ) hpos (hD5 le_rfl ψ q D hc hD P W' (some (κ' k)) ρ' hρ' _ hpos hZ) (hCU k (le_max_right _ _))
  obtain ⟨f, hf⟩ := hg le_rfl none
  exact c5p_of_near_ch le_rfl h0 h0u h2 h3 hψ hc (.inl rfl) ϱ hs hs' hD hDN P h hh hf.dir hpos hnr hCE fun v hv => hN P h hh f hf.bdd v hv

theorem c5p_of_ch (d : ℕ) [NeZero d] (h0 : StC0 d) (h0u : StC0uc d) (h1 : StC1 d) (h2 : StC2) (h12 : StJ12b) (h3a : StC3a d) (h3b : StC3b) (hCU3 : StCU3 d) (hCU2 : StCU2) (h4a : StC4ac d) (h4b : StC4bc) (h5a : StC5ac d) (h5b : StC5bc)
    (hg : StJ20g d) (h3 : StB3c d) (hD5 : StD5 d) : StC5p d := by
  intro hd ψ q hψ hc hq ϱ s hs hs' D hD hDN Ω _ P _ h hh
  rcases hd.eq_or_lt with h | hd3
  · subst h
    have e : (NeZero.mk two_ne_zero : NeZero (2 : ℕ)) = ‹NeZero 2› := rfl
    exact c5p_two_ch h0 h0u h2 h12 h3b hCU2 h4b h5b hg h3 hD5 hψ hc ϱ hs hs' hD hDN P h hh
  · exact c5p_three_ch hd3 h0 h0u h1 h3a hCU3 h4a h5a hg h3 hD5 hψ hc (hq.resolve_left (by omega)) ϱ hs hs' hD hDN P h hh

end AlmostSureLFPP.Skel
