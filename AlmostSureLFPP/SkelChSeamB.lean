import AlmostSureLFPP.SkelChB2
import AlmostSureLFPP.SkelB6

/-!
# Derivations of Part B at the charge

B3 (`b3_of_ch`), the polynomial rate (`rate_of_ch`), B12, B13 and `StAsc` from the statements `StXXc` ("`q` is the charge", `IsCh d ψ q`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

theorem b3_of_ch [NeZero d] (h2 : StB2c d) (hκ : StKapc d) (hs : StB3sc d) (hb : StB3bc d) : StB3c d := by
  intro hd k
  obtain ⟨p₀, h0, h1, hs⟩ := hs hd k
  refine ⟨p₀, h0, h1, fun ψ q D hc hD f hf p CE hp hpp hCE Ω _ P _ W hW o ρ₀ ho a ha hN hE => ?_⟩
  obtain ⟨C₁, hC₁, h2⟩ := h2 hd ψ q D hc hD f hf CE (p / 8) hCE (by linarith)
  have hB : 0 ≤ 2 * Real.log CE + 1 := by have := Real.log_nonneg hCE; linarith
  obtain ⟨J, δ₁, Λ₀, v₀, hJ, hδ, hΛ₀, hv₀, hs⟩ := hs ψ q D hc hD p C₁ _ hp hpp hC₁ hB
  have hvk : (0 : ℝ) < vk ρ₀ := by linarith [four_le_vk ρ₀]
  -- all hypotheses of the step hold for large depths
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : ℝ, ∀ v ≥ v₁, RatB ψ q a (2 * Real.log CE + 1) J v ∧ P {ω | ¬ NearPkg (W.M D ω) (W.T o ψ a v ω) C₁ δ₁} ≤ ENNReal.ofReal (p / 8) := by
    by_contra hcon
    push Not at hcon
    choose v hv hbad using fun n : ℕ => hcon n
    have ht : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
    have e1 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (J + 1), |Real.log (kap ψ q a (v n) j)| ≤ 2 * Real.log CE + 1 := (Finset.eventually_all _).2 fun j _ =>
      hκ hd ψ q D hc hD f hf CE hCE P W (fun _ => o) (fun _ => ρ₀) (fun _ => a) v j (fun _ => ho) (fun _ => ha) ht (tendsto_const_nhds.div_atTop ht) (hE v ht) (hE _ (tendsto_atTop_add_const_right _ _ ht))
    have hh : IsNormalizedLGF W.h P := W.isNormalizedLGF
    obtain ⟨n, h3, h4⟩ := (e1.and (h2 δ₁ hδ P W.h hh _ (hE v ht))).exists
    exact absurd h4 (not_le.2 (hbad n fun j hj _ => h3 j (Finset.mem_range.2 (by omega))))
  set v₂ := max v₁ (max (v₀ * vk ρ₀) (vk ρ₀ + J)) with hv₂
  obtain ⟨Λ₁, hΛ₁, hb⟩ := hb hd ψ q D hc hD P W o ρ₀ ho a ha (vk ρ₀) v₂ p hvk.le hN hp
  have hΛ : 1 ≤ max Λ₀ Λ₁ := hΛ₀.trans (le_max_left _ _)
  have key : ∀ (n : ℕ) (v : ℝ), vk ρ₀ ≤ v → v ≤ v₂ + n → W.Pkg o ψ a D (max Λ₀ Λ₁) p v := fun n => by
    induction n with
    | zero => exact fun v h3 h4 => (hb v ⟨h3, by simpa using h4⟩).mono (by linarith) (le_max_right _ _) le_rfl
    | succ n ih =>
      intro v h3 h4
      push_cast at h4
      by_cases h5 : v ≤ v₂
      · exact (hb v ⟨h3, h5⟩).mono (by linarith) (le_max_right _ _) le_rfl
      push Not at h5
      have h6 : v₁ ≤ v := (le_max_left _ _).trans h5.le
      have h7 : v₀ * vk ρ₀ ≤ v := ((le_max_left _ _).trans (le_max_right _ _)).trans h5.le
      have h8 : vk ρ₀ + J ≤ v := ((le_max_right _ _).trans (le_max_right _ _)).trans h5.le
      refine (hs P W hW o ρ₀ ho a ha _ v (le_max_left Λ₀ Λ₁) h7 (hv₁ v h6).1 (hv₁ v h6).2 fun j hj1 hj2 => ?_).mono (by linarith) (by linarith) (by linarith)
      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hj2' : (j : ℝ) ≤ J := by exact_mod_cast hj2
      exact (ih (v - j) (by linarith) (by linarith)).mono (by linarith) (by linarith) (by linarith)
  refine ⟨_, hΛ, fun v => ⟨ho, ha, fun w hw => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (w - v₂)
  exact key n w hw.1 (by linarith)

theorem near_of_ch [NeZero d] (h20 : StJ20c d) (h0 : StB0L d) (hN : StNear d) (hd : 2 ≤ d) {k : Option (NoiseKernel d)} {f : ℕ → C(Space d, ℝ)} (hf : GirsDir d k f) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hc : IsCh d ψ q) (hD : IsLQGMetric ψ q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (hW : W.ker = k) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (H : ConvP P ψ a (W.cut o) fun ω => D (W.h ω))
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) : Near P ψ 1 f (fun ω => D (W.h ω)) fun n => W.φ o ψ a (v n) := by
  refine hN ψ f hψ P _ _ ?_ fun s hs => ?_
  · filter_upwards [hv.eventually (eventually_ge_atTop 0)] with n hn
    have h1 := (h0 hd P P W W rfl o ρ₀ ho (dep (v n)) (Or.inr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))).1.snd
    exact h1.sub_const _
  · obtain ⟨t, ht, h2⟩ := (h20 hd k f hf ψ q D hc hD P W hW o ρ₀ ho a ha).1 H (fun n => dep (v (s n))) (tendsto_dep (hv.comp hs.tendsto_atTop))
    exact ⟨t, ht, h2⟩

theorem rate_of_ch [NeZero d] (hg : StJ20g d) (h20 : StJ20c d) (h0 : StB0L d) (hN : StNear d) (hn : StNrm d) (h3 : StB3c d) (h7 : StB7c d) (h9 : StB9ac d) (h8 : StB8c d) : StRatec d := by
  intro hd ψ q D hψ hch hD Ω _ P _ W o ρ₀ ho a ha H u hu
  obtain ⟨f, hf⟩ := hg hd W.ker
  obtain ⟨V₀, hV₀, hV⟩ := hn hd ψ q D hD P W o ρ₀ ho a ha H
  -- enlarge the radius until the normalizer is bounded at the depths ≥ vk ρ₁
  obtain ⟨ρ₁, hρ, hvk⟩ : ∃ ρ₁, ρ₀ ≤ ρ₁ ∧ V₀ ≤ vk ρ₁ := by
    refine ⟨max ρ₀ ((2 : ℝ) ^ V₀), le_max_left _ _, ?_⟩
    have h1 : (0 : ℝ) < (2 : ℝ) ^ V₀ := Real.rpow_pos_of_pos two_pos _
    have h2 : (2 : ℝ) ^ V₀ ≤ max (max ρ₀ ((2 : ℝ) ^ V₀)) 0 := (le_max_right _ _).trans (le_max_left _ _)
    rw [vk, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    linarith
  have ho' := ho.mono hρ
  have hnr : NrmOn a (vk ρ₁) := fun V => by
    obtain ⟨C, hC, h⟩ := hV V
    exact ⟨C, hC, fun v hv => h v ⟨hvk.trans hv.1, hv.2⟩⟩
  have hE : ∀ v : ℕ → ℝ, Tendsto v atTop atTop → Near P ψ 1 f (fun ω => D (W.h ω)) fun n => W.φ o ψ a (v n) := fun v hv => near_of_ch h20 h0 hN hd hf hψ hch hD P W rfl ho' ha H hv
  obtain ⟨p₃, hp₃, -, h3⟩ := h3 hd W.ker
  obtain ⟨p₈, hp₈, h8⟩ := h8 hd W.ker
  obtain ⟨Λ, hΛ, hF⟩ := h3 ψ q D hch hD f hf.dir (min p₃ p₈) 1 (lt_min hp₃ hp₈) (min_le_left _ _) le_rfl P W rfl o ρ₁ ho' a ha hnr hE
  obtain ⟨α, γ, hα, hγ, h8⟩ := h8 ψ q D hch hD Λ u hΛ hu
  refine ⟨α, γ, hα, hγ, fun R M hR hM => ?_⟩
  by_contra hcon
  push Not at hcon
  choose v hv hbad using fun n : ℕ => hcon n
  have ht : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  have hh : IsNormalizedLGF W.h P := W.isNormalizedLGF
  have hA : W.AvgLm (fun _ => o) ψ (fun _ => a) D v := avgLm_of (fun B cap η ζ hB hc hη hζ w hw => h7 hd ψ q D hch hD f hf.dir P W.h hh _ (hE w hw) B cap η ζ hB hc hη hζ) ht
  obtain ⟨n, hn⟩ := (h8 P W rfl (fun _ => o) (fun _ => ρ₁) (fun _ => a) v ht (tendsto_const_nhds.div_atTop ht) (fun n => (hF (v n)).mono (by linarith) le_rfl (min_le_right _ _) le_rfl) hA (h9 hd ψ q D hch hD f hf.dir P W.h hh _ (hE v ht)) R M hR hM).exists
  exact absurd hn (not_le.2 (hbad n))

theorem b12_of_ch [NeZero d] (h10 : StB10c d) (h11 : StB11c d) (hL : StB12L d) : StB12c d := by
  intro hd ψ q D hc hD Ω _ P _ W o ρ₀ ho a ha H
  filter_upwards [h10 hd ψ q D hc hD P W o ρ₀ ho a ha H, h11 hd ψ q D hc hD P W.h W.isNormalizedLGF, ST.ae_isLength hD P W.h W.isNormalizedLGF, Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF] with ω h1 h2 h3 h4
  exact hL hd ψ (D (W.h ω)) (fun ε => nfld ψ (a ε) (W.cut o ε ω)) h3 (eucCont_of h4) h2 h1

theorem b13_of_ch [NeZero d] (hg : StJ20g d) (h20 : StJ20c d) (h19 : StJ19c d) (h11 : StB11c d) : StB13c d := by
  intro hd ψ q D hc hD Ω _ P _ W o ρ₀ ho a ha H
  obtain ⟨f, hf⟩ := hg hd W.ker
  filter_upwards [(h20 hd W.ker f hf ψ q D hc hD P W rfl o ρ₀ ho a ha).2 H, h11 hd ψ q D hc hD P W.h W.isNormalizedLGF, ST.ae_isLength hD P W.h W.isNormalizedLGF, Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF] with ω h1 h2 h3 h4
  intro g g₀ B hB hgg
  exact all_weights h19 hd (psi_pos hD) hf.dir h3 (eucCont_of h4) h2 h1 hB hgg

theorem asc_of_ch [NeZero d] (h12 : StB12c d) (h13 : StB13c d) : StAsc d := by
  intro hd ψ q D hc hD Ω _ P _ W o ρ₀ ho m hm H
  have hψ := psi_pos hD
  have h1 := h12 hd ψ q D hc hD P W o ρ₀ ho m hm H
  refine ⟨?_, ?_⟩
  · filter_upwards [h1] with ω h
    simpa only [nfld_eq hψ (hm _)] using h
  · filter_upwards [h13 hd ψ q D hc hD P W o ρ₀ ho m hm h1] with ω h f
    have h2 := h (fun ε => cutF o ε f.toContinuousMap) f.toContinuousMap (3 * ‖f‖) (fun ε x => abs_cutF_le o ε (fun x => f.norm_coe_le_norm x) x) (tendsto_cutF o _)
    simp only [nfld_add hψ (hm _)] at h2
    exact h2

theorem b13h_of_ch (hF : StHeatF) (h20 : StJ20hc) (h11 : StB11c 2) (h19 : StJ19c 2) : StB13h := by
  intro ψ q D hc hD Ω _ P _ h hh X hX m hm H
  have hψ := psi_pos hD
  obtain ⟨f, hf, h20⟩ := h20
  have H' : ConvAS P ψ (fun ε ω => nfld ψ (m ε) (X ε ω)) (fun ω => D (h ω)) := by
    filter_upwards [H] with ω h
    simpa only [nfld_eq hψ (hm _)] using h
  filter_upwards [h20 ψ q D hc hD P h hh X hX m hm H', h11 le_rfl ψ q D hc hD P h hh, ST.ae_isLength hD P h hh, Nzr.ae_continuous_val P h hD hh] with ω h1 h2 h3 h4 u
  obtain ⟨g, hg, hg'⟩ := hF u
  have h5 := all_weights h19 le_rfl hψ hf h3 (eucCont_of h4) h2 h1 (g := g) (g₀ := u.toContinuousMap) (B := ‖u‖) (fun ε x => by rw [hg]; exact ST.abs_heatConv_le ε u x) hg'
  simp only [nfld_add hψ (hm _), hg] at h5
  exact h5

end AlmostSureLFPP.Skel
