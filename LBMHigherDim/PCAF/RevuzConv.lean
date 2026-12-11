import LBMHigherDim.PCAF.RevuzStep

/-!
# Convergence of the right side of the Revuz identity (blueprint L2, Lemma L2.12, Step 1, "Right side")

`tendsto_lintegral_mollMeas`: for a finite measure `ν` with a global decay bound of exponent `a > d − 2`, and a kernel `k`
continuous off a point `x`, bounded by `C |x − y|^{−α}` (`α < a`) and vanishing off a ball,
`∫ k d(ν * ρ_{2^{-j}}) → ∫ k dν` (near/far splitting as in Lemma L2.7).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

attribute [local irreducible] mollTest

theorem tendsto_lintegral_mollMeas (hd : 2 ≤ d) {ν : Measure (Euc d)} [IsFiniteMeasure ν] {a A : ℝ}
    (hda : (d : ℝ) - 2 < a) (hA : 0 ≤ A) (hdec : HasDecayBound ν ((d : ℝ) - a) A) {x : Euc d}
    {k : Euc d → ℝ≥0∞} (hk : Measurable k) (hkc : ∀ y, y ≠ x → ContinuousAt k y) (hkf : ∀ y, y ≠ x → k y ≠ ⊤)
    {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hαa : α < a) (hkb : ∀ y, y ≠ x → k y ≤ ENNReal.ofReal (C * ‖x - y‖ ^ (-α)))
    {R : ℝ} (hkR : ∀ y, y ∉ ball (0 : Euc d) R → k y = 0) :
    Tendsto (fun j : ℕ => ∫⁻ y, k y ∂(mollMeas ν ((1 / 2) ^ j))) atTop (𝓝 (∫⁻ y, k y ∂ν)) := by
  have hloc : IsLocallyFiniteMeasure ν := inferInstance
  have hαlt : α < (d : ℝ) - ((d : ℝ) - a) := by linarith
  have hexp : (d : ℝ) - ((d : ℝ) - a) - α = a - α := by ring
  have hpos : 0 < a - α := by linarith
  set CP : ℝ := 2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - ((d : ℝ) - a) - α))) with hCP
  have hq : (2 : ℝ) ^ (-((d : ℝ) - ((d : ℝ) - a) - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hCP0 : 0 ≤ CP := div_nonneg (by positivity) (by linarith)
  have hPW : ∀ z : Euc d, ∀ r : ℝ, 0 < r → ∫⁻ w in ball z r, ENNReal.ofReal (‖z - w‖ ^ (-α)) ∂ν ≤
      ENNReal.ofReal (CP * r ^ (a - α)) := by
    intro z r hr
    have := hdec.lintegral_ball_rpow_le hA hα0 hαlt z hr
    rw [hexp] at this
    rw [hCP, hexp]; exact this
  have hatom : ν {x} = 0 := hdec.measure_singleton (by linarith) x
  set V : ℝ := (ν univ).toReal with hV
  have hVe : ν univ = ENNReal.ofReal V := (ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm
  have hk' : Measurable fun y : Euc d => ENNReal.ofReal (C * ‖x - y‖ ^ (-α)) :=
    ((measurable_norm_sub_rpow x α).const_mul C).ennreal_ofReal
  -- the near parts
  have hnear1 : ∀ δ : ℝ, 0 < δ → ∫⁻ w in ball x δ, k w ∂ν ≤ ENNReal.ofReal (C * (CP * δ ^ (a - α))) := by
    intro δ hδ
    calc ∫⁻ w in ball x δ, k w ∂ν ≤ ∫⁻ w in ball x δ, ENNReal.ofReal C * ENNReal.ofReal (‖x - w‖ ^ (-α)) ∂ν := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hatom] with w hw
          rw [← ENNReal.ofReal_mul hC]
          exact hkb w fun h => hw (h ▸ rfl)
      _ = ENNReal.ofReal C * ∫⁻ w in ball x δ, ENNReal.ofReal (‖x - w‖ ^ (-α)) ∂ν :=
          lintegral_const_mul _ (measurable_norm_sub_rpow x α).ennreal_ofReal
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (CP * δ ^ (a - α)) := by gcongr; exact hPW x δ hδ
      _ = _ := (ENNReal.ofReal_mul hC).symm
  have hnear2 : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε ≤ δ →
      ∫⁻ w in ball x (2 * δ), (∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y)) ∂ν ≤
        ENNReal.ofReal (C * (CP * (3 * δ) ^ (a - α))) := by
    intro δ ε hδ hε hεδ
    calc ∫⁻ w in ball x (2 * δ), (∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y)) ∂ν
        ≤ ∫⁻ w in ball x (2 * δ), (∫⁻ y, ENNReal.ofReal (C * ‖x - y‖ ^ (-α)) * ENNReal.ofReal (mollTest ε w y)) ∂ν := by
          refine lintegral_mono fun w => lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_singleton_eq_zero hd x)] with y hy
          gcongr
          exact hkb y fun h => hy (h ▸ rfl)
      _ ≤ _ := by
          refine lintegral_mollShift_le hk' hε fun z hz => ?_
          have hsub : ball x (2 * δ) ⊆ ball (x - z) (3 * δ) := by
            intro w hw
            rw [mem_ball, dist_eq_norm] at hw ⊢
            calc ‖w - (x - z)‖ = ‖(w - x) + z‖ := by congr 1; abel
              _ ≤ ‖w - x‖ + ‖z‖ := norm_add_le _ _
              _ < 3 * δ := by linarith
          calc ∫⁻ w in ball x (2 * δ), ENNReal.ofReal (C * ‖x - (w + z)‖ ^ (-α)) ∂ν
              ≤ ∫⁻ w in ball (x - z) (3 * δ), ENNReal.ofReal C * ENNReal.ofReal (‖(x - z) - w‖ ^ (-α)) ∂ν := by
                refine (lintegral_mono fun w => le_of_eq ?_).trans (lintegral_mono_set hsub)
                rw [← ENNReal.ofReal_mul hC]; congr 4; abel
            _ = ENNReal.ofReal C * ∫⁻ w in ball (x - z) (3 * δ), ENNReal.ofReal (‖(x - z) - w‖ ^ (-α)) ∂ν :=
                lintegral_const_mul _ (measurable_norm_sub_rpow (x - z) α).ennreal_ofReal
            _ ≤ ENNReal.ofReal C * ENNReal.ofReal (CP * (3 * δ) ^ (a - α)) := by
                gcongr; exact hPW (x - z) (3 * δ) (by positivity)
            _ = _ := (ENNReal.ofReal_mul hC).symm
  -- finiteness of the limit
  have hLfin : ∫⁻ y, k y ∂ν ≠ ⊤ := by
    have h1 : ∫⁻ y, k y ∂ν ≤ ∫⁻ y in ball x 1, k y ∂ν + ∫⁻ y in (ball x 1)ᶜ, ENNReal.ofReal C ∂ν := by
      rw [← lintegral_add_compl _ measurableSet_ball]
      refine add_le_add le_rfl (setLIntegral_mono measurable_const fun y hy => (hkb y fun h => hy (by
        rw [h]; exact mem_ball_self one_pos)).trans ?_)
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC ?_)
      rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt, ← norm_neg, neg_sub] at hy
      exact Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
    refine ne_top_of_le_ne_top ?_ h1
    refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnear1 1 one_pos), ?_⟩
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.tendsto_nhds hLfin]
  intro ε₀ hε₀
  by_cases hεt : ε₀ = ⊤
  · exact Eventually.of_forall fun j => ⟨by simp [hεt], by simp [hεt]⟩
  set e : ℝ := min ε₀.toReal 1 with he
  have he0 : 0 < e := lt_min (ENNReal.toReal_pos hε₀.ne' hεt) one_pos
  have heε : ENNReal.ofReal e ≤ ε₀ := by rw [ENNReal.ofReal_le_iff_le_toReal hεt]; exact min_le_left _ _
  -- choose the splitting scale `δ`
  obtain ⟨δ, hδ0, hδ1, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C * (CP * (3 * δ) ^ (a - α)) ≤ e / 4 := by
    have hlim : Tendsto (fun δ : ℝ => C * (CP * (3 * δ) ^ (a - α))) (𝓝[>] 0) (𝓝 (C * (CP * (3 * 0) ^ (a - α)))) := by
      refine (Tendsto.const_mul C (Tendsto.const_mul CP ?_))
      exact ((Real.continuousAt_rpow_const _ _ (Or.inr hpos.le)).tendsto.comp
        ((continuous_const.mul continuous_id).tendsto 0)).mono_left nhdsWithin_le_nhds
    rw [mul_zero, Real.zero_rpow hpos.ne', mul_zero, mul_zero] at hlim
    obtain ⟨δ, hδ1, hδ2⟩ := ((hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < e / 4))).and
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    exact ⟨δ, hδ2.1, hδ2.2.le, hδ1⟩
  -- uniform continuity of `k` away from `x`
  set K : Set (Euc d) := {y | δ ≤ ‖x - y‖} ∩ closedBall 0 (R + 1) with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 (R + 1)).inter_left
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  have hkK : ContinuousOn (fun y => (k y).toReal) K := by
    intro y hy
    have hyx : y ≠ x := fun h => by
      have := hy.1; rw [Set.mem_ofPred_eq, h, sub_self, norm_zero] at this; linarith
    exact ((ENNReal.continuousAt_toReal (hkf y hyx)).comp (hkc y hyx)).continuousWithinAt
  set η : ℝ := e / (4 * (V + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.uniformContinuousOn_iff.mp (hKc.uniformContinuousOn_of_continuous hkK) η hη0
  -- the far comparison
  have hfar : ∀ ε : ℝ, 0 < ε → ε ≤ δ → ε ≤ 1 / 2 → ε < ρ → ∀ w : Euc d, 2 * δ ≤ ‖w - x‖ →
      (∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y)) ≤ k w + ENNReal.ofReal η ∧
        k w ≤ (∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y)) + ENNReal.ofReal η := by
    intro ε hε hεδ hε2 hερ w hw
    have hcomp : ∀ y : Euc d, ‖y - w‖ < ε → k y ≤ k w + ENNReal.ofReal η ∧ k w ≤ k y + ENNReal.ofReal η := by
      intro y hy
      by_cases hwR : ‖w‖ ≤ R + 1 / 2
      · have hyK : y ∈ K := by
          refine ⟨?_, ?_⟩
          · show δ ≤ ‖x - y‖
            have : ‖w - x‖ ≤ ‖x - y‖ + ‖y - w‖ := by
              calc ‖w - x‖ = ‖-(x - y) - (y - w)‖ := by congr 1; abel
                _ ≤ ‖-(x - y)‖ + ‖y - w‖ := norm_sub_le _ _
                _ = _ := by rw [norm_neg]
            linarith
          · rw [mem_closedBall, dist_zero_right]
            have : ‖y‖ ≤ ‖w‖ + ‖y - w‖ := by
              calc ‖y‖ = ‖w + (y - w)‖ := by rw [add_sub_cancel]
                _ ≤ _ := norm_add_le _ _
            linarith
        have hwK : w ∈ K := ⟨by show δ ≤ ‖x - w‖; rw [← norm_neg, neg_sub]; linarith,
          by rw [mem_closedBall, dist_zero_right]; linarith⟩
        have hd := hρ y hyK w hwK (by rw [dist_eq_norm]; linarith)
        rw [Real.dist_eq, abs_lt] at hd
        have hyx : y ≠ x := fun h => by have := hyK.1; rw [Set.mem_ofPred_eq, h, sub_self, norm_zero] at this; linarith
        have hwx : w ≠ x := fun h => by have := hwK.1; rw [Set.mem_ofPred_eq, h, sub_self, norm_zero] at this; linarith
        rw [← ENNReal.ofReal_toReal (hkf y hyx), ← ENNReal.ofReal_toReal (hkf w hwx),
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hη0.le, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hη0.le]
        exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩
      · have hw0 : k w = 0 := hkR w (by rw [mem_ball, dist_zero_right]; linarith)
        have hy0 : k y = 0 := hkR y (by
          rw [mem_ball, dist_zero_right, not_lt]
          have : ‖w‖ ≤ ‖y‖ + ‖y - w‖ := by
            calc ‖w‖ = ‖y - (y - w)‖ := by abel_nf
              _ ≤ _ := norm_sub_le _ _
          linarith)
        rw [hw0, hy0]; simp
    have hcomm : (∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y)) = ∫⁻ y, ENNReal.ofReal (mollTest ε w y) * k y :=
      lintegral_congr fun y => mul_comm _ _
    rw [hcomm]
    constructor
    · exact lintegral_mollTest_mul_le hε fun y hy => (hcomp y hy).1
    · calc k w ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε w y) * (k y + ENNReal.ofReal η) :=
            le_lintegral_mollTest_mul hε fun y hy => (hcomp y hy).2
        _ = _ := by
            simp_rw [mul_add]
            rw [lintegral_add_right _ ((measurable_ofReal_mollTest_right w).mul_const _),
              lintegral_mul_const _ (measurable_ofReal_mollTest_right w), lintegral_ofReal_mollTest hε, one_mul]
  -- conclude
  have hev : ∀ᶠ j : ℕ in atTop, ((1 : ℝ) / 2) ^ j ≤ δ ∧ ((1 : ℝ) / 2) ^ j ≤ 1 / 2 ∧ ((1 : ℝ) / 2) ^ j < ρ := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    exact (h1.eventually (ge_mem_nhds hδ0)).and ((h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (h1.eventually (gt_mem_nhds hρ0)))
  filter_upwards [hev] with j ⟨hj1, hj2, hj3⟩
  set ε : ℝ := (1 / 2) ^ j with hεdef
  have hε : 0 < ε := by positivity
  rw [lintegral_mollMeas hε hk]
  set kε : Euc d → ℝ≥0∞ := fun w => ∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y) with hkε
  have hkεm : Measurable kε := by
    have : Measurable fun p : Euc d × Euc d => k p.2 * ENNReal.ofReal (mollTest ε p.1 p.2) :=
      (hk.comp measurable_snd).mul (measurable_ofReal_mollTest hε)
    exact this.lintegral_prod_right'
  set N : Set (Euc d) := ball x (2 * δ) with hN
  have hF : ∀ w ∈ Nᶜ, 2 * δ ≤ ‖w - x‖ := fun w hw => by
    rw [mem_compl_iff, hN, mem_ball, dist_eq_norm, not_lt] at hw; exact hw
  have hηV : ENNReal.ofReal η * ν univ ≤ ENNReal.ofReal (e / 4) := by
    rw [hVe, ← ENNReal.ofReal_mul hη0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hfarint1 : ∫⁻ w in Nᶜ, kε w ∂ν ≤ ∫⁻ w, k w ∂ν + ENNReal.ofReal (e / 4) := by
    calc ∫⁻ w in Nᶜ, kε w ∂ν ≤ ∫⁻ w in Nᶜ, (k w + ENNReal.ofReal η) ∂ν :=
          setLIntegral_mono (hk.add measurable_const) fun w hw => (hfar ε hε hj1 hj2 hj3 w (hF w hw)).1
      _ ≤ ∫⁻ w, (k w + ENNReal.ofReal η) ∂ν := setLIntegral_le_lintegral _ _
      _ = ∫⁻ w, k w ∂ν + ENNReal.ofReal η * ν univ := by rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ _ := by gcongr
  have hfarint2 : ∫⁻ w in Nᶜ, k w ∂ν ≤ ∫⁻ w, kε w ∂ν + ENNReal.ofReal (e / 4) := by
    calc ∫⁻ w in Nᶜ, k w ∂ν ≤ ∫⁻ w in Nᶜ, (kε w + ENNReal.ofReal η) ∂ν :=
          setLIntegral_mono (hkεm.add measurable_const) fun w hw => (hfar ε hε hj1 hj2 hj3 w (hF w hw)).2
      _ ≤ ∫⁻ w, (kε w + ENNReal.ofReal η) ∂ν := setLIntegral_le_lintegral _ _
      _ = ∫⁻ w, kε w ∂ν + ENNReal.ofReal η * ν univ := by rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ _ := by gcongr
  have hn1 : ∫⁻ w in N, k w ∂ν ≤ ENNReal.ofReal (e / 4) := by
    refine (hnear1 (2 * δ) (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hδe))
    gcongr
    · linarith
  have hn2 : ∫⁻ w in N, kε w ∂ν ≤ ENNReal.ofReal (e / 4) :=
    (hnear2 δ ε hδ0 hε hj1).trans (ENNReal.ofReal_le_ofReal hδe)
  have h3 : ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) ≤ ε₀ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) heε
  constructor
  · rw [tsub_le_iff_right]
    calc ∫⁻ w, k w ∂ν = ∫⁻ w in N, k w ∂ν + ∫⁻ w in Nᶜ, k w ∂ν := (lintegral_add_compl _ measurableSet_ball).symm
      _ ≤ ENNReal.ofReal (e / 4) + (∫⁻ w, kε w ∂ν + ENNReal.ofReal (e / 4)) := add_le_add hn1 hfarint2
      _ ≤ ∫⁻ w, kε w ∂ν + ε₀ := by
          rw [add_comm, add_assoc]; exact add_le_add le_rfl h3
  · calc ∫⁻ w, kε w ∂ν = ∫⁻ w in N, kε w ∂ν + ∫⁻ w in Nᶜ, kε w ∂ν := (lintegral_add_compl _ measurableSet_ball).symm
      _ ≤ ENNReal.ofReal (e / 4) + (∫⁻ w, k w ∂ν + ENNReal.ofReal (e / 4)) := add_le_add hn2 hfarint1
      _ ≤ ∫⁻ w, k w ∂ν + ε₀ := by
          rw [add_comm, add_assoc]; exact add_le_add le_rfl h3

end LBMHigherDim.PCAF
