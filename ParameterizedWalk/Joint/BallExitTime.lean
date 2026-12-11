import ParameterizedWalk.Joint.BallLaplace

/-!
# The Laplace transform and the tail of the exit time of a ball (Paper Cor 6.7)

Blueprint W4 §6.1, Corollary 6.7. The walk `𝓧 n` is a parameterized walk on the reference graph of the outer set `U₀`, and
`T^n_B` is the hitting time of `∂V_n[B]` (ruling W12).

* `eventually_abs_integral_laplaceTop_sub_le`: **Paper (6.12)**, `sup_{v ∈ V_n[B]} |E_v[e^{-λ T^n_B}] - E_v[e^{-λ A_{T_B}}]| → 0`;
* `one_sub_ballExitLaplace_le`: `1 - E_z[e^{-A_{T_B}/t}] ≤ C_B/t` (the Brownian step of (6.12′));
* `exists_eventually_measure_hitT_ge_le`: **Paper (6.12′)**,
  `limsup_n sup_{v ∈ V_n[B]} P_v[T^n_B ≥ t] ≤ (e/(e-1)) C_B/t`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {D U₀ : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
  {G : ℕ → OrthogonalTiling d}

/-- **Paper Cor 6.7, (6.12)**: for a ball `B` with closure in `U₀` and `λ ≥ 0`,
`sup_{v ∈ V_n[B]} |E_v[e^{-λ T^n_B}] - E_v[e^{-λ A_{T_B}}]| → 0`. The inputs are (L), (C1), (C2) (through Paper Lemma 6.6)
and Paper Lemma 2.18 (PW-WP3B). -/
theorem eventually_abs_integral_laplaceTop_sub_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd) (hA : IsRevuzPCAF D μ A)
    {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ μ α) (hC1 : FeynmanKacOnBalls D μ A α)
    (hC2 : ExitLaplaceStability D A) {x₀ : Euc d} {R : ℝ} (hR : 0 < R) (hB : closure (ball x₀ R) ⊆ U₀)
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) (lam : ℝ≥0) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      |∫ ζ, laplaceTop lam (hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)) ∂(𝓧 n).P v -
        ballExitLaplace A (ball x₀ R) (fun _ => 1) lam ((G n).pos v)| ≤ η := by
  intro η hη
  obtain ⟨g, hg, hgc, hg1⟩ := exists_smooth_eq_one hU₀b
  classical
  let u : ∀ n, closedCellsMeeting (G n) U₀ → ℝ := fun n =>
    if h : ∃ u, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀) (fun v => lam * refKilling (G n) U₀ μ v)
      (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => g ((G n).pos v)) u then h.choose else 0
  have hconn := hG.connected_refGraph hd hU₀o hU₀c (subset_closure.trans hU₀D)
  have hBU : ball x₀ R ⊆ U₀ := subset_closure.trans hB
  have hBD : closure (ball x₀ R) ⊆ D := hB.trans (subset_closure.trans hU₀D)
  have hbdne := hG.eventually_ballBoundary_nonempty hd hDo hR hBD hBU
  have hmesh := hG.eventually_mesh_lt (ε := 1 / 2) (by norm_num)
  have hcells := hG.eventually_cell_subset hDo hU₀b hU₀D
  -- the data is `1` on `∂V_n[B]`
  have hg1B : ∀ᶠ n in atTop, ∀ x ∈ ballBoundary (G n) U₀ (ball x₀ R), g ((G n).pos x) = 1 := by
    filter_upwards [hmesh] with n hn x hx
    refine hg1 _ (cthickening_subset_of_subset 1 hBU (mem_cthickening_of_exists_dist_le ?_))
    obtain ⟨y, hy, hxy⟩ := exists_dist_le_of_mem_ballBoundary hn.1 hx
    exact ⟨y, hy, hxy.trans (by linarith [hn.2])⟩
  have hu : ∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀)
      (fun v => lam * refKilling (G n) U₀ μ v) (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => g ((G n).pos v)) (u n) := by
    filter_upwards [hbdne, hg1B] with n hn hn1
    have hex : ∃ u, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀)
        (fun v => lam * refKilling (G n) U₀ μ v) (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => g ((G n).pos v)) u := by
      refine exists_isKilledMinimizer (hconn n) hn ⟨fun _ => 1, fun x hx => (hn1 x hx).symm, ?_⟩
      exact killedEnergy_const_lt_top ((summable_mul_refKilling hdec hμD (by omega) hDb (G n) U₀ lam).indicator _) 1
    simp only [u, dite_eq_left hex]
    exact hex.choose_spec
  have h66 := eventually_abs_ballMinimizer_sub_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hμD hdec hL hC1 hC2 hR hB hg hgc lam
    u hu η hη
  filter_upwards [h66, hu, hg1B, h𝓧, hbdne, hmesh] with n hn hun hn1 hX hbn hmn v hv
  have hs := summable_cellMass_refGraph hdec hμD (by omega) hDb (G n) U₀
  have hu1 : IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀) (fun v => lam * refKilling (G n) U₀ μ v)
      (ballBoundary (G n) U₀ (ball x₀ R)) (fun _ => 1) (u n) := hun.congr_data hn1
  rw [← hX.eq_integral_laplaceTop_hitT (hconn n) hs lam hbn hu1 v]
  have hcongr : ballExitLaplace A (ball x₀ R) g lam ((G n).pos v) =
      ballExitLaplace A (ball x₀ R) (fun _ => 1) lam ((G n).pos v) := by
    refine ballExitLaplace_congr hA.measurable isOpen_ball lam _ fun x hx => ?_
    rcases hx with hx | hx
    · exact hg1 x (self_subset_cthickening _ (hB hx))
    · rw [mem_singleton_iff] at hx
      subst hx
      refine hg1 _ (cthickening_subset_of_subset 1 hBU (mem_cthickening_of_exists_dist_le ?_))
      obtain ⟨y, hy, hxy⟩ := exists_dist_le_of_mem_ballCells hmn.1 hv
      exact ⟨y, hy, hxy.trans (by linarith [hmn.2])⟩
  rw [← hcongr]
  exact hn v hv

/-- The Brownian step of Paper (6.12′): `1 - E_z[e^{-λ A_{T_B}}] ≤ λ C_B` for `z ∈ \overline B` (with (C3)), and `= 0` for
`z ∈ D \ B`. -/
theorem one_sub_ballExitLaplace_le (hA : IsRevuzPCAF D μ A) {W : Set (Euc d)} (hW : IsOpen W) {C : ℝ}
    (hC : ∀ z ∈ closure W, ∫⁻ f, ((ballVal A W f).2 : ℝ≥0∞) ∂bmLaw z ≤ ENNReal.ofReal C) (lam : ℝ≥0) {z : Euc d}
    (hzD : z ∈ D) : 1 - ballExitLaplace A W (fun _ => 1) lam z ≤ lam * max C 0 := by
  have hlam : (0 : ℝ) ≤ lam := lam.coe_nonneg
  by_cases hzW : z ∈ closure W
  · have hmeas := measurable_ballVal hA.measurable hW
    set ν : Measure (Euc d × ℝ≥0) := (bmLaw z).map (ballVal A W) with hν
    have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
    have hf : AEMeasurable (fun q : Euc d × ℝ≥0 => ((q.2 : ℝ≥0) : ℝ≥0∞)) ν :=
      (measurable_coe_nnreal_ennreal.comp measurable_snd).aemeasurable
    have hlint : ∫⁻ q, ((q.2 : ℝ≥0) : ℝ≥0∞) ∂ν ≤ ENNReal.ofReal C := by
      rw [hν, lintegral_map (f := fun q : Euc d × ℝ≥0 => ((q.2 : ℝ≥0) : ℝ≥0∞)) (by fun_prop) hmeas]
      exact hC z hzW
    have hfin : ∫⁻ q, ((q.2 : ℝ≥0) : ℝ≥0∞) ∂ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
    have hint : Integrable (fun q : Euc d × ℝ≥0 => (((q.2 : ℝ≥0) : ℝ≥0∞)).toReal) ν :=
      integrable_toReal_of_lintegral_ne_top hf hfin
    have hint' : Integrable (fun q : Euc d × ℝ≥0 => (q.2 : ℝ)) ν := by simpa using hint
    have hX := one_sub_integral_exp_neg_le (P := ν) (X := fun q => (q.2 : ℝ))
      (Eventually.of_forall fun q => q.2.coe_nonneg) hint' hlam
    have hE : ∫ q, (q.2 : ℝ) ∂ν ≤ max C 0 := by
      have h₁ : ∫ q, (q.2 : ℝ) ∂ν = (∫⁻ q, ((q.2 : ℝ≥0) : ℝ≥0∞) ∂ν).toReal := by
        rw [← integral_toReal hf (Eventually.of_forall fun q => ENNReal.coe_lt_top)]
        rfl
      rw [h₁]
      calc (∫⁻ q, ((q.2 : ℝ≥0) : ℝ≥0∞) ∂ν).toReal ≤ (ENNReal.ofReal C).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
        _ = max C 0 := ENNReal.toReal_ofReal'
    have hb : ballExitLaplace A W (fun _ => 1) lam z = ∫ q, Real.exp (-lam * (q.2 : ℝ)) ∂ν := by
      simp only [ballExitLaplace, one_mul]
      rfl
    rw [hb]
    calc 1 - ∫ q, Real.exp (-lam * (q.2 : ℝ)) ∂ν ≤ lam * ∫ q, (q.2 : ℝ) ∂ν := hX
      _ ≤ lam * max C 0 := mul_le_mul_of_nonneg_left hE hlam
  · have hzW' : z ∉ W := fun h => hzW (subset_closure h)
    rw [ballExitLaplace_of_notMem hA hW continuous_const lam hzD hzW', sub_self]
    exact mul_nonneg hlam (le_max_right _ _)

/-- **Paper Cor 6.7, (6.12′)**: there is `C_B ≥ 0` (from (C3)) such that for every `t > 0`,
`limsup_n sup_{v ∈ V_n[B]} P_v[T^n_B ≥ t] ≤ (e/(e-1)) C_B/t`, in the form: for every `θ > C_B/t/(1 - e^{-1})`, eventually
`sup_{v ∈ V_n[B]} P_v[T^n_B ≥ t] ≤ θ`. -/
theorem exists_eventually_measure_hitT_ge_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd) (hA : IsRevuzPCAF D μ A)
    {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ μ α) (hC1 : FeynmanKacOnBalls D μ A α)
    (hC2 : ExitLaplaceStability D A) (hC3 : ExitClockBounded D A) {x₀ : Euc d} {R : ℝ} (hR : 0 < R)
    (hB : closure (ball x₀ R) ⊆ U₀) (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, 0 < t → ∀ θ : ℝ, C / t / (1 - Real.exp (-1)) < θ → ∀ᶠ n in atTop,
      ∀ v ∈ ballCells (G n) U₀ (ball x₀ R), (𝓧 n).P v {ζ | (t : WithTop ℝ≥0) ≤
        hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)} ≤ ENNReal.ofReal θ := by
  have hBD : closure (ball x₀ R) ⊆ D := hB.trans (subset_closure.trans hU₀D)
  obtain ⟨C₁, hC₁⟩ := hC3 x₀ R hR hBD
  refine ⟨max C₁ 0, le_max_right _ _, fun t ht θ hθ => ?_⟩
  have hc := one_sub_exp_neg_one_pos
  have htpos : (0 : ℝ) < t := ht
  have hε : 0 < θ * (1 - Real.exp (-1)) - max C₁ 0 / t := by
    rw [div_lt_iff₀ hc] at hθ
    linarith
  have h612 := eventually_abs_integral_laplaceTop_sub_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hμD hdec hA hL hC1 hC2 hR hB
    𝓧 h𝓧 t⁻¹ _ hε
  have hcells := hG.eventually_cell_subset hDo hU₀b hU₀D
  filter_upwards [h612, hcells] with n hn hcn v hv
  have hposD : (G n).pos v ∈ D := hcn v v.2 (interior_subset ((G n).pos_mem_interior v))
  have hlam : ((t⁻¹ : ℝ≥0) : ℝ) = 1 / (t : ℝ) := by rw [NNReal.coe_inv, one_div]
  have hb := one_sub_ballExitLaplace_le hA isOpen_ball hC₁ t⁻¹ hposD
  rw [hlam] at hb hn
  have hb' : 1 - ballExitLaplace A (ball x₀ R) (fun _ => 1) (1 / (t : ℝ)) ((G n).pos v) ≤ max C₁ 0 / t := by
    rwa [one_div_mul_eq_div] at hb
  have hmeas := measure_le_le_of_laplaceTop_close (P := (𝓧 n).P v)
    (T := fun ζ => hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)) ht hb' (hn v hv)
  refine hmeas.trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

end ParameterizedWalk
