import AlmostSureLFPP.PdhScale

/-!
# D3 for the heat kernel, sixth file: the size `2`

`ae_cont_two`: almost surely `inf_{r<2} D_h(0,e₁;B_r) ≤ sup_{u>2} D_h(0,e₁;B_u)`.
For `t < 2` outside a countable set this holds at `(t, e₁)` for every pinned field (`ae_cont`), so by scaling with `λ = 2/t` it holds at `(2, λe₁)`. The error is `2ρ`, `ρ = D_h(λe₁, e₁; B_{3/2})`, and with `δ = λ - 1`, by scaling about `e₁`,
`ρ ≤ δ^{ψq} e^{ψ h_δ(e₁)} D_{h'}(e₁, 0; B₂)`, which tends to `0` in probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge TopologicalSpace
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addFun normLGFLaw sphereAvg)
open SupercriticalLQGUniqueness (IsLFPPExponent IsStrongLQGMetric)
open scoped ENNReal

namespace AlmostSureLFPP.Pdh

/-! ### One realization -/

section
variable {F : ExtMetric (Space 2)}

theorem upB_le (y y' : Space 2) : upB F 2 y ≤ upB F 2 y' + NonposCharge.intDist F (obox 0 (3 / 2)) y' y := by
  unfold upB
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun r hr => ?_
  have hm : 0 < max r (3 / 2) := lt_max_of_lt_left hr.1
  refine (iInf₂_le (max r (3 / 2)) ⟨hm, max_lt hr.2 (by norm_num)⟩).trans ?_
  exact (NonposCharge.Proofs.Bind.intDist_triangle _ _ 0 y' y).trans (add_le_add (G_anti _ _ hr.1 (le_max_left _ _)) (NonposCharge.Proofs.intDist_anti _ (obox_mono (by norm_num) (le_max_right _ _)) _ _))

theorem loA_le (y y' : Space 2) : loA F 2 y ≤ loA F 2 y' + NonposCharge.intDist F (obox 0 (3 / 2)) y' y :=
  iSup₂_le fun u hu => (NonposCharge.Proofs.Bind.intDist_triangle _ _ 0 y' y).trans (add_le_add (le_iSup₂ (f := fun u (_ : 2 < u) => G F u y') u hu) (NonposCharge.Proofs.intDist_anti _ (obox_mono (by norm_num) (by linarith)) _ _))

variable {F' : ExtMetric (Space 2)}

theorem cont_scale {l c t : ℝ} (hl : 0 < l) (hc : 0 < c) (h : ∀ x y, F (0 + l • x, 0 + l • y) = ENNReal.ofReal c * F' (x, y)) (ht : 0 < t) (hlt : l * t = 2) {y : Space 2} (H : upB F' t y ≤ loA F' t y) : upB F 2 (l • y) ≤ loA F 2 (l • y) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have h1 : upB F 2 (l • y) ≤ ENNReal.ofReal c * upB F' t y := by
    unfold upB
    simp only [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun r hr => ?_
    rw [← G_affine hl hc h hr.1]
    exact iInf₂_le _ ⟨mul_pos hl hr.1, hlt ▸ mul_lt_mul_of_pos_left hr.2 hl⟩
  have h2 : ENNReal.ofReal c * loA F' t y ≤ loA F 2 (l • y) := by
    unfold loA
    simp only [ENNReal.mul_iSup]
    refine iSup₂_le fun u hu => ?_
    rw [← G_affine hl hc h (ht.trans hu)]
    exact le_iSup₂ (f := fun u (_ : 2 < u) => G F u (l • y)) (l * u) (hlt ▸ mul_lt_mul_of_pos_left hu hl)
  exact h1.trans ((mul_le_mul_right H _).trans h2)

/-- scaling about `e₁` -/
theorem near_scale {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hc : 0 < c) (h : ∀ x y, F (e1 + δ • x, e1 + δ • y) = ENNReal.ofReal c * F' (x, y)) :
    NonposCharge.intDist F (obox 0 (3 / 2)) ((1 + δ) • e1) e1 ≤ ENNReal.ofReal c * G F' 2 e1 := by
  have h1 := intDist_affine hδ hc h (obox 0 2) e1 0
  rw [smul_zero, add_zero] at h1
  have h2 : (1 + δ) • e1 = e1 + δ • e1 := by rw [add_smul, one_smul]
  rw [h2, G, NonposCharge.Proofs.Bind.intDist_comm _ _ 0, ← h1]
  refine NonposCharge.Proofs.intDist_anti _ ?_ _ _
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_obox (by norm_num)]
  have h3 : nrm (e1 + δ • x) ≤ nrm e1 + nrm (δ • x) := by unfold nrm; rw [WithLp.ofLp_add]; exact norm_add_le _ _
  rw [nrm_smul hδ, nrm_e1] at h3
  have h4 := (mem_obox two_pos).1 hx
  change nrm (e1 + δ • x) < _
  nlinarith

end

/-! ### The probability -/

section
variable {ψ : ℝ} {hψ : ψ ∈ Ioi (0 : ℝ)} {q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric}

theorem exists_sim (hD : IsStrongLQGMetric ⟨ψ, hψ⟩ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) (z : Space 2) {r : ℝ} (hr : 0 < r) :
    ∃ h' : Ω → Distribution 2, IsNormalizedLGF h' P ∧ ∀ᵐ ω ∂P, ∀ x y, ofPlane D (h ω) (z + r • x, z + r • y) = ENNReal.ofReal (r ^ (ψ * q) * Real.exp (ψ * sphereAvg (h ω) r z)) * ofPlane D (h' ω) (x, y) := by
  obtain ⟨W', -, -, -, h1⟩ := Slf.self_similar le_rfl P (.field h hh) z ⟨r, hr⟩
  exact ⟨W'.h, W'.isNormalizedLGF, h1 ψ q _ (.plane hψ hD)⟩

theorem ae_cont_two (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) (hD : IsStrongLQGMetric ⟨ψ, hψ⟩ q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, upB (ofPlane D (h ω)).toExtMetric 2 e1 ≤ loA (ofPlane D (h ω)).toExtMetric 2 e1 := by
  have hψ0 : 0 < ψ := hψ
  have hq0 : 0 < q := SupercriticalLQGUniqueness.B2.QPos.dg20ExponentPositive_proved ⟨ψ, hψ⟩ q hq
  obtain ⟨N, hN, hcont⟩ := ae_cont hD
  obtain ⟨hμ, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl
  -- the event with a gap `η`
  have key : ∀ η : ℝ, 0 < η → ∀ ζ : ℝ, 0 < ζ → P {ω | loA (ofPlane D (h ω)).toExtMetric 2 e1 + ENNReal.ofReal η < upB (ofPlane D (h ω)).toExtMetric 2 e1} ≤ ENNReal.ofReal ζ + ENNReal.ofReal ζ := by
    intro η hη ζ hζ
    obtain ⟨r₀, h0, h1, hsph⟩ := sphere_small hh (a := q / 2) (by positivity) hζ e1
    obtain ⟨K, hK⟩ := tight (aemeas_G hD one_lt_two hid) (ae_G_lt_top hq hD one_lt_two hid) (ENNReal.ofReal_pos.2 hζ)
    have hlim : Tendsto (fun δ : ℝ => δ ^ (ψ * q / 2) * K) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (ψ * q / 2) (Or.inr (by positivity))).tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun δ : ℝ => δ ^ (ψ * q / 2)) (𝓝[>] 0) _).mul_const (K : ℝ)
      rwa [Real.zero_rpow (by positivity), zero_mul] at this
    obtain ⟨δ₁, hδ₁, H₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim.eventually (gt_mem_nhds (show 0 < η / 2 by positivity)))
    have hδ₁0 : (0 : ℝ) < δ₁ := hδ₁
    set δ₀ := min (min δ₁ r₀) (1 / 4) with hδ₀
    have hδ₀0 : 0 < δ₀ := lt_min (lt_min hδ₁0 h0) (by norm_num)
    obtain ⟨t, htN, ht1, ht2⟩ := (hN.dense_compl ℝ).exists_between (show 2 / (1 + δ₀) < 2 by rw [div_lt_iff₀ (by positivity)]; linarith)
    have hδ₀4 : δ₀ ≤ 1 / 4 := min_le_right _ _
    have ht0 : 1 < t := lt_of_le_of_lt (by rw [le_div_iff₀ (by positivity)]; linarith) ht1
    have ht00 : 0 < t := one_pos.trans ht0
    set δ := 2 / t - 1 with hδ
    have hδ0 : 0 < δ := by rw [hδ, sub_pos, lt_div_iff₀ ht00]; linarith
    have hδlt : δ < δ₀ := by
      rw [div_lt_iff₀ (by positivity)] at ht1
      rw [hδ, sub_lt_iff_lt_add, div_lt_iff₀ ht00]; linarith
    have hl : (1 + δ) * t = 2 := by rw [hδ]; field_simp; ring
    obtain ⟨h₁, hh₁, H₂⟩ := exists_sim hD P hh 0 (show 0 < 1 + δ by linarith)
    obtain ⟨h₂, hh₂, H₃⟩ := exists_sim hD P hh e1 hδ0
    have H₄ := hcont t ht0 htN
    rw [← ST.map_eq_normLGFLaw le_rfl hh₁] at H₄
    have hK' : P {ω | (K : ℝ≥0∞) < G (ofPlane D (h₂ ω)).toExtMetric 2 e1} ≤ ENNReal.ofReal ζ := by
      refine le_trans ?_ hK
      rw [← ST.map_eq_normLGFLaw le_rfl hh₂]
      exact Measure.le_map_apply hh₂.1.measurable.aemeasurable {g | (K : ℝ≥0∞) < G (ofPlane D g).toExtMetric 2 e1}
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add (hsph δ hδ0 (hδlt.le.trans ((min_le_left _ _).trans (min_le_right _ _)))) hK'))
    filter_upwards [H₂, H₃, ae_of_ae_map hh₁.1.measurable.aemeasurable H₄] with ω h2 h3 h4 hω
    by_contra hno
    have hno1 : |sphereAvg (h ω) δ e1| ≤ q / 2 * -Real.log δ := not_lt.1 fun h => hno (Or.inl h)
    have hno2 : G (ofPlane D (h₂ ω)).toExtMetric 2 e1 ≤ K := not_lt.1 fun h => hno (Or.inr h)
    have h5 := cont_scale (F := (ofPlane D (h ω)).toExtMetric) (F' := (ofPlane D (h₁ ω)).toExtMetric) (by linarith) (by positivity) h2 ht00 hl h4
    have h6 := near_scale (F := (ofPlane D (h ω)).toExtMetric) (F' := (ofPlane D (h₂ ω)).toExtMetric) hδ0 (hδlt.le.trans hδ₀4) (by positivity) h3
    set ρ := NonposCharge.intDist (ofPlane D (h ω)).toExtMetric (obox 0 (3 / 2)) ((1 + δ) • e1) e1 with hρ
    have h7 : ρ ≤ ENNReal.ofReal (η / 2) := by
      refine (h6.trans (mul_le_mul_right hno2 _)).trans ?_
      rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg K)) (H₁ ⟨hδ0, hδlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩ : δ ^ (ψ * q / 2) * K < η / 2).le)
      rw [Real.rpow_def_of_pos hδ0, Real.rpow_def_of_pos hδ0, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hno1) hψ0.le
      linarith
    have h8 : upB (ofPlane D (h ω)).toExtMetric 2 e1 ≤ loA (ofPlane D (h ω)).toExtMetric 2 e1 + ENNReal.ofReal η := by
      refine (upB_le e1 ((1 + δ) • e1)).trans ((add_le_add (h5.trans (loA_le ((1 + δ) • e1) e1)) le_rfl).trans ?_)
      rw [NonposCharge.Proofs.Bind.intDist_comm _ _ e1, add_assoc, ← hρ, show η = η / 2 + η / 2 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add le_rfl (add_le_add h7 h7)
    exact absurd h8 (not_le.2 hω)
  have key2 : ∀ η : ℝ, 0 < η → ∀ᵐ ω ∂P, upB (ofPlane D (h ω)).toExtMetric 2 e1 ≤ loA (ofPlane D (h ω)).toExtMetric 2 e1 + ENNReal.ofReal η := fun η hη => by
    rw [ae_iff]
    simp only [not_le]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ζ hζ _ => ?_) bot_le
    refine (key η hη (ζ / 2) (by positivity)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal, zero_add]
  filter_upwards [ae_all_iff.2 fun n : ℕ => key2 (1 / ((n : ℝ) + 1)) (by positivity)] with ω hω
  have h1 : Tendsto (fun n : ℕ => loA (ofPlane D (h ω)).toExtMetric 2 e1 + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (loA (ofPlane D (h ω)).toExtMetric 2 e1 + ENNReal.ofReal 0)) :=
    tendsto_const_nhds.add (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [ENNReal.ofReal_zero, add_zero] at h1
  exact ge_of_tendsto' h1 hω

end

end AlmostSureLFPP.Pdh
