import ThickPoints.NjGrid
import ThickPoints.NjPath
import ThickPoints.HaField

/-!
# S4 and S5

* `main_S4`: from `RT1.StF8as` (Lemma 2.1, almost sure form).
* `main_S5`: from `X.StS2` (small annuli with rational centres) and `RT1.StF10a` (thick sets through the bands).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst)

namespace ThickPoints.Nj

variable {d : ℕ}

/-! ### S4 -/

/-- `√((n+1) log(n+2)) = o(n log 2)`. -/
theorem eventually_error_le (C : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, C * √((n + 1) * Real.log (n + 2)) ≤ η * (n * Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let δ : ℝ := (η * Real.log 2 / (2 * (|C| + 1))) ^ 2
  have hδ : 0 < δ := by positivity
  have h2 := h1.eventually (Real.isLittleO_log_id_atTop.bound hδ)
  filter_upwards [h2, eventually_ge_atTop 2] with n hn hn2
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h3 : Real.log (n + 2) ≤ δ * (n + 2) := by
    have := (le_abs_self _).trans hn
    simpa [abs_of_pos (by linarith : (0 : ℝ) < n + 2)] using this
  have h4 : √((n + 1) * Real.log (n + 2)) ≤ η * Real.log 2 / (2 * (|C| + 1)) * (2 * n) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow]
    calc ((n : ℝ) + 1) * Real.log (n + 2) ≤ (n + 1) * (δ * (n + 2)) := by gcongr
      _ = δ * ((n + 1) * (n + 2)) := by ring
      _ ≤ δ * (2 * n) ^ 2 := by gcongr; nlinarith
  calc C * √((n + 1) * Real.log (n + 2)) ≤ (|C| + 1) * (η * Real.log 2 / (2 * (|C| + 1)) * (2 * n)) :=
        mul_le_mul ((le_abs_self C).trans (by linarith)) h4 (Real.sqrt_nonneg _) (by positivity)
    _ = η * (n * Real.log 2) := by field_simp

section AlmostSure
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} {H : ℕ → Space d → Ω → ℝ}

/-- **Almost surely `H_n ≤ c t_n` on `∂Q_2` for large `n`**, for `c > √(2(d-1))`. -/
theorem ae_eventually_sphere (h8 : RT1.StF8as) (hd : 1 ≤ d) (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) {c : ℝ} (hc : √(2 * ((d : ℝ) - 1)) < c) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x ∈ frontier (cube (d := d) 2), H n x ω ≤ c * (n * Real.log 2) := by
  obtain ⟨c', hc', hcc⟩ := exists_between hc
  obtain ⟨R, hR⟩ := (ST.isCompact_cube (d := d) 2).isBounded.exists_norm_le
  obtain ⟨R', hR'⟩ := exists_nat_ge R
  filter_upwards [h8 K hK P W H ⟨hW, hH⟩, ae_eventually_grid hd hK hW hH hc'] with ω h1 h2
  obtain ⟨C, hC⟩ := h1 R' d
  filter_upwards [h2, eventually_error_le C (sub_pos.2 hcc)] with n h3 h4 x hx
  obtain ⟨z, hz, hxz⟩ := exists_grid_near n hx
  have hx2 : x ∈ cube (d := d) 2 := ((ST.mem_frontier_cube two_pos).1 hx).1
  have hdn : (d : ℝ) ≤ ((n : ℝ) + 2) ^ d := by
    have h5 : d ≤ (n + 2) ^ d := (Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_left (by omega) d)
    exact_mod_cast h5
  have h6 := (hC n x ((hR x hx2).trans hR')).2 (gridPt n z) (hxz.trans (mul_le_mul_of_nonneg_right hdn (by positivity)))
  have h7 := h3 z hz
  have h8 := le_abs_self (H n x ω - H n (gridPt n z) ω)
  linarith

/-- **Almost surely `A_n ≤ c t_n` for large `n`**, for `c > √(2(d-1))`; no slope is assumed to exist. -/
theorem ae_eventually_annularHeight (h8 : RT1.StF8as) (hd : 1 ≤ d) (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) {c : ℝ}
    (hc : √(2 * ((d : ℝ) - 1)) < c) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, annularHeight (fun x => H n x ω) ≤ c * (n * Real.log 2) := by
  filter_upwards [ae_eventually_sphere h8 hd hK hW hH hc] with ω hω
  filter_upwards [hω] with n hn
  exact (ST.annularHeight_le_iff hd ((hH n).continuous ω)).2 fun Q hQ => (ST.height_le ((hH n).continuous ω) Q 1).trans (hn _ hQ.2.2)

end AlmostSure

/-- S4 for every `d ≥ 1`. -/
theorem slope_le (h8 : RT1.StF8as) (hd : 1 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a) : a ≤ √(2 * ((d : ℝ) - 1)) := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  have := hW.isProbabilityMeasure
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨ω, h1, h2⟩ := ((ha _ W H hW hH).and (ae_eventually_annularHeight h8 hd hK hW hH hc)).exists
  refine le_of_tendsto h1 ?_
  filter_upwards [h2, eventually_gt_atTop 0] with n hn hn0
  exact (div_le_iff₀ (mul_pos (Nat.cast_pos.2 hn0) (Real.log_pos one_lt_two))).2 hn

/-- **S4.** -/
theorem main_S4 (h8 : RT1.StF8as) : X.StS4 := fun _ _ hd hK ha => slope_le h8 (by omega) hK ha

/-! ### S5 -/

/-- S5 for the bands. -/
theorem ae_bands_dim (h2 : X.StS2) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, ∀ b > a, ∀ T : Set (Space d), (∀ x ∈ T, ∃ M : ℕ, ∀ n ≥ M, b * (n * Real.log 2) ≤ H n x ω) → coveringDim T ≤ 0 := by
  filter_upwards [h2 K a hd hK ha P W H hW hH] with ω hω b hb T hT
  exact coveringDim_le_zero_of_slopes (H := fun n x => H n x ω) (fun n => (hH n).continuous ω) hω hb hT

/-- S5 for the field: the law `normLGFLaw d`, and every log field on every probability space. All levels `β > a` and all subsets at once. -/
theorem ae_field_dim (h2 : X.StS2) (h10 : RT1.StF10a) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a) (ρ : SmoothDensity d) :
    (∀ᵐ h ∂normLGFLaw d, ∀ β > a, ∀ T ⊆ thick ρ h β, coveringDim T ≤ 0) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}, IsLogField h P → ∀ᵐ ω ∂P, ∀ β > a, ∀ T ⊆ thick ρ (h ω) β, coveringDim T ≤ 0 := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  have := hW.isProbabilityMeasure
  obtain ⟨h, hh, hρ⟩ := h10 K AffineIsometry.id hK (by omega) _ W H ⟨hW, hH⟩
  refine Ha.ae_every_field hd hh (Φ := fun g => ∀ β > a, ∀ T ⊆ thick ρ g β, coveringDim T ≤ 0) (fun g c hg β hβ T hT => hg β hβ T (by rwa [ST.thick_addConst])) ?_
  filter_upwards [hρ ρ, ae_bands_dim h2 hd hK ha hW hH] with ω h1 h3 β hβ T hT
  obtain ⟨b, hab, hbβ⟩ := exists_between hβ
  refine h3 b hab T fun x hx => ?_
  have h4 := (EReal.coe_lt_coe_iff.2 hbβ).trans_le ((h1 β x).1 (hT hx))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf h4)
  refine ⟨M + 1, fun n hn => ?_⟩
  have h5 := EReal.coe_lt_coe_iff.1 (hM n (by omega))
  exact ((lt_div_iff₀ (mul_pos (Nat.cast_pos.2 (by omega)) (Real.log_pos one_lt_two))).1 h5).le

/-- **S5.** -/
theorem main_S5 (h2 : X.StS2) (h10 : RT1.StF10a) : X.StS5 := fun _ _ hd hK ha =>
  ⟨fun _ _ _ hW hH => ae_bands_dim h2 hd hK ha hW hH, fun ρ => (ae_field_dim.{0} h2 h10 hd hK ha ρ).1.mono fun _ hh β hβ => hh β hβ _ subset_rfl⟩

end ThickPoints.Nj
