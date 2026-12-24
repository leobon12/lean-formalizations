import StrongConfluence.SucProb
import StrongConfluence.MnyScales
import StrongConfluence.DtpDefs
import StrongConfluence.DetArc

/-!
# The successful shells, part (c), (d): successful shells at many scales

* `stage_grid` (c): shells `z + r·(z_j + 2^{-j}A(a,b))` with the deterministic grid centres `z_j = Mny.siteS c₀ m j x`; `stage` and `stage_nested` (the hypothesis of the deterministic half): the same with centres near every point `x` of the box.
  The constant `C` of the bound depends on the box (in units of `r`) only, not on the field, `z`, `r`, `m`. The success constant depends on the power `A` only, not on the box.
* `enclosed` (c, last sentence): one success constant for all points of `ℝ^d`.
* `large_grid`, `large_centre`, `large_frequently` (d): scales `2^j`.

In every statement the success constant may be replaced by a larger one; so finitely many of these statements hold with a common constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric hiding Test
open NonposCharge
open AllChargeCovariance hiding intDist
open NonposCharge.Proofs (supD supD_le_iff supD_nonneg)
open StrongConfluence.Nrm StrongConfluence.Tkt
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace StrongConfluence.Suc

variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- The shell event at the centre `w` and the scale `s`, in the form which `MnyScales` takes -/
theorem event (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {a b c₀ K p : ℝ} (hc : c₀ < a)
    (hK : ENNReal.ofReal p ≤ pS ξ ρ D a b K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) (w : Space d) {s : ℝ} (hs : 0 < s) :
    Mny.IsLocal P h (shl w s ((a + c₀) / 2) (b + 1)) {ω | ShSucc (nrm ξ ρ D (h ω)).toExtMetric w s a b K} ∧ ENNReal.ofReal p ≤ P {ω | ShSucc (nrm ξ ρ D (h ω)).toExtMetric w s a b K} :=
  ⟨isLocal_shSucc hd hD hh (isOpen_shl _ _ _ _) w s a b K (cshl_subset_shl w hs (by linarith) (by linarith)), by rwa [prob_shSucc hd hD hh w hs]⟩

/-! ### (c) -/

open Classical in
/-- **The successful shells, part (c), with the grid centres.** -/
theorem stage_grid (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {a b c₀ δ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < a) (hab : a < b) (hb : b ≤ a + 1) (hδ : 0 < δ) (A : ℝ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ), 0 < r → ∀ K, K₀ ≤ K → ∀ m : ℕ,
      P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, (1 - δ) * (m + 1) ≤
        (((Finset.Icc m (2 * m)).filter fun j => ShSucc (nrm ξ ρ D (h ω)).toExtMetric (z + r • Mny.siteS c₀ m j x) (r * (2⁻¹ : ℝ) ^ j) a b K).card : ℝ)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * m))) := by
  obtain ⟨p₀, -, h1, H⟩ := Mny.small_scales (d := d) (by omega) (a := (a + c₀) / 2) (b := b + 1) (by linarith) hc₀ (by linarith) hδ A
  obtain ⟨K₀, hK₀, h2⟩ := exists_const hd hξ hD (hc₀.trans hc) hab hb h1
  refine ⟨K₀, hK₀, fun R hR => ?_⟩
  obtain ⟨C, hC, H⟩ := H R hR
  refine ⟨C, hC, fun {Ω _} P _ h hh z r hr K hK m => ?_⟩
  have hl := (isPinned_loc hh hr z).field
  have h3 := H P (fun ω => loc (h ω) r z) (Pin.field_iff.1 hl) (fun w j => {ω | ShSucc (nrm ξ ρ D (loc (h ω) r z)).toExtMetric w ((2⁻¹ : ℝ) ^ j) a b K}) m
    fun j _ w _ => event hd hD hc (h2 K hK) hl w (by positivity)
  refine (measure_mono_ae ?_).trans h3
  filter_upwards [shSucc_loc hd hD hh z hr] with ω hω
  intro h4 h5
  refine h4 fun x hx => ?_
  have h6 := h5 x hx
  simp only [hω]
  exact h6

/-- distances in the coordinates `z + r·` -/
theorem supD_sim (z u v : Space d) {r : ℝ} (hr : 0 < r) : supD (z + r • u) (z + r • v) = r * supD u v := by
  have e : (fun i => (z + r • v) i - (z + r • u) i) = r • fun i => v i - u i := by
    funext i; simp only [PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [supD, e, norm_smul, Real.norm_of_nonneg hr.le]; rfl

/-- a good scale `j` for the point `x`, in units of `r`: a successful shell of radius `r2^{-j}` with centre within `r2^{-j}/100` of `x` -/
def GoodAt (E : ExtMetric (Space d)) (r K : ℝ) (m : ℕ) (n : ℝ) (x : Space d) : Prop :=
  ∃ (J : Finset ℕ) (g : ℕ → Space d), J ⊆ Finset.Icc m (2 * m) ∧ n ≤ J.card ∧ ∀ j ∈ J, supD (g j) x ≤ r * (1 / 2) ^ j / 100 ∧ ShSucc E (g j) (r * (1 / 2) ^ j) 1 2 K

/-- from the grid to all points of the box `z + r·B̄_R` -/
theorem good_of_grid {E : ExtMetric (Space d)} {z : Space d} {r R K n : ℝ} (hr : 0 < r) {m : ℕ}
    (h : ∀ x ∈ cbox (0 : Space d) R, ∃ J ⊆ Finset.Icc m (2 * m), n ≤ (J.card : ℝ) ∧ ∀ j ∈ J, ShSucc E (z + r • Mny.siteS (1 / 100) m j x) (r * (2⁻¹ : ℝ) ^ j) 1 2 K) :
    ∀ x ∈ cbox z (r * R), GoodAt E r K m n x := fun x hx => by
  obtain ⟨y, rfl⟩ : ∃ y, z + r • y = x := ⟨_, sim_surj hr z x⟩
  have hy : y ∈ cbox (0 : Space d) R := by
    have h1 := cbox_sim (z := z) (w := 0) (x := y) (s := R) hr
    rw [smul_zero, add_zero] at h1
    exact h1.1 hx
  obtain ⟨J, hJ, hn, hS⟩ := h y hy
  refine ⟨J, fun j => z + r • Mny.siteS (1 / 100) m j y, hJ, hn, fun j hj => ⟨?_, by simpa only [one_div] using hS j hj⟩⟩
  have h2 := Mny.supD_siteS (c₀ := 1 / 100) (by norm_num) (Finset.mem_Icc.1 (hJ hj)).2 y
  rw [supD_sim _ _ _ hr, one_div (2 : ℝ)]
  calc r * supD (Mny.siteS (1 / 100) m j y) y ≤ r * (1 / 100 * (2⁻¹ : ℝ) ^ j) := mul_le_mul_of_nonneg_left h2 hr.le
    _ = r * (2⁻¹ : ℝ) ^ j / 100 := by ring

/-- **The successful shells, part (c)** (`δ = 1/2`: at least `(m+1)/2` scales). With probability `≥ 1 - C 2^{-Am}` every point `x` of `z + r·B̄_R` has at least `(1-δ)(m+1)` indices `j ∈ [m,2m]` with a successful shell `z_j + r2^{-j}A(1,2)`, `|z_j - x| ≤ r2^{-j}/100`. -/
theorem stage (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ), 0 < r → ∀ K, K₀ ≤ K → ∀ m : ℕ,
      P {ω | ¬ ∀ x ∈ cbox z (r * R), GoodAt (nrm ξ ρ D (h ω)).toExtMetric r K m ((1 - δ) * (m + 1)) x} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * m))) := by
  classical
  obtain ⟨K₀, h0, H⟩ := stage_grid hd hξ hD (a := 1) (b := 2) (c₀ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ A
  refine ⟨K₀, h0, fun R hR => ?_⟩
  obtain ⟨C, hC, H⟩ := H R hR
  refine ⟨C, hC, fun {Ω _} P _ h hh z r hr K hK m => le_trans (measure_mono ?_) (H P h hh z r hr K hK m)⟩
  intro ω hω hg
  refine hω ?_
  exact good_of_grid hr fun x hx => ⟨_, Finset.filter_subset _ _, hg x hx, fun j hj => (Finset.mem_filter.1 hj).2⟩

theorem GoodAt.nested {E : ExtMetric (Space d)} {r K c : ℝ} {m : ℕ} {x : Space d} (hr : 0 ≤ r) (h : GoodAt E r K m (c * (m + 1)) x) (hc : 0 ≤ c) : Dtp.Nested E r K (c / 2) m x := by
  obtain ⟨J, g, h1, h2, h3⟩ := h
  exact Dtp.nested_of_scales hr h1 (by linarith) h3

/-- **The successful shells, part (c) as nested shells**: `Dtp.Nested` with density `1/4`. -/
theorem stage_nested (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (A : ℝ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ), 0 < r → ∀ K, K₀ ≤ K → ∀ m : ℕ,
      P {ω | ¬ ∀ x ∈ cbox z (r * R), Dtp.Nested (nrm ξ ρ D (h ω)).toExtMetric r K (1 / 4) m x} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * m))) := by
  obtain ⟨K₀, h0, H⟩ := stage hd hξ hD (δ := 1 / 2) (by norm_num) A
  refine ⟨K₀, h0, fun R hR => ?_⟩
  obtain ⟨C, hC, H⟩ := H R hR
  refine ⟨C, hC, fun {Ω _} P _ h hh z r hr K hK m => le_trans (measure_mono ?_) (H P h hh z r hr K hK m)⟩
  intro ω hω hg
  refine hω fun x hx => ?_
  have h1 := GoodAt.nested hr.le (hg x hx) (by norm_num)
  rwa [show (1 - 1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at h1

/-- **(c), almost surely**: one constant `K` for all boxes; in every box, for all large `m`. -/
theorem stage_ae (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ), 0 < r → ∀ K, K₀ ≤ K →
      ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x ∈ cbox z (r * R), GoodAt (nrm ξ ρ D (h ω)).toExtMetric r K m ((1 - δ) * (m + 1)) x := by
  obtain ⟨K₀, h0, H⟩ := stage hd hξ hD hδ 1
  refine ⟨K₀, h0, fun {Ω _} P _ h hh z r hr K hK => ae_all_iff.2 fun R => ?_⟩
  obtain ⟨C, hC, H⟩ := H R (Nat.cast_nonneg R)
  exact Mny.ae_eventually_of_le hC fun m => H P h hh z r hr K hK m

/-- **(c), last sentence**: almost surely every point of `ℝ^d` is enclosed by arbitrarily small successful shells `z + rA(1,2)`, `|z - x| ≤ r/100`, all with one constant `K`. -/
theorem enclosed (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ K, K₀ ≤ K →
      ∀ᵐ ω ∂P, ∀ (x : Space d) (ε : ℝ), 0 < ε → ∃ (z : Space d) (r : ℝ), 0 < r ∧ r < ε ∧ supD z x ≤ r / 100 ∧ ShSucc (nrm ξ ρ D (h ω)).toExtMetric z r 1 2 K := by
  obtain ⟨K₀, h0, H⟩ := stage_ae hd hξ hD (δ := 1 / 2) (by norm_num)
  refine ⟨K₀, h0, fun {Ω _} P _ h hh K hK => ?_⟩
  filter_upwards [H P h hh 0 1 one_pos K hK] with ω hω x ε hε
  obtain ⟨R, hR⟩ := exists_nat_ge (supD 0 x)
  have hx : x ∈ cbox (0 : Space d) (1 * R) := (supD_le_iff (by positivity)).1 (by rwa [one_mul])
  have hlim : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) ^ m < ε := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hε)
  obtain ⟨m, h1, h2⟩ := ((hω R).and hlim).exists
  obtain ⟨J, g, hJ, hn, hS⟩ := h1 x hx
  have hJ0 : J.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < J.card := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  obtain ⟨j, hj⟩ := hJ0
  obtain ⟨h3, h4⟩ := hS j hj
  rw [one_mul] at h3 h4
  exact ⟨g j, (1 / 2) ^ j, by positivity, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Icc.1 (hJ hj)).1).trans_lt h2, h3, h4⟩

/-- The predicate `Det.Enclosed` -/
theorem enclosed_det (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P) :
    ∀ᵐ ω ∂P, ∀ x, Det.Enclosed (nrm ξ ρ D (h ω)).toExtMetric x := by
  obtain ⟨K₀, h0, H⟩ := enclosed hd hξ hD
  filter_upwards [H P h hh K₀ le_rfl] with ω hω x U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hd0 : (0 : ℝ) ≤ √d := Real.sqrt_nonneg _
  obtain ⟨z, r, hr, hrε, hz, hS⟩ := hω x (ε / (4 * (√d + 1))) (by positivity)
  refine ⟨z, r, 1, 2, K₀, hr, one_pos, one_lt_two, (supD_le_iff (by linarith)).1 (by linarith), fun y hy => hball ?_, hS⟩
  have h1 : supD z y ≤ r * 2 := (supD_le_iff (by positivity)).2 hy
  have h2 := Mny.supD_triangle x z y
  rw [Mny.supD_comm x z] at h2
  have h3 := Mny.norm_le_supD x y
  have h4 : r * (4 * (√d + 1)) < ε := (lt_div_iff₀ (by positivity)).1 hrε
  rw [Metric.mem_ball, dist_eq_norm]
  have h5 : √d * supD x y ≤ √d * (r * 3) := mul_le_mul_of_nonneg_left (by linarith) hd0
  nlinarith

/-! ### (d) -/

open Classical in
/-- **The successful shells, part (d), all centres**: scales `2^j`; the shells `z_j + 2^jA(a,b)`, `z_j = Mny.siteL c₀ m j x`, `|z_j - x| ≤ c₀2^j`. -/
theorem large_grid (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {a b c₀ δ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < a) (hab : a < b) (hb : b ≤ a + 1) (hδ : 0 < δ) (A : ℝ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ), 0 < r → ∀ K, K₀ ≤ K → ∀ m : ℕ,
      P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, (1 - δ) * (m + 1) ≤
        (((Finset.Icc m (2 * m)).filter fun j => ShSucc (nrm ξ ρ D (h ω)).toExtMetric (z + r • Mny.siteL c₀ m j x) (r * (2 : ℝ) ^ j) a b K).card : ℝ)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * m))) := by
  obtain ⟨p₀, -, h1, H⟩ := Mny.large_scales (d := d) (by omega) (a := (a + c₀) / 2) (b := b + 1) (by linarith) hc₀ (by linarith) hδ A
  obtain ⟨K₀, hK₀, h2⟩ := exists_const hd hξ hD (hc₀.trans hc) hab hb h1
  refine ⟨K₀, hK₀, fun R hR => ?_⟩
  obtain ⟨C, hC, H⟩ := H R hR
  refine ⟨C, hC, fun {Ω _} P _ h hh z r hr K hK m => ?_⟩
  have hl := (isPinned_loc hh hr z).field
  have h3 := H P (fun ω => loc (h ω) r z) (Pin.field_iff.1 hl) (fun w j => {ω | ShSucc (nrm ξ ρ D (loc (h ω) r z)).toExtMetric w ((2 : ℝ) ^ j) a b K}) m
    fun j _ w _ => event hd hD hc (h2 K hK) hl w (by positivity)
  refine (measure_mono_ae ?_).trans h3
  filter_upwards [shSucc_loc hd hD hh z hr] with ω hω
  intro h4 h5
  refine h4 fun x hx => ?_
  have h6 := h5 x hx
  simp only [hω]
  exact h6

theorem siteL_zero (c₀ : ℝ) (m j : ℕ) : Mny.siteL c₀ m j (0 : Space d) = 0 := by
  have h : ∀ s : ℝ, Mny.rnd s (0 : Space d) = 0 := fun s => by ext i; simp [Mny.rnd]
  rw [Mny.siteL, Mny.site, h, h]

open Classical in
/-- **The successful shells, part (d), centre `z`**: almost surely, for all large `m`, at least `(1-δ)(m+1)` of the shells `z + 2^jA(1,2)`, `j ∈ [m,2m]`, are successful. -/
theorem large_centre (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (K : ℝ), K₀ ≤ K →
      ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, (1 - δ) * (m + 1) ≤ (((Finset.Icc m (2 * m)).filter fun j => ShSucc (nrm ξ ρ D (h ω)).toExtMetric z ((2 : ℝ) ^ j) 1 2 K).card : ℝ) := by
  obtain ⟨K₀, h0, H⟩ := large_grid hd hξ hD (a := 1) (b := 2) (c₀ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ 1
  obtain ⟨C, hC, H⟩ := H 0 le_rfl
  refine ⟨K₀, h0, fun {Ω _} P _ h hh z K hK => ?_⟩
  refine (Mny.ae_eventually_of_le hC fun m => H P h hh z 1 one_pos K hK m).mono fun ω hω => hω.mono fun m hm => ?_
  have h1 := hm 0 ((supD_le_iff le_rfl).1 (by simp [supD]; rfl))
  simpa only [siteL_zero, smul_zero, add_zero, one_mul] using h1

/-- **The successful shells, part (d)**: almost surely infinitely many of the disjoint shells `z + 2^jA(1,2)` are successful, all with one constant. -/
theorem large_frequently (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (K : ℝ), K₀ ≤ K →
      ∀ᵐ ω ∂P, ∃ᶠ j : ℕ in atTop, ShSucc (nrm ξ ρ D (h ω)).toExtMetric z ((2 : ℝ) ^ j) 1 2 K := by
  classical
  obtain ⟨K₀, h0, H⟩ := large_centre hd hξ hD (δ := 1 / 2) (by norm_num)
  refine ⟨K₀, h0, fun {Ω _} P _ h hh z K hK => (H P h hh z K hK).mono fun ω hω => frequently_atTop.2 fun N => ?_⟩
  obtain ⟨m, hm, hN⟩ := (hω.and (eventually_ge_atTop N)).exists
  obtain ⟨j, hj⟩ : ((Finset.Icc m (2 * m)).filter fun j => ShSucc (nrm ξ ρ D (h ω)).toExtMetric z ((2 : ℝ) ^ j) 1 2 K).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast lt_of_lt_of_le (show (0 : ℝ) < (1 - 1 / 2) * (m + 1) by positivity) hm
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
  exact ⟨j, hN.trans (Finset.mem_Icc.1 h1).1, h2⟩

/-- the open shells at two different scales are disjoint -/
theorem disjoint_scales (z : Space d) {i j : ℕ} (hij : i < j) : Disjoint (shl z ((2 : ℝ) ^ i) 1 2) (shl z ((2 : ℝ) ^ j) 1 2) :=
  disjoint_shl z (by rw [mul_one, ← pow_succ]; exact pow_le_pow_right₀ one_le_two hij)

end StrongConfluence.Suc
