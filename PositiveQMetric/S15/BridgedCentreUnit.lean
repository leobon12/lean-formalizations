import PositiveQMetric.S15.BridgedUnitCover
import PositiveQMetric.S21.UnitDecouple
import PositiveQMetric.S21.UnitLevel

/-!
# PR-SV-15 round 4: the unit cover for centre units (`d ≤ 3`)

`AnnularCoverDataInput` asks, at each chain level, for an event of the field on an annulus about
the centre, of probability `≤ q`, that a.s. contains the failure of the comparison
`v_{k+1} ≤ Ku s_{ρ_{k+1}/4}(z)` on the cell `|z - x|_∞ < 9/16 · ρ_{k+1}/4`. This file proves it
for the canonical metric's raw units `s_r(z) = c_r e^{ξ h_r(z)}` (`Interfaces.i11RawUnit`) when
the centre unit is the paper's: `v_{k+1} ≤ Kv c_k e^{ξ avg_k}` with `avg_k = h_{ρ_{k+1}}(x)` a.s. and
a bounded profile ratio `c_k ≤ Kc c_{ρ_{k+1}/4}` (the core normalizer at most a constant times the
site profile, a factor `4` in scale).

* `CentreUnitDataInput ξ0 cp`: `AnnularChainDataInput` without the dense comparison, plus `ξ = ξ0`,
  the profile ratio, `avg_k = h_{ρ_{k+1}}(x)` a.s. and `v_{k+1} ≤ Kv c_k e^{ξ avg_k}`.
* **`i11_annularCover_of_centreUnit`** (`d ≤ 3`, `0 ≤ Q`): `CentreUnitDataInput` gives
  `AnnularCoverDataInput (9/16) (1/16384) (2(√d+1))`. The level event is the countable union over a
  dense set of sites of `{θ < ξ Y_z}`, `Y_z` the local version of `h_{ρ_{k+1}}(x) - h_t(z)` on
  `ann(x, t/64, 8t)`, `t = ρ_{k+1}/4` (S21's `s21_sphereAvg_sub_local₂`; the sites' spheres stay in the
  annulus because the cell has Euclidean radius `< 63/64·t` for `d ≤ 3`). Its probability is
  bounded by S21's Gaussian supremum tail `s21_unit_level_tail`; the a.s. cover uses a.s. continuity
  of sphere averages.
* **`i11_cappedSpanEnvelope_of_centreUnitData`**: Lemma 13.14 in SV-18.5's capped form for a
  canonical rule from XFER-1 and `CentreUnitDataInput` (`d ≤ 3`, `0 ≤ Q`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

open Classical in
/-- **SV-15.15's data with the paper's centre units** (constants as in `AnnularChainDataInput`;
`Kc` bounds the ratio of the core normalizer `c_k` to the site profile `cp(ρ_{k+1}/4)`, `Kv` the
centre unit by `c_k e^{ξ avg_k}`). -/
def CentreUnitDataInput (ξ0 : ℝ) (cp : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) {S : Type*} [MeasurableSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞) : Prop :=
  ∃ Kc Kv : ℝ, 0 < Kc ∧ 0 < Kv ∧
  ∀ ℓ : ℕ, 0 < ℓ → ∃ κV : ℝ, ∀ a : ℝ, 0 < a →
  ∃ ε : ℝ, 0 ≤ ε ∧ ε / (1 + ε) ≤ Real.exp (-a) ∧
  ∃ M₁ Mt : ℝ≥0∞, M₁ < ∞ ∧ Mt < ∞ ∧
  ∀ Lcap ρm : ℝ, 0 < ρm → ∃ Cinit : ℝ≥0∞, Cinit < ∞ ∧
  ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
    (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
    Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 → ρm * Rr / 128 < Real.sqrt d * ρ 0 + ρ 0 →
    (∀ y ∉ cappedConstraint (0 : Space d) Rr, ρm * Rr / 2 ≤ dist x y) →
    ∃ (ξ : ℝ) (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ) (U W : ℕ → Set (Space d)) (F : ℕ → Ω → S)
      (Yret : ℕ → Ω → ℝ≥0∞) (R : ℕ → Ω → ℝ) (A₀ : Ω → ℝ) (v : ℕ → Ω → ℝ),
      -- buffers: the metric buffer inside the constraint (the centre has clearance, so every
      -- annulus of the chain lies in the constraint), the σ-field buffer annular
      (∀ k, U k ⊆ cappedConstraint (0 : Space d) Rr) ∧
      (∀ k, annulusBox x (ρ (k + 1)) (ρ k) ⊆ U k) ∧
      (∀ k, W k ⊆ HigherDimLQGMetric.ann x ((1 / 128 : ℝ) * ρ k)
        ((2 * (Real.sqrt d + 1)) * ρ k)) ∧
      -- §12: the local Borel rule
      (∀ k, Measurable[restrictionSigma h (W k)] (F k)) ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ y ∈ annulusBox x (ρ (k + 1)) (ρ k),
        ∀ z ∈ annulusBox x (ρ (k + 1)) (ρ k),
          ev (F k ω) y z = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) *
            localRho (A ω) (U k) y z) ∧
      -- §10 / (13.1): retained cores and their moments
      (∀ k, 0 < c k) ∧ (∀ k, AEMeasurable (Yret k) P) ∧
      (∀ k, ∀ᵐ ω ∂P, localCoreExcess (localRho (A ω) (U k))
        (annulusBox x (ρ (k + 1)) (ρ k))
        (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
        (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ (1 : ℝ) ∂P ≤ M₁) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂P ≤ Mt) ∧
      -- §2: Gaussian ratios of the centre units, annular
      (∀ k, Measurable (R k)) ∧ (∀ k ω, 0 < R k ω) ∧
      (∀ k, Measurable[restrictionSigma h (W k)]
        (fun ω => Real.log (R (k + 1) ω) + Real.log 2)) ∧
      (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * 3 *
          max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂P ≤
        ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * κV))) ∧
      -- the centre units and the initial envelope
      (∀ k ω, 0 ≤ v k ω) ∧ (∀ k ω, c k * Real.exp (ξ * avg k ω) ≤ v (k + 1) ω) ∧
      (∀ k ω, v k ω ≤ v (k + 1) ω * R (k + 1) ω) ∧
      Measurable A₀ ∧ (∀ ω, 0 ≤ A₀ ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂P ≤ Cinit) ∧
      (∀ ω, Lcap * s Rr 0 ω ≤ v 0 ω * A₀ ω) ∧
      -- the centre units: the average at radius `ρ_{k+1}` about the centre, the profile ratio
      ξ = ξ0 ∧ (∀ k, c k ≤ Kc * cp (ρ (k + 1) / 4)) ∧
      (∀ k, avg k =ᵐ[P] fun ω => HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x) ∧
      (∀ k ω, v (k + 1) ω ≤ Kv * (c k * Real.exp (ξ * avg k ω)))

/-- The annulus is monotone in its radii. -/
theorem ann_subset_ann {x : Space d} {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    HigherDimLQGMetric.ann x a b ⊆ HigherDimLQGMetric.ann x a' b' :=
  fun _ hy => ⟨lt_of_le_of_lt ha hy.1, lt_of_lt_of_le hy.2 hb⟩

open Classical in
/-- **The unit cover for the paper's centre units** (`d ≤ 3`): centre units
`v_{k+1} ≤ Kv c_k e^{ξ h_{ρ_{k+1}}(x)}` with `c_k ≤ Kc c_{ρ_{k+1}/4}` give, for every `q > 0`, a
comparison constant `Ku` and annular events of probability `≤ q` covering the failures of
`v_{k+1} ≤ Ku s_{ρ_{k+1}/4}(z)` on the cells `|z - x|_∞ < 9/16 · ρ_{k+1}/4`. -/
theorem i11_annularCover_of_centreUnit {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (hQ : 0 ≤ Assembly.Q p) (D : Assembly.Rule p) (cp : ℝ → ℝ)
    {S : Type*} [MeasurableSpace S] (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hdata : CentreUnitDataInput p.ξ.1 cp (Interfaces.i11Law p) id (Interfaces.i11Metric D)
      (Interfaces.i11RawUnit p cp) ev) :
    AnnularCoverDataInput (9 / 16) (1 / 16384) (2 * (Real.sqrt p.d + 1)) (Interfaces.i11Law p) id
      (Interfaces.i11Metric D) (Interfaces.i11RawUnit p cp) ev := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  obtain ⟨c₀, C₀, hc₀, hC₀, htail⟩ := s21_unit_level_tail p hQ
  obtain ⟨Kc, Kv, hKc, hKv, hdata⟩ := hdata
  have hξ : 0 < p.ξ.1 := p.ξ.2
  intro q hq
  set A₀ : ℝ := Real.sqrt (max (Real.log (C₀ / q) / c₀) 0) with hA₀
  have hA₀0 : 0 ≤ A₀ := Real.sqrt_nonneg _
  set θ : ℝ := p.ξ.1 * Assembly.Q p * Real.log 64 + 2 * p.ξ.1 * A₀ with hθ
  set Ku : ℝ := Kv * Kc * Real.exp θ with hKu
  set Λ : ℝ := Real.exp (θ + p.ξ.1 * Assembly.Q p * Real.log 4) with hΛ
  have hΛ0 : 0 < Λ := Real.exp_pos _
  have hlog4 : Real.log 64 + Real.log 4 = Real.log 256 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlogΛ : p.ξ.1 * Assembly.Q p * Real.log 256 ≤ Real.log Λ := by
    rw [hΛ, Real.log_exp, hθ, ← hlog4]
    nlinarith
  have hAeq : (Real.log Λ - p.ξ.1 * Assembly.Q p * Real.log 256) / (2 * p.ξ.1) = A₀ := by
    rw [hΛ, Real.log_exp, hθ, ← hlog4]
    field_simp
    ring
  have hqbound : C₀ * Real.exp (-c₀ * A₀ ^ 2) ≤ q := by
    have hsq : A₀ ^ 2 = max (Real.log (C₀ / q) / c₀) 0 := Real.sq_sqrt (le_max_right _ _)
    have h1 : Real.log (C₀ / q) ≤ c₀ * A₀ ^ 2 := by
      rw [hsq]
      have := le_max_left (Real.log (C₀ / q) / c₀) 0
      rw [div_le_iff₀ hc₀] at this
      linarith
    have h2 : Real.exp (-c₀ * A₀ ^ 2) ≤ q / C₀ := by
      rw [← Real.exp_log (div_pos hq hC₀)]
      apply Real.exp_le_exp.mpr
      have : Real.log (q / C₀) = -Real.log (C₀ / q) := by
        rw [← Real.log_inv, inv_div]
      rw [this]; linarith
    calc C₀ * Real.exp (-c₀ * A₀ ^ 2) ≤ C₀ * (q / C₀) := mul_le_mul_of_nonneg_left h2 hC₀.le
      _ = q := by field_simp
  refine ⟨Ku, by positivity, fun ℓ hℓ => ?_⟩
  obtain ⟨κV, hdata⟩ := hdata ℓ hℓ
  refine ⟨κV, fun a ha => ?_⟩
  obtain ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, hdata⟩ := hdata a ha
  refine ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, fun Lcap ρm hρm => ?_⟩
  obtain ⟨Cinit, hCinit, hdata⟩ := hdata Lcap ρm hρm
  refine ⟨Cinit, hCinit, fun Rr hRr x ρ jtop hρ hmarg hlow hcl => ?_⟩
  obtain ⟨ξ, avg, c, U, W, F, Yret, R, A0, v, hUK, hKU, hWann, hF, hloc, hc, hYretm, hdom,
    hret1, hretM, hRm, hR0, hVlocal, hgauss, hv0, hvu, hvR, hA0m, hA00, hinit, htop,
    hξeq, hprof, havg, hvup⟩ := hdata Rr hRr x ρ jtop hρ hmarg hlow hcl
  subst hξeq
  -- the scales: `t_k = ρ_{k+1}/4 = 64^{j_k}`, `ρ_{k+1} = 4 t_k`, `ρ_k = 256 t_k`
  set j : ℕ → ℤ := fun k => jtop - ((k : ℤ) + 1) with hjdef
  set t : ℕ → ℝ := fun k => (64 : ℝ) ^ j k with htdef
  have ht0 : ∀ k, 0 < t k := fun k => zpow_pos (by norm_num) _
  have hρ1 : ∀ k, ρ (k + 1) = 4 * t k := by
    intro k; rw [hρ]; simp only [htdef, hjdef]; push_cast; ring_nf
  have hρ0 : ∀ k, ρ k = 256 * t k := by
    intro k
    rw [hρ]
    simp only [htdef, hjdef]
    have : jtop - (k : ℤ) = (jtop - ((k : ℤ) + 1)) + 1 := by ring
    rw [this, zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]
    ring
  have hq4 : ∀ k, ρ (k + 1) / 4 = t k := fun k => by rw [hρ1]; ring
  -- the local annuli and the dense sites
  set W' : ℕ → Set (Space p.d) := fun k => HigherDimLQGMetric.ann x (t k / 64) (8 * t k)
    with hW'def
  have hW'ann : ∀ k, W' k ⊆ HigherDimLQGMetric.ann x ((1 / 16384 : ℝ) * ρ k)
      ((2 * (Real.sqrt p.d + 1)) * ρ k) := by
    intro k
    refine ann_subset_ann (by rw [hρ0]; linarith [ht0 k]) ?_
    rw [hρ0]
    have hs := Real.sqrt_nonneg (p.d : ℝ)
    nlinarith [ht0 k]
  let J : ℕ → TopologicalSpace.Opens (Space p.d) := fun k =>
    ⟨W' k, HigherDimLQGMetric.isOpen_ann _ _ _⟩
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense (Space p.d)
  let Z : ℕ → Type := fun k => {z : Space p.d // z ∈ D₀ ∧ cubicalRadius (z - x) < 9 / 16 * t k}
  have hZc : ∀ k, Countable (Z k) := fun k =>
    (hD₀c.mono (fun z (hz : z ∈ D₀ ∧ cubicalRadius (z - x) < 9 / 16 * t k) => hz.1)).to_subtype
  have hsphx : ∀ k, Metric.sphere x (ρ (k + 1)) ⊆ (J k : Set (Space p.d)) := by
    intro k
    refine s21_sphere_subset_ann x ?_ ?_ <;> rw [hρ1] <;> linarith [ht0 k]
  have hsphz : ∀ k (z : Space p.d), cubicalRadius (z - x) < 9 / 16 * t k →
      Metric.sphere z (t k) ⊆ (J k : Set (Space p.d)) := by
    intro k z hzc y hy
    have hz := s21_norm_lt_of_cubical_d3 hd3 hzc
    have hy' : ‖y - z‖ = t k := by rw [← dist_eq_norm]; exact hy
    have h1 : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := by
      calc ‖y - x‖ = ‖(y - z) + (z - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - z‖ + ‖z - x‖ := norm_add_le _ _
    have h2 : ‖y - z‖ ≤ ‖y - x‖ + ‖z - x‖ := by
      calc ‖y - z‖ = ‖(y - x) - (z - x)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
    have hz0 : 0 ≤ ‖z - x‖ := norm_nonneg _
    have htk := ht0 k
    exact ⟨by linarith, by linarith⟩
  have hρ1pos : ∀ k, 0 < ρ (k + 1) := fun k => by rw [hρ1]; linarith [ht0 k]
  choose Y hYm hYeq using fun (k : ℕ) (z : Z k) =>
    s21_sphereAvg_sub_local₂ hd2 hh (J k) x (z : Space p.d) (hρ1pos k) (ht0 k) (hsphx k)
      (hsphz k z z.2.2)
  set E : ℕ → Set (Distribution p.d) := fun k =>
    ⋃ z : Z k, {g | θ < p.ξ.1 * Y k z g} with hEdef
  have hEm : ∀ k, MeasurableSet[restrictionSigma id (W' k)] (E k) := by
    intro k
    have := hZc k
    exact MeasurableSet.iUnion fun z => measurableSet_lt measurable_const
      (measurable_const.mul (hYm k z))
  have hYae : ∀ᵐ g ∂(Interfaces.i11Law p), ∀ k (z : Z k),
      Y k z g = HigherDimLQGMetric.sphereAvg (id g) (ρ (k + 1)) x -
        HigherDimLQGMetric.sphereAvg (id g) (t k) (z : Space p.d) := by
    refine ae_all_iff.mpr fun k => ?_
    have := hZc k
    exact ae_all_iff.mpr fun z => hYeq k z
  -- the level probabilities
  have hPE : ∀ k, Interfaces.i11Law p (E k) ≤ ENNReal.ofReal q := by
    intro k
    have hr4 : 4 * (64 : ℝ) ^ j k ≤ ρ (k + 1) := by rw [hρ1]
    have hr256 : ρ (k + 1) ≤ 256 * (64 : ℝ) ^ j k := by
      rw [hρ1]; have := ht0 k; simp only [htdef] at this ⊢; linarith
    refine (measure_mono_ae ?_).trans ((htail (j k) x (ρ (k + 1)) Λ hΛ0 hr4 hr256 hlogΛ).trans ?_)
    · filter_upwards [hYae] with g hg
      intro hgE
      obtain ⟨z, hz⟩ := mem_iUnion.mp hgE
      have hz' : θ < p.ξ.1 * Y k z g := hz
      intro hall
      have hle := hall (z : Space p.d) (lt_of_lt_of_le z.2.2 (by
        have := ht0 k; simp only [htdef] at this ⊢; linarith))
      have hlt : Λ * s21Unit p ((64 : ℝ) ^ j k) (z : Space p.d) g < s21Unit p (ρ (k + 1)) x g := by
        rw [s21_unit_lt_iff p hΛ0 (ht0 k) (hρ1pos k) (z : Space p.d) x g]
        have hlogr : Real.log (ρ (k + 1)) - Real.log ((64 : ℝ) ^ j k) = Real.log 4 := by
          rw [hρ1, Real.log_mul (by norm_num) (ht0 k).ne']
          simp only [htdef]; ring
        rw [hlogr, hΛ, Real.log_exp]
        have := hg k z
        simp only [id] at this
        rw [this] at hz'
        simp only [htdef] at hz'
        linarith
      linarith
    · rw [hAeq]
      exact ENNReal.ofReal_le_ofReal hqbound
  -- the a.s. cover
  have hcover : ∀ᵐ g ∂(Interfaces.i11Law p), ∀ k, (¬ ∀ z : Space p.d,
      cubicalRadius (z - x) < 9 / 16 * (ρ (k + 1) / 4) →
        v (k + 1) g ≤ Ku * Interfaces.i11RawUnit p cp (ρ (k + 1) / 4) z g) → g ∈ E k := by
    filter_upwards [ae_all_iff.mpr havg, hYae, hh.ae_continuousOn_sphereAvg hd2]
      with g hgavg hgY hcont
    intro k hfail
    push Not at hfail
    obtain ⟨z, hz, hlt⟩ := hfail
    rw [hq4] at hz hlt
    simp only [Interfaces.i11RawUnit] at hlt
    have hcpt : 0 < cp (t k) := by
      have h1 := hc k
      have h2 := hprof k
      rw [hq4] at h2
      by_contra hneg
      push Not at hneg
      nlinarith
    have hkey : θ < p.ξ.1 * (HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x -
        HigherDimLQGMetric.sphereAvg g (t k) z) := by
      have hpos : 0 < Kv * Kc * cp (t k) := by positivity
      have hav : avg k g = HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x := by
        have := hgavg k; simpa only [id] using this
      have h2 := hprof k
      rw [hq4] at h2
      have hchain : Kv * Kc * cp (t k) *
          Real.exp (θ + p.ξ.1 * HigherDimLQGMetric.sphereAvg g (t k) z) <
          Kv * Kc * cp (t k) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x) := by
        calc Kv * Kc * cp (t k) * Real.exp (θ + p.ξ.1 * HigherDimLQGMetric.sphereAvg g (t k) z)
            = Ku * (cp (t k) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g (t k) z)) := by
              rw [hKu, Real.exp_add]; ring
          _ < v (k + 1) g := hlt
          _ ≤ Kv * (c k * Real.exp (p.ξ.1 * avg k g)) := hvup k g
          _ ≤ Kv * ((Kc * cp (t k)) * Real.exp (p.ξ.1 * avg k g)) := by
              gcongr
          _ = Kv * Kc * cp (t k) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x) := by
              rw [hav]; ring
      have := Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hchain hpos.le)
      linarith
    have hzc : Continuous fun w : Space p.d => HigherDimLQGMetric.sphereAvg g (t k) w := by
      have h2 : Continuous ((fun r : ℝ × Space p.d =>
          HigherDimLQGMetric.sphereAvg (id g) r.1 r.2) ∘ fun w : Space p.d => (t k, w)) :=
        hcont.2.comp_continuous (continuous_const.prodMk continuous_id)
          (fun w => Set.mk_mem_prod (mem_Ioi.mpr (ht0 k)) (mem_univ _))
      simpa only [Function.comp_def, id] using h2
    have hO : IsOpen {w : Space p.d | cubicalRadius (w - x) < 9 / 16 * t k ∧
        θ < p.ξ.1 * (HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x -
          HigherDimLQGMetric.sphereAvg g (t k) w)} :=
      (isOpen_lt (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
        continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.mul (continuous_const.sub hzc)))
    obtain ⟨w, hwD, hwO⟩ := hD₀d.exists_mem_open hO ⟨z, hz, hkey⟩
    refine mem_iUnion.mpr ⟨⟨w, hwD, hwO.1⟩, ?_⟩
    show θ < p.ξ.1 * Y k ⟨w, hwD, hwO.1⟩ g
    rw [hgY k ⟨w, hwD, hwO.1⟩]
    simpa only [id] using hwO.2
  exact ⟨p.ξ.1, avg, c, U, W, F, Yret, R, A0, v, E, W', hUK, hKU, hWann, hF, hloc, hc, hYretm,
    hdom, hret1, hretM, hRm, hR0, hVlocal, hgauss, hv0, hvu, hvR, hA0m, hA00, hinit, htop,
    hW'ann, hEm, hPE, hcover⟩

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, from the paper's centre units**
(`d ≤ 3`, `0 ≤ Q`): XFER-1 and `CentreUnitDataInput` (local rule, annular cores and moments,
centre-unit ratios, initial envelope, profile ratio). -/
theorem i11_cappedSpanEnvelope_of_centreUnitData {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (hQ : 0 ≤ Assembly.Q p) (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hdata : CentreUnitDataInput p.ξ.1 cp (Interfaces.i11Law p) id (Interfaces.i11Metric D)
      (Interfaces.i11RawUnit p cp) ev) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH :=
  i11_cappedSpanEnvelope_of_coverData H hD hDpre hc0 ev hev
    (i11_annularCover_of_centreUnit hd3 hQ D cp ev hdata)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.ann_subset_ann
#print axioms PositiveQMetric.S15.i11_annularCover_of_centreUnit
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_centreUnitData
