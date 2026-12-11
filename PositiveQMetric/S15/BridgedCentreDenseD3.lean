import PositiveQMetric.S15.BridgedCentreDense

/-!
# PR-SV-15 round 4: the dense unit comparison of the field for `d = 3`

`CentreDenseFieldInput` (the one statement the paper omits in Lemma 13.14's all-point step) holds
for `d = 3` with site cell `9/16 · ρ_{k+1}/4`: the field event at level `k` is covered by the
annular event `⋃_z {θ < ξ(h_{ρ_{k+1}}(x) - h_t(z))}` (`z` in a countable dense subset of the cell,
`t = ρ_{k+1}/4`), of probability `≤ q₀` by S21's Gaussian tail, and Lemma 2.3 counts
(`dense_count_of_annular_cover`). So the general-dimension theorem specializes to `d = 3` with no
extra input (`i11_cappedSpanEnvelope_d3_of_denseField`), confirming that `CentreDenseFieldInput`
is exactly the missing step for `d ≥ 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Classical in
/-- **`CentreDenseFieldInput` for `d = 3`** (site cell `9/16 · ρ_{k+1}/4`, `0 ≤ Q`): the cover
argument of `i11_annularCover_of_centreUnit` for the field event itself (S21's Gaussian tail and
locality, a.s. continuity, density), then Lemma 2.3's count (`dense_count_of_annular_cover`). -/
theorem centreDenseField_d3 {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (hQ : 0 ≤ Assembly.Q p) :
    CentreDenseFieldInput (9 / 16) p.ξ.1 (Interfaces.i11Law p) id := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  obtain ⟨c₀, C₀, hc₀, hC₀, htail⟩ := s21_unit_level_tail p hQ
  have hsd0 : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  obtain ⟨q, hq, hcnt⟩ := dense_count_of_annular_cover (d := p.d) (by omega)
    (inner := 1 / 16384) (outer := 2 * (Real.sqrt p.d + 1)) (by norm_num) (by linarith)
    (2 * p.d * Real.log 64 + 1)
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set A₀ : ℝ := Real.sqrt (max (Real.log (C₀ / q) / c₀) 0) with hA₀
  have hA₀0 : 0 ≤ A₀ := Real.sqrt_nonneg _
  set θ : ℝ := p.ξ.1 * Assembly.Q p * Real.log 64 + 2 * p.ξ.1 * A₀ with hθ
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
  refine ⟨Real.exp θ, 1, Real.exp_pos _, zero_le_one, fun x ρ jtop hρ n => ?_⟩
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
  have hcover : ∀ᵐ g ∂(Interfaces.i11Law p), ∀ k, (∃ z : Space p.d,
      cubicalRadius (z - x) < 9 / 16 * (ρ (k + 1) / 4) ∧
      Real.exp θ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (id g) (ρ (k + 1) / 4) z) <
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (id g) (ρ (k + 1)) x)) → g ∈ E k := by
    filter_upwards [hYae, hh.ae_continuousOn_sphereAvg hd2] with g hgY hcont
    rintro k ⟨z, hz, hlt⟩
    rw [hq4] at hz hlt
    have hkey : θ < p.ξ.1 * (HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x -
        HigherDimLQGMetric.sphereAvg g (t k) z) := by
      rw [← Real.exp_add] at hlt
      have := Real.exp_lt_exp.mp hlt
      simp only [id] at this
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
  rw [one_mul]
  exact hcnt (Interfaces.i11Law p) id hh x ρ jtop hρ W' hW'ann E hEm hPE _ hcover n

/-- **The general-dimension theorem reproduces `d = 3`**: with `CentreDenseFieldInput` proved
(`centreDenseField_d3`), `i11_cappedSpanEnvelope_of_denseField` gives the capped span envelope for
`d = 3` from XFER-1, S21's sublevel locality, the annulus-box core moments and (13.2). -/
theorem i11_cappedSpanEnvelope_d3_of_denseField {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    (hsub : S21LocalSublevelInput p D) {κ : ℝ} (hκ : 0 < κ)
    (hm : AnnulusCoreMomentsInput p.ξ.1 cp κ (Interfaces.i11Law p) id
      (Interfaces.i11Metric D)) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH :=
  i11_cappedSpanEnvelope_of_denseField (by norm_num) (by norm_num) H hD hDpre hc0 hraw hsub hκ
    hm (centreDenseField_d3 hd3 H.hQ.le)

/-- **IF-11's pair, both orders, in every dimension**: the capped span envelopes of `D` and of `E`
with the bundle's common profile `c`, from XFER-1, S21's sublevel locality and the annulus-box core
moments of each rule, (13.2) for `c`, and the field's dense unit comparison
(`CentreDenseFieldInput`, proved for `d = 3` by `centreDenseField_d3`; the paper's gap for
`d ≥ 4`). -/
theorem i11_cappedSpanEnvelope_pair_of_denseField {p : Assembly.Parameters} {γ : ℝ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ ≤ 1) (H : Interfaces.XferS11Inputs p) {D E : Assembly.Rule p}
    (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    (hE : Assembly.Canonical p E) (hEpre : Assembly.PreStrong p E)
    {c : ℝ → ℝ} (hc0 : ∀ r, 0 ≤ c r) {ξ Q : ℝ} (hraw : RawProfileRatioInput c ξ Q)
    (hsubD : S21LocalSublevelInput p D) (hsubE : S21LocalSublevelInput p E)
    {κD κE : ℝ} (hκD : 0 < κD) (hκE : 0 < κE)
    (hmD : AnnulusCoreMomentsInput p.ξ.1 c κD (Interfaces.i11Law p) id (Interfaces.i11Metric D))
    (hmE : AnnulusCoreMomentsInput p.ξ.1 c κE (Interfaces.i11Law p) id (Interfaces.i11Metric E))
    (hdense : CentreDenseFieldInput γ p.ξ.1 (Interfaces.i11Law p) id) :
    ∃ AH₀ : ℝ, ∀ AUp ARev : ℝ, AH₀ ≤ AUp → AH₀ ≤ ARev →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
          (Interfaces.i11RawUnit p c) AUp ∧
        S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric E)
          (Interfaces.i11RawUnit p c) ARev := by
  obtain ⟨AD, hAD⟩ := i11_cappedSpanEnvelope_of_denseField hγ1 hγ2 H hD hDpre
    (fun r _ => hc0 r) hraw hsubD hκD hmD hdense
  obtain ⟨AE, hAE⟩ := i11_cappedSpanEnvelope_of_denseField hγ1 hγ2 H hE hEpre
    (fun r _ => hc0 r) hraw hsubE hκE hmE hdense
  exact ⟨max AD AE, fun AUp ARev h1 h2 =>
    ⟨hAD AUp ((le_max_left _ _).trans h1), hAE ARev ((le_max_right _ _).trans h2)⟩⟩

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.centreDenseField_d3
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_d3_of_denseField
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_pair_of_denseField
