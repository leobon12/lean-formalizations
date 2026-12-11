import PositiveQMetric.S21.UnitLowerAll
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.S15.Inputs
import PositiveQMetric.Interfaces.I11Close2
import PositiveQMetric.S18.T18PDc3c

/-!
# D3c-hlo: the lower unit range at the record's labels (input `hlo` of the heavy-bin count)

Target (finishing plan D3c, field 4): the hypothesis `hlo` of
`t18pdc3c_separatedHeavyBin_of_d3a` (`S18/T18PDc3c.lean`),
`ε^{B₀} S ≤ s_{64^{j+1}}(g)` with `S = i11RawUnit p c R 0` (D4-Ledger's macro unit) and
`s_r(z) = i11RawUnit p c r z`, holds at every label of the D3a geometry outside an event of small
probability. Paper: Proposition 13.31, text line 4421 (PDF p. 83): "The lower unit bound follows from
(13.2) and Gaussian maxima."

The label range is read off `T18PDc3aLabelAt` (`S18/T18PDc3a.lean`): `j + 1 ∈ scaleWin ε R`, i.e.
`ε²R ≤ 64^{j+1} ≤ εR (≤ R)`, and the site lies in `R ≤ |z|_∞ ≤ 2R`. The event below uses the
larger range `ε²R ≤ 64^{j+1} ≤ R`, `|z|_∞ ≤ 2R`.

* `t18pdc3c_sphereAvg_normalizedDilation`: almost surely, simultaneously at **all** radii and
  sites, `(T_R h)_r(z) = h_{Rr}(Rz) − h_R(0)` for the normalized dilation
  `T_R h = h(R·) − h_R(0)` (`s19NormalizedDilation`); from the fixed-point identity (ruling M17),
  a countable dense set and the a.s. continuity of sphere averages.
* `t18pdc3c_lower_range_R`: the Gaussian-maxima part at radius `R`, uniformly in `R`: S21's
  scale-one bound `s21_unit_lower_range_small_B` (sites `|z|_∞ ≤ 2`) moved to radius `R` along
  `T_R`, which preserves `normLGFLaw` (`s19_map_normalizedDilation`).
* `T18PDc3cProfileLowerRatio`: **the one named hypothesis**, the lower half of (13.2) at `η = 1`
  for the profile `c`; implied by `RawProfileRatioInput` (`_of_raw`) and by
  `S19RawScaleComparisonInput` (`_of_s19`).
* **`t18pdc3c_hlo_event`** (the target), with `B₀ = t18pdc3cB0 p = 2ξQ + ξ(2d+6) + 3`.
* `t18pdc3c_hlo_of_not_event`: outside the event, `hlo` of `t18pdc3c_separatedHeavyBin_of_d3a`
  holds verbatim for `s = fun r z => i11RawUnit p c r z g`, `S = i11RawUnit p c R 0 g`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-! ## The named hypothesis: the lower half of (13.2) -/

/-- **The lower half of (13.2) at `η = 1`** for a profile `c` (text lines 2767–2770):
`C⁻¹ (r/R)^{ξQ+1} ≤ c_r/c_R` for `0 < r ≤ R`. `I11RescalingProfile` carries no ratio bound;
this is the only input of `t18pdc3c_hlo_event` beyond it. -/
def T18PDc3cProfileLowerRatio (p : Parameters) (c : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ r R : ℝ, 0 < r → r ≤ R → C⁻¹ * (r / R) ^ (p.ξ.1 * Q p + 1) ≤ c r / c R

/-- (13.2) in S15's form gives the named hypothesis. -/
theorem t18pdc3cProfileLowerRatio_of_raw {p : Parameters} {c : ℝ → ℝ}
    (h : S15.RawProfileRatioInput c p.ξ.1 (Q p)) : T18PDc3cProfileLowerRatio p c := by
  obtain ⟨C, hC, hb⟩ := h 1 one_pos
  exact ⟨C, hC, fun r R hr hrR => (hb r R hr hrR).1⟩

/-- (13.2) in S19's form gives the named hypothesis. -/
theorem t18pdc3cProfileLowerRatio_of_s19 {p : Parameters} {c : ℝ → ℝ}
    (h : S19RawScaleComparisonInput c p.ξ.1 (Q p)) : T18PDc3cProfileLowerRatio p c := by
  obtain ⟨C, hC, hb⟩ := h 1 one_pos
  exact ⟨C, hC, fun r R hr hrR => (hb r R hr hrR).1⟩

/-- Non-vacuity: the exact power profile `c_r = r^{ξQ}` (the strong-metric profile, text line 2919)
satisfies the named hypothesis with `C = 1`. -/
theorem t18pdc3cProfileLowerRatio_rpow (p : Parameters) :
    T18PDc3cProfileLowerRatio p (fun r => r ^ (p.ξ.1 * Q p)) := by
  refine ⟨1, le_rfl, fun r R hr hrR => ?_⟩
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hq : 0 < r / R := div_pos hr hR
  rw [inv_one, one_mul, ← Real.div_rpow hr.le hR.le]
  exact Real.rpow_le_rpow_of_exponent_ge hq ((div_le_one hR).mpr hrR) (by linarith)

/-- The explicit exponent `B₀ = 2ξQ + ξ(2d+6) + 3`: `2(ξQ+1)` from (13.2) at `η = 1` over the
ratio range `r/R ≥ ε²`, `ξ(2d+6)` from the Gaussian maxima (S21), `1` to absorb `C⁻¹ ≥ ε`. -/
def t18pdc3cB0 (p : Parameters) : ℝ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) + 3

theorem t18pdc3cB0_nonneg (p : Parameters) (hQ : 0 ≤ Q p) : 0 ≤ t18pdc3cB0 p := by
  unfold t18pdc3cB0
  have := p.ξ.2
  positivity

/-! ## Sphere averages of the normalized dilation, at all radii and sites -/

/-- **The normalized dilation at all radii and sites**: almost surely, for every `r > 0` and
every `z`, `(T_R h)_r(z) = h_{Rr}(Rz) − h_R(0)`. -/
theorem t18pdc3c_sphereAvg_normalizedDilation (p : Parameters) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ g ∂normLGFLaw p.d, ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
      sphereAvg (s19NormalizedDilation p R g) r z =
        sphereAvg g (R * r) (R • z) - sphereAvg g R 0 := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hh := hnorm.1
  have hA := hh.affineComp hR 0
  obtain ⟨Dn, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ℝ × Space p.d)
  have hpt : ∀ᵐ g ∂normLGFLaw p.d, ∀ x ∈ Dn, 0 < x.1 →
      sphereAvg (affineComp R 0 g) x.1 x.2 = sphereAvg g (R * x.1) (R • x.2 + 0) := by
    rw [ae_ball_iff hDc]
    intro x _
    by_cases hx : 0 < x.1
    · filter_upwards [hh.ae_sphereAvg_affineComp hd2 hR 0 hx x.2] with g hg _
      exact hg
    · exact ae_of_all _ fun g h => absurd h hx
  filter_upwards [hpt, hh.ae_continuousOn_sphereAvg hd2, hA.ae_continuousOn_sphereAvg hd2]
    with g hg hc hcA
  have hT : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) := isOpen_Ioi.prod isOpen_univ
  have hmaps : MapsTo (fun x : ℝ × Space p.d => (R * x.1, R • x.2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) :=
    fun x hx => ⟨mul_pos hR hx.1, mem_univ _⟩
  have hcont : Continuous fun x : ℝ × Space p.d => (R * x.1, R • x.2) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_snd.const_smul R)
  have hc2 : ContinuousOn (fun x : ℝ × Space p.d => sphereAvg g (R * x.1) (R • x.2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) := by
    have h0 : ContinuousOn (fun q : ℝ × Space p.d => sphereAvg g q.1 q.2)
        (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) := hc.2
    exact ContinuousOn.comp (g := fun q : ℝ × Space p.d => sphereAvg g q.1 q.2)
      (f := fun x : ℝ × Space p.d => (R * x.1, R • x.2)) h0 hcont.continuousOn hmaps
  have hc1 : ContinuousOn (fun x : ℝ × Space p.d => sphereAvg (affineComp R 0 g) x.1 x.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) :=
    hcA.2
  have heq : EqOn (fun x : ℝ × Space p.d => sphereAvg (affineComp R 0 g) x.1 x.2)
      (fun x => sphereAvg g (R * x.1) (R • x.2)) (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) := by
    refine EqOn.of_subset_closure (s := (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) ∩ Dn) ?_ hc1 hc2
      inter_subset_left (hDd.open_subset_closure_inter hT)
    intro x hx
    have h := hg x hx.2 hx.1.1
    rw [add_zero] at h
    exact h
  intro r hr z
  have hmem : ((r, z) : ℝ × Space p.d) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d)) :=
    Set.mk_mem_prod hr (mem_univ z)
  have h1 := heq hmem
  dsimp only at h1
  have hconv : Tendsto (sphereAvgSeq (affineComp R 0 g) r z) atTop
      (𝓝 (sphereAvg (affineComp R 0 g) r z)) := hcA.1 r hr z
  have h2 := sphereAvg_addConst_of_tendsto (by omega) hconv (-sphereAvg g R 0)
  unfold s19NormalizedDilation
  rw [h2, h1]
  ring

/-! ## The Gaussian-maxima part at radius `R` -/

/-- **The lower unit range at radius `R`, uniformly in `R`** (Gaussian maxima): for every `η > 0`
there is `ε₀ ∈ (0, 1/2]` such that for `0 < ε < ε₀` and every `R > 0`, with probability at most `η`
some radius `r ∈ [ε²R, R]` and site `|z|_∞ ≤ 2R` have
`e^{ξ h_r(z)} < ε^{ξ(2d+6)} e^{ξ h_R(0)}`. -/
theorem t18pdc3c_lower_range_R (p : Parameters) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ R : ℝ, 0 < R →
        normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 * R ≤ r ∧ r ≤ R ∧ ∃ z : Space p.d,
            cubicalRadius z ≤ 2 * R ∧
            Real.exp (p.ξ.1 * sphereAvg g r z) <
              ε ^ (p.ξ.1 * (2 * p.d + 6)) * Real.exp (p.ξ.1 * sphereAvg g R 0)} ≤
          ENNReal.ofReal η := by
  intro η hη
  obtain ⟨ε₀, hε₀, H⟩ := s21_unit_lower_range_small_B p (B := 2) (by norm_num) η hη
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), min_le_right _ _, fun ε hε hεε R hR => ?_⟩
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set μ := normLGFLaw p.d with hμ
  set Bad1 : Set (Distribution p.d) := {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d,
      cubicalRadius z ≤ 2 ∧
      s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g}
    with hBad1
  have hstep : μ {g | ∃ r : ℝ, ε ^ 2 * R ≤ r ∧ r ≤ R ∧ ∃ z : Space p.d,
        cubicalRadius z ≤ 2 * R ∧
        Real.exp (p.ξ.1 * sphereAvg g r z) <
          ε ^ (p.ξ.1 * (2 * p.d + 6)) * Real.exp (p.ξ.1 * sphereAvg g R 0)} ≤
      μ (s19NormalizedDilation p R ⁻¹' Bad1) := by
    refine measure_mono_ae ?_
    filter_upwards [t18pdc3c_sphereAvg_normalizedDilation p hR] with g hg
    rintro ⟨r, hr1, hr2, z, hz, hlt⟩
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
    have hrR : 0 < r / R := div_pos hr0 hR
    -- the two sphere averages of the normalized field
    have e1 : sphereAvg (s19NormalizedDilation p R g) (r / R) (R⁻¹ • z) =
        sphereAvg g r z - sphereAvg g R 0 := by
      rw [hg (r / R) hrR (R⁻¹ • z), mul_div_cancel₀ r hR.ne', smul_smul,
        mul_inv_cancel₀ hR.ne', one_smul]
    have e0 : sphereAvg (s19NormalizedDilation p R g) 1 0 = 0 := by
      rw [hg 1 one_pos 0, mul_one, smul_zero, sub_self]
    refine ⟨r / R, ?_, ?_, R⁻¹ • z, ?_, ?_⟩
    · rw [le_div_iff₀ hR]; exact hr1
    · rw [div_le_one hR]; exact hr2
    · rw [i11_cubicalRadius_smul, abs_of_pos (inv_pos.mpr hR)]
      rw [inv_mul_le_iff₀ hR]
      linarith
    · simp only [s21Unit, abs_of_pos hrR, abs_one, Real.one_rpow, e1, e0, mul_zero,
        Real.exp_zero, mul_one]
      have hpow : 0 < (r / R) ^ (p.ξ.1 * Q p) := Real.rpow_pos_of_pos hrR _
      refine mul_lt_mul_of_pos_left ?_ hpow
      have hE : 0 < Real.exp (p.ξ.1 * sphereAvg g R 0) := Real.exp_pos _
      rw [mul_sub, Real.exp_sub, div_lt_iff₀ hE]
      exact hlt
  calc _ ≤ μ (s19NormalizedDilation p R ⁻¹' Bad1) := hstep
    _ ≤ μ Bad1 := s21_measure_le_of_preimage μ (s19_measurable_normalizedDilation p R)
        (s19_map_normalizedDilation p hR) Bad1
    _ ≤ ENNReal.ofReal η := H ε hε (lt_of_lt_of_le hεε (min_le_left _ _))

/-! ## The target: the lower unit range at the record's labels -/

/-- The event on which `hlo` can fail: some label of the range `|z|_∞ ≤ 2R`,
`ε²R ≤ 64^{j+1} ≤ R` has `i11RawUnit p c (64^{j+1}) z g < ε^{B₀} · i11RawUnit p c R 0 g`. -/
def t18pdc3cLoEvent (p : Parameters) (c : ℝ → ℝ) (B₀ ε R : ℝ) : Set (Distribution p.d) :=
  {g | ∃ z : Space p.d, ∃ j : ℤ, cubicalRadius z ≤ 2 * R ∧
    (ε ^ 2 * R ≤ (64 : ℝ) ^ (j + 1) ∧ (64 : ℝ) ^ (j + 1) ≤ R) ∧
    i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z g < ε ^ B₀ * i11RawUnit p c R 0 g}

/-- **D3c-hlo: the lower unit range at the record's labels** (Proposition 13.31, text line 4421:
"(13.2) and Gaussian maxima"). For a rescaling profile `c` with the lower half of (13.2)
(`T18PDc3cProfileLowerRatio`, the one named hypothesis) and `B₀ = t18pdc3cB0 p = 2ξQ + ξ(2d+6) + 3`:
for every `η > 0` there is `ε₀ > 0` such that for `0 < ε < ε₀` and every `R > 0`, with probability
at most `η` some site `|z|_∞ ≤ 2R` and level `ε²R ≤ 64^{j+1} ≤ R` have
`i11RawUnit p c (64^{j+1}) z g < ε^{B₀} · i11RawUnit p c R 0 g`. -/
theorem t18pdc3c_hlo_event (p : Parameters) (hQ : 0 ≤ Q p) {E : Rule p} {c : ℝ → ℝ}
    (hprof : I11RescalingProfile p E c) (hratio : T18PDc3cProfileLowerRatio p c) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ R : ℝ, 0 < R →
      i11Law p {g | ∃ z : Space p.d, ∃ j : ℤ, cubicalRadius z ≤ 2 * R ∧
          (ε ^ 2 * R ≤ (64 : ℝ) ^ (j + 1) ∧ (64 : ℝ) ^ (j + 1) ≤ R) ∧
          i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z g < ε ^ t18pdc3cB0 p * i11RawUnit p c R 0 g} ≤
        ENNReal.ofReal η := by
  intro η hη
  obtain ⟨C, hC1, hC⟩ := hratio
  obtain ⟨ε₀, hε₀, hε₀2, H⟩ := t18pdc3c_lower_range_R p η hη
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  refine ⟨min ε₀ C⁻¹, lt_min hε₀ (inv_pos.mpr hC0), fun ε hε hεε R hR => ?_⟩
  have hεε₀ : ε < ε₀ := lt_of_lt_of_le hεε (min_le_left _ _)
  have hεC : ε ≤ C⁻¹ := (lt_of_lt_of_le hεε (min_le_right _ _)).le
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hκ : 0 ≤ p.ξ.1 * Q p + 1 := by have := mul_nonneg hξ.le hQ; linarith
  refine le_trans (measure_mono ?_) (H ε hε hεε₀ R hR)
  rintro g ⟨z, j, hz, ⟨hj1, hj2⟩, hlt⟩
  refine ⟨(64 : ℝ) ^ (j + 1), hj1, hj2, z, hz, ?_⟩
  by_contra hge'
  have hge := le_of_not_gt hge'
  set r : ℝ := (64 : ℝ) ^ (j + 1) with hr
  have hr0 : 0 < r := zpow_pos (by norm_num) _
  have hcR : 0 < c R := (hprof R hR).1
  set a := Real.exp (p.ξ.1 * sphereAvg g r z) with ha
  set b := Real.exp (p.ξ.1 * sphereAvg g R 0) with hb
  have hb0 : 0 < b := Real.exp_pos _
  -- the profile ratio over the window
  have hratio' : C⁻¹ * (r / R) ^ (p.ξ.1 * Q p + 1) * c R ≤ c r := by
    have := hC r R hr0 hj2
    rwa [le_div_iff₀ hcR] at this
  have hpow : ε ^ (2 * (p.ξ.1 * Q p + 1)) ≤ (r / R) ^ (p.ξ.1 * Q p + 1) := by
    rw [Real.rpow_mul hε.le, show ε ^ (2 : ℝ) = ε ^ 2 by norm_cast]
    exact Real.rpow_le_rpow (by positivity) (by rw [le_div_iff₀ hR]; exact hj1) hκ
  have hcr : ε * ε ^ (2 * (p.ξ.1 * Q p + 1)) * c R ≤ c r := by
    refine le_trans ?_ hratio'
    gcongr
  have hB : ε ^ t18pdc3cB0 p =
      ε * ε ^ (2 * (p.ξ.1 * Q p + 1)) * ε ^ (p.ξ.1 * (2 * p.d + 6)) := by
    rw [show t18pdc3cB0 p = 1 + 2 * (p.ξ.1 * Q p + 1) + p.ξ.1 * (2 * p.d + 6) by
      unfold t18pdc3cB0; ring, Real.rpow_add hε, Real.rpow_add hε, Real.rpow_one]
  have hfin : ε ^ t18pdc3cB0 p * i11RawUnit p c R 0 g ≤ i11RawUnit p c r z g := by
    simp only [i11RawUnit]
    rw [← ha, ← hb, hB]
    calc ε * ε ^ (2 * (p.ξ.1 * Q p + 1)) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * (c R * b)
        = (ε * ε ^ (2 * (p.ξ.1 * Q p + 1)) * c R) * (ε ^ (p.ξ.1 * (2 * p.d + 6)) * b) := by ring
      _ ≤ c r * a := by
          apply mul_le_mul hcr hge (by positivity)
          exact le_trans (by positivity) hcr
  exact absurd hlt (not_lt.mpr hfin)

/-- The target with the event named (`t18pdc3cLoEvent`). -/
theorem t18pdc3c_hlo_event' (p : Parameters) (hQ : 0 ≤ Q p) {E : Rule p} {c : ℝ → ℝ}
    (hprof : I11RescalingProfile p E c) (hratio : T18PDc3cProfileLowerRatio p c) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ R : ℝ, 0 < R →
      i11Law p (t18pdc3cLoEvent p c (t18pdc3cB0 p) ε R) ≤ ENNReal.ofReal η :=
  t18pdc3c_hlo_event p hQ hprof hratio

/-- The target in the record's `.real` form (as in `hEx`/`hbadW` of `S18PairPredecessorDataRPdC`). -/
theorem t18pdc3c_hlo_event_real (p : Parameters) (hQ : 0 ≤ Q p) {E : Rule p} {c : ℝ → ℝ}
    (hprof : I11RescalingProfile p E c) (hratio : T18PDc3cProfileLowerRatio p c) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18pdc3cLoEvent p c (t18pdc3cB0 p) ε R) ≤ η := by
  intro η hη
  obtain ⟨ε₀, hε₀, H⟩ := t18pdc3c_hlo_event' p hQ hprof hratio η hη
  exact ⟨ε₀, hε₀, fun ε hε hεε R hR => by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hη.le (H ε hε hεε R hR)⟩

/-- **Consumption by the heavy-bin count.** Outside `t18pdc3cLoEvent p c B₀ ε R` (and `ε ≤ 1`),
the hypothesis `hlo` of `t18pdc3c_separatedHeavyBin_of_d3a` holds verbatim for the unit field
`s = fun r z => i11RawUnit p c r z g` and the macro unit `S = i11RawUnit p c R 0 g`: every D3a label
`(j, z)` has `j + 1 ∈ scaleWin ε R` (so `ε²R ≤ 64^{j+1} ≤ εR ≤ R`) and `|z|_∞ ≤ 2R`. -/
theorem t18pdc3c_hlo_of_not_event (p : Parameters) (c : ℝ → ℝ) {B₀ ε R : ℝ} (hε1 : ε ≤ 1)
    (hR : 0 < R) {g : Distribution p.d} (hg : g ∉ t18pdc3cLoEvent p c B₀ ε R)
    (A : ExtMetric (Space p.d)) (Work : Space p.d → ℤ → Prop)
    (gOf : ℤ → Space p.d → Space p.d) (G : Set ℤ) (aH AH Cw bw r₀ L u v : ℝ) (N n : ℕ)
    (P : ℝ → Space p.d) :
    ∀ t j z, T18PDc3aLabelAt A (fun r z => i11RawUnit p c r z g) Work gOf G aH AH ε R Cw bw r₀
        N n P L u v t j z →
      ε ^ B₀ * i11RawUnit p c R 0 g ≤ i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z g := by
  intro t j z hL
  obtain ⟨⟨-, hj1, -⟩, -, -, -, -, -, -, hz2, -⟩ := hL
  by_contra h'
  have h := lt_of_not_ge h'
  have hεR : ε * R ≤ R := by nlinarith
  exact hg ⟨z, j, hz2, ⟨hj1.1, hj1.2.trans hεR⟩, h⟩

/-- **`hlo` for the heavy-bin count, packaged**: with `B₀ = t18pdc3cB0 p`, for `η > 0` there is
`ε₀ ∈ (0, 1]` such that for `0 < ε < ε₀` and `R > 0`, outside an event of `i11Law`-probability
`≤ η` (independent of the path, the working events and the label data), `hlo` of
`t18pdc3c_separatedHeavyBin_of_d3a` holds for every D3a label. -/
theorem t18pdc3c_hlo_ready (p : Parameters) (hQ : 0 ≤ Q p) {E : Rule p} {c : ℝ → ℝ}
    (hprof : I11RescalingProfile p E c) (hratio : T18PDc3cProfileLowerRatio p c) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ R : ℝ, 0 < R →
      i11Law p (t18pdc3cLoEvent p c (t18pdc3cB0 p) ε R) ≤ ENNReal.ofReal η ∧
      ∀ g ∉ t18pdc3cLoEvent p c (t18pdc3cB0 p) ε R,
        ∀ (A : ExtMetric (Space p.d)) (Work : Space p.d → ℤ → Prop)
          (gOf : ℤ → Space p.d → Space p.d) (G : Set ℤ) (aH AH Cw bw r₀ L u v : ℝ) (N n : ℕ)
          (P : ℝ → Space p.d),
        ∀ t j z, T18PDc3aLabelAt A (fun r z => i11RawUnit p c r z g) Work gOf G aH AH ε R Cw bw
            r₀ N n P L u v t j z →
          ε ^ t18pdc3cB0 p * i11RawUnit p c R 0 g ≤ i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z g := by
  intro η hη
  obtain ⟨ε₀, hε₀, H⟩ := t18pdc3c_hlo_event' p hQ hprof hratio η hη
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, min_le_right _ _, fun ε hε hεε R hR => ⟨?_, ?_⟩⟩
  · exact H ε hε (lt_of_lt_of_le hεε (min_le_left _ _)) R hR
  · intro g hg A Work gOf G aH AH Cw bw r₀ L u v N n P
    exact t18pdc3c_hlo_of_not_event p c (lt_of_lt_of_le hεε (min_le_right _ _)).le hR hg A Work
      gOf G aH AH Cw bw r₀ L u v N n P

end PositiveQMetric

#print axioms PositiveQMetric.t18pdc3cProfileLowerRatio_of_raw
#print axioms PositiveQMetric.t18pdc3cProfileLowerRatio_of_s19
#print axioms PositiveQMetric.t18pdc3cProfileLowerRatio_rpow
#print axioms PositiveQMetric.t18pdc3cB0_nonneg
#print axioms PositiveQMetric.t18pdc3c_sphereAvg_normalizedDilation
#print axioms PositiveQMetric.t18pdc3c_lower_range_R
#print axioms PositiveQMetric.t18pdc3c_hlo_event
#print axioms PositiveQMetric.t18pdc3c_hlo_event'
#print axioms PositiveQMetric.t18pdc3c_hlo_event_real
#print axioms PositiveQMetric.t18pdc3c_hlo_of_not_event
#print axioms PositiveQMetric.t18pdc3c_hlo_ready
