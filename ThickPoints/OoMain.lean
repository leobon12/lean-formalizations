import ThickPoints.OoInsert
import ThickPoints.DfMain
import ThickPoints.DgMain
import ThickPoints.StatementCheckCont

/-!
# D11 and D12

* `ae_ae_hasSlope`: almost surely, at almost every point of the chaos of parameter `b`, `(g ∗ ρ_ε)(x)/log(1/ε) → b`, as a limit. `main_D11 : RT5.StD11` (the lower limit).
* `main_D12 : RT5.StD12`: `d - α²/2 ≤ dimH (T_α ∩ U)` for all `0 ≤ α < √(2d)` and all nonempty open `U` at once. `ae_le_dimH_limit`: the same for the smaller sets of the points where
  the quotient has a limit `≥ α`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric hiding Test
open HigherDimLQGMetric (normLGFLaw normLGFLaw_spec DistRd)
open LBMHigherDim (canonGMC gmcWeight)
open GMCTilings.Normalizer (insF)
open scoped ENNReal

namespace ThickPoints.Oo

variable {d : ℕ}

/-! ### Measurability -/

/-- `HasSlope` with countably many conditions. -/
theorem hasSlope_iff (ρ : SmoothDensity d) (g : Distribution d) (x : Space d) (b : ℝ) :
    HasSlope ρ g x b ↔ ∀ k : ℕ, ∃ m : ℕ, ∀ q : ℚ, ∀ hq : 0 < (q : ℝ), (q : ℝ) < 1 / ((m : ℝ) + 1) →
      |smoothed ρ ⟨q, hq⟩ g x / Real.log (1 / (q : ℝ)) - b| ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · intro h k
    obtain ⟨δ, hδ, H⟩ := ST.eventually_smallScales.1 (Metric.tendsto_nhds.1 h (1 / ((k : ℝ) + 1)) (by positivity))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun q hq hqm => ?_⟩
    have := H ⟨q, hq⟩ (hqm.trans hm)
    rw [Real.dist_eq] at this
    exact this.le
  · intro h
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    obtain ⟨m, hm⟩ := h k
    have hδ : 0 < min (1 / ((m : ℝ) + 1)) 1 := lt_min (by positivity) one_pos
    refine ST.eventually_smallScales.2 ⟨_, hδ, fun ε hε => lt_of_le_of_lt ?_ hk⟩
    rw [Real.dist_eq]
    -- the quotient is continuous on `(0,1)`, and the rational numbers are dense
    have hε0 : 0 < ε.1 := ε.2
    have hcl : ε.1 ∈ closure (Ioo 0 (min (1 / ((m : ℝ) + 1)) 1) ∩ range ((↑) : ℚ → ℝ)) :=
      (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo ⟨hε0, hε⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
    have hc : Continuous fun e : Scale => smoothed ρ e g x := (ST.continuous_smoothed ρ g).comp (continuous_id.prodMk continuous_const)
    have hlim' : Tendsto (fun n => (⟨u n, (hu n).1.1⟩ : Scale)) atTop (𝓝 ε) := tendsto_subtype_rng.2 hlim
    have hl0 : Real.log (1 / ε.1) ≠ 0 := (Real.log_pos ((one_lt_div hε0).2 (hε.trans_le (min_le_right _ _)))).ne'
    have h1 : Tendsto (fun n => Real.log (1 / u n)) atTop (𝓝 (Real.log (1 / ε.1))) := by
      have hne : (1 / ε.1) ≠ 0 := (one_div_pos.2 hε0).ne'
      exact (tendsto_const_nhds.div hlim hε0.ne').log hne
    refine le_of_tendsto ((((hc.tendsto ε).comp hlim').div h1 hl0).sub_const b).abs (Eventually.of_forall fun n => ?_)
    obtain ⟨⟨h0, h2⟩, q, hq⟩ := hu n
    have h3 := hm q (by rw [hq]; exact h0) (by rw [hq]; exact h2.trans_le (min_le_left _ _))
    simp only [hq] at h3
    exact h3

theorem measurable_smoothed_pair (ρ : SmoothDensity d) (ε : Scale) : Measurable fun p : DistRd d × Space d => smoothed ρ ε p.1 p.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) (g : DistRd d) => smoothed ρ ε g x)
    (fun g => (ST.continuous_smoothed ρ g).comp (continuous_const.prodMk continuous_id)) (fun x => ST.measurable_smoothed ρ ε x)).comp measurable_swap

theorem measurableSet_hasSlope (ρ : SmoothDensity d) (b : ℝ) : MeasurableSet {p : DistRd d × Space d | HasSlope ρ p.1 p.2 b} := by
  simp only [hasSlope_iff]
  refine measurableSet_setOfPred.2 (Measurable.forall fun k => Measurable.exists fun m => Measurable.forall fun q => Measurable.forall fun hq => Measurable.imp measurable_const ?_)
  exact measurableSet_setOfPred.1 (measurableSet_le ((((measurable_smoothed_pair ρ ⟨q, hq⟩).div_const _).sub_const b).abs) measurable_const)

/-! ### D11 -/

/-- **D11, as a limit.** -/
theorem ae_ae_hasSlope (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb2 : b < √(2 * d)) (ρ : SmoothDensity d) :
    ∀ᵐ g ∂normLGFLaw d, ∀ᵐ x ∂(canonGMC b g), HasSlope ρ g x b := by
  have hsq := Dg.sq_lt_of_lt_sqrt hb hb2
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  set B : Set (DistRd d × Space d) := {p | HasSlope ρ p.1 p.2 b}ᶜ
  have hB : MeasurableSet B := (measurableSet_hasSlope ρ b).compl
  have hF : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hB
  have key := LBMHigherDim.lintegral_canonGMC_rooted hd (LBMHigherDim.canonIsGMCOfInput_of_sq_lt_two_mul hd hb hsq)
    (ConformalDimension.Rooting.canonFirstMoment_of_sq_lt_two_mul hd hsq) hF
  have hz : ∀ z : Space d, ∫⁻ g, B.indicator (fun _ => (1 : ℝ≥0∞)) (g + insF b z, z) ∂normLGFLaw d = 0 := fun z => by
    rw [← lintegral_zero (μ := normLGFLaw d)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_hasSlope_zero hd ρ (h := id) (normLGFLaw_spec d hd).2.1 z] with g hg
    have h1 := hg.add_insF hd b
    rw [zero_add] at h1
    exact indicator_of_notMem (show (g + insF b z, z) ∉ B from fun hmem => hmem h1) _
  simp only [hz, mul_zero, lintegral_zero] at key
  have hm : Measurable fun g : DistRd d => ∫⁻ x, B.indicator (fun _ => (1 : ℝ≥0∞)) (g, x) ∂canonGMC b g := by
    have hk := hF.lintegral_kernel_prod_right' (κ := LBMHigherDim.canonKer (d := d) b)
    simpa only [LBMHigherDim.canonKer_apply hd] using hk
  filter_upwards [(lintegral_eq_zero_iff hm).1 key] with g hg
  have h1 := (lintegral_eq_zero_iff (hF.comp measurable_prodMk_left)).1 hg
  filter_upwards [h1] with x hx
  by_contra hcon
  have : B.indicator (fun _ => (1 : ℝ≥0∞)) (g, x) = 1 := indicator_of_mem (show (g, x) ∈ B from hcon) _
  exact one_ne_zero (this.symm.trans hx)

/-- **D11.** -/
theorem main_D11 : RT5.StD11 := by
  intro d hd b hb hb2 ρ
  filter_upwards [ae_ae_hasSlope hd hb hb2 ρ] with g hg
  filter_upwards [hg] with x hx using hx.slope_eq

/-! ### D12 -/

/-- **The lower bound in (1.3) for the points where the quotient has a limit** `b > α`; all `α`, `U` at once. -/
theorem ae_le_dimH_limit (hd : 2 ≤ d) (ρ : SmoothDensity d) : ∀ᵐ g ∂normLGFLaw d, ∀ α : ℝ, 0 ≤ α → α < √(2 * d) → ∀ U : Set (Space d), IsOpen U → U.Nonempty →
    ENNReal.ofReal (d - α ^ 2 / 2) ≤ dimH ({x | ∃ b : ℝ, α < b ∧ HasSlope ρ g x b} ∩ U) := by
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  have h1 : ∀ᵐ g ∂normLGFLaw d, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < √(2 * d) → (∀ᵐ x ∂canonGMC (q : ℝ) g, HasSlope ρ g x q) ∧
      (∀ s : ℝ, s < d - (q : ℝ) ^ 2 / 2 → ∀ᵐ x ∂canonGMC (q : ℝ) g, ∀ᶠ n : ℕ in atTop,
        canonGMC (q : ℝ) g (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)) ∧
      ∀ U : Set (Space d), IsOpen U → U.Nonempty → 0 < canonGMC (q : ℝ) g U := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < √(2 * d)
    · filter_upwards [ae_ae_hasSlope hd hq.1 hq.2 ρ, Dg.main_D9 d hd q hq.1 hq.2,
        ConformalDimension.Chaos.chaos_fullSupport hd hq.1 (Dg.sq_lt_of_lt_sqrt hq.1 hq.2) (h := id) (normLGFLaw_spec d hd).2.1] with g a1 a2 a3 _ _
      exact ⟨a1, a2, a3⟩
    · exact ae_of_all _ fun g a b => absurd ⟨a, b⟩ hq
  filter_upwards [h1] with g hg α hα hα2 U hU hne
  -- one rational `q > α`
  have key : ∀ q : ℚ, α < q → (q : ℝ) < √(2 * d) → ENNReal.ofReal (d - (q : ℝ) ^ 2 / 2) ≤ dimH ({x | ∃ b : ℝ, α < b ∧ HasSlope ρ g x b} ∩ U) := by
    intro q h2 h3
    obtain ⟨a1, a2, a3⟩ := hg q (hα.trans_lt h2) h3
    refine Df.le_dimH_of_ae_ball_le (canonGMC (q : ℝ) g) (fun h0 => (a3 U hU hne).ne' ?_) fun s _ hs => (a2 s hs).mono fun x hx _ => hx
    refine measure_mono_null (t := ({x | ∃ b : ℝ, α < b ∧ HasSlope ρ g x b} ∩ U) ∪ {x | HasSlope ρ g x q}ᶜ) (fun x hx => ?_) (measure_union_null h0 a1)
    by_cases h : HasSlope ρ g x q
    · exact Or.inl ⟨⟨q, h2, h⟩, hx⟩
    · exact Or.inr h
  -- `q ↓ α`
  have hcl : α ∈ closure (Ioo α (√(2 * d)) ∩ range ((↑) : ℚ → ℝ)) := by
    refine closure_minimal ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo) isClosed_closure ?_
    rw [closure_Ioo hα2.ne]; exact ⟨le_rfl, hα2.le⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hc : Continuous fun a : ℝ => ENNReal.ofReal (d - a ^ 2 / 2) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto ((hc.tendsto α).comp hlim) (Eventually.of_forall fun n => ?_)
  obtain ⟨⟨h2, h3⟩, q, hq⟩ := hu n
  have := key q (by rw [hq]; exact h2) (by rw [hq]; exact h3)
  rwa [hq] at this

/-- **D12.** -/
theorem main_D12 : RT5.StD12 := by
  intro d hd ρ
  filter_upwards [ae_le_dimH_limit hd ρ] with g hg α hα hα2 U hU hne
  refine (hg α hα hα2 U hU hne).trans (dimH_mono (inter_subset_inter_left _ ?_))
  rintro x ⟨b, hb, h⟩
  change (α : EReal) ≤ slope ρ g x
  rw [h.slope_eq]
  exact EReal.coe_le_coe_iff.2 hb.le

end ThickPoints.Oo
