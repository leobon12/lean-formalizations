import LBMHigherDim.GMC.Path.PathConv

/-!
# The Campbell formula along a fixed path, for weights in time (blueprint L1, Props L1.13, L1.14 (b))

For a fixed path `b`, a bounded weight `c ≥ 0` in time vanishing after a time `T`, the approximating integrals
`X_k(g) = ∫ c dA^{2^{-k}}_g` (`approxInt`) and the LBM-clock integral `Y(g) = ∫ c dF_g` (`clockInt`, `F_g = pcafClock Ψ_α(g) b`):
* `lintegral_clockInt_le` (Fatou): if `X_k → Y` a.s., then `E Y ≤ ∫_{t>0} c(t) w_α(b_t) dt`;
* **`lintegral_mul_clockInt_eq`** (Scheffé): if moreover `E Y = ∫_{t>0} c(t) w_α(b_t) dt` (the per-path first moment), then for
  every bounded Borel `G ≥ 0` with `Ψ_G = w_α E G(· + αK(y,·))` continuous,
  `E[G(g) ∫ c dF_g] = ∫_{t>0} c(t) w_α(b_t) E G(g + αK(b_t,·)) dt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {α : ℝ}

/-- `X_k(g) = ∫ c dA^{2^{-k}}_g`. -/
noncomputable def approxInt (α : ℝ) (b : BrownianPath d) (c : ℝ → ℝ≥0∞) (k : ℕ) (g : DistRd d) : ℝ≥0∞ :=
  ∫⁻ t, c t ∂clockMeasure (fun u => ENNReal.ofReal (GMCTilings.clockApprox (canonGMC α g) ((1 / 2) ^ k) b u))

/-- `Y(g) = ∫ c dF_g`, `F_g` the LBM clock of `Ψ_α(g)` along `b`. -/
noncomputable def clockInt (α : ℝ) (b : BrownianPath d) (c : ℝ → ℝ≥0∞) (g : DistRd d) : ℝ≥0∞ :=
  ∫⁻ t, c t ∂clockMeasure (pcafClock (canonGMC α g) b)

theorem measurable_approxInt (hd : 2 ≤ d) (b : BrownianPath d) {c : ℝ → ℝ≥0∞} (hc : Measurable c) (k : ℕ) :
    Measurable (approxInt α b c k) := by
  have hε : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have e : approxInt α b c k = fun g => ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, pathMoll ((1 / 2) ^ k) b y t * c t ∂(canonGMC α g) := by
    funext g
    have := isLocallyFiniteMeasure_canonGMC hd α g
    exact lintegral_clockMeasure_clockApprox_eq _ hε b hc
  rw [e]
  have hK : Measurable fun p : DistRd d × ℝ => ∫⁻ y, pathMoll ((1 / 2) ^ k) b y p.2 * c p.2 ∂(canonGMC α p.1) :=
    measurable_lintegral_canonGMC_param hd α (((measurable_pathMoll hε b).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul (hc.comp (measurable_snd.comp measurable_fst)))
  exact hK.lintegral_prod_right'

theorem rootDens_one (hd : 2 ≤ d) (α : ℝ) (y : Rd d) :
    rootDens α (fun _ : DistRd d => (1 : ℝ≥0∞)) y = ENNReal.ofReal (gmcWeight d α y) := by
  have := (normLGFLaw_spec d hd).1
  simp [rootDens]

theorem continuous_ofReal_gmcWeight (hd : 2 ≤ d) (α : ℝ) :
    Continuous fun y : Rd d => ENNReal.ofReal (gmcWeight d α y) :=
  ENNReal.continuous_ofReal.comp (continuous_gmcWeight hd α)

theorem continuous_rootDens_one (hd : 2 ≤ d) (α : ℝ) : Continuous (rootDens α (fun _ : DistRd d => (1 : ℝ≥0∞))) := by
  have e : rootDens α (fun _ : DistRd d => (1 : ℝ≥0∞)) = fun y => ENNReal.ofReal (gmcWeight d α y) :=
    funext (rootDens_one hd α)
  rw [e]
  exact continuous_ofReal_gmcWeight hd α

/-- `∫_{t>0} c(t) Ψ(b_t) dt < ∞` for a bounded weight `c` vanishing after `T` and a finite continuous `Ψ`. -/
theorem lintegral_weight_path_ne_top (b : BrownianPath d) {Ψ : Rd d → ℝ≥0∞} (hΨ : Continuous Ψ) (hfin : ∀ y, Ψ y ≠ ⊤)
    {c : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hcC : ∀ t, c t ≤ C) {T : ℝ} (hcT : ∀ t, T < t → c t = 0) :
    ∫⁻ t in Ioi (0 : ℝ), c t * Ψ (b t.toNNReal) ≠ ⊤ := by
  obtain ⟨R, -, hR⟩ := exists_norm_path_le b T
  obtain ⟨B, hB, hBΨ⟩ := exists_bound_closedBall hΨ hfin R
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := (Iic T).indicator fun _ => C * B) fun t => ?_)
  · rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hB) (ne_top_of_le_ne_top measure_Icc_lt_top.ne
      (measure_mono (fun s hs => ⟨le_of_lt hs.2, hs.1⟩ : Iic T ∩ Ioi 0 ⊆ Icc 0 T)))
  · by_cases ht : t ≤ T
    · rw [indicator_of_mem (show t ∈ Iic T from ht)]
      exact mul_le_mul' (hcC t) (hBΨ _ (by rw [mem_closedBall, dist_zero_right]; exact hR t ht))
    · rw [hcT t (not_le.1 ht), zero_mul]
      exact zero_le

/-- The means of the approximating integrals converge to `∫ c w_α(b)`. -/
theorem tendsto_lintegral_approxInt (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (b : BrownianPath d) {c : ℝ → ℝ≥0∞} (hc : Measurable c) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hcC : ∀ t, c t ≤ C) {T : ℝ}
    (hcT : ∀ t, T < t → c t = 0) {G : DistRd d → ℝ≥0∞} (hG : Measurable G) (hΨ : Continuous (rootDens α G))
    (hΨfin : ∀ y, rootDens α G y ≠ ⊤) :
    Tendsto (fun k => ∫⁻ g, G g * approxInt α b c k g ∂(normLGFLaw d)) atTop
      (𝓝 (∫⁻ t in Ioi (0 : ℝ), c t * rootDens α G (b t.toNNReal))) := by
  have e : ∀ k : ℕ, ∫⁻ g, G g * approxInt α b c k g ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), c t * ∫⁻ y, pathMoll ((1 / 2) ^ k) b y t * rootDens α G y := fun k =>
    lintegral_mul_clockApprox hd hin hfm b (by positivity) hG hc
  simp_rw [e]
  exact tendsto_lintegral_pathMoll b hΨ hΨfin hc hC hcC hcT

/-- **Fatou along the path**: the per-path first moment is at most `∫ c w_α(b)`. -/
theorem lintegral_clockInt_le (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (b : BrownianPath d) {c : ℝ → ℝ≥0∞} (hc : Measurable c) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hcC : ∀ t, c t ≤ C) {T : ℝ}
    (hcT : ∀ t, T < t → c t = 0)
    (hconv : ∀ᵐ g ∂(normLGFLaw d), Tendsto (fun k => approxInt α b c k g) atTop (𝓝 (clockInt α b c g))) :
    ∫⁻ g, clockInt α b c g ∂(normLGFLaw d) ≤
      ∫⁻ t in Ioi (0 : ℝ), c t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) := by
  have hlim := tendsto_lintegral_approxInt hd hin hfm b hc hC hcC hcT (G := fun _ => 1) measurable_const
    (continuous_rootDens_one hd α)
    (fun y => by rw [rootDens_one hd]; exact ENNReal.ofReal_ne_top)
  simp only [one_mul, rootDens_one hd] at hlim
  calc ∫⁻ g, clockInt α b c g ∂(normLGFLaw d)
      = ∫⁻ g, liminf (fun k => approxInt α b c k g) atTop ∂(normLGFLaw d) :=
        lintegral_congr_ae (hconv.mono fun g hg => hg.liminf_eq.symm)
    _ ≤ liminf (fun k => ∫⁻ g, approxInt α b c k g ∂(normLGFLaw d)) atTop :=
        lintegral_liminf_le fun k => measurable_approxInt hd b hc k
    _ = _ := hlim.liminf_eq

/-- **The Campbell formula along the path** (Scheffé), given the per-path first moment. -/
theorem lintegral_mul_clockInt_eq (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (b : BrownianPath d) {c : ℝ → ℝ≥0∞} (hc : Measurable c) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hcC : ∀ t, c t ≤ C) {T : ℝ}
    (hcT : ∀ t, T < t → c t = 0)
    (hconv : ∀ᵐ g ∂(normLGFLaw d), Tendsto (fun k => approxInt α b c k g) atTop (𝓝 (clockInt α b c g)))
    (hmean : ∫⁻ g, clockInt α b c g ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), c t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)))
    {G : DistRd d → ℝ≥0∞} (hG : Measurable G) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hGM : ∀ g, G g ≤ M)
    (hΨ : Continuous (rootDens α G)) :
    ∫⁻ g, G g * clockInt α b c g ∂(normLGFLaw d) = ∫⁻ t in Ioi (0 : ℝ), c t * rootDens α G (b t.toNNReal) := by
  have := (normLGFLaw_spec d hd).1
  set Y : DistRd d → ℝ≥0∞ := fun g => liminf (fun k => approxInt α b c k g) atTop with hYdef
  have hYm : Measurable Y := Measurable.liminf fun k => measurable_approxInt hd b hc k
  have hYeq : ∀ᵐ g ∂(normLGFLaw d), Y g = clockInt α b c g := hconv.mono fun g hg => hg.liminf_eq
  have hΨfin : ∀ y, rootDens α G y ≠ ⊤ := fun y => by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hM ?_)
    calc ∫⁻ g, G (g + GMCTilings.Normalizer.insF α y) ∂(normLGFLaw d) ≤ ∫⁻ _, M ∂(normLGFLaw d) :=
          lintegral_mono fun g => hGM _
      _ = M := by simp
  have h1 := tendsto_lintegral_approxInt hd hin hfm b hc hC hcC hcT (G := fun _ => 1) measurable_const
    (continuous_rootDens_one hd α)
    (fun y => by rw [rootDens_one hd]; exact ENNReal.ofReal_ne_top)
  simp only [one_mul, rootDens_one hd] at h1
  have hYint : ∫⁻ g, Y g ∂(normLGFLaw d) = ∫⁻ t in Ioi (0 : ℝ), c t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) := by
    rw [lintegral_congr_ae hYeq, hmean]
  have hfinw : ∫⁻ t in Ioi (0 : ℝ), c t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) ≠ ⊤ := by
    exact lintegral_weight_path_ne_top b (continuous_ofReal_gmcWeight hd α) (fun _ => ENNReal.ofReal_ne_top) hC hcC hcT
  have hS := tendsto_lintegral_mul_of_tendsto_lintegral (P := normLGFLaw d) (X := fun k => approxInt α b c k)
    (fun k => measurable_approxInt hd b hc k) hYm
    (by filter_upwards [hconv, hYeq] with g hg hyg; rw [hyg]; exact hg) (by rw [hYint]; exact h1)
    (by rw [hYint]; exact hfinw) hG hM hGM
  have h2 := tendsto_lintegral_approxInt hd hin hfm b hc hC hcC hcT hG hΨ hΨfin
  rw [← tendsto_nhds_unique hS h2]
  refine lintegral_congr_ae (hYeq.mono fun g hg => ?_)
  show G g * clockInt α b c g = G g * Y g
  rw [hg]

end LBMHigherDim
