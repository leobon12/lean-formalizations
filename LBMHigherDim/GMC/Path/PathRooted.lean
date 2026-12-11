import LBMHigherDim.GMC.Path.GoodPath

/-!
# The rooted measure along a path (blueprint L1, Prop L1.13 for the path triple, with Prop L1.14 and (a6))

For a good path `b` (`P_x`-a.s. for every `x`, `ae_isGoodPath`), with `F_g = pcafClock Ψ_α(g) b` the LBM clock along `b`:
**`IsGoodPath.lintegral_clockMeasure`**: for every Borel `Φ ≥ 0` on `DistRd d × ℝ`,
`E ∫ Φ(g, t) dF_g(t) = ∫_{t>0} w_α(b_t) E Φ(g + αK(b_t,·), t) dt`.
This is the form of Lemma L6.13 (d) of slice L6 (Theorem E): the path GMC `w_α(b_t) M^b(dt)` of Prop L1.14 is the LBM clock
`dF_g` (the identification of (a6)), and Prop L1.13 for the triple `([0,∞), Leb, b)` is this formula.

Proof: the clock measures restricted to `(0, n+1]`, set to `0` off `Λ`, form an s-finite kernel (`clockKer`); its
rectangles (`IsGoodPath.lintegral_cylF_mul_clockInt`) and GMCTilings' monotone class `lintegral_kernel_eq_of_rect` give the
formula on `(0, n+1]`; monotone convergence in `n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {α : ℝ}

open Classical in
/-- The clock measure on `(0, n+1]` of the field `g` along `b`, set to `0` off `Λ`. -/
noncomputable def clockKerFun (α : ℝ) (b : BrownianPath d) (n : ℕ) (g : DistRd d) : Measure ℝ :=
  if GMCTilings.ClockExists (canonGMC α g) b then
    (clockMeasure (pcafClock (canonGMC α g) b)).restrict (Ioc (0 : ℝ) (n + 1)) else 0

theorem clockKerFun_apply_Ioc (hd : 2 ≤ d) {b : BrownianPath d} (n : ℕ) {g : DistRd d}
    (hg : GMCTilings.ClockExists (canonGMC α g) b) (l u : ℝ) :
    clockKerFun α b n g (Ioc l u) = ENNReal.ofReal (PCAF.pathReal (pcafClock (canonGMC α g) b) (min u (n + 1)) -
      PCAF.pathReal (pcafClock (canonGMC α g) b) (max l 0)) := by
  have := isLocallyFiniteMeasure_canonGMC hd α g
  rw [clockKerFun, if_pos hg, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, sup_comm, PCAF.clockMeasure_Ioc
    (PCAF.monotone_pcafClock b) (PCAF.ClockExists.continuous_pcafClock hg) (PCAF.ClockExists.pcafClock_ne_top hg)]

theorem clockKerFun_univ (hd : 2 ≤ d) {b : BrownianPath d} (n : ℕ) {g : DistRd d}
    (hg : GMCTilings.ClockExists (canonGMC α g) b) :
    clockKerFun α b n g univ = ENNReal.ofReal (PCAF.pathReal (pcafClock (canonGMC α g) b) (n + 1) -
      PCAF.pathReal (pcafClock (canonGMC α g) b) 0) := by
  have := isLocallyFiniteMeasure_canonGMC hd α g
  rw [clockKerFun, if_pos hg, Measure.restrict_apply_univ, PCAF.clockMeasure_Ioc
    (PCAF.monotone_pcafClock b) (PCAF.ClockExists.continuous_pcafClock hg) (PCAF.ClockExists.pcafClock_ne_top hg)]

instance isLocallyFiniteMeasure_clockMeasure (a : ℝ≥0 → ℝ≥0∞) : IsLocallyFiniteMeasure (clockMeasure a) := by
  unfold clockMeasure
  split_ifs <;> infer_instance

instance isFiniteMeasure_clockKerFun (b : BrownianPath d) (n : ℕ) (g : DistRd d) :
    IsFiniteMeasure (clockKerFun α b n g) := by
  unfold clockKerFun
  split_ifs with hg
  · refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (isCompact_Icc.measure_lt_top)
  · infer_instance

open Classical in
theorem measurable_clockKerFun (hd : 2 ≤ d) (α : ℝ) (b : BrownianPath d) (n : ℕ) :
    Measurable (clockKerFun α b n) := by
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (canonGMC α g) := fun g => isLocallyFiniteMeasure_canonGMC hd α g
  have hCE0 := measurableSet_clockExists_param (M := canonGMC α) (measurable_canonGMC' α) hlf
  have hCE1 := hCE0.preimage (measurable_prodMk_right (y := b))
  have hCE : MeasurableSet {g : DistRd d | GMCTilings.ClockExists (canonGMC α g) b} := by
    simpa only [Set.preimage, Set.mem_ofPred_eq] using hCE1
  have hF0 : ∀ s : ℝ≥0, Measurable fun g : DistRd d => pcafClock (canonGMC α g) b s := fun s =>
    Measurable.comp (g := fun p : DistRd d × BrownianPath d => pcafClock (canonGMC α p.1) p.2 s)
      (f := fun g : DistRd d => (g, b))
      (measurable_pcafClock_param (M := canonGMC α) (measurable_canonGMC' α) hlf s) (measurable_id.prodMk measurable_const)
  have hF : ∀ s : ℝ, Measurable fun g : DistRd d => PCAF.pathReal (pcafClock (canonGMC α g) b) s := fun s =>
    (hF0 s.toNNReal).ennreal_toReal
  refine measurable_measure_of_Ioc (fun l u => ?_) ?_
  · have e : (fun g => clockKerFun α b n g (Ioc l u)) = fun g =>
        if GMCTilings.ClockExists (canonGMC α g) b then ENNReal.ofReal
          (PCAF.pathReal (pcafClock (canonGMC α g) b) (min u (n + 1)) -
            PCAF.pathReal (pcafClock (canonGMC α g) b) (max l 0)) else 0 := by
      funext g
      split_ifs with hg
      · exact clockKerFun_apply_Ioc hd n hg l u
      · simp [clockKerFun, hg]
    rw [e]
    exact Measurable.ite hCE ((hF _).sub (hF _)).ennreal_ofReal measurable_const
  · have e : (fun g => clockKerFun α b n g univ) = fun g =>
        if GMCTilings.ClockExists (canonGMC α g) b then ENNReal.ofReal
          (PCAF.pathReal (pcafClock (canonGMC α g) b) (n + 1) -
            PCAF.pathReal (pcafClock (canonGMC α g) b) 0) else 0 := by
      funext g
      split_ifs with hg
      · exact clockKerFun_univ hd n hg
      · simp [clockKerFun, hg]
    rw [e]
    exact Measurable.ite hCE ((hF _).sub (hF _)).ennreal_ofReal measurable_const

/-- The clock measures on `(0, n+1]`, as an s-finite kernel. -/
noncomputable def clockKer (hd : 2 ≤ d) (α : ℝ) (b : BrownianPath d) (n : ℕ) : Kernel (DistRd d) ℝ :=
  ⟨clockKerFun α b n, measurable_clockKerFun hd α b n⟩

instance (hd : 2 ≤ d) (b : BrownianPath d) (n : ℕ) : IsSFiniteKernel (clockKer hd α b n) :=
  isSFiniteKernel_of_ne_top _ fun g => measure_ne_top (clockKerFun α b n g) univ

theorem clockKer_apply (hd : 2 ≤ d) (b : BrownianPath d) (n : ℕ) (g : DistRd d) :
    clockKer hd α b n g = clockKerFun α b n g := rfl

/-- `D ∩ (0, N]` is an interval `(lo, hi]` with `0 ≤ lo ≤ hi`, for `D` in the generating family. -/
theorem exists_inter_Ioc_eq {N : ℝ} (hN : 0 ≤ N) {D : Set ℝ}
    (hD : D ∈ insert univ {S : Set ℝ | ∃ l u : ℝ, l < u ∧ Ioc l u = S}) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo ≤ hi ∧ D ∩ Ioc 0 N = Ioc lo hi := by
  rcases hD with rfl | ⟨l, u, -, rfl⟩
  · exact ⟨0, N, le_rfl, hN, univ_inter _⟩
  · refine ⟨max l 0, max (min u N) (max l 0), le_max_right _ _, le_max_right _ _, ?_⟩
    rw [Ioc_inter_Ioc]
    rcases le_total (max l 0) (min u N) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Ioc_self, Ioc_eq_empty (not_lt.2 h)]

/-- **The rooted measure along a good path, on `(0, n+1]`.** -/
theorem IsGoodPath.lintegral_clockMeasure_restrict (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) {b : BrownianPath d} (hb : IsGoodPath α b) (n : ℕ)
    {Φ : DistRd d × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ g, ∫⁻ t in Ioc (0 : ℝ) (n + 1), Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b) ∂(normLGFLaw d) =
      ∫⁻ t in Ioc (0 : ℝ) (n + 1), ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) *
        ∫⁻ g, Φ (g + GMCTilings.Normalizer.insF α (b t.toNNReal), t) ∂(normLGFLaw d) := by
  have := (normLGFLaw_spec d hd).1
  have hN : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hbm : Measurable fun t : ℝ => b t.toNNReal := (b.continuous.comp continuous_real_toNNReal).measurable
  have hS : Measurable fun q : ℝ × DistRd d => q.2 + GMCTilings.Normalizer.insF α (b q.1.toNNReal) :=
    GMCTilings.Normalizer.measurable_add_insF hd α measurable_snd (hbm.comp measurable_fst)
  have hW : Measurable fun t : ℝ => ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) :=
    (measurable_gmcWeight d α).ennreal_ofReal.comp hbm
  have hgen : MeasurableSpace.generateFrom (insert univ {S : Set ℝ | ∃ l u : ℝ, l < u ∧ Ioc l u = S}) =
      (inferInstance : MeasurableSpace ℝ) := by
    rw [MeasurableSpace.generateFrom_insert_univ, BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc ℝ]
  have hpi : IsPiSystem (insert univ {S : Set ℝ | ∃ l u : ℝ, l < u ∧ Ioc l u = S}) :=
    (isPiSystem_Ioc (id : ℝ → ℝ) id).insert_univ
  -- the kernel agrees with the restricted clock measure for a.e. field
  have hκ : ∀ᵐ g ∂(normLGFLaw d), clockKer hd α b n g =
      (clockMeasure (pcafClock (canonGMC α g) b)).restrict (Ioc (0 : ℝ) (n + 1)) :=
    hb.clockExists.mono fun g hg => by rw [clockKer_apply, clockKerFun, if_pos hg]
  -- the interval form of the rectangles
  have hrectI : ∀ (lo hi : ℝ), 0 ≤ lo → lo ≤ hi → ∀ (J : Finset (TestRd d)) (f : (J → ℝ) →ᵇ ℝ≥0),
      ∫⁻ g, (f (GMCTilings.pairF J g) : ℝ≥0∞) * clockMeasure (pcafClock (canonGMC α g) b) (Ioc lo hi) ∂(normLGFLaw d) =
        ∫⁻ t in Ioc lo hi, ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) *
          ∫⁻ g, (f (GMCTilings.pairF J (g + GMCTilings.Normalizer.insF α (b t.toNNReal))) : ℝ≥0∞) ∂(normLGFLaw d) := by
    intro lo hi hlo hlh J f
    have h2 := hb.lintegral_cylF_mul_clockInt hd hin hfm hlo hlh f
    simp only [clockInt, lintegral_indicator_one measurableSet_Ioc] at h2
    rw [show (fun g => (f (GMCTilings.pairF J g) : ℝ≥0∞) * clockMeasure (pcafClock (canonGMC α g) b) (Ioc lo hi)) =
      fun g => GMCTilings.Rerooting.cylF f g * clockMeasure (pcafClock (canonGMC α g) b) (Ioc lo hi) from rfl, h2,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioc lo hi
    · have ht0 : t ∈ Ioi (0 : ℝ) := lt_of_le_of_lt hlo ht.1
      rw [indicator_of_mem ht0, indicator_of_mem ht, indicator_of_mem ht, Pi.one_apply, one_mul]
      rfl
    · by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht0, indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
      · rw [indicator_of_notMem ht0, indicator_of_notMem ht]
  have hfin : ∫⁻ g, clockKer hd α b n g univ ∂(normLGFLaw d) ≠ ⊤ := by
    rw [lintegral_congr_ae (hκ.mono fun g hg => by rw [hg, Measure.restrict_apply_univ])]
    have h1 := hb.lintegral_clockInt_Ioc hd hin hfm le_rfl hN
    simp only [clockInt, lintegral_indicator_one measurableSet_Ioc] at h1
    rw [h1]
    exact lintegral_weight_path_ne_top b (continuous_ofReal_gmcWeight hd α) (fun _ => ENNReal.ofReal_ne_top)
      ENNReal.one_ne_top (indicator_one_le 0 _) (T := (n : ℝ) + 1)
      (fun t ht => indicator_of_notMem (fun h => absurd h.2 (not_le.2 ht)) _)
  have key := GMCTilings.lintegral_kernel_eq_of_rect (d := d) (Z := ℝ) hgen hpi (mem_insert _ _)
    (Q := normLGFLaw d) (κ := clockKer hd α b n) (ν := volume.restrict (Ioc (0 : ℝ) (n + 1)))
    (W := fun t => ENNReal.ofReal (gmcWeight d α (b t.toNNReal))) hW
    (S := fun t => GMCTilings.Normalizer.insF α (b t.toNNReal)) hS hfin (fun J f D hD => by
      obtain ⟨lo, hi, hlo, hlh, hDI⟩ := exists_inter_Ioc_eq hN hD
      have hDm : MeasurableSet D := by
        have := MeasurableSpace.measurableSet_generateFrom hD
        rwa [hgen] at this
      rw [Measure.restrict_restrict hDm, hDI, ← hrectI lo hi hlo hlh J f]
      refine lintegral_congr_ae (hκ.mono fun g hg => ?_)
      simp only
      rw [hg, Measure.restrict_apply hDm, hDI]) hΦ
  rw [← key]
  refine lintegral_congr_ae (hκ.mono fun g hg => ?_)
  simp only
  rw [hg]

/-- Monotone convergence over `(0, n+1]`. -/
theorem iSup_setLIntegral_Ioc (μ : Measure ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (n + 1), f t ∂μ = ∫⁻ t in Ioi (0 : ℝ), f t ∂μ := by
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_iSup (fun n => hf.indicator measurableSet_Ioc)]
  · congr 1
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
      obtain ⟨n, hn⟩ := exists_nat_ge t
      refine le_antisymm (iSup_le fun m => indicator_le_self _ _ _) (le_iSup_of_le n ?_)
      have hmem : t ∈ Ioc (0 : ℝ) (n + 1) := ⟨ht, hn.trans (by linarith)⟩
      rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun m => ?_) zero_le
      rw [indicator_of_notMem (fun h => ht h.1)]
  · intro a b hab t
    have hab0 : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by linarith
    exact indicator_le_indicator_of_subset (Ioc_subset_Ioc_right hab') (fun _ => zero_le) t

/-- **The rooted measure along a good path** (Props L1.13 for the path triple, L1.14, (a6) identification): for every
Borel `Φ ≥ 0`, `E ∫_{t>0} Φ(g, t) dF_g(t) = ∫_{t>0} w_α(b_t) E Φ(g + αK(b_t,·), t) dt`. -/
theorem IsGoodPath.lintegral_clockMeasure_Ioi (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) {b : BrownianPath d} (hb : IsGoodPath α b) {Φ : DistRd d × ℝ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ g, ∫⁻ t in Ioi (0 : ℝ), Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b) ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) *
        ∫⁻ g, Φ (g + GMCTilings.Normalizer.insF α (b t.toNNReal), t) ∂(normLGFLaw d) := by
  have := (normLGFLaw_spec d hd).1
  have hbm : Measurable fun t : ℝ => b t.toNNReal := (b.continuous.comp continuous_real_toNNReal).measurable
  have hR : Measurable fun t : ℝ => ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) *
      ∫⁻ g, Φ (g + GMCTilings.Normalizer.insF α (b t.toNNReal), t) ∂(normLGFLaw d) := by
    have h2 : Measurable fun q : ℝ × DistRd d => Φ (q.2 + GMCTilings.Normalizer.insF α (b q.1.toNNReal), q.1) :=
      hΦ.comp ((GMCTilings.Normalizer.measurable_add_insF hd α measurable_snd (hbm.comp measurable_fst)).prodMk
        measurable_fst)
    exact ((measurable_gmcWeight d α).ennreal_ofReal.comp hbm).mul h2.lintegral_prod_right'
  have hX : ∀ n : ℕ, AEMeasurable (fun g => ∫⁻ t in Ioc (0 : ℝ) (n + 1), Φ (g, t)
      ∂clockMeasure (pcafClock (canonGMC α g) b)) (normLGFLaw d) := by
    intro n
    refine (hΦ.lintegral_kernel_prod_right' (κ := clockKer hd α b n)).aemeasurable.congr ?_
    filter_upwards [hb.clockExists] with g hg
    show ∫⁻ t, Φ (g, t) ∂(clockKer hd α b n g) = _
    rw [clockKer_apply, clockKerFun, if_pos hg]
  calc ∫⁻ g, ∫⁻ t in Ioi (0 : ℝ), Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b) ∂(normLGFLaw d)
      = ∫⁻ g, ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (n + 1), Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b)
          ∂(normLGFLaw d) :=
        lintegral_congr fun g => (iSup_setLIntegral_Ioc _ (hΦ.comp measurable_prodMk_left)).symm
    _ = ⨆ n : ℕ, ∫⁻ g, ∫⁻ t in Ioc (0 : ℝ) (n + 1), Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b)
          ∂(normLGFLaw d) :=
        lintegral_iSup' hX (ae_of_all _ fun g a c hac => lintegral_mono_set
          (Ioc_subset_Ioc_right (by linarith [(Nat.cast_le (α := ℝ)).2 hac])))
    _ = ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (n + 1), ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) *
          ∫⁻ g, Φ (g + GMCTilings.Normalizer.insF α (b t.toNNReal), t) ∂(normLGFLaw d) :=
        iSup_congr fun n => hb.lintegral_clockMeasure_restrict hd hin hfm n hΦ
    _ = _ := iSup_setLIntegral_Ioc _ hR

/-- On `Λ`, the clock measure does not charge `(-∞, 0]`. -/
theorem clockMeasure_Iic_zero (hd : 2 ≤ d) {g : DistRd d} {b : BrownianPath d}
    (hg : GMCTilings.ClockExists (canonGMC α g) b) : clockMeasure (pcafClock (canonGMC α g) b) (Iic 0) = 0 := by
  have := isLocallyFiniteMeasure_canonGMC hd α g
  have hsub : Iic (0 : ℝ) ⊆ ⋃ m : ℕ, Ioc (-(m : ℝ)) 0 := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_nat_gt (-t)
    exact mem_iUnion.2 ⟨m, by linarith, ht⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m : ℕ => ?_)
  rw [PCAF.clockMeasure_Ioc (PCAF.monotone_pcafClock b) (PCAF.ClockExists.continuous_pcafClock hg)
    (PCAF.ClockExists.pcafClock_ne_top hg)]
  have h1 : (-(m : ℝ)).toNNReal = (0 : ℝ).toNNReal := by
    rw [Real.toNNReal_of_nonpos (by simp), Real.toNNReal_zero]
  simp only [PCAF.pathReal, h1, sub_self, ENNReal.ofReal_zero]

/-- **The rooted measure along a good path, on the whole time axis** (the clock does not charge `(-∞, 0]`). -/
theorem IsGoodPath.lintegral_clockMeasure (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) {b : BrownianPath d} (hb : IsGoodPath α b) {Φ : DistRd d × ℝ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ g, ∫⁻ t, Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b) ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) *
        ∫⁻ g, Φ (g + GMCTilings.Normalizer.insF α (b t.toNNReal), t) ∂(normLGFLaw d) := by
  rw [← hb.lintegral_clockMeasure_Ioi hd hin hfm hΦ]
  refine lintegral_congr_ae (hb.clockExists.mono fun g hg => ?_)
  show ∫⁻ t, Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b) =
    ∫⁻ t in Ioi (0 : ℝ), Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b)
  rw [Measure.restrict_eq_self_of_ae_mem]
  rw [ae_iff]
  simp only [mem_Ioi, not_lt]
  exact clockMeasure_Iic_zero hd hg

end LBMHigherDim
