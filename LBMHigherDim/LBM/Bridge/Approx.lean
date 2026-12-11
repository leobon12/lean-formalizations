import LBMHigherDim.LBM.Bridge.Good
import LBMHigherDim.LBM.Approx

/-!
# Theorem 5.15 (D1): approximation of the clock along Brownian bridges (blueprint L2, §Brownian bridges)

For a continuous density `ϱ ≥ 0` write `I_s(ω) = ∫₀ˢ ϱ(ω_u) du`. `I` reverses exactly (`timeIntegral_revPath`), and so does
the clock on `CauchyOn ν t` (`CauchyOn.pcafClock_add_rev`), hence on that event
`sup_{s≤t} |I_s − F_s|(ω) ≤ G(ω) + 2 G(ω̂^t)` with `G = sup_{s≤t/2}|I_s − F_s|` (`clockGap_le_rev`). `G` equals its
rational-time version `gapRat` there (`clockGap_le_gapRat`), an `𝓕⁰_{t/2}`-measurable functional, so (AC) and (Rev)
reduce (D1) to (B2) from `x` and from `y` (`tendsto_bm_clockGap`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.BridgeClock

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- `I_T(ω) − I_{T−s}(ω) = I_s(ω̂^T)` for `s ≤ T` and continuous `ϱ`. -/
theorem timeIntegral_revPath {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) (ω : BrownianPath d) {s T : ℝ≥0} (hsT : s ≤ T) :
    timeIntegral (fun u => ϱ (ω u)) T - timeIntegral (fun u => ϱ (ω u)) (T - s) =
      timeIntegral (fun u => ϱ (revPath T ω u)) s := by
  have hc : Continuous fun u : ℝ => ϱ (ω u.toNNReal) := hϱ.comp (ω.continuous.comp continuous_real_toNNReal)
  unfold timeIntegral
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hsub : ((T - s : ℝ≥0) : ℝ) = (T : ℝ) - s := NNReal.coe_sub hsT
  rw [hsub]
  have := intervalIntegral.integral_comp_sub_left (fun u : ℝ => ϱ (ω u.toNNReal)) (a := 0) (b := (s : ℝ)) (T : ℝ)
  rw [sub_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le s.coe_nonneg] at hv
  simp only [revPath_apply]
  congr 2
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by linarith [hv.2, hsT, (show (s : ℝ) ≤ T by exact_mod_cast hsT)]),
    NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (hv.2.trans (by exact_mod_cast hsT))),
    Real.coe_toNNReal _ hv.1]

/-- The term `|I_s − F_s|` of `clockGap`. -/
noncomputable def gapTermAt (ϱ : Euc d → ℝ) (ν : Measure (Euc d)) (b : BrownianPath d) (s : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal |(∫ u in (0 : ℝ)..(s : ℝ), ϱ (b u.toNNReal)) - (pcafClock ν b s).toReal|

theorem clockGap_eq_iSup (ϱ : Euc d → ℝ) (ν : Measure (Euc d)) (T : ℝ≥0∞) (b : BrownianPath d) :
    clockGap ϱ (pcafClock ν) T b = ⨆ (s : ℝ≥0) (_ : (s : ℝ≥0∞) ≤ T), gapTermAt ϱ ν b s := rfl

/-- The rational-time version of `clockGap` on `[0,T]` (measurable and `𝓕⁰_T`-measurable). -/
noncomputable def gapRat (ϱ : Euc d → ℝ) (ν : Measure (Euc d)) (T : ℝ≥0) (b : BrownianPath d) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : (q : ℝ) ≤ T), gapTermAt ϱ ν b (q : ℝ).toNNReal

theorem gapRat_le_clockGap (ϱ : Euc d → ℝ) (ν : Measure (Euc d)) (T : ℝ≥0) (b : BrownianPath d) :
    gapRat ϱ ν T b ≤ clockGap ϱ (pcafClock ν) T b := by
  refine iSup₂_le fun q hq => ?_
  rw [clockGap_eq_iSup]
  exact le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : (s : ℝ≥0∞) ≤ T) => gapTermAt ϱ ν b s) (q : ℝ).toNNReal
    (by exact_mod_cast Real.toNNReal_le_iff_le_coe.mpr hq) le_rfl

theorem continuousOn_gapTermAt [IsLocallyFiniteMeasure ν] {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) {T : ℝ≥0}
    {b : BrownianPath d} (hc : CauchyOn ν T b) : ContinuousOn (gapTermAt ϱ ν b) (Icc 0 T) := by
  have hI : Continuous fun s : ℝ≥0 => ∫ u in (0 : ℝ)..(s : ℝ), ϱ (b u.toNNReal) :=
    continuous_timeIntegral (a := fun u => ϱ (b u)) (hϱ.comp b.continuous)
  exact ENNReal.continuous_ofReal.comp_continuousOn ((hI.continuousOn.sub hc.continuousOn).abs)

/-- On `CauchyOn ν T`, `clockGap` on `[0,T]` equals its rational version. -/
theorem clockGap_le_gapRat [IsLocallyFiniteMeasure ν] {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) {T : ℝ≥0}
    {b : BrownianPath d} (hc : CauchyOn ν T b) : clockGap ϱ (pcafClock ν) T b ≤ gapRat ϱ ν T b := by
  rw [clockGap_eq_iSup]
  refine iSup₂_le fun s hs => ?_
  have hsT : s ≤ T := by exact_mod_cast hs
  obtain ⟨q, hq, hqlim⟩ := PCAF.exists_seq_rat_le_tendsto s
  have hmem : ∀ i, ((q i : ℝ)).toNNReal ∈ Icc (0 : ℝ≥0) T := fun i =>
    ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr ((hq i).2.trans (by exact_mod_cast hsT))⟩
  have hlim : Tendsto (fun i => gapTermAt ϱ ν b ((q i : ℝ)).toNNReal) atTop (𝓝 (gapTermAt ϱ ν b s)) :=
    ((continuousOn_gapTermAt hϱ hc) s ⟨zero_le, hsT⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hqlim, Eventually.of_forall hmem⟩)
  refine le_of_tendsto' hlim fun i => ?_
  exact le_iSup₂_of_le (f := fun (q : ℚ) (_ : (q : ℝ) ≤ T) => gapTermAt ϱ ν b (q : ℝ).toNNReal) (q i)
    ((hq i).2.trans (by exact_mod_cast hsT)) le_rfl

theorem measurable_gapTermAt [IsLocallyFiniteMeasure ν] {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) (s : ℝ≥0) :
    Measurable fun b : BrownianPath d => gapTermAt ϱ ν b s := by
  have h1 : Measurable fun b : BrownianPath d => timeIntegral (fun u => ϱ (b u)) s :=
    measurable_timeIntegral_path hϱ s
  exact ENNReal.measurable_ofReal.comp ((h1.sub (PCAF.measurable_pcafClock s).ennreal_toReal).abs)

theorem measurable_gapRat [IsLocallyFiniteMeasure ν] {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) (T : ℝ≥0) :
    Measurable (gapRat ϱ ν T) :=
  Measurable.iSup fun q => Measurable.iSup fun _ => measurable_gapTermAt hϱ _

theorem gapRat_stopPath {ϱ : Euc d → ℝ} (T : ℝ≥0) (b : BrownianPath d) : gapRat ϱ ν T (stopPath T b) = gapRat ϱ ν T b := by
  unfold gapRat
  refine iSup_congr fun q => iSup_congr fun hq => ?_
  have hqT : ((q : ℝ)).toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hq
  unfold gapTermAt
  rw [pcafClock_stopPath_of_le ν hqT b]
  have e : timeIntegral (fun u => ϱ (stopPath T b u)) (q : ℝ).toNNReal = timeIntegral (fun u => ϱ (b u)) (q : ℝ).toNNReal :=
    timeIntegral_path_congr fun u hu => by rw [stopPath_apply, min_eq_left (hu.trans hqT)]
  exact congrArg (fun r => ENNReal.ofReal |r - _|) e

private theorem abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, neg_abs_le b, le_abs_self c],
    by linarith [le_abs_self a, le_abs_self b, neg_abs_le c]⟩

/-- **The reversal bound**: on `CauchyOn ν t`, `sup_{s≤t}|I_s − F_s|(ω) ≤ G(ω) + 2 G(ω̂^t)`, `G = sup_{s≤t/2}|I_s − F_s|`. -/
theorem clockGap_le_rev [IsLocallyFiniteMeasure ν] {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) {t : ℝ≥0}
    {b : BrownianPath d} (hc : CauchyOn ν t b) :
    clockGap ϱ (pcafClock ν) t b ≤ clockGap ϱ (pcafClock ν) ((t / 2 : ℝ≥0) : ℝ≥0∞) b +
      2 * clockGap ϱ (pcafClock ν) ((t / 2 : ℝ≥0) : ℝ≥0∞) (revPath t b) := by
  set G := fun b' => clockGap ϱ (pcafClock ν) ((t / 2 : ℝ≥0) : ℝ≥0∞) b' with hG
  have hle : ∀ b' (s : ℝ≥0), s ≤ t / 2 → gapTermAt ϱ ν b' s ≤ G b' := fun b' s hs => by
    rw [hG]
    simp only [clockGap_eq_iSup]
    exact le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : (s : ℝ≥0∞) ≤ ((t / 2 : ℝ≥0) : ℝ≥0∞)) => gapTermAt ϱ ν b' s) s
      (by exact_mod_cast hs) le_rfl
  change clockGap ϱ (pcafClock ν) t b ≤ G b + 2 * G (revPath t b)
  rw [clockGap_eq_iSup]
  refine iSup₂_le fun s hs => ?_
  have hst : s ≤ t := by exact_mod_cast hs
  rcases le_total s (t / 2) with hs2 | hs2
  · exact (hle b s hs2).trans le_self_add
  · have hth := nnreal_half_le t
    have eI1 := timeIntegral_revPath hϱ b (tsub_le_self : t - s ≤ t)
    rw [tsub_tsub_cancel_of_le hst] at eI1
    have eI2 := timeIntegral_revPath hϱ b hth
    rw [nnreal_sub_half] at eI2
    have eF1 := hc.pcafClock_add_rev hst
    have eF2 := hc.pcafClock_add_rev hth
    rw [nnreal_sub_half] at eF2
    have hft := hc.pcafClock_ne_top le_rfl
    have h1 := ENNReal.add_ne_top.mp (eF1 ▸ hft)
    have h2 := ENNReal.add_ne_top.mp (eF2 ▸ hft)
    have rF1 : (pcafClock ν b t).toReal = (pcafClock ν b s).toReal + (pcafClock ν (revPath t b) (t - s)).toReal := by
      rw [eF1, ENNReal.toReal_add h1.1 h1.2]
    have rF2 : (pcafClock ν b t).toReal =
        (pcafClock ν b (t / 2)).toReal + (pcafClock ν (revPath t b) (t / 2)).toReal := by
      rw [eF2, ENNReal.toReal_add h2.1 h2.2]
    have hts : t - s ≤ t / 2 := by
      calc t - s ≤ t - t / 2 := tsub_le_tsub_left hs2 t
        _ = t / 2 := nnreal_sub_half t
    have key : (∫ u in (0 : ℝ)..(s : ℝ), ϱ (b u.toNNReal)) - (pcafClock ν b s).toReal =
        ((∫ u in (0 : ℝ)..((t / 2 : ℝ≥0) : ℝ), ϱ (b u.toNNReal)) - (pcafClock ν b (t / 2)).toReal) +
        ((∫ u in (0 : ℝ)..((t / 2 : ℝ≥0) : ℝ), ϱ (revPath t b u.toNNReal)) -
          (pcafClock ν (revPath t b) (t / 2)).toReal) -
        ((∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), ϱ (revPath t b u.toNNReal)) -
          (pcafClock ν (revPath t b) (t - s)).toReal) := by
      unfold timeIntegral at eI1 eI2
      linarith
    calc gapTermAt ϱ ν b s
        ≤ gapTermAt ϱ ν b (t / 2) + gapTermAt ϱ ν (revPath t b) (t / 2) + gapTermAt ϱ ν (revPath t b) (t - s) := by
          unfold gapTermAt
          rw [key, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_sub_le _ _ _)
      _ ≤ G b + G (revPath t b) + G (revPath t b) :=
          add_le_add (add_le_add (hle b _ le_rfl) (hle _ _ le_rfl)) (hle _ _ hts)
      _ = G b + 2 * G (revPath t b) := by rw [two_mul, add_assoc]

/-- **Theorem 5.15 (D1)** (blueprint L2): for every family `ϱ_k` as in (B2) and `η > 0`,
`P_{x,y,t}(sup_{s≤t}|∫₀ˢ ϱ_k(B_u)du − F_s| ≥ η) → 0`. -/
theorem bridge_D1 (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t : ℝ≥0} (ht : 0 < t) (x y : Euc d)
    (ϱs : ℕ → Euc d → ℝ) (hc : ∀ k, Continuous (ϱs k)) (hpos : ∀ k z, 0 ≤ ϱs k z)
    (hv : IsVagueLimitSeq (fun k => volume.withDensity fun z => ENNReal.ofReal (ϱs k z)) ν)
    (hu : HasUniformKato (fun k => volume.withDensity fun z => ENNReal.ofReal (ϱs k z)))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => bridge x y t {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock ν) t b}) atTop (𝓝 0) := by
  have := hν.1.1
  set η' := η / 3 with hη'def
  have hη' : 0 < η' := by positivity
  set S : ℕ → Set (BrownianPath d) := fun k => {b | ENNReal.ofReal η' ≤ gapRat (ϱs k) ν (t / 2) b} with hSdef
  have hSm : ∀ k, MeasurableSet (S k) := fun k => measurableSet_le measurable_const (measurable_gapRat (hc k) _)
  have hSσ : ∀ k, MeasurableSet[pathSigma d (t / 2)] (S k) := fun k =>
    measurableSet_pathSigma_of_stop (hSm k) fun b => by simp only [hSdef, mem_setOf_eq, gapRat_stopPath]
  set N := {b : BrownianPath d | CauchyOn ν t b}ᶜ with hNdef
  have hN : bridge x y t N = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr ((ae_bridge_cauchyOn hd hν ht x y).mono fun b hb => not_not.mpr hb)
  have h3 : ENNReal.ofReal η = ENNReal.ofReal η' + ENNReal.ofReal η' + ENNReal.ofReal η' := by
    rw [← ENNReal.ofReal_add hη'.le hη'.le, ← ENNReal.ofReal_add (by positivity) hη'.le, hη'def]
    congr 1; ring
  have hsub : ∀ k, {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock ν) t b} ⊆ N ∪ S k ∪ revPath t ⁻¹' S k := by
    intro k b hb
    by_cases hcb : CauchyOn ν t b
    · have hb' := hb.trans (clockGap_le_rev (hc k) hcb)
      have g1 := clockGap_le_gapRat (hc k) (hcb.mono (nnreal_half_le t))
      have g2 := clockGap_le_gapRat (hc k) (hcb.rev.mono (nnreal_half_le t))
      by_contra hcon
      simp only [mem_union, mem_preimage, hSdef, mem_setOf_eq, not_or, not_le] at hcon
      have hlt : gapRat (ϱs k) ν (t / 2) b + 2 * gapRat (ϱs k) ν (t / 2) (revPath t b) < ENNReal.ofReal η := by
        rw [h3, two_mul, ← add_assoc]
        exact ENNReal.add_lt_add (ENNReal.add_lt_add hcon.1.2 hcon.2) hcon.2
      exact absurd (hb'.trans (add_le_add g1 (mul_le_mul' le_rfl g2))) (not_le.mpr hlt)
    · exact Or.inl (Or.inl hcb)
  have hbound : ∀ k, bridge x y t {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock ν) t b} ≤
      bridgeConst (t / 2) t x y * bm x {b | ENNReal.ofReal η' ≤ clockGap (ϱs k) (pcafClock ν) ((t / 2 : ℝ≥0) : ℝ≥0∞) b} +
      bridgeConst (t / 2) t y x * bm y {b | ENNReal.ofReal η' ≤ clockGap (ϱs k) (pcafClock ν) ((t / 2 : ℝ≥0) : ℝ≥0∞) b} := by
    intro k
    have hSle : ∀ z, bm z (S k) ≤ bm z {b | ENNReal.ofReal η' ≤ clockGap (ϱs k) (pcafClock ν) ((t / 2 : ℝ≥0) : ℝ≥0∞) b} :=
      fun z => measure_mono fun b hb => le_trans hb (gapRat_le_clockGap _ _ _ _)
    calc _ ≤ bridge x y t (N ∪ S k ∪ revPath t ⁻¹' S k) := measure_mono (hsub k)
      _ ≤ bridge x y t N + bridge x y t (S k) + bridge x y t (revPath t ⁻¹' S k) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = bridge x y t (S k) + bridge y x t (S k) := by
          rw [hN, zero_add, bridge_revPath_preimage x y ht (hSm k)]
      _ ≤ _ := add_le_add ((bridge_le x y (half_lt_self ht) (hSσ k)).trans (mul_le_mul' le_rfl (hSle x)))
          ((bridge_le y x (half_lt_self ht) (hSσ k)).trans (mul_le_mul' le_rfl (hSle y)))
  have lx := tendsto_bm_clockGap hd hν.1 hc hpos hv hu x (t / 2) hη'
  have ly := tendsto_bm_clockGap hd hν.1 hc hpos hv hu y (t / 2) hη'
  have hup := (ENNReal.Tendsto.const_mul lx (Or.inr (bridgeConst_ne_top (t / 2) t x y))).add
    (ENNReal.Tendsto.const_mul ly (Or.inr (bridgeConst_ne_top (t / 2) t y x)))
  rw [mul_zero, mul_zero, add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => zero_le) hbound

end LBMHigherDim.BridgeClock
