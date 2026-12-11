import LBMHigherDim.ConeLBM.CovPalm.Stieltjes
import LBMHigherDim.ConeLBM.CovPalm.Final
import LBMHigherDim.LBM.Final
import GMCTilings.Rerooting.Campbell

/-!
# The Campbell formula for `covGMC` (blueprint L6, Lemma L6.13 (d), Proposition L6.14 (a))

`CovCampbellInput d` is proved here (`covCampbellInput`), along GMCTilings' `rootedCampbellInput` with the path Campbell
identity replaced by the project's `PathGMCInput.pathRooted` (Prop L1.13 for the path triple, every subcritical `γ`) and
Lemma L3.4 (b):

* `lintegral_invM_gField_eq` (deterministic): for a good pair, `∫ f(F_{g_{c,H},w}⁻¹ U) dU =
  e^{αc} ∫ φ_α(w_{F⁻¹ U}) f(F_{H,w}⁻¹ U) dU` — the clock of `g_{c,H} = H − α log|·| + c` is `e^{αc} |w_s|^{−α²} dF_{H,w}`
  (Lemma L6.4 (d), Lemma L3.4 (b) on both branches). Both sides are jointly measurable (through `invM`), so the almost sure
  identity can be integrated in any order;
* `lintegral_invM_field_eq`: on a good pair `(H, w)`, the right side splits along the two branches;
* `covCampbellInput`: integrating, `PathGMCInput.pathRooted` on each branch, and GMCTilings' `lintegral_wPath_c`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem posR_toNNReal (w : PathR d) {s : ℝ} (hs : 0 ≤ s) : posR w s.toNNReal = w s := by
  show w ((s.toNNReal : ℝ)) = w s
  rw [Real.coe_toNNReal _ hs]

theorem negR_toNNReal (w : PathR d) {s : ℝ} (hs : 0 ≤ s) : negR w s.toNNReal = w (-s) := by
  show w (-((s.toNNReal : ℝ))) = w (-s)
  rw [Real.coe_toNNReal _ hs]

theorem measurable_logDensity_branch (α β : ℝ) (b : BrownianPath d) :
    Measurable fun s : ℝ => logDensity α β (b s.toNNReal) :=
  (measurable_logDensity α β).comp (b.continuous.measurable.comp measurable_real_toNNReal)

section Pointwise

variable {α : ℝ} {𝔐 : DistRd d → Measure (Euc d)}

/-- **The clock of `H − α log|·| + c` along a good path** (Lemma L6.4 (d), Lemma L3.4 (b)), deterministic: if
`𝔐(g_{c,H}) = e^{αc} ν` with `ν = φ_α µ`, `𝔐 H = µ`, both clocks are good along `w`, and `dF^ν = φ_α(B) dF^µ` on both
branches, then `∫ f(F_{g,w}⁻¹ U) dU = e^{αc} ∫ φ_α(w_{F_{H,w}⁻¹ U}) f(F_{H,w}⁻¹ U) dU`. -/
theorem lintegral_invM_gField_eq {H : DistRd d} {w : PathR d} {c : ℝ} {μ ν : Measure (Euc d)}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hνH : 𝔐 (addConst (H + logD α 0) c) = ENNReal.ofReal (Real.exp (α * c)) • ν) (hμH : 𝔐 H = μ)
    (hgν : IsGoodClock ν w) (hgμ : IsGoodClock μ w)
    (hp : clockMeasure (pcafClock ν (posR w)) =
      (clockMeasure (pcafClock μ (posR w))).withDensity fun s => logDensity α α (posR w s.toNNReal))
    (hn : clockMeasure (pcafClock ν (negR w)) =
      (clockMeasure (pcafClock μ (negR w))).withDensity fun s => logDensity α α (negR w s.toNNReal))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f (invM 𝔐 (addConst (H + logD α 0) c, w) U) =
      ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ U, logDensity α α (w (invM 𝔐 (H, w) U)) * f (invM 𝔐 (H, w) U) := by
  set e := ENNReal.ofReal (Real.exp (α * c)) with he
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have het : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have := isLocallyFiniteMeasure_smul_of_ne_top (ν := ν) het
  have hg' := (isGoodClock_smul hgν he0 het).1
  simp only [invM]
  rw [hνH, hμH, ← lintegral_map hf hg'.continuous_invR.measurable, map_volume_invR_smul hgν he0 het,
    lintegral_smul_measure, map_volume_invR hgν, lintegral_add_measure, lintegral_map hf measurable_neg, hp, hn,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_logDensity_branch α α _) hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_logDensity_branch α α _)
      (g := fun s => f (-s)) (hf.comp measurable_neg),
    lintegral_invR_eq hgμ (f := fun s => logDensity α α (w s) * f s)
      (((measurable_logDensity α α).comp w.continuous.measurable).mul hf)]
  rw [smul_eq_mul]
  congr 1
  congr 1
  · refine lintegral_congr_ae ?_
    filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hgμ.clockExists_pos] with s hs
    simp only [Pi.mul_apply]
    rw [posR_toNNReal w (le_of_lt hs)]
  · refine lintegral_congr_ae ?_
    filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hgμ.clockExists_neg] with s hs
    simp only [Pi.mul_apply]
    rw [negR_toNNReal w (le_of_lt hs)]

end Pointwise

/-! ### Helpers -/

theorem logDensity_eq_wIns (α : ℝ) {x : Euc d} (hx : x ≠ 0) : logDensity α α x = wIns α x := by
  rw [logDensity, indicator_of_mem (show x ∈ ({0}ᶜ : Set (Euc d)) from hx), wIns, logIns, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.2 hx)]
  congr 2
  ring

theorem logDensity_ne_top (α β : ℝ) (x : Euc d) : logDensity α β x ≠ ⊤ := by
  unfold logDensity
  by_cases hx : x ∈ ({0}ᶜ : Set (Euc d))
  · rw [indicator_of_mem hx]; exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem hx]; exact ENNReal.zero_ne_top

theorem ae_wiener_ne_zero (hd : 1 ≤ d) {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ω ∂euclideanWienerLaw d, ω t ≠ 0 := by
  have hm : Measurable fun ω : BrownianPath d => ω t := (continuous_eval_const t).measurable
  have h1 : ∀ᵐ y ∂((euclideanWienerLaw d).map fun ω => ω t), y ≠ 0 := by
    rw [← bm_zero_eq, bm_map_eval_eq 0 ht]
    exact (withDensity_absolutelyContinuous _ _).ae_le (compl_mem_ae_iff.2 (ae_ne_of_singleton hd 0))
  exact ae_of_ae_map hm.aemeasurable h1

/-- A two-sided Brownian path spends zero Lebesgue time at the origin. -/
theorem ae_bmR_ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ w ∂bmR d, ∀ᵐ s : ℝ, w s ≠ 0 := by
  have hS : MeasurableSet {p : ℝ × PathR d | p.2 p.1 ≠ 0} :=
    (measurableSet_eq_fun (measurable_evalPathTime.comp measurable_swap) measurable_const).compl
  refine (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := bmR d) (p := fun s w => w s ≠ 0) hS).1 ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs
  have hs0 : s ≠ 0 := hs
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have h1 := ae_branches (d := d) (ae_wiener_ne_zero (t := (-s).toNNReal) hd (by simpa using hneg))
    filter_upwards [h1] with w hw
    have := hw.2
    rwa [negR_toNNReal w (by linarith), neg_neg] at this
  · have h1 := ae_branches (d := d) (ae_wiener_ne_zero (t := s.toNNReal) hd (by simpa using hpos))
    filter_upwards [h1] with w hw
    have := hw.1
    rwa [posR_toNNReal w hpos.le] at this

theorem indicator_three (h : ℝ → ℝ≥0∞) (s : ℝ) :
    h s = (Ioi 0).indicator h s + (Iio 0).indicator h s + ({0} : Set ℝ).indicator h s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from not_lt.2 hs.le), indicator_of_mem (show s ∈ Iio (0 : ℝ) from hs),
      indicator_of_notMem (show s ∉ ({0} : Set ℝ) from hs.ne), zero_add, add_zero]
  · subst hs
    rw [indicator_of_notMem (show (0 : ℝ) ∉ Ioi (0 : ℝ) from fun h' => lt_irrefl (0 : ℝ) h'),
      indicator_of_notMem (show (0 : ℝ) ∉ Iio (0 : ℝ) from fun h' => lt_irrefl (0 : ℝ) h'), indicator_of_mem (mem_singleton 0),
      zero_add, zero_add]
  · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), indicator_of_notMem (show s ∉ Iio (0 : ℝ) from not_lt.2 hs.le),
      indicator_of_notMem (show s ∉ ({0} : Set ℝ) from hs.ne'), add_zero, add_zero]

section Branches

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d}

theorem lintegral_invR_Ioi (hg : IsGoodClock ν w) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ U, (Ioi 0).indicator h (invR ν w U) = ∫⁻ s, h s ∂clockMeasure (pcafClock ν (posR w)) := by
  rw [lintegral_invR_eq hg (hh.indicator measurableSet_Ioi)]
  have h2 : ∫⁻ s, (Ioi 0).indicator h (-s) ∂clockMeasure (pcafClock ν (negR w)) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hg.clockExists_neg] with s hs
    have hs' : (0 : ℝ) < s := hs
    exact indicator_of_notMem (show -s ∉ Ioi (0 : ℝ) from fun h' => by simp only [mem_Ioi] at h'; linarith) _
  rw [h2, add_zero]
  refine lintegral_congr_ae ?_
  filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hg.clockExists_pos] with s hs
  exact indicator_of_mem hs _

theorem lintegral_invR_Iio (hg : IsGoodClock ν w) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ U, (Iio 0).indicator h (invR ν w U) = ∫⁻ s, h (-s) ∂clockMeasure (pcafClock ν (negR w)) := by
  rw [lintegral_invR_eq hg (hh.indicator measurableSet_Iio)]
  have h2 : ∫⁻ s, (Iio 0).indicator h s ∂clockMeasure (pcafClock ν (posR w)) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hg.clockExists_pos] with s hs
    have hs' : (0 : ℝ) < s := hs
    exact indicator_of_notMem (show s ∉ Iio (0 : ℝ) from fun h' => by simp only [mem_Iio] at h'; linarith) _
  rw [h2, zero_add]
  refine lintegral_congr_ae ?_
  filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hg.clockExists_neg] with s hs
  have hs' : (0 : ℝ) < s := hs
  exact indicator_of_mem (show -s ∈ Iio (0 : ℝ) by simp only [mem_Iio]; linarith) _

theorem lintegral_invR_zero (hg : IsGoodClock ν w) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ U, ({0} : Set ℝ).indicator h (invR ν w U) = 0 := by
  rw [lintegral_invR_eq hg (hh.indicator (measurableSet_singleton 0))]
  have h1 : ∫⁻ s, ({0} : Set ℝ).indicator h s ∂clockMeasure (pcafClock ν (posR w)) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hg.clockExists_pos] with s hs
    have hs' : (0 : ℝ) < s := hs
    exact indicator_of_notMem (show s ∉ ({0} : Set ℝ) from hs'.ne') _
  have h2 : ∫⁻ s, ({0} : Set ℝ).indicator h (-s) ∂clockMeasure (pcafClock ν (negR w)) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hg.clockExists_neg] with s hs
    have hs' : (0 : ℝ) < s := hs
    exact indicator_of_notMem (show -s ∉ ({0} : Set ℝ) by simp only [mem_singleton_iff]; linarith) _
  rw [h1, h2, add_zero]

end Branches

theorem lintegral_Ioi_comp_neg (K : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), K (-t) = ∫⁻ s in Iio (0 : ℝ), K s := by
  have e : (fun t : ℝ => (Ioi (0 : ℝ)).indicator (fun t => K (-t)) t) =
      fun t => (Iio (0 : ℝ)).indicator K (-t) := by
    funext t
    by_cases ht : (0 : ℝ) < t
    · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
        indicator_of_mem (show -t ∈ Iio (0 : ℝ) by simp only [mem_Iio]; linarith)]
    · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        indicator_of_notMem (show -t ∉ Iio (0 : ℝ) by simp only [mem_Iio]; linarith [not_lt.1 ht])]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio, e,
    lintegral_neg_eq_self (fun t => (Iio (0 : ℝ)).indicator K t)]

theorem lintegral_eq_Ioi_add_Iio (K : ℝ → ℝ≥0∞) :
    ∫⁻ s, K s = (∫⁻ s in Ioi (0 : ℝ), K s) + ∫⁻ s in Iio (0 : ℝ), K s := by
  have h1 := lintegral_union (μ := (volume : Measure ℝ)) (f := K) (A := Iio (0 : ℝ)) (B := Ici 0) measurableSet_Ici
    (Set.disjoint_left.2 fun x (hx : x < 0) (hx' : 0 ≤ x) => not_le.2 hx hx')
  rw [Iio_union_Ici, Measure.restrict_univ] at h1
  rw [h1, add_comm, setLIntegral_congr Ioi_ae_eq_Ici.symm]

/-- **Lemma L6.13 (d), integrated over the field** (the per-path computation): for a two-sided path `w` along which a.e.
field has a good clock, and on whose two branches the path Campbell identity holds (`PathGMCInput.pathRooted`),
`E ∫ φ_α(w_s) Ψ(g_{c,H}, s) dF_{H,w}(s) = ∫ ds w_α(w_s) φ_α(w_s) E Ψ(g_{c, H + αK(w_s,·)}, s)`. -/
theorem lintegral_B_eq {α : ℝ} {𝔐 : DistRd d → Measure (Euc d)} (h𝔐 : IsCovGMC 𝔐) (hd : 2 ≤ d) {w : PathR d}
    {Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) (c : ℝ)
    (hgood : ∀ᵐ H ∂normLGFLaw d, 𝔐 H = canonGMC α H ∧ IsGoodClock (canonGMC α H) w)
    (hpos : ∀ {Φ : DistRd d × ℝ → ℝ≥0∞}, Measurable Φ →
      ∫⁻ g, ∫⁻ t, Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) (posR w)) ∂(normLGFLaw d) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gmcWeight d α (posR w t.toNNReal)) *
          ∫⁻ g, Φ (g + Normalizer.insF α (posR w t.toNNReal), t) ∂(normLGFLaw d))
    (hneg : ∀ {Φ : DistRd d × ℝ → ℝ≥0∞}, Measurable Φ →
      ∫⁻ g, ∫⁻ t, Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) (negR w)) ∂(normLGFLaw d) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gmcWeight d α (negR w t.toNNReal)) *
          ∫⁻ g, Φ (g + Normalizer.insF α (negR w t.toNNReal), t) ∂(normLGFLaw d)) :
    ∫⁻ H, (∫⁻ U, logDensity α α (w (invM 𝔐 (H, w) U)) * Ψ ((gField α c H, w), invM 𝔐 (H, w) U)) ∂normLGFLaw d =
      ∫⁻ s, ENNReal.ofReal (gmcWeight d α (w s)) *
        (logDensity α α (w s) * ∫⁻ H, Ψ ((gField α c (H + Normalizer.insF α (w s)), w), s) ∂normLGFLaw d) := by
  -- the integrand `h_H(s) = φ_α(w_s) Ψ(g_{c,H}, s)`
  obtain ⟨h, hhdef⟩ : ∃ h : DistRd d × ℝ → ℝ≥0∞, h = fun q => logDensity α α (w q.2) * Ψ ((gField α c q.1, w), q.2) := ⟨_, rfl⟩
  have hg : Measurable fun q : DistRd d × ℝ => (((gField α c q.1, w), q.2) : (DistRd d × PathR d) × ℝ) :=
    (((measurable_gField α c).comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have hhm : Measurable h := by
    rw [hhdef]
    exact ((measurable_logDensity α α).comp (w.continuous.measurable.comp measurable_snd)).mul (hΨ.comp hg)
  have hinv : Measurable fun q : DistRd d × ℝ => invM 𝔐 (q.1, w) q.2 :=
    Measurable.comp (g := fun p : (DistRd d × PathR d) × ℝ => invM 𝔐 p.1 p.2)
      (f := fun q : DistRd d × ℝ => (((q.1, w), q.2) : (DistRd d × PathR d) × ℝ)) h𝔐.measurable_invM
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hT : ∀ S : Set ℝ, MeasurableSet S →
      Measurable fun q : DistRd d × ℝ => S.indicator (fun s => h (q.1, s)) (invM 𝔐 (q.1, w) q.2) := by
    intro S hS
    have e : (fun q : DistRd d × ℝ => S.indicator (fun s => h (q.1, s)) (invM 𝔐 (q.1, w) q.2)) =
        (fun q : DistRd d × ℝ => (S.indicator (1 : ℝ → ℝ≥0∞) (invM 𝔐 (q.1, w) q.2)) * h (q.1, invM 𝔐 (q.1, w) q.2)) := by
      funext q
      by_cases hq : invM 𝔐 (q.1, w) q.2 ∈ S
      · rw [indicator_of_mem hq, indicator_of_mem hq, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hq, indicator_of_notMem hq, zero_mul]
    rw [e]
    exact (Measurable.comp (g := S.indicator (1 : ℝ → ℝ≥0∞)) (f := fun q : DistRd d × ℝ => invM 𝔐 (q.1, w) q.2)
      (measurable_one.indicator hS) hinv).mul (Measurable.comp (g := h)
        (f := fun q : DistRd d × ℝ => ((q.1, invM 𝔐 (q.1, w) q.2) : DistRd d × ℝ)) hhm (measurable_fst.prodMk hinv))
  -- split the integrand into the two branches and the origin
  have hU : ∀ (H : DistRd d) (S : Set ℝ), MeasurableSet S →
      Measurable fun U => S.indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U) := fun H S hS =>
    Measurable.comp (g := fun q : DistRd d × ℝ => S.indicator (fun s => h (q.1, s)) (invM 𝔐 (q.1, w) q.2))
      (f := fun U : ℝ => ((H, U) : DistRd d × ℝ)) (hT S hS) (measurable_const.prodMk measurable_id)
  have hL : ∀ H, ∫⁻ U, logDensity α α (w (invM 𝔐 (H, w) U)) * Ψ ((gField α c H, w), invM 𝔐 (H, w) U) =
      ∫⁻ U, h (H, invM 𝔐 (H, w) U) := by
    intro H
    rw [hhdef]
  have hsplit : ∀ H, ∫⁻ U, h (H, invM 𝔐 (H, w) U) =
      (∫⁻ U, (Ioi 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U)) +
        (∫⁻ U, (Iio 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U)) +
        (∫⁻ U, ({0} : Set ℝ).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U)) := by
    intro H
    have hm2 : Measurable fun U => (Ioi 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U) +
        (Iio 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U) :=
      (hU H _ measurableSet_Ioi).add (hU H _ measurableSet_Iio)
    rw [← lintegral_add_left (hU H _ measurableSet_Ioi), ← lintegral_add_left hm2]
    exact lintegral_congr fun U => indicator_three (fun s => h (H, s)) _
  simp_rw [hL, hsplit]
  have hm1 : Measurable fun H => ∫⁻ U, (Ioi 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U) :=
    (hT _ measurableSet_Ioi).lintegral_prod_right'
  have hm2 : Measurable fun H => ∫⁻ U, (Iio 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U) :=
    (hT _ measurableSet_Iio).lintegral_prod_right'
  have hm12 : Measurable fun H => (∫⁻ U, (Ioi 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U)) +
      ∫⁻ U, (Iio 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U) := hm1.add hm2
  rw [lintegral_add_left hm12, lintegral_add_left hm1]
  have h1 : ∫⁻ H, (∫⁻ U, (Ioi 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U)) ∂normLGFLaw d =
      ∫⁻ H, (∫⁻ s, h (H, s) ∂clockMeasure (pcafClock (canonGMC α H) (posR w))) ∂normLGFLaw d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with H ⟨hμ, hgH⟩
    have := isLocallyFiniteMeasure_canonGMC hd α H
    show ∫⁻ U, (Ioi 0).indicator (fun s => h (H, s)) (invR (𝔐 H) w U) = _
    rw [hμ]
    exact lintegral_invR_Ioi hgH (Measurable.comp (g := h) (f := fun s : ℝ => ((H, s) : DistRd d × ℝ)) hhm
      (measurable_const.prodMk measurable_id))
  have h2 : ∫⁻ H, (∫⁻ U, (Iio 0).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U)) ∂normLGFLaw d =
      ∫⁻ H, (∫⁻ s, h (H, -s) ∂clockMeasure (pcafClock (canonGMC α H) (negR w))) ∂normLGFLaw d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with H ⟨hμ, hgH⟩
    have := isLocallyFiniteMeasure_canonGMC hd α H
    show ∫⁻ U, (Iio 0).indicator (fun s => h (H, s)) (invR (𝔐 H) w U) = _
    rw [hμ]
    exact lintegral_invR_Iio hgH (Measurable.comp (g := h) (f := fun s : ℝ => ((H, s) : DistRd d × ℝ)) hhm
      (measurable_const.prodMk measurable_id))
  have h3 : ∫⁻ H, (∫⁻ U, ({0} : Set ℝ).indicator (fun s => h (H, s)) (invM 𝔐 (H, w) U)) ∂normLGFLaw d = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hgood] with H ⟨hμ, hgH⟩
    have := isLocallyFiniteMeasure_canonGMC hd α H
    show ∫⁻ U, ({0} : Set ℝ).indicator (fun s => h (H, s)) (invR (𝔐 H) w U) = 0
    rw [hμ]
    exact lintegral_invR_zero hgH (Measurable.comp (g := h) (f := fun s : ℝ => ((H, s) : DistRd d × ℝ)) hhm
      (measurable_const.prodMk measurable_id))
  have hneg' : Measurable fun q : DistRd d × ℝ => h (q.1, -q.2) :=
    Measurable.comp (g := h) (f := fun q : DistRd d × ℝ => ((q.1, -q.2) : DistRd d × ℝ)) hhm
      (measurable_fst.prodMk measurable_snd.neg)
  rw [h1, h2, h3, add_zero, hpos hhm, hneg (Φ := fun q => h (q.1, -q.2)) hneg', lintegral_eq_Ioi_add_Iio,
    ← lintegral_Ioi_comp_neg]
  -- the integrands
  have hK : ∀ (t : ℝ) (z : Euc d), ∫⁻ g, h (g + Normalizer.insF α z, t) ∂normLGFLaw d =
      logDensity α α (w t) * ∫⁻ g, Ψ ((gField α c (g + Normalizer.insF α z), w), t) ∂normLGFLaw d := by
    intro t z
    rw [hhdef]
    exact lintegral_const_mul' (logDensity α α (w t))
      (fun g => Ψ ((gField α c (g + Normalizer.insF α z), w), t)) (logDensity_ne_top α α _)
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [posR_toNNReal w (le_of_lt ht), hK]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [negR_toNNReal w (le_of_lt ht), hK (-t)]

/-! ### The Campbell formula -/

/-- **Proposition L6.14 (a) for `covGMC`** (with Lemma L6.13 (d)): `CovCampbellInput d` holds for every `d`. -/
theorem covCampbellInput : CovCampbellInput d := by
  intro γ hγ δ hδ hδ0 hconv Ψ hΨ
  have hd := hγ.two_le
  have hd1 : 1 ≤ d := by omega
  have := (normLGFLaw_spec d hd).1
  obtain ⟨α, hαdef⟩ : ∃ α, α = GMCTilings.alpha d γ := ⟨_, rfl⟩
  rw [← hαdef] at hconv ⊢
  have hα0 : 0 ≤ α := hαdef ▸ hγ.alpha_pos.le
  have hαlt : α < Real.sqrt (2 * d) := (Real.lt_sqrt hα0).2 (hαdef ▸ hγ.alpha_sq_lt_two_mul)
  obtain ⟨𝔐, h𝔐def⟩ : ∃ 𝔐 : DistRd d → Measure (Euc d), 𝔐 = covGMC α δ := ⟨_, rfl⟩
  rw [← h𝔐def]
  have h𝔐 : IsCovGMC 𝔐 := h𝔐def ▸ isCovGMC_covGMC hδ
  have hinvm := h𝔐.measurable_invM
  -- the almost sure facts on the field
  have hF1 := ae_covGMC_logD hγ hδ hδ0 (hαdef ▸ hconv)
  rw [← hαdef, ← h𝔐def] at hF1
  have hF2 : ∀ᵐ H ∂normLGFLaw d, 𝔐 H = canonGMC α H := h𝔐def ▸ ae_covGMC_eq_canonGMC hd hα0 hαlt hconv
  have hF3 : ∀ᵐ H ∂normLGFLaw d, IsTCMeasure (canonGMC α H) := by
    have := ae_isTCMeasure lbmAsmInputs.{0} hγ (isNormalizedLGF_normLGFLaw hd)
    rw [hαdef]
    exact this
  -- the two sides, jointly measurable
  have hmapG := measurable_brownSuspMap (d := d) α
  have hGm : Measurable fun x : DistRd d × PathR d => ∫⁻ U, Ψ (x, invM 𝔐 x U) :=
    (Measurable.comp (g := Ψ) (f := fun p : (DistRd d × PathR d) × ℝ => ((p.1, invM 𝔐 p.1 p.2) :
      (DistRd d × PathR d) × ℝ)) hΨ (measurable_fst.prodMk hinvm)).lintegral_prod_right'
  obtain ⟨A, hA⟩ : ∃ A : (ℝ × DistRd d) × PathR d → ℝ≥0∞,
      A = fun p => ∫⁻ U, Ψ ((gField α p.1.1 p.1.2, p.2), invM 𝔐 (gField α p.1.1 p.1.2, p.2) U) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (ℝ × DistRd d) × PathR d → ℝ≥0∞,
      B = fun p => ∫⁻ U, logDensity α α (p.2 (invM 𝔐 (p.1.2, p.2) U)) *
        Ψ ((gField α p.1.1 p.1.2, p.2), invM 𝔐 (p.1.2, p.2) U) := ⟨_, rfl⟩
  have hAm : Measurable A := by
    rw [hA]
    exact Measurable.comp (g := fun x : DistRd d × PathR d => ∫⁻ U, Ψ (x, invM 𝔐 x U))
      (f := fun y : (ℝ × DistRd d) × PathR d => ((gField α y.1.1 y.1.2, y.2) : DistRd d × PathR d)) hGm hmapG
  have hBm : Measurable B := by
    rw [hB]
    have hq : Measurable fun q : ((ℝ × DistRd d) × PathR d) × ℝ => invM 𝔐 (q.1.1.2, q.1.2) q.2 :=
      Measurable.comp (g := fun p : (DistRd d × PathR d) × ℝ => invM 𝔐 p.1 p.2)
        (f := fun q : ((ℝ × DistRd d) × PathR d) × ℝ => (((q.1.1.2, q.1.2), q.2) : (DistRd d × PathR d) × ℝ))
        hinvm ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd)
    have hw : Measurable fun q : ((ℝ × DistRd d) × PathR d) × ℝ => q.1.2 (invM 𝔐 (q.1.1.2, q.1.2) q.2) :=
      Measurable.comp (g := fun p : PathR d × ℝ => p.1 p.2)
        (f := fun q : ((ℝ × DistRd d) × PathR d) × ℝ => ((q.1.2, invM 𝔐 (q.1.1.2, q.1.2) q.2) : PathR d × ℝ))
        measurable_evalPathTime (measurable_fst.snd.prodMk hq)
    have hG : Measurable fun q : ((ℝ × DistRd d) × PathR d) × ℝ =>
        (((gField α q.1.1.1 q.1.1.2, q.1.2), invM 𝔐 (q.1.1.2, q.1.2) q.2) : (DistRd d × PathR d) × ℝ) :=
      (Measurable.comp (g := fun y : (ℝ × DistRd d) × PathR d => ((gField α y.1.1 y.1.2, y.2) : DistRd d × PathR d))
        (f := fun q : ((ℝ × DistRd d) × PathR d) × ℝ => q.1) hmapG measurable_fst).prodMk hq
    exact (((measurable_logDensity α α).comp hw).mul (hΨ.comp hG)).lintegral_prod_right'
  have hem : Measurable fun p : (ℝ × DistRd d) × PathR d => ENNReal.ofReal (Real.exp (α * p.1.1)) :=
    (Real.measurable_exp.comp (measurable_fst.fst.const_mul α)).ennreal_ofReal
  -- (1) the left side as an integral of `A`
  have hstep1 : ∫⁻ x, ∫⁻ U, Ψ (x, invM 𝔐 x U) ∂(volume : Measure ℝ) ∂brownSusp d α =
      ∫⁻ p, A p ∂(((volume : Measure ℝ).prod (normLGFLaw d)).prod (bmR d)) := by
    rw [brownSusp, lintegral_map hGm hmapG, hA]
    rfl
  -- (2) `A = e^{αc} B` almost everywhere
  have hpt : ∀ᵐ H ∂normLGFLaw d, ∀ᵐ w ∂bmR d, ∀ c : ℝ,
      A ((c, H), w) = ENNReal.ofReal (Real.exp (α * c)) * B ((c, H), w) := by
    filter_upwards [hF1, hF2, hF3] with H ⟨he, hKν, htcν⟩ hμ hTC
    rw [gmcLog_zero_eq] at he hKν htcν
    have hKμ : IsKatoPB (canonGMC α H) := hTC.1
    have := hKμ.1
    have := hKν.1
    have h0 : ∀ᵐ b ∂euclideanWienerLaw d, (b ∈ tcGoodSet ((canonGMC α H).withDensity (logDensity α α)) ∧
        b ∈ tcGoodSet (canonGMC α H)) ∧
        clockMeasure (pcafClock ((canonGMC α H).withDensity (logDensity α α)) b) =
          (clockMeasure (pcafClock (canonGMC α H) b)).withDensity fun s => logDensity α α (b s.toNNReal) := by
      rw [← bm_zero_eq]
      filter_upwards [htcν 0, ae_mem_tcGoodSet hd hKμ hTC.2 0, ae_clockMeasure_logDensity hd hKμ α α hKν 0]
        with b h1 h2 h3
      exact ⟨⟨h1, h2⟩, h3⟩
    filter_upwards [ae_branches h0] with w ⟨hp, hn⟩ c
    have hνH : 𝔐 (addConst (H + logD α 0) c) =
        ENNReal.ofReal (Real.exp (α * c)) • (canonGMC α H).withDensity (logDensity α α) := by
      rw [h𝔐def, covGMC_addConst hδ, ← h𝔐def, he]
    rw [hA, hB]
    exact lintegral_invM_gField_eq hνH hμ (isGoodClock_of_mem_tcGoodSet hp.1.1 hn.1.1)
      (isGoodClock_of_mem_tcGoodSet hp.1.2 hn.1.2) hp.2 hn.2 (f := fun s => Ψ ((gField α c H, w), s))
      (hΨ.comp (measurable_const.prodMk measurable_id))
  have hS : MeasurableSet {p : (ℝ × DistRd d) × PathR d | A p = ENNReal.ofReal (Real.exp (α * p.1.1)) * B p} :=
    measurableSet_eq_fun hAm (hem.mul hBm)
  have h2 : ∀ᵐ p ∂(((volume : Measure ℝ).prod (normLGFLaw d)).prod (bmR d)),
      A p = ENNReal.ofReal (Real.exp (α * p.1.1)) * B p := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 ?_
    have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := normLGFLaw d)).ae hpt
    filter_upwards [h] with q hq
    filter_upwards [hq] with w hw
    exact hw q.1
  -- (3) Fubini
  have hstep3 : ∫⁻ p, A p ∂(((volume : Measure ℝ).prod (normLGFLaw d)).prod (bmR d)) =
      ∫⁻ w, ∫⁻ c, ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ H, B ((c, H), w) ∂normLGFLaw d ∂(volume : Measure ℝ)
        ∂bmR d := by
    have hEB : Measurable fun p : (ℝ × DistRd d) × PathR d => ENNReal.ofReal (Real.exp (α * p.1.1)) * B p :=
      hem.mul hBm
    rw [lintegral_congr_ae h2, lintegral_prod_symm _ hEB.aemeasurable]
    refine lintegral_congr fun w => ?_
    have hm : Measurable fun q : ℝ × DistRd d => ENNReal.ofReal (Real.exp (α * q.1)) * B (q, w) :=
      Measurable.comp (g := fun p : (ℝ × DistRd d) × PathR d => ENNReal.ofReal (Real.exp (α * p.1.1)) * B p)
        (f := fun q : ℝ × DistRd d => ((q, w) : (ℝ × DistRd d) × PathR d)) hEB
        (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun c => ?_
    exact lintegral_const_mul' (ENNReal.ofReal (Real.exp (α * c))) (fun H => B ((c, H), w)) ENNReal.ofReal_ne_top
  rw [hstep1, hstep3, twoPointLint]
  refine lintegral_congr_ae ?_
  -- (4) almost every path
  have hgM : MeasurableSet {p : DistRd d × PathR d | p ∈ goodM 𝔐} := h𝔐.measurableSet_goodM
  have hgood1 : ∀ᵐ H ∂normLGFLaw d, ∀ᵐ w ∂bmR d, (H, w) ∈ goodM 𝔐 := by
    filter_upwards [hF2, hF3] with H hμ hTC
    have := hTC.1.1
    have h0 : ∀ᵐ b ∂euclideanWienerLaw d, b ∈ tcGoodSet (canonGMC α H) := by
      rw [← bm_zero_eq]
      exact ae_mem_tcGoodSet hd hTC.1 hTC.2 0
    filter_upwards [ae_branches h0, ae_bmR_zero] with w hw hw0
    refine ⟨hw0, ?_⟩
    show GoodQ (𝔐 H) w
    rw [hμ]
    exact (isGoodClock_of_mem_tcGoodSet hw.1 hw.2).goodQ
  have hgood2 : ∀ᵐ w ∂bmR d, ∀ᵐ H ∂normLGFLaw d, (H, w) ∈ goodM 𝔐 :=
    (Measure.ae_ae_comm (p := fun H w => (H, w) ∈ goodM 𝔐) hgM).1 hgood1
  have hPR := (pathGMCInput_all hγ).pathRooted 0
  rw [bm_zero_eq, ← hαdef] at hPR
  filter_upwards [hgood2, ae_branches hPR, ae_bmR_ae_ne_zero hd1] with w hw hbr hne
  have hgood : ∀ᵐ H ∂normLGFLaw d, 𝔐 H = canonGMC α H ∧ IsGoodClock (canonGMC α H) w := by
    filter_upwards [hw, hF2] with H hH hμ
    refine ⟨hμ, ?_⟩
    have h1 := h𝔐.isGoodClock hH
    rw [hμ] at h1
    exact h1
  have hBc : ∀ c, ∫⁻ H, B ((c, H), w) ∂normLGFLaw d = ∫⁻ s, ENNReal.ofReal (gmcWeight d α (w s)) *
      (logDensity α α (w s) * ∫⁻ H, Ψ ((gField α c (H + Normalizer.insF α (w s)), w), s) ∂normLGFLaw d) := by
    intro c
    rw [hB]
    exact lintegral_B_eq h𝔐 hd hΨ c hgood hbr.1 hbr.2
  simp_rw [hBc]
  have hwp : ∀ c, ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ s, ENNReal.ofReal (gmcWeight d α (w s)) *
      (logDensity α α (w s) * ∫⁻ H, Ψ ((gField α c (H + Normalizer.insF α (w s)), w), s) ∂normLGFLaw d) =
      ∫⁻ s, wPath α c w s * ∫⁻ H, Ψ ((gField α c (H + Normalizer.insF α (w s)), w), s) ∂normLGFLaw d := by
    intro c
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with s hs
    rw [wPath, logDensity_eq_wIns α hs, gmcWeight_eq_qDens]
    ring
  simp_rw [hwp]
  -- (5) the additive constant (GMCTilings' `lintegral_wPath_c`)
  have hmeasH : Measurable fun q : (ℝ × ℝ) × DistRd d =>
      ((gField α q.1.1 (q.2 + Normalizer.insF α (w q.1.2))) : DistRd d) := by
    refine Measurable.addConst ?_ (measurable_fst.comp measurable_fst)
    have h1 : Measurable fun q : (ℝ × ℝ) × DistRd d => q.2 + Normalizer.insF α (w q.1.2) :=
      Normalizer.measurable_add_insF hd α measurable_snd (w.continuous.measurable.comp (measurable_snd.comp measurable_fst))
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun q : (ℝ × ℝ) × DistRd d => (q.2 + Normalizer.insF α (w q.1.2)) φ + logD α 0 φ
    exact ((measurable_distOn_apply φ).comp h1).add_const _
  have hint : Measurable fun q : (ℝ × ℝ) × DistRd d =>
      Ψ ((gField α q.1.1 (q.2 + Normalizer.insF α (w q.1.2)), w), q.1.2) :=
    hΨ.comp ((hmeasH.prodMk measurable_const).prodMk (measurable_snd.comp measurable_fst))
  have hmeas : Measurable fun p : ℝ × ℝ => wPath α p.1 w p.2 *
      ∫⁻ H, Ψ ((gField α p.1 (H + Normalizer.insF α (w p.2)), w), p.2) ∂normLGFLaw d := by
    refine Measurable.mul ?_ hint.lintegral_prod_right'
    have hq : Measurable fun z : ℝ => wIns α (w z) * ENNReal.ofReal (Normalizer.qDens α (w z)) := by
      have := (measurable_wPath hd α 0 w)
      unfold wPath at this
      simpa [mul_assoc] using this
    have : (fun p : ℝ × ℝ => wPath α p.1 w p.2) = fun p => ENNReal.ofReal (Real.exp (α * p.1)) *
        (wIns α (w p.2) * ENNReal.ofReal (Normalizer.qDens α (w p.2))) := by
      funext p; simp only [wPath, mul_assoc]
    rw [this]
    exact ((Real.measurable_exp.comp (measurable_fst.const_mul α)).ennreal_ofReal).mul (hq.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hne] with s hs
  exact lintegral_wPath_c hd α hs (hΨ.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))

end LBMHigherDim
