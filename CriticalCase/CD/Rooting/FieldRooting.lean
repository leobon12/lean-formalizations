import CriticalCase.CD.Rooting.RootedTransfer
import CriticalCase.CD.Rooting.RootedTopology
import CriticalCase.CD.Rooting.RootedWeyl
import CriticalCase.Chaos.RootingPlug
import CriticalCase.CD.Radial.Lemma71Plug
import HigherDimLQGMetric.Thm13.DenseExtension
import HigherDimLQGMetric.WNSplit.Split
import ConformalDimension.Chaos.NormCov
import ConformalDimension.Field.StochFubini
import ConformalDimension.Rooting.RFieldCoarse
import LBMHigherDim.DMS.RealWiener

/-!
# The rooting identity (7.5) in field form (PLAN-CD-ENDGAME step FS)

Source: CD (7.5), l. 1142–1157, and the field split "h = X + g", l. 1168–1172; plan `planning/PLAN-CD-ENDGAME.md` step FS
(ruling CR28), normative statement `planning/drafts/PLAN-CD-ENDGAME/Probe.lean` (`-- STEP FS`). Report:
`planning/reports/P-CD-E-FS.md`.

Route. The landed band-and-mark identity `CriticalCase.Chaos.lintegral_rooting_crit` is applied with the mark
`U = h̄ − 𝔉(H)`, where `𝔉` is an explicit measurable map from band paths to distributions (the *fine limit*):
`⟨𝔉(F), φ⟩ = lim_k ⟨F_{τ_k} − avg_σ F_{τ_k}, φ⟩` along a deterministic sequence of times `τ_k`.

* Part A (`sliceC`, `pairN`, `IsFineLim`, `fineLim`, `measurable_fineLim`): the slices of a path are read on a countable
  dense set and extended continuously (`HigherDimLQGMetric.L8.contQ`), so `𝔉` is measurable for the product σ-algebra; the
  limit distribution is selected through the measurable embedding of `𝒟'` into `ℝ^{ℕ×ℕ}` by the pairings `distGen`.
* Part B (`isFineLim_add_radialProj`): for a path with continuous slices and fine limit `T`, adding the radial projection of a
  continuous path `ζ` of linear growth adds `ψ_ζ = rootFieldDens x ζ` (RDEF) to the fine limit.
* Part C: for the band field, `𝔉(H) = (h − coarse) − W(s_∞)` almost surely along a deterministic `τ` (`fs_exists_fineSeq`),
  and `U` pairs into white-noise variables orthogonal to every band vector, hence is independent of the band field
  (`fs_indep_fsMark`).
* Part D: assembly (`lintegral_rooting_crit_field`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open HigherDimLQGMetric (DistRd TestRd unitSphereProb)

variable {d : ℕ}

/-! ## Part A: the measurable fine limit -/

section PartA

/-- The slice `y ↦ F(t, y)` of a path, read on the dense sequence of `ℝ^d × ℝ^d` (first coordinate) and extended
continuously (`0` if the values are not locally uniformly continuous). -/
def sliceC (F : ℝ × Rd d → ℝ) (t : ℝ) : C(Rd d × Rd d, ℝ) :=
  HigherDimLQGMetric.L8.contQ d (fun a => F (t, (HigherDimLQGMetric.L8.Qd d a).1))

/-- The slice as a function on `ℝ^d`. -/
def sliceV (F : ℝ × Rd d → ℝ) (t : ℝ) (y : Rd d) : ℝ := sliceC F t (y, 0)

theorem sliceV_of_continuous {F : ℝ × Rd d → ℝ} {t : ℝ} (hF : Continuous fun y => F (t, y)) (y : Rd d) :
    sliceV F t y = F (t, y) := by
  have h : sliceC F t = ⟨fun p : Rd d × Rd d => F (t, p.1), hF.comp continuous_fst⟩ :=
    HigherDimLQGMetric.L8.contQ_comp (F := ⟨fun p : Rd d × Rd d => F (t, p.1), hF.comp continuous_fst⟩)
  simp only [sliceV, h, ContinuousMap.coe_mk]

theorem measurable_sliceC (t : ℝ) : Measurable fun F : ℝ × Rd d → ℝ => sliceC F t :=
  HigherDimLQGMetric.L8.measurable_contQ fun _ => measurable_pi_apply _

theorem measurable_integral_slice {μ : Measure (Rd d)} [SFinite μ] {g : Rd d → ℝ} (hg : Continuous g) (t : ℝ) :
    Measurable fun F : ℝ × Rd d → ℝ => ∫ y, g y * sliceV F t y ∂μ := by
  have hc : Continuous fun p : C(Rd d × Rd d, ℝ) × Rd d => g p.2 * p.1 (p.2, 0) :=
    (hg.comp continuous_snd).mul
      (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hm : Measurable fun c : C(Rd d × Rd d, ℝ) => ∫ y, g y * c (y, 0) ∂μ :=
    (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  exact hm.comp (measurable_sliceC t)

/-- The normalized pairing of the slice at time `t`: `⟨F_t − avg_σ F_t, φ⟩`. -/
def pairN (F : ℝ × Rd d → ℝ) (t : ℝ) (φ : TestRd d) : ℝ :=
  (∫ y, φ y * sliceV F t y) - (∫ y, φ y) * ∫ u, sliceV F t u ∂(unitSphereProb d)

theorem measurable_pairN (t : ℝ) (φ : TestRd d) : Measurable fun F : ℝ × Rd d → ℝ => pairN F t φ := by
  have h1 := measurable_integral_slice (μ := volume) φ.continuous t
  have h2 := measurable_integral_slice (μ := unitSphereProb d) (g := fun _ => (1 : ℝ)) continuous_const t
  simp only [one_mul] at h2
  have e : (fun F : ℝ × Rd d → ℝ => pairN F t φ) = fun F => (∫ y, φ y * sliceV F t y) -
      (∫ y, φ y) * ∫ u, sliceV F t u ∂(unitSphereProb d) := by funext F; rfl
  rw [e]
  exact h1.sub (h2.const_mul _)

/-- The pairings of a distribution with the countable generating family. -/
def evGen (T : DistRd d) : ℕ × ℕ → ℝ := fun j => T (HigherDimLQGMetric.distGen ⊤ j)

theorem measurable_evGen : Measurable (evGen (d := d)) := by
  refine measurable_pi_iff.2 fun j => ?_
  exact (HigherDimLQGMetric.measurable_distOn_iff (g := id)).1 measurable_id _

theorem injective_evGen : Function.Injective (evGen (d := d)) :=
  HigherDimLQGMetric.injective_distOn_pairings ⊤

theorem measurableEmbedding_evGen : MeasurableEmbedding (evGen (d := d)) :=
  measurable_evGen.measurableEmbedding injective_evGen

/-- `T` is the fine limit of `F` along the times `τ`. -/
def IsFineLim (τ : ℕ → ℕ) (F : ℝ × Rd d → ℝ) (T : DistRd d) : Prop :=
  ∀ j : ℕ × ℕ, Tendsto (fun k => pairN F (τ k) (HigherDimLQGMetric.distGen ⊤ j)) atTop (𝓝 (evGen T j))

open Classical in
/-- **The fine limit** `𝔉(F)` of a path along `τ` (`0` if there is none). -/
def fineLim (τ : ℕ → ℕ) (F : ℝ × Rd d → ℝ) : DistRd d :=
  if h : ∃ T, IsFineLim τ F T then h.choose else 0

theorem isFineLim_fineLim {τ : ℕ → ℕ} {F : ℝ × Rd d → ℝ} (h : ∃ T, IsFineLim τ F T) :
    IsFineLim τ F (fineLim τ F) := by
  unfold fineLim
  split_ifs
  exact h.choose_spec

theorem IsFineLim.unique {τ : ℕ → ℕ} {F : ℝ × Rd d → ℝ} {T T' : DistRd d} (h : IsFineLim τ F T)
    (h' : IsFineLim τ F T') : T = T' :=
  injective_evGen (funext fun j => tendsto_nhds_unique (h j) (h' j))

theorem IsFineLim.fineLim_eq {τ : ℕ → ℕ} {F : ℝ × Rd d → ℝ} {T : DistRd d} (h : IsFineLim τ F T) :
    fineLim τ F = T :=
  (isFineLim_fineLim ⟨T, h⟩).unique h

theorem measurable_fineLim (τ : ℕ → ℕ) : Measurable (fineLim (d := d) τ) := by
  classical
  set f : ℕ → (ℝ × Rd d → ℝ) → ℕ × ℕ → ℝ := fun k F j => pairN F (τ k) (HigherDimLQGMetric.distGen ⊤ j) with hf
  have hfm : ∀ k, Measurable (f k) := fun k => measurable_pi_iff.2 fun j => measurable_pairN _ _
  set G : Set (ℝ × Rd d → ℝ) := {F | ∃ T, IsFineLim τ F T} with hG
  -- the good set: the limits exist and form the pairings of a distribution
  have hGe : G = {F | ∃ c, Tendsto (fun k => f k F) atTop (𝓝 c)} ∩
      (fun F => limUnder atTop fun k => f k F) ⁻¹' range (evGen (d := d)) := by
    ext F
    simp only [hG, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_range, IsFineLim]
    constructor
    · rintro ⟨T, hT⟩
      have ht : Tendsto (fun k => f k F) atTop (𝓝 (evGen T)) := tendsto_pi_nhds.2 hT
      exact ⟨⟨_, ht⟩, T, ht.limUnder_eq.symm⟩
    · rintro ⟨⟨c, hc⟩, T, hT⟩
      refine ⟨T, fun j => ?_⟩
      rw [hT, hc.limUnder_eq]
      exact tendsto_pi_nhds.1 hc j
  have hlim : Measurable fun F => limUnder atTop fun k => f k F :=
    (StronglyMeasurable.limUnder (l := atTop) (f := f) fun k => (hfm k).stronglyMeasurable).measurable
  have hGm : MeasurableSet G := by
    rw [hGe]
    exact (measurableSet_exists_tendsto hfm).inter (hlim measurableEmbedding_evGen.measurableSet_range)
  refine (HigherDimLQGMetric.measurable_distOn_iff).2 ?_
  -- it suffices to test against the generating family
  have hgen : ∀ j : ℕ × ℕ, Measurable fun F : ℝ × Rd d → ℝ =>
      fineLim τ F (HigherDimLQGMetric.distGen (d := d) ⊤ j) := by
    intro j
    have e : (fun F : ℝ × Rd d → ℝ => fineLim τ F (HigherDimLQGMetric.distGen (d := d) ⊤ j)) =
        G.indicator fun F => (limUnder atTop fun k => f k F) j := by
      funext F
      by_cases hF : F ∈ G
      · rw [indicator_of_mem hF]
        have h : Tendsto (fun k => f k F) atTop (𝓝 (evGen (fineLim τ F))) :=
          tendsto_pi_nhds.2 (isFineLim_fineLim hF)
        rw [h.limUnder_eq]
        rfl
      · rw [indicator_of_notMem hF]
        have hF' : ¬ ∃ T, IsFineLim τ F T := hF
        unfold fineLim
        split_ifs
        rfl
    rw [e]
    exact ((measurable_pi_apply j).comp hlim).indicator hGm
  have hm : Measurable (fineLim (d := d) τ) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (HigherDimLQGMetric.DistOn.measurableSpace ⊤) ≤ _
    rw [HigherDimLQGMetric.distOn_measurableSpace_eq_comap, MeasurableSpace.comap_comp]
    refine Measurable.comap_le (measurable_pi_iff.2 fun j => hgen j)
  intro φ
  exact (HigherDimLQGMetric.measurable_distOn_iff (g := id)).1 measurable_id φ |>.comp hm

/-- The field map `𝔥(F, u) = 𝔉(F) + u`. -/
def fieldMap (τ : ℕ → ℕ) (F : ℝ × Rd d → ℝ) (u : DistRd d) : DistRd d := fineLim τ F + u

theorem measurable_fieldMap (τ : ℕ → ℕ) :
    Measurable fun p : (ℝ × Rd d → ℝ) × DistRd d => fieldMap τ p.1 p.2 :=
  ((measurable_fineLim τ).comp measurable_fst).add measurable_snd

end PartA

/-! ## Part B: the fine limit of a rooted path -/

section PartB

open CriticalCase.Chaos (radialProj)

variable [NeZero d]

omit [NeZero d] in
theorem fs_kapD_eq_kDer (u : ℝ) (w : Rd d) : CriticalCase.Chaos.Rooting.kapD u w = kDer w u :=
  (CriticalCase.Chaos.Rooting.hasDerivAt_kap u w).unique (hasDerivAt_kk_expPos w u)

omit [NeZero d] in
/-- The radial projection at a positive scale, with the kernel derivative of RDEF. -/
theorem fs_radialProj_eq (x y : Rd d) (ζ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    radialProj x y ζ t = CriticalCase.Chaos.Rooting.kap t (y - x) * ζ t -
      ∫ u in (0 : ℝ)..t, kDer (y - x) u * ζ u := by
  rw [CriticalCase.Chaos.Rooting.radialProj_of_pos x y ζ ht]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [fs_kapD_eq_kDer, mul_comm]

omit [NeZero d] in
/-- `γ G_s(y − x)` is the radial projection of the drift `u ↦ γ u` (integration by parts). -/
theorem fs_radialProj_mul_id (γ : ℝ) (x y : Rd d) (s : ℝ) :
    radialProj x y (fun u => γ * u) s = γ * ConformalDimension.Chaos.bandG s (y - x) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [CriticalCase.Chaos.Rooting.radialProj_of_neg x y _ hs, ConformalDimension.Chaos.bandG_of_nonpos hs.le,
      mul_zero]
  · rw [CriticalCase.Chaos.Rooting.radialProj_zero, ConformalDimension.Chaos.bandG_of_nonpos le_rfl]; ring
  · rw [CriticalCase.Chaos.Rooting.radialProj_of_pos x y _ hs]
    have h := CriticalCase.Chaos.Rooting.bandG_min_sub_add_integral (y - x) hs hs
    rw [min_self] at h
    have e : (∫ r in (0 : ℝ)..s, CriticalCase.Chaos.Rooting.kapD r (y - x) * min r s) =
        ∫ r in (0 : ℝ)..s, CriticalCase.Chaos.Rooting.kapD r (y - x) * r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.le] at hr
      simp only [min_eq_left hr.2]
    have e2 : (∫ u in (0 : ℝ)..s, γ * u * CriticalCase.Chaos.Rooting.kapD u (y - x)) =
        γ * ∫ r in (0 : ℝ)..s, CriticalCase.Chaos.Rooting.kapD r (y - x) * r := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext u; ring
    rw [e2]
    rw [e] at h
    have h3 : (∫ r in (0 : ℝ)..s, CriticalCase.Chaos.Rooting.kapD r (y - x) * r) =
        CriticalCase.Chaos.Rooting.kap s (y - x) * s - ConformalDimension.Chaos.bandG s (y - x) := by linarith
    rw [h3]; ring

omit [NeZero d] in
theorem fs_continuous_radialProj (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ) {t : ℝ} (ht : 0 < t) :
    Continuous fun y => radialProj x y ζ t := by
  have e : (fun y => radialProj x y ζ t) = fun y => CriticalCase.Chaos.Rooting.kap t (y - x) * ζ t -
      ∫ u in (0 : ℝ)..t, kDer (y - x) u * ζ u := funext fun y => fs_radialProj_eq x y ζ ht
  rw [e]
  refine ((CriticalCase.Chaos.Rooting.continuous_kap.comp
    (continuous_const.prodMk (continuous_id.sub continuous_const))).mul continuous_const).sub ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (y : Rd d) (u : ℝ) => kDer (y - x) u * ζ u)
    ((continuous_kDer.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
      (hζ.comp continuous_snd)) 0 t

theorem fs_tendsto_lin_exp : Tendsto (fun t : ℝ => (1 + t) * Real.exp (-t)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_one] at h2
  have h := h1.add h2
  simp only [add_zero] at h
  refine h.congr fun t => ?_
  ring

omit [NeZero d] in
theorem fs_nonneg_of_linGrowth {ζ : ℝ → ℝ} {C : ℝ} (hC : ∀ s, |ζ s| ≤ C * (1 + |s|)) : 0 ≤ C := by
  have := hC 0; simp only [abs_zero, add_zero, mul_one] at this; linarith [abs_nonneg (ζ 0)]

/-- The Fubini integrability behind `integrable_psiA` (RDEF), exported. -/
theorem fs_integrable_kDer_prod (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) :
    Integrable (fun p : Rd d × ℝ => kDer (p.1 - x) p.2 * ζ p.2)
      ((volume : Measure (Rd d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨C, hC⟩ := hζg
  have hC0 : 0 ≤ C := fs_nonneg_of_linGrowth hC
  obtain ⟨M, -, hM⟩ := exists_abs_kDer_le (d := d)
  set G : Rd d → ℝ := fun v => kDer v 0 with hG_def
  have hGc : Continuous G := continuous_kDer.comp (continuous_id.prodMk continuous_const)
  have hGs : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Rd d) 2) fun v hv => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hv
    refine (hM v 0).2 ?_
    rwa [Real.exp_zero, one_mul]
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGs
  set K₀ : ℝ := ∫ v, |G v| with hK₀
  have hK₀0 : 0 ≤ K₀ := integral_nonneg fun v => abs_nonneg _
  set F : Rd d × ℝ → ℝ := fun p => kDer (p.1 - x) p.2 * ζ p.2 with hF_def
  have hFc : Continuous F :=
    (continuous_kDer.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
      (hζ.comp continuous_snd)
  have hFsec : ∀ s, (fun y => F (y, s)) = fun y => G (Real.exp s • (y - x)) * ζ s := by
    intro s; funext y; simp only [hF_def, hG_def]; rw [kDer_eq_smul]
  have hnorm : ∀ s, ∫ y, ‖F (y, s)‖ = |ζ s| * (|((Real.exp s) ^ d)⁻¹| * K₀) := by
    intro s
    have e : ∀ y, ‖F (y, s)‖ = |G (Real.exp s • (y - x))| * |ζ s| := fun y => by
      have h : F (y, s) = G (Real.exp s • (y - x)) * ζ s := congrFun (hFsec s) y
      rw [h, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp_rw [e]
    rw [integral_mul_const, mul_comm]
    congr 1
    rw [integral_sub_right_eq_self (fun y => |G (Real.exp s • y)|) x,
      Measure.integral_comp_smul volume (fun v => |G v|) (Real.exp s), HigherDimLQGMetric.finrank_rd, smul_eq_mul]
  have hprofile : IntegrableOn (fun s : ℝ => |ζ s| * (|((Real.exp s) ^ d)⁻¹| * K₀)) (Ioi 0) := by
    have hb : Integrable fun s : ℝ => C * K₀ * ((1 + |s|) * Real.exp (-|s|)) :=
      ConformalDimension.Field.integrable_one_add_abs_mul_exp_neg_abs.const_mul _
    refine hb.integrableOn.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => ?_))
    have hs0 : 0 < s := hs
    have he : |((Real.exp s) ^ d)⁻¹| ≤ Real.exp (-|s|) := by
      rw [abs_of_pos hs0, abs_of_pos (by positivity), Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos s) ?_
      exact le_self_pow₀ (Real.one_le_exp hs0.le) (NeZero.ne d)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc |ζ s| * (|((Real.exp s) ^ d)⁻¹| * K₀) ≤ (C * (1 + |s|)) * (Real.exp (-|s|) * K₀) :=
          mul_le_mul (hC s) (mul_le_mul_of_nonneg_right he hK₀0) (by positivity) (by positivity)
      _ = C * K₀ * ((1 + |s|) * Real.exp (-|s|)) := by ring
  rw [integrable_prod_iff' hFc.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun s => ?_, ?_⟩
  · rw [hFsec s]
    exact ((hGi.comp_smul (Real.exp_pos s).ne').comp_sub_right x).mul_const _
  · simp_rw [hnorm]
    exact hprofile

/-- `∫ y, φ(y) ∫_0^t kDer(y − x, u) ζ_u du → ∫ φ psiA` (dominated convergence). -/
theorem fs_tendsto_pair_psiA (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) (φ : TestRd d) :
    Tendsto (fun t : ℝ => ∫ y, φ y * ∫ u in (0 : ℝ)..t, kDer (y - x) u * ζ u) atTop
      (𝓝 (∫ y, φ y * psiA x ζ y)) := by
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hint := (fs_integrable_kDer_prod x hζ hζg).norm.integral_prod_left
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => B * ∫ u in Ioi 0, ‖kDer (y - x) u * ζ u‖) ?_ ?_ (hint.const_mul B) ?_
  · refine Eventually.of_forall fun t => (φ.continuous.mul ?_).aestronglyMeasurable
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (y : Rd d) (u : ℝ) => kDer (y - x) u * ζ u)
      ((continuous_kDer.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
        (hζ.comp continuous_snd)) 0 t
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    refine mul_le_mul (hB y) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB y))
    rw [intervalIntegral.integral_of_le ht]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_set ((integrableOn_kDer_mul (y - x) hζ).norm)
      (ae_of_all _ fun u => norm_nonneg _) (ae_of_all _ Ioc_subset_Ioi_self)
  · refine ae_of_all _ fun y => tendsto_const_nhds.mul ?_
    exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_kDer_mul (y - x) hζ) tendsto_id

theorem fs_integrableOn_lin {C : ℝ} (t : ℝ) :
    Integrable (fun u : ℝ => C * (1 + |u|)) (volume.restrict (Ioc (0 : ℝ) t)) :=
  (Continuous.integrableOn_Icc (by fun_prop) (a := 0) (b := t)).mono_set Ioc_subset_Icc_self

/-- Fubini on the sphere: `∫ σ(du') ∫_0^t kDer(u' − x, u) ζ_u du = ∫_0^t sphD x u ζ_u du`. -/
theorem fs_integral_sphere_inner (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u', (∫ u in (0 : ℝ)..t, kDer (u' - x) u * ζ u) ∂(unitSphereProb d) =
      ∫ u in (0 : ℝ)..t, sphD x u * ζ u := by
  have := HigherDimLQGMetric.isProbabilityMeasure_unitSphereProb (d := d) (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  obtain ⟨C, hC⟩ := hζg
  obtain ⟨M, hM0, hM⟩ := exists_abs_kDer_le (d := d)
  simp only [intervalIntegral.integral_of_le ht]
  have hcont : Continuous fun p : Rd d × ℝ => kDer (p.1 - x) p.2 * ζ p.2 :=
    (continuous_kDer.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
      (hζ.comp continuous_snd)
  have hI : Integrable (fun p : Rd d × ℝ => kDer (p.1 - x) p.2 * ζ p.2)
      ((unitSphereProb d).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    refine Integrable.mono' ((integrable_const M).mul_prod (fs_integrableOn_lin (C := C) t))
      hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hM _ _).1 (hC _) (abs_nonneg _) hM0
  rw [integral_integral_swap (f := fun u' u => kDer (u' - x) u * ζ u) hI]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [integral_mul_const]
  rfl

omit [NeZero d] in
/-- `sphKk x t ζ_t → 0` (`ζ` of linear growth). -/
theorem fs_tendsto_sphKk_mul (hd : 2 ≤ d) (x : Rd d) {ζ : ℝ → ℝ}
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) :
    Tendsto (fun t : ℝ => sphKk x t * ζ t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hζg
  have hC0 : 0 ≤ C := fs_nonneg_of_linGrowth hC
  refine squeeze_zero_norm' ?_ ((fs_tendsto_lin_exp.const_mul (2 ^ d * 2 * C)).trans_eq (by rw [mul_zero]))
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h1 : |sphKk x t| ≤ 2 ^ d * 2 * Real.exp (-t) := by
    have := abs_deriv_bX_le hd x ht
    rwa [(hasDerivAt_bX ht x).deriv] at this
  rw [Real.norm_eq_abs, abs_mul]
  have h2 := hC t
  rw [abs_of_pos ht] at h2
  calc |sphKk x t| * |ζ t| ≤ (2 ^ d * 2 * Real.exp (-t)) * (C * (1 + t)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 2 ^ d * 2 * C * ((1 + t) * Real.exp (-t)) := by ring

omit [NeZero d] in
theorem fs_integral_kap (x : Rd d) (t : ℝ) : ∫ y, CriticalCase.Chaos.Rooting.kap t (y - x) =
    ((Real.exp t) ^ d)⁻¹ * ∫ v, ConformalDimension.Field.kk d v := by
  have e1 : (fun y : Rd d => CriticalCase.Chaos.Rooting.kap t (y - x)) =
      fun y => (fun v : Rd d => ConformalDimension.Field.kk d (Real.exp t • v)) (y - x) := rfl
  rw [e1, integral_sub_right_eq_self (fun v : Rd d => ConformalDimension.Field.kk d (Real.exp t • v)) x]
  have e2 := Measure.integral_comp_smul (volume : Measure (Rd d)) (ConformalDimension.Field.kk d) (Real.exp t)
  rw [e2, HigherDimLQGMetric.finrank_rd, smul_eq_mul, abs_of_pos (by positivity)]

omit [NeZero d] in
theorem fs_integrable_kap (x : Rd d) (t : ℝ) : Integrable fun y => CriticalCase.Chaos.Rooting.kap t (y - x) :=
  ((ConformalDimension.Field.continuous_kk.integrable_of_hasCompactSupport
    ConformalDimension.Field.hasCompactSupport_kk).comp_smul (Real.exp_pos t).ne').comp_sub_right x

omit [NeZero d] in
theorem fs_kap_nonneg (t : ℝ) (w : Rd d) : 0 ≤ CriticalCase.Chaos.Rooting.kap t w :=
  ConformalDimension.Field.kk_nonneg _

/-- `ζ_t ∫ φ(y) k(e^t(y − x)) dy → 0` (`ζ` of linear growth). -/
theorem fs_tendsto_kap_mul (x : Rd d) {ζ : ℝ → ℝ} (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|))
    (φ : TestRd d) :
    Tendsto (fun t : ℝ => (∫ y, φ y * CriticalCase.Chaos.Rooting.kap t (y - x)) * ζ t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hζg
  have hC0 : 0 ≤ C := fs_nonneg_of_linGrowth hC
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hK0 : 0 ≤ ∫ v, ConformalDimension.Field.kk d v :=
    integral_nonneg fun v => ConformalDimension.Field.kk_nonneg v
  refine squeeze_zero_norm' ?_ ((fs_tendsto_lin_exp.const_mul
    (B * (∫ v, ConformalDimension.Field.kk d v) * C)).trans_eq (by rw [mul_zero]))
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hbd : |∫ y, φ y * CriticalCase.Chaos.Rooting.kap t (y - x)| ≤
      B * (((Real.exp t) ^ d)⁻¹ * ∫ v, ConformalDimension.Field.kk d v) := by
    rw [← fs_integral_kap x t, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
      ((fs_integrable_kap x t).const_mul B) (ae_of_all _ fun y => ?_))
    show |φ y * CriticalCase.Chaos.Rooting.kap t (y - x)| ≤ B * CriticalCase.Chaos.Rooting.kap t (y - x)
    rw [abs_mul, abs_of_nonneg (fs_kap_nonneg t (y - x))]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans (hB y)) (fs_kap_nonneg t (y - x))
  have he : ((Real.exp t) ^ d)⁻¹ ≤ Real.exp (-t) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos t) (le_self_pow₀ (Real.one_le_exp ht.le) (NeZero.ne d))
  have h2 := hC t
  rw [abs_of_pos ht] at h2
  rw [Real.norm_eq_abs, abs_mul]
  calc |∫ y, φ y * CriticalCase.Chaos.Rooting.kap t (y - x)| * |ζ t|
      ≤ (B * (Real.exp (-t) * ∫ v, ConformalDimension.Field.kk d v)) * (C * (1 + t)) := by
        refine mul_le_mul (hbd.trans ?_) h2 (abs_nonneg _) (by positivity)
        gcongr
    _ = B * (∫ v, ConformalDimension.Field.kk d v) * C * ((1 + t) * Real.exp (-t)) := by ring

omit [NeZero d] in
theorem fs_integrable_test_mul (φ : TestRd d) {g : Rd d → ℝ} (hg : Continuous g) :
    Integrable fun y => φ y * g y :=
  (φ.continuous.mul hg).integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_right (f' := g))

omit [NeZero d] in
theorem fs_continuous_innerI (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ) (t : ℝ) :
    Continuous fun y : Rd d => ∫ u in (0 : ℝ)..t, kDer (y - x) u * ζ u :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (y : Rd d) (u : ℝ) => kDer (y - x) u * ζ u)
    ((continuous_kDer.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
      (hζ.comp continuous_snd)) 0 t

omit [NeZero d] in
theorem fs_continuous_kap_sub (x : Rd d) (t : ℝ) :
    Continuous fun y => CriticalCase.Chaos.Rooting.kap t (y - x) :=
  ConformalDimension.Field.continuous_kk.comp ((continuous_sub_right x).const_smul (Real.exp t))

omit [NeZero d] in
theorem fs_locallyIntegrable_rootFieldDens (hd : 2 ≤ d) (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) : LocallyIntegrable (rootFieldDens x ζ) := by
  have := Fact.mk (show 0 < d by omega)
  have : NeZero d := ⟨by omega⟩
  have e : rootFieldDens x ζ = fun y => cX x ζ - psiA x ζ y := funext (rootFieldDens_eq hd x hζ hζg)
  rw [e]
  exact (locallyIntegrable_const _).sub (integrable_psiA x hζ hζg).locallyIntegrable

/-- **L1–L5**: the normalized pairing of the radial projection converges to `∫ φ ψ_ζ`. -/
theorem fs_tendsto_pair_radialProj (hd : 2 ≤ d) (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) (φ : TestRd d) :
    Tendsto (fun t : ℝ => (∫ y, φ y * radialProj x y ζ t) -
        (∫ y, φ y) * ∫ u, radialProj x u ζ t ∂(unitSphereProb d)) atTop
      (𝓝 (∫ y, φ y * rootFieldDens x ζ y)) := by
  have hlim : Tendsto (fun t : ℝ => ((∫ y, φ y * CriticalCase.Chaos.Rooting.kap t (y - x)) * ζ t -
        ∫ y, φ y * ∫ u in (0 : ℝ)..t, kDer (y - x) u * ζ u) -
        (∫ y, φ y) * (sphKk x t * ζ t - ∫ u in (0 : ℝ)..t, sphD x u * ζ u)) atTop
      (𝓝 ((0 - ∫ y, φ y * psiA x ζ y) - (∫ y, φ y) * (0 - cX x ζ))) :=
    ((fs_tendsto_kap_mul x hζg φ).sub (fs_tendsto_pair_psiA x hζ hζg φ)).sub
      (tendsto_const_nhds.mul ((fs_tendsto_sphKk_mul hd x hζg).sub
        (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_sphD_mul hd x hζ hζg) tendsto_id)))
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have htarget : ∫ y, φ y * rootFieldDens x ζ y =
      (0 - ∫ y, φ y * psiA x ζ y) - (∫ y, φ y) * (0 - cX x ζ) := by
    have e : (fun y => φ y * rootFieldDens x ζ y) = fun y => φ y * cX x ζ - φ y * psiA x ζ y := by
      funext y; rw [rootFieldDens_eq hd x hζ hζg, mul_sub]
    rw [e, integral_sub (fs_integrable_test_mul φ continuous_const)
      ((integrable_psiA x hζ hζg).bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ hB)), integral_mul_const]
    ring
  rw [htarget]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e1 : (fun y => φ y * radialProj x y ζ t) = fun y =>
      (φ y * CriticalCase.Chaos.Rooting.kap t (y - x)) * ζ t -
        φ y * ∫ u in (0 : ℝ)..t, kDer (y - x) u * ζ u := by
    funext y; rw [fs_radialProj_eq x y ζ ht]; ring
  have e2 : (fun u => radialProj x u ζ t) = fun u =>
      CriticalCase.Chaos.Rooting.kap t (u - x) * ζ t - ∫ s in (0 : ℝ)..t, kDer (u - x) s * ζ s :=
    funext fun u => fs_radialProj_eq x u ζ ht
  rw [e1, e2, integral_sub ((fs_integrable_test_mul φ (fs_continuous_kap_sub x t)).mul_const _)
      (fs_integrable_test_mul φ (fs_continuous_innerI x hζ t)), integral_mul_const,
    integral_sub ((HigherDimLQGMetric.integrable_unitSphereProb_of_continuous (fs_continuous_kap_sub x t)).mul_const _)
      (HigherDimLQGMetric.integrable_unitSphereProb_of_continuous (fs_continuous_innerI x hζ t)),
    integral_mul_const, fs_integral_sphere_inner x hζ hζg ht.le]
  rfl

omit [NeZero d] in
theorem fs_pairN_eq {F : ℝ × Rd d → ℝ} {t : ℝ} (hF : Continuous fun y => F (t, y)) (φ : TestRd d) :
    pairN F t φ = (∫ y, φ y * F (t, y)) - (∫ y, φ y) * ∫ u, F (t, u) ∂(unitSphereProb d) := by
  unfold pairN
  simp only [sliceV_of_continuous hF]

/-- **Part B**: adding the radial projection of a continuous `ζ` of linear growth to a path with continuous slices adds
`ψ_ζ = rootFieldDens x ζ` to its fine limit. -/
theorem isFineLim_add_radialProj (hd : 2 ≤ d) {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) {F : ℝ × Rd d → ℝ}
    (hF : ∀ t : ℝ, Continuous fun y => F (t, y)) {T : DistRd d} (hT : IsFineLim τ F T) (x : Rd d)
    {ζ : ℝ → ℝ} (hζ : Continuous ζ) (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) :
    IsFineLim τ (fun p => F p + radialProj x p.2 ζ p.1) (T + GMCTilings.distOfFun (rootFieldDens x ζ)) := by
  intro j
  have hτ' : Tendsto (fun k => ((τ k : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hτ
  have hlim := (hT j).add ((fs_tendsto_pair_radialProj hd x hζ hζg
    (HigherDimLQGMetric.distGen (d := d) ⊤ j)).comp hτ')
  have ev : evGen (T + GMCTilings.distOfFun (rootFieldDens x ζ)) j = evGen T j +
      ∫ y, (HigherDimLQGMetric.distGen (d := d) ⊤ j) y * rootFieldDens x ζ y := by
    rw [← GMCTilings.distOfFun_apply (fs_locallyIntegrable_rootFieldDens hd x hζ hζg)]
    rfl
  rw [ev]
  refine hlim.congr' ?_
  filter_upwards [hτ'.eventually (eventually_gt_atTop 0)] with k hk
  have hR := fs_continuous_radialProj x hζ hk
  rw [fs_pairN_eq (F := fun p => F p + radialProj x p.2 ζ p.1) ((hF _).add hR), fs_pairN_eq (hF _)]
  simp only [mul_add, Function.comp_apply]
  rw [integral_add (fs_integrable_test_mul _ (hF _)) (fs_integrable_test_mul _ hR),
    integral_add (HigherDimLQGMetric.integrable_unitSphereProb_of_continuous (hF _))
      (HigherDimLQGMetric.integrable_unitSphereProb_of_continuous hR)]
  ring

end PartB

/-! ## Part C: the fine limit of the band field, and the mark -/

section PartC

open HigherDimLQGMetric (wnsFn wnsFine gramVec subTheta)
open ConformalDimension.Chaos (bandT bandG bandField)

variable [NeZero d]

theorem fs_memLp_band (t : ℝ) (φ : TestRd d) :
    MemLp (wnsFn (Ioo (Real.exp (-t)) 1) (φ : Rd d → ℝ)) 2 volume :=
  HigherDimLQGMetric.memLp_wnsFn_of_subset measurableSet_Ioo (Ioo_subset_Ioo_left (Real.exp_pos _).le)
    (HigherDimLQGMetric.memLp_wnsFn_fine one_pos φ)

/-- The band vector `v_t(φ) = ∫ φ(y) bandT t y dy` of a test function (scales `(e^{-t}, 1)`). -/
def fsVt (t : ℝ) (φ : TestRd d) : WN d := (fs_memLp_band t φ).toLp _

theorem coeFn_fsVt (t : ℝ) (φ : TestRd d) :
    (fsVt t φ : ℝ × Rd d → ℝ) =ᵐ[volume] wnsFn (Ioo (Real.exp (-t)) 1) (φ : Rd d → ℝ) :=
  MemLp.coeFn_toLp _

omit [NeZero d] in
theorem fs_norm_bandT_sq_le (t : ℝ) (R : ℝ) : ∃ C : ℝ, ∀ y : Rd d, ‖y‖ ≤ R → ‖bandT t y‖ ^ 2 ≤ C :=
  ⟨max t 0, fun y _ => by
    rw [← ConformalDimension.Chaos.bandT_max_zero t y, ConformalDimension.Chaos.norm_bandT_sq (le_max_right _ _)]⟩

omit [NeZero d] in
theorem fs_measurable_bandKernel (t : ℝ) :
    Measurable fun q : Rd d × (ℝ × Rd d) =>
      HigherDimLFPP.bandKernel (HigherDimLQGMetric.kappa0 d) (Real.exp (-t)) 1 q.1 q.2 := by
  classical
  have hκ := ConformalDimension.Field.isLFPPKernel_kappa0 (d := d)
  have hK : Measurable fun q : Rd d × (ℝ × Rd d) =>
      HigherDimLFPP.scaleKernel (HigherDimLQGMetric.kappa0 d) q.2.1 (q.1 - q.2.2) := by
    unfold HigherDimLFPP.scaleKernel
    exact (measurable_snd.fst.pow_const _).mul (hκ.continuous.measurable.comp
      (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
  unfold HigherDimLFPP.bandKernel
  simp only [indicator_apply]
  exact Measurable.ite (measurableSet_Ioo.preimage measurable_snd.fst) hK measurable_const

omit [NeZero d] in
theorem fs_integral_mul_bandKernel (t : ℝ) (φ : TestRd d) (p : ℝ × Rd d) :
    ∫ y, φ y * HigherDimLFPP.bandKernel (HigherDimLQGMetric.kappa0 d) (Real.exp (-t)) 1 y p =
      wnsFn (Ioo (Real.exp (-t)) 1) (φ : Rd d → ℝ) p := by
  unfold HigherDimLFPP.bandKernel wnsFn HigherDimLQGMetric.wnsConv
  by_cases h : p.1 ∈ Ioo (Real.exp (-t)) 1
  · simp only [indicator_of_mem h]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  · simp only [indicator_of_notMem h, mul_zero, integral_zero]

theorem fs_integral_mul_inner_bandT (t : ℝ) (φ : TestRd d) (g : WN d) :
    ∫ y, φ y * ⟪bandT t y, g⟫ = ⟪fsVt t φ, g⟫ :=
  HigherDimLQGMetric.wns_integral_mul_inner (fs_measurable_bandKernel t)
    (fun y => HigherDimLFPP.coeFn_bandVec ConformalDimension.Field.isLFPPKernel_kappa0 (Real.exp_pos _) 1 y)
    (fs_norm_bandT_sq_le t) φ.continuous φ.hasCompactSupport
    ((coeFn_fsVt t φ).trans (ae_of_all _ fun p => (fs_integral_mul_bandKernel t φ p).symm)) g

omit [NeZero d] in
theorem fs_continuous_bandT (t : ℝ) : Continuous (bandT (d := d) t) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ z, ‖bandT t z - bandT t y‖ = Real.sqrt (2 * bandG t (0 : Rd d) - 2 * bandG t (z - y)) := by
    intro z
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ConformalDimension.Chaos.inner_bandT, ConformalDimension.Chaos.inner_bandT,
      ConformalDimension.Chaos.inner_bandT]
    simp only [min_self, sub_self]
    congr 1; ring
  simp_rw [e]
  have hc : Continuous fun z => Real.sqrt (2 * bandG t (0 : Rd d) - 2 * bandG t (z - y)) :=
    (continuous_const.sub (continuous_const.mul
      ((ConformalDimension.Chaos.continuous_bandG_left t).comp (continuous_sub_right y)))).sqrt
  have := hc.tendsto y
  simpa using this

/-- The sphere vector `s_t = ∫ bandT t u dσ(u)`. -/
def fsSt (t : ℝ) : WN d := ∫ u, bandT t u ∂(unitSphereProb d)

omit [NeZero d] in
theorem fs_integrable_bandT_sphere (t : ℝ) : Integrable (bandT (d := d) t) (unitSphereProb d) :=
  HigherDimLQGMetric.integrable_unitSphereProb_of_continuous (fs_continuous_bandT t)

omit [NeZero d] in
theorem fs_inner_fsSt (t : ℝ) (g : WN d) : ⟪fsSt t, g⟫ = ∫ u, ⟪bandT t u, g⟫ ∂(unitSphereProb d) := by
  rw [real_inner_comm, fsSt, ← integral_inner (fs_integrable_bandT_sphere t)]
  exact integral_congr_ae (ae_of_all _ fun u => real_inner_comm _ _)

omit [NeZero d] in
theorem fs_inner_fsSt_fsSt (m n : ℝ) :
    ⟪fsSt (d := d) m, fsSt n⟫ =
      ∫ u, ∫ v, bandG (min n m) (v - u) ∂(unitSphereProb d) ∂(unitSphereProb d) := by
  rw [fs_inner_fsSt]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [real_inner_comm, fs_inner_fsSt]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [ConformalDimension.Chaos.inner_bandT]

omit [NeZero d] in
theorem fs_inner_fsSt_of_le {m n : ℝ} (h : n ≤ m) :
    ⟪fsSt (d := d) m, fsSt n⟫ = ⟪fsSt (d := d) n, fsSt n⟫ := by
  rw [fs_inner_fsSt_fsSt, fs_inner_fsSt_fsSt, min_eq_left h, min_self]

omit [NeZero d] in
theorem fs_norm_fsSt_sub_sq {m n : ℝ} (h : n ≤ m) :
    ‖fsSt (d := d) m - fsSt n‖ ^ 2 = ⟪fsSt (d := d) m, fsSt m⟫ - ⟪fsSt (d := d) n, fsSt n⟫ := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, fs_inner_fsSt_of_le h]
  ring

omit [NeZero d] in
theorem fs_inner_fsSt_self_le (hd : 2 ≤ d) (t : ℝ) : ⟪fsSt (d := d) t, fsSt t⟫ ≤ Real.log 2 + 2 ^ d + 4 := by
  have := HigherDimLQGMetric.isProbabilityMeasure_unitSphereProb (d := d) (by omega)
  rw [fs_inner_fsSt_fsSt, min_self]
  have e : ∀ u, ∫ v, bandG t (v - u) ∂(unitSphereProb d) = ConformalDimension.Chaos.bX t u := fun u => rfl
  simp_rw [e]
  calc ∫ u, ConformalDimension.Chaos.bX t u ∂(unitSphereProb d) ≤
        ∫ _u, (Real.log 2 + 2 ^ d + 4) ∂(unitSphereProb d) :=
        integral_mono (HigherDimLQGMetric.integrable_unitSphereProb_of_continuous
          (ConformalDimension.Chaos.continuous_bX.comp (Continuous.prodMk_right t)))
          (integrable_const _) fun u => ConformalDimension.Chaos.bX_le hd t u
    _ = _ := by simp

omit [NeZero d] in
theorem fs_cauchySeq_fsSt (hd : 2 ≤ d) : CauchySeq fun n : ℕ => fsSt (d := d) n := by
  set A : ℕ → ℝ := fun n => ⟪fsSt (d := d) n, fsSt n⟫ with hA
  have hmono : Monotone A := by
    intro n m hnm
    have h := fs_norm_fsSt_sub_sq (d := d) (Nat.cast_le.2 hnm)
    have h0 := sq_nonneg ‖fsSt (d := d) m - fsSt n‖
    simp only [hA]; linarith
  have hbdd : BddAbove (range A) := ⟨_, forall_mem_range.2 fun n => fs_inner_fsSt_self_le hd n⟩
  have hc : CauchySeq A := (tendsto_atTop_ciSup hmono hbdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq] at h
  rw [dist_eq_norm]
  have h2 := fs_norm_fsSt_sub_sq (d := d) (Nat.cast_le.2 hn)
  have h3 : ‖fsSt (d := d) n - fsSt N‖ ^ 2 < ε ^ 2 := by
    rw [h2]; exact (le_abs_self _).trans_lt h
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h3

/-- `s_∞ = lim s_n`. -/
def fsSinf (d : ℕ) : WN d := limUnder atTop fun n : ℕ => fsSt (d := d) n

omit [NeZero d] in
theorem fs_tendsto_fsSt (hd : 2 ≤ d) : Tendsto (fun n : ℕ => fsSt (d := d) n) atTop (𝓝 (fsSinf d)) :=
  (fs_cauchySeq_fsSt hd).tendsto_limUnder

theorem fs_tendsto_fsVt (φ : TestRd d) :
    Tendsto (fun t : ℝ => fsVt t φ) atTop (𝓝 (wnsFine 1 φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hF := HigherDimLQGMetric.coeFn_wnsFine (d := d) one_pos φ
  have hm0 := HigherDimLQGMetric.memLp_wnsFn_fine (d := d) one_pos φ
  have hsq : ∀ t, ‖fsVt t φ - wnsFine 1 φ‖ ^ 2 =
      ∫ p, (wnsFn (Ioo (Real.exp (-t)) 1) (φ : Rd d → ℝ) p - wnsFn (Ioo 0 1) (φ : Rd d → ℝ) p) ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, HigherDimLQGMetric.wns_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (fsVt t φ) (wnsFine 1 φ), coeFn_fsVt t φ, hF] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, sq]
  have hlim0 : Tendsto (fun t : ℝ => ∫ p, (wnsFn (Ioo (Real.exp (-t)) 1) (φ : Rd d → ℝ) p -
      wnsFn (Ioo 0 1) (φ : Rd d → ℝ) p) ^ 2) atTop (𝓝 (∫ _p : ℝ × Rd d, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => wnsFn (Ioo 0 1) (φ : Rd d → ℝ) p ^ 2)
      (Eventually.of_forall fun t => ((fs_memLp_band t φ).aestronglyMeasurable.sub
        hm0.aestronglyMeasurable).pow 2) ?_ hm0.integrable_sq ?_
    · refine Eventually.of_forall fun t => Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [wnsFn]
      by_cases h1 : p.1 ∈ Ioo (Real.exp (-t)) 1
      · have h2 : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨(Real.exp_pos _).trans h1.1, h1.2⟩
        rw [indicator_of_mem h1, indicator_of_mem h2, sub_self, sq, mul_zero]
        exact sq_nonneg _
      · rw [indicator_of_notMem h1, zero_sub, neg_sq]
    · refine ae_of_all _ fun p => ?_
      simp only [wnsFn]
      by_cases h2 : p.1 ∈ Ioo (0 : ℝ) 1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds h2.1)] with t ht
        rw [indicator_of_mem (show p.1 ∈ Ioo (Real.exp (-t)) 1 from ⟨ht, h2.2⟩), indicator_of_mem h2, sub_self,
          sq, mul_zero]
      · have h1 : ∀ t : ℝ, p.1 ∉ Ioo (Real.exp (-t)) 1 := fun t h1 => h2 ⟨(Real.exp_pos _).trans h1.1, h1.2⟩
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
        simp only
        rw [indicator_of_notMem (h1 t), indicator_of_notMem h2, sub_self, sq, mul_zero]
  rw [integral_zero] at hlim0
  have hsq' : Tendsto (fun t => ‖fsVt t φ - wnsFine 1 φ‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]; exact hlim0
  have := hsq'.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- The normalized band vector `V_t(φ) = v_t(φ) − (∫ φ) s_t`, and its limit. -/
def fsV (t : ℝ) (φ : TestRd d) : WN d := fsVt t φ - (∫ y, φ y) • fsSt t

def fsVinf (φ : TestRd d) : WN d := wnsFine 1 φ - (∫ y, φ y) • fsSinf d

theorem fs_tendsto_fsV (hd : 2 ≤ d) (φ : TestRd d) :
    Tendsto (fun n : ℕ => fsV (n : ℝ) φ) atTop (𝓝 (fsVinf φ)) :=
  ((fs_tendsto_fsVt φ).comp tendsto_natCast_atTop_atTop).sub ((fs_tendsto_fsSt hd).const_smul _)

omit [NeZero d] in
/-- A diagonal sequence of times along which countably many errors are `≤ 8^{-k}` eventually. -/
theorem fs_exists_diag (e : ℕ × ℕ → ℕ → ℝ) (he : ∀ j, Tendsto (e j) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, (∀ k, k ≤ τ k) ∧ ∀ j, ∀ᶠ k in atTop, e j (τ k) ≤ (1 / 8 : ℝ) ^ k := by
  have h : ∀ k : ℕ, ∀ᶠ n in atTop, k ≤ n ∧
      ∀ m ∈ Finset.range (k + 1), e (Nat.unpair m) n ≤ (1 / 8 : ℝ) ^ k :=
    fun k => (eventually_ge_atTop k).and ((Filter.eventually_all_finset _).2 fun m _ =>
      (he _).eventually (eventually_le_nhds (by positivity)))
  choose τ hτ using fun k => (h k).exists
  refine ⟨τ, fun k => (hτ k).1, fun j => ?_⟩
  filter_upwards [eventually_ge_atTop (Nat.pair j.1 j.2)] with k hk
  have := (hτ k).2 (Nat.pair j.1 j.2) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  rwa [Nat.unpair_pair] at this

theorem fs_inner_wnsFine_bandT (φ : TestRd d) (t : ℝ) (y : Rd d) :
    ⟪wnsFine 1 φ, bandT t y⟫ = ∫ x, φ x * bandG t (x - y) := by
  have hlim : Tendsto (fun n : ℕ => ⟪fsVt (n : ℝ) φ, bandT t y⟫) atTop (𝓝 ⟪wnsFine 1 φ, bandT t y⟫) :=
    ((fs_tendsto_fsVt φ).comp tendsto_natCast_atTop_atTop).inner tendsto_const_nhds
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
  rw [← fs_integral_mul_inner_bandT]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ConformalDimension.Chaos.inner_bandT, min_eq_right ((Nat.le_ceil t).trans (Nat.cast_le.2 hn))]

omit [NeZero d] in
theorem fs_inner_fsSinf_bandT (hd : 2 ≤ d) (t : ℝ) (y : Rd d) :
    ⟪fsSinf d, bandT t y⟫ = ConformalDimension.Chaos.bX t y := by
  have hlim : Tendsto (fun n : ℕ => ⟪fsSt (d := d) (n : ℝ), bandT t y⟫) atTop (𝓝 ⟪fsSinf d, bandT t y⟫) :=
    (fs_tendsto_fsSt hd).inner tendsto_const_nhds
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
  rw [fs_inner_fsSt]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [ConformalDimension.Chaos.inner_bandT, min_eq_right ((Nat.le_ceil t).trans (Nat.cast_le.2 hn))]

theorem fs_inner_fsVinf_bandT (hd : 2 ≤ d) (φ : TestRd d) (t : ℝ) (y : Rd d) :
    ⟪fsVinf φ, bandT t y⟫ = (∫ x, φ x * bandG t (x - y)) - (∫ x, φ x) * ConformalDimension.Chaos.bX t y := by
  rw [fsVinf, inner_sub_left, real_inner_smul_left, fs_inner_wnsFine_bandT, fs_inner_fsSinf_bandT hd]

omit [NeZero d] in
/-- Borel–Cantelli along a sequence of white-noise vectors converging at rate `8^{-k}`. -/
theorem fs_ae_tendsto_wn {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {v : ℕ → WN d} {v' : WN d}
    (hv : ∀ᶠ k in atTop, ‖v k - v'‖ ^ 2 ≤ (1 / 8 : ℝ) ^ k) :
    ∀ᵐ ω ∂P, Tendsto (fun k => W (v k) ω) atTop (𝓝 (W v' ω)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K, hK⟩ := eventually_atTop.1 hv
  set δ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  set U : ℕ → Ω → ℝ := fun n => W (v (n + K) - v') with hU
  have hbound : ∀ n, P {ω | δ n ≤ |U n ω|} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hm := hW.memLp (v (n + K) - v') 2 ENNReal.ofNat_ne_top
    have h := meas_ge_le_variance_div_sq hm (hδ0 n)
    rw [hW.integral_eq_zero] at h
    simp only [sub_zero] at h
    simp only [hU] at h ⊢
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hW.variance_eq]
    have e : (1 / 8 : ℝ) ^ n / δ n ^ 2 = (1 / 2 : ℝ) ^ n := by
      simp only [hδ]; rw [← pow_mul, mul_comm, pow_mul, ← div_pow]; norm_num
    rw [← e]
    refine div_le_div_of_nonneg_right ((hK (n + K) (Nat.le_add_left K n)).trans ?_) (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n K)
  have hsum : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | δ n ≤ |U n ω|} := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  have hsub : ∀ᵐ ω ∂P, ∀ n, U n ω = W (v (n + K)) ω - W v' ω := ae_all_iff.2 fun n => hW.sub_ae _ _
  filter_upwards [hBC, hsub] with ω hω hω'
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hUt : Tendsto (fun n => U n ω) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hδt
    filter_upwards [hω] with n hn
    simp only [not_le] at hn
    rw [Real.norm_eq_abs]; exact hn.le
  have h := hUt.add (tendsto_const_nhds (x := W v' ω))
  simp only [zero_add] at h
  rw [← tendsto_add_atTop_iff_nat K]
  refine h.congr fun n => ?_
  rw [hω' n]; ring

section Prob

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem fs_ae_integral_band (hW : IsWhiteNoise P W) (t : ℝ) (φ : TestRd d) :
    (fun ω => ∫ y, φ y * bandField P W t y ω) =ᵐ[P] W (fsVt t φ) :=
  HigherDimLQGMetric.wns_ae_integral_mul_eq hW (u := bandT t) (Y := fun y ω => bandField P W t y ω)
    (fun ω => CriticalCase.Chaos.continuous_bandPathFun ω t)
    (fun y => MinkowskiContent.Field.measurable_bandField t y)
    (fun y => (ConformalDimension.Chaos.isBandField_bandField hW).ae_eq t y)
    (fs_norm_bandT_sq_le t) φ.continuous φ.hasCompactSupport (fs_integral_mul_inner_bandT t φ)

omit [NeZero d] in
theorem fs_ae_integral_sphere (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (t : ℝ) :
    (fun ω => ∫ u, bandField P W t u ω ∂(unitSphereProb d)) =ᵐ[P] W (fsSt t) := by
  have := HigherDimLQGMetric.isProbabilityMeasure_unitSphereProb (d := d) (by omega)
  have hψu : Integrable (fun u => (fun _ : Rd d => (1 : ℝ)) u * ‖bandT t u‖ ^ 2) (unitSphereProb d) := by
    refine (integrable_const (max t 0)).congr (ae_of_all _ fun u => ?_)
    simp only [one_mul]
    rw [← ConformalDimension.Chaos.bandT_max_zero t u, ConformalDimension.Chaos.norm_bandT_sq (le_max_right _ _)]
  have hV : ∀ g : WN d, ∫ u, (fun _ : Rd d => (1 : ℝ)) u * ⟪bandT t u, g⟫ ∂(unitSphereProb d) = ⟪fsSt t, g⟫ := by
    intro g; simp only [one_mul]; rw [fs_inner_fsSt]
  have h := ConformalDimension.Field.wn_ae_integral_mul_eq (ν := unitSphereProb d) hW (u := bandT t)
    (Y := fun u ω => bandField P W t u ω) (CriticalCase.Chaos.measurable_bandPathFun_uncurry P W t)
    (fun u => (ConformalDimension.Chaos.isBandField_bandField hW).ae_eq t u)
    measurable_const (integrable_const _) hψu hV
  simpa only [one_mul] using h

theorem fs_ae_pairN_band (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (t : ℝ) (φ : TestRd d) :
    (fun ω => pairN (fun p => bandField P W p.1 p.2 ω) t φ) =ᵐ[P] W (fsV t φ) := by
  filter_upwards [fs_ae_integral_band hW t φ, fs_ae_integral_sphere hd hW t,
    hW.sub_ae (fsVt t φ) ((∫ y, φ y) • fsSt t), hW.smul_ae (∫ y, φ y) (fsSt t)] with ω h1 h2 h3 h4
  rw [fsV, fs_pairN_eq (F := fun p => bandField P W p.1 p.2 ω) (CriticalCase.Chaos.continuous_bandPathFun ω t),
    h3, h4]
  simp only at h1 h2 ⊢
  rw [h1, h2]

omit [NeZero d] in
theorem fs_measurable_bandFun (P : Measure Ω) (W : WN d → Ω → ℝ) :
    Measurable fun ω => (fun p : ℝ × Rd d => bandField P W p.1 p.2 ω) :=
  measurable_pi_iff.2 fun p : ℝ × Rd d => MinkowskiContent.Field.measurable_bandField p.1 p.2

/-- The candidate fine limit `T(ω) = (h − coarse) − W(s_∞)` of the band field. -/
def fsT (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : DistRd d :=
  HigherDimLQGMetric.addConst (ConformalDimension.Field.lgfReal P W ω -
    HigherDimLQGMetric.ofCont (ConformalDimension.Rooting.coarseC P W ω)) (-W (fsSinf d) ω)

theorem fs_ae_fsT_apply (hW : IsWhiteNoise P W) (φ : TestRd d) :
    (fun ω => fsT P W ω φ) =ᵐ[P] W (fsVinf φ) := by
  have h := HigherDimLQGMetric.ae_wnsFine_apply hW (h := ConformalDimension.Field.lgfReal P W)
    (ConformalDimension.Field.lgfReal_ae hW) one_pos (Y := ConformalDimension.Rooting.coarsePt P W)
    (ConformalDimension.Rooting.continuous_coarsePt P W) (ConformalDimension.Rooting.measurable_coarsePt hW)
    (ConformalDimension.Rooting.coarsePt_ae hW) φ
  filter_upwards [h, hW.sub_ae (wnsFine 1 φ) ((∫ x, φ x) • fsSinf d), hW.smul_ae (∫ x, φ x) (fsSinf d)]
    with ω h1 h2 h3
  rw [fsT, HigherDimLQGMetric.addConst_apply, fsVinf, h2, h3]
  have e : ConformalDimension.Rooting.coarseC P W ω =
      ⟨fun x => ConformalDimension.Rooting.coarsePt P W x ω,
        ConformalDimension.Rooting.continuous_coarsePt P W ω⟩ := rfl
  rw [e, h1]; ring

/-- **The fine limit of the band field** (`d ≥ 2`): along a deterministic sequence of times, almost surely the band
field has fine limit `T = (h − coarse) − W(s_∞)`. -/
theorem fs_exists_fineSeq (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      ∀ᵐ ω ∂P, IsFineLim τ (fun p => bandField P W p.1 p.2 ω) (fsT P W ω) := by
  obtain ⟨τ, hτk, hτ⟩ := fs_exists_diag
    (fun j n => ‖fsV (n : ℝ) (HigherDimLQGMetric.distGen (d := d) ⊤ j) -
      fsVinf (HigherDimLQGMetric.distGen (d := d) ⊤ j)‖ ^ 2)
    (fun j => by
      have h := (tendsto_iff_norm_sub_tendsto_zero.1 (fs_tendsto_fsV hd (HigherDimLQGMetric.distGen ⊤ j))).pow 2
      simpa using h)
  refine ⟨τ, tendsto_atTop_mono hτk tendsto_id, ?_⟩
  have h1 : ∀ j, ∀ᵐ ω ∂P, Tendsto (fun k => W (fsV (τ k : ℝ) (HigherDimLQGMetric.distGen (d := d) ⊤ j)) ω)
      atTop (𝓝 (W (fsVinf (HigherDimLQGMetric.distGen (d := d) ⊤ j)) ω)) :=
    fun j => fs_ae_tendsto_wn hW (hτ j)
  have h2 : ∀ j, ∀ᵐ ω ∂P, ∀ k, pairN (fun p => bandField P W p.1 p.2 ω) (τ k)
      (HigherDimLQGMetric.distGen (d := d) ⊤ j) = W (fsV (τ k : ℝ) (HigherDimLQGMetric.distGen (d := d) ⊤ j)) ω :=
    fun j => ae_all_iff.2 fun k => fs_ae_pairN_band hd hW _ _
  have h3 : ∀ j, ∀ᵐ ω ∂P, fsT P W ω (HigherDimLQGMetric.distGen (d := d) ⊤ j) =
      W (fsVinf (HigherDimLQGMetric.distGen (d := d) ⊤ j)) ω :=
    fun j => fs_ae_fsT_apply hW _
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, ae_all_iff.2 h3] with ω hω1 hω2 hω3
  intro j
  rw [evGen, hω3 j]
  exact (hω1 j).congr fun k => (hω2 j k).symm

/-- **The mark** `U = h̄ − 𝔉(H)`. -/
def fsMark (P : Measure Ω) (W : WN d → Ω → ℝ) (τ : ℕ → ℕ) (ω : Ω) : DistRd d :=
  ConformalDimension.Chaos.hbar P W ω - fineLim τ (fun p => bandField P W p.1 p.2 ω)

theorem fs_measurable_fsMark (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (τ : ℕ → ℕ) : Measurable (fsMark P W τ) :=
  (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.measurable.sub
    ((measurable_fineLim τ).comp (fs_measurable_bandFun P W))

theorem fs_inner_orth (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (φ : TestRd d) (t : ℝ) (y : Rd d) :
    ⟪gramVec (subTheta φ) - (∫ x, φ x) • ConformalDimension.Chaos.sphVecLim d - fsVinf φ, bandT t y⟫ = 0 := by
  have h := ConformalDimension.Chaos.covariance_hbar_bandT hd hW φ t y
  rw [HigherDimLFPP.covariance_congr_ae (ConformalDimension.Chaos.hbar_ae hd hW φ) (EventuallyEq.refl _ _),
    hW.cov_eq] at h
  have hG : Continuous fun x => bandG t (x - y) :=
    (ConformalDimension.Chaos.continuous_bandG_left t).comp (continuous_sub_right y)
  rw [inner_sub_left, h, fs_inner_fsVinf_bandT hd]
  simp only [ConformalDimension.Chaos.cTY, mul_sub]
  rw [integral_sub (HigherDimLQGMetric.integrable_testOn_mul φ hG)
    ((HigherDimLQGMetric.integrable_testOn φ).mul_const _), integral_mul_const]
  ring

theorem fs_ae_fsMark_apply (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {τ : ℕ → ℕ}
    (hτ : ∀ᵐ ω ∂P, IsFineLim τ (fun p => bandField P W p.1 p.2 ω) (fsT P W ω)) (φ : TestRd d) :
    (fun ω => fsMark P W τ ω φ) =ᵐ[P]
      W (gramVec (subTheta φ) - (∫ x, φ x) • ConformalDimension.Chaos.sphVecLim d - fsVinf φ) := by
  filter_upwards [hτ, ConformalDimension.Chaos.hbar_ae hd hW φ, fs_ae_fsT_apply hW φ,
    hW.sub_ae (gramVec (subTheta φ) - (∫ x, φ x) • ConformalDimension.Chaos.sphVecLim d) (fsVinf φ)]
    with ω h1 h2 h3 h4
  rw [fsMark, h1.fineLim_eq, h4, ← h2, ← h3]
  rfl

/-- **Independence of the mark** from the band field. -/
theorem fs_indep_fsMark (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {τ : ℕ → ℕ}
    (hτ : ∀ᵐ ω ∂P, IsFineLim τ (fun p => bandField P W p.1 p.2 ω) (fsT P W ω)) :
    Indep (MeasurableSpace.comap (fsMark P W τ) inferInstance)
      (⨆ p : ℝ × Rd d, MeasurableSpace.comap (bandField P W p.1 p.2) inferInstance) P := by
  have hI := HigherDimLFPP.IsWhiteNoise.indepFun_of_ae_eq hW
    (fun j : ℕ × ℕ => gramVec (subTheta (HigherDimLQGMetric.distGen (d := d) ⊤ j)) -
      (∫ x, HigherDimLQGMetric.distGen (d := d) ⊤ j x) • ConformalDimension.Chaos.sphVecLim d -
        fsVinf (HigherDimLQGMetric.distGen (d := d) ⊤ j))
    (fun p : ℝ × Rd d => bandT p.1 p.2) (fun j p => fs_inner_orth hd hW _ p.1 p.2)
    (X := fun j ω => fsMark P W τ ω (HigherDimLQGMetric.distGen (d := d) ⊤ j))
    (Y := fun p ω => bandField P W p.1 p.2 ω)
    (fun j => fs_ae_fsMark_apply hd hW hτ _)
    (fun p => (ConformalDimension.Chaos.isBandField_bandField hW).ae_eq p.1 p.2)
  rw [IndepFun_iff_Indep] at hI
  have e1 : MeasurableSpace.comap (fsMark P W τ) (inferInstance : MeasurableSpace (DistRd d)) =
      MeasurableSpace.comap (fun ω (j : ℕ × ℕ) => fsMark P W τ ω (HigherDimLQGMetric.distGen (d := d) ⊤ j))
        MeasurableSpace.pi := by
    rw [show (inferInstance : MeasurableSpace (DistRd d)) = HigherDimLQGMetric.DistOn.measurableSpace ⊤ from rfl,
      HigherDimLQGMetric.distOn_measurableSpace_eq_comap, MeasurableSpace.comap_comp]
    rfl
  have e2 : (⨆ p : ℝ × Rd d, MeasurableSpace.comap (bandField P W p.1 p.2) (inferInstance : MeasurableSpace ℝ)) =
      MeasurableSpace.comap (fun ω (p : ℝ × Rd d) => bandField P W p.1 p.2 ω) MeasurableSpace.pi := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_congr fun p => ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [e1, e2]
  exact hI

end Prob

end PartC

/-! ## Part D: assembly -/

section PartD

open CriticalCase.Chaos (radialProj)

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

omit [NeZero d] in
theorem fs_radialProj_add (x y : Rd d) {c₁ c₂ : ℝ → ℝ} (h₁ : Continuous c₁) (h₂ : Continuous c₂) (s : ℝ) :
    radialProj x y (fun u => c₁ u + c₂ u) s = radialProj x y c₁ s + radialProj x y c₂ s := by
  have h0 : radialProj x y (fun _ => (0 : ℝ)) s = 0 := by
    rw [CriticalCase.Chaos.radialProj]; simp
  have hneg : radialProj x y (fun u => -c₂ u) s = -radialProj x y c₂ s := by
    have h := CriticalCase.Chaos.Rooting.radialProj_sub x y (c₁ := fun _ => (0 : ℝ)) continuous_const h₂ s
    simp only [zero_sub] at h
    rw [h, h0, zero_sub]
  have h := CriticalCase.Chaos.Rooting.radialProj_sub x y (c₁ := c₁) (c₂ := fun u => -c₂ u) h₁ h₂.neg s
  simp only [sub_neg_eq_add] at h
  rw [h, hneg, sub_neg_eq_add]

omit [NeZero d] in
/-- The rooted band field is the band field plus the radial projection of the shift path `rootPath`. -/
theorem fs_rootedBand_eq (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) :
    rootedBand P W x q =
      fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 q.1 + radialProj x p.2 (rootPath P W x q) p.1 := by
  funext p
  have hξ : Continuous fun u : ℝ => q.2 u.toNNReal := q.2.continuous.comp continuous_real_toNNReal
  have hF : Continuous fun u : ℝ => ConformalDimension.Chaos.bandField P W u x q.1 :=
    (MinkowskiContent.Field.continuous_bandField q.1).comp (continuous_id.prodMk continuous_const)
  have e : rootPath P W x q = fun u => (fun v : ℝ => Real.sqrt (2 * d) * v) u +
      (fun v : ℝ => q.2 v.toNNReal - ConformalDimension.Chaos.bandField P W v x q.1) u := by
    funext u; simp only [rootPath]; ring
  rw [e, fs_radialProj_add (c₁ := fun v : ℝ => Real.sqrt (2 * d) * v)
    (c₂ := fun v : ℝ => q.2 v.toNNReal - ConformalDimension.Chaos.bandField P W v x q.1) x p.2
    (by fun_prop) (hξ.sub hF), fs_radialProj_mul_id]
  simp only [rootedBand, CriticalCase.Chaos.rootBand]
  ring

/-- **STEP FS** (CD (7.5) in field form): the rooting identity for functionals of the band field *and* the normalized
field `h̄`, the rooted side carrying the rooted field `rootedField = h̄ + ψ_ζ`. -/
theorem lintegral_rooting_crit_field [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {L : ℝ} (hL : 0 < L) {Z : Ω → Measure (Rd d)} (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsBarrierLimit d (Real.sqrt (2 * d)) L
      (CriticalCase.Chaos.bandPathFun P W ω) (Z ω))
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q)
    {Ψ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ≥0∞}
    (hΨ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 p.2.2) :
    ∫⁻ ω, ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
        (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ∫⁻ q, Ψ x (rootedBand P W x q) (rootedField P W x q) ∂(P.prod Q) := by
  obtain ⟨τ, hτ, hfine⟩ := fs_exists_fineSeq hd hW
  have hQp : IsProbabilityMeasure Q := hQ.1
  have hΦ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 (fieldMap τ p.2.1 p.2.2) :=
    hΨ.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk ((measurable_fieldMap τ).comp measurable_snd)))
  have hγ : 0 < Real.sqrt (2 * d) :=
    Real.sqrt_pos.2 (mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))))
  have hγd : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have h := CriticalCase.Chaos.lintegral_rooting_crit hd hW hγ hγd hL hZm hZ hQ
    (fs_measurable_fsMark hd hW τ) (fs_indep_fsMark hd hW hfine) (Φ := fun x F u => Ψ x F (fieldMap τ F u)) hΦ
  have eL : ∀ ω, fieldMap τ (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω) (fsMark P W τ ω) =
      ConformalDimension.Chaos.hbar P W ω := fun ω => by
    simp only [fieldMap, fsMark]; abel
  simp only [eL] at h
  rw [h]
  congr 1
  refine lintegral_congr fun x => ?_
  have hrb : Measurable fun q : Ω × C(ℝ≥0, ℝ) => rootedBand P W x q :=
    ((measurable_rootedTriple hd hW).comp (measurable_const.prodMk measurable_id)).snd.fst
  have hG : Measurable fun q : Ω × C(ℝ≥0, ℝ) =>
      Ψ x (rootedBand P W x q) (fieldMap τ (rootedBand P W x q) (fsMark P W τ q.1)) :=
    hΨ.comp (measurable_const.prodMk (hrb.prodMk ((measurable_fieldMap τ).comp
      (hrb.prodMk ((fs_measurable_fsMark hd hW τ).comp measurable_fst)))))
  refine (lintegral_prod_symm _ hG.aemeasurable).symm.trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [CriticalCase.CD.Rooting.ae_prod_of_ae_fst (ν := Q) hfine,
    rlw_ae_rootPath_linGrowth hW hL hQ x] with q h1 h2
  have hR : IsFineLim τ (rootedBand P W x q)
      (fsT P W q.1 + GMCTilings.distOfFun (rootFieldDens x (rootPath P W x q))) := by
    rw [fs_rootedBand_eq]
    exact isFineLim_add_radialProj hd hτ (fun t => CriticalCase.Chaos.continuous_bandPathFun q.1 t) h1 x
      (rlw_continuous_rootPath P W x q) h2
  have e : fieldMap τ (rootedBand P W x q) (fsMark P W τ q.1) = rootedField P W x q := by
    rw [fieldMap, hR.fineLim_eq, fsMark, h1.fineLim_eq, rootedField]
    abel
  simp only [e]

omit [NeZero d] in
/-- TR's early-start hypothesis `FieldRootingStatement` holds (it is `lintegral_rooting_crit_field`). -/
theorem fs_fieldRootingStatement : FieldRootingStatement := by
  intro d _ Ω _ P W _ hd hW L hL Z hZm hZ Q hQ Ψ hΨ
  exact lintegral_rooting_crit_field hd hW hL hZm hZ hQ hΨ

end PartD

end CriticalCase.CD.Rooting
