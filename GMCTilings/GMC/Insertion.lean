import GMCTilings.GMC.InsertExt

/-!
# Lemma 4.D: the insertion identities (4.b), (4.c)

`lintegral_insertion_one`, `lintegral_insertion_two`, on every bounded open set `T`; `insertionInput` is `Normalizer.InsertionInput d β`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `g ↦ μ_{g,β}` as an s-finite kernel. -/
noncomputable def gmcKer (β : ℝ) : Kernel (DistRd d) (Rd d) := Voronoi.locKernel.comap (gmc β) (measurable_gmc β)

instance (β : ℝ) : IsSFiniteKernel (gmcKer (d := d) β) := by
  unfold gmcKer
  infer_instance

theorem gmcKer_apply (β : ℝ) (g : DistRd d) : gmcKer β g = gmc β g := by
  have := isLocallyFiniteMeasure_gmc β g
  rw [gmcKer, Kernel.comap_apply, Voronoi.locKernel_apply,
    Voronoi.locPart_eq fun R => (isCompact_closedBall _ _).measure_lt_top.ne]

/-- The insertion paired with a test function. -/
theorem insF_apply (hd : 2 ≤ d) (β : ℝ) (z : Rd d) (φ : TestRd d) : Normalizer.insF β z φ = β * covLim φ z := by
  have hd1 : 1 ≤ d := by omega
  have hc := continuous_sphPot (d := d) hd
  have hφ : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have h1 := integrable_mul_log hd1 φ z
  have h2 : Integrable fun y => φ y * sphPot d y := (φ.continuous.mul hc).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  unfold Normalizer.insF
  rw [distOfFun_apply (Normalizer.locallyIntegrable_insFun hd β z)]
  have e : ∀ y, φ y * Normalizer.insFun d β z y = β * (-Real.log ‖z - y‖ * φ y) - (β * sphPot d z) * φ y - β * (φ y * sphPot d y) +
      (β * kappaSphere d) * φ y := fun y => by
    unfold Normalizer.insFun Normalizer.covKer
    ring
  simp_rw [e]
  have i1 : Integrable fun y => β * (-Real.log ‖z - y‖ * φ y) := h1.const_mul β
  have i2 : Integrable fun y => (β * sphPot d z) * φ y := hφ.const_mul _
  have i3 : Integrable fun y => β * (φ y * sphPot d y) := h2.const_mul β
  have i4 : Integrable fun y => (β * kappaSphere d) * φ y := hφ.const_mul _
  have i12 : Integrable fun y => β * (-Real.log ‖z - y‖ * φ y) - (β * sphPot d z) * φ y := i1.sub i2
  have i123 : Integrable fun y => β * (-Real.log ‖z - y‖ * φ y) - (β * sphPot d z) * φ y - β * (φ y * sphPot d y) := i12.sub i3
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ← sphA_eq_integral hd]
  unfold covLim markovLogPot
  ring

theorem q2K_eq (β : ℝ) (v w : Rd d) :
    q2K β v w = Normalizer.qDens β v * Normalizer.qDens β w * Real.exp (β ^ 2 * Normalizer.covKer d v w) := by
  unfold q2K Normalizer.qDens Normalizer.covKer
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `μ(T)` and `μ(T)²` have finite mean, for bounded `T`. -/
theorem IsCovField.exists_memLp_ge_gmc (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {T : Set (Rd d)} (hTb : Bornology.IsBounded T) :
    ∃ L : Ω → ℝ, MemLp L 2 P ∧ (∀ ω, 0 ≤ L ω) ∧ ∀ ω, gmc β (h ω) T ≤ ENNReal.ofReal (L ω) := by
  obtain ⟨R, hR⟩ := hTb.subset_closedBall (0 : Rd d)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hc := continuous_cutoffBall (d := d) n
  have hs := hasCompactSupport_cutoffBall (d := d) n
  have hspec := (exists_cutoffBall d n).choose_spec
  have h1 : ∀ x ∈ closedBall (0 : Rd d) n, cutoffBall d n x = 1 := hspec.2.2.2.1
  have h0 : ∀ x, 0 ≤ cutoffBall d n x := fun x => (hspec.2.2.2.2 x).1
  refine ⟨fun ω => ∫ x, cutoffBall d n x ∂gmc β (h ω), hh.memLp_integral_gmc hd hβ hc hs, fun ω => integral_nonneg h0, fun ω => ?_⟩
  have := isLocallyFiniteMeasure_gmc β (h ω)
  rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs) (ae_of_all _ h0)]
  have hT : T ⊆ closedBall (0 : Rd d) n := hR.trans (closedBall_subset_closedBall hn)
  calc gmc β (h ω) T ≤ gmc β (h ω) (closedBall (0 : Rd d) n) := measure_mono hT
    _ = ∫⁻ x, (closedBall (0 : Rd d) n).indicator 1 x ∂gmc β (h ω) := (lintegral_indicator_one measurableSet_closedBall).symm
    _ ≤ _ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ closedBall (0 : Rd d) n
      · simp [hx, h1 x hx]
      · simp [hx]

theorem IsCovField.lintegral_gmc_ne_top (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {T : Set (Rd d)} (hTb : Bornology.IsBounded T) :
    ∫⁻ ω, gmc β (h ω) T ∂P ≠ ⊤ := by
  have := hh.isProb
  obtain ⟨L, hL, -, hb⟩ := hh.exists_memLp_ge_gmc hd hβ hTb
  exact ne_top_of_le_ne_top (hL.integrable (by norm_num)).lintegral_lt_top.ne (lintegral_mono hb)

theorem IsCovField.lintegral_gmc_mul_ne_top (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {T : Set (Rd d)} (hTb : Bornology.IsBounded T) :
    ∫⁻ ω, gmc β (h ω) T * gmc β (h ω) T ∂P ≠ ⊤ := by
  obtain ⟨L, hL, hL0, hb⟩ := hh.exists_memLp_ge_gmc hd hβ hTb
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have hi : Integrable (fun ω => L ω * L ω) P := hL.integrable_mul hL
  refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne (lintegral_mono fun ω => ?_)
  rw [ENNReal.ofReal_mul (hL0 ω)]
  exact mul_le_mul' (hb ω) (hb ω)

/-- **(4.b)**, on a bounded open set. -/
theorem lintegral_insertion_one (hd : 3 ≤ d) {Q : Measure (DistRd d)} (hQ : IsCovField (id : DistRd d → DistRd d) Q) {β : ℝ} (hβ : β ^ 2 + 2 < d)
    {T : Set (Rd d)} (hT : IsOpen T) (hTb : Bornology.IsBounded T) {F : DistRd d → Rd d → ℝ≥0∞}
    (hF : Measurable fun p : DistRd d × Rd d => F p.1 p.2) :
    ∫⁻ g, ∫⁻ z in T, F g z ∂gmc β g ∂Q =
      ∫⁻ z in T, ENNReal.ofReal (Normalizer.qDens β z) * ∫⁻ g, F (g + Normalizer.insF β z) z ∂Q := by
  have hd2 : 2 ≤ d := by omega
  have := hQ.isProb
  have hq : Measurable fun z : Rd d => ENNReal.ofReal (Normalizer.qDens β z) := by
    unfold Normalizer.qDens
    exact (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_sphPot hd2)))).measurable.ennreal_ofReal
  have hκ : ∀ g, ((gmcKer (d := d) β).restrict hT.measurableSet) g = (gmc β g).restrict T := fun g => by
    rw [Kernel.restrict_apply, gmcKer_apply]
  have key := lintegral_kernel_eq_of_rect (d := d) (Z := Rd d) (𝒟 := {s | IsOpen s}) (BorelSpace.measurable_eq (α := Rd d)).symm isPiSystem_isOpen
    (by simp : univ ∈ {s : Set (Rd d) | IsOpen s}) (Q := Q) (κ := (gmcKer β).restrict hT.measurableSet) (ν := volume.restrict T) hq (S := Normalizer.insF β)
    (Normalizer.measurable_add_insF hd2 β measurable_snd measurable_fst) ?_ ?_ (F := fun p => F p.1 p.2) hF
  · simpa only [hκ] using key
  · simp only [hκ, Measure.restrict_apply_univ]
    exact hQ.lintegral_gmc_ne_top hd hβ hTb
  · intro J f D hD
    have hDo : IsOpen D := by simpa using hD
    have hDT := hQ.lintegral_bc_gmc_open hd hβ (τ := fun i : J => i.1) f (hDo.inter hT) (hTb.subset inter_subset_right)
    simp only [hκ, Measure.restrict_apply hDo.measurableSet, Measure.restrict_restrict hDo.measurableSet]
    refine hDT.trans (lintegral_congr fun y => ?_)
    congr 1
    refine lintegral_congr fun g => ?_
    congr 2
    funext i
    show _ = g i.1 + Normalizer.insF β y i.1
    rw [insF_apply hd2]
    rfl

/-- **(4.c)**, on a bounded open set. -/
theorem lintegral_insertion_two (hd : 3 ≤ d) {Q : Measure (DistRd d)} (hQ : IsCovField (id : DistRd d → DistRd d) Q) {β : ℝ} (hβ : β ^ 2 + 2 < d)
    {T : Set (Rd d)} (hT : IsOpen T) (hTb : Bornology.IsBounded T) {F : DistRd d → Rd d → Rd d → ℝ≥0∞}
    (hF : Measurable fun p : DistRd d × Rd d × Rd d => F p.1 p.2.1 p.2.2) :
    ∫⁻ g, ∫⁻ v in T, ∫⁻ w in T, F g v w ∂gmc β g ∂gmc β g ∂Q =
      ∫⁻ v in T, ∫⁻ w in T, ENNReal.ofReal (Normalizer.qDens β v * Normalizer.qDens β w * Real.exp (β ^ 2 * Normalizer.covKer d v w)) *
        ∫⁻ g, F (g + Normalizer.insF β v + Normalizer.insF β w) v w ∂Q := by
  have hd2 : 2 ≤ d := by omega
  have := hQ.isProb
  have hqm : Measurable fun p : Rd d × Rd d => q2K β p.1 p.2 := by
    unfold q2K
    have hc := (continuous_sphPot (d := d) hd2).measurable
    refine Real.measurable_exp.comp ?_
    exact ((((measurable_const.sub ((hc.comp measurable_fst).const_mul _))).sub ((hc.comp measurable_snd).const_mul _))).add
      ((measurable_fst.sub measurable_snd).norm.log.neg.const_mul _)
  set κ := (gmcKer (d := d) β).restrict hT.measurableSet with hκdef
  have hκ : ∀ g, κ g = (gmc β g).restrict T := fun g => by
    rw [hκdef, Kernel.restrict_apply, gmcKer_apply]
  have hO : MeasurableSpace.generateFrom {s : Set (Rd d) | IsOpen s} = _ := (BorelSpace.measurable_eq (α := Rd d)).symm
  have hsp : IsCountablySpanning {s : Set (Rd d) | IsOpen s} := ⟨fun _ => univ, fun _ => by simp, iUnion_const _⟩
  have hgen := generateFrom_eq_prod hO hO hsp hsp
  have hSm : Measurable fun q : (Rd d × Rd d) × DistRd d => q.2 + (Normalizer.insF β q.1.1 + Normalizer.insF β q.1.2) := by
    have h1 : Measurable fun q : (Rd d × Rd d) × DistRd d => q.2 + Normalizer.insF β q.1.1 + Normalizer.insF β q.1.2 :=
      Normalizer.measurable_add_insF hd2 β
        (Normalizer.measurable_add_insF hd2 β measurable_snd (measurable_fst.comp measurable_fst))
        (measurable_snd.comp measurable_fst)
    have e : (fun q : (Rd d × Rd d) × DistRd d => q.2 + (Normalizer.insF β q.1.1 + Normalizer.insF β q.1.2)) =
        fun q => q.2 + Normalizer.insF β q.1.1 + Normalizer.insF β q.1.2 := by
      funext q
      rw [add_assoc]
    rw [e]
    exact h1
  have key := lintegral_kernel_eq_of_rect (d := d) hgen (isPiSystem_isOpen.prod isPiSystem_isOpen)
    (⟨univ, by simp, univ, by simp, univ_prod_univ⟩ : univ ∈ image2 (· ×ˢ ·) {s : Set (Rd d) | IsOpen s} {s : Set (Rd d) | IsOpen s})
    (Q := Q) (κ := κ ×ₖ κ) (ν := (volume : Measure (Rd d × Rd d)).restrict (T ×ˢ T)) (W := fun p => ENNReal.ofReal (q2K β p.1 p.2)) hqm.ennreal_ofReal
    (S := fun p => Normalizer.insF β p.1 + Normalizer.insF β p.2) hSm ?_ ?_ (F := fun p => F p.1 p.2.1 p.2.2) hF
  · -- the iterated forms
    have hl : ∀ g, ∫⁻ y, F g y.1 y.2 ∂(κ ×ₖ κ) g = ∫⁻ v in T, ∫⁻ w in T, F g v w ∂gmc β g ∂gmc β g := fun g => by
      have hm : Measurable fun y : Rd d × Rd d => F g y.1 y.2 := hF.comp (measurable_const.prodMk measurable_id)
      rw [Kernel.lintegral_prod κ κ g hm]
      simp only [hκ]
    have hrm : Measurable fun y : Rd d × Rd d => ENNReal.ofReal (q2K β y.1 y.2) *
        ∫⁻ g, F (g + (Normalizer.insF β y.1 + Normalizer.insF β y.2)) y.1 y.2 ∂Q := by
      refine hqm.ennreal_ofReal.mul ?_
      have hj : Measurable fun q : (Rd d × Rd d) × DistRd d => F (q.2 + (Normalizer.insF β q.1.1 + Normalizer.insF β q.1.2)) q.1.1 q.1.2 :=
        hF.comp (hSm.prodMk ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))
      exact hj.lintegral_prod_right'
    simp only [hl] at key
    rw [key, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hrm.aemeasurable]
    refine lintegral_congr fun v => lintegral_congr fun w => ?_
    rw [q2K_eq]
    congr 1
    refine lintegral_congr fun g => ?_
    rw [add_assoc]
  · have e : ∀ g, (κ ×ₖ κ) g univ = gmc β g T * gmc β g T := fun g => by
      rw [← univ_prod_univ, Kernel.prod_apply_prod, hκ, Measure.restrict_apply_univ]
    simp only [e]
    exact hQ.lintegral_gmc_mul_ne_top hd hβ hTb
  · rintro J f _ ⟨U₁, hU₁, U₂, hU₂, rfl⟩
    have hU₁o : IsOpen U₁ := by simpa using hU₁
    have hU₂o : IsOpen U₂ := by simpa using hU₂
    have hDT := hQ.lintegral_bc_gmc_mul_open hd hβ (τ := fun i : J => i.1) f (hU₁o.inter hT) (hTb.subset inter_subset_right) (hU₂o.inter hT)
      (hTb.subset inter_subset_right)
    have hrm := (hU₁o.measurableSet.prod hU₂o.measurableSet)
    have e : ∀ g, (κ ×ₖ κ) g (U₁ ×ˢ U₂) = gmc β g (U₁ ∩ T) * gmc β g (U₂ ∩ T) := fun g => by
      rw [Kernel.prod_apply_prod, hκ, Measure.restrict_apply hU₁o.measurableSet, Measure.restrict_apply hU₂o.measurableSet]
    simp only [e]
    rw [Measure.restrict_restrict hrm, prod_inter_prod]
    refine hDT.trans (lintegral_congr fun y => ?_)
    congr 1
    refine lintegral_congr fun g => ?_
    congr 2
    funext i
    show _ = g i.1 + (Normalizer.insF β y.1 i.1 + Normalizer.insF β y.2 i.1)
    rw [insF_apply hd2, insF_apply hd2]
    rfl

/-- **Lemma 4.D for `T = D₀`**: the named input of block J. -/
theorem insertionInput (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) : Normalizer.InsertionInput d β := by
  have hd2 : 2 ≤ d := by omega
  have hQ : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · exact lintegral_insertion_one hd hQ hβ isOpen_ball isBounded_ball hF
  · exact lintegral_insertion_two hd hQ hβ isOpen_ball isBounded_ball hF

/-- **The shift rule of Lemma 4.D, one point**, for every `z`: `μ_{h + β C(z,·), β'} = e^{β β' C(z,·)} μ_{h,β'}`, with no atom at `z`. -/
theorem IsCovField.ae_gmc_add_insF (hd : 3 ≤ d) (hh : IsCovField h P) {β' β : ℝ} (h0 : 0 ≤ β' * β) (h1 : β' ^ 2 + β' * β < 1) (h2 : β' ^ 2 < 1) (z : Rd d) :
    ∀ᵐ ω ∂P, IsGMCLimit β' (h ω + Normalizer.insF β z) (gmc β' (h ω + Normalizer.insF β z)) ∧ gmc β' (h ω + Normalizer.insF β z) {z} = 0 ∧
      gmc β' (h ω + Normalizer.insF β z) = (gmc β' (h ω)).withDensity fun x => ENNReal.ofReal (Real.exp (β' * Normalizer.insFun d β z x)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set c : Rd d → ℝ := fun y => β * (kappaSphere d - sphPot d z - sphPot d y) with hcdef
  have hc : Continuous c := by
    have := continuous_sphPot (d := d) hd2
    simp only [hcdef]
    fun_prop
  have hl := locallyIntegrable_logIns hd1 β z
  have hcl : LocallyIntegrable c := hc.locallyIntegrable
  have e : Normalizer.insFun d β z = fun y => logIns β z y + c y := by
    funext y
    simp only [Normalizer.insFun, Normalizer.covKer, logIns, hcdef, norm_sub_rev z y]
    ring
  have e1 : ∀ ω, h ω + Normalizer.insF β z = (h ω + distOfFun (logIns β z)) + distOfFun c := fun ω => by
    have e2 : distOfFun (fun y => logIns β z y + c y) = distOfFun (logIns β z) + distOfFun c := by
      ext φ
      have i1 : Integrable fun y => φ y * logIns β z y := by
        simpa [smul_eq_mul] using hl.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
      have i2 : Integrable fun y => φ y * c y := by
        simpa [smul_eq_mul] using hcl.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
      show _ = distOfFun (logIns β z) φ + distOfFun c φ
      have hlc : LocallyIntegrable fun y => logIns β z y + c y := hl.add hcl
      rw [distOfFun_apply hlc, distOfFun_apply hl, distOfFun_apply hcl, ← integral_add i1 i2]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [mul_add]
    unfold Normalizer.insF
    rw [e, e2, add_assoc]
  filter_upwards [hh.ae_gmc_insW hd h0 h1 h2 z] with ω hω
  obtain ⟨-, hlim, hat, hat2, hdens⟩ := hω
  have hcm : Measurable c := hc.measurable
  have hlim2 := ((hlim.isGMCLimitOn univ).addFun isOpen_univ (f := c) hcm hcl hc.continuousOn)
  have hlim3 := isGMCLimit_of_isGMCLimitOn_univ hlim2
  rw [e1 ω]
  have hg := gmc_eq_of_isGMCLimit hlim3
  have hlm : Measurable (logIns (d := d) β z) := measurable_logIns β z
  refine ⟨by rw [hg]; exact hlim3, ?_, ?_⟩
  · rw [hg]
    exact withDensity_absolutelyContinuous _ _ hat2
  · rw [hg, hdens, ← withDensity_mul]
    · refine congrArg _ ?_
      funext x
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, e]
      congr 2
      ring
    · fun_prop
    · fun_prop

end GMCTilings
