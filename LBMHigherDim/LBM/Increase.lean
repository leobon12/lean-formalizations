import LBMHigherDim.LBM.CoordPath

/-!
# Theorem 5.12 (B3): strict increase of the clock from every start (blueprint L2, §5.2)

Annealed on the canonical field: `𝐏 = normLGFLaw d ⊗ P_0`. Step 2 (scaling): `q(r) = 𝐏(F_r = 0)` satisfies
`q(c² r) = q(r)` (Lemma L2.14 with `z = 0`, `U = I`: `F_h[B](c² r) = K F_{h^ϕ}[B'](r)`, `K ∈ (0, ∞)`, and `(h^ϕ, B')` has the law
`𝐏`). Step 3: `𝐏({R > 0} \ {F ≡ 0}) = 0`. Step 4 (Fubini, Blumenthal, `E_0 F_1 > 0`): a.s. in `h`, `P_0(R = 0) = 1`.
Step 5 (every start): translation (`c = 1`, `z = y`), Fubini over `y`, and GMCTilings' `strictMono_clock_of_ae_refLaw`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ : ℝ}

theorem measurable_lbmGMC (d : ℕ) (γ : ℝ) : Measurable (lbmGMC d γ : DistRd d → Measure (Euc d)) :=
  measurable_canonGMC' _

/-- `{(h, B) : F_h[B](r) = 0}`. -/
def zeroSet (d : ℕ) (γ : ℝ) (r : ℝ≥0) : Set (DistRd d × BrownianPath d) :=
  {q | pcafClock (lbmGMC d γ q.1) q.2 r = 0}

theorem measurableSet_zeroSet (hd : 2 ≤ d) (r : ℝ≥0) : MeasurableSet (zeroSet d γ r) :=
  measurableSet_eq_fun (measurable_pcafClock_family (M := lbmGMC d γ) (measurable_lbmGMC d γ)
    (fun g => isLocallyFiniteMeasure_canonGMC hd _ g) r) measurable_const

theorem zeroSet_anti (hd : 2 ≤ d) {r r' : ℝ≥0} (h : r ≤ r') : zeroSet d γ r' ⊆ zeroSet d γ r := by
  intro q hq
  have : IsLocallyFiniteMeasure (lbmGMC d γ q.1) := isLocallyFiniteMeasure_canonGMC hd (GMCTilings.alpha d γ) q.1
  exact le_antisymm ((PCAF.monotone_pcafClock (ν := lbmGMC d γ q.1) q.2 h).trans (le_of_eq hq)) bot_le

/-- `B ↦ c⁻¹ B_{c²·}` is `simPullPath c I 0`. -/
theorem simPullPath_refl_zero (c : ℝ≥0) :
    simPullPath c (LinearIsometryEquiv.refl ℝ (Euc d)) 0 = GMCTilings.scalePath 0 c := by
  funext b; ext t
  simp only [simPullPath, GMCTilings.scalePath_apply, ContinuousMap.coe_mk, sub_zero]
  rfl

/-- The annealed law `normLGFLaw ⊗ P_0` is invariant under `(h, B) ↦ (h^ϕ, c⁻¹B_{c²·})`, `ϕ(y) = cy`. -/
theorem map_prod_scale (hd : 2 ≤ d) {c : ℝ≥0} (hc : 0 < c) :
    ((normLGFLaw d).prod (bm 0)).map
        (Prod.map (simNorm c (LinearIsometryEquiv.refl ℝ (Euc d)) 0) (simPullPath c (LinearIsometryEquiv.refl ℝ (Euc d)) 0)) =
      (normLGFLaw d).prod (bm (0 : Euc d)) := by
  have := isProbabilityMeasure_normLGFLaw hd
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hn := isNormalizedLGF_normLGFLaw hd
  rw [← Measure.map_prod_map _ _ (measurable_simNorm _ _ _) (measurable_simPullPath _ _ _)]
  congr 1
  · have := hn.map_simNorm hd hc' (LinearIsometryEquiv.refl ℝ (Euc d)) 0
    simpa using this
  · rw [simPullPath_refl_zero, bm_map_scalePath 0 0 hc]
    simp

/-- **Step 2** (scaling): `𝐏(F_{c² r} = 0) = 𝐏(F_r = 0)`. -/
theorem measure_zeroSet_scale (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {c : ℝ≥0} (hc : 0 < c) (r : ℝ≥0) :
    ((normLGFLaw d).prod (bm 0)) (zeroSet d γ (c ^ 2 * r)) = ((normLGFLaw d).prod (bm 0)) (zeroSet d γ r) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  set U := LinearIsometryEquiv.refl ℝ (Euc d) with hU
  have hT : Measurable (Prod.map (simNorm c U 0) (simPullPath c U 0)) :=
    (measurable_simNorm _ _ _).prodMap (measurable_simPullPath _ _ _)
  have hae := lbm_a9_clock (h := id) hγ hF hL1 hc U 0 0 (isNormalizedLGF_normLGFLaw hd)
  have hcongr : zeroSet d γ (c ^ 2 * r) =ᵐ[(normLGFLaw d).prod (bm 0)]
      Prod.map (simNorm c U 0) (simPullPath c U 0) ⁻¹' zeroSet d γ r := by
    filter_upwards [hae] with q hq
    have e := (hq r).2
    have hK0 : ENNReal.ofReal ((c : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
        Real.exp (GMCTilings.alpha d γ * sphereAvg (id q.1) c 0)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos hc' _) (Real.exp_pos _))).ne'
    apply propext
    show pcafClock (lbmGMC d γ q.1) q.2 (c ^ 2 * r) = 0 ↔
      pcafClock (lbmGMC d γ (simNorm c U 0 q.1)) (simPullPath c U 0 q.2) r = 0
    rw [show q.1 = id q.1 from rfl, e, mul_eq_zero, or_iff_right hK0]
    rfl
  rw [measure_congr hcongr, ← Measure.map_apply hT (measurableSet_zeroSet hd r), map_prod_scale hd hc]

/-- `q(r) = q(1)` for every `r > 0`. -/
theorem measure_zeroSet_eq_one (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {r : ℝ≥0} (hr : 0 < r) :
    ((normLGFLaw d).prod (bm 0)) (zeroSet d γ r) = ((normLGFLaw d).prod (bm 0)) (zeroSet d γ 1) := by
  have h := measure_zeroSet_scale hγ hF hL1 (NNReal.sqrt_pos.2 hr) 1
  rwa [NNReal.sq_sqrt, mul_one] at h

/-- `{R > 0} = ⋃_n {F_{1/(n+1)} = 0}`. -/
def startZeroSet (d : ℕ) (γ : ℝ) : Set (DistRd d × BrownianPath d) := ⋃ n : ℕ, zeroSet d γ (1 / (n + 1))

/-- `{F ≡ 0} = ⋂_n {F_{n+1} = 0}`. -/
def allZeroSet (d : ℕ) (γ : ℝ) : Set (DistRd d × BrownianPath d) := ⋂ n : ℕ, zeroSet d γ (n + 1)

/-- **Step 3**: `𝐏({R > 0} \ {F ≡ 0}) = 0`. -/
theorem measure_startZero_diff (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    ((normLGFLaw d).prod (bm 0)) (startZeroSet d γ \ allZeroSet d γ) = 0 := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  set μ := (normLGFLaw d).prod (bm (0 : Euc d))
  have hpos : ∀ n : ℕ, (0 : ℝ≥0) < 1 / (n + 1) := fun n => by positivity
  have hA : μ (startZeroSet d γ) = μ (zeroSet d γ 1) := by
    unfold startZeroSet
    have hmono : Monotone fun n : ℕ => zeroSet d γ (1 / ((n : ℝ≥0) + 1)) := by
      intro m n hmn
      exact zeroSet_anti hd (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
    rw [hmono.measure_iUnion]
    have : ∀ n : ℕ, μ (zeroSet d γ (1 / ((n : ℝ≥0) + 1))) = μ (zeroSet d γ 1) := fun n =>
      measure_zeroSet_eq_one hγ hF hL1 (hpos n)
    simp only [this, ciSup_const]
  have hZ : μ (allZeroSet d γ) = μ (zeroSet d γ 1) := by
    unfold allZeroSet
    have hanti : Antitone fun n : ℕ => zeroSet d γ ((n : ℝ≥0) + 1) := by
      intro m n hmn
      exact zeroSet_anti hd (by exact_mod_cast Nat.add_le_add_right hmn 1)
    rw [hanti.measure_iInter (fun n => (measurableSet_zeroSet hd _).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    have : ∀ n : ℕ, μ (zeroSet d γ ((n : ℝ≥0) + 1)) = μ (zeroSet d γ 1) := fun n =>
      measure_zeroSet_eq_one hγ hF hL1 (by positivity)
    simp only [this, ciInf_const]
  have hsub : allZeroSet d γ ⊆ startZeroSet d γ := by
    intro q hq
    exact mem_iUnion.2 ⟨0, by simpa using mem_iInter.1 hq 0⟩
  rw [measure_sdiff hsub (MeasurableSet.iInter fun n => measurableSet_zeroSet hd _).nullMeasurableSet
    (measure_ne_top _ _), hA, hZ, tsub_self]

/-- `{R > 0}` (for a fixed field) is in `𝓕⁺_0` (**Step 1**, Blumenthal). -/
theorem measurableSet_startZero_plus (hd : 2 ≤ d) (g : DistRd d) :
    MeasurableSet[pathSigmaPlus d 0] (Prod.mk g ⁻¹' startZeroSet d γ) := by
  have : IsLocallyFiniteMeasure (lbmGMC d γ g) := isLocallyFiniteMeasure_canonGMC hd _ g
  unfold pathSigmaPlus
  simp only [MeasurableSpace.measurableSet_iInf]
  intro u hu
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ≥0) < u from hu)
  have hle : ∀ n : ℕ, (1 : ℝ≥0) / (((n + m : ℕ) : ℝ≥0) + 1) ≤ 1 / ((m : ℝ≥0) + 1) := fun n =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left m n) 1)
  have e : Prod.mk g ⁻¹' startZeroSet d γ =
      ⋃ n : ℕ, {b | pcafClock (lbmGMC d γ g) b (1 / (((n + m : ℕ) : ℝ≥0) + 1)) = 0} := by
    ext b
    simp only [startZeroSet, zeroSet, Set.mem_preimage, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, le_antisymm ((PCAF.monotone_pcafClock b ?_).trans (le_of_eq hn)) bot_le⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_right n m) 1)
    · rintro ⟨n, hn⟩; exact ⟨n + m, hn⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => ?_
  have h1 : MeasurableSet[pathSigma d (1 / (((n + m : ℕ) : ℝ≥0) + 1))]
      {b | pcafClock (lbmGMC d γ g) b (1 / (((n + m : ℕ) : ℝ≥0) + 1)) = 0} :=
    (PCAF.measurable_pcafClock_pathSigma _) (measurableSet_singleton 0)
  exact pathSigma_mono ((hle n).trans hm.le) _ h1

/-- **`E_x F > 0`**: for `ν ∈ 𝒦_pb`, `ν ≠ 0`, the clock does not vanish identically `P_x`-a.s. (Revuz formula). -/
theorem not_ae_pcafClock_eq_zero (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (hne : ν univ ≠ 0)
    (x : Euc d) : ¬ ∀ᵐ b ∂(bm x), ∀ t, pcafClock ν b t = 0 := by
  intro hz
  have := hν.1
  have hRev := (kato_isStrictPCAF hd hν).2.1 x ((Ioc (0 : ℝ) 1).indicator 1) (fun _ => 1)
    (measurable_one.indicator measurableSet_Ioc) measurable_const
  have hL : ∫⁻ ω, ∫⁻ t, (Ioc (0 : ℝ) 1).indicator 1 t * (fun _ => (1 : ℝ≥0∞)) (ω t.toNNReal)
      ∂(clockMeasure (pcafClock ν ω)) ∂(bm x) = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hz] with ω hω
    have h0 : pcafClock ν ω = fun _ => 0 := funext hω
    simp only [mul_one, h0, Pi.zero_apply]
    rw [lintegral_indicator_one measurableSet_Ioc,
      PCAF.clockMeasure_Ioc (a := fun _ => (0 : ℝ≥0∞)) monotone_const continuous_const
        (fun _ => ENNReal.zero_ne_top) 0 1]
    simp [PCAF.pathReal]
  have hG : Measurable fun t : ℝ => ∫⁻ y, (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (heat t x y) ∂ν := by
    simp only [one_mul]
    exact ((PCAF.measurable_heat_uncurry x).ennreal_ofReal).lintegral_prod_right'
  have hGpos : ∀ t : ℝ, 0 < t → 0 < ∫⁻ y, (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (heat t x y) ∂ν := by
    intro t ht
    simp only [one_mul]
    have hm : Measurable fun y => ENNReal.ofReal (heat t x y) :=
      (Measurable.comp (g := fun p : Euc d × Euc d => heat t p.1 p.2) (f := fun y => (x, y))
        (measurable_heat_uncurry t) (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [lintegral_pos_iff_support hm]
    have : Function.support (fun y => ENNReal.ofReal (heat t x y)) = univ := by
      ext y; simp [heat_pos ht x y]
    rw [this]; exact pos_iff_ne_zero.2 hne
  have hR : 0 < ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator 1 t *
      ∫⁻ y, (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (heat t x y) ∂ν := by
    have hm2 : Measurable fun t : ℝ => (Ioc (0 : ℝ) 1).indicator 1 t *
        ∫⁻ y, (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (heat t x y) ∂ν :=
      (measurable_one.indicator measurableSet_Ioc).mul hG
    rw [lintegral_pos_iff_support hm2]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioc (0 : ℝ) 1) fun t ht => ?_)
    · rw [Measure.restrict_apply' measurableSet_Ioi, Ioc_inter_Ioi, max_self, Real.volume_Ioc]; norm_num
    · rw [Function.mem_support, indicator_of_mem ht, Pi.one_apply, one_mul]
      exact (hGpos t ht.1).ne'
  rw [← hRev, hL] at hR
  exact lt_irrefl _ hR

theorem measurableSet_startZeroSet (hd : 2 ≤ d) : MeasurableSet (startZeroSet d γ) :=
  MeasurableSet.iUnion fun _ => measurableSet_zeroSet hd _

/-- **Step 4**: a.s. in the field, `P_0`-a.s. `F_{1/(n+1)} > 0` for every `n`. -/
theorem ae_ae_pcafClock_ne_zero (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ᵐ b ∂(bm (0 : Euc d)), ∀ n : ℕ,
      pcafClock (lbmGMC d γ g) b (1 / ((n : ℝ≥0) + 1)) ≠ 0 := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  have hnull := Measure.measure_ae_null_of_prod_null (measure_startZero_diff hγ hF hL1)
  have hsupp := canonFullSupportInput_of_subcritical hd hL1 hn
  filter_upwards [hnull, ae_isKatoPB_lbmGMC hγ hF hL1 hn, hsupp] with g hg hK hs
  have hne : lbmGMC d γ g univ ≠ 0 := (hs univ isOpen_univ univ_nonempty).ne'
  have := hK.1
  have hAm : MeasurableSet (Prod.mk g ⁻¹' startZeroSet d γ) := measurable_prodMk_left (measurableSet_startZeroSet hd)
  rcases bm_blumenthal 0 (measurableSet_startZero_plus (γ := γ) hd g) with h0 | h1
  · rw [ae_iff]
    refine measure_mono_null (fun b hb => ?_) h0
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hb
    obtain ⟨n, hn⟩ := hb
    exact mem_iUnion.2 ⟨n, hn⟩
  · exfalso
    apply not_ae_pcafClock_eq_zero hd hK hne 0
    have hA : ∀ᵐ b ∂(bm (0 : Euc d)), b ∈ Prod.mk g ⁻¹' startZeroSet d γ := by
      exact (ae_iff_measure_eq (p := fun b => b ∈ Prod.mk g ⁻¹' startZeroSet d γ) hAm.nullMeasurableSet).2
        (by rw [Set.setOf_mem_eq, h1, measure_univ])
    have hAZ : ∀ᵐ b ∂(bm (0 : Euc d)), b ∉ Prod.mk g ⁻¹' (startZeroSet d γ \ allZeroSet d γ) :=
      measure_eq_zero_iff_ae_notMem.1 hg
    filter_upwards [hA, hAZ] with b hb1 hb2 t
    have hZ : b ∈ Prod.mk g ⁻¹' allZeroSet d γ := by
      by_contra h; exact hb2 ⟨hb1, h⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have h0 : pcafClock (lbmGMC d γ g) b ((n : ℝ≥0) + 1) = 0 := mem_iInter.1 hZ n
    exact le_antisymm ((PCAF.monotone_pcafClock b (hn.trans (le_add_of_nonneg_right zero_le_one))).trans
      (le_of_eq h0)) bot_le

/-- `{(h, B) : F_h[B](1/(n+1)) ≠ 0 ∀ n}` (the complement of `{R > 0}`). -/
def posSet (d : ℕ) (γ : ℝ) : Set (DistRd d × BrownianPath d) :=
  {q | ∀ n : ℕ, pcafClock (lbmGMC d γ q.1) q.2 (1 / ((n : ℝ≥0) + 1)) ≠ 0}

theorem posSet_eq_compl : posSet d γ = (startZeroSet d γ)ᶜ := by
  ext q; simp [posSet, startZeroSet, zeroSet]

theorem measurableSet_posSet (hd : 2 ≤ d) : MeasurableSet (posSet d γ) := by
  rw [posSet_eq_compl]; exact (measurableSet_startZeroSet hd).compl

/-- **Step 5a** (translation, `c = 1`, `z = y`): for each start `y`, a.s. in the field, `P_y`-a.s. `F_t > 0` for `t > 0`. -/
theorem ae_ae_pcafClock_ne_zero_start (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) (y : Euc d) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ᵐ b ∂(bm y), (g, b) ∈ posSet d γ := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  set U := LinearIsometryEquiv.refl ℝ (Euc d) with hU
  set T := Prod.map (simNorm (1 : ℝ≥0) U y) (simPullPath (1 : ℝ≥0) U y) with hTdef
  have hT : Measurable T := (measurable_simNorm _ _ _).prodMap (measurable_simPullPath _ _ _)
  have hpull : simPullPath (1 : ℝ≥0) U y = GMCTilings.scalePath y 1 := by
    funext b; ext t
    simp only [simPullPath, GMCTilings.scalePath_apply, ContinuousMap.coe_mk]
    rfl
  have hmap : ((normLGFLaw d).prod (bm y)).map T = (normLGFLaw d).prod (bm (0 : Euc d)) := by
    rw [hTdef, ← Measure.map_prod_map _ _ (measurable_simNorm _ _ _) (measurable_simPullPath _ _ _)]
    congr 1
    · have := hn.map_simNorm hd one_pos U y
      simpa using this
    · rw [hpull, bm_map_scalePath y y one_pos]; simp
  have h0 : ∀ᵐ q ∂((normLGFLaw d).prod (bm (0 : Euc d))), q ∈ posSet d γ := by
    rw [Measure.ae_prod_iff_ae_ae (p := fun q => q ∈ posSet d γ) (measurableSet_posSet hd)]
    exact ae_ae_pcafClock_ne_zero hγ hF hL1
  rw [← hmap] at h0
  have hT0 := ae_of_ae_map hT.aemeasurable h0
  have hae := lbm_a9_clock (h := id) hγ hF hL1 one_pos U y y hn
  have hprod : ∀ᵐ q ∂((normLGFLaw d).prod (bm y)), q ∈ posSet d γ := by
    filter_upwards [hT0, hae] with q hq he n
    have e := (he (1 / ((n : ℝ≥0) + 1))).2
    simp only [one_pow, one_mul, id] at e
    rw [e]
    refine mul_ne_zero (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos one_pos _) (Real.exp_pos _))).ne' ?_
    exact hq n
  exact Measure.ae_ae_of_ae_prod hprod

/-- **Step 5b** (Fubini over the start): a.s. in the field, for `refLaw`-a.e. `y`, `P_y`-a.s. `F_t > 0` for `t > 0`. -/
theorem ae_ae_refLaw_posSet (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ᵐ y ∂(GMCTilings.refLaw d), ∀ᵐ b ∂(bm y), (g, b) ∈ posSet d γ := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hS := measurableSet_posSet (γ := γ) hd
  set Φ : DistRd d × Euc d → ℝ≥0∞ := fun p =>
    ∫⁻ ω, (posSet d γ)ᶜ.indicator 1 (p.1, GMCTilings.pathFrom p.2 ω) ∂(euclideanWienerLaw d) with hΦdef
  have hΦm : Measurable Φ := by
    refine Measurable.lintegral_prod_right' (f := fun q : (DistRd d × Euc d) × BrownianPath d =>
      (posSet d γ)ᶜ.indicator 1 (q.1.1, GMCTilings.pathFrom q.1.2 q.2)) ?_
    exact (measurable_one.indicator hS.compl).comp ((measurable_fst.comp measurable_fst).prodMk
      (GMCTilings.measurable_pathFrom_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hΦ : ∀ g y, Φ (g, y) = bm y {b | (g, b) ∉ posSet d γ} := by
    intro g y
    have hm : MeasurableSet {b : BrownianPath d | (g, b) ∉ posSet d γ} := (measurable_prodMk_left hS).compl
    rw [bm_eq_map_pathFrom', Measure.map_apply (GMCTilings.measurable_pathFrom y) hm, ← lintegral_indicator_one
      ((GMCTilings.measurable_pathFrom y) hm)]
    rfl
  have h1 : ∀ y, ∫⁻ g, Φ (g, y) ∂(normLGFLaw d) = 0 := fun y => by
    have hm1 : Measurable fun g => Φ (g, y) := hΦm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_eq_zero_iff hm1]
    filter_upwards [ae_ae_pcafClock_ne_zero_start hγ hF hL1 y] with g hg
    rw [hΦ, Pi.zero_apply]
    exact ae_iff.1 hg
  have h2 : ∫⁻ g, ∫⁻ y, Φ (g, y) ∂(GMCTilings.refLaw d) ∂(normLGFLaw d) = 0 := by
    rw [lintegral_lintegral_swap (f := fun g y => Φ (g, y)) hΦm.aemeasurable]
    exact (lintegral_congr fun y => h1 y).trans lintegral_zero
  have h3 := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (f := fun q : DistRd d × Euc d => Φ q) hΦm)).1 h2
  filter_upwards [h3] with g hg
  have h4 := (lintegral_eq_zero_iff (hΦm.comp (measurable_const.prodMk measurable_id))).1 hg
  filter_upwards [h4] with y hy
  have : bm y {b | (g, b) ∉ posSet d γ} = 0 := by rw [← hΦ]; exact hy
  exact ae_iff.2 this

/-- `{b : Λ ∧ F strictly increasing}` is Borel (for a fixed locally finite measure). -/
theorem measurableSet_clockExists_strictMono {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] :
    MeasurableSet {b : BrownianPath d | GMCTilings.ClockExists ν b ∧
      ∀ q q' : ℚ, 0 ≤ q → q < q' → pcafClock ν b (q : ℝ).toNNReal < pcafClock ν b (q' : ℝ).toNNReal} := by
  have e : {b : BrownianPath d | ∀ q q' : ℚ, 0 ≤ q → q < q' →
      pcafClock ν b (q : ℝ).toNNReal < pcafClock ν b (q' : ℝ).toNNReal} =
      ⋂ q : ℚ, ⋂ q' : ℚ, {b | 0 ≤ q → b ∈ {b | q < q' → b ∈
        {b : BrownianPath d | pcafClock ν b (q : ℝ).toNNReal < pcafClock ν b (q' : ℝ).toNNReal}}} := by
    ext b; simp
  have h2 : MeasurableSet {b : BrownianPath d | ∀ q q' : ℚ, 0 ≤ q → q < q' →
      pcafClock ν b (q : ℝ).toNNReal < pcafClock ν b (q' : ℝ).toNNReal} := by
    rw [e]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => GMCTilings.measurableSet_imp_const _
      (GMCTilings.measurableSet_imp_const _ (measurableSet_lt (PCAF.measurable_pcafClock _) (PCAF.measurable_pcafClock _)))
  exact PCAF.measurableSet_clockExists.inter h2

/-- **Theorem 5.12 (B3)**: a.s. in the field, from every start, the clock is strictly increasing. -/
theorem ae_strictMono_pcafClock (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (lbmGMC d γ g) b) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  filter_upwards [ae_ae_refLaw_posSet hγ hF hL1, ae_isKatoPB_lbmGMC hγ hF hL1 hn] with g hg hK x
  set ν := lbmGMC d γ g with hν
  have hlf : IsLocallyFiniteMeasure ν := hK.1
  have hex : ∀ x, ∀ᵐ ω ∂euclideanWienerLaw d, GMCTilings.ClockExists ν (GMCTilings.pathFrom x ω) := fun x => by
    have h := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hK x
    rw [bm_eq_map_pathFrom'] at h
    exact ae_of_ae_map (GMCTilings.measurable_pathFrom x).aemeasurable h
  have hpos : ∀ᵐ y ∂GMCTilings.refLaw d, ∀ᵐ ω ∂euclideanWienerLaw d, ∀ q : ℚ, 0 < q →
      0 < GMCTilings.clock ν (GMCTilings.pathFrom y ω) (q : ℝ).toNNReal := by
    filter_upwards [hg] with y hy
    rw [bm_eq_map_pathFrom'] at hy
    filter_upwards [ae_of_ae_map (GMCTilings.measurable_pathFrom y).aemeasurable hy, hex y] with ω hω hcl q hq
    have hω' : ∀ n : ℕ, pcafClock ν (GMCTilings.pathFrom y ω) (1 / ((n : ℝ≥0) + 1)) ≠ 0 := hω
    have hq' : (0 : ℝ≥0) < (q : ℝ).toNNReal := Real.toNNReal_pos.2 (by exact_mod_cast hq)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hq'
    have h1 : 0 < pcafClock ν (GMCTilings.pathFrom y ω) (q : ℝ).toNNReal :=
      lt_of_lt_of_le (pos_iff_ne_zero.2 (hω' n)) (PCAF.monotone_pcafClock _ hn.le)
    rw [← PCAF.coe_clock_eq_pcafClock hcl] at h1
    exact_mod_cast h1
  have hsm := GMCTilings.strictMono_clock_of_ae_refLaw hex hpos x
  have hS : ∀ᵐ b ∂(bm x), GMCTilings.ClockExists ν b ∧
      ∀ q q' : ℚ, 0 ≤ q → q < q' → pcafClock ν b (q : ℝ).toNNReal < pcafClock ν b (q' : ℝ).toNNReal := by
    rw [bm_eq_map_pathFrom']
    refine (ae_map_iff (GMCTilings.measurable_pathFrom x).aemeasurable measurableSet_clockExists_strictMono).2 ?_
    filter_upwards [hsm, hex x] with ω hω hcl
    refine ⟨hcl, (strictMono_pcafClock_iff (ν := ν)).1 ?_⟩
    rw [pcafClock_eq_coe_clock hcl]
    exact ENNReal.coe_strictMono.comp hω
  filter_upwards [hS] with b hb
  exact (strictMono_pcafClock_iff (ν := ν)).2 hb.2

/-- `ClockIncreaseInput` from (B3) (proved) and the divergence input (B4). -/
theorem clockIncreaseInput_of (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hdiv : ClockDivergeInput d γ) : ClockIncreaseInput d γ := by
  filter_upwards [ae_strictMono_pcafClock hγ hF hL1, hdiv] with g h1 h2 x
  filter_upwards [h1 x, h2 x] with b hb1 hb2
  exact ⟨hb1, hb2⟩

end LBMHigherDim
