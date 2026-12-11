import PositiveQMetric.S21.T131MBridgeQDefs

/-!
# R4b-CubBridge: P1's bridge with cubical buffers and a per-clip source input (ruling Q38)

`T131MPrelimitCoreMomentsQ p` (`S21/T131MQ.lean`, field 2 with cubical buffers, QAUDIT-9 §F1.4) from
`0 < Q p` and the per-clip source-form input `T131MSrcDilatedCoreInputQPC p` (`S21/T131MBridgeQDefs.lean`).

The route is P1's (`S21/T131MBridge.lean`, report `planning/reports/P1-T131MBridge.md`), re-run with
`cubThick` in place of `cthickening` and with the dominating variable chosen per clip:

* **real cutoff → dyadic cutoff, exact scaling in law** (Lemma 2.7): for `s = λ 2^{-N}`,
  `D_s(h) = κ · D_N(T_λ h)(·/λ, ·/λ)` with `κ = (a_N/a_s) λ e^{ξ h_λ(0)}` a constant in space, so the
  real-cutoff core is at most `κ` times the dyadic core of the dilated metric (same sets, same `ε`).
  The pathwise step is set-generic (`t131mbq_core_le_dil`); only the measurability of the dilated core
  uses the buffers (compact working set, closed hole, open outer set: `t131mbq_isCompact_cubThick`,
  `t131mbq_isClosed_cubThick`).
* **fine → pinned, pathwise** (`t131mbq_dil_src_le`, set-generic): on the dilated region the pinned
  mollified field is the fine one plus a correction of size at most `Z⁺`, which costs the factor
  `a_N⁻¹ e^{ξ Z⁺}` and the coefficient `ε ↦ ε e^{-2ξ Z⁺}`. The only property of the buffers used is
  that the dilated working set has coordinates at most `130` (`t131mbq_dil_coord`, from
  `cubThick δ (cbox 0 r) ⊆ cbox 0 (r + δ)`).
* **moments at a random depth** (`t131mb_randomDepth_moments`, reused verbatim) applied ONCE to the
  family of ALL admissible variables (measurable, `q`-th moments `≤ e^{C_q L}` with the input's uniform
  `C_q`), indexed by the variable itself: the bound it returns is uniform over clips, although the
  dominating variable is chosen per clip and per buffer level.

Main results: **`t131m_prelimitCoreMomentsQ_of_srcPC`**, **`t131m_srcDilatedCoreInputQPC_of_parts`**,
**`t131m_prelimitCoreMomentsQ_of_srcPartsPC`**.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

/-! ## Cubical neighbourhoods: the facts P1's proof uses -/

section Cubical

variable {d : ℕ}

/-- The cubical radius is the largest coordinate. -/
theorem t131mbq_cubicalRadius_le_iff {δ : ℝ} (hδ : 0 ≤ δ) (v : Space d) :
    cubicalRadius v ≤ δ ↔ ∀ i, |v i| ≤ δ := by
  unfold cubicalRadius
  rw [pi_norm_le_iff_of_nonneg hδ]
  simp only [Real.norm_eq_abs]

/-- The closed cubical ball of radius `δ ≥ 0` is the closed box `cbox 0 δ`. -/
theorem t131mbq_cubBall_eq_cbox {δ : ℝ} (hδ : 0 ≤ δ) :
    {v : Space d | cubicalRadius v ≤ δ} = HigherDimLFPP.DGZ.cbox (0 : Space d) δ := by
  ext v
  rw [mem_ofPred_eq, t131mbq_cubicalRadius_le_iff hδ]
  show (∀ i, |v i| ≤ δ) ↔ ∀ i, |v i - (0 : Space d) i| ≤ δ
  simp only [PiLp.zero_apply, sub_zero]

/-- The cubical neighbourhood is the Minkowski sum with the cubical ball. -/
theorem t131mbq_cubThick_eq_add (δ : ℝ) (K : Set (Space d)) :
    cubThick δ K = K + {v : Space d | cubicalRadius v ≤ δ} := by
  ext x
  simp only [cubThick, mem_ofPred_eq, Set.mem_add]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, x - y, hxy, by abel⟩
  · rintro ⟨y, hy, v, hv, rfl⟩
    refine ⟨y, hy, ?_⟩
    have : y + v - y = v := by abel
    rwa [this]

/-- **The cubical neighbourhood of a compact set is compact.** -/
theorem t131mbq_isCompact_cubThick {δ : ℝ} (hδ : 0 ≤ δ) {K : Set (Space d)} (hK : IsCompact K) :
    IsCompact (cubThick δ K) := by
  rw [t131mbq_cubThick_eq_add, t131mbq_cubBall_eq_cbox hδ]
  exact hK.add (HigherDimLQGMetric.DGZ.isCompact_cbox _ _)

/-- **The cubical neighbourhood of a closed set is closed.** -/
theorem t131mbq_isClosed_cubThick {δ : ℝ} (hδ : 0 ≤ δ) {F : Set (Space d)} (hF : IsClosed F) :
    IsClosed (cubThick δ F) := by
  rw [t131mbq_cubThick_eq_add, t131mbq_cubBall_eq_cbox hδ]
  exact hF.add_right_of_isCompact (HigherDimLQGMetric.DGZ.isCompact_cbox _ _)

/-- Monotonicity in the set. -/
theorem t131mbq_cubThick_subset_of_subset (δ : ℝ) {K K' : Set (Space d)} (h : K ⊆ K') :
    cubThick δ K ⊆ cubThick δ K' := fun _ ⟨y, hy, hxy⟩ => ⟨y, h hy, hxy⟩

/-- The `δ`-cubical neighbourhood of the centred cube of radius `r` lies in the cube of radius
`r + δ`. -/
theorem t131mbq_cubThick_cbox_subset {r δ : ℝ} (hδ : 0 ≤ δ) :
    cubThick δ (HigherDimLFPP.DGZ.cbox (0 : Space d) r) ⊆
      HigherDimLFPP.DGZ.cbox (0 : Space d) (r + δ) := by
  rintro x ⟨y, hy, hxy⟩ i
  rw [t131mbq_cubicalRadius_le_iff hδ] at hxy
  have h1 := hxy i
  have h2 := hy i
  simp only [PiLp.zero_apply, sub_zero, PiLp.sub_apply] at h1 h2 ⊢
  have h3 := abs_sub_abs_le_abs_sub (x i) (y i)
  linarith

/-- Points of the dilated cubically buffered region have coordinates at most `130`. -/
theorem t131mbq_dil_coord (z : Space d) (R : ℝ) (j : ℕ) {lam : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1)
    {w : Space d} (hw : w ∈ lam⁻¹ • cubThick (t131mBuf j) (t21r4UnitRegion z R)) (i : Fin d) :
    |w i| ≤ 130 := by
  obtain ⟨y, hy, hyw⟩ := Set.mem_smul_set.mp hw
  subst hyw
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
  have hb0 : 0 ≤ t131mBuf j := (t131mBuf_pos j).le
  have hb1 : t131mBuf j ≤ 1 := by
    unfold t131mBuf
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hreg : t21r4UnitRegion z R ⊆ HigherDimLFPP.DGZ.cbox (0 : Space d) 64 := by
    unfold t21r4UnitRegion
    exact Set.inter_subset_left.trans Set.sdiff_subset
  have hsub : cubThick (t131mBuf j) (t21r4UnitRegion z R) ⊆
      HigherDimLFPP.DGZ.cbox (0 : Space d) (64 + t131mBuf j) :=
    (t131mbq_cubThick_subset_of_subset _ hreg).trans (t131mbq_cubThick_cbox_subset hb0)
  have hy' : |y i - (0 : Space d) i| ≤ 64 + t131mBuf j := hsub hy i
  rw [PiLp.zero_apply, sub_zero] at hy'
  have hsm : (lam⁻¹ • y) i = lam⁻¹ * y i := rfl
  rw [hsm, abs_mul, abs_inv, abs_of_pos hlam0]
  have hinv : lam⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlam0 two_pos]; linarith [hlam.1]
  calc lam⁻¹ * |y i| ≤ 2 * (64 + t131mBuf j) := by
        apply mul_le_mul hinv hy' (abs_nonneg _) (by norm_num)
    _ ≤ 130 := by linarith

end Cubical

/-! ## Exact scaling with cubical buffers: a real cutoff is a dilated dyadic cutoff -/

section Scaling

variable (p : Parameters)

/-- **Exact scaling, set-generic (pathwise).** For `s = λ 2^{-N}` and ANY working set `Kb`, hole and
outer set, the real-cutoff core of `h` is at most `κ = (a_N/a_s) λ e^{ξ h_λ(0)}` times the dyadic core
of the dilated metric `(u, v) ↦ D_N(T_λ h)(u/λ, v/λ)` (same sets, same `ε`). -/
theorem t131mbq_core_le_dil (Kb hole' outer' : Set (Space p.d)) (ε : ℝ) {s : Scale} {N : ℕ}
    {lam : ℝ} (hlam : 0 < lam) (hs : s.1 = lam * (2 : ℝ) ^ (-(N : ℝ))) (h : Distribution p.d) :
    localCoreExcess (localRho (contExtMetric (prelimitMetric p s h)) Kb) Kb hole' outer' ε 1 ≤
      ENNReal.ofReal (t131mbFactor p s N lam h) *
        localCoreExcess (Appendix.constrainedSpeedInf
          (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
            (lam⁻¹ • u, lam⁻¹ • v)) Kb) Kb hole' outer' ε 1 := by
  have hloc : localRho (contExtMetric (prelimitMetric p s h)) Kb =
      Appendix.constrainedSpeedInf (fun u v => normalizedLFPP p s h (u, v)) Kb := by
    funext x y
    rw [t21r2_localRho_eq_csi]
    congr 1
    funext u v
    rw [contExtMetric_apply, ofReal_prelimitMetric]
  rw [hloc]
  set k : ℝ≥0 := (t131mbFactor p s N lam h).toNNReal with hkdef
  have hk : 0 < k := Real.toNNReal_pos.mpr (t131mb_factor_pos p hlam h)
  have hofk : ENNReal.ofReal (t131mbFactor p s N lam h) = (k : ℝ≥0∞) := rfl
  rw [hofk]
  have hbase : ∀ u v, normalizedLFPP p s h (u, v) = (k : ℝ≥0∞) *
      normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
        (lam⁻¹ • u, lam⁻¹ • v) := fun u v => by
    rw [← hofk]; exact t131mb_normalizedLFPP_dilate p hlam hs h u v
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by simpa using hk.ne'
  refine t131mb_localCoreExcess_le_const_mul hk (fun x y => le_antisymm ?_ ?_) _ _ _ ε 1
  · exact t131mb_csi_le_mul hk (fun u v => (hbase u v).le) Kb x y
  · have hinv : ∀ u v, normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
        (lam⁻¹ • u, lam⁻¹ • v) ≤ ((k⁻¹ : ℝ≥0) : ℝ≥0∞) * normalizedLFPP p s h (u, v) := by
      intro u v
      rw [hbase, ENNReal.coe_inv hk.ne', ← mul_assoc,
        ENNReal.inv_mul_cancel hk0 ENNReal.coe_ne_top, one_mul]
    have h2 := t131mb_csi_le_mul (inv_pos.mpr hk) hinv Kb x y
    calc (k : ℝ≥0∞) * Appendix.constrainedSpeedInf (fun u v => normalizedLFPP p
          (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h) (lam⁻¹ • u, lam⁻¹ • v)) Kb x y
        ≤ (k : ℝ≥0∞) * (((k⁻¹ : ℝ≥0) : ℝ≥0∞) *
            Appendix.constrainedSpeedInf (fun u v => normalizedLFPP p s h (u, v)) Kb x y) := by
          gcongr
      _ = _ := by
          rw [ENNReal.coe_inv hk.ne', ← mul_assoc, ENNReal.mul_inv_cancel hk0 ENNReal.coe_ne_top,
            one_mul]

/-- **The dyadic core of the dilated metric, cubical buffers.** `t131mDilCore` with `cubThick` in
place of `cthickening`: field 2's cubical core (same region, hole, outer set, `ε`, unit) for the
distance function `(u, v) ↦ D_N(u/λ, v/λ)`. -/
def t131mDilCoreQ (z : Space p.d) (R ε : ℝ) (j N : ℕ) (lam : ℝ) (g : Distribution p.d) : ℝ≥0∞ :=
  localCoreExcess
    (Appendix.constrainedSpeedInf
      (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) g (lam⁻¹ • u, lam⁻¹ • v))
      (cubThick (t131mBuf j) (t21r4UnitRegion z R)))
    (cubThick (t131mBuf j) (t21r4UnitRegion z R))
    (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
    (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ ε 1

/-- **The real-cutoff cubical core is at most the factor times the dilated dyadic cubical core.** -/
theorem t131mbq_prelimitCoreQ_le_dilCoreQ (z : Space p.d) (R ε : ℝ) (j : ℕ) {s : Scale} {N : ℕ}
    {lam : ℝ} (hlam : 0 < lam) (hs : s.1 = lam * (2 : ℝ) ^ (-(N : ℝ))) (h : Distribution p.d) :
    t131mPrelimitCoreQ p z R ε j s h ≤ ENNReal.ofReal (t131mbFactor p s N lam h) *
      t131mDilCoreQ p z R ε j N lam (s19NormalizedDilation p lam h) :=
  t131mbq_core_le_dil p _ _ _ ε hlam hs h

attribute [local instance] epigraphBorel

/-- The working set of field 2's cubical core is compact, its hole closed and its outer set open. -/
theorem t131mbq_unitRegion_cubThick_isCompact (z : Space p.d) (R : ℝ) (j : ℕ) :
    IsCompact (cubThick (t131mBuf j) (t21r4UnitRegion z R)) :=
  t131mbq_isCompact_cubThick (t131mBuf_pos j).le (t131m_unitRegion_isCompact z R)

theorem t131mbq_hole_cubThick_isClosed (j : ℕ) :
    IsClosed (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1)) :=
  t131mbq_isClosed_cubThick (t131mBuf_pos j).le (HigherDimLFPP.DGZ.isClosed_cbox _ _)

theorem t131mbq_outer_cubThick_isOpen (j : ℕ) :
    IsOpen (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ :=
  (t131mbq_isClosed_cubThick (t131mBuf_pos j).le
    (HigherDimLFPP.DGZ.isOpen_obox _ _).isClosed_compl).isOpen_compl

/-- **The dilated dyadic cubical core is a.e.-measurable** under the pinned law. -/
theorem t131mbq_dilCoreQ_aemeasurable (z : Space p.d) (R ε : ℝ) (j N : ℕ) (lam : ℝ) :
    AEMeasurable (t131mDilCoreQ p z R ε j N lam) (normLGFLaw p.d) := by
  have := s19_normLGFLaw_prob p
  have h1 := nullMeasurable_localCoreExcess
    (fun (w : Appendix.EpigraphFun (Space p.d × Space p.d)) (x y : Space p.d) =>
      Appendix.constrainedSpeedInf (fun u v => w (u, v))
        (cubThick (t131mBuf j) (t21r4UnitRegion z R)) x y)
    (t131m_code_csi_lsc_gen (t131mbq_unitRegion_cubThick_isCompact p z R j))
    (t131mbq_unitRegion_cubThick_isCompact p z R j) (t131mbq_hole_cubThick_isClosed p j)
    (t131mbq_outer_cubThick_isOpen p j) ε 1 ((normLGFLaw p.d).map (t131mbEpiDil p N lam))
  exact h1.aemeasurable.comp_measurable (t131mb_measurable_epiDil p N lam)

end Scaling

/-! ## Real cutoffs from the dyadic dilated moments (cubical buffers) -/

section Moments

/-- **Dyadic cutoffs, dilated templates, cubical buffers.** For each `ε > 0` and moment order `m`
one finite `M` bounds, under the pinned law, the `m`-th moment of the dilated dyadic cubical core for
every clip with `8R ≥ 63`, eventually in the buffer level and in `N`, uniformly over `λ ∈ [1/2, 1]`. -/
def T131MDyadicDilatedPrelimitMomentsQ (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ (z : Space p.d) (R : ℝ), 63 ≤ 8 * R → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ∀ lam : ℝ, lam ∈ Icc (1 / 2 : ℝ) 1 →
        ∫⁻ h, t131mDilCoreQ p z R ε j N lam h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M

/-- **Real cutoffs (cubical buffers), from Theorem 11.1 and the dilated dyadic moments** (P1's
`t131m_prelimitCoreMoments_of_dyadicMomentsEst` with `cubThick`). -/
theorem t131m_prelimitCoreMomentsQ_of_dyadicMomentsEst (p : Parameters) (est : UniformEstimates p)
    (hdy : T131MDyadicDilatedPrelimitMomentsQ p) : T131MPrelimitCoreMomentsQ p := by
  intro ε hε m
  have hprob := s19_normLGFLaw_prob p
  have hd2 := s19_two_le_dim p
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨1, ENNReal.one_lt_top, fun z R _ => Eventually.of_forall fun j =>
      Eventually.of_forall fun s => ?_⟩
    subst hm0
    simp only [Nat.cast_zero, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one, le_refl]
  obtain ⟨Mq, hMq, hY⟩ := hdy ε hε (2 * m)
  set q : ℝ := 2 * (m : ℝ) with hqdef
  have hq : 0 < q := by positivity
  have hqc : ((2 * m : ℕ) : ℝ) = q := by rw [hqdef]; push_cast; ring
  obtain ⟨c₁, C₁, hc₁, hC₁, hratio⟩ := est.1 1 one_pos
  set Kr : ℝ := C₁ * (2 : ℝ) ^ |χ p + 1| with hKr
  have hKr0 : 0 < Kr := by positivity
  set t : ℝ := q * p.ξ.1 with htdef
  set Ce : ℝ := Real.exp (t ^ 2 / 2 * (Real.log 2 +
    (2 * sphEnergy p.d + 2 * Real.log (0 + 2)))) with hCe
  set M : ℝ≥0∞ := ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal Ce + Mq with hMdef
  refine ⟨M, ?_, fun z R h8 => ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      hMq⟩
  filter_upwards [hY z R h8] with j hj
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hj
  have hsmall : ∀ᶠ s : Scale in smallScales, s.1 < (2 : ℝ) ^ (-(N₀ : ℝ)) := by
    have : Iio ((2 : ℝ) ^ (-(N₀ : ℝ))) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    exact Filter.preimage_mem_comap this
  filter_upwards [hsmall] with s hs
  have hs1 : s.1 ≤ 1 := by
    refine hs.le.trans ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  obtain ⟨N, T, lam, hNT, hTN, hsT, hlamI, hsl, hN₀N⟩ := t131mb_param s hs1
  have hNN : N₀ ≤ N := hN₀N N₀ hs
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlamI.1
  set μ := normLGFLaw p.d with hμ
  set Tm := s19NormalizedDilation p lam with hTm
  have hTmm : Measurable Tm := s19_measurable_normalizedDilation p lam
  have hmap : μ.map Tm = μ := s19_map_normalizedDilation p hlam0
  -- the normalizer ratio
  have hrN : a p (dyadicScale (N : ℝ≥0)) / a p s ≤ Kr := by
    have hle : (N : ℝ≥0) ≤ T := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact hNT
    have h2 := (hratio (N : ℝ≥0) T hle).2
    rw [← hsT] at h2
    refine h2.trans ?_
    rw [hKr]
    gcongr
    · norm_num
    · rw [NNReal.coe_natCast]
      have h01 : 0 ≤ (T : ℝ) - N := by linarith
      have h11 : (T : ℝ) - N ≤ 1 := by linarith
      calc (χ p + 1) * ((T : ℝ) - N) ≤ |χ p + 1| * ((T : ℝ) - N) := by
            gcongr; exact le_abs_self _
        _ ≤ |χ p + 1| * 1 := by gcongr
        _ = |χ p + 1| := mul_one _
  have hrN0 : 0 ≤ a p (dyadicScale (N : ℝ≥0)) / a p s :=
    div_nonneg (a_pos p _).le (a_pos p s).le
  -- the factor's `q`-th power
  have hfac : ∀ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ≤
      ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) := by
    intro h
    rw [ENNReal.ofReal_rpow_of_nonneg (t131mb_factor_pos p hlam0 h).le hq.le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold t131mbFactor
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    have he : Real.exp (p.ξ.1 * sphereAvg h lam 0 * q) = Real.exp (t * sphereAvg h lam 0) := by
      rw [htdef]; ring_nf
    rw [he]
    gcongr
    calc a p (dyadicScale (N : ℝ≥0)) / a p s * lam ≤ a p (dyadicScale (N : ℝ≥0)) / a p s * 1 := by
          gcongr; exact hlamI.2
      _ ≤ Kr := by rw [mul_one]; exact hrN
  have hexpm : Measurable fun h : Distribution p.d =>
      ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((HigherDimLQGMetric.measurable_sphereAvg_left lam 0).const_mul t))
  have hexp : ∫⁻ h, ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ ≤ ENNReal.ofReal Ce := by
    have h1 := GMCTilings.IsNormalizedLGF.lintegral_exp_sphereAvg_le hd2
      (s19_isNormalizedLGF_id p) t (R := 0) (z := 0) (by simp) hlam0 hlamI.2
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hlog : Real.log (1 / lam) ≤ Real.log 2 := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hlam0]
      linarith [hlamI.1]
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    gcongr
  have hfacm : Measurable fun h : Distribution p.d =>
      ENNReal.ofReal (t131mbFactor p s N lam h) ^ q := by
    unfold t131mbFactor
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      ((HigherDimLQGMetric.measurable_sphereAvg_left lam 0).const_mul _)))).pow_const q
  have hYT : ∫⁻ h, t131mDilCoreQ p z R ε j N lam (Tm h) ^ q ∂μ ≤ Mq := by
    have hf : AEMeasurable (fun g => t131mDilCoreQ p z R ε j N lam g ^ q) (μ.map Tm) := by
      rw [hmap]; exact (t131mbq_dilCoreQ_aemeasurable p z R ε j N lam).pow_const q
    rw [← lintegral_map' hf hTmm.aemeasurable, hmap, ← hqc]
    exact hN₀ N hNN lam hlamI
  calc ∫⁻ h, t131mPrelimitCoreQ p z R ε j s h ^ (m : ℝ) ∂μ
      ≤ ∫⁻ h, (ENNReal.ofReal (t131mbFactor p s N lam h) *
          t131mDilCoreQ p z R ε j N lam (Tm h)) ^ (m : ℝ) ∂μ := by
        refine lintegral_mono fun h => ?_
        exact ENNReal.rpow_le_rpow (t131mbq_prelimitCoreQ_le_dilCoreQ p z R ε j hlam0 hsl h)
          (Nat.cast_nonneg m)
    _ ≤ ∫⁻ h, (ENNReal.ofReal (t131mbFactor p s N lam h) ^ q +
          t131mDilCoreQ p z R ε j N lam (Tm h) ^ q) ∂μ :=
        lintegral_mono fun h => t131mb_mul_rpow_le _ _ (Nat.cast_nonneg m)
    _ = ∫⁻ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ∂μ +
          ∫⁻ h, t131mDilCoreQ p z R ε j N lam (Tm h) ^ q ∂μ := lintegral_add_left hfacm _
    _ ≤ ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal Ce + Mq := by
        refine add_le_add ?_ hYT
        calc ∫⁻ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ∂μ
            ≤ ∫⁻ h, ENNReal.ofReal (Kr ^ q) *
                ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ := lintegral_mono hfac
          _ = ENNReal.ofReal (Kr ^ q) *
                ∫⁻ h, ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ :=
              lintegral_const_mul _ hexpm
          _ ≤ _ := by gcongr

/-- **Real cutoffs (cubical buffers): `T131MPrelimitCoreMomentsQ p` from `0 < Q p` and the dilated
dyadic moments.** Theorem 11.1 is `s09_uniformEstimates_holds`. -/
theorem t131m_prelimitCoreMomentsQ_of_dyadicMoments (p : Parameters) (hQ : 0 < Q p)
    (hdy : T131MDyadicDilatedPrelimitMomentsQ p) : T131MPrelimitCoreMomentsQ p :=
  t131m_prelimitCoreMomentsQ_of_dyadicMomentsEst p (s09_uniformEstimates_holds p hQ) hdy

end Moments

/-! ## The fine field against the pinned field, pathwise (set-generic) -/

section SourcePathwise

variable (p : Parameters)

/-- **Pathwise fine-to-pinned comparison of dilated cores, for ANY working set, hole and outer set**
whose dilated working set has coordinates at most `130`: for the pinned field `h = srcField ω` the
dyadic dilated core is at most `a_N⁻¹ e^{ξ Z⁺}` times the fine-model core of the sets scaled by
`λ⁻¹` at the relative coefficient `ε e^{-2ξ Z⁺}` (P1's `t131mb_dilCore_src_le`, set-generic). -/
theorem t131mbq_dil_src_le (Kb hole' outer' : Set (Space p.d)) (ε : ℝ) (N : ℕ) {lam : ℝ}
    (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) (hKb : ∀ w ∈ lam⁻¹ • Kb, ∀ i, |w i| ≤ 130) {Rρ : ℝ}
    (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → p.ρ.1 v = 0) (ω : SrcΩ) :
    localCoreExcess (Appendix.constrainedSpeedInf
        (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) (srcField p.d ω)
          (lam⁻¹ • u, lam⁻¹ • v)) Kb) Kb hole' outer' ε 1 ≤
      ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
        localCoreExcess
          (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω) (lam⁻¹ • Kb))
          (lam⁻¹ • Kb) (lam⁻¹ • hole') (lam⁻¹ • outer')
          (ε / Real.exp (2 * p.ξ.1 * t131mbZ p Rρ ω)) 1 := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
  set Zp := t131mbZ p Rρ ω with hZp
  have hZp0 : 0 ≤ Zp := le_max_right _ _
  set aN := a p (dyadicScale (N : ℝ≥0)) with haN
  have haN0 : 0 < aN := a_pos p _
  set E := s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω with hE
  set ψ := perturbationMollified p.ρ (dyadicScale (N : ℝ≥0)) (srcCorrAt p.d stdUnit ω) with hψ
  have hwc : Continuous ((fun z => Real.exp (p.ξ.1 * ψ z)) ∘ E.val) :=
    continuous_approximation_weight _ _ _ _ _
      (Real.continuous_exp.comp (continuous_const.mul ψ.continuous))
  have hwp : ∀ z, 0 < Real.exp (p.ξ.1 * ψ z) := fun _ => Real.exp_pos _
  set W := E.weighted (fun z => Real.exp (p.ξ.1 * ψ z)) hwc hwp with hW
  have hWd : ∀ u v, lfppDistance p.ξ.1 p.ρ (dyadicScale (N : ℝ≥0)) (srcField p.d ω) u v =
      W (u, v) := by
    intro u v
    rw [srcField_eq_addFun p.d stdUnit ω]
    exact t131mb_lfppDistance_addFun_eq _ _ _ _ _ u v
  -- the dilation
  set φ : Space p.d ≃ₜ Space p.d := Homeomorph.smulOfNeZero lam⁻¹ (inv_ne_zero hlam0.ne')
    with hφ
  have hφfun : (⇑φ : Space p.d → Space p.d) = fun x => lam⁻¹ • x := rfl
  have himg : ∀ S : Set (Space p.d), φ '' S = lam⁻¹ • S := fun S => by
    rw [hφfun]; exact Set.image_smul
  -- the correction on the dilated region
  have hψb : ∀ w ∈ φ '' Kb, |ψ w| ≤ Zp := by
    intro w hw
    rw [himg] at hw
    have hc := hKb w hw
    have h := t08vu_close hRρ0 hRρ N ω (R := 130) w hc
    have e1 : sourceStationary p.ρ (srcFineAt p.d stdUnit) (N : ℝ≥0) ω w =
        mollify p.ρ (dyadicScale (N : ℝ≥0)) (srcFineAt p.d stdUnit ω) w := rfl
    have e2 : ψ w = mollify p.ρ (dyadicScale (N : ℝ≥0)) (ofCont (srcCorrAt p.d stdUnit ω)) w := rfl
    rw [srcField_eq_addFun p.d stdUnit ω, mollify_addFun, e1] at h
    rw [e2]
    have h' : |mollify p.ρ (dyadicScale (N : ℝ≥0)) (ofCont (srcCorrAt p.d stdUnit ω)) w| ≤
        s10mZR p 130 Rρ ω := by
      have hx : mollify p.ρ (dyadicScale (N : ℝ≥0)) (srcFineAt p.d stdUnit ω) w +
          mollify p.ρ (dyadicScale (N : ℝ≥0)) (ofCont (srcCorrAt p.d stdUnit ω)) w -
          mollify p.ρ (dyadicScale (N : ℝ≥0)) (srcFineAt p.d stdUnit ω) w =
          mollify p.ρ (dyadicScale (N : ℝ≥0)) (ofCont (srcCorrAt p.d stdUnit ω)) w := by ring
      rw [hx] at h
      exact h
    exact h'.trans (le_max_left _ _)
  have hwU : ∀ w ∈ φ '' Kb, Real.exp (p.ξ.1 * ψ w) ≤ Real.exp (p.ξ.1 * Zp) := fun w hw =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hψb w hw)) hξ.le)
  have hwL : ∀ w ∈ φ '' Kb, Real.exp (-(p.ξ.1 * Zp)) ≤ Real.exp (p.ξ.1 * ψ w) := fun w hw => by
    apply Real.exp_le_exp.mpr
    have h1 := neg_abs_le (ψ w)
    have h2 := hψb w hw
    nlinarith
  -- the constrained speeds
  set kN : ℝ≥0 := (aN⁻¹).toNNReal with hkN
  have hkN0 : 0 < kN := Real.toNNReal_pos.mpr (inv_pos.mpr haN0)
  have hkNe : ENNReal.ofReal aN⁻¹ = (kN : ℝ≥0∞) := rfl
  set ρ := Appendix.constrainedSpeedInf
    (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) (srcField p.d ω) (lam⁻¹ • u, lam⁻¹ • v))
    Kb with hρdef
  set σ : Space p.d → Space p.d → ℝ≥0∞ := fun x y =>
    Appendix.constrainedSpeedInf (fun u v => W (u, v)) (φ '' Kb) (φ x) (φ y) with hσ
  set τ : Space p.d → Space p.d → ℝ≥0∞ := fun x y =>
    Appendix.constrainedSpeedInf (fun u v => E (u, v)) (φ '' Kb) (φ x) (φ y) with hτ
  have hρσ : ∀ x y, ρ x y = (kN : ℝ≥0∞) * σ x y := by
    intro x y
    have hfun : (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) (srcField p.d ω)
        (lam⁻¹ • u, lam⁻¹ • v)) =
        fun u v => (kN : ℝ≥0∞) * (fun u v => W (u, v)) (φ u) (φ v) := by
      funext u v
      unfold normalizedLFPP
      rw [hWd]
      rfl
    rw [hρdef, hfun, t131mb_csi_const_mul _ hkN0]
    congr 1
    exact t131mb_csi_comp φ φ.symm φ.symm_apply_apply φ.apply_symm_apply (fun u v => W (u, v)) Kb
      x y
  have hστ : ∀ x y, σ x y ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * τ x y := fun x y =>
    t131mb_csi_weighted_le E _ hwc hwp _ (Real.exp_pos _) hwU _ _
  have hτσ : ∀ x y, ENNReal.ofReal (Real.exp (-(p.ξ.1 * Zp))) * τ x y ≤ σ x y := fun x y =>
    t131mb_le_csi_weighted E _ hwc hwp _ (Real.exp_pos _) hwL _ _
  set ρ' : Space p.d → Space p.d → ℝ≥0∞ := fun x y => localRho E (φ '' Kb) (φ x) (φ y) with hρ'
  have hρ'τ : ∀ x y, ρ' x y = τ x y := fun x y => t21r2_localRho_eq_csi E _ _ _
  -- the two comparison constants
  set A : ℝ≥0 := (aN⁻¹ * Real.exp (p.ξ.1 * Zp)).toNNReal with hA
  set B : ℝ≥0 := (aN * Real.exp (p.ξ.1 * Zp)).toNNReal with hB
  have hA0 : 0 < A := Real.toNNReal_pos.mpr (by positivity)
  have hB0 : 0 < B := Real.toNNReal_pos.mpr (by positivity)
  have hAe : (A : ℝ≥0∞) = (kN : ℝ≥0∞) * ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) := by
    rw [← hkNe, ← ENNReal.ofReal_mul (inv_nonneg.mpr haN0.le)]; rfl
  have hBe : (B : ℝ≥0∞) = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * ENNReal.ofReal aN := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]; rfl
  have hone : ENNReal.ofReal aN * (kN : ℝ≥0∞) = 1 := by
    rw [← hkNe, ← ENNReal.ofReal_mul haN0.le, mul_inv_cancel₀ haN0.ne', ENNReal.ofReal_one]
  have hone' : ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) *
      ENNReal.ofReal (Real.exp (-(p.ξ.1 * Zp))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hAρ : ∀ x y, ρ x y ≤ (A : ℝ≥0∞) * ρ' x y := by
    intro x y
    rw [hρσ, hρ'τ, hAe, mul_assoc]
    gcongr
    exact hστ x y
  have hBρ : ∀ x y, ρ' x y ≤ (B : ℝ≥0∞) * ρ x y := by
    intro x y
    rw [hρσ, hρ'τ, hBe]
    calc τ x y = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) *
          (ENNReal.ofReal (Real.exp (-(p.ξ.1 * Zp))) * τ x y) := by
          rw [← mul_assoc, hone', one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * σ x y := by gcongr; exact hτσ x y
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) *
            (ENNReal.ofReal aN * ((kN : ℝ≥0∞) * σ x y)) := by
          rw [← mul_assoc (ENNReal.ofReal aN), hone, one_mul]
      _ = _ := by ring
  -- the core comparison and the dilation of the sets
  have hAB : ((A : ℝ) * (B : ℝ)) = Real.exp (2 * p.ξ.1 * Zp) := by
    rw [hA, hB, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    rw [show (2 * p.ξ.1 * Zp) = p.ξ.1 * Zp + p.ξ.1 * Zp by ring, Real.exp_add]
    field_simp
  have h1 := t131mb_localCoreExcess_le hA0 hB0 hAρ hBρ Kb hole' outer' ε 1
  have h2 := t131mb_localCoreExcess_comp_le φ (localRho E (φ '' Kb)) Kb hole' outer'
    (ε / ((A : ℝ) * (B : ℝ))) 1
  rw [hAB] at h1 h2
  rw [himg, himg, himg] at h2
  refine h1.trans ?_
  have hAo : (A : ℝ≥0∞) = ENNReal.ofReal (aN⁻¹ * Real.exp (p.ξ.1 * Zp)) := rfl
  rw [hAo]
  exact mul_le_mul' le_rfl h2

/-- **Pathwise fine-to-pinned comparison, cubical buffers.** -/
theorem t131mbq_dilCoreQ_src_le (z : Space p.d) (R ε : ℝ) (j N : ℕ) {lam : ℝ}
    (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ)
    (hRρ : ∀ v, Rρ ≤ ‖v‖ → p.ρ.1 v = 0) (ω : SrcΩ) :
    t131mDilCoreQ p z R ε j N lam (srcField p.d ω) ≤
      ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
        t131mSrcDilCoreQ p z R (ε / Real.exp (2 * p.ξ.1 * t131mbZ p Rρ ω)) j N lam ω :=
  t131mbq_dil_src_le p _ _ _ ε N hlam (fun _ hw i => t131mbq_dil_coord z R j hlam hw i) hRρ0 hRρ ω

end SourcePathwise

/-! ## Field 2 (cubical buffers) from the per-clip source form -/

section SourceForm

/-- **The per-clip source form gives the dyadic dilated moments (cubical buffers).** Pathwise
`t131mDilCoreQ(srcField ω) ≤ e^{ξ Z⁺} Y_{N, L(ω), λ}` with the clip's own variable `Y` and the random
depth `L(ω) = L₁ + ⌈(2ξ / (c log 2)) Z⁺⌉`. The random-depth lemma is applied once, to the family of ALL
measurable variables with `q`-th moments `≤ e^{C_q L}` (the input's uniform `C_q`), indexed by the
variable itself, so its bound is uniform over the clips although each clip has its own variable. -/
theorem t131m_dyadicMomentsQ_of_srcPC (p : Parameters) (hsrc : T131MSrcDilatedCoreInputQPC p) :
    T131MDyadicDilatedPrelimitMomentsQ p := by
  intro ε hε m
  obtain ⟨L₀, C, c, hC, hc, Cq, hY⟩ := hsrc
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hprob := s19_normLGFLaw_prob p
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨1, ENNReal.one_lt_top, fun z R _ => Eventually.of_forall fun j =>
      Eventually.of_forall fun N lam _ => ?_⟩
    subst hm0
    simp only [Nat.cast_zero, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one, le_refl]
  set q : ℝ := 2 * (m : ℝ) with hqdef
  have hq : 0 < q := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcl : 0 < c * Real.log 2 := mul_pos hc hlog2
  set α : ℝ := 2 * p.ξ.1 / (c * Real.log 2) with hαdef
  have hα : 0 ≤ α := by positivity
  set L₁ : ℕ := L₀ + ⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ with hL₁
  set Zr : SrcΩ → ℝ := s10mZR p 130 Rρ with hZr
  have hZrm : Measurable Zr := s10m_measurable_ZR p 130 Rρ
  have hZexp : ∀ t : ℝ, 0 < t → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Zr ω)) ∂srcP < ⊤ :=
    fun t ht => s08_ZR_expMoment (p := p) (by linarith) ht
  -- the random-depth moments, uniform over every admissible variable, `N` and `λ`
  obtain ⟨MY, hMY, hMYb⟩ := t131mb_randomDepth_moments (P := srcP)
    (ι := {Y : ℕ → ℕ → ℝ → SrcΩ → ℝ≥0∞ // (∀ N L lam, Measurable (Y N L lam)) ∧
      ∀ q : ℝ, 0 < q → ∀ (N L : ℕ) (lam : ℝ), lam ∈ Icc (1 / 2 : ℝ) 1 → L₀ ≤ L →
        ∫⁻ ω, Y N L lam ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))} ×
      ℕ × Icc (1 / 2 : ℝ) 1)
    hZrm hZexp (Y := fun i L => i.1.1 i.2.1 L i.2.2)
    (fun i L => i.1.2.1 _ _ _) (L₀ := L₀)
    (fun q' hq' => ⟨Cq q', fun i L hL => i.1.2.2 q' hq' i.2.1 L i.2.2 i.2.2.2 hL⟩)
    hα (L₁ := L₁) (by omega) hq
  -- the exponential factor's moments
  set MZ : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp ((q * p.ξ.1 + 1) * Zr ω)) ∂srcP + 1 with hMZ
  have hMZtop : MZ < ⊤ := ENNReal.add_lt_top.mpr ⟨hZexp _ (by positivity), ENNReal.one_lt_top⟩
  have hexpZ : ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP ≤ MZ := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP
        ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp ((q * p.ξ.1 + 1) * Zr ω)) + 1) ∂srcP := by
          refine lintegral_mono fun ω => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one]
          apply ENNReal.ofReal_le_ofReal
          have h := t131mb_exp_max_le (Z := Zr ω) (u := q * p.ξ.1) (u' := q * p.ξ.1 + 1)
            (by positivity) (by linarith)
          calc Real.exp (p.ξ.1 * t131mbZ p Rρ ω * q) = Real.exp (q * p.ξ.1 * max (Zr ω) 0) := by
                show Real.exp (p.ξ.1 * max (Zr ω) 0 * q) = _
                ring_nf
            _ ≤ _ := h
      _ = MZ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hexpm : Measurable fun ω => ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((t131mb_measurable_Z p Rρ).const_mul _))).pow_const q
  refine ⟨MZ + MY, ENNReal.add_lt_top.mpr ⟨hMZtop, hMY⟩, fun z R h8 => ?_⟩
  filter_upwards [hY z R h8 trivial] with j hj
  obtain ⟨Y, hYm, hYmom, hYdom⟩ := hj
  filter_upwards [hYdom] with N hN lam hlam
  -- the pathwise bound on the source model
  have hpath : ∀ ω, t131mDilCoreQ p z R ε j N lam (srcField p.d ω) ≤
      ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
        Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω := by
    intro ω
    set Zp := t131mbZ p Rρ ω with hZp
    have hZpe : Zp = max (Zr ω) 0 := rfl
    have hZp0 : 0 ≤ Zp := le_max_right _ _
    set L : ℕ := L₁ + ⌈α * max (Zr ω) 0⌉₊ with hL
    have hcoef : C * Real.exp (-(c * Real.log 2) * L) ≤ ε / Real.exp (2 * p.ξ.1 * Zp) := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      have hCe : C = Real.exp (Real.log C) := (Real.exp_log hC).symm
      have hεe : ε = Real.exp (Real.log ε) := (Real.exp_log hε).symm
      rw [hCe, ← Real.exp_add, ← Real.exp_add]
      conv_rhs => rw [hεe]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log (C / ε) / (c * Real.log 2) ≤
          (⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : α * Zp ≤ (⌈α * max (Zr ω) 0⌉₊ : ℝ) := by rw [hZpe]; exact Nat.le_ceil _
      have hLr : (L : ℝ) = (L₀ : ℝ) + ⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ +
          ⌈α * max (Zr ω) 0⌉₊ := by
        rw [hL, hL₁]; push_cast; ring
      have hL0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
      have hLb : Real.log (C / ε) / (c * Real.log 2) + α * Zp ≤ (L : ℝ) := by
        rw [hLr]; linarith
      have hmul := mul_le_mul_of_nonneg_left hLb hcl.le
      have hexp : c * Real.log 2 * (Real.log (C / ε) / (c * Real.log 2) + α * Zp) =
          Real.log C - Real.log ε + 2 * p.ξ.1 * Zp := by
        rw [Real.log_div hC.ne' hε.ne', hαdef]
        field_simp
      rw [hexp] at hmul
      nlinarith
    have h := hN L lam (ε / Real.exp (2 * p.ξ.1 * Zp)) ω hlam (by omega) hcoef
    refine (t131mbq_dilCoreQ_src_le p z R ε j N hlam hRρ0.le hRρv ω).trans ?_
    rw [← hZp]
    calc ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * Zp)) *
          t131mSrcDilCoreQ p z R (ε / Real.exp (2 * p.ξ.1 * Zp)) j N lam ω
        ≤ ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * Zp)) *
          (ENNReal.ofReal (i07cNormalizer p N) * Y N L lam ω) := mul_le_mul' le_rfl h
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * Y N L lam ω := by
          rw [t08vx_normalizer_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by
            have := a_pos p (dyadicScale (N : ℝ≥0)); positivity)]
          congr 2
          have := a_pos p (dyadicScale (N : ℝ≥0))
          field_simp
  -- moments
  have hlaw : srcP.map (srcField p.d) = normLGFLaw p.d := srcField_law p
  calc ∫⁻ h, t131mDilCoreQ p z R ε j N lam h ^ (m : ℝ) ∂normLGFLaw p.d
      = ∫⁻ h, t131mDilCoreQ p z R ε j N lam h ^ (m : ℝ) ∂(srcP.map (srcField p.d)) := by
        rw [hlaw]
    _ ≤ ∫⁻ ω, t131mDilCoreQ p z R ε j N lam (srcField p.d ω) ^ (m : ℝ) ∂srcP :=
        lintegral_map_le _ (srcField_measurable p.d).aemeasurable
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
          Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω) ^ (m : ℝ) ∂srcP :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpath ω) (Nat.cast_nonneg m)
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q +
          Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω ^ q) ∂srcP :=
        lintegral_mono fun ω => t131mb_mul_rpow_le _ _ (Nat.cast_nonneg m)
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP +
          ∫⁻ ω, Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω ^ q ∂srcP := lintegral_add_left hexpm _
    _ ≤ MZ + MY := add_le_add hexpZ (hMYb (⟨Y, hYm, hYmom⟩, N, ⟨lam, hlam⟩))

/-- **R4b-CubBridge, the target.** From `0 < Q p` and the per-clip source-form input with cubical
buffers, field 2 with cubical buffers: `T131MPrelimitCoreMomentsQ p`. -/
theorem t131m_prelimitCoreMomentsQ_of_srcPC (p : Parameters) (hQ : 0 < Q p)
    (hsrc : T131MSrcDilatedCoreInputQPC p) : T131MPrelimitCoreMomentsQ p :=
  t131m_prelimitCoreMomentsQ_of_dyadicMoments p hQ (t131m_dyadicMomentsQ_of_srcPC p hsrc)

/-- Monotonicity of the per-clip source-form input in the set of clips. -/
theorem t131m_srcDilatedCoreOnPC_mono (p : Parameters) {S S' : Space p.d → ℝ → Prop}
    (h : T131MSrcDilatedCoreOnPC p S) (hS : ∀ z R, S' z R → S z R) :
    T131MSrcDilatedCoreOnPC p S' := by
  obtain ⟨L₀, C, c, hC, hc, Cq, hY⟩ := h
  exact ⟨L₀, C, c, hC, hc, Cq, fun z R h8 hz => hY z R h8 (hS z R hz)⟩

/-- **Two clip families combine, per clip.** Each clip keeps the variable of the family it belongs
to; the constants become `L₀ = max`, `C = max`, `c = min`, `C_q = max`. -/
theorem t131m_srcDilatedCoreOnPC_or (p : Parameters) {S₁ S₂ : Space p.d → ℝ → Prop}
    (h₁ : T131MSrcDilatedCoreOnPC p S₁) (h₂ : T131MSrcDilatedCoreOnPC p S₂) :
    T131MSrcDilatedCoreOnPC p fun z R => S₁ z R ∨ S₂ z R := by
  obtain ⟨M₁, C₁, c₁, hC₁, hc₁, D₁, hY₁⟩ := h₁
  obtain ⟨M₂, C₂, c₂, hC₂, hc₂, D₂, hY₂⟩ := h₂
  refine ⟨max M₁ M₂, max C₁ C₂, min c₁ c₂, lt_max_of_lt_left hC₁, lt_min hc₁ hc₂,
    fun q => max (D₁ q) (D₂ q), ?_⟩
  have hcoef : ∀ {Ci ci : ℝ} (L : ℕ) (ε : ℝ), 0 < Ci → Ci ≤ max C₁ C₂ → min c₁ c₂ ≤ ci →
      max C₁ C₂ * Real.exp (-(min c₁ c₂ * Real.log 2) * L) ≤ ε →
      Ci * Real.exp (-(ci * Real.log 2) * L) ≤ ε := by
    intro Ci ci L ε hCi hCle hcle h
    refine le_trans ?_ h
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    gcongr
  have hmom : ∀ {Di : ℝ → ℝ} (q : ℝ) (L : ℕ), Di q ≤ max (D₁ q) (D₂ q) →
      ENNReal.ofReal (Real.exp (Di q * L)) ≤
        ENNReal.ofReal (Real.exp (max (D₁ q) (D₂ q) * L)) := by
    intro Di q L hD
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD hL0))
  intro z R h8 hS
  rcases hS with h | h
  · filter_upwards [hY₁ z R h8 h] with j hj
    obtain ⟨Y, hYm, hYmom, hYdom⟩ := hj
    refine ⟨Y, hYm, fun q hq N L lam hlam hL => ?_, ?_⟩
    · exact (hYmom q hq N L lam hlam (le_trans (le_max_left _ _) hL)).trans
        (hmom q L (le_max_left _ _))
    · filter_upwards [hYdom] with N hN L lam ε ω hlam hL hco
      exact hN L lam ε ω hlam (le_trans (le_max_left _ _) hL)
        (hcoef L ε hC₁ (le_max_left _ _) (min_le_left _ _) hco)
  · filter_upwards [hY₂ z R h8 h] with j hj
    obtain ⟨Y, hYm, hYmom, hYdom⟩ := hj
    refine ⟨Y, hYm, fun q hq N L lam hlam hL => ?_, ?_⟩
    · exact (hYmom q hq N L lam hlam (le_trans (le_max_right _ _) hL)).trans
        (hmom q L (le_max_right _ _))
    · filter_upwards [hYdom] with N hN L lam ε ω hlam hL hco
      exact hN L lam ε ω hlam (le_trans (le_max_right _ _) hL)
        (hcoef L ε hC₂ (le_max_right _ _) (min_le_right _ _) hco)

/-- **The per-clip source-form input from its two parts**: off the near-face clips and on them. -/
theorem t131m_srcDilatedCoreInputQPC_of_parts (p : Parameters)
    (hoff : T131MSrcDilatedCoreOnPC p fun z R => ¬ s08NearFaceClip z R)
    (hnear : T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R) :
    T131MSrcDilatedCoreInputQPC p :=
  t131m_srcDilatedCoreOnPC_mono p (t131m_srcDilatedCoreOnPC_or p hoff hnear)
    fun z R _ => (em (s08NearFaceClip z R)).symm.imp id id

/-- **Field 2 (cubical buffers) from the two parts of the per-clip source form.** -/
theorem t131m_prelimitCoreMomentsQ_of_srcPartsPC (p : Parameters) (hQ : 0 < Q p)
    (hoff : T131MSrcDilatedCoreOnPC p fun z R => ¬ s08NearFaceClip z R)
    (hnear : T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R) :
    T131MPrelimitCoreMomentsQ p :=
  t131m_prelimitCoreMomentsQ_of_srcPC p hQ (t131m_srcDilatedCoreInputQPC_of_parts p hoff hnear)

end SourceForm

end PositiveQMetric

#print axioms PositiveQMetric.t131m_prelimitCoreMomentsQ_of_srcPC
#print axioms PositiveQMetric.t131m_srcDilatedCoreInputQPC_of_parts
#print axioms PositiveQMetric.t131m_prelimitCoreMomentsQ_of_srcPartsPC
#print axioms PositiveQMetric.t131m_dyadicMomentsQ_of_srcPC
#print axioms PositiveQMetric.t131m_prelimitCoreMomentsQ_of_dyadicMoments
#print axioms PositiveQMetric.t131mbq_core_le_dil
#print axioms PositiveQMetric.t131mbq_dil_src_le
#print axioms PositiveQMetric.t131mbq_dilCoreQ_aemeasurable
#print axioms PositiveQMetric.t131mbq_isCompact_cubThick
#print axioms PositiveQMetric.t131mbq_isClosed_cubThick
#print axioms PositiveQMetric.t131m_srcDilatedCoreOnPC_or
