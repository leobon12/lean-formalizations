import AlmostSureLFPP.SkelE
import AlmostSureLFPP.NzrFinite
import AlmostSureLFPP.NzrMedian
import NonposCharge.Proofs.S15Epi
import NonposCharge.Proofs.S15ScaLev
import NonposCharge.Proofs.S15Pin

/-!
# Part D: words; crossing costs of shells; convergence of the units

* `ConvP P ψ m φ D`: `m_ε^{-1} T_ε → D` in probability, in the lsc topology, in the form "every sequence `ε_n → 0` has a subsequence along which it holds almost surely". This is the form of `theorem12` (`Assembly.JointConvergence`).
* `NConv P ψ m φ D N`: the same for the numbers `m_ε^{-1} N(T_ε) → N(D)`.
* `UniqMed P X`: `X` has one median only.
* `IsCh d ψ q`: `q` is the charge of the finished libraries.

Proved here: from the continuity of the shell cost in the radii (D1, `StD1c` in `SkelChB`) the convergence of the shell cost of one sample (`epi_crossT`; for the convergence in probability see `nconv_shell_ch` in `SkelChSeamD`); convergence of a normalizer + unique median ⇒ convergence of the ratio of the units (`unit_tendsto`, the part of J17 which is used).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Skel

variable {d : ℕ}

/-! ### Words -/

/-- `q` is the charge of the coupling `ψ` in dimension `d`: the set-to-set charge of the libraries (`d ≥ 3`), the exponent of the planar library (`d = 2`). -/
def IsCh (d : ℕ) (ψ q : ℝ) : Prop :=
  (3 ≤ d ∧ ∀ K : NoiseKernel d, setCharge K ψ = q) ∨ (d = 2 ∧ ∃ hψ : ψ ∈ Ioi (0 : ℝ), SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q)

/-- `m_ε^{-1} T_ε → D` in probability in the lsc topology, `T_ε` the path metric of `e^{ψ φ_ε}`. -/
def ConvP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ψ : ℝ) (m : Scale → ℝ) (φ : Scale → Ω → C(Space d, ℝ)) (D : Ω → LSCMetric (Space d)) : Prop :=
  ∀ ε : ℕ → Scale, Tendsto ε atTop Assembly.smallScales → ∃ s : ℕ → ℕ, StrictMono s ∧
    ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => ENNReal.ofReal (m (ε (s n)))⁻¹ * lfppDist ψ (φ (ε (s n)) ω) p) (D ω)

/-- `X_ε → X₀` in probability, for variables with values in `[0,∞]`, by almost sure subsequences. -/
def SeqConv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Scale → Ω → ℝ≥0∞) (X₀ : Ω → ℝ≥0∞) : Prop :=
  ∀ ε : ℕ → Scale, Tendsto ε atTop Assembly.smallScales → ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, Tendsto (fun n => X (ε (s n)) ω) atTop (𝓝 (X₀ ω))

/-- `m_ε^{-1} N(T_ε) → N(D)` in probability. -/
def NConv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ψ : ℝ) (m : Scale → ℝ) (φ : Scale → Ω → C(Space d, ℝ)) (D : Ω → LSCMetric (Space d)) (N : InternalDist d → ℝ≥0∞) : Prop :=
  SeqConv P (fun ε ω => ENNReal.ofReal (m ε)⁻¹ * N (weightedDistanceIn ψ (φ ε ω))) fun ω => N (AllChargeCovariance.intDist (D ω).toExtMetric)

/-- The median of `X` is unique. (With `P(X ≤ m) ≥ 1/2 ≤ P(X ≥ m)` for "`m` is a median".) -/
def UniqMed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0∞) : Prop := ∀ m, IsQuantileOf P X 2⁻¹ m → m = lowerMed P X

/-! ### D1 ⇒ the shell costs converge -/

theorem crossT_lfppDist_le (ψ : ℝ) (f : C(Space d, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y : Space d} (hx : x ∈ cbox (0 : Space d) a) (hy : y ∉ cbox (0 : Space d) b) :
    crossT (lfppDist ψ f) a b ≤ lfppDist ψ f (x, y) := by
  have he : (lfppDist ψ f) = pathMet ψ f := funext fun p => (pathMet_apply ψ f p.1 p.2).symm
  have hr := NonposCharge.Proofs.pathMet_isLocallyRegular ψ f
  rw [he]
  exact NonposCharge.Proofs.crossT_le_of_length hr.isLength hr.continuous_val ha hab hx hy

/-- `c · T`, `T` the path metric of `e^{ψ f}`, as a lower semicontinuous function. -/
def scT (ψ c : ℝ) (f : C(Space d, ℝ)) : LSC d :=
  ⟨fun p => ENNReal.ofReal c * lfppDist ψ f p, ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (ST.continuous_lfppDist ψ f.continuous)).lowerSemicontinuous⟩

theorem tendsto_scT {ψ : ℝ} {c : ℕ → ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} :
    Assembly.EpiConverges (fun n p => ENNReal.ofReal (c n) * lfppDist ψ (f n) p) D ↔ Tendsto (fun n => scT ψ (c n) (f n)) atTop (𝓝 D.toEpigraph) :=
  (lsc_tendsto_iff (fun n => scT ψ (c n) (f n)) D.toEpigraph).symm

theorem crossT_anti (D : Space d × Space d → ℝ≥0∞) {a a' b : ℝ} (h : a' ≤ a) : crossT D a b ≤ crossT D a' b :=
  iInf₂_mono' fun x hx => ⟨x, fun i => (hx i).trans h, le_rfl⟩

/-- **D1 ⇒ shell costs, one sample.** If `c_n T_n → D` in the lsc topology and `a, b` are good levels of `D`, then `c_n T_n(C_a, ∂C_b) → D(C_a, ∂C_b)`. -/
theorem epi_crossT (hd : 0 < d) {ψ : ℝ} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (c n) * lfppDist ψ (f n) p) D)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hD : Tendsto (fun δ => crossT D (a - δ) (b + δ)) (𝓝[>] 0) (𝓝 (crossT D a b))) :
    Tendsto (fun n => ENNReal.ofReal (c n) * crossT (lfppDist ψ (f n)) a b) atTop (𝓝 (crossT D a b)) := by
  have h' := tendsto_scT.1 h
  have he : ∀ n, crossT (scT ψ (c n) (f n)) a b = ENNReal.ofReal (c n) * crossT (lfppDist ψ (f n)) a b := fun n => setDist_mul _ (ENNReal.ofReal_pos.2 (hc n)).ne' ENNReal.ofReal_ne_top _ _ _
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have h1 := NonposCharge.Proofs.setDist_le_liminf h' (isCompact_cbox (0 : Space d) a) (isCompact_lsph (0 : Space d) b)
    simp only [← he]
    exact h1
  · refine ge_of_tendsto hD ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_setDist_eq D.lowerSemicontinuous (isCompact_cbox (0 : Space d) (a - δ)) (isCompact_lsph (0 : Space d) (b + δ)) (cbox_nonempty (by linarith [hδ.2])) (lsph_nonempty hd (by linarith [hδ.1]))
    change _ ≤ setDist D _ _
    rw [hxy]
    refine NonposCharge.Proofs.limsup_le_of_epigraph h' (W := {x | ‖WithLp.ofLp x‖ < a} ×ˢ {y | b < ‖WithLp.ofLp y‖}) ?_ (fun n p hp => ?_) ⟨?_, ?_⟩
    · have hn : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
      exact (isOpen_lt hn continuous_const).prod (isOpen_lt continuous_const hn)
    · exact mul_le_mul_right (crossT_lfppDist_le ψ (f n) ha hab ((NonposCharge.Proofs.mem_cbox_zero_iff ha.le).2 (le_of_lt hp.1)) fun hq => not_le.2 (show b < _ from hp.2) ((NonposCharge.Proofs.mem_cbox_zero_iff (ha.trans hab).le).1 hq)) _
    · have := (NonposCharge.Proofs.mem_cbox_zero_iff (by linarith [hδ.2])).1 hx
      change ‖WithLp.ofLp x‖ < a
      linarith [hδ.1]
    · have := (NonposCharge.Proofs.mem_lsph_zero_iff (by linarith [hδ.1])).1 hy
      change b < ‖WithLp.ofLp y‖
      linarith [hδ.1]

/-! ### convergence in probability + unique median ⇒ convergence of the units (J17) -/

theorem med_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0∞} {X₀ : Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P) (h : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (X₀ ω)))
    (hu : UniqMed P X₀) : Tendsto (fun n => lowerMed P (X n)) atTop (𝓝 (lowerMed P X₀)) := by
  have hX₀ : AEMeasurable X₀ P := aemeasurable_of_tendsto_metrizable_ae atTop hX h
  have e₀ := hX₀.ae_eq_mk
  rw [lowerMed_congr e₀]
  simp only [fun n => lowerMed_congr (hX n).ae_eq_mk]
  refine NonposCharge.Proofs.lowerMed_tendsto hX₀.measurable_mk ?_ fun m hm => ?_
  · refine NonposCharge.Proofs.tendstoInProb_of_seq (X := fun _ _ => (0 : ℝ≥0∞)) (X₀ := fun _ => 0) (fun U _ hU => by simp [hU]) (fun n => (hX n).measurable_mk) ?_
    filter_upwards [h, e₀, ae_all_iff.2 fun n => (hX n).ae_eq_mk] with ω h1 h2 h3 u hu _
    rw [← h2]
    exact ((h1.comp hu).congr fun n => h3 _)
  · rw [← lowerMed_congr e₀]
    refine hu m ⟨hm.1.trans_eq (measure_congr ?_), hm.2.trans_eq (measure_congr ?_)⟩ <;>
    · filter_upwards [e₀] with ω hω
      exact propext (by rw [hω])

/-- **If `m_ε^{-1} X_ε → X₀` in probability, `M' ε = Med X_ε`, `M = Med X₀ ∈ (0,∞)` the only median, then `M'_ε / m_ε → M`** through all real `ε ↓ 0`. -/
theorem unit_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Scale → Ω → ℝ≥0∞} {X₀ : Ω → ℝ≥0∞} (hX : ∀ ε, AEMeasurable (X ε) P) {m M' : Scale → ℝ} (hm : ∀ ε, 0 < m ε)
    (h : SeqConv P (fun ε ω => ENNReal.ofReal (m ε)⁻¹ * X ε ω) X₀) (hM' : ∀ ε, ENNReal.ofReal (M' ε) = lowerMed P (X ε)) (hM0 : ∀ ε, 0 < M' ε) {M : ℝ} (hM : 0 < M) (hu : UniqMed P X₀) (hMX : lowerMed P X₀ = ENNReal.ofReal M) :
    Tendsto (fun ε => M' ε / m ε) Assembly.smallScales (𝓝 M) := by
  have : (Assembly.smallScales).IsCountablyGenerated := by unfold Assembly.smallScales; infer_instance
  refine tendsto_of_seq_tendsto fun ε hε => tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨s, -, H⟩ := h (fun n => ε (ns n)) (hε.comp hns)
  refine ⟨s, ?_⟩
  have h1 := med_tendsto (fun n => (hX _).const_mul _) H hu
  have h0 : ∀ ε, lowerMed P (fun ω => ENNReal.ofReal (m ε)⁻¹ * X ε ω) = ENNReal.ofReal (M' ε / m ε) := fun ε => by
    rw [lowerMed_mul (ENNReal.ofReal_pos.2 (inv_pos.2 (hm ε))).ne' ENNReal.ofReal_ne_top, ← hM' ε, ← ENNReal.ofReal_mul (inv_pos.2 (hm ε)).le, div_eq_inv_mul]
  simp only [h0] at h1
  rw [hMX] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
  rw [ENNReal.toReal_ofReal hM.le] at h2
  exact h2.congr fun n => ENNReal.toReal_ofReal (div_pos (hM0 _) (hm _)).le

/-! ### The inner levels (used by B9 (ii)): no probability -/

/-- `D(C_{a+δ}, ∂C_{b-δ}) ↑ D(C_a, ∂C_b)` as `δ ↓ 0`, for every lsc `D ≥ 0`, provided crossings are monotone in the levels (true for a length metric with Euclidean continuous curves). -/
theorem tendsto_crossT_inner (hd : 0 < d) {D : LSCMetric (Space d)} (hL : D.toExtMetric.IsLength) (hc : Continuous D.toExtMetric.val) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun δ => crossT D (a + δ) (b - δ)) (𝓝[>] 0) (𝓝 (crossT D a b)) := by
  have : (𝓝[>] (0 : ℝ)).IsCountablyGenerated := inferInstance
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ a + δ < b - δ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (b - a) / 2 by linarith)] with δ hδ
    exact ⟨hδ.1, by linarith [hδ.2]⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine le_of_forall_lt fun c hc' => ?_
    obtain ⟨c', h1, h2⟩ := exists_between hc'
    refine lt_of_lt_of_le h1 (le_liminf_of_le (by isBoundedDefault) ?_)
    by_contra hno
    obtain ⟨u, hu, hu'⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hno).and_eventually hlt)
    choose x hx y hy he using fun n => exists_setDist_eq D.lowerSemicontinuous (isCompact_cbox (0 : Space d) (a + u n)) (isCompact_lsph (0 : Space d) (b - u n)) (cbox_nonempty (by linarith [(hu' n).2.1])) (lsph_nonempty hd (by linarith [(hu' n).2.1, (hu' n).2.2]))
    have hxb : ∀ n, x n ∈ cbox (0 : Space d) b := fun n i => (hx n i).trans (by linarith [(hu' n).2.1, (hu' n).2.2])
    have hyb : ∀ n, y n ∈ cbox (0 : Space d) b := fun n i => ((hy n).1 i).trans (by linarith [(hu' n).2.1])
    obtain ⟨p, -, s, hs, hp⟩ := ((isCompact_cbox (0 : Space d) b).prod (isCompact_cbox (0 : Space d) b)).tendsto_subseq fun n => (⟨hxb n, hyb n⟩ : (x n, y n) ∈ _ ×ˢ _)
    have hn : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
    have hu0 : Tendsto (fun n => u (s n)) atTop (𝓝 0) := (hu.comp hs.tendsto_atTop).mono_right nhdsWithin_le_nhds
    have h3 : D p ≤ c' := by
      refine (lowerSemicontinuous_iff_le_liminf.1 D.lowerSemicontinuous p).trans ((liminf_le_liminf_of_le hp).trans ?_)
      change liminf (fun n => D (x (s n), y (s n))) atTop ≤ c'
      refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
      have := (hu' (s n)).1
      rw [not_le] at this
      exact (he (s n)).symm.le.trans this.le
    have h4 : p.1 ∈ cbox (0 : Space d) a := by
      refine (NonposCharge.Proofs.mem_cbox_zero_iff ha.le).2 (le_of_tendsto_of_tendsto ((hn.tendsto _).comp hp.fst_nhds) (by simpa using hu0.const_add a) (Eventually.of_forall fun n => ?_))
      exact (NonposCharge.Proofs.mem_cbox_zero_iff (by linarith [(hu' (s n)).2.1])).1 (hx (s n))
    have h5 : p.2 ∈ lsph (0 : Space d) b := by
      refine (NonposCharge.Proofs.mem_lsph_zero_iff (ha.trans hab)).2 (tendsto_nhds_unique ((hn.tendsto _).comp hp.snd_nhds) ?_)
      refine Tendsto.congr (fun n => ((NonposCharge.Proofs.mem_lsph_zero_iff (by linarith [(hu' (s n)).2.1, (hu' (s n)).2.2])).1 (hy (s n))).symm) (by simpa only [sub_zero] using hu0.const_sub b)
    exact absurd (iInf₂_le_of_le p.1 h4 (iInf₂_le_of_le p.2 h5 h3)) (not_le.2 h2)
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hlt] with δ hδ
    refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    refine NonposCharge.Proofs.crossT_le_of_length hL hc (by linarith) hδ.2 (fun i => (hx i).trans (by linarith)) fun hy' => ?_
    have h1 := (NonposCharge.Proofs.mem_lsph_zero_iff (ha.trans hab)).1 hy
    have h2 := (NonposCharge.Proofs.mem_cbox_zero_iff (by linarith)).1 hy'
    linarith

end AlmostSureLFPP.Skel
