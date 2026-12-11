import ParameterizedWalk.LInfty.Mollifier
import ParameterizedWalk.Tiling.FacetCoverage
import ParameterizedWalk.Frozen.IsWeakSolution

/-!
# The flux identity (Paper Lemma 4.B, blueprint W3 Lemma 4.B, (4.B1))

For `u ∈ C¹(D)` with `-Δu + uμ = ν₁ - ν₂` weakly in `D` and a cell `P = P_v ⊆ D` (essentially covered by its neighbours,
`μ`, `ν₁`, `ν₂` not charging `∂P`), the outward flux of `∇u` through the contacts of `P` equals `∫_P u dμ - ν(P)`.

The proof is the blueprint's: mollify `u` (`Mollifier.lean`), apply Gauss–Green (`sum_surfaceFlux_eq_integral_laplacian`)
to the mollifications, test the weak equation with `y ↦ ρ(x - y)`, use Fubini, and let the mollifier shrink.
-/

open MeasureTheory Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped Convolution Laplacian ContDiff RealInnerProductSpace ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne CellGeometry

variable {d : ℕ}

/-- Fubini for a mollifier against a finite measure. -/
lemma integral_setIntegral_moll_swap {P : Set (Euc d)} (hP : IsCompact P) {ρ : Euc d → ℝ}
    (hρ : Continuous ρ) {Rho : ℝ} (hRho : ∀ t, |ρ t| ≤ Rho) {m : Measure (Euc d)} [IsFiniteMeasure m]
    {a : Euc d → ℝ} (ha : AEStronglyMeasurable a m) {C : ℝ} (hC : ∀ y, |a y| ≤ C) :
    Integrable (fun x => ∫ y, a y * ρ (x - y) ∂m) (volume.restrict P) ∧
    ∫ x in P, ∫ y, a y * ρ (x - y) ∂m = ∫ y, a y * (∫ x in P, ρ (x - y)) ∂m := by
  have : IsFiniteMeasure (volume.restrict P) := ⟨by simpa using hP.measure_lt_top⟩
  have hint : Integrable (Function.uncurry fun x y => a y * ρ (x - y)) ((volume.restrict P).prod m) := by
    refine Integrable.of_bound (C := C * Rho) ?_ (Eventually.of_forall fun z => ?_)
    · refine (ha.comp_snd).mul ?_
      exact (hρ.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC _) (hRho _) (abs_nonneg _) ((abs_nonneg _).trans (hC z.2))
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun x y => a y * ρ (x - y)) hint]
  simp only [integral_const_mul]

/-- The data of a shrinking mollifier sequence. -/
structure IsMollifierSeq (ρ : ℕ → Euc d → ℝ) (η : ℕ → ℝ) : Prop where
  continuous : ∀ n, Continuous (ρ n)
  nonneg : ∀ n t, 0 ≤ ρ n t
  integral_eq_one : ∀ n, ∫ t, ρ n t = 1
  eq_zero : ∀ n t, η n ≤ ‖t‖ → ρ n t = 0
  pos : ∀ n, 0 < η n
  tendsto : Tendsto η atTop (𝓝 0)

namespace IsMollifierSeq

variable {ρ : ℕ → Euc d → ℝ} {η : ℕ → ℝ}

lemma integrable (h : IsMollifierSeq ρ η) (n : ℕ) : Integrable (ρ n) := by
  refine (h.continuous n).integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0 : Euc d) (η n)) fun t ht => h.eq_zero n t ?_)
  simpa using (not_le.mp (by simpa [Metric.mem_closedBall] using ht)).le

lemma bounded (h : IsMollifierSeq ρ η) (n : ℕ) : ∃ R, ∀ t, |ρ n t| ≤ R := by
  have hc : HasCompactSupport (ρ n) := HasCompactSupport.intro
    (isCompact_closedBall (0 : Euc d) (η n)) fun t ht => h.eq_zero n t (by
      simpa using (not_le.mp (by simpa [Metric.mem_closedBall] using ht)).le)
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuous (h.continuous n)
  exact ⟨R, fun t => by simpa using hR t⟩

/-- `g_n(y) = ∫_P ρ_n(x - y) dx` lies in `[0, 1]`. -/
lemma setIntegral_mem_Icc (h : IsMollifierSeq ρ η) (P : Set (Euc d)) (n : ℕ) (y : Euc d) :
    0 ≤ ∫ x in P, ρ n (x - y) ∧ ∫ x in P, ρ n (x - y) ≤ 1 := by
  have hint : Integrable fun x => ρ n (x - y) := (h.integrable n).comp_sub_right y
  refine ⟨integral_nonneg fun x => h.nonneg n _, ?_⟩
  calc ∫ x in P, ρ n (x - y) ≤ ∫ x, ρ n (x - y) :=
        setIntegral_le_integral hint (Eventually.of_forall fun x => h.nonneg n _)
    _ = 1 := by rw [integral_sub_right_eq_self (ρ n) y, h.integral_eq_one]

/-- On `int P`, `g_n → 1`; off `P`, `g_n → 0` (eventually constant). -/
lemma tendsto_setIntegral (h : IsMollifierSeq ρ η) {P : Set (Euc d)} (hP : IsClosed P) {y : Euc d}
    (hy : y ∉ frontier P) :
    Tendsto (fun n => ∫ x in P, ρ n (x - y)) atTop (𝓝 (P.indicator (fun _ => (1 : ℝ)) y)) := by
  by_cases hyP : y ∈ P
  · have hint : y ∈ interior P := by
      by_contra hn
      exact hy ⟨subset_closure hyP, hn⟩
    rw [indicator_of_mem hyP]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hint
    have hev : ∀ᶠ n in atTop, η n < r := h.tendsto.eventually (gt_mem_nhds hr)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hzero : ∀ x, x ∉ P → ρ n (x - y) = 0 := fun x hx => by
      refine h.eq_zero n _ ?_
      by_contra hlt
      apply hx
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [not_le.mp hlt]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_sub_right_eq_self (ρ n) y,
      h.integral_eq_one]
  · rw [indicator_of_notMem hyP]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hP.isOpen_compl y hyP
    have hev : ∀ᶠ n in atTop, η n < r := h.tendsto.eventually (gt_mem_nhds hr)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    refine (setIntegral_eq_zero_of_forall_eq_zero fun x hx => h.eq_zero n _ ?_).symm
    by_contra hlt
    exact hball (show x ∈ Metric.ball y r by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [not_le.mp hlt]) hx

/-- The measure side of Lemma 4.B: for `a` continuous on a compact neighbourhood `L` of `P`, with `m` finite on `L`
and not charging `∂P`, `∫_P ∫ a(y) ρ_n(x - y) dm(y) dx → ∫_P a dm`. -/
theorem tendsto_setIntegral_integral (h : IsMollifierSeq ρ η) {P L : Set (Euc d)} (hP : IsCompact P)
    (hL : IsCompact L) (hPL : P ⊆ L) {η₀ : ℝ} (hη₀ : ∀ n, η n ≤ η₀)
    (hball : ∀ x ∈ P, Metric.closedBall x η₀ ⊆ L) {m : Measure (Euc d)} (hm : m L < ⊤)
    (hm0 : m (frontier P) = 0) {a : Euc d → ℝ} (ha : ContinuousOn a L) :
    (∀ n, Integrable (fun x => ∫ y, a y * ρ n (x - y) ∂m) (volume.restrict P)) ∧
    Tendsto (fun n => ∫ x in P, ∫ y, a y * ρ n (x - y) ∂m) atTop (𝓝 (∫ y in P, a y ∂m)) := by
  have hLm := hL.measurableSet
  have hPm := hP.measurableSet
  let m' := m.restrict L
  have : IsFiniteMeasure m' := ⟨by simpa [m'] using hm⟩
  let a₀ : Euc d → ℝ := L.indicator a
  have ha₀ : AEStronglyMeasurable a₀ m' := by
    have : AEStronglyMeasurable a m' := ha.aestronglyMeasurable hLm
    exact this.indicator hLm
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn ha
  have hC₀ : ∀ y, |a₀ y| ≤ max C 0 := fun y => by
    by_cases hy : y ∈ L
    · simp only [a₀, indicator_of_mem hy]
      exact (hC y hy).trans (le_max_left _ _)
    · simp [a₀, indicator_of_notMem hy]
  have hinner : ∀ n, ∀ x ∈ P, ∫ y, a y * ρ n (x - y) ∂m = ∫ y, a₀ y * ρ n (x - y) ∂m' := by
    intro n x hx
    have hzero : ∀ y, y ∉ L → a y * ρ n (x - y) = 0 := fun y hy => by
      rw [h.eq_zero n (x - y), mul_zero]
      by_contra hlt
      refine hy (hball x hx ?_)
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      linarith [not_le.mp hlt, hη₀ n]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine setIntegral_congr_fun hLm fun y hy => ?_
    simp [a₀, indicator_of_mem hy]
  have hswap : ∀ n, Integrable (fun x => ∫ y, a₀ y * ρ n (x - y) ∂m') (volume.restrict P) ∧
      ∫ x in P, ∫ y, a₀ y * ρ n (x - y) ∂m' = ∫ y, a₀ y * (∫ x in P, ρ n (x - y)) ∂m' := fun n => by
    obtain ⟨R, hR⟩ := h.bounded n
    exact integral_setIntegral_moll_swap hP (h.continuous n) hR ha₀ hC₀
  have heq : ∀ n, ∫ x in P, ∫ y, a y * ρ n (x - y) ∂m = ∫ y, a₀ y * (∫ x in P, ρ n (x - y)) ∂m' := fun n => by
    rw [setIntegral_congr_fun hPm (hinner n), (hswap n).2]
  refine ⟨fun n => ((hswap n).1).congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hPm] with x hx
    exact (hinner n x hx).symm
  simp_rw [heq]
  have hlim : ∫ y in P, a y ∂m = ∫ y, a₀ y * P.indicator (fun _ => (1 : ℝ)) y ∂m' := by
    have h1 : ∀ y, a₀ y * P.indicator (fun _ => (1 : ℝ)) y = P.indicator a₀ y := fun y => by
      by_cases hy : y ∈ P <;> simp [hy]
    simp_rw [h1]
    rw [integral_indicator hPm]
    simp only [m', Measure.restrict_restrict hPm, inter_eq_left.mpr hPL]
    refine setIntegral_congr_fun hPm fun y hy => ?_
    simp [a₀, indicator_of_mem (hPL hy)]
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (μ := m') (fun _ => max C 0) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun y => ?_) ?_
  · refine ha₀.mul ?_
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_parametric_integral_of_continuous
      (f := fun y x => ρ n (x - y))
      ((h.continuous n).comp (continuous_snd.sub continuous_fst)) hP
  · have hg := h.setIntegral_mem_Icc P n y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg.1]
    calc |a₀ y| * _ ≤ |a₀ y| * 1 := mul_le_mul_of_nonneg_left hg.2 (abs_nonneg _)
      _ ≤ _ := by simpa using hC₀ y
  · have hnull : ∀ᵐ y ∂m', y ∉ frontier P := by
      have : m' (frontier P) = 0 := le_antisymm
        ((Measure.restrict_apply_le _ _).trans hm0.le) bot_le
      exact measure_eq_zero_iff_ae_notMem.1 this
    filter_upwards [hnull] with y hy
    exact (h.tendsto_setIntegral hP.isClosed hy).const_mul _

end IsMollifierSeq

/-- A shrinking sequence of normalized bumps, with radii at most `η₀`. -/
lemma exists_isMollifierSeq {η₀ : ℝ} (hη₀ : 0 < η₀) : ∃ f : ℕ → ContDiffBump (0 : Euc d),
    IsMollifierSeq (fun n => (f n).normed volume) (fun n => (f n).rOut) ∧ ∀ n, (f n).rOut ≤ η₀ := by
  have hpos : ∀ n : ℕ, 0 < η₀ * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  refine ⟨fun n => ⟨η₀ * (1 / ((n : ℝ) + 1)) / 2, η₀ * (1 / ((n : ℝ) + 1)), half_pos (hpos n),
    half_lt_self (hpos n)⟩, ⟨fun n => ContDiffBump.continuous_normed _, fun n t => ContDiffBump.nonneg_normed _ t,
    fun n => ContDiffBump.integral_normed _, fun n t ht => ?_, fun n => hpos n, ?_⟩, fun n => ?_⟩
  · refine Function.notMem_support.1 ?_
    rw [ContDiffBump.support_normed_eq]
    simpa [Metric.mem_ball, dist_zero_right] using ht
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul η₀
  · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact mul_le_of_le_one_right hη₀.le h1

/-- A mollification is bounded by the sup of the function. -/
lemma abs_moll_le {ρ g : Euc d → ℝ} (hρi : Integrable ρ) (hρ0 : ∀ t, 0 ≤ ρ t) (hρ1 : ∫ t, ρ t = 1) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) (x : Euc d) : |moll ρ g x| ≤ C := by
  have h := norm_integral_le_of_norm_le (f := fun t => ρ t * g (x - t)) (hρi.mul_const C)
    (Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 t)]
      exact mul_le_mul_of_nonneg_left (hC _) (hρ0 t))
  rw [integral_mul_const, hρ1, one_mul, Real.norm_eq_abs] at h
  exact h

/-- The Laplacian of the mollification, tested through the weak equation. -/
lemma laplacian_moll_eq_of_isWeakSolution {D O : Set (Euc d)} {u w ρ : Euc d → ℝ}
    {μ ν₁ ν₂ : Measure (Euc d)} (hw : IsWeakSolution D μ ν₁ ν₂ u) (hO : IsOpen O) (hwu : EqOn w u O)
    (hw1 : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    {x : Euc d} {r : ℝ} (hρ0 : ∀ t, r ≤ ‖t‖ → ρ t = 0) (hO' : Metric.closedBall x r ⊆ O)
    (hD' : Metric.closedBall x r ⊆ D) :
    Δ (moll ρ w) x = ∫ y, u y * ρ (x - y) ∂μ - ∫ y, 1 * ρ (x - y) ∂ν₁ + ∫ y, 1 * ρ (x - y) ∂ν₂ := by
  have hρ1 : ContDiff ℝ 1 ρ := by simpa using contDiff_infty.1 hρ 1
  let φ : Euc d → ℝ := fun y => ρ (x - y)
  have hzero : ∀ y, y ∉ Metric.closedBall x r → φ y = 0 := fun y hy => by
    refine hρ0 _ ?_
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
    exact (not_le.mp hy).le
  have hsupp : tsupport φ ⊆ Metric.closedBall x r :=
    closure_minimal (fun y hy => by
      by_contra hn
      exact hy (hzero y hn)) Metric.isClosed_closedBall
  have hweak := hw φ (hρ.comp (contDiff_const.sub contDiff_id))
    (HasCompactSupport.intro (isCompact_closedBall x r) hzero) (hsupp.trans hD')
  have hgradzero : ∀ y, y ∉ Metric.closedBall x r → gradient φ y = 0 := fun y hy =>
    gradient_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)
  have hgrad : ∀ y, gradient φ y = -gradient ρ (x - y) := gradient_comp_sub hρ1 x
  have hint : ∫ y in D, ⟪gradient u y, gradient φ y⟫ = -∫ y, ⟪gradient ρ (x - y), gradient w y⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hgradzero y fun h => hy (hD' h), inner_zero_right], ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall x r
    · have hyO := hO' hy
      have hgw : gradient w y = gradient u y := by
        have : w =ᶠ[𝓝 y] u := (hwu.eventuallyEq_of_mem (hO.mem_nhds hyO))
        simp only [gradient, this.fderiv_eq]
      simp only [hgrad y, hgw, inner_neg_right]
      rw [real_inner_comm]
    · have hz := hgradzero y hy
      have hz' : gradient ρ (x - y) = 0 := by
        have := hgrad y
        rw [hz] at this
        simpa using this.symm
      simp [hz, hz']
  rw [laplacian_moll hρc hρ hwc hw1]
  simp only [one_mul]
  change (∫ y in D, ⟪gradient u y, gradient φ y⟫) + ∫ y, u y * φ y ∂μ = _ - _ at hweak
  rw [hint] at hweak
  simp only [φ] at hweak
  linarith

/-- **Paper Lemma 4.B; blueprint W3 Lemma 4.B, (4.B1)**, for a cell: if `u ∈ C¹(D)` solves `-Δu + uμ = ν₁ - ν₂` weakly in
the open set `D`, `P = P_v ⊆ D`, `P` is essentially covered, and `μ, ν₁, ν₂` are finite on compact subsets of `D` and do not
charge `∂P`, then `∑_{w ∼ v} ∫_{H_{v,w}} ∂_{n} u = ∫_P u dμ - ν₁(P) + ν₂(P)`. -/
theorem sum_surfaceFlux_eq_of_isWeakSolution (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) {D : Set (Euc d)} (hD : IsOpen D)
    (hPD : (T.cell v).carrier ⊆ D) {u : Euc d → ℝ} (hu : ContDiffOn ℝ 1 u D)
    {μ ν₁ ν₂ : Measure (Euc d)} (hw : IsWeakSolution D μ ν₁ ν₂ u)
    (hμ : ∀ K ⊆ D, IsCompact K → μ K < ⊤) (hν₁ : ∀ K ⊆ D, IsCompact K → ν₁ K < ⊤)
    (hν₂ : ∀ K ⊆ D, IsCompact K → ν₂ K < ⊤) (hμ0 : μ (frontier (T.cell v).carrier) = 0)
    (hν₁0 : ν₁ (frontier (T.cell v).carrier) = 0) (hν₂0 : ν₂ (frontier (T.cell v).carrier) = 0) :
    ∑ w ∈ T.neighborFinset v hfin, T.surfaceFlux u v w =
      ∫ x in (T.cell v).carrier, u x ∂μ - (ν₁ (T.cell v).carrier).toReal +
        (ν₂ (T.cell v).carrier).toReal := by
  have hP := (T.cell v).compact
  set P := (T.cell v).carrier with hPdef
  have hPm := hP.measurableSet
  obtain ⟨L, hL, hPL, hLD⟩ := exists_compact_between hP hD hPD
  obtain ⟨w, O, hw1, hwc, -, hO, hLO, hwu⟩ :=
    exists_contDiff_compactSupport_eq_on_nhds (n := 1) hL hD hLD (by simpa using hu)
  have hw1' : ContDiff ℝ 1 w := by simpa using hw1
  obtain ⟨η₀, hη₀, hth⟩ := hP.exists_cthickening_subset_open isOpen_interior hPL
  have hball : ∀ x ∈ P, Metric.closedBall x η₀ ⊆ L := fun x hx =>
    (Metric.closedBall_subset_cthickening hx η₀).trans (hth.trans interior_subset)
  have hPL' : P ⊆ L := hPL.trans interior_subset
  obtain ⟨f, hseq, hfη⟩ := exists_isMollifierSeq (d := d) hη₀
  let ρ : ℕ → Euc d → ℝ := fun n => (f n).normed volume
  have hρ : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => (f n).contDiff_normed (n := ⊤)
  have hρc : ∀ n, HasCompactSupport (ρ n) := fun n => (f n).hasCompactSupport_normed
  have hsm : ∀ n, ContDiff ℝ ∞ (moll (ρ n) w) := fun n => contDiff_moll (hρc n) (hρ n) hw1'.continuous
  -- the three limits on the measure side
  have huL : ContinuousOn u L := hu.continuousOn.mono hLD
  obtain ⟨hI₀, hT₀⟩ := hseq.tendsto_setIntegral_integral hP hL hPL' hfη hball (hμ L hLD hL) hμ0 huL
  obtain ⟨hI₁, hT₁⟩ := hseq.tendsto_setIntegral_integral hP hL hPL' hfη hball (hν₁ L hLD hL) hν₁0
    (a := fun _ => 1) continuousOn_const
  obtain ⟨hI₂, hT₂⟩ := hseq.tendsto_setIntegral_integral hP hL hPL' hfη hball (hν₂ L hLD hL) hν₂0
    (a := fun _ => 1) continuousOn_const
  -- Gauss–Green for the mollifications
  have hGG : ∀ n, ∑ w' ∈ T.neighborFinset v hfin, T.surfaceFlux (moll (ρ n) w) v w' =
      (∫ x in P, ∫ y, u y * ρ n (x - y) ∂μ) - (∫ x in P, ∫ y, 1 * ρ n (x - y) ∂ν₁) +
        ∫ x in P, ∫ y, 1 * ρ n (x - y) ∂ν₂ := fun n => by
    have h2 : ContDiff ℝ 2 (moll (ρ n) w) := by simpa using contDiff_infty.1 (hsm n) 2
    rw [sum_surfaceFlux_eq_integral_laplacian hd hv hfin isOpen_univ (subset_univ _) h2.contDiffOn,
      setIntegral_congr_fun hPm (fun x hx => laplacian_moll_eq_of_isWeakSolution hw hO hwu hw1' hwc (hρ n)
        (hρc n) (r := η₀) (fun t ht => hseq.eq_zero n t ((hfη n).trans ht))
        ((hball x hx).trans hLO) ((hball x hx).trans hLD))]
    exact (integral_add ((hI₀ n).sub (hI₁ n)) (hI₂ n)).trans
      (congrArg (· + ∫ x in P, ∫ y, 1 * ρ n (x - y) ∂ν₂) (integral_sub (hI₀ n) (hI₁ n)))
  -- the flux side
  have hTleft : Tendsto (fun n => ∑ w' ∈ T.neighborFinset v hfin, T.surfaceFlux (moll (ρ n) w) v w') atTop
      (𝓝 (∑ w' ∈ T.neighborFinset v hfin, T.surfaceFlux u v w')) := by
    refine tendsto_finsetSum _ fun w' hw' => ?_
    have hadj : T.adj v w' := (T.mem_neighborFinset hfin).mp hw'
    set e := T.unitEdgeDirection v w' with he
    let g : Euc d → ℝ := fun y => fderiv ℝ w y e
    have hg : Continuous g := (hw1'.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hgc : HasCompactSupport g :=
      (hwc.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L e) (by simp)
    obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
    have hFm : MeasurableSet (T.facet v w') :=
      ((T.cell v).compact.inter (T.cell w').compact).measurableSet
    have : IsFiniteMeasure ((μHE[d - 1]).restrict (T.facet v w')) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (T.toTilingData.facetVolume_ne_top hadj).lt_top⟩
    refine tendsto_integral_of_dominated_convergence (μ := (μHE[d - 1]).restrict (T.facet v w'))
      (fun _ => C) (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun y => ?_) ?_
    · exact (((hsm n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    · rw [fderiv_moll_apply (hρ n).continuous hwc hw1' y e]
      exact abs_moll_le (hseq.integrable n) (hseq.nonneg n) (hseq.integral_eq_one n)
        (fun y => by simpa using hC y) y
    · refine ae_restrict_of_forall_mem hFm fun y hy => ?_
      have hrw : (fun n => fderiv ℝ (moll (ρ n) w) y e) = fun n => moll (ρ n) g y :=
        funext fun n => fderiv_moll_apply (hρ n).continuous hwc hw1' y e
      change Tendsto (fun n => fderiv ℝ (moll (ρ n) w) y e) atTop _
      rw [hrw]
      have hlim := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := f)
        (l := atTop) hseq.tendsto hg y
      have hyO : y ∈ O := hLO (hPL' hy.1)
      have hwu' : w =ᶠ[𝓝 y] u := hwu.eventuallyEq_of_mem (hO.mem_nhds hyO)
      have heq : g y = fderiv ℝ u y e := by
        simp only [g, hwu'.fderiv_eq]
      rw [← heq]
      exact hlim
  have hT := ((hT₀.sub hT₁).add hT₂)
  have hunique := tendsto_nhds_unique (hTleft.congr hGG) hT
  rw [hunique]
  simp [Measure.real]

end ParameterizedWalk
