import PositiveQMetric.S09.BridgedConvLaw
import PositiveQMetric.S09.BridgedCellClauses
import PositiveQMetric.S09.BridgedClauses

/-!
# The `u` clauses of the active-cell block data (bridged)

`conv_u_clauses`: one measurable full-measure set `Ag ⊆ convActiveGood` (chosen before `ε` and the
selection) such that, for every measurable near-minimizer selection `p ↦ Gs (idx p)` and every core budget
`2^{-K} e^{ξ(X_S+G)} b Y_S`, the functions `u_S = 1_{Ag ∩ [S active] ∩ [centre ∈ box]} · (core budget)/F` are
measurable, nonnegative, vanish at the outer cell, dominate the core term at every active cell of `Ag`,
satisfy the local branch `u_S ≤ e^{2ξG} (b/𝓔_{n-K}) Y_S Z_S` and the sum clause
`Σ_S u_S ≤ (⌈2ρₒ⌉₊+1)^d e^{2ξG} (b/𝓔_{n-K}) max Fx`, and `u_S ≤ (core budget)/F` (for the global branch,
with `F ≥ 2C`).
-/

noncomputable section

open MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- The real core-budget term of an active cell. -/
def convCoreTerm (Kn : NoiseKernel d) (K Mb : ℕ) (x₀ : Space d) (Sbox Rosc ξ b : ℝ)
    (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞)
    (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ :=
  (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
    (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 +
      coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1))) *
      (ENNReal.ofReal b * Yb z p.2))).toReal

omit [NeZero d] in
theorem measurable_convCoreTerm (Kn : NoiseKernel d) (K Mb : ℕ) (x₀ : Space d) (Sbox Rosc ξ b : ℝ)
    {Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞}
    (hYb : ∀ z, Measurable (Yb z)) (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) :
    Measurable (convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z) := by
  have hcont : ∀ h' : Coord, Continuous fun x => cellCoarseField Kn K Mb x h' := fun h' =>
    (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (h', 0))).continuous
  have hG : Measurable (coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K) :=
    measurable_coarseBufferOsc (fun x => measurable_cellCoarseField Kn K Mb x) hcont x₀ Sbox Rosc K
  have hX := measurable_cellCoarseField Kn K Mb (cellCenter K z.1)
  have he : Measurable fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 +
        coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1))) :=
    ENNReal.measurable_ofReal.comp
      ((((hX.comp measurable_fst).add (hG.comp measurable_fst)).const_mul ξ).exp)
  unfold convCoreTerm
  exact (measurable_const.mul (he.mul (measurable_const.mul ((hYb z).comp measurable_snd)))).ennreal_toReal

omit [NeZero d] in
/-- A measurable full-measure subset of an almost-sure event. -/
theorem exists_measurable_good_set {α : Type*} [MeasurableSpace α] {μ : Measure α} {Q : α → Prop}
    (h : ∀ᵐ p ∂μ, Q p) : ∃ A : Set α, MeasurableSet A ∧ μ Aᶜ = 0 ∧ ∀ p ∈ A, Q p := by
  refine ⟨(toMeasurable μ {p | ¬ Q p})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 h
  · intro p hp
    by_contra hq
    exact hp (subset_toMeasurable _ _ hq)

/-- **The `u` clauses (core-budget part of SV-09.20) for measurable near-minimizer selections.** -/
theorem conv_u_clauses (Kn : NoiseKernel d) (ρ : Mollifier d) {Rk Rρ : ℝ}
    (hRk : 0 ≤ Rk) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (hRρ : 0 ≤ Rρ) {K Mb n : ℕ}
    (hKn : K ≤ n) {ξ : ℝ} (hξ : 0 < ξ) (x₀ : Space d) {Sbox Rosc ρi ρo : ℝ} (hρio : ρi < ρo)
    (hRosc : ρo + Rρ ≤ Rosc) (hinner : 1 / 2 + Rk + Rρ < ρi)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {R : ℕ} (hR : 0 < R) (chiA eta : ℝ) :
    ∃ Ag : Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)), MeasurableSet Ag ∧
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) Agᶜ = 0 ∧
      Ag ⊆ convActiveGood Kn ρ K Mb ∧
      ∀ (T : NetworkGeometry d) (α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ},
      ε ≤ 2 * Cs.val → (∀ i : Fin 2, 2 * ((dyadicScale (K : ℝ≥0)).1 * ρo) ≤ T.right i - T.left i) →
      ∀ (Gs : ℕ → MarkedPolygonalNetwork T)
        (idx : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℕ), Measurable idx →
      (∀ p, (Gs (idx p)).objective (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
        networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam + ε) →
      ∀ (b : ℝ) (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
          CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞)
        (Fx : CellIdx d K Mb → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ),
      0 ≤ b → (∀ z, Measurable (Yb z)) → (∀ S ω, 0 ≤ Fx S ω) →
      (∀ z ω, (Yb z ω).toReal *
          cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω ≤ Fx (some z) ω) →
      ∃ u : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ,
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧ (∀ p, u none p = 0) ∧
        (∀ z p, p ∈ Ag → cellCenter K z.1 ∈ Osc.box x₀ Sbox →
          ¬ (Gs (idx p)).graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z) →
          convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z p /
            networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
              (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
            u (some z) p) ∧
        (∀ z p, u (some z) p ≤ convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z p /
            networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
              (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam) ∧
        (∀ z p, u (some z) p ≤
          Real.exp (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1) *
            (b / crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
              (chiA - eta) (n - K)) * (Yb z p.2).toReal *
            cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) p.2) ∧
        (∀ p, ∑ S, u S p ≤ (((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) : ℝ) *
          (Real.exp (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1) *
            (b / crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
              (chiA - eta) (n - K)) * Finset.univ.sup' Finset.univ_nonempty (fun S => Fx S p.2))) := by
  classical
  set μ := stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)) with hμ
  have h1 := conv_active_core_div_F (Mb := Mb) Kn ρ hRk hρ hRρ hKn hξ.le x₀ (Sbox := Sbox)
    hρio hRosc hinner hp₀ hp₁ hR chiA eta
  have h2 := conv_active_core_sum_div_F (Mb := Mb) Kn ρ hRk hρ hRρ hKn hξ x₀ (Sbox := Sbox)
    hρio hRosc hinner hp₀ hp₁ hR chiA eta
  obtain ⟨Ag, hAgm, hAgc, hAgQ⟩ := exists_measurable_good_set (h1.and h2)
  refine ⟨Ag, hAgm, hAgc, fun p hp => (hAgQ p hp).1.1, ?_⟩
  intro T α m Cs lam ε hε hlong Gs idx hidx hNM b Yb Fx hb hYb hFx0 hFxYZ
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hρi0 : 0 ≤ ρi := by linarith
  set F : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun p =>
    networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
      (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam with hF_def
  have hFpos : ∀ p, 0 < F p := fun p => networkF_pos _ _ _ _ _
  have hold : Measurable (convOldFields Kn ρ Mb n K) :=
    (measurable_convRcR Kn ρ Mb n K).comp (measurable_fst.prodMk ((measurable_blockMerge _).comp
      (measurable_pi_iff.2 fun j => (measurable_copyZ j).comp measurable_snd)))
  have hw : Measurable fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2 :=
    measurable_s06_fieldDensity ξ (measurable_snd.comp hold)
  have hZ : ∀ i : Fin 2, Measurable (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) := fun i =>
    measurable_s06_fieldBarrier (H := fun k p => (convOldFields Kn ρ Mb n K p).1 k)
      (fun k => (measurable_pi_apply k).comp (measurable_fst.comp hold)) m n (T.center i) α
  have hFm : Measurable F := measurable_networkF T hw hZ Cs lam
  set env := crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
    (chiA - eta) (n - K)
  have henv : 0 < env := crossingEnvelope_pos (fun N => lowCrossingQuantile_pos hd stdP
    (convField ρ (refFine Kn)) (fun N => measurable_sourceStationary ρ (refFine_spec Kn).measurable
      (N : ℝ≥0)) ξ hp₀ hp₁ hR N) _ _
  let act : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Set ℕ := fun z =>
    {j | ¬ (Gs j).graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z)}
  let Az : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) := fun z =>
    Ag ∩ idx ⁻¹' act z ∩ {_p | cellCenter K z.1 ∈ Osc.box x₀ Sbox}
  have hAzm : ∀ z, MeasurableSet (Az z) := fun z =>
    (hAgm.inter (hidx (MeasurableSet.of_discrete))).inter (MeasurableSet.const _)
  let f : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun z p =>
    convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z p / F p
  let u : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun S p =>
    match S with
    | none => (0 : ℝ)
    | some z => (Az z).indicator (f z) p
  have hu_none : ∀ p, u none p = 0 := fun p => rfl
  have hu_some : ∀ z p, u (some z) p = (Az z).indicator (f z) p := fun z p => rfl
  have hcore0 : ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
      (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)), 0 ≤ convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z p / F p := fun z p =>
    div_nonneg ENNReal.toReal_nonneg (hFpos p).le
  have hZ0 : ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
      (ω : CopySpace (fun _ : CellIdx d K Mb => Coord)),
      0 ≤ cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω := by
    intro z ω
    unfold cellZconv
    exact integral_nonneg fun h' => by
      unfold refZ
      exact div_nonneg henv.le (HigherDimLQGMetric.DGZ.acrossDist_nonneg _ _ _ _ _)
  have hloc0 : ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
      (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)), 0 ≤
      Real.exp (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1) *
        (b / env) * (Yb z p.2).toReal *
        cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) p.2 := fun z p =>
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hb henv.le))
      ENNReal.toReal_nonneg) (hZ0 z p.2)
  have hsup0 : ∀ p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord),
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun S => Fx S p.2) := fun p =>
    (hFx0 none p.2).trans (Finset.le_sup' (fun S => Fx S p.2) (Finset.mem_univ none))
  refine ⟨u, ?_, ?_, hu_none, ?_, ?_, ?_, ?_⟩
  · intro S
    cases S with
    | none => exact measurable_const
    | some z =>
      have : u (some z) = (Az z).indicator (f z) := funext (hu_some z)
      rw [this]
      exact ((measurable_convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b hYb z).div hFm).indicator (hAzm z)
  · intro S p
    cases S with
    | none => exact le_of_eq (hu_none p).symm
    | some z => rw [hu_some]; exact Set.indicator_nonneg (fun p _ => hcore0 z p) p
  · intro z p hpAg hbox hact
    have hmem : p ∈ Az z := ⟨⟨hpAg, hact⟩, hbox⟩
    rw [hu_some, Set.indicator_of_mem hmem]
  · intro z p
    rw [hu_some]
    by_cases hmem : p ∈ Az z
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]; exact hcore0 z p
  · intro z p
    rw [hu_some]
    by_cases hmem : p ∈ Az z
    · rw [Set.indicator_of_mem hmem]
      obtain ⟨⟨hpAg, hact⟩, hbox⟩ := hmem
      exact (hAgQ p hpAg).1.2 z hbox T α m Cs lam hε (Gs (idx p)) (hNM p) hact 0 (hlong 0) b
        (Yb z p.2) hb
    · rw [Set.indicator_of_notMem hmem]; exact hloc0 z p
  · intro p
    rw [Fintype.sum_option, hu_none p, zero_add]
    have hsum_eq : ∑ z, u (some z) p = ∑ z, (Az z).indicator (f z) p :=
      Finset.sum_congr rfl (fun z _ => hu_some z p)
    rw [hsum_eq]
    by_cases hpAg : p ∈ Ag
    · set s := Finset.univ.filter (fun z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} =>
        cellCenter K z.1 ∈ Osc.box x₀ Sbox ∧ idx p ∈ act z)
      have e : ∑ z, (Az z).indicator (f z) p =
          ∑ z ∈ s, convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z p / F p := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hc : cellCenter K z.1 ∈ Osc.box x₀ Sbox ∧ idx p ∈ act z
        · rw [if_pos hc, Set.indicator_of_mem (show p ∈ Az z from ⟨⟨hpAg, hc.2⟩, hc.1⟩)]
        · rw [if_neg hc, Set.indicator_of_notMem]
          rintro ⟨⟨-, h2⟩, h3⟩
          exact hc ⟨h3, h2⟩
      rw [e]
      exact (hAgQ p hpAg).2.2 T α m Cs lam hε (Gs (idx p)) (hNM p) 0 (hlong 0) s
        (fun z hz => by
          have := (Finset.mem_filter.1 hz).2
          exact ⟨this.1, this.2⟩)
        b (fun z => Yb z p.2) (fun S => Fx S p.2) hb (fun S => hFx0 S p.2) (fun z => hFxYZ z p.2)
    · have e : ∀ z, (Az z).indicator
          (fun p => convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z p / F p) p = 0 := fun z =>
        Set.indicator_of_notMem (fun h => hpAg h.1.1) _
      rw [Finset.sum_eq_zero (fun z _ => e z)]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (div_nonneg hb henv.le)) (hsup0 p))

/-- **The `θ` clauses (band part of SV-09.20) for measurable near-minimizer selections.** For any
measurable `Ag`, the functions `θ_S = 1_{Ag ∩ [S active] ∩ [centre ∈ box]} · C_c (band mass)/F` are
measurable, nonnegative, dominate `C_c (band mass)/F` at every active cell of `Ag` in the box, and
`Σ_S θ_S ≤ C_c (⌈2r₁⌉₊+1)^d` (`band_sum_le_networkF`). -/
theorem conv_theta_clauses (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} {ξ : ℝ}
    (x₀ : Space d) (Sbox : ℝ) {Rk Rρ r₀ r₁ : ℝ}
    (Ag : Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord))) (hAgm : MeasurableSet Ag)
    (T : NetworkGeometry d) (α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ}
    (hε : ε ≤ 2 * Cs.val) (Gs : ℕ → MarkedPolygonalNetwork T)
    (idx : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℕ) (hidx : Measurable idx)
    (hNM : ∀ p, (Gs (idx p)).objective (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
        (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
      networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
        (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam + ε)
    {Cc : ℝ} (hCc : 0 ≤ Cc) :
    ∃ θ : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ,
      (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧
      (∀ p, ∑ S, θ S p ≤ Cc * (((⌈2 * r₁⌉₊ + 1) ^ d : ℕ) : ℝ)) ∧
      (∀ z p, p ∈ Ag → cellCenter K z.1 ∈ Osc.box x₀ Sbox →
        ¬ (Gs (idx p)).graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z) →
        Cc * (∫⁻ y in (Gs (idx p)).graph.trace ∩
            (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
              obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀)),
            ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val y)
            ∂(Measure.hausdorffMeasure 1)).toReal /
          networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
            (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
          θ (some z) p) := by
  classical
  set F : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun p =>
    networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
      (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam with hF_def
  have hFpos : ∀ p, 0 < F p := fun p => networkF_pos _ _ _ _ _
  have hold : Measurable (convOldFields Kn ρ Mb n K) :=
    (measurable_convRcR Kn ρ Mb n K).comp (measurable_fst.prodMk ((measurable_blockMerge _).comp
      (measurable_pi_iff.2 fun j => (measurable_copyZ j).comp measurable_snd)))
  have hw : Measurable fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2 :=
    measurable_s06_fieldDensity ξ (measurable_snd.comp hold)
  have hZ : ∀ i : Fin 2, Measurable (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) := fun i =>
    measurable_s06_fieldBarrier (H := fun k p => (convOldFields Kn ρ Mb n K p).1 k)
      (fun k => (measurable_pi_apply k).comp (measurable_fst.comp hold)) m n (T.center i) α
  have hFm : Measurable F := measurable_networkF T hw hZ Cs lam
  let band : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Set (Space d) := fun z =>
    cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
      obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀)
  have hbandm : ∀ z, MeasurableSet (band z) := fun z =>
    (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet.diff
      (HigherDimLFPP.DGZ.isOpen_obox _ _).measurableSet
  let dens : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → Space d → ℝ≥0∞ := fun p y =>
    ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val y)
  have hdens : Measurable (Function.uncurry dens) := by
    have heval : Measurable (fun q : C(Space d, ℝ) × Space d => q.1 q.2) :=
      continuous_eval.measurable
    have hpair : Measurable (fun q : (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) ×
        Space d => ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K q.1).2).val, q.2)) :=
      ((measurable_subtype_coe.comp hw).comp measurable_fst).prodMk measurable_snd
    exact (heval.comp hpair).ennreal_ofReal
  let bm : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → ℕ →
      Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun z j p =>
    (∫⁻ y in (Gs j).graph.trace ∩ band z, dens p y ∂(Measure.hausdorffMeasure 1)).toReal
  have hbm : ∀ z j, Measurable (bm z j) := by
    intro z j
    have e : bm z j = fun p => ((Gs j).graph.mass (fun y => (band z).indicator (dens p) y)).toReal := by
      funext p
      simp only [bm]
      unfold PolygonalTrace.mass
      rw [lintegral_indicator (hbandm z), Measure.restrict_restrict (hbandm z), Set.inter_comm]
    rw [e]
    refine (PolygonalTrace.measurable_mass (Gs j).graph ?_).ennreal_toReal
    have : Function.uncurry (fun p y => (band z).indicator (dens p) y) =
        (Set.univ ×ˢ band z).indicator (Function.uncurry dens) := by
      funext q
      obtain ⟨p, y⟩ := q
      by_cases hy : y ∈ band z
      · rw [Function.uncurry_apply_pair, Set.indicator_of_mem hy,
          Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ p) hy)]
        rfl
      · rw [Function.uncurry_apply_pair, Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (fun h => hy h.2)]
    rw [this]
    exact hdens.indicator (MeasurableSet.univ.prod (hbandm z))
  have hbmsel : ∀ z, Measurable fun p => bm z (idx p) p := by
    intro z
    have hj : Measurable fun q : (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) × ℕ =>
        bm z q.2 q.1 :=
      measurable_from_prod_countable_left (fun j => hbm z j)
    have e : (fun p => bm z (idx p) p) =
        (fun q : (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) × ℕ => bm z q.2 q.1) ∘
          (fun p => (p, idx p)) := rfl
    rw [e]
    exact hj.comp (measurable_id'.prodMk hidx)
  let act : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Set ℕ := fun z =>
    {j | ¬ (Gs j).graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z)}
  let Az : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) := fun z =>
    Ag ∩ idx ⁻¹' act z ∩ {_p | cellCenter K z.1 ∈ Osc.box x₀ Sbox}
  have hAzm : ∀ z, MeasurableSet (Az z) := fun z =>
    (hAgm.inter (hidx (MeasurableSet.of_discrete))).inter (MeasurableSet.const _)
  let g : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun z p =>
    Cc * bm z (idx p) p / F p
  have hg0 : ∀ z p, 0 ≤ g z p := fun z p =>
    div_nonneg (mul_nonneg hCc ENNReal.toReal_nonneg) (hFpos p).le
  let θ : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun S p =>
    match S with
    | none => (0 : ℝ)
    | some z => (Az z).indicator (g z) p
  have hθ_none : ∀ p, θ none p = 0 := fun p => rfl
  have hθ_some : ∀ z p, θ (some z) p = (Az z).indicator (g z) p := fun z p => rfl
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · intro S
    cases S with
    | none => exact measurable_const
    | some z =>
      have : θ (some z) = (Az z).indicator (g z) := funext (hθ_some z)
      rw [this]
      exact ((measurable_const.mul (hbmsel z)).div hFm).indicator (hAzm z)
  · intro p S
    cases S with
    | none => exact le_of_eq (hθ_none p).symm
    | some z => rw [hθ_some]; exact Set.indicator_nonneg (fun p _ => hg0 z p) p
  · intro p
    rw [Fintype.sum_option, hθ_none p, zero_add]
    have h1 : ∑ z, θ (some z) p ≤ ∑ z, g z p := Finset.sum_le_sum fun z _ => by
      rw [hθ_some]
      by_cases hmem : p ∈ Az z
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]; exact hg0 z p
    refine h1.trans ?_
    have h2 : ∑ z, g z p = Cc * (∑ z, bm z (idx p) p) / F p := by
      simp only [g]
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [h2, div_le_iff₀ (hFpos p), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCc
    exact band_sum_le_networkF (Gs (idx p)) _ _ Cs lam hε (hNM p) K Mb Finset.univ
  · intro z p hpAg hbox hact
    have hmem : p ∈ Az z := ⟨⟨hpAg, hact⟩, hbox⟩
    rw [hθ_some, Set.indicator_of_mem hmem]

end PositiveQMetric

#print axioms PositiveQMetric.exists_measurable_good_set
#print axioms PositiveQMetric.measurable_convCoreTerm
#print axioms PositiveQMetric.conv_u_clauses
#print axioms PositiveQMetric.conv_theta_clauses
