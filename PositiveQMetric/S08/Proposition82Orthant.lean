import PositiveQMetric.S08.Proposition82
import PositiveQMetric.S08.OrthantFallback
import PositiveQMetric.S08.AttachmentPath

/-!
# Proposition 8.2 in a clipped orthant (SV-08.11, SV-08.13)

`proposition_8_2_orthant` is `proposition_8_2` for the clipped template `band ∩ orthant` of a signed
orthant code `(clipped, sg)` (paper lines 1684–1686: "The statement holds in the finitely many
clipped orthant versions of the geometry"). The branches are `s08_orthant_good_branch` (records,
chains and core in clipped geometry) and `s08_orthant_fallback_branch` (the clipped fallback
lattice); the records, their tail, the envelopes and the budget moments are the interior ones.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The orthant core box is at most `2·goodCoreBox + 16`. -/
theorem orthCoreBox_le (R : ℝ) (hR : 0 ≤ R) (m : ℕ) :
    orthCoreBox R m ≤ 2 * goodCoreBox R m + 16 := by
  unfold orthCoreBox goodCoreBox
  have hr := rscale_pos m
  have ha : 0 ≤ R / rscale m := div_nonneg hR hr.le
  have hb : (0 : ℝ) ≤ ((2 * (1 + m) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : R / rscale m + ((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2 ≤
      2 * (R / rscale m + ((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 2) := by push_cast at hb ⊢; nlinarith
  have h2 : ⌈R / rscale m + ((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2⌉₊ ≤
      2 * ⌈R / rscale m + ((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 2⌉₊ := by
    apply Nat.ceil_le.mpr
    have hy := Nat.le_ceil (R / rscale m + ((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 2)
    push_cast at hy h1 ⊢
    linarith
  omega

/-- **SV-08.7 mass normalization for the orthant core.** -/
theorem orth_mass_normalize (d : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {K73 χ : ℝ}
    (hK73 : 0 < K73) (h73 : ∀ N m : ℕ, m ≤ N → B (N - m) / B N ≤ K73 * pow2 ((χ + 1) * m))
    {Kq : ℝ} (hKq : 0 ≤ Kq) (b : ℕ → ℝ) (hb : ∀ n, b n ≤ Kq * B n) (hb0 : ∀ n, 0 ≤ b n)
    {R ξ : ℝ} (hR : 0 ≤ R) (hξ : 0 ≤ ξ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N m : ℕ) (σ : ℝ), m ≤ N →
      ((2 * d * (2 * orthCoreBox R m + 1) ^ d : ℕ) : ℝ) * (2 * rscale m * b (N - m)) *
        Real.exp (ξ * σ) ≤ B N * Real.exp (A * ((m : ℝ) + 1) + ξ * σ) := by
  obtain ⟨A, hA, h⟩ := good_mass_normalize d B hB hK73 h73 hKq b hb hb0 hR hξ
  refine ⟨A + d * Real.log 18, add_nonneg hA (by positivity), fun N m σ hmN => ?_⟩
  have hg := h N m σ hmN
  have hg1 : 1 ≤ goodCoreBox R m := by
    unfold goodCoreBox
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    have := div_nonneg hR (rscale_pos m).le
    have : (0 : ℝ) ≤ ((2 * (1 + m) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hbox : (2 * orthCoreBox R m + 1 : ℕ) ≤ 18 * (2 * goodCoreBox R m + 1) := by
    have := orthCoreBox_le R hR m; omega
  have hpow : ((2 * d * (2 * orthCoreBox R m + 1) ^ d : ℕ) : ℝ) ≤
      (18 : ℝ) ^ d * ((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) : ℝ) := by
    have : (2 * d * (2 * orthCoreBox R m + 1) ^ d : ℕ) ≤
        18 ^ d * (2 * d * (2 * goodCoreBox R m + 1) ^ d) := by
      calc 2 * d * (2 * orthCoreBox R m + 1) ^ d ≤ 2 * d * (18 * (2 * goodCoreBox R m + 1)) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbox d)
        _ = 18 ^ d * (2 * d * (2 * goodCoreBox R m + 1) ^ d) := by rw [mul_pow]; ring
    exact_mod_cast this
  have hrest : 0 ≤ (2 * rscale m * b (N - m)) * Real.exp (ξ * σ) := by
    have := rscale_pos m; have := hb0 (N - m); positivity
  have h18 : (18 : ℝ) ^ d ≤ Real.exp (d * Real.log 18 * ((m : ℝ) + 1)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 18 ^ d), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (d : ℝ) * Real.log 18 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc ((2 * d * (2 * orthCoreBox R m + 1) ^ d : ℕ) : ℝ) * (2 * rscale m * b (N - m)) *
        Real.exp (ξ * σ)
      = ((2 * d * (2 * orthCoreBox R m + 1) ^ d : ℕ) : ℝ) *
          ((2 * rscale m * b (N - m)) * Real.exp (ξ * σ)) := by ring
    _ ≤ ((18 : ℝ) ^ d * ((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) : ℝ)) *
          ((2 * rscale m * b (N - m)) * Real.exp (ξ * σ)) :=
        mul_le_mul_of_nonneg_right hpow hrest
    _ = (18 : ℝ) ^ d * (((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) : ℝ) *
          (2 * rscale m * b (N - m)) * Real.exp (ξ * σ)) := by ring
    _ ≤ Real.exp (d * Real.log 18 * ((m : ℝ) + 1)) *
          (B N * Real.exp (A * ((m : ℝ) + 1) + ξ * σ)) :=
        mul_le_mul h18 hg (by have := hb0 (N - m); have := rscale_pos m; positivity) (by positivity)
    _ = B N * Real.exp ((A + d * Real.log 18) * ((m : ℝ) + 1) + ξ * σ) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.2 in a clipped orthant (SV-08.11, SV-08.13).** The all-outcomes common core
for the clipped template `band ∩ orthant` of a signed orthant code: constants first, then the core
and the budget; on every outcome one connected core inside `band ∩ orthant` with mass at most
`B_N Y_{N,L}`, and every crossing arm of the clipped test band is within internal distance (in
`band ∩ orthant`) `C R_N 2^{-cL} len_{D_N}(P)` of it; `Y_{N,L}` is measurable with
`E Y^q ≤ e^{C_q L}`. The records are the interior ones; the metric comparison is assumed for the
relatively open subsets `W ∩ orthant` of the ambient orthant. -/
theorem proposition_8_2_orthant (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    (hX : ∀ t, Measurable (X t)) (hHm : ∀ t, Measurable (H t)) (hFm : ∀ p, Measurable (F p))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {χ η₇ : ℝ}
    (h73 : S08EnvelopeRatiosInput (combinedEnvelope Am Cn) Cn χ η₇)
    {p : ℝ} (hp : 0 < p)
    (h74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    (h55 : S08InverseCrossingTailInput P (fun n => X n) ξ Cn)
    (h214H : E21PolynomialOscillationInput P (fun m x ω => H m ω x))
    (h214X : E21PolynomialOscillationInput P (fun m x ω => X m ω x))
    (h25H : S08AbsoluteSupMomentInput P (fun m => H m))
    (h25X : S08AbsoluteSupMomentInput P (fun m => X m))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg)
    (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ (N : ℕ) (ω : Ω) (W : Set (Space d)), IsOpen W → ∀ (x y : Space d)
      (hx : x ∈ W ∩ s08Orthant clipped sg) (hy : y ∈ W ∩ s08Orthant clipped sg),
      (D N ω).internal (W ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨y, hy⟩) ≤
        weightedDistanceIn ξ (X N ω) (W ∩ s08Orthant clipped sg) x y)
    (hDlow : ∀ (N : ℕ) (ω : Ω) (x y : Space d),
      ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D N ω (x, y)) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (core : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        IsConnected (core N L ω).trace ∧
        (core N L ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope Am Cn N) * Y N L ω ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ (core N L ω).trace,
          y ∈ cbox x (η / 2)) ∧
        (∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) →
          MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          (D N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ (core N L ω).trace} ≤
            ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
              (D N ω).len Parm 0 1) ∧
        ∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, (D N ω).IsCurve (Parms j) 0 1 ∧
            0 < (D N ω).len (Parms j) 0 1 ∧ (D N ω).len (Parms j) 0 1 ≠ ⊤ ∧
            ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) ∧
            (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ (Q : Fin k → ℝ → Space d) (a b : Fin k → ℝ),
            (∀ j, (D N ω).IsCurve (Q j) (a j) (b j) ∧
              MapsTo (Q j) (Icc (a j) (b j)) (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg) ∧
              (∃ s ∈ Icc (0 : ℝ) 1, Q j (a j) = Parms j s) ∧ Q j (b j) ∈ (core N L ω).trace) ∧
            ∑ j, (D N ω).len (Q j) (a j) (b j) ≤
              2 * ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, (D N ω).len (Parms j) 0 1 := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- fixed parameters
  set ε : ℝ := min 1 (Real.log 2 / 4) with hεdef
  set δ : ℝ := Real.log 2 / (4 * ξ) with hδdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hδ0 : 0 < δ := by positivity
  have hθ : ε + ξ * δ < Real.log 2 := by
    have h1 : ε ≤ Real.log 2 / 4 := min_le_right _ _
    have h2 : ξ * δ = Real.log 2 / 4 := by rw [hδdef]; field_simp
    linarith
  set Aosc := s08OscConst d (Rρ + 29) 1 with hAosc
  have hAosc0 : 0 < Aosc := by
    rw [hAosc]; unfold s08OscConst chainTubeConstant
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    push_cast
    have : (0 : ℝ) ≤ Rρ := hRρ
    positivity
  have hRw0 : (0 : ℝ) < r₁ + 2 * η := by linarith
  -- the records' tail and measurability, at a quantile level `q`
  obtain ⟨q₀, hq₀, hq₀1, htailq⟩ := s08Success_tail hd P hW h210 hsym hX hloc 0 (r₁ + η + 1) ξ Cn
    hCn h55 h214H h214X 1 one_pos hRw0 hε0 hε1 hδ0 hAosc0 hFm
  set q := (q₀ + 1) / 2 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hqq : q₀ < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  obtain ⟨Ct, ct, Lt, hCt, hct, htail⟩ := htailq q hqq hq1
  -- the record-outcome theorem
  obtain ⟨Crel, cg, hCrel, hcg, hgood⟩ := s08_orthant_good_branch hd P ρ H X F hX hξ hq0 hq1 hRρ
    hρ Am Cn hCn hp h74 hr₀ hr hη hηr (Rw := r₁ + 2 * η) le_rfl 1 one_pos hε0 hδ0 hθ hsg
  -- smallness of the good depths and the fallback mesh
  have hΛ0 : 0 ≤ s08Lambda (Rρ + 29) 1 := by
    unfold s08Lambda chainTubeConstant; push_cast; linarith
  obtain ⟨Ls, hLs2, hLs⟩ := exists_small_depth hΛ0
    (lt_min (by positivity : (0 : ℝ) < η / 4) (by linarith : (0 : ℝ) < (r₁ - r₀) / 64))
  obtain ⟨J₀, hJ₀⟩ := exists_rscale_le (lt_min (by positivity : (0 : ℝ) < η / 4)
    (by positivity : (0 : ℝ) < r₀ / 4))
  have hJ₀η : rscale J₀ ≤ η / 4 := hJ₀.trans (min_le_left _ _)
  have hJ₀r : rscale J₀ ≤ r₀ / 4 := hJ₀.trans (min_le_right _ _)
  -- envelopes
  set B := combinedEnvelope Am Cn with hBdef
  have hB : ∀ n, 0 < B n := fun n => combinedEnvelope_pos hCn n
  obtain ⟨K73, hK73, h73'⟩ := h73 1 one_pos
  obtain ⟨Kq0, hKq0, hquant⟩ := pointQuantile_le_envelope hd P (fun k => X k) (fun k => hX k) hp
    hB h74
  set Kq : ℝ := Kq0 ^ (1 / p) * (1 - q) ^ (-1 / p) with hKqdef
  have hKq : 0 < Kq := mul_pos (Real.rpow_pos_of_pos hKq0 _) (Real.rpow_pos_of_pos (by linarith) _)
  have hbq0 : ∀ n, 0 ≤ pointQuantile P (fun k => X k) ξ q n := fun n =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 n).le
  obtain ⟨Ag, hAg, hgm⟩ := orth_mass_normalize d B hB hK73 (fun N m hmN => (h73' N m hmN).2.2)
    hKq.le (pointQuantile P (fun k => X k) ξ q) (fun n => hquant q hq0 hq1 n) hbq0
    (R := r₁ + η / 2) (by linarith) hξ.le
  obtain ⟨Kb, κb, hKb, hκb, hBinv⟩ := envelope_inv_le_exp h73 hB
  have hTfb : IsCompact (cbox (0 : Space d) (r₁ + η)) := isCompact_cbox _ _
  have hTfbne : (cbox (0 : Space d) (r₁ + η)).Nonempty := ⟨0, fun i => by simp; linarith⟩
  have hTfbfit : cbox (0 : Space d) (r₁ + η) ⊆ HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η) :=
    fun x hx => hx
  obtain ⟨A₀, hA₀, hfbenv⟩ := fallback_budget_le_envelope (by omega : 1 ≤ d)
    (Cf := s08FallbackCf d r₁ η) (b := 1)
    (by unfold s08FallbackCf; have : 0 ≤ 2 * r₁ + η + 3 := by linarith
        positivity) zero_le_one
    hξ.le hB hKb hκb hBinv J₀ hTfb hTfbne hTfbfit
  let Gfb : ℕ → ℕ → Ω → ℝ≥0∞ := fun N L ω => ENNReal.ofReal (Real.exp (A₀ * ((N : ℝ) + L + 1) +
    ξ * (2 * (d : ℝ) - 1) * ConformalDimension.Field.supAbs
      (HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η)) (X N ω)))
  have hGfbm : ∀ N L, Measurable (Gfb N L) := fun N L => by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.exp
    apply measurable_const.add
    apply Measurable.const_mul
    exact (ConformalDimension.Field.measurable_supAbs
      (HigherDimLFPP.Osc.isCompact_box (0 : Space d) (r₁ + η))).comp (hX N)
  have hTg : IsCompact (cbox (0 : Space d) (r₁ + η + Rρ)) := isCompact_cbox _ _
  have hTgne : (cbox (0 : Space d) (r₁ + η + Rρ)).Nonempty := ⟨0, fun i => by simp; linarith⟩
  let Z : ℕ → Ω → ℝ≥0∞ := fun m ω =>
    armGoodDepthEnvelope Ag ξ (cbox (0 : Space d) (r₁ + η + Rρ)) (fun m => H m) m ω
  have hZm : ∀ m, Measurable (Z m) := fun m =>
    measurable_armGoodDepthEnvelope Ag ξ hTg (fun m => H m) (fun m => hHm m) m
  -- the first successful depth
  set L₀ := max (max Lt Ls) 1 with hL₀
  let E : ℕ → ℕ → Set Ω := fun N j => if L₀ ≤ j ∧ j < N then
    s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1 (r₁ + 2 * η) N j else ∅
  have hEm : ∀ N j, MeasurableSet (E N j) := by
    intro N j
    by_cases h : L₀ ≤ j ∧ j < N
    · simp only [E, h, and_self, if_true]
      exact (htail N j ((le_max_left _ _).trans ((le_max_left _ _).trans h.1)) h.2).1
    · simp only [E, h, if_false]; exact MeasurableSet.empty
  let M : ℕ → ℕ → Ω → ℕ := fun N L => firstGoodDepth L (N - 1) (E N)
  have hMm : ∀ N L, Measurable (M N L) := fun N L => measurable_firstGoodDepth L (N - 1) (hEm N)
  let Y : ℕ → ℕ → Ω → ℝ≥0∞ := fun N L => commonCoreBudget (N - 1) L (M N L) Z (Gfb N L)
  have hYm : ∀ N L, Measurable (Y N L) := by
    intro N L
    by_cases hNL : N - 1 < L
    · have : Y N L = Gfb N L := funext fun ω => by simp [Y, commonCoreBudget, hNL]
      rw [this]; exact hGfbm N L
    · have : Y N L = fun ω => if M N L ω ≤ N - 1 then Z (M N L ω) ω else Gfb N L ω :=
        funext fun ω => by simp [Y, commonCoreBudget, hNL]
      rw [this]
      exact Measurable.ite (measurableSet_le (hMm N L) measurable_const)
        (measurable_eval_index hZm (hMm N L)) (hGfbm N L)
  -- the constants
  set C := max Crel (Real.sqrt d * (3 / 2) / (r₁ - r₀)) + 1 with hCdef
  set c := min cg 1 with hcdef
  have hC : 0 < C := by have := le_max_left Crel (Real.sqrt d * (3 / 2) / (r₁ - r₀)); linarith
  have hc : 0 < c := lt_min hcg one_pos
  -- one core per outcome, on the good branch or the fallback branch
  have hcore : ∀ (N L : ℕ) (ω : Ω), ∃ G : PolygonalTrace (Space d), L₀ ≤ L →
      IsConnected G.trace ∧ G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
        ENNReal.ofReal (B N) * Y N L ω ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ G.trace,
        y ∈ cbox x (η / 2)) ∧
      ∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        (D N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ G.trace} ≤
          ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
            (D N ω).len Parm 0 1 := by
    intro N L ω
    by_cases hL : L₀ ≤ L
    swap
    · exact ⟨PolygonalTrace.s08Empty, fun h => absurd h hL⟩
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hRN : 1 ≤ recordRatio Am Cn N := one_le_recordRatio Am Cn N
    by_cases hgb : L ≤ N - 1 ∧ M N L ω ≤ N - 1
    · -- the good-depth branch at the first successful depth
      have hgood' := firstGoodDepth_good (j₀ := L) (n := N - 1) (E := E N) (ω := ω) hgb.2
      generalize hmdef : firstGoodDepth L (N - 1) (E N) ω = m at hgood'
      obtain ⟨hLm, hEω⟩ := hgood'
      have hmle : m ≤ N - 1 := by rw [← hmdef]; exact hgb.2
      have hmN : m < N := by omega
      have hL₀m : L₀ ≤ m := hL.trans hLm
      have hcond : L₀ ≤ m ∧ m < N := ⟨hL₀m, hmN⟩
      have hω : ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1
          (r₁ + 2 * η) N m := by
        have h' := hEω
        simp only [E] at h'
        rwa [if_pos hcond] at h'
      have hLsm : Ls ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hL₀m)
      obtain ⟨G, hGc, hGU, hGmass, hGdense, hGarm⟩ := hgood N m ω (hLs2.trans hLsm) hmN
        (hLs m hLsm) hω (D N ω) (hDup N ω) (hDlow N ω)
      refine ⟨G, fun _ => ⟨hGc, hGU, ?_, fun x hx => ?_, ?_⟩⟩
      rotate_left
      · obtain ⟨y, hy, hyx⟩ := hGdense x hx
        exact ⟨y, hy, fun i => (hyx i).trans (by linarith)⟩
      rotate_right
      · have hY : Y N L ω = Z m ω := by
          show (if N - 1 < L then Gfb N L ω else
            if firstGoodDepth L (N - 1) (E N) ω ≤ N - 1 then
              Z (firstGoodDepth L (N - 1) (E N) ω) ω else Gfb N L ω) = Z m ω
          rw [hmdef, if_neg (not_lt.mpr hgb.1), if_pos hmle]
        rw [hY]
        refine hGmass.trans ?_
        have h1 := hgm N m (sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ))) hmN.le
        have h2 := sSup_image_le_supAbs hTg hTgne (H m ω)
        simp only [Z, armGoodDepthEnvelope]
        rw [← ENNReal.ofReal_mul (hB N).le]
        apply ENNReal.ofReal_le_ofReal
        refine h1.trans ?_
        apply mul_le_mul_of_nonneg_left _ (hB N).le
        apply Real.exp_le_exp.mpr
        nlinarith
      · intro Parm hcurve hlen hcont hband hstart hend
        refine (hGarm Parm hcurve hlen hcont hband hstart hend).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        have hR0 := (recordRatio_pos Am Cn N).le
        have hCC : Crel ≤ C := by
          have := le_max_left Crel (Real.sqrt d * (3 / 2) / (r₁ - r₀)); linarith
        have hexp : Real.exp (-(cg * Real.log 2) * m) ≤ Real.exp (-(c * Real.log 2) * L) := by
          apply Real.exp_le_exp.mpr
          have hcc : c ≤ cg := min_le_left _ _
          have hLm' : (L : ℝ) ≤ m := by exact_mod_cast hLm
          have : c * L ≤ cg * m := mul_le_mul hcc hLm' (Nat.cast_nonneg L) hcg.le
          nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCC hR0) hexp (Real.exp_pos _).le
          (by positivity)
    · -- the smooth fallback branch
      obtain ⟨hGc, hGU, hGmass, hGdense, hGarm⟩ := s08_orthant_fallback_branch hd hsg hr₀ hr hη hηr hξ
        zero_le_one J₀ hJ₀η hJ₀r B hB N L (X N ω)
      refine ⟨_, fun _ => ⟨hGc, hGU, ?_, hGdense, ?_⟩⟩
      · have hY : Y N L ω = Gfb N L ω := by
          by_cases hNL : N - 1 < L
          · simp only [Y, commonCoreBudget, hNL, if_true]
          · have hM : ¬ M N L ω ≤ N - 1 := fun h => hgb ⟨not_lt.mp hNL, h⟩
            simp only [Y, commonCoreBudget, hNL, if_false, hM]
        rw [hY]
        refine hGmass.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
        exact (hfbenv N L (X N ω)).2
      · intro Parm hcurve _ _ hband hstart hend
        refine (hGarm (D N ω) (hDup N ω) (hDlow N ω) Parm hcurve hband hstart hend).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        have hR0 := (recordRatio_pos Am Cn N).le
        have hCC : Real.sqrt d * (3 / 2) / (r₁ - r₀) ≤ C := by
          have := le_max_right Crel (Real.sqrt d * (3 / 2) / (r₁ - r₀)); linarith
        have hexp : Real.exp (-(1 * L) * Real.log 2) ≤ Real.exp (-(c * Real.log 2) * L) := by
          apply Real.exp_le_exp.mpr
          have hc1 : c ≤ 1 := min_le_right _ _
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          nlinarith [mul_le_mul_of_nonneg_right hc1 (mul_nonneg hL0 hlog2.le)]
        have h0 : 0 ≤ Real.sqrt d * (3 / 2) / (r₁ - r₀) := by
          have : 0 < r₁ - r₀ := by linarith
          positivity
        calc Real.sqrt d * (3 / 2) / (r₁ - r₀) * Real.exp (-(1 * L) * Real.log 2)
            ≤ C * 1 * Real.exp (-(c * Real.log 2) * L) := by
              rw [mul_one]; exact mul_le_mul hCC hexp (Real.exp_pos _).le hC.le
          _ ≤ C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by gcongr
  choose core hcoreP using hcore
  refine ⟨L₀, C, c, le_max_right _ _, hC, hc, core, Y, hYm, ?_, fun N L ω hL => ?_⟩
  swap
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hcoreP N L ω hL
    refine ⟨h1, h2, h3, h4, h5, fun k Parms hP => ?_⟩
    have hK : 0 < C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
      have := recordRatio_pos Am Cn N; positivity
    obtain ⟨Q, a, b, hQ, hsum⟩ := attach_finite_family (D N ω)
      (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
      {y | (y : Space d) ∈ (core N L ω).trace}
      (fun j => {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parms j s})
      (fun j => (D N ω).len (Parms j) 0 1) hK (fun j => (hP j).2.1) (fun j => (hP j).2.2.1)
      (fun j => h5 (Parms j) (hP j).1 (hP j).2.2.1 (hP j).2.2.2.1 (hP j).2.2.2.2.1
        (hP j).2.2.2.2.2.1 (hP j).2.2.2.2.2.2)
    refine ⟨Q, a, b, fun j => ?_, hsum⟩
    obtain ⟨hc1, hc2, ⟨x, ⟨s, hs, hxs⟩, hx⟩, ⟨y, hy, hyb⟩⟩ := hQ j
    exact ⟨hc1, hc2, ⟨s, hs, hx.trans hxs⟩, hyb ▸ hy⟩
  -- the moments of the budget, branch by branch
  intro q' hq'
  obtain ⟨CZ, hCZ, hZmom⟩ := goodDepth_envelope_moment P (fun m => H m) h25H Ag ξ hξ
    (buffer := cbox (0 : Space d) (r₁ + η + Rρ)) (R := r₁ + η + Rρ) (by linarith)
    (fun x hx => hx) (2 * q') (by positivity)
  obtain ⟨AF, hAF, hFmom⟩ := fallback_envelope_moment (by omega : 1 ≤ d) P (fun m => X m) h25X hξ
    (R := r₁ + η) (by linarith) hA₀ (2 * q') (by positivity)
  obtain ⟨Cq, hCq, hbm⟩ := commonCore_budget_moment P (A := CZ) (AF := 2 * AF)
    (D := Real.log Ct) (c := ct) hCZ.le (by positivity) hct hq'
  refine ⟨Cq, hCq, fun N L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  refine hbm (N - 1) L hL1 (M N L) Z (Gfb N L) (hMm N L) (fun m => (hZm m).aemeasurable)
    (hGfbm N L).aemeasurable ?_ ?_ ?_ ?_ ?_
  · intro ω hLN
    by_cases h : M N L ω ≤ N - 1
    · exact (firstGoodDepth_good h).1
    · omega
  · intro ω; exact firstGoodDepth_le_succ _ _ _ _
  · intro m _; exact hZmom m
  · intro m hLm
    by_cases hmN : m < N
    · refine (measure_mono (fun ω hω => firstGoodDepth_tail_subset (E := E N) hLm
        (by omega : m ≤ N - 1) hω)).trans ?_
      have hL₀m : L₀ ≤ m := hL.trans hLm
      have hcond : L₀ ≤ m ∧ m < N := ⟨hL₀m, hmN⟩
      have hEeq : E N m = s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1
          (r₁ + 2 * η) N m := by simp only [E, hcond, and_self, if_true]
      rw [hEeq]
      refine (htail N m ((le_max_left _ _).trans ((le_max_left _ _).trans hL₀m)) hmN).2.trans
        (le_of_eq ?_)
      congr 1
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hCt, neg_mul]
    · have hempty : {ω | m < M N L ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        show firstGoodDepth L (N - 1) (E N) ω ≤ m
        have h1 := firstGoodDepth_le_succ L (N - 1) (E N) ω
        have h2 : L ≤ m := hLm
        omega
      rw [hempty, measure_empty]; exact bot_le
  · refine (hFmom N L).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hNc : (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) + 1 := by
      have : N ≤ (N - 1) + 1 := by omega
      exact_mod_cast this
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hN0 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.orth_mass_normalize
#print axioms PositiveQMetric.proposition_8_2_orthant
