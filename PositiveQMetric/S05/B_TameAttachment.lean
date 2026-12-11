import PositiveQMetric.S05.TameAttachment
import PositiveQMetric.S05.FieldLaws
import PositiveQMetric.S05.DepthEvents
import PositiveQMetric.S04.B_17
import PositiveQMetric.Prelim.E21PolynomialOscillationPairs
import PositiveQMetric.Prelim.E21PolynomialScale

/-!
# Tame-point attachment for the actual sharp field (second prover)

SV-05.15, Lemma 5.5 and equation (5.12), paper text lines 1335–1351 (PDF p. 25),
stated for the ACTUAL objects of the sharp model:

* `H k ω` is a family of continuous versions of the sharp field `H_k` of (2.1)
  (F-0's `IsSharpVersion`) on a white noise `Wn`;
* `D_n(x,z;U)` is F-0's `weightedDistanceIn ξ (H n ω) U x z`;
* `B_n` is §4's point envelope (4.11),
  `pointMomentEnvelope (s04PointMomentMaximum P ξ H p G hG) (1 - ξQ) η_p n`;
* the neighbourhood is the Euclidean ball `‖x - z‖ ≤ C₀ 2^-m`.

Compared with `tame_points_attach_deterministic_center` (the abstract version
of the first prover), the S05 inputs `RawChainInput`, `TubeOscillationInput`,
`CenterPointLawInput` and `CenterBandLawInput` are all discharged:

* (4.12) is S04's `simultaneous_sharp_pointEnvelope_chain` (SV-04.17), whose own
  inputs are the two upstream statements `SV03RawSuccessiveMeshInput`
  (Proposition 3.3) and `SV04PointMomentsInput` ((4.10)), taken here verbatim;
* the polynomial-tube oscillation (2.14) is E-21's proved
  `sharp_field_polynomial_oscillation_pairs`, applied at each depth
  `k ∈ [m,n]` with the tube constant `A` delivered by (4.12), and summed over
  `k ≥ m` with `uniform_depth_event_probability`;
* the point and band laws are F-0 facts (`centerPointLaw_sharp`,
  `centerBandLaw_sharp`), used through SV-05.14 (`center_bounds_linear_threshold`).

The quantifier `∀ z ∈ Kwork` precedes `∃ E`: the event is center-specific.
The geometric hypothesis `hbuf` is the blueprint's fixed positive boundary buffer
of `Kwork` inside `U` (and inside the working set of Proposition 3.3).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- Every coordinate difference is at most the Euclidean distance. -/
theorem B_maxDistance_le_norm {d : ℕ} (x y : Space d) : maxDistance x y ≤ ‖x - y‖ := by
  apply (maxDistance_le_iff (norm_nonneg _)).mpr
  intro i
  have h := PiLp.norm_apply_le (x - y) i
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at h

/-- The Euclidean distance is at most `√d` times the maximum distance. -/
theorem B_norm_le_of_maxDistance_le {d : ℕ} {x y : Space d} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : maxDistance x y ≤ δ) : ‖x - y‖ ≤ Real.sqrt d * δ := by
  have hc := (maxDistance_le_iff hδ).mp h
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖(x - y) i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, δ ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    _ = Real.sqrt d * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ]

theorem B_maxDistance_triangle {d : ℕ} (x y z : Space d) :
    maxDistance x z ≤ maxDistance x y + maxDistance y z := by
  unfold maxDistance
  exact dist_triangle _ _ _

theorem B_maxDistance_self {d : ℕ} (x : Space d) : maxDistance x x = 0 := by
  unfold maxDistance
  exact dist_self _

/-- A point of the tube about a single point is within the tube radius. -/
theorem B_maxDistance_le_of_mem_tube {d : ℕ} {A : ℝ} {k : ℕ} {x y : Space d}
    (hy : y ∈ tube A k {x}) : maxDistance y x ≤ A * (1 + k : ℝ) ^ 2 * rscale k := by
  obtain ⟨hA, hy⟩ := hy
  have hδ : 0 ≤ A * (1 + k : ℝ) ^ 2 * rscale k := by
    have := (rscale_pos k).le
    positivity
  rw [image_singleton, Metric.cthickening_singleton _ hδ, Metric.mem_closedBall] at hy
  exact hy

theorem B_mem_cbox_of_maxDistance {d : ℕ} {R₀ b : ℝ} {y z : Space d}
    (hz : z ∈ HigherDimLFPP.DGZ.cbox 0 R₀) (hyz : maxDistance y z ≤ b) (hb : 0 ≤ b) :
    y ∈ HigherDimLFPP.DGZ.cbox 0 (|R₀| + b) := by
  have hc := (maxDistance_le_iff hb).mp hyz
  intro i
  have h1 := hz i
  have h2 := hc i
  calc |y i - (0 : Space d) i| ≤ |y i - z i| + |z i - (0 : Space d) i| := abs_sub_le _ _ _
    _ ≤ b + |R₀| := add_le_add h2 (h1.trans (le_abs_self _))
    _ = |R₀| + b := add_comm _ _

/-- `(1+k)² 2^{-k} → 0` along the integers. -/
theorem B_tendsto_poly_rscale :
    Tendsto (fun k : ℕ => (1 + (k : ℝ)) ^ 2 * rscale k) atTop (𝓝 0) := by
  have h := (polynomial_cutoff_tendsto_zero 2).comp tendsto_natCast_atTop_atTop
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, rscale]
  rw [Real.rpow_two, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

theorem B_tendsto_rscale : Tendsto (fun k : ℕ => rscale k) atTop (𝓝 0) := by
  unfold rscale
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Powers of two as exponentials. -/
theorem B_two_rpow_eq_exp (y : ℝ) : (2 : ℝ) ^ y = Real.exp (y * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]

/-- **SV-05.15 (Lemma 5.5, (5.12)) for the actual sharp field.**
For every `ε₁ > 0` there is `η_p,0 > 0` such that for `0 < η_p ≤ η_p,0` and every
probability tolerance `pe > 0` there is `M` such that for all `m ≥ M`, `n ≥ m`
and every deterministic `z ∈ Kwork`, a measurable event of probability at least
`1 - pe` carries, simultaneously for all `x` with `‖x - z‖ ≤ C₀ 2^-m` and all
real `u ≥ 0`: `Z_(m,n,z)(x) ≤ u ⇒ D_n(x,z;U) ≤ B_n exp(-(ξQ_p log 2 - ε₁)m + ξu)`.
The source restriction `ε₁ < ξQ_p log 2 / 2` is not needed. -/
theorem tame_points_attach_actual_sharp {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Wn : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P Wn) (K : NoiseKernel d)
    {ξ Q : ℝ} (hξ : 0 < ξ)
    (H : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ n, Measurable (H n))
    (hsharp : ∀ k : ℕ, IsSharpVersion P Wn K (k : ℝ≥0) (fun x ω => H k ω x))
    (Wset : Set (Space d)) (C₀ : ℝ)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hraw : SV03RawSuccessiveMeshInput P ξ H H Wset C₀)
    (hmom : SV04PointMomentsInput P ξ Q H G)
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / ξ)
    {alpha eps1 : ℝ} (halpha : 0 < alpha) (halphaQ : alpha < Q) (heps1 : 0 < eps1)
    (Kwork U : Set (Space d)) (hU : IsOpen U) {R₀ b : ℝ} (hb : 0 < b)
    (hK : Kwork ⊆ HigherDimLFPP.DGZ.cbox 0 R₀)
    (hbuf : ∀ z ∈ Kwork, ∀ y : Space d, maxDistance y z ≤ b → y ∈ U ∩ Wset) :
    ∃ etaP0 : ℝ, 0 < etaP0 ∧ ∀ etaP : ℝ, 0 < etaP → etaP ≤ etaP0 →
      ∀ pe : ℝ, 0 < pe → ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m, ∀ z ∈ Kwork,
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ x : Space d, ‖x - z‖ ≤ C₀ * rscale m → ∀ u : ℝ, 0 ≤ u →
            barrier alpha m n (fun k y => H k ω y) z x ≤ u →
              weightedDistanceIn ξ (H n ω) U x z ≤ ENNReal.ofReal
                (pointMomentEnvelope (s04PointMomentMaximum P ξ H p G hG) (1 - ξ * Q) etaP n *
                  Real.exp (-(ξ * Q * Real.log 2 - eps1) * m + ξ * u)) := by
  have : NeZero d := ⟨by omega⟩
  set L := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos one_lt_two
  set g₀ := ξ * (Q - alpha) * L with hg₀
  have hg₀0 : 0 < g₀ := by
    have : 0 < Q - alpha := by linarith
    positivity
  set bb := min (eps1 / 6) (g₀ / 3) with hbb
  have hbb0 : 0 < bb := lt_min (by positivity) (by positivity)
  set θ := bb / L with hθ
  have hθ0 : 0 < θ := by positivity
  set γ := bb / ξ with hγ
  have hγ0 : 0 < γ := by positivity
  set a₀ := eps1 / (12 * ξ) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have hθL : θ * L = bb := by rw [hθ]; field_simp
  have hxγ : ξ * γ = bb := by rw [hγ]; field_simp
  have hxa : 2 * ξ * a₀ = eps1 / 6 := by rw [ha₀]; field_simp; ring
  set d₀ := ξ * (Q - alpha) * L - θ * L - ξ * γ with hd₀
  have hd₀0 : 0 < d₀ := by
    have : bb ≤ g₀ / 3 := min_le_right _ _
    rw [hd₀, hθL, hxγ]; linarith
  set r := Real.exp (-d₀) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  -- (4.12) for the sharp field, with loss `θ` (SV-04.17)
  obtain ⟨η₀, hη₀, hchain⟩ := simultaneous_sharp_pointEnvelope_chain hd P ξ Q H hHm Wset C₀
    G hG href hraw hmom hp hpQ hθ0
  refine ⟨η₀ / 2, by positivity, fun etaP he1 he2 pe hpe => ?_⟩
  obtain ⟨Cc, hCc, A, hA, E, hEm, hEfail, hEbound⟩ := hchain etaP he1 (by linarith)
  -- failure of the chain event, uniformly in `n ≥ m`
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, ∀ m ≥ M₁, ∀ n ≥ m, P.real (E m n)ᶜ ≤ pe / 3 := by
    have hev := (ENNReal.tendsto_nhds_zero.mp hEfail) (ENNReal.ofReal (pe / 3))
      (by simp only [gt_iff_lt, ENNReal.ofReal_pos]; positivity)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
    refine ⟨M₁, fun m hm n hn => ?_⟩
    have h1 : P (E m n)ᶜ ≤ ENNReal.ofReal (pe / 3) :=
      (le_iSup (fun n' : {n' : ℕ // m ≤ n'} => P (E m n')ᶜ) ⟨n, hn⟩).trans (hM₁ m hm)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  -- the tube oscillation events (2.14), depth by depth (E-21)
  set A' := Real.sqrt d * A with hA'
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hA'0 : 0 < A' := by positivity
  set R := |R₀| + b with hR
  have hR0 : 0 < R := by positivity
  have hsharp' : ∀ m : ℕ, HigherDimLFPP.IsBandVersion P Wn K.1 ((2 : ℝ) ^ (-(m : ℝ))) 1
      ((fun k x ω => H k ω x) m) := by
    intro m
    have h := hsharp m
    simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast] at h
    exact h
  obtain ⟨C₁, c₁, hC₁, hc₁, m0, hpair⟩ :=
    sharp_field_polynomial_oscillation_pairs K.2 hW hsharp' R A' 2 hR0 hA'0 (by norm_num) γ hγ0
  set Bad : ℕ → Set Ω := fun k => {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
      ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R,
        ‖x - y‖ ≤ A' * (1 + (k : ℝ)) ^ (2 : ℝ) * (2 : ℝ)⁻¹ ^ k ∧
        γ * k < |H k ω x - H k ω y|} with hBad
  set Ev : ℕ → ℕ → Set Ω := fun k _ => if m0 ≤ k then (Bad k)ᶜ else univ with hEv
  have hEvm : ∀ k n, MeasurableSet (Ev k n) := by
    intro k n
    by_cases hk : m0 ≤ k
    · simp only [hEv, hk, ite_true]
      exact (hpair k hk).1.compl
    · simp only [hEv, hk, ite_false]
      exact MeasurableSet.univ
  have hEvfail : ∀ k n, k ≤ n → P.real (Ev k n)ᶜ ≤ shellFailureWeight 0 C₁ c₁ k := by
    intro k n _
    by_cases hk : m0 ≤ k
    · simp only [hEv, hk, ite_true, compl_compl]
      have h2 : P (Bad k) ≤ _ := (hpair k hk).2
      rw [measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal
        (by unfold shellFailureWeight; positivity) (h2.trans_eq ?_)
      unfold shellFailureWeight
      simp only [Nat.cast_zero, zero_mul, zero_sub, neg_mul, neg_div]
    · simp only [hEv, hk, ite_false, compl_univ, measureReal_empty]
      unfold shellFailureWeight
      positivity
  obtain ⟨err, -, herrT, herr⟩ := uniform_depth_event_probability P Ev hEvm
    (shellFailureWeight 0 C₁ c₁) (fun k => by unfold shellFailureWeight; positivity)
    (summable_shellFailureWeight 0 hC₁.le hc₁) hEvfail
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (herrT.eventually_le_const (by positivity : (0 : ℝ) < pe / 3))
  -- the deterministic-center events (SV-05.14 with the F-0 laws)
  obtain ⟨M₃, hM₃⟩ := center_bounds_linear_threshold
    (centerPointLaw_sharp hW K (fun k x ω => H k ω x) hsharp)
    (centerBandLaw_sharp hW K (fun k x ω => H k ω x) hsharp) halpha ha₀0 (pe / 6)
    (by positivity)
  -- the fixed constant of the geometric sum
  set Kθ := Cc / (1 - r) with hKθ
  have hKθ0 : 0 < Kθ := div_pos hCc (by linarith)
  set M₄ : ℕ := ⌈2 * |Real.log Kθ| / eps1⌉₊ with hM₄
  -- geometry: the tubes and the neighbourhood eventually fit in the buffer
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.mp
    (((B_tendsto_poly_rscale.const_mul A).eventually_le_const
        (by simp only [mul_zero]; positivity : A * 0 < b / 2)).and
      ((B_tendsto_rscale.const_mul |C₀|).eventually_le_const
        (by simp only [mul_zero]; positivity : |C₀| * 0 < b / 2)))
  refine ⟨max (max M₁ M₂) (max (max M₃ M₄) (max M₅ m0)), fun m hm n hn z hz => ?_⟩
  have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_left hm)
  have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) (le_of_max_le_left hm)
  have hm34 := le_of_max_le_left (le_of_max_le_right hm)
  have hm3 : M₃ ≤ m := le_of_max_le_left hm34
  have hm4 : M₄ ≤ m := le_of_max_le_right hm34
  have hm50 := le_of_max_le_right (le_of_max_le_right hm)
  have hm5 : M₅ ≤ m := le_of_max_le_left hm50
  have hm0 : m0 ≤ m := le_of_max_le_right hm50
  have hmn : m ≤ n := hn
  -- the center event
  obtain ⟨hc1, hc2⟩ := hM₃ m hm3 z
  have hc1' : P.real {ω | a₀ * m < |H m ω z|} ≤ pe / 6 := hc1
  have hc2' : P.real {ω | ∃ j : ℕ, a₀ * m < H (m + j) ω z - H m ω z - alpha * j * L} ≤
      pe / 6 := hc2
  set Badc := {ω | a₀ * m < |H m ω z|} ∪
    {ω | ∃ j : ℕ, a₀ * m < H (m + j) ω z - H m ω z - alpha * j * L} with hBadc
  have hBadP : P.real Badc ≤ pe / 3 :=
    (measureReal_union_le _ _).trans (by linarith)
  set F := (toMeasurable P Badc)ᶜ with hF
  have hFm : MeasurableSet F := (measurableSet_toMeasurable _ _).compl
  have hFP : P.real Fᶜ ≤ pe / 3 := by
    rw [hF, compl_compl]
    simpa only [measureReal_def, measure_toMeasurable] using hBadP
  have hDm := measurableSet_finiteDepthEvent hEvm m n
  refine ⟨E m n ∩ finiteDepthEvent Ev m n ∩ F, ((hEm m n).inter hDm).inter hFm, ?_, ?_⟩
  · -- probability
    have hle : P.real (E m n ∩ finiteDepthEvent Ev m n ∩ F)ᶜ ≤
        P.real (E m n)ᶜ + P.real (finiteDepthEvent Ev m n)ᶜ + P.real Fᶜ := by
      rw [compl_inter, compl_inter]
      exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    rw [probReal_compl_eq_one_sub (((hEm m n).inter hDm).inter hFm),
      probReal_compl_eq_one_sub hDm] at hle
    have hD := (herr m n hmn).1
    have h1 := hM₁ m hm1 n hn
    have h2 := hM₂ m hm2
    linarith
  · -- the pathwise conclusion
    rintro ω ⟨⟨hωE, hωD⟩, hωF⟩ x hxz u hu hbar
    -- center bounds
    have hnotBad : ω ∉ Badc := fun h => hωF (subset_toMeasurable P Badc h)
    simp only [hBadc, mem_union, mem_ofPred_eq, not_or, not_lt, not_exists] at hnotBad
    obtain ⟨hHm, hHz⟩ := hnotBad
    have hHm' : H m ω z ≤ a₀ * m := (le_abs_self _).trans hHm
    -- barrier
    have hxk := (barrier_le_iff alpha m n (fun k y => H k ω y) z x hu).mp hbar
    -- geometry
    have hzK := hK hz
    obtain ⟨hgeo1, hgeo2⟩ := hM₅ m hm5
    have hrs := (rscale_pos m).le
    have hxz_max : maxDistance x z ≤ C₀ * rscale m := (B_maxDistance_le_norm x z).trans hxz
    have hxz_b2 : maxDistance x z ≤ b / 2 :=
      hxz_max.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₀) hrs).trans hgeo2)
    have hxW : x ∈ Wset := (hbuf z hz x (by linarith)).2
    have hzW : z ∈ Wset := (hbuf z hz z (by rw [B_maxDistance_self]; exact hb.le)).2
    have htubesmall : ∀ k, m ≤ k → A * (1 + k : ℝ) ^ 2 * rscale k ≤ b / 2 := fun k hk =>
      by simpa only [mul_assoc] using (hM₅ k (hm5.trans hk)).1
    -- every point of the two tubes is within `b` of `z`
    have hclose : ∀ k, m ≤ k → ∀ y ∈ tube A k {x} ∪ tube A k {z}, maxDistance y z ≤ b := by
      intro k hk y hy
      rcases hy with hy | hy
      · have := B_maxDistance_le_of_mem_tube hy
        have := htubesmall k hk
        linarith [B_maxDistance_triangle y x z]
      · have := B_maxDistance_le_of_mem_tube hy
        have := htubesmall k hk
        linarith
    have hfit : ∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {z}) ⊆ U ∩ Wset :=
      fun k hk y hy => hbuf z hz y (hclose k (Finset.mem_Icc.mp hk).1 y hy)
    -- tube suprema
    have htubeω : ∀ k, m ≤ k → k ≤ n →
        sSup ((H k ω) '' (tube A k {x} ∪ tube A k {z})) ≤
          max (H k ω x) (H k ω z) + γ * ((k : ℕ) : ℝ) := by
      intro k hmk hkn
      have hωk : ω ∈ Ev k n := (herr m n hmn).2 ω hωD k hmk hkn
      simp only [hEv, hm0.trans hmk, ite_true, hBad, mem_compl_iff, mem_ofPred_eq,
        not_exists, not_and, not_lt] at hωk
      have hrad : ∀ y w : Space d, maxDistance y w ≤ A * (1 + k : ℝ) ^ 2 * rscale k →
          ‖y - w‖ ≤ A' * (1 + (k : ℝ)) ^ (2 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        intro y w hyw
        have h0 : 0 ≤ A * (1 + k : ℝ) ^ 2 * rscale k := by
          have := (rscale_pos k).le
          positivity
        refine (B_norm_le_of_maxDistance_le h0 hyw).trans (le_of_eq ?_)
        rw [hA', Real.rpow_two, rscale]
        ring
      have hbox : ∀ y, maxDistance y z ≤ b → y ∈ HigherDimLFPP.DGZ.cbox 0 R :=
        fun y hy => B_mem_cbox_of_maxDistance hzK hy hb.le
      have hxin : x ∈ tube A k {x} := subset_tube A hA.le k {x} rfl
      refine csSup_le ⟨H k ω x, x, Or.inl hxin, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyb := hclose k hmk y hy
      rcases hy with hy | hy
      · have hxb : maxDistance x z ≤ b := by linarith
        have h := hωk y (hbox y hyb) x (hbox x hxb) (hrad y x (B_maxDistance_le_of_mem_tube hy))
        have := (le_abs_self _).trans h
        have := le_max_left (H k ω x) (H k ω z)
        linarith
      · have hzb : maxDistance z z ≤ b := by rw [B_maxDistance_self]; exact hb.le
        have h := hωk y (hbox y hyb) z (hbox z hzb) (hrad y z (B_maxDistance_le_of_mem_tube hy))
        have := (le_abs_self _).trans h
        have := le_max_right (H k ω x) (H k ω z)
        linarith
    have ha₀m : 0 ≤ a₀ * m := by positivity
    -- the geometric sum
    have hsum : ∑ k ∈ Finset.Icc m n, (2 : ℝ) ^ (-(ξ * Q - θ) * k) *
          Real.exp (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {z}))) ≤
        Real.exp (-(ξ * Q - θ) * m * L + 2 * ξ * a₀ * m + ξ * γ * m + ξ * u) *
          (1 / (1 - r)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine (Finset.sum_le_sum (g := fun j =>
          Real.exp (-(ξ * Q - θ) * m * L + 2 * ξ * a₀ * m + ξ * γ * m + ξ * u) * r ^ j)
          fun j hj => ?_).trans ?_
      · have hjn : j ≤ n - m := by have := Finset.mem_range.mp hj; omega
        have hS := tame_tube_bound (m := m) (j := j) (L := L) hu ha₀m (hxk j hjn)
          (hHz j) hHm' (htubeω (m + j) (by omega) (by omega))
        rw [B_two_rpow_eq_exp]
        exact tame_term_bound (L := L) hξ.le hS
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geom_partial_le hr0.le hr1 _) (Real.exp_pos _).le
    have hKle : Kθ ≤ Real.exp (eps1 * m / 2) := by
      rw [← Real.exp_log hKθ0]
      apply Real.exp_le_exp.mpr
      have h1 := Nat.le_ceil (2 * |Real.log Kθ| / eps1)
      have h2 : 2 * |Real.log Kθ| / eps1 ≤ m := h1.trans (by exact_mod_cast hm4)
      have h3 := (div_le_iff₀ heps1).mp h2
      have := le_abs_self (Real.log Kθ)
      linarith
    have hexpo : -(ξ * Q - θ) * m * L + 2 * ξ * a₀ * m + ξ * γ * m + ξ * u ≤
        -(ξ * Q * L) * m + eps1 * m / 2 + ξ * u := by
      have hbe : bb ≤ eps1 / 6 := min_le_left _ _
      have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have e1 : θ * m * L = bb * m := by rw [← hθL]; ring
      have e2 : ξ * γ * m = bb * m := by rw [hxγ]
      have e3 : 2 * ξ * a₀ * m = eps1 / 6 * m := by rw [hxa]
      have e4 : bb * m ≤ eps1 / 6 * m := mul_le_mul_of_nonneg_right hbe hm0'
      have e5 : -(ξ * Q - θ) * m * L = -(ξ * Q * L) * m + θ * m * L := by ring
      linarith
    -- the real bound
    set Ssum := ∑ k ∈ Finset.Icc m n, (2 : ℝ) ^ (-(ξ * Q - θ) * k) *
          Real.exp (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {z}))) with hSsum
    have hSsum0 : 0 ≤ Ssum := Finset.sum_nonneg fun k _ => by positivity
    have hreal : Cc * Ssum ≤ Real.exp (-(ξ * Q * Real.log 2 - eps1) * m + ξ * u) := by
      calc Cc * Ssum ≤ Cc * (Real.exp (-(ξ * Q - θ) * m * L + 2 * ξ * a₀ * m + ξ * γ * m +
              ξ * u) * (1 / (1 - r))) := mul_le_mul_of_nonneg_left hsum hCc.le
        _ = Kθ * Real.exp (-(ξ * Q - θ) * m * L + 2 * ξ * a₀ * m + ξ * γ * m + ξ * u) := by
          rw [hKθ]; ring
        _ ≤ Real.exp (eps1 * m / 2) * Real.exp (-(ξ * Q * L) * m + eps1 * m / 2 + ξ * u) :=
          mul_le_mul hKle (Real.exp_le_exp.mpr hexpo) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = _ := by
          rw [← Real.exp_add]
          congr 1
          ring
    -- (4.12) at this sample and pair
    have hchainω := hEbound m n hmn ω hωE x hxW z hzW U hU hxz_max hfit
    rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (mul_nonneg hCc.le hSsum0)] at hchainω
    refine hchainω.trans ?_
    set Bn := pointMomentEnvelope (s04PointMomentMaximum P ξ H p G hG) (1 - ξ * Q) etaP n
      with hBn
    by_cases hB : 0 ≤ Bn
    · apply ENNReal.ofReal_le_ofReal
      rw [mul_comm Bn]
      exact mul_le_mul_of_nonneg_right hreal hB
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hCc.le hSsum0)
        (le_of_lt (not_le.mp hB)))]
      exact zero_le

end PositiveQMetric

#print axioms PositiveQMetric.tame_points_attach_actual_sharp
