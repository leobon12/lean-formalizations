import PositiveQMetric.S05.B_TameAttachment
import PositiveQMetric.S05.FieldSplit
import PositiveQMetric.Bridges.F0.S05
import PositiveQMetric.S03.Unconditional
import PositiveQMetric.S04.B_17
import PositiveQMetric.Prelim.E21StationaryCoupling

/-!
# SV-05.15 (Lemma 5.5, (5.12)) for the actual convolution field (second prover, round 2)

Tame-point attachment with `D_n(x,z;U)` the distance of the stationary convolution field
`X_n = H_{0,∞} * ρ_(2^-n)` (`convField`), the barrier of the sharp field `H_k`, and `B_n` the
point envelope (4.11) of the CONVOLUTION point moments (`s04PointMomentMaximum P ξ X_n …`).

* (4.12) is S04's general `simultaneous_pointEnvelope_chain` with `H` sharp and `Y = X`. Its
  input `SV03RawSuccessiveMeshInput` (Proposition 3.3) is discharged here
  (`B_sv03RawSuccessiveMeshInput_conv`, from S03's landed `proposition_3_3_unconditional`); its
  input `SV04PointMomentsInput` ((4.10) for the convolution field) stays NAMED — §4 has not landed
  it (checked with `git log`).
* Import hygiene: S03's `MeshProbability` (imported by `S03.Unconditional`) and §5's
  `FineIndependence` both declare `PositiveQMetric.productBound_of_noise_local`, so this file
  avoids every module that imports `FineIndependence` (in particular `B_SharpAssembly`, hence
  `sharpX`): the sharp field is written `Bridges.natSharp Hs _` (the same object).
* The terminal term of (4.12) is the convolution field on the depth-`n` tubes. It is
  controlled by E-21's landed coupling (2.15), `stationary_sharp_coupling`
  (`sup_V |X_n − H_n| ≤ C√(n+1)` with probability `≥ 1 − ε`), plus the sharp tube
  oscillation (2.14) — the "terminal bounded-variance residual" of the blueprint.
* The deterministic-center bounds are SV-05.14 with the F-0 laws; the sharp tubes at depths
  `m ≤ k < n` are E-21's (2.14), as in `tame_points_attach_actual_sharp`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

section Raw

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)

variable {d : ℕ} [NeZero d]


/-- SV-03.11 / Proposition 3.3 in the exact form of `SV03RawSuccessiveMeshInput`, for the
actual fields (`H` sharp, `Y` the stationary convolution field), working cube `B̄_R(z)` and every
proximity constant `C₀ ≤ 1`, from S03's landed `proposition_3_3_unconditional`. (The same
bridge is being written as `sv03RawSuccessiveMeshInput_source` in the uncommitted
`S04/SourceChains.lean` and `S07/BridgedInputs.lean`; this copy is `B_`-prefixed.) -/
theorem B_sv03RawSuccessiveMeshInput_conv (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (z : Space d) (R : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) {C₀ : ℝ} (hC₀ : C₀ ≤ 1) :
    SV03RawSuccessiveMeshInput P ξ
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n)
      (fun n : ℕ => sourceStationary ρ Fd n) (cbox z R) C₀ := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨q₀, c, C, hq₀, hq₀1, hc, hC, h⟩ :=
    proposition_3_3_unconditional hd hW K hF ρ hH hK hRρ hρ z R
  have hCr := rawChainConstant_pos d
  refine ⟨q₀, max C (rawChainConstant d), c, rawTubeConstant Rρ, hq₀, hq₀1,
    lt_max_of_lt_left hC, hc, by unfold rawTubeConstant; linarith, fun q hq hq1 => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  let E : ℕ → ℕ → Set Ω := fun m n =>
    if m ≤ n then sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
      (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
      ξ q (cbox z R) m n else univ
  refine ⟨E, fun m n => ?_, fun m n hmn => ?_,
    fun m n hmn ω hω r hmr hrn S U hU hS hSb hfit x hx y hy hxy => ?_⟩
  · by_cases hmn : m ≤ n
    · simp only [E, hmn, if_true]; exact (h ξ q hξ hq hq1 m n hmn).1
    · simp only [E, hmn, if_false]; exact MeasurableSet.univ
  · simp only [E, hmn, if_true]
    have h2 := (h ξ q hξ hq hq1 m n hmn).2.1
    let f : ℕ → ℝ := fun j => (2 : ℝ) ^ (d * j) * Real.exp (-c * (1 + (j : ℝ)) ^ 2)
    have hf : Summable f := s04_summable_mesh_failure d hc
    have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
    have hg : Summable (fun j : ℕ => if m - 1 ≤ j then f j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hf
      · split_ifs
        · exact hf0 j
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact hf0 j
    have hshift : (∑' j : ℕ, if m - 1 ≤ j then f j else 0) = ∑' k : ℕ, f (k + (m - 1)) := by
      rw [← hg.sum_add_tsum_nat_add (m - 1)]
      have h0 : ∑ i ∈ Finset.range (m - 1), (if m - 1 ≤ i then f i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by simp only [Finset.mem_range] at hi; omega)
      rw [h0, zero_add]
      exact tsum_congr fun k => if_pos (by omega)
    have hsN : Summable fun k => f (k + (m - 1)) := (summable_nat_add_iff (m - 1)).mpr hf
    have hT0 : 0 ≤ ∑' k : ℕ, f (k + (m - 1)) := tsum_nonneg fun k => hf0 _
    calc P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
            (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
            ξ q (cbox z R) m n)ᶜ
        = ENNReal.ofReal (P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
            (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
            ξ q (cbox z R) m n)ᶜ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C * ∑' k : ℕ, f (k + (m - 1))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hshift]
          exact h2
      _ ≤ ENNReal.ofReal (max C (rawChainConstant d) * ∑' k : ℕ, f (k + (m - 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0)
      _ = ENNReal.ofReal (max C (rawChainConstant d)) *
            ∑' k : ℕ, ENNReal.ofReal (f (k + (m - 1))) := by
          rw [ENNReal.ofReal_mul (le_max_of_le_left hC.le),
            ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 _) hsN]
  · simp only [E, hmn, if_true] at hω
    have hxy' : maxDistance x y ≤ rscale r :=
      hxy.trans (mul_le_of_le_one_left (rscale_pos r).le hC₀)
    have h3 := ((h ξ q hξ hq hq1 m n hmn).2.2 ω hω).1 r hmr hrn S U (cbox z R) hU hS hSb
      subset_rfl hfit x hx y hy hxy'
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold rawChainBudget
    have hSum : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j *
        pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q (n - j) *
        Real.exp (ξ * tubeSup (sourceSharp Hs (fun k => (hH k).continuous) j ω)
          (rawTubeConstant Rρ) j S) := by
      apply Finset.sum_nonneg
      intro j _
      have hb := (point_quantile_unconditional hd hW K hF ρ ξ q hq0 hq1 (n - j)).1
      have := rscale_pos j
      positivity
    have hT : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup (sourceStationary ρ Fd n ω) (rawTubeConstant Rρ) n S) := by
      have := rscale_pos n
      positivity
    have h1 := mul_le_mul_of_nonneg_right (le_max_right C (rawChainConstant d)) hSum
    have h2 := mul_le_mul_of_nonneg_right (le_max_right C (rawChainConstant d)) hT
    simp only [Finset.mul_sum] at h1 ⊢
    rw [mul_add]
    simp only [Finset.mul_sum]
    linarith

end Raw

section Tame

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- A support radius in the form used by Proposition 3.3. -/
theorem B_tsupport_subset_of_radius {ρ : Mollifier d} {Rρ : ℝ}
    (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0) : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ := by
  refine closure_minimal (fun v hv => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hv (hRρ v (le_of_lt (not_le.mp h)))

/-- `C √(n+1) ≤ (γ/2) n` once `n ≥ 8C²/γ²` and `n ≥ 1`. -/
theorem B_sqrt_le_half_linear {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : 8 * C ^ 2 / γ ^ 2 ≤ n) : C * Real.sqrt ((n : ℝ) + 1) ≤ γ / 2 * n := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h8 : 8 * C ^ 2 ≤ γ ^ 2 * n := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < γ ^ 2)).mp hn
    linarith
  have hsq : (C * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ (γ / 2 * n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hl : 0 ≤ C * Real.sqrt ((n : ℝ) + 1) := by positivity
  have hr : 0 ≤ γ / 2 * n := by positivity
  nlinarith [sq_nonneg (C * Real.sqrt ((n : ℝ) + 1) - γ / 2 * n),
    sq_nonneg (C * Real.sqrt ((n : ℝ) + 1) + γ / 2 * n)]

/-- **SV-05.15 (Lemma 5.5, (5.12)) for the actual convolution field.** For every `ε₁ > 0`
there is `η_p,0 > 0` such that for `0 < η_p ≤ η_p,0` and every tolerance `pe > 0` there is
`M` such that for all `m ≥ M`, `n ≥ m` and every deterministic `z ∈ Kwork`, a measurable
event of probability `≥ 1 - pe` carries, for all `x` with `‖x - z‖ ≤ C₀ 2^-m` and all real
`u ≥ 0`: `Z_(m,n,z)(x) ≤ u ⇒ D_n(x,z;U) ≤ B_n exp(-(ξQ_p log 2 - ε₁)m + ξu)`, where
`D_n` is the convolution distance and `B_n` the convolution point envelope (4.11).
Only input: `SV04PointMomentsInput` ((4.10)) for the convolution field. -/
theorem tame_points_attach_conv [NeZero d] (hd : 3 ≤ d) {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hRK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {ξ Q : ℝ} (hξ : 0 < ξ) (z₀ : Space d) (R₁ : ℝ) {C₀ : ℝ} (hC₀ : C₀ ≤ 1)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P ξ Q (convField ρ Fd) G)
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / ξ)
    {alpha eps1 : ℝ} (halpha : 0 < alpha) (halphaQ : alpha < Q) (heps1 : 0 < eps1)
    (Kwork U : Set (Space d)) (hU : IsOpen U) {R₀ b : ℝ} (hb : 0 < b)
    (hKw : Kwork ⊆ HigherDimLFPP.DGZ.cbox 0 R₀)
    (hbuf : ∀ z ∈ Kwork, ∀ y : Space d, maxDistance y z ≤ b →
      y ∈ U ∩ HigherDimLFPP.DGZ.cbox z₀ R₁) :
    ∃ etaP0 : ℝ, 0 < etaP0 ∧ ∀ etaP : ℝ, 0 < etaP → etaP ≤ etaP0 →
      ∀ pe : ℝ, 0 < pe → ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m, ∀ z ∈ Kwork,
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ x : Space d, ‖x - z‖ ≤ C₀ * rscale m → ∀ u : ℝ, 0 ≤ u →
            barrier alpha m n (fun k y => Hs (k : ℝ≥0) y ω) z x ≤ u →
              weightedDistanceIn ξ (convField ρ Fd n ω) U x z ≤ ENNReal.ofReal
                (pointMomentEnvelope (s04PointMomentMaximum P ξ (convField ρ Fd) p G hG)
                    (1 - ξ * Q) etaP n *
                  Real.exp (-(ξ * Q * Real.log 2 - eps1) * m + ξ * u)) := by
  set Wset := HigherDimLFPP.DGZ.cbox z₀ R₁ with hWset
  set H : ℕ → Ω → C(Space d, ℝ) := Bridges.natSharp Hs (fun k => (hH k).continuous) with hHdef
  have hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x) :=
    fun k => hH (k : ℝ≥0)
  have hraw : SV03RawSuccessiveMeshInput P ξ H (convField ρ Fd) Wset C₀ :=
    B_sv03RawSuccessiveMeshInput_conv hd hW K hF ρ hH hRK hRρ0 (B_tsupport_subset_of_radius hRρ)
      z₀ R₁ hξ hC₀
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
  -- (4.12) with `H` sharp and `Y` the convolution field, loss `θ` (SV-04.17)
  obtain ⟨η₀, hη₀, hchain⟩ := simultaneous_pointEnvelope_chain hd P ξ Q H (convField ρ Fd)
    (fun n => (measurable_mollifiedField ρ _).comp hF.measurable) Wset C₀ G hG href hraw hmom
    hp hpQ hθ0
  refine ⟨η₀ / 2, by positivity, fun etaP he1 he2 pe hpe => ?_⟩
  obtain ⟨Cc, hCc, A, hA, E, hEm, hEfail, hEbound⟩ := hchain etaP he1 (by linarith)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, ∀ m ≥ M₁, ∀ n ≥ m, P.real (E m n)ᶜ ≤ pe / 4 := by
    have hev := (ENNReal.tendsto_nhds_zero.mp hEfail) (ENNReal.ofReal (pe / 4))
      (by simp only [gt_iff_lt, ENNReal.ofReal_pos]; positivity)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
    refine ⟨M₁, fun m hm n hn => ?_⟩
    have h1 : P (E m n)ᶜ ≤ ENNReal.ofReal (pe / 4) :=
      (le_iSup (fun n' : {n' : ℕ // m ≤ n'} => P (E m n')ᶜ) ⟨n, hn⟩).trans (hM₁ m hm)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  -- the sharp tube oscillation events (2.14) at tolerance `γ/2`, depth by depth
  set A' := Real.sqrt d * A with hA'
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hA'0 : 0 < A' := by positivity
  set R := |R₀| + b with hR
  have hR0 : 0 < R := by positivity
  have hsharp' : ∀ m : ℕ, HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-(m : ℝ))) 1
      ((fun k x ω => H k ω x) m) := by
    intro m
    have h := hsharp m
    simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast] at h
    exact h
  have hγ2 : 0 < γ / 2 := by positivity
  obtain ⟨C₁, c₁, hC₁, hc₁, m0, hpair⟩ :=
    sharp_field_polynomial_oscillation_pairs K.2 hW hsharp' R A' 2 hR0 hA'0 (by norm_num) (γ / 2) hγ2
  set Bad : ℕ → Set Ω := fun k => {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
      ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R,
        ‖x - y‖ ≤ A' * (1 + (k : ℝ)) ^ (2 : ℝ) * (2 : ℝ)⁻¹ ^ k ∧
        γ / 2 * k < |H k ω x - H k ω y|} with hBad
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
    (herrT.eventually_le_const (by positivity : (0 : ℝ) < pe / 4))
  -- the deterministic-center events (SV-05.14 with the F-0 laws)
  obtain ⟨M₃, hM₃⟩ := center_bounds_linear_threshold
    (centerPointLaw_sharp hW K (fun k x ω => H k ω x) hsharp)
    (centerBandLaw_sharp hW K (fun k x ω => H k ω x) hsharp) halpha ha₀0 (pe / 8)
    (by positivity)
  -- the terminal coupling (2.15) on the working ball
  obtain ⟨Ccp, hCcp, hcoup⟩ := stationary_sharp_coupling K ρ hW hF (H := fun k x ω => H k ω x)
    hsharp (HigherDimLFPP.DGZ.cbox 0 R)
    (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) R).isBounded (pe / 4) (by positivity)
  set M₆ : ℕ := ⌈8 * Ccp ^ 2 / γ ^ 2⌉₊ + 1 with hM₆
  -- the fixed constant of the geometric sum
  set Kθ := Cc / (1 - r) with hKθ
  have hKθ0 : 0 < Kθ := div_pos hCc (by linarith)
  set M₄ : ℕ := ⌈2 * |Real.log Kθ| / eps1⌉₊ with hM₄
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.mp
    (((B_tendsto_poly_rscale.const_mul A).eventually_le_const
        (by simp only [mul_zero]; positivity : A * 0 < b / 2)).and
      ((B_tendsto_rscale.const_mul |C₀|).eventually_le_const
        (by simp only [mul_zero]; positivity : |C₀| * 0 < b / 2)))
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄)) (max (max M₅ m0) M₆),
    fun m hm n hn z hz => ?_⟩
  have hmA := le_of_max_le_left hm
  have hmB := le_of_max_le_right hm
  have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_left hmA)
  have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) (le_of_max_le_left hmA)
  have hm3 : M₃ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_right hmA)
  have hm4 : M₄ ≤ m := le_trans (le_max_right _ _) (le_of_max_le_right hmA)
  have hm5 : M₅ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_left hmB)
  have hm0 : m0 ≤ m := le_trans (le_max_right _ _) (le_of_max_le_left hmB)
  have hm6 : M₆ ≤ m := le_of_max_le_right hmB
  have hmn : m ≤ n := hn
  -- the center event
  obtain ⟨hc1, hc2⟩ := hM₃ m hm3 z
  have hc1' : P.real {ω | a₀ * m < |H m ω z|} ≤ pe / 8 := hc1
  have hc2' : P.real {ω | ∃ j : ℕ, a₀ * m < H (m + j) ω z - H m ω z - alpha * j * L} ≤
      pe / 8 := hc2
  set Badc := {ω | a₀ * m < |H m ω z|} ∪
    {ω | ∃ j : ℕ, a₀ * m < H (m + j) ω z - H m ω z - alpha * j * L} with hBadc
  have hBadP : P.real Badc ≤ pe / 4 :=
    (measureReal_union_le _ _).trans (by linarith)
  set F := (toMeasurable P Badc)ᶜ with hFdef
  have hFm : MeasurableSet F := (measurableSet_toMeasurable _ _).compl
  have hFP : P.real Fᶜ ≤ pe / 4 := by
    rw [hFdef, compl_compl]
    simpa only [measureReal_def, measure_toMeasurable] using hBadP
  -- the coupling event at the cutoff `n`
  set Bcp := {ω | ∃ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R, Ccp * Real.sqrt ((n : ℝ) + 1) <
      |stationaryField ρ ((n : ℝ≥0) + 0) (Fd ω) y - H n ω y|} with hBcp
  have hBcpP : P.real Bcp ≤ pe / 4 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hcoup n 0 zero_le_one)
  set Fc := (toMeasurable P Bcp)ᶜ with hFc
  have hFcm : MeasurableSet Fc := (measurableSet_toMeasurable _ _).compl
  have hFcP : P.real Fcᶜ ≤ pe / 4 := by
    rw [hFc, compl_compl]
    simpa only [measureReal_def, measure_toMeasurable] using hBcpP
  have hDm := measurableSet_finiteDepthEvent hEvm m n
  refine ⟨E m n ∩ finiteDepthEvent Ev m n ∩ F ∩ Fc,
    (((hEm m n).inter hDm).inter hFm).inter hFcm, ?_, ?_⟩
  · -- probability
    have hle : P.real (E m n ∩ finiteDepthEvent Ev m n ∩ F ∩ Fc)ᶜ ≤
        P.real (E m n)ᶜ + P.real (finiteDepthEvent Ev m n)ᶜ + P.real Fᶜ + P.real Fcᶜ := by
      rw [compl_inter, compl_inter, compl_inter]
      exact (measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)
    rw [probReal_compl_eq_one_sub ((((hEm m n).inter hDm).inter hFm).inter hFcm),
      probReal_compl_eq_one_sub hDm] at hle
    have hD := (herr m n hmn).1
    have h1 := hM₁ m hm1 n hn
    have h2 := hM₂ m hm2
    linarith
  · -- the pathwise conclusion
    rintro ω ⟨⟨⟨hωE, hωD⟩, hωF⟩, hωc⟩ x hxz u hu hbar
    have hnotBad : ω ∉ Badc := fun h => hωF (subset_toMeasurable P Badc h)
    simp only [hBadc, mem_union, mem_ofPred_eq, not_or, not_lt, not_exists] at hnotBad
    obtain ⟨hHm, hHz⟩ := hnotBad
    have hHm' : H m ω z ≤ a₀ * m := (le_abs_self _).trans hHm
    have hnotcp : ω ∉ Bcp := fun h => hωc (subset_toMeasurable P Bcp h)
    simp only [hBcp, mem_ofPred_eq, not_exists, not_and, not_lt, add_zero] at hnotcp
    have hxk := (barrier_le_iff alpha m n (fun k y => H k ω y) z x hu).mp hbar
    -- geometry
    have hzK := hKw hz
    obtain ⟨hgeo1, hgeo2⟩ := hM₅ m hm5
    have hrs := (rscale_pos m).le
    have hxz_max : maxDistance x z ≤ C₀ * rscale m := (B_maxDistance_le_norm x z).trans hxz
    have hxz_b2 : maxDistance x z ≤ b / 2 :=
      hxz_max.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₀) hrs).trans hgeo2)
    have hxW : x ∈ Wset := (hbuf z hz x (by linarith)).2
    have hzW : z ∈ Wset := (hbuf z hz z (by rw [B_maxDistance_self]; exact hb.le)).2
    have htubesmall : ∀ k, m ≤ k → A * (1 + k : ℝ) ^ 2 * rscale k ≤ b / 2 := fun k hk =>
      by simpa only [mul_assoc] using (hM₅ k (hm5.trans hk)).1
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
    have hbox : ∀ y, maxDistance y z ≤ b → y ∈ HigherDimLFPP.DGZ.cbox 0 R :=
      fun y hy => B_mem_cbox_of_maxDistance hzK hy hb.le
    -- pointwise sharp tube oscillation at tolerance `γ/2`
    have hosc : ∀ k, m ≤ k → k ≤ n → ∀ y ∈ tube A k {x} ∪ tube A k {z},
        H k ω y ≤ max (H k ω x) (H k ω z) + γ / 2 * ((k : ℕ) : ℝ) := by
      intro k hmk hkn y hy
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
    have hxin : ∀ k, x ∈ tube A k {x} := fun k => subset_tube A hA.le k {x} rfl
    -- sharp tube suprema at depths `m ≤ k ≤ n`
    have htubeω : ∀ k, m ≤ k → k ≤ n →
        sSup ((H k ω) '' (tube A k {x} ∪ tube A k {z})) ≤
          max (H k ω x) (H k ω z) + γ * ((k : ℕ) : ℝ) := by
      intro k hmk hkn
      refine csSup_le ⟨H k ω x, x, Or.inl (hxin k), rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have := hosc k hmk hkn y hy
      have : γ / 2 * ((k : ℕ) : ℝ) ≤ γ * ((k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
      linarith
    -- the terminal convolution term: coupling (2.15) plus the sharp oscillation
    have hM61 : 1 ≤ M₆ := Nat.le_add_left 1 _
    have hn1 : 1 ≤ n := hM61.trans (hm6.trans hmn)
    have hnM6 : 8 * Ccp ^ 2 / γ ^ 2 ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (8 * Ccp ^ 2 / γ ^ 2)
      have h2 : ((⌈8 * Ccp ^ 2 / γ ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (Nat.le_succ _).trans (hm6.trans hmn)
      linarith
    have hcpn := B_sqrt_le_half_linear hCcp.le hγ0 hn1 hnM6
    have hterm_sup : sSup ((convField ρ Fd n ω) '' (tube A n {x} ∪ tube A n {z})) ≤
        max (H n ω x) (H n ω z) + γ * ((n : ℕ) : ℝ) := by
      refine csSup_le ⟨convField ρ Fd n ω x, x, Or.inl (hxin n), rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyR := hbox y (hclose n hmn y hy)
      have hc := hnotcp y hyR
      have hY : convField ρ Fd n ω y = stationaryField ρ (n : ℝ≥0) (Fd ω) y := rfl
      rw [hY]
      have h1 := (le_abs_self _).trans hc
      have h2 := hosc n hmn le_rfl y hy
      linarith
    have ha₀m : 0 ≤ a₀ * m := by positivity
    -- one term of the chain, after the barrier, tube and center bounds
    have hterm : ∀ k, m ≤ k → k ≤ n → ∀ S : ℝ,
        S ≤ max (H k ω x) (H k ω z) + γ * ((k : ℕ) : ℝ) →
        (2 : ℝ) ^ (-(ξ * Q - θ) * k) * Real.exp (ξ * S) ≤
          Real.exp (-(ξ * Q - θ) * m * L + 2 * ξ * a₀ * m + ξ * γ * m + ξ * u) *
            r ^ (k - m) := by
      intro k hmk hkn S hS
      obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
      have hjn : j ≤ n - m := by omega
      have hS' := tame_tube_bound (m := m) (j := j) (L := L) hu ha₀m (hxk j hjn)
        (hHz j) hHm' hS
      rw [B_two_rpow_eq_exp, Nat.add_sub_cancel_left]
      exact tame_term_bound (L := L) hξ.le hS'
    set E0 := -(ξ * Q - θ) * m * L + 2 * ξ * a₀ * m + ξ * γ * m + ξ * u with hE0
    -- the geometric sum
    set Ssum := (∑ k ∈ Finset.Ico m n, (2 : ℝ) ^ (-(ξ * Q - θ) * k) *
          Real.exp (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {z})))) +
        (2 : ℝ) ^ (-(ξ * Q - θ) * n) *
          Real.exp (ξ * sSup ((convField ρ Fd n ω) '' (tube A n {x} ∪ tube A n {z})))
      with hSsum
    have hsum : Ssum ≤ Real.exp E0 * (1 / (1 - r)) := by
      have h1 : (∑ k ∈ Finset.Ico m n, (2 : ℝ) ^ (-(ξ * Q - θ) * k) *
            Real.exp (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {z})))) ≤
          ∑ k ∈ Finset.Ico m n, Real.exp E0 * r ^ (k - m) :=
        Finset.sum_le_sum fun k hk => by
          have hk' := Finset.mem_Ico.mp hk
          exact hterm k hk'.1 hk'.2.le _ (htubeω k hk'.1 hk'.2.le)
      have h2 := hterm n hmn le_rfl _ hterm_sup
      have hgeo : (∑ k ∈ Finset.Ico m n, r ^ (k - m)) + r ^ (n - m) =
          ∑ j ∈ Finset.range (n - m + 1), r ^ j := by
        rw [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel_left]
      calc Ssum ≤ (∑ k ∈ Finset.Ico m n, Real.exp E0 * r ^ (k - m)) +
            Real.exp E0 * r ^ (n - m) := add_le_add h1 h2
        _ = Real.exp E0 * ∑ j ∈ Finset.range (n - m + 1), r ^ j := by
            rw [← hgeo, mul_add, Finset.mul_sum]
        _ ≤ Real.exp E0 * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left (geom_partial_le hr0.le hr1 _) (Real.exp_pos _).le
    have hKle : Kθ ≤ Real.exp (eps1 * m / 2) := by
      rw [← Real.exp_log hKθ0]
      apply Real.exp_le_exp.mpr
      have h1 := Nat.le_ceil (2 * |Real.log Kθ| / eps1)
      have h2 : 2 * |Real.log Kθ| / eps1 ≤ m := h1.trans (by exact_mod_cast hm4)
      have h3 := (div_le_iff₀ heps1).mp h2
      have := le_abs_self (Real.log Kθ)
      linarith
    have hexpo : E0 ≤ -(ξ * Q * L) * m + eps1 * m / 2 + ξ * u := by
      have hbe : bb ≤ eps1 / 6 := min_le_left _ _
      have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have e1 : θ * m * L = bb * m := by rw [← hθL]; ring
      have e2 : ξ * γ * m = bb * m := by rw [hxγ]
      have e3 : 2 * ξ * a₀ * m = eps1 / 6 * m := by rw [hxa]
      have e4 : bb * m ≤ eps1 / 6 * m := mul_le_mul_of_nonneg_right hbe hm0'
      have e5 : -(ξ * Q - θ) * m * L = -(ξ * Q * L) * m + θ * m * L := by ring
      rw [hE0]
      linarith
    have hSsum0 : 0 ≤ Ssum := by
      rw [hSsum]
      exact add_nonneg (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
    have hreal : Cc * Ssum ≤ Real.exp (-(ξ * Q * Real.log 2 - eps1) * m + ξ * u) := by
      calc Cc * Ssum ≤ Cc * (Real.exp E0 * (1 / (1 - r))) := mul_le_mul_of_nonneg_left hsum hCc.le
        _ = Kθ * Real.exp E0 := by rw [hKθ]; ring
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
    set Bn := pointMomentEnvelope (s04PointMomentMaximum P ξ (convField ρ Fd) p G hG)
      (1 - ξ * Q) etaP n with hBn
    by_cases hB : 0 ≤ Bn
    · apply ENNReal.ofReal_le_ofReal
      rw [mul_comm Bn]
      exact mul_le_mul_of_nonneg_right hreal hB
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hCc.le hSsum0)
        (le_of_lt (not_le.mp hB)))]
      exact zero_le

end Tame

end PositiveQMetric

#print axioms PositiveQMetric.B_sv03RawSuccessiveMeshInput_conv
#print axioms PositiveQMetric.tame_points_attach_conv
