import PositiveQMetric.S10.BridgedField
import PositiveQMetric.S10.EndpointConcrete
import PositiveQMetric.Interfaces.I06CloseTransfer
import PositiveQMetric.S07.BridgedS04
import HigherDimLFPP.Exist.Discretize

/-!
# SV-10.12 (Theorem 11.1(3), (11.2)) for the actual stationary field, in I06's form

Packet PR-SV-10 (round 2, bridged forms). Paper Theorem 11.1(3), text lines 2088–2092; blueprint
step SV-10.12. The conclusion is exactly `S10StationaryEndpointMoments p P Fd b`
(`Interfaces/I06CloseTransfer.lean`), the SV-10.12 clause of I06's producer contract, which
PR-SV-10-B2 carries as `S10B2EndpointInput` with `b = s10b2b` (producer: this packet).

For the actual F-0 fields (`IsFineVersion`; sharp versions are constructed with
`exists_sharpVersion`) every field-level input of `S10/EndpointConcrete.lean` is discharged:
(2.10) (`Bridges.ConvolutionDecompositionInput_holds`), Lemma 2.5(1) for `H` and `X`
(`BridgedField.lean`), measurability, and the mollifier support. What remains are the integer
short bridges (7.7) on the reference domain (`S07ShortBridgeInput`, order `8q`; §7's
`bridged_conv_shortBridgeInput_s04` with §6's reference-moment input) and the normalizer
comparisons `B_n ≤ K₁ b_n`, `S10StationaryIntegerRatios`, `S10StationaryFractionalBridge`
(SV-10.7/10.8/10.10 for the actual field, PR-SV-10-B2's `B2_Normalizers.lean`).

* (11.2), item (b): `s10_bridge_general_of_ref` at order `2q` (the Hölder exponent is that of the
  reference bridge, the same for every `(U, K)`), then Cauchy–Schwarz against `1` for order `q`.
* uniform `2q` moments for a fixed pair `x, y` in a connected open `U`, item (a): join `x, y` by a
  path in `U` (`pcwJoined_of_isPreconnected`), cut it into `N` pieces shorter than the radius of
  (b) on the compact path image, and add: the triangle inequality in `U`, subadditivity of
  `r ↦ r^{2q}` (`2q ≤ 1`), and the bound of (b) for each piece. No dilated-family input is used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

/-- A positive support radius of the mollifier: `ρ z = 0` for `‖z‖ ≥ R_ρ`. -/
theorem s10br_mollifier_support (ρ : Mollifier d) :
    ∃ Rρ : ℝ, 0 < Rρ ∧ ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
    ρ.1.hasCompactSupport.isCompact.isBounded
  refine ⟨max R 0 + 1, by positivity, fun z hz => ?_⟩
  by_contra hne
  have hz' := hR (subset_tsupport _ hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hz'
  have := le_max_left R 0
  linarith

/-- The real-cutoff ratio bound `b_{t-k} ≤ C_k b_t` (`t ≥ k`) from the integer ratios (11.1)
and the fractional bridge (SV-10.8, SV-10.10). -/
theorem s10br_hratio (p : Parameters) (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t)
    (hint : S10StationaryIntegerRatios p b) (hfrac : S10StationaryFractionalBridge b) :
    ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧ ∀ t : ℝ≥0, (k : ℝ≥0) ≤ t → b (t - k) ≤ Ck * b t := by
  obtain ⟨c, C, hc, hC, hr⟩ := hint 1 one_pos
  obtain ⟨kf, Kf, hkf, hKf, hfr⟩ := hfrac
  intro k
  refine ⟨Kf * (C * (2 : ℝ) ^ ((χ p + 1) * (k : ℝ))) / kf, by positivity, fun t hkt => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(t : ℝ)⌋₊ := ⟨_, rfl⟩
  have hnt : (n : ℝ) ≤ t := by rw [hn]; exact Nat.floor_le t.2
  have htn1 : (t : ℝ) < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have hkn : k ≤ n := by
    rw [hn]; apply Nat.le_floor; exact_mod_cast hkt
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, θ = t - (n : ℝ≥0) := ⟨_, rfl⟩
  have hnt' : (n : ℝ≥0) ≤ t := by exact_mod_cast hnt
  have hθr : (θ : ℝ) = t - n := by rw [hθ, NNReal.coe_sub hnt']; simp
  have hθ1 : θ ≤ 1 := by
    have : (θ : ℝ) ≤ 1 := by rw [hθr]; linarith
    exact_mod_cast this
  have ht : t = (n : ℝ≥0) + θ := by
    apply NNReal.eq; rw [NNReal.coe_add, hθr]; simp
  have htk : t - (k : ℝ≥0) = ((n - k : ℕ) : ℝ≥0) + θ := by
    apply NNReal.eq
    rw [NNReal.coe_sub hkt, NNReal.coe_add, hθr]
    simp only [NNReal.coe_natCast, Nat.cast_sub hkn]
    ring
  have h1 := (hfr (n - k) θ hθ1).2
  have h2 := (hr (n - k) n (Nat.sub_le n k)).2
  have h3 := (hfr n θ hθ1).1
  have hexp : ((n : ℝ) - ((n - k : ℕ) : ℝ)) = k := by push_cast [hkn]; ring
  rw [hexp, div_le_iff₀ (hb n)] at h2
  rw [← ht] at h3
  rw [htk]
  set X : ℝ := (2 : ℝ) ^ ((χ p + 1) * (k : ℝ)) with hX
  have hXp : 0 < X := by positivity
  calc b (((n - k : ℕ) : ℝ≥0) + θ) ≤ Kf * b (n - k : ℕ) := h1
    _ ≤ Kf * (C * X * b n) := mul_le_mul_of_nonneg_left h2 hKf.le
    _ = Kf * (C * X) / kf * (kf * b n) := by
        rw [div_mul_eq_mul_div, eq_div_iff hkf.ne']; ring
    _ ≤ Kf * (C * X) / kf * b t := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Subadditivity of `r ↦ r^q` (`0 < q ≤ 1`) over finite sums in `ℝ≥0∞`. -/
theorem s10br_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) : (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hq0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1).trans (add_le_add le_rfl ih)

/-- **Chain bound.** For points `z 0, …, z N` of a connected open `U`, the normalized
`r`-th moment of `D(z 0, z N; U)` is at most the sum of those of the consecutive pairs
(`0 < r ≤ 1`). -/
theorem s10br_chain_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : Ω → C(Space d, ℝ)) (hφm : ∀ x, Measurable fun ω => φ ω x)
    (ξ : ℝ) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {bt : ℝ} (hbt : 0 < bt) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (z : ℕ → Space d) (N : ℕ) (hN : 1 ≤ N) (hz : ∀ i ≤ N, z i ∈ U) :
    (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (φ ω) U (z 0) (z N) / bt) ^ r ∂P) ≤
      ∑ i ∈ Finset.range N,
        ∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (φ ω) U (z i) (z (i + 1)) / bt) ^ r ∂P := by
  have hchain : ∀ ω, ∀ k, 1 ≤ k → k ≤ N → lfppDistOn ξ (φ ω) U (z 0) (z k) ≤
      ∑ i ∈ Finset.range k, lfppDistOn ξ (φ ω) U (z i) (z (i + 1)) := by
    intro ω k hk1
    induction k, hk1 using Nat.le_induction with
    | base => intro _; simp
    | succ k hk ih =>
      intro hkN
      rw [Finset.sum_range_succ]
      exact (lfppDistOn_triangle_of_isPreconnected hU hUc (φ ω).continuous (hz 0 (by omega))
        (hz k (by omega)) (hz (k + 1) hkN)).trans (add_le_add (ih (by omega)) le_rfl)
  have hmeas : ∀ i, Measurable fun ω =>
      ENNReal.ofReal (lfppDistOn ξ (φ ω) U (z i) (z (i + 1)) / bt) ^ r := fun i =>
    (((measurable_lfppDistOn (H := fun x ω => φ ω x) (fun ω => (φ ω).continuous) hφm hU ξ
      (z i) (z (i + 1))).div_const bt).ennreal_ofReal).pow_const r
  calc (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (φ ω) U (z 0) (z N) / bt) ^ r ∂P)
      ≤ ∫⁻ ω, ∑ i ∈ Finset.range N,
          ENNReal.ofReal (lfppDistOn ξ (φ ω) U (z i) (z (i + 1)) / bt) ^ r ∂P := by
        apply lintegral_mono
        intro ω
        have hnn : ∀ i ∈ Finset.range N, 0 ≤ lfppDistOn ξ (φ ω) U (z i) (z (i + 1)) / bt :=
          fun i _ => div_nonneg (lfppDistOn_nonneg _ _ _ _ _) hbt.le
        calc ENNReal.ofReal (lfppDistOn ξ (φ ω) U (z 0) (z N) / bt) ^ r
            ≤ ENNReal.ofReal (∑ i ∈ Finset.range N,
                lfppDistOn ξ (φ ω) U (z i) (z (i + 1)) / bt) ^ r := by
              apply ENNReal.rpow_le_rpow _ hr0.le
              apply ENNReal.ofReal_le_ofReal
              rw [← Finset.sum_div]
              exact div_le_div_of_nonneg_right (hchain ω N hN le_rfl) hbt.le
          _ = (∑ i ∈ Finset.range N, ENNReal.ofReal
                (lfppDistOn ξ (φ ω) U (z i) (z (i + 1)) / bt)) ^ r := by
              rw [ENNReal.ofReal_sum_of_nonneg hnn]
          _ ≤ _ := s10br_rpow_sum_le _ _ hr0 hr1
    _ = _ := lintegral_finsetSum _ fun i _ => hmeas i

/-- The two-term bound of `s10_bridge_general_of_ref`, for separations `a ∈ [0,1]`, is at most
`C a^{min(β/4, p)}` (the exponent is explicit, so it does not depend on the constants). -/
theorem s10br_two_terms_le {Kc Ks : ℝ≥0∞} {M' β p : ℝ} (hKc : Kc < ⊤) (hKs : Ks < ⊤)
    (hM' : 0 ≤ M') (hβ : 0 < β) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      Kc * ENNReal.ofReal (M' * a ^ β) ^ (1 / (4 : ℝ)) + Ks * ENNReal.ofReal (a ^ p) ≤
        ENNReal.ofReal (C * a ^ (min (β / 4) p)) := by
  have hγ0 : 0 < min (β / 4) p := lt_min (by positivity) hp
  refine ⟨Kc.toReal * M' ^ (1 / (4 : ℝ)) + Ks.toReal, by positivity, fun a ha ha1 => ?_⟩
  have h1 : a ^ (β / 4) ≤ a ^ (min (β / 4) p) :=
    Real.rpow_le_rpow_of_exponent_ge' ha ha1 hγ0.le (min_le_left _ _)
  have h2 : a ^ p ≤ a ^ (min (β / 4) p) :=
    Real.rpow_le_rpow_of_exponent_ge' ha ha1 hγ0.le (min_le_right _ _)
  have e1 : ENNReal.ofReal (M' * a ^ β) ^ (1 / (4 : ℝ)) =
      ENNReal.ofReal (M' ^ (1 / (4 : ℝ)) * a ^ (β / 4)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow hM' (by positivity), ← Real.rpow_mul ha]
    congr 2; ring
  rw [e1, ← ENNReal.ofReal_toReal hKc.ne, ← ENNReal.ofReal_toReal hKs.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hK1 : 0 ≤ Kc.toReal * M' ^ (1 / (4 : ℝ)) := by positivity
  calc Kc.toReal * (M' ^ (1 / (4 : ℝ)) * a ^ (β / 4)) + Ks.toReal * a ^ p
      = (Kc.toReal * M' ^ (1 / (4 : ℝ))) * a ^ (β / 4) + Ks.toReal * a ^ p := by ring
    _ ≤ (Kc.toReal * M' ^ (1 / (4 : ℝ))) * a ^ (min (β / 4) p) +
        Ks.toReal * a ^ (min (β / 4) p) := by gcongr
    _ = _ := by ring

/-- I06's normalized distance `b_t^{-1} · lfppDistanceIn` is the real normalized internal
distance of the stationary field, for joined endpoints. -/
theorem s10br_normalized_eq (ξ : ℝ) (ρ : Mollifier d) {Ω : Type*} (Fd : Ω → Distribution d)
    (t : ℝ≥0) (ω : Ω) {U : Set (Space d)} {x y : Space d} (hj : PcwJoined U x y) {bt : ℝ}
    (hbt : 0 < bt) :
    ENNReal.ofReal bt⁻¹ * lfppDistanceIn ξ ρ (dyadicScale t) (Fd ω) U x y =
      ENNReal.ofReal (lfppDistOn ξ (sourceStationary ρ Fd t ω) U x y / bt) := by
  rw [lfppDistanceIn, weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ _ _) hj,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hbt.le), div_eq_inv_mul]
  rfl

/-- **SV-10.12 / Theorem 11.1(3) for the actual stationary field, in I06's form**
(`S10StationaryEndpointMoments`), for any positive normalizer `b` with the integer ratios and
the fractional bridge of (11.1) and `B_n ≤ K₁ b_n`, given the integer short bridges (7.7) on the
reference domain at order `8q` with envelope `B` (§7). Exponents: moments of order `2q` (item
(a)) and `q` (item (b)), `0 < q ≤ 1/2`. -/
theorem s10br_endpointMoments_of_bridge (p : Parameters) [NeZero p.d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 1 / 2)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hbridge : S07ShortBridgeInput P
      (fun n ω x y => lfppDistOn p.ξ.1 (sourceStationary p.ρ Fd n ω) (obox 0 2) x y) B
      (obox (0 : Rd p.d) 2) (2 * (4 * q)))
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hBb : ∀ n : ℕ, B n ≤ K₁ * b n)
    (hint : S10StationaryIntegerRatios p b) (hfrac : S10StationaryFractionalBridge b) :
    S10StationaryEndpointMoments p P Fd b := by
  classical
  have hP := hW.isProbabilityMeasure
  have hξ : 0 < p.ξ.1 := p.ξ.2
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have h210 := Bridges.ConvolutionDecompositionInput_holds hW K hF p.ρ hHs
  obtain ⟨Rρ, hRρ, hSupport⟩ := s10br_mollifier_support p.ρ
  have hXm := s10br_measX hF p.ρ
  have hHm := s10br_measH hHs
  have hFm := s10br_measF hF p.ρ hHs
  have hE21 := s10br_e21RealDepthSupMoment_sharp hW K hHs
  have hE21X := s10br_e21RealDepthSupMoment_stationary hW K hF p.ρ
  have hratio := s10br_hratio p b hb hint hfrac
  obtain ⟨kf, Kf, hkf, hKf, hfr⟩ := hfrac
  have hlow : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → kf * b n ≤ b ((n : ℝ≥0) + θ) :=
    fun n θ hθ => (hfr n θ hθ).1
  -- the reference real-cutoff bridge at order `4q = 2·(2q)`
  obtain ⟨Kc₀, M, β, hKc₀, hM, hβ, href⟩ := s10_ref_bridge_real h210 hRρ hSupport hXm hHm hFm
    hE21 hξ B hB (show 0 < 4 * q by positivity) hbridge b hb hkf hK₁ hlow hBb
  have href' : ∀ t : ℝ≥0, ∀ x ∈ cbox (0 : Rd p.d) (1 / 2), ∀ y ∈ cbox (0 : Rd p.d) (1 / 2),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn p.ξ.1 (sourceStationary p.ρ Fd t ω) (obox 0 2) x y /
        b t) ^ (2 * (2 * q)) ∂P) ≤
        Kc₀ * ENNReal.ofReal (M * 2 ^ β * ‖x - y‖ ^ β) ^ (1 / (2 : ℝ)) := by
    intro t x hx y hy
    rw [show 2 * (2 * q) = 4 * q by ring]
    exact href t x hx y hy
  have h2q : (0 : ℝ) < 2 * q := by positivity
  -- the general bridge at order `2q`, with the exponent of the reference bridge
  have hgen := fun {U Kset : Set (Rd p.d)} (hU : IsOpen U) (hK : IsCompact Kset)
      (hKU : Kset ⊆ U) => s10_bridge_general_of_ref h210 hRρ hSupport hXm hHm hFm hE21 hE21X hξ
    h2q b hb hkf hlow hKc₀ hM hβ href' hratio hU hK hKU
  refine ⟨q, min (β / 4) (2 * q) / 2, hq, by positivity, ?_, ?_⟩
  · -- (a): uniform `2q` moments for a fixed pair, by a chain along a path
    intro U hUc x y hx hy
    have hUo : IsOpen (U : Set (Space p.d)) := U.isOpen
    obtain ⟨γ, hγ, hγU⟩ := pcwJoined_of_isPreconnected hUo hUc.isPreconnected hx hy
    set Kset := γ '' Icc (0 : ℝ) 1 with hKset
    have hKc : IsCompact Kset := isCompact_Icc.image_of_continuousOn hγ.continuousOn
    have hKU : Kset ⊆ U := hγU.image_subset
    obtain ⟨Kc, Ks, M', r₀, hKcf, hKsf, hM', hr₀, hbd⟩ := hgen hUo hKc hKU
    obtain ⟨δ, hδ, hδγ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn) r₀ hr₀
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h] at hNpos; simp at hNpos
      · exact_mod_cast h)
    set z : ℕ → Space p.d := fun i => γ (i / N) with hz
    have hzI : ∀ i ≤ N, (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun i hi =>
      ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast hi⟩
    have hzK : ∀ i ≤ N, z i ∈ Kset := fun i hi => ⟨_, hzI i hi, rfl⟩
    have hzU : ∀ i ≤ N, z i ∈ (U : Set (Space p.d)) := fun i hi => hKU (hzK i hi)
    have hz0 : z 0 = x := by simp [hz, hγ.source]
    have hzN : z N = y := by simp only [hz]; rw [div_self hNpos.ne']; exact hγ.target
    have hstep : ∀ i < N, ‖z i - z (i + 1)‖ ≤ r₀ := by
      intro i hi
      have h := hδγ _ (hzI i hi.le) _ (hzI (i + 1) hi) (by
        rw [Real.dist_eq, show (i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = -(1 / N) by
          push_cast; field_simp; ring, abs_neg, abs_of_pos (by positivity)]
        rw [div_lt_iff₀ hNpos]
        rw [div_lt_iff₀ hδ] at hN
        linarith)
      rw [← dist_eq_norm]; exact h.le
    refine ⟨∑ i ∈ Finset.range N, (Kc * ENNReal.ofReal (M' * ‖z i - z (i + 1)‖ ^ β) ^
      (1 / (4 : ℝ)) + Ks * ENNReal.ofReal (‖z i - z (i + 1)‖ ^ (2 * q))), ?_, fun t => ?_⟩
    · refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
      · exact ENNReal.mul_lt_top hKcf (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          ENNReal.ofReal_ne_top)
      · exact ENNReal.mul_lt_top hKsf ENNReal.ofReal_lt_top
    · have hj : PcwJoined (U : Set (Space p.d)) x y :=
        pcwJoined_of_isPreconnected hUo hUc.isPreconnected hx hy
      have heq : (fun ω => (ENNReal.ofReal (b t)⁻¹ *
          lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (Fd ω) U x y) ^ (2 * q)) =
          fun ω => ENNReal.ofReal (lfppDistOn p.ξ.1 (sourceStationary p.ρ Fd t ω) U x y /
            b t) ^ (2 * q) := by
        funext ω; rw [s10br_normalized_eq p.ξ.1 p.ρ Fd t ω hj (hb t)]
      rw [heq]
      have hch := s10br_chain_moment (P := P) (fun ω => sourceStationary p.ρ Fd t ω)
        (fun x => hXm t x) p.ξ.1 hUo hUc.isPreconnected (hb t) h2q (by linarith) z N hN1 hzU
      rw [hz0, hzN] at hch
      refine hch.trans (Finset.sum_le_sum fun i hi => ?_)
      have hiN : i < N := Finset.mem_range.mp hi
      exact hbd t (z i) (hzK i hiN.le) (z (i + 1)) (hzK (i + 1) hiN) (hstep i hiN)
  · -- (b): the Hölder bound (11.2) at order `q`
    intro U hUc Kset hK hKU
    have hUo : IsOpen (U : Set (Space p.d)) := U.isOpen
    obtain ⟨Kc, Ks, M', r₀, hKcf, hKsf, hM', hr₀, hbd⟩ := hgen hUo hK hKU
    obtain ⟨C, hC, hC2⟩ := s10br_two_terms_le hKcf hKsf hM' hβ h2q
    refine ⟨Real.sqrt C + 1, min r₀ 1, by positivity, lt_min hr₀ one_pos,
      fun t x hx y hy hxy => ?_⟩
    have hj : PcwJoined (U : Set (Space p.d)) x y :=
      pcwJoined_of_isPreconnected hUo hUc.isPreconnected (hKU hx) (hKU hy)
    have heq : (fun ω => (ENNReal.ofReal (b t)⁻¹ *
        lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (Fd ω) U x y) ^ q) =
        fun ω => ENNReal.ofReal (lfppDistOn p.ξ.1 (sourceStationary p.ρ Fd t ω) U x y /
          b t) ^ q := by
      funext ω; rw [s10br_normalized_eq p.ξ.1 p.ρ Fd t ω hj (hb t)]
    rw [heq]
    set a := ‖x - y‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have ha1 : a ≤ 1 := hxy.trans (min_le_right _ _)
    have h2 : (∫⁻ ω, ENNReal.ofReal (lfppDistOn p.ξ.1 (sourceStationary p.ρ Fd t ω) U x y /
        b t) ^ (2 * q) ∂P) ≤ ENNReal.ofReal (C * a ^ (min (β / 4) (2 * q))) :=
      (hbd t x hx y hy (hxy.trans (min_le_left _ _))).trans (hC2 a ha0 ha1)
    have hZm : AEMeasurable (fun ω => ENNReal.ofReal
        (lfppDistOn p.ξ.1 (sourceStationary p.ρ Fd t ω) U x y / b t)) P :=
      (((measurable_lfppDistOn (H := fun z ω => sourceStationary p.ρ Fd t ω z)
        (fun ω => (sourceStationary p.ρ Fd t ω).continuous) (fun z => hXm t z) hUo p.ξ.1
        x y).div_const (b t)).ennreal_ofReal).aemeasurable
    have hcs := s10_split_lintegral_moment P (W := fun _ => 1) aemeasurable_const hZm
      (fun ω => by rw [one_mul]) hq
    have h1 : (∫⁻ _ω, (1 : ℝ≥0∞) ^ (2 * q) ∂P) = 1 := by simp
    rw [h1, ENNReal.one_rpow, one_mul] at hcs
    refine hcs.trans ((ENNReal.rpow_le_rpow h2 (by norm_num)).trans ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul ha0, ← Real.sqrt_eq_rpow]
    have : min (β / 4) (2 * q) * (1 / 2) = min (β / 4) (2 * q) / 2 := by ring
    rw [this]
    have hpow : 0 ≤ a ^ (min (β / 4) (2 * q) / 2) := by positivity
    nlinarith

/-- **SV-10.12 / Theorem 11.1(3) for the actual stationary field, reduced form**
(`S10StationaryEndpointMoments`, order `q = p_m/8`). The integer short bridges (7.7) are §7's
landed `bridged_conv_shortBridgeInput_s04` (§4 discharged), so besides the normalizer
comparisons of SV-10.7/10.8/10.10 (`B_n ≤ K₁ b_n` for §7's envelope at order `p_m`, the integer
ratios and the fractional bridge; PR-SV-10-B2) the only remaining input is §6's
`S06ReferenceMomentInput` (Corollary 6.3 at the reference geometry, order `p_m`). -/
theorem s10br_endpointMoments (p : Parameters) [NeZero p.d] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {Q R η pm : ℝ} (hR : 0 < R) (hη : 0 < η) (hpm : 0 < pm) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0)
    (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7 ^ p.d * p0 ≤ θ ^ ((⌈2 * (5 * R + RK + (Rρ + 1)) / R⌉₊ + 1) ^ p.d))
    (hθ : (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹)
    (hQa : Q = annularQ K p.ξ.1) (hQ : 0 < Q) (hp8 : pm < 1 / 8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < p.ξ.1 * Q - 2 * pm * p.ξ.1 ^ 2)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX p.ρ Fd n ω x) p.ξ.1 pm Q)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hBb : ∀ n : ℕ, s07Envelope P (srcX p.ρ Fd) p.ξ.1 pm Q R η p0 n ≤ K₁ * b n)
    (hint : S10StationaryIntegerRatios p b) (hfrac : S10StationaryFractionalBridge b) :
    S10StationaryEndpointMoments p P Fd b := by
  have hP := hW.isProbabilityMeasure
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have hbr := bridged_conv_shortBridgeInput_s04 p.dimension hW K hF p.ρ hHs hK hRK hRρ hρ
    p.ξ.2 hR hη hpm hp0 hp1 hθ1 hpSmall hθ hQa hQ hp8 hδ0 hδ0' hMoment
  have hd0 : 0 < p.d := by have := p.dimension; omega
  have hBpos : ∀ n, 0 < s07Envelope P (srcX p.ρ Fd) p.ξ.1 pm Q R η p0 n := fun n =>
    combinedEnvelope_pos (crossingEnvelope_pos (s07CrossingQuantile_pos hd0
      (fun m x => (ContinuousMap.measurable_eval x).comp
        (measurable_sourceStationary p.ρ hF.measurable _)) hR hp0 hp1) _) n
  refine s10br_endpointMoments_of_bridge p hW K hF (q := pm / 8) (by positivity) (by linarith)
    _ hBpos ?_ b hb hK₁ hBb hint hfrac
  have e : 2 * (4 * (pm / 8)) = pm := by ring
  rw [e]
  have hcube : HigherDimLFPP.cube p.d = obox (0 : Rd p.d) 2 := HigherDimLFPP.DGZ.cube_eq_obox p.d
  rw [hcube] at hbr
  exact hbr

end PositiveQMetric

#print axioms PositiveQMetric.s10br_mollifier_support
#print axioms PositiveQMetric.s10br_hratio
#print axioms PositiveQMetric.s10br_rpow_sum_le
#print axioms PositiveQMetric.s10br_chain_moment
#print axioms PositiveQMetric.s10br_two_terms_le
#print axioms PositiveQMetric.s10br_normalized_eq
#print axioms PositiveQMetric.s10br_endpointMoments_of_bridge
#print axioms PositiveQMetric.s10br_endpointMoments
