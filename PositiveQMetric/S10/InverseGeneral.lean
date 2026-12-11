import PositiveQMetric.S10.FractionalConcrete

/-!
# SV-10.11 for every fixed annulus (any center, any radius ratio)

Paper Theorem 11.1(2), text lines 2081–2087, with the real-cutoff part of its
proof; blueprint step SV-10.11 ("for every fixed nondegenerate buffered annulus").
Extends `s10_real_inverse_moment_conv` (shells `B_{2R} \ B_R` about `0`) to the
cubical annulus about any center `c` with radii `r_in < r_out`:
* the split at depth `θ` is pulled back about the center `c` (the law identity of
  (2.10) holds at every center);
* the `2^θ`-dilate of `[r_in, r_out]` contains the fixed thin shell
  `[2^{(j+1)/K} r_in, 2^{j/K} r_out]` for `θ ∈ [j/K, (j+1)/K]`, which is nondegenerate
  once `2^{1/K} r_in < r_out` (`s10_exists_thin_count`); Lemma 5.2 is used for these `K`
  thin shells about `0`.

Moments: `s10_real_inverse_moment_gen` (Cauchy–Schwarz against Lemma 2.5(1); no
real-cutoff tail needed). Tail: `s10_real_inverse_tail_fin` (abstract union bound over
a finite thin-shell family), instantiated for the field in `s10_real_inverse_tail_gen`
(parameter `u = log T`) and `s10_real_inverse_tail_gen_T` (the blueprint's form
`P[D_t(across A) < b_t/T] ≤ C_A exp(-c_A (log T)²/log log T)`, `T ≥ T_A ≥ e^e`). The
coarse failure uses the Gaussian tail of the bounded-depth supremum
(`E21RealDepthSupGaussianInput`, Lemma 2.4 with Lemma 2.5(1)), as in the blueprint.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ}

/-- A thin-shell count exists for every nondegenerate annulus. -/
theorem s10_exists_thin_count {ri ro : ℝ} (hri : 0 < ri) (hro : ri < ro) :
    ∃ K : ℕ, 0 < K ∧ (2 : ℝ) ^ ((1 : ℝ) / K) * ri < ro := by
  have h0 : Tendsto (fun K : ℕ => (1 : ℝ) / K) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hcont : Continuous fun x : ℝ => (2 : ℝ) ^ x :=
    continuous_const.rpow continuous_id fun _ => Or.inl (by norm_num)
  have hlim : Tendsto (fun K : ℕ => (2 : ℝ) ^ ((1 : ℝ) / K) * ri) atTop
      (𝓝 ((2 : ℝ) ^ (0 : ℝ) * ri)) :=
    ((hcont.tendsto 0).comp h0).mul_const ri
  rw [Real.rpow_zero, one_mul] at hlim
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hlim.eventually (gt_mem_nhds hro)).and
    (eventually_ge_atTop 1))
  exact ⟨K, (hK K le_rfl).2, (hK K le_rfl).1⟩

/-- The thin-shell index of a fractional part. -/
def s10ThinIndex (K : ℕ) (θ : ℝ) : ℕ := min ⌊K * θ⌋₊ (K - 1)

theorem s10ThinIndex_lt {K : ℕ} (hK : 0 < K) (θ : ℝ) : s10ThinIndex K θ < K := by
  unfold s10ThinIndex; omega

theorem s10ThinIndex_bounds {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (s10ThinIndex K θ : ℝ) / K ≤ θ ∧ θ ≤ ((s10ThinIndex K θ : ℝ) + 1) / K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hfl : (⌊K * θ⌋₊ : ℝ) ≤ K * θ := Nat.floor_le (by positivity)
  have hlt : K * θ < (⌊K * θ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold s10ThinIndex
  rcases le_total ⌊K * θ⌋₊ (K - 1) with h | h
  · rw [min_eq_left h]
    constructor
    · rw [div_le_iff₀ hKr]; linarith
    · rw [le_div_iff₀ hKr]; linarith
  · rw [min_eq_right h]
    have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hK1]
    constructor
    · rw [div_le_iff₀ hKr]
      have : ((K - 1 : ℕ) : ℝ) ≤ ⌊K * θ⌋₊ := by exact_mod_cast h
      rw [hK1] at this
      linarith
    · rw [le_div_iff₀ hKr]; nlinarith

/-- The thin shell for the index `j`. -/
def s10GenInner (ri : ℝ) (K j : ℕ) : ℝ := (2 : ℝ) ^ (((j : ℝ) + 1) / K) * ri

def s10GenOuter (ro : ℝ) (K j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℝ) / K) * ro

theorem s10Gen_lt {ri ro : ℝ} (hri : 0 < ri) {K : ℕ} (hK : 0 < K)
    (hKr : (2 : ℝ) ^ ((1 : ℝ) / K) * ri < ro) (j : ℕ) :
    s10GenInner ri K j < s10GenOuter ro K j := by
  unfold s10GenInner s10GenOuter
  have e : (2 : ℝ) ^ (((j : ℝ) + 1) / K) = (2 : ℝ) ^ ((j : ℝ) / K) * (2 : ℝ) ^ ((1 : ℝ) / K) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [e, mul_assoc]
  exact mul_lt_mul_of_pos_left hKr (by positivity)

/-- **Deterministic split bound for a general annulus.** -/
theorem s10_crossing_split_lower_gen (hd : 0 < d) {ξ : ℝ} (hξ : 0 < ξ) {c : Rd d} {ri ro : ℝ}
    (hri : 0 < ri) {K : ℕ} (hK : 0 < K) (hKr : (2 : ℝ) ^ ((1 : ℝ) / K) * ri < ro)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (X F : Space d → ℝ) (hX : Continuous X)
    (hF : Continuous F) {M : ℝ} (hM : ∀ z ∈ cbox c ro, |F z - X z| ≤ M) :
    Real.exp (-(ξ * M)) * (2 : ℝ) ^ (-θ) *
        acrossDist ξ (fun z => F (c + (2 : ℝ) ^ (-θ) • z)) 0 (s10GenOuter ro K (s10ThinIndex K θ))
          (s10GenInner ri K (s10ThinIndex K θ)) ≤
      acrossDist ξ X c ro ri := by
  set r : ℝ := (2 : ℝ) ^ (-θ) with hr
  set j := s10ThinIndex K θ with hj
  have hro : ri < ro := by
    have : 1 ≤ (2 : ℝ) ^ ((1 : ℝ) / K) := Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have hrpos : 0 < r := by positivity
  have hrinv : r⁻¹ = (2 : ℝ) ^ θ := by rw [hr, Real.rpow_neg (by norm_num), inv_inv]
  obtain ⟨hjlo, hjhi⟩ := s10ThinIndex_bounds hK hθ0 hθ1
  -- (1) the coarse comparison on the closed shell
  have h1 := acrossDist_le_exp_mul (ξ := ξ) (c := c) hF hX hro (fun z hz => hM z hz.1)
  rw [abs_of_pos hξ] at h1
  -- (2) the exact scaling about the center `c`
  have h2 := acrossDist_smul_add (ξ := ξ) (φ := F) (x₀ := c) hrpos (0 : Rd d) (ro / r) (ri / r)
  simp only [smul_zero, add_zero] at h2
  rw [show r * (ro / r) = ro by field_simp, show r * (ri / r) = ri by field_simp] at h2
  -- (3) the thin shell inside the dilated shell
  have hthin : acrossDist ξ (fun z => F (c + r • z)) 0 (s10GenOuter ro K j) (s10GenInner ri K j) ≤
      acrossDist ξ (fun z => F (c + r • z)) 0 (ro / r) (ri / r) := by
    have hRr : ri / r = (2 : ℝ) ^ θ * ri := by rw [div_eq_mul_inv, hrinv]; ring
    have h2Rr : ro / r = (2 : ℝ) ^ θ * ro := by rw [div_eq_mul_inv, hrinv]; ring
    have key := acrossDist_ge_sum_shells hd (ξ := ξ) (φ := fun z => F (c + r • z))
      (hF.comp (continuous_const.add (continuous_const_smul r)))
      (r := ri / r) (R := ro / r) (by positivity) 1 (fun _ => s10GenInner ri K j)
      (fun _ => s10GenOuter ro K j)
      (fun i _ => s10Gen_lt hri hK hKr j)
      (fun i _ => by
        rw [hRr]; unfold s10GenInner
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hjhi) hri.le)
      (fun i _ => by
        rw [h2Rr]; unfold s10GenOuter
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hjlo) (hri.le.trans hro.le))
      (fun i j hij hj => by omega)
    simpa using key
  calc Real.exp (-(ξ * M)) * r *
        acrossDist ξ (fun z => F (c + r • z)) 0 (s10GenOuter ro K j) (s10GenInner ri K j)
      ≤ Real.exp (-(ξ * M)) * r * acrossDist ξ (fun z => F (c + r • z)) 0 (ro / r) (ri / r) :=
        mul_le_mul_of_nonneg_left hthin (by positivity)
    _ = Real.exp (-(ξ * M)) * acrossDist ξ F c ro ri := by rw [h2]; ring
    _ ≤ Real.exp (-(ξ * M)) * (Real.exp (ξ * M) * acrossDist ξ X c ro ri) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = acrossDist ξ X c ro ri := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **SV-10.11, inverse moments for every fixed annulus** (stationary convolution
field; cubical annulus about any center `c` with radii `r_in < r_out`, `K₀` thin
shells with `2^{1/K₀} r_in < r_out`, which exist by `s10_exists_thin_count`). -/
theorem s10_real_inverse_moment_gen {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (hE21 : E21RealDepthSupMomentInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) (c : Rd d) {ri ro : ℝ} (hri : 0 < ri)
    {K₀ : ℕ} (hK₀ : 0 < K₀) (hKr : (2 : ℝ) ^ ((1 : ℝ) / K₀) * ri < ro)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ j < K₀, S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (s10GenOuter ro K₀ j) (s10GenInner ri K₀ j)) Cn)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {Kf K : ℝ} (hKf : 0 < Kf) (hK : 0 < K)
    (hfrac : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → b ((n : ℝ≥0) + θ) ≤ Kf * b n)
    (hbC : ∀ n : ℕ, b n ≤ K * Cn n) {q' : ℝ} (hq' : 0 < q') :
    ∃ Kq : ℝ≥0∞, Kq < ⊤ ∧ ∀ t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal (b t / acrossDist ξ (X t ω) c ro ri) ^ q' ∂P) ≤ Kq := by
  classical
  -- the thin-shell inverse moments at integer cutoffs (Lemma 5.2)
  have hthin_mom : ∀ (A₁ A₂ : ℝ), A₂ < A₁ → 0 ≤ A₂ →
      S05InverseCrossingTailInput P (fun n ω => acrossDist ξ (X n ω) 0 A₁ A₂) Cn →
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        Integrable (fun ω => (Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q')) P ∧
        (∫ ω, (Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q') ∂P) ≤ M := by
    intro A₁ A₂ hA hA2 htl
    obtain ⟨CA, hCA, cA, hcA, tA, htA, hti⟩ := htl
    exact s10_inverse_moment_of_tail (ι := ℕ) P Cn (fun n ω => acrossDist ξ (X n ω) 0 A₁ A₂)
      hCn (fun n ω => acrossDist_pos hd (X n ω).continuous hA2 hA)
      (fun n => measurable_acrossDist (fun ω => (X n ω).continuous) (hXm n) ξ 0 A₁ A₂)
      hCA hcA htA hti (by positivity)
  have hro : ri < ro := by
    have : 1 ≤ (2 : ℝ) ^ ((1 : ℝ) / K₀) := Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have hthin_all : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (j < K₀ → ∀ n : ℕ,
      Integrable (fun ω => (Cn n / acrossDist ξ (X n ω) 0 (s10GenOuter ro K₀ j)
        (s10GenInner ri K₀ j)) ^ (2 * q')) P ∧
      (∫ ω, (Cn n / acrossDist ξ (X n ω) 0 (s10GenOuter ro K₀ j)
        (s10GenInner ri K₀ j)) ^ (2 * q') ∂P) ≤ M) := by
    intro j
    by_cases hj : j < K₀
    · obtain ⟨M, hM, hm⟩ := hthin_mom _ _ (s10Gen_lt hri hK₀ hKr j)
        (by unfold s10GenInner; positivity) (htail j hj)
      exact ⟨M, hM.le, fun _ => hm⟩
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose Mj hMj0 hMj using hthin_all
  set Mtot := ∑ j ∈ Finset.range K₀, Mj j with hMtot
  have hMjle : ∀ j < K₀, Mj j ≤ Mtot := fun j hj =>
    Finset.single_le_sum (fun i _ => hMj0 i) (Finset.mem_range.mpr hj)
  -- the coarse exponential moment
  obtain ⟨C₁, hC₁, hmomH⟩ := hE21 (2 * q' * (3 * ξ)) (‖c‖ + ro + Rρ) (by positivity) (by
    have := norm_nonneg c; have := hri.trans hro; positivity)
  set T : Set (Space d) := cbox (0 : Space d) (‖c‖ + ro + Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have hTne : T.Nonempty := ⟨0, fun i => by
    simp only [PiLp.zero_apply, sub_zero, abs_zero]
    have := norm_nonneg c; have := hri.trans hro; linarith⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := hTne.to_subtype
  set Sup : ℝ≥0 → Ω → ℝ := fun t ω => ⨆ x : T, |H t ω x| with hSup
  have hSupm : ∀ t, Measurable (Sup t) := fun t => LQGMetric.DDDF.measurable_iSup_of_continuous
    (X := fun (x : T) ω => |H t ω x|)
    (fun ω => ((H t ω).continuous.comp continuous_subtype_val).abs) (fun x => (hHm t x).abs)
  have hSupbd : ∀ t ω, ∀ x ∈ T, |H t ω x| ≤ Sup t ω := by
    intro t ω x hx
    have hbdd : BddAbove (Set.range fun y : T => |H t ω y|) :=
      (isCompact_range ((H t ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨x, hx⟩
  set A := 2 * Kf * K with hA
  have hApos : 0 < A := by positivity
  set KW : ℝ≥0∞ := ENNReal.ofReal (A ^ (2 * q')) * ENNReal.ofReal (Real.exp (C₁ * 2)) with hKW
  set KF : ℝ≥0∞ := ENNReal.ofReal Mtot with hKF
  refine ⟨KW ^ (1 / (2 : ℝ)) * KF ^ (1 / (2 : ℝ)), by
    apply ENNReal.mul_lt_top <;> apply ENNReal.rpow_lt_top_of_nonneg (by norm_num) <;>
      simp [hKW, hKF, ENNReal.mul_eq_top], fun t => ?_⟩
  set n := ⌊(t : ℝ)⌋₊ with hn
  set θ : ℝ≥0 := t - (n : ℝ≥0) with hθ
  have hnt : (n : ℝ≥0) ≤ t := by
    have h : ((n : ℝ)) ≤ (t : ℝ) := Nat.floor_le t.2
    exact_mod_cast h
  have htn : t = (n : ℝ≥0) + θ := by rw [hθ, add_tsub_cancel_of_le hnt]
  have hθ1 : θ ≤ 1 := by
    have h1 : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
    have : (θ : ℝ) = (t : ℝ) - n := by rw [hθ, NNReal.coe_sub hnt]; simp
    have h2 : (θ : ℝ) ≤ 1 := by rw [this]; linarith
    exact_mod_cast h2
  set pp : CutoffPair := ⟨((θ : ℝ≥0), (n : ℝ≥0) + θ), le_add_self⟩ with hpp
  set Good : Set Ω := {ω | X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 +
    F pp ω} with hGood
  have hGood1 : ∀ᵐ ω ∂P, ω ∈ Good := (h210 pp).1
  set r : ℝ := (2 : ℝ) ^ (-(θ : ℝ)) with hr
  have hr12 : (1 / 2 : ℝ) ≤ r := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
          linarith)
  set jθ := s10ThinIndex K₀ θ with hjθ
  have hjθK : jθ < K₀ := s10ThinIndex_lt hK₀ θ
  set Thin : Ω → ℝ := fun ω => acrossDist ξ (fun z => F pp ω (c + r • z)) 0
    (s10GenOuter ro K₀ jθ) (s10GenInner ri K₀ jθ) with hThin
  have hthin_ord : s10GenInner ri K₀ jθ < s10GenOuter ro K₀ jθ ∧ 0 ≤ s10GenInner ri K₀ jθ :=
    ⟨s10Gen_lt hri hK₀ hKr jθ, by unfold s10GenInner; positivity⟩
  have hThinpos : ∀ ω, 0 < Thin ω := fun ω => acrossDist_pos hd
    ((F pp ω).continuous.comp (continuous_const.add (continuous_const_smul r)))
    hthin_ord.2 hthin_ord.1
  -- the pointwise product bound
  set W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (A * Real.exp (3 * ξ * Sup θ ω)) with hW
  set Fz : Ω → ℝ≥0∞ := fun ω => if ω ∈ Good then ENNReal.ofReal (Cn n / Thin ω) else ⊤ with hFz
  have hZ : ∀ ω, ENNReal.ofReal (b t / acrossDist ξ (X t ω) c ro ri) ≤ W ω * Fz ω := by
    intro ω
    by_cases hω : ω ∈ Good
    · simp only [hFz, if_pos hω, hW]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsplit' : X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 + F pp ω :=
        hω
      have hco : ∀ z ∈ cbox c ro, |F pp ω z - X t ω z| ≤ 3 * Sup θ ω := by
        intro z hz
        have hzT : z ∈ T := fun i => by
          have h1 := hz i
          have h2 := HigherDimLFPP.DGZ.abs_apply_le_norm c i
          simp only [PiLp.zero_apply, sub_zero]
          have h3 : |z i| ≤ |z i - c i| + |c i| := by
            have := abs_add_le (z i - c i) (c i); simpa using this
          linarith
        have hHz : |H θ ω z| ≤ Sup θ ω := hSupbd θ ω z hzT
        have hdev := mollified_ofCont_deviation_le ρ (dyadicScale ((n : ℝ≥0) + θ)) (H θ ω) z
          (b := 2 * Sup θ ω) (fun y hy => by
            have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale ((n : ℝ≥0) + θ))
              hSupport hy
            have hscale : (dyadicScale ((n : ℝ≥0) + θ)).1 ≤ 1 := by
              change (2 : ℝ) ^ (-(((n : ℝ≥0) + θ : ℝ≥0) : ℝ)) ≤ 1
              exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
                have := ((n : ℝ≥0) + θ).2; linarith)
            have hd' : ‖z - y‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
            have hyT : y ∈ T := by
              intro i
              have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y) i
              rw [PiLp.sub_apply, abs_sub_comm] at hi
              have hzi := hz i
              have hci := HigherDimLFPP.DGZ.abs_apply_le_norm c i
              simp only [PiLp.zero_apply, sub_zero]
              have h3 : |y i| ≤ |y i - z i| + |z i - c i| + |c i| := by
                calc |y i| = |(y i - z i) + (z i - c i) + c i| := by ring_nf
                  _ ≤ |(y i - z i) + (z i - c i)| + |c i| := abs_add_le _ _
                  _ ≤ |y i - z i| + |z i - c i| + |c i| := by
                      gcongr; exact abs_add_le _ _
              linarith
            have hHy : |H θ ω y| ≤ Sup θ ω := hSupbd θ ω y hyT
            calc |H θ ω y - H θ ω z| ≤ |H θ ω y| + |H θ ω z| := abs_sub _ _
              _ ≤ 2 * Sup θ ω := by linarith)
        have hX : X t ω z = coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z + F pp ω z := by
          have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit'
          rw [htn]
          simpa only [hpp, ContinuousMap.add_apply] using this
        rw [hX]
        have hc' : coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z =
            mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z := rfl
        rw [hc']
        have := abs_sub_abs_le_abs_sub
          (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z)
          (H θ ω z)
        rw [show F pp ω z - (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ))
          (HigherDimLQGMetric.ofCont (H θ ω)) z + F pp ω z) = -(mollifiedField ρ
            (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z) by ring, abs_neg]
        linarith
      have hθ0' : (0 : ℝ) ≤ (θ : ℝ) := θ.2
      have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
      have hsl := s10_crossing_split_lower_gen hd hξ (c := c) hri hK₀ hKr hθ0' hθ1' (X t ω) (F pp ω)
        (X t ω).continuous (F pp ω).continuous hco
      -- `cross ≥ e^{-3ξ Sup} (1/2) Thin`
      have hcross : Real.exp (-(ξ * (3 * Sup θ ω))) * (1 / 2) * Thin ω ≤
          acrossDist ξ (X t ω) c ro ri := by
        refine le_trans ?_ hsl
        apply mul_le_mul_of_nonneg_right _ (hThinpos ω).le
        exact mul_le_mul_of_nonneg_left hr12 (Real.exp_pos _).le
      have hcpos : 0 < acrossDist ξ (X t ω) c ro ri :=
        acrossDist_pos hd (X t ω).continuous hri.le hro
      have hbt : b t ≤ Kf * K * Cn n := by
        rw [htn]
        calc b ((n : ℝ≥0) + θ) ≤ Kf * b n := hfrac n θ hθ1
          _ ≤ Kf * (K * Cn n) := mul_le_mul_of_nonneg_left (hbC n) hKf.le
          _ = Kf * K * Cn n := by ring
      rw [div_le_iff₀ hcpos]
      have hTh := hThinpos ω
      have hE : Real.exp (3 * ξ * Sup θ ω) * Real.exp (-(ξ * (3 * Sup θ ω))) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc b t ≤ Kf * K * Cn n := hbt
        _ = A * Real.exp (3 * ξ * Sup θ ω) * (Cn n / Thin ω) *
            (Real.exp (-(ξ * (3 * Sup θ ω))) * (1 / 2) * Thin ω) := by
            have key : A * Real.exp (3 * ξ * Sup θ ω) * (Cn n / Thin ω) *
                (Real.exp (-(ξ * (3 * Sup θ ω))) * (1 / 2) * Thin ω) =
                A / 2 * Cn n * (Real.exp (3 * ξ * Sup θ ω) *
                  Real.exp (-(ξ * (3 * Sup θ ω)))) * (Thin ω / Thin ω) := by ring
            rw [key, hE, div_self hTh.ne', hA]; ring
        _ ≤ A * Real.exp (3 * ξ * Sup θ ω) * (Cn n / Thin ω) *
            acrossDist ξ (X t ω) c ro ri :=
            mul_le_mul_of_nonneg_left hcross (by have := hCn n; positivity)
    · simp only [hFz, if_neg hω, hW]
      rw [ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      exact le_top
  -- measurability
  have hWm : Measurable W :=
    (((Real.measurable_exp.comp (measurable_const.mul (hSupm θ))).const_mul A)).ennreal_ofReal
  have hThinm : Measurable Thin := measurable_acrossDist (H := fun z ω => F pp ω (c + r • z))
    (fun ω => (F pp ω).continuous.comp (continuous_const.add (continuous_const_smul r)))
    (fun z => hFm pp _) ξ 0 _ _
  have hFz_ae : Fz =ᵐ[P] fun ω => ENNReal.ofReal (Cn n / Thin ω) := by
    filter_upwards [hGood1] with ω hω
    simp only [hFz, if_pos hω]
  have hFzm : AEMeasurable Fz P :=
    ((measurable_const.div hThinm).ennreal_ofReal).aemeasurable.congr hFz_ae.symm
  have hcs := s10_split_lintegral_moment P hWm.aemeasurable hFzm hZ hq'
  -- the coarse exponential moment
  have hW2 : (∫⁻ ω, W ω ^ (2 * q') ∂P) ≤ KW := by
    have hθr : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
    have hpt : ∀ ω, W ω ^ (2 * q') = ENNReal.ofReal (A ^ (2 * q')) *
        ENNReal.ofReal (Real.exp (2 * q' * (3 * ξ) * Sup θ ω)) := by
      intro ω
      simp only [hW]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow hApos.le (Real.exp_pos _).le, ← Real.exp_mul,
        ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    simp_rw [hpt]
    have hmeasE : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * q' * (3 * ξ) * Sup θ ω)) :=
      (Real.measurable_exp.comp ((hSupm θ).const_mul _)).ennreal_ofReal
    rw [lintegral_const_mul _ hmeasE, hKW]
    gcongr
    have hint := (hmomH θ).1
    have hle := (hmomH θ).2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    refine hle.trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  -- the fine inverse moment, through the law of the fine field
  have hF2 : (∫⁻ ω, Fz ω ^ (2 * q') ∂P) ≤ KF := by
    rw [lintegral_congr_ae (hFz_ae.mono fun ω hω => by rw [hω])]
    have hpt : ∀ ω, ENNReal.ofReal (Cn n / Thin ω) ^ (2 * q') =
        ENNReal.ofReal ((Cn n / Thin ω) ^ (2 * q')) := fun ω =>
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hCn n).le (hThinpos ω).le) (by positivity)
    simp_rw [hpt]
    have hid := (h210 pp).2.2 c
    have he : pp.1.2 - pp.1.1 = (n : ℝ≥0) := by simp [hpp]
    rw [he] at hid
    set u : C(Space d, ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal ((Cn n / acrossDist ξ g 0
      (s10GenOuter ro K₀ jθ) (s10GenInner ri K₀ jθ)) ^ (2 * q')) with hu
    have hum : Measurable u :=
      ((measurable_const.div (measurable_acrossDist_continuousMap ξ 0 _ _)).pow_const _).ennreal_ofReal
    have hlaw := (hid.comp hum).lintegral_eq
    have hpull : ∀ ω, u (fieldPullback (dyadicScale pp.1.1).1 c (F pp ω)) =
        ENNReal.ofReal ((Cn n / Thin ω) ^ (2 * q')) := by
      intro ω
      have hf : (⇑(fieldPullback (dyadicScale pp.1.1).1 c (F pp ω)) : Space d → ℝ) =
          fun z => F pp ω (c + r • z) := by
        funext z
        simp only [fieldPullback, ContinuousMap.coe_mk, dyadicScale, hpp, hr]
      simp only [hu, hf, hThin]
    simp only [Function.comp_apply, hpull] at hlaw
    rw [hlaw]
    have hbound : ∀ (A₁ A₂ : ℝ) (Mi : ℝ), (∀ n : ℕ,
        Integrable (fun ω => (Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q')) P ∧
        (∫ ω, (Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q') ∂P) ≤ Mi) → Mi ≤ Mtot →
        (∫⁻ ω, ENNReal.ofReal ((Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q')) ∂P) ≤ KF := by
      intro A₁ A₂ Mi hm hMi
      rw [← ofReal_integral_eq_lintegral_ofReal (hm n).1 (ae_of_all _ fun ω => by
        apply Real.rpow_nonneg
        exact div_nonneg (hCn n).le (acrossDist_nonneg _ _ _ _ _))]
      exact ENNReal.ofReal_le_ofReal ((hm n).2.trans hMi)
    show (∫⁻ ω, u (X (n : ℝ≥0) ω) ∂P) ≤ KF
    simp only [hu]
    exact hbound _ _ (Mj jθ) (hMj jθ hjθK) (hMjle jθ hjθK)
  calc (∫⁻ ω, ENNReal.ofReal (b t / acrossDist ξ (X t ω) c ro ri) ^ q' ∂P)
      ≤ (∫⁻ ω, W ω ^ (2 * q') ∂P) ^ (1 / (2 : ℝ)) * (∫⁻ ω, Fz ω ^ (2 * q') ∂P) ^ (1 / (2 : ℝ)) :=
        hcs
    _ ≤ KW ^ (1 / (2 : ℝ)) * KF ^ (1 / (2 : ℝ)) := by
        gcongr

/-- **SV-10.11, tail, finite thin-shell families** (the form needed for general
annuli, `K` thin shells): same as `s10_real_inverse_tail` with an arbitrary finite
nonempty index of thin shells. -/
theorem s10_real_inverse_tail_fin {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℝ} (hξ : 0 < ξ)
    (cross : ℝ → Ω → ℝ) (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    (g : ℕ → ℝ → Ω → ℝ) (fine : ℕ → ℝ → Ω → ℝ)
    (hsplit : ∀ (n : ℕ) (θ : ℝ) (ω : Ω), 0 ≤ θ → θ ≤ 1 →
      Real.exp (ξ * g n θ ω) * fine n θ ω / 2 ≤ cross ((n : ℝ) + θ) ω)
    (thin : ι → ℕ → Ω → ℝ)
    (hdom : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∃ i : ι, ∀ x : ℝ,
      μ {ω | fine n θ ω < x} ≤ μ {ω | thin i n ω < x})
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ i, S05InverseCrossingTailInput μ (thin i) Cn)
    (hgauss : ∃ Cg cg : ℝ, 0 < Cg ∧ 0 < cg ∧ ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      ∀ x : ℝ, 0 ≤ x → μ.real {ω | g n θ ω < -x} ≤ Cg * Real.exp (-cg * x ^ 2))
    {K Kf : ℝ} (hK : 0 < K) (hKf : 0 < Kf)
    (hbC : ∀ n : ℕ, b n ≤ K * Cn n)
    (hfrac : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → b ((n : ℝ) + θ) ≤ Kf * b n) :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ u₀ ∧ ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      ∀ u : ℝ, u₀ ≤ u →
        μ.real {ω | cross ((n : ℝ) + θ) ω < Real.exp (-u) * b ((n : ℝ) + θ)} ≤
          C * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := by
  obtain ⟨Cg, cg, hCg, hcg, hg⟩ := hgauss
  choose CAi hCAi cAi hcAi tAi htAi hti using htail
  set L := Real.log (2 * Kf * K) with hL
  set CA := Finset.univ.sup' Finset.univ_nonempty CAi with hCAdef
  set cA := Finset.univ.inf' Finset.univ_nonempty cAi with hcAdef
  set tA := Finset.univ.sup' Finset.univ_nonempty tAi with htAdef
  have hCA : 0 < CA := lt_of_lt_of_le (hCAi (Classical.arbitrary ι))
    (Finset.le_sup' CAi (Finset.mem_univ _))
  have hcA : 0 < cA := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty cAi
    rw [hcAdef, hi]; exact hcAi i
  have hthin : ∀ (i : ι) (n : ℕ) (v : ℝ), tA ≤ v →
      μ.real {ω | thin i n ω < Real.exp (-v) * Cn n} ≤
        CA * Real.exp (-cA * v ^ 2 / Real.log (v + 2)) := by
    intro i n v hv
    have htAle : tAi i ≤ tA := Finset.le_sup' tAi (Finset.mem_univ _)
    have hlog : 0 < Real.log (v + 2) := Real.log_pos (by have := htAi i; linarith)
    have hexpo : Real.exp (-cAi i * v ^ 2 / Real.log (v + 2)) ≤
        Real.exp (-cA * v ^ 2 / Real.log (v + 2)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff_of_pos_right hlog]
      have : cA ≤ cAi i := Finset.inf'_le cAi (Finset.mem_univ _)
      nlinarith [sq_nonneg v]
    refine (hti i n v (htAle.trans hv)).trans ?_
    exact mul_le_mul (Finset.le_sup' CAi (Finset.mem_univ _)) hexpo (Real.exp_pos _).le hCA.le
  set u₀ := max (max 2 (4 * tA)) (4 * |L| + 4) with hu₀
  set c := min (cA / 16) (cg / (4 * ξ ^ 2)) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨CA + Cg, c, u₀, by positivity, hcpos, (le_max_left _ _).trans (le_max_left _ _),
    fun n θ hθ0 hθ1 u hu => ?_⟩
  have hu2 : 2 ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hutA : 4 * tA ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have huL : 4 * |L| + 4 ≤ u := (le_max_right _ _).trans hu
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = u / 2 - L := ⟨_, rfl⟩
  have hvlow : u / 4 ≤ v := by have := le_abs_self L; rw [hv]; linarith
  have hvup : v ≤ u := by have := neg_abs_le L; rw [hv]; linarith
  have hvtA : tA ≤ v := by linarith
  obtain ⟨i, hi⟩ := hdom n θ hθ0 hθ1
  -- the inclusion of bad events
  have hsub : {ω | cross ((n : ℝ) + θ) ω < Real.exp (-u) * b ((n : ℝ) + θ)} ⊆
      {ω | g n θ ω < -(u / (2 * ξ))} ∪ {ω | fine n θ ω < Real.exp (-v) * Cn n} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot hω
    obtain ⟨hgω, hfω⟩ := hnot
    have he : Real.exp (-(u / 2)) ≤ Real.exp (ξ * g n θ ω) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hgω hξ.le
      have h2 : ξ * -(u / (2 * ξ)) = -(u / 2) := by field_simp
      linarith
    have hev : Real.exp (-v) = Real.exp (-(u / 2)) * (2 * Kf * K) := by
      rw [hv, show -(u / 2 - L) = -(u / 2) + L by ring, Real.exp_add, hL,
        Real.exp_log (by positivity)]
    have hpos : 0 ≤ Real.exp (-v) * Cn n := by have := hCn n; positivity
    have h1 : Real.exp (-(u / 2)) * (Real.exp (-v) * Cn n) ≤
        Real.exp (ξ * g n θ ω) * fine n θ ω := mul_le_mul he hfω hpos (Real.exp_pos _).le
    have h2 := hsplit n θ ω hθ0 hθ1
    have h3 : Real.exp (-u) * b ((n : ℝ) + θ) ≤
        Real.exp (-(u / 2)) * (Real.exp (-v) * Cn n) / 2 := by
      rw [hev]
      have hb1 := hfrac n θ hθ0 hθ1
      have hb2 := hbC n
      have hexp2 : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp2]
      have hE : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
      have : b ((n : ℝ) + θ) ≤ Kf * K * Cn n := by nlinarith
      have : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) * b ((n : ℝ) + θ) ≤
          Real.exp (-(u / 2)) * Real.exp (-(u / 2)) * (Kf * K * Cn n) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    linarith
  have hlogu : 1 ≤ Real.log (u + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hlogpos : 0 < Real.log (u + 2) := by linarith
  -- the two tails
  have hgt : μ.real {ω | g n θ ω < -(u / (2 * ξ))} ≤
      Cg * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := by
    refine (hg n θ hθ0 hθ1 (u / (2 * ξ)) (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCg.le
    apply Real.exp_le_exp.mpr
    have hsq : (u / (2 * ξ)) ^ 2 = u ^ 2 / (4 * ξ ^ 2) := by field_simp; ring
    rw [hsq]
    have hc2 : c ≤ cg / (4 * ξ ^ 2) := min_le_right _ _
    have hA : c * u ^ 2 / Real.log (u + 2) ≤ c * u ^ 2 := by
      rw [div_le_iff₀ hlogpos]
      have h0 : 0 ≤ c * u ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlogu h0]
    have hB : c * u ^ 2 ≤ cg * (u ^ 2 / (4 * ξ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hc2 (sq_nonneg u)
      calc c * u ^ 2 ≤ cg / (4 * ξ ^ 2) * u ^ 2 := this
        _ = _ := by ring
    have e1 : -c * u ^ 2 / Real.log (u + 2) = -(c * u ^ 2 / Real.log (u + 2)) := by ring
    have e2 : -cg * (u ^ 2 / (4 * ξ ^ 2)) = -(cg * (u ^ 2 / (4 * ξ ^ 2))) := by ring
    rw [e1, e2]; linarith
  have hft : μ.real {ω | fine n θ ω < Real.exp (-v) * Cn n} ≤
      CA * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := by
    have hm : μ.real {ω | fine n θ ω < Real.exp (-v) * Cn n} ≤
        μ.real {ω | thin i n ω < Real.exp (-v) * Cn n} := by
      simp only [measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hi _)
    refine hm.trans ((hthin i n v hvtA).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hCA.le
    apply Real.exp_le_exp.mpr
    have hvpos : 0 < v := by linarith
    have hlogv : 0 < Real.log (v + 2) := Real.log_pos (by linarith)
    have hlogle : Real.log (v + 2) ≤ Real.log (u + 2) := Real.log_le_log (by linarith) (by linarith)
    have hv2 : u ^ 2 / 16 ≤ v ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hvlow 2
      have e : (u / 4) ^ 2 = u ^ 2 / 16 := by ring
      linarith
    have hc1 : c ≤ cA / 16 := min_le_left _ _
    have hX : c * u ^ 2 / Real.log (u + 2) ≤ cA * v ^ 2 / Real.log (v + 2) := by
      calc c * u ^ 2 / Real.log (u + 2) ≤ (cA / 16) * u ^ 2 / Real.log (u + 2) := by
            apply div_le_div_of_nonneg_right _ hlogpos.le
            exact mul_le_mul_of_nonneg_right hc1 (sq_nonneg u)
        _ ≤ cA * v ^ 2 / Real.log (u + 2) := by
            apply div_le_div_of_nonneg_right _ hlogpos.le
            have := mul_le_mul_of_nonneg_left hv2 hcA.le
            have e : cA / 16 * u ^ 2 = cA * (u ^ 2 / 16) := by ring
            linarith
        _ ≤ cA * v ^ 2 / Real.log (v + 2) :=
            div_le_div_of_nonneg_left (by positivity) hlogv hlogle
    have e1 : -c * u ^ 2 / Real.log (u + 2) = -(c * u ^ 2 / Real.log (u + 2)) := by ring
    have e2 : -cA * v ^ 2 / Real.log (v + 2) = -(cA * v ^ 2 / Real.log (v + 2)) := by ring
    rw [e1, e2]; linarith
  calc μ.real {ω | cross ((n : ℝ) + θ) ω < Real.exp (-u) * b ((n : ℝ) + θ)}
      ≤ μ.real ({ω | g n θ ω < -(u / (2 * ξ))} ∪ {ω | fine n θ ω < Real.exp (-v) * Cn n}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | g n θ ω < -(u / (2 * ξ))} +
        μ.real {ω | fine n θ ω < Real.exp (-v) * Cn n} := measureReal_union_le _ _
    _ ≤ Cg * Real.exp (-c * u ^ 2 / Real.log (u + 2)) +
        CA * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := add_le_add hgt hft
    _ = (CA + Cg) * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := by ring


/-- **SV-10.11, tail, for every fixed annulus, concrete** (stationary convolution
field; blueprint SV-10.11, paper Theorem 11.1, text lines 2088–2121):
`P[D_t(across A) < e^{-u} b_t] ≤ C exp(-κ u²/log(u+2))` for `u ≥ u₀`, uniformly
in real `t ≥ 0`; with `T = e^u` this is `C exp(-c (log T)²/log(log T + 2))`. -/
theorem s10_real_inverse_tail_gen {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hG : E21RealDepthSupGaussianInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) (c : Rd d) {ri ro : ℝ} (hri : 0 < ri)
    {K₀ : ℕ} (hK₀ : 0 < K₀) (hKr : (2 : ℝ) ^ ((1 : ℝ) / K₀) * ri < ro)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ j < K₀, S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (s10GenOuter ro K₀ j) (s10GenInner ri K₀ j)) Cn)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {Kf K : ℝ} (hKf : 0 < Kf) (hK : 0 < K)
    (hfrac : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → b ((n : ℝ≥0) + θ) ≤ Kf * b n)
    (hbC : ∀ n : ℕ, b n ≤ K * Cn n) :
    ∃ C κ u₀ : ℝ, 0 < C ∧ 0 < κ ∧ 2 ≤ u₀ ∧ ∀ t : ℝ≥0, ∀ u : ℝ, u₀ ≤ u →
      P.real {ω | acrossDist ξ (X t ω) c ro ri < Real.exp (-u) * b t} ≤
        C * Real.exp (-κ * u ^ 2 / Real.log (u + 2)) := by
  classical
  have hro : ri < ro := by
    have : 1 ≤ (2 : ℝ) ^ ((1 : ℝ) / K₀) := Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have : Nonempty (Fin K₀) := ⟨⟨0, hK₀⟩⟩
  set T : Set (Space d) := cbox (0 : Space d) (‖c‖ + ro + Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := ⟨⟨0, fun i => by
    simp only [PiLp.zero_apply, sub_zero, abs_zero]
    have := norm_nonneg c; have := hri.trans hro; linarith⟩⟩
  set Sup : ℝ≥0 → Ω → ℝ := fun t ω => ⨆ z : T, |H t ω z| with hSup
  have hSupbd : ∀ t ω, ∀ z ∈ T, |H t ω z| ≤ Sup t ω := by
    intro t ω z hz
    have hbdd : BddAbove (Set.range fun v : T => |H t ω v|) :=
      (isCompact_range ((H t ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨z, hz⟩
  obtain ⟨Cg, cg, hCg, hcg, hgt⟩ := hG (‖c‖ + ro + Rρ) (by
    have := norm_nonneg c; have := hri.trans hro; positivity)
  -- the cutoff pair and split for `(n, θ)`
  let pp : ℕ → ℝ → CutoffPair := fun n θ => ⟨((θ.toNNReal : ℝ≥0), (n : ℝ≥0) + θ.toNNReal),
    le_add_self⟩
  let Good : ℕ → ℝ → Set Ω := fun n θ => {ω | X (pp n θ).1.2 ω =
    coarseConvolution ρ (fun t => H t ω) (pp n θ).1.1 (pp n θ).1.2 + F (pp n θ) ω}
  let r : ℝ → ℝ := fun θ => (2 : ℝ) ^ (-θ)
  let Thin : ℕ → ℝ → Ω → ℝ := fun n θ ω => acrossDist ξ (fun z => F (pp n θ) ω (c + r θ • z)) 0
    (s10GenOuter ro K₀ (s10ThinIndex K₀ θ)) (s10GenInner ri K₀ (s10ThinIndex K₀ θ))
  let fine : ℕ → ℝ → Ω → ℝ := fun n θ ω => if ω ∈ Good n θ then Thin n θ ω else 0
  let g : ℕ → ℝ → Ω → ℝ := fun n θ ω => -(3 * Sup θ.toNNReal ω)
  have hcast : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → ((n : ℝ) + θ).toNNReal = (n : ℝ≥0) + θ.toNNReal :=
    fun n θ hθ => by rw [Real.toNNReal_add (Nat.cast_nonneg n) hθ, Real.toNNReal_natCast]
  have hfin := s10_real_inverse_tail_fin (μ := P) hξ
    (fun t ω => acrossDist ξ (X t.toNNReal ω) c ro ri) (fun t => b t.toNNReal)
    (fun t _ => hb _) g fine
    (fun n θ ω hθ0 hθ1 => by
      simp only [fine, g]
      split_ifs with hω
      · have hsplit' := hω
        have hco : ∀ z ∈ cbox c ro, |F (pp n θ) ω z - X ((n : ℝ) + θ).toNNReal ω z| ≤
            3 * Sup θ.toNNReal ω := by
          intro z hz
          rw [hcast n θ hθ0]
          have hzT : z ∈ T := fun i => by
            have h1 := hz i
            have h2 := HigherDimLFPP.DGZ.abs_apply_le_norm c i
            simp only [PiLp.zero_apply, sub_zero]
            have h3 : |z i| ≤ |z i - c i| + |c i| := by
              have := abs_add_le (z i - c i) (c i); simpa using this
            linarith
          have hHz : |H θ.toNNReal ω z| ≤ Sup θ.toNNReal ω := hSupbd _ ω z hzT
          have hdev := mollified_ofCont_deviation_le ρ (dyadicScale ((n : ℝ≥0) + θ.toNNReal))
            (H θ.toNNReal ω) z (b := 2 * Sup θ.toNNReal ω) (fun y' hy' => by
              have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ
                (dyadicScale ((n : ℝ≥0) + θ.toNNReal)) hSupport hy'
              have hscale : (dyadicScale ((n : ℝ≥0) + θ.toNNReal)).1 ≤ 1 := by
                change (2 : ℝ) ^ (-(((n : ℝ≥0) + θ.toNNReal : ℝ≥0) : ℝ)) ≤ 1
                exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
                  have := ((n : ℝ≥0) + θ.toNNReal).2; linarith)
              have hd' : ‖z - y'‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
              have hyT : y' ∈ T := by
                intro i
                have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y') i
                rw [PiLp.sub_apply, abs_sub_comm] at hi
                have hzi := hz i
                have hci := HigherDimLFPP.DGZ.abs_apply_le_norm c i
                simp only [PiLp.zero_apply, sub_zero]
                have h3 : |y' i| ≤ |y' i - z i| + |z i - c i| + |c i| := by
                  calc |y' i| = |(y' i - z i) + (z i - c i) + c i| := by ring_nf
                    _ ≤ |(y' i - z i) + (z i - c i)| + |c i| := abs_add_le _ _
                    _ ≤ |y' i - z i| + |z i - c i| + |c i| := by
                        gcongr; exact abs_add_le _ _
                linarith
              have hHy : |H θ.toNNReal ω y'| ≤ Sup θ.toNNReal ω := hSupbd _ ω y' hyT
              calc |H θ.toNNReal ω y' - H θ.toNNReal ω z|
                  ≤ |H θ.toNNReal ω y'| + |H θ.toNNReal ω z| := abs_sub _ _
                _ ≤ 2 * Sup θ.toNNReal ω := by linarith)
          have hX : X ((n : ℝ≥0) + θ.toNNReal) ω z = coarseConvolution ρ (fun t => H t ω)
              θ.toNNReal ((n : ℝ≥0) + θ.toNNReal) z + F (pp n θ) ω z := by
            have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit'
            simpa only [ContinuousMap.add_apply] using this
          rw [hX]
          have hc' : coarseConvolution ρ (fun t => H t ω) θ.toNNReal ((n : ℝ≥0) + θ.toNNReal) z =
              mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ.toNNReal))
                (HigherDimLQGMetric.ofCont (H θ.toNNReal ω)) z := rfl
          rw [hc']
          have := abs_sub_abs_le_abs_sub (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ.toNNReal))
            (HigherDimLQGMetric.ofCont (H θ.toNNReal ω)) z) (H θ.toNNReal ω z)
          rw [show F (pp n θ) ω z - (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ.toNNReal))
            (HigherDimLQGMetric.ofCont (H θ.toNNReal ω)) z + F (pp n θ) ω z) =
            -(mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ.toNNReal))
              (HigherDimLQGMetric.ofCont (H θ.toNNReal ω)) z) by ring, abs_neg]
          linarith
        have hsl := s10_crossing_split_lower_gen hd hξ (c := c) hri hK₀ hKr hθ0 hθ1
          (X ((n : ℝ) + θ).toNNReal ω) (F (pp n θ) ω) (X _ ω).continuous (F (pp n θ) ω).continuous hco
        have hr12 : (1 / 2 : ℝ) ≤ r θ := by
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
            _ ≤ r θ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hTnn : 0 ≤ Thin n θ ω := acrossDist_nonneg _ _ _ _ _
        have heq : Real.exp (ξ * -(3 * Sup θ.toNNReal ω)) = Real.exp (-(ξ * (3 * Sup θ.toNNReal ω))) := by
          ring_nf
        rw [heq]
        calc Real.exp (-(ξ * (3 * Sup θ.toNNReal ω))) * Thin n θ ω / 2
            = Real.exp (-(ξ * (3 * Sup θ.toNNReal ω))) * (1 / 2) * Thin n θ ω := by ring
          _ ≤ Real.exp (-(ξ * (3 * Sup θ.toNNReal ω))) * r θ * Thin n θ ω := by
              apply mul_le_mul_of_nonneg_right _ hTnn
              exact mul_le_mul_of_nonneg_left hr12 (Real.exp_pos _).le
          _ ≤ _ := hsl
      · simp only [mul_zero, zero_div]
        exact acrossDist_nonneg _ _ _ _ _)
    (fun (j : Fin K₀) n ω => acrossDist ξ (X n ω) 0 (s10GenOuter ro K₀ j) (s10GenInner ri K₀ j))
    (fun n θ hθ0 hθ1 => by
      refine ⟨⟨s10ThinIndex K₀ θ, s10ThinIndex_lt hK₀ θ⟩, fun x => ?_⟩
      have hNull : P {ω | ω ∉ Good n θ} = 0 := by
        have := (h210 (pp n θ)).1
        rw [ae_iff] at this
        simpa [Good] using this
      have hsub : {ω | fine n θ ω < x} ⊆ {ω | Thin n θ ω < x} ∪ {ω | ω ∉ Good n θ} := by
        intro ω hω
        by_cases hg : ω ∈ Good n θ
        · left; simpa [fine, if_pos hg] using hω
        · right; exact hg
      have hlaw : P {ω | Thin n θ ω < x} = P {ω | acrossDist ξ (X n ω) 0
          (s10GenOuter ro K₀ (s10ThinIndex K₀ θ)) (s10GenInner ri K₀ (s10ThinIndex K₀ θ)) < x} := by
        have hid := (h210 (pp n θ)).2.2 c
        have he : (pp n θ).1.2 - (pp n θ).1.1 = (n : ℝ≥0) := by simp [pp]
        rw [he] at hid
        have hset : MeasurableSet {f : C(Space d, ℝ) | acrossDist ξ f 0
            (s10GenOuter ro K₀ (s10ThinIndex K₀ θ)) (s10GenInner ri K₀ (s10ThinIndex K₀ θ)) < x} :=
          measurableSet_lt (measurable_acrossDist_continuousMap ξ 0 _ _) measurable_const
        have := hid.measure_mem_eq hset
        have hpull : ∀ ω, (⇑(fieldPullback (dyadicScale (pp n θ).1.1).1 c (F (pp n θ) ω)) :
            Space d → ℝ) = fun z => F (pp n θ) ω (c + r θ • z) := by
          intro ω; funext z
          simp only [fieldPullback, ContinuousMap.coe_mk, dyadicScale, pp, r,
            Real.coe_toNNReal _ hθ0]
        simp only [preimage, mem_ofPred_eq, hpull] at this
        exact this
      calc P {ω | fine n θ ω < x} ≤ P ({ω | Thin n θ ω < x} ∪ {ω | ω ∉ Good n θ}) :=
            measure_mono hsub
        _ ≤ P {ω | Thin n θ ω < x} + P {ω | ω ∉ Good n θ} := measure_union_le _ _
        _ = _ := by rw [hNull, add_zero, hlaw])
    Cn hCn (fun j => htail j j.2)
    ⟨Cg, cg / 9, hCg, by positivity, fun n θ hθ0 hθ1 x hx => by
      have hθ' : θ.toNNReal ≤ 1 := by
        rw [Real.toNNReal_le_iff_le_coe]; simpa using hθ1
      have hsub : {ω | g n θ ω < -x} ⊆ {ω | x / 3 < ⨆ z : cbox (0 : Space d) (‖c‖ + ro + Rρ),
          |H θ.toNNReal ω z|} := fun ω hω => by
        simp only [mem_ofPred_eq, g] at hω ⊢
        change x / 3 < Sup θ.toNNReal ω
        linarith
      refine (measureReal_mono hsub).trans ((hgt _ hθ' (x / 3) (by positivity)).trans ?_)
      apply mul_le_mul_of_nonneg_left _ hCg.le
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg x]⟩
    hK hKf (fun n => by simpa using hbC n)
    (fun n θ hθ0 hθ1 => by
      rw [hcast n θ hθ0, Real.toNNReal_natCast]
      exact hfrac n θ.toNNReal (by rw [Real.toNNReal_le_iff_le_coe]; simpa using hθ1))
  obtain ⟨C, c', u₀, hC, hc', hu₀, htl⟩ := hfin
  refine ⟨C, c', u₀, hC, hc', hu₀, fun t u hu => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(t : ℝ)⌋₊ := ⟨_, rfl⟩
  have hfl : (n : ℝ) ≤ t := by rw [hn]; exact Nat.floor_le t.2
  have hfl' : (t : ℝ) < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one (t : ℝ)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (t : ℝ) - n := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  have h := htl n θ hθ0 hθ1 u hu
  have ht : ((n : ℝ) + θ).toNNReal = t := by
    rw [hθ, show (n : ℝ) + ((t : ℝ) - n) = t by ring, Real.toNNReal_coe]
  simpa only [ht] using h

/-- Conversion of the stretched log-Gaussian tail from the parameter `u = log T` to
the blueprint's variable `T ≥ T_A ≥ e^e` (`log(u+2) ≤ 2 log u` for `u ≥ 2`). -/
theorem s10_tail_T_of_u {f : ℝ → ℝ} {C κ u₀ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (h : ∀ u : ℝ, u₀ ≤ u → f u ≤ C * Real.exp (-κ * u ^ 2 / Real.log (u + 2))) :
    ∃ TA : ℝ, Real.exp (Real.exp 1) ≤ TA ∧ ∀ T : ℝ, TA ≤ T →
      f (Real.log T) ≤ C * Real.exp (-(κ / 2) * Real.log T ^ 2 / Real.log (Real.log T)) := by
  refine ⟨max (Real.exp (Real.exp 1)) (Real.exp u₀), le_max_left _ _, fun T hT => ?_⟩
  have hT0 : 0 < T := (Real.exp_pos _).trans_le ((le_max_left _ _).trans hT)
  have hu₀ : u₀ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; exact (le_max_right _ _).trans hT
  have he : Real.exp 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; exact (le_max_left _ _).trans hT
  set u := Real.log T with hu
  have hu2 : 2 ≤ u := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  have hlogu : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact he
  have hlog2 : Real.log (u + 2) ≤ 2 * Real.log u := by
    rw [← Real.log_rpow (by linarith), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    apply Real.log_le_log (by push_cast; linarith)
    push_cast
    nlinarith
  have hlpos : 0 < Real.log (u + 2) := Real.log_pos (by linarith)
  refine (h u hu₀).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have hq : 0 ≤ κ * u ^ 2 := by positivity
  rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
  calc κ / 2 * u ^ 2 / Real.log u = κ * u ^ 2 / (2 * Real.log u) := by
        field_simp
    _ ≤ κ * u ^ 2 / Real.log (u + 2) := div_le_div_of_nonneg_left hq hlpos hlog2

/-- **SV-10.11, tail, in the blueprint's form** (stationary convolution field, every
fixed annulus `{r_i ≤ |x - c|_∞ ≤ r_o}`): there are `c_A, C_A > 0` and `T_A ≥ e^e`
with `P[D_t(across A) < b_t/T] ≤ C_A exp(-c_A (log T)²/log log T)` for all real
`t ≥ 0` and `T ≥ T_A`. -/
theorem s10_real_inverse_tail_gen_T {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hG : E21RealDepthSupGaussianInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) (c : Rd d) {ri ro : ℝ} (hri : 0 < ri)
    {K₀ : ℕ} (hK₀ : 0 < K₀) (hKr : (2 : ℝ) ^ ((1 : ℝ) / K₀) * ri < ro)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ j < K₀, S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (s10GenOuter ro K₀ j) (s10GenInner ri K₀ j)) Cn)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {Kf K : ℝ} (hKf : 0 < Kf) (hK : 0 < K)
    (hfrac : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → b ((n : ℝ≥0) + θ) ≤ Kf * b n)
    (hbC : ∀ n : ℕ, b n ≤ K * Cn n) :
    ∃ CA cA TA : ℝ, 0 < CA ∧ 0 < cA ∧ Real.exp (Real.exp 1) ≤ TA ∧ ∀ t : ℝ≥0, ∀ T : ℝ, TA ≤ T →
      P.real {ω | acrossDist ξ (X t ω) c ro ri < b t / T} ≤
        CA * Real.exp (-cA * Real.log T ^ 2 / Real.log (Real.log T)) := by
  obtain ⟨C, κ, u₀, hC, hκ, -, htl⟩ := s10_real_inverse_tail_gen hd h210 hRρ hSupport hG hξ c hri
    hK₀ hKr Cn hCn htail b hb hKf hK hfrac hbC
  obtain ⟨TA, hTA, hT⟩ := s10_tail_T_of_u (f := fun u => ⨆ t : ℝ≥0,
    P.real {ω | acrossDist ξ (X t ω) c ro ri < Real.exp (-u) * b t}) hC hκ (fun u hu =>
      ciSup_le fun t => htl t u hu)
  refine ⟨C, κ / 2, TA, hC, by positivity, hTA, fun t T hTT => ?_⟩
  have hT0 : 0 < T := (Real.exp_pos _).trans_le (hTA.trans hTT)
  have hbdd : BddAbove (Set.range fun t : ℝ≥0 =>
      P.real {ω | acrossDist ξ (X t ω) c ro ri < Real.exp (-Real.log T) * b t}) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact measureReal_le_one⟩
  have h1 := (le_ciSup hbdd t).trans (hT T hTT)
  have hrw : Real.exp (-Real.log T) * b t = b t / T := by
    rw [Real.exp_neg, Real.exp_log hT0]; ring
  rw [hrw] at h1
  simpa only [neg_div, neg_mul] using h1

end PositiveQMetric

#print axioms PositiveQMetric.s10_exists_thin_count
#print axioms PositiveQMetric.s10ThinIndex_bounds
#print axioms PositiveQMetric.s10_crossing_split_lower_gen
#print axioms PositiveQMetric.s10_real_inverse_moment_gen
#print axioms PositiveQMetric.s10_real_inverse_tail_fin
#print axioms PositiveQMetric.s10_real_inverse_tail_gen
#print axioms PositiveQMetric.s10_tail_T_of_u
#print axioms PositiveQMetric.s10_real_inverse_tail_gen_T
