import LBMHigherDim.Sphere.TheoremA
import BouRabeeGwynne.BrownianContinuousLaw
import BouRabeeGwynne.Upstream.BrownianMotion.Continuity.KolmogorovChentsov
import Mathlib

/-!
# Hölder continuity of two-sided Brownian motion (blueprint L4, Theorem A, Step 2)

Kolmogorov–Chentsov (BouRabeeGwynne's upstream `exists_modification_holder''`) with the moments
`E|B_s − B_t|^{2m} = M_{2m} |s − t|^m` on `[0, n + 1)`, for every `m ≥ 2` and `n`, gives a modification that is
`β`-Hölder for every `β < (m − 1)/(2m)`; a continuous process agrees with it on a dense set, hence everywhere. So a.s. the
canonical path of `realWienerLaw` is `β`-Hölder on every `[0, n + 1)` for every `β < 1/2` (`ae_holderOnWith_realWienerLaw`),
and the two-sided path is `δ`-Hölder on every `[−T, T]` (**`bmHolderProp`**, the proposition `BMHolderProp`).
Then **`theoremA'`** is Theorem A with no input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped NNReal ENNReal

namespace LBMHigherDim

/-- Moments of the centred Gaussian: `∫ |x|^p dN(0, v) = v^{p/2} ∫ |z|^p dN(0, 1)`. -/
theorem lintegral_enorm_rpow_gaussianReal {p : ℝ} (hp : 0 ≤ p) (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ^ p ∂(gaussianReal 0 v) = (v : ℝ≥0∞) ^ (p / 2) * ∫⁻ z, ‖z‖ₑ ^ p ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun z => (NNReal.sqrt v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [← hmap, lintegral_map (by fun_prop) (by fun_prop)]
  have e : ∀ z : ℝ, ‖(NNReal.sqrt v : ℝ) * z‖ₑ ^ p = (v : ℝ≥0∞) ^ (p / 2) * ‖z‖ₑ ^ p := fun z => by
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp]
    congr 1
    rw [show ‖(NNReal.sqrt v : ℝ)‖ₑ = ((NNReal.sqrt v : ℝ≥0) : ℝ≥0∞) by
      rw [Real.enorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]]
    rw [NNReal.sqrt_eq_rpow, ENNReal.coe_rpow_of_nonneg _ (by norm_num), ← ENNReal.rpow_mul]
    ring_nf
  simp_rw [e]
  rw [lintegral_const_mul _ (by fun_prop)]

theorem lintegral_enorm_rpow_gaussianReal_lt_top {p : ℝ} (hp : 0 < p) :
    ∫⁻ z, ‖z‖ₑ ^ p ∂(gaussianReal 0 1) < ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) p.toNNReal).eLpNorm_lt_top
  have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simpa using hp) (by simp) h
  simpa [Real.toNNReal_of_nonneg hp.le, ENNReal.coe_toReal, hp.le] using this

section KC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The Kolmogorov condition for a pre-Brownian process with `p = 2m`, `q = m`. -/
theorem isKolmogorovProcess_of_preBrownian (hX : IsPreBrownianReal X P) (hXm : ∀ t, Measurable (X t)) (m : ℕ)
    (hm : 1 ≤ m) :
    IsKolmogorovProcess X P (2 * m) m (∫⁻ z, ‖z‖ₑ ^ (2 * (m : ℝ)) ∂(gaussianReal 0 1)).toNNReal where
  measurablePair s t := by
    rw [← BorelSpace.measurable_eq]
    exact (hXm s).prodMk (hXm t)
  kolmogorovCondition s t := by
    have hB := hX.hasLaw_sub s t
    have hfin := lintegral_enorm_rpow_gaussianReal_lt_top (p := 2 * (m : ℝ)) (by positivity)
    have h1 : ∫⁻ ω, edist (X s ω) (X t ω) ^ (2 * (m : ℝ)) ∂P =
        ∫⁻ x, ‖x‖ₑ ^ (2 * (m : ℝ)) ∂(gaussianReal 0 (nndist s.1 t.1)) := by
      rw [← hB.map_eq, lintegral_map (by fun_prop) ((hXm s).sub (hXm t))]
      exact lintegral_congr fun ω => by rw [edist_eq_enorm_sub]; rfl
    rw [h1, lintegral_enorm_rpow_gaussianReal (by positivity), ENNReal.coe_toNNReal hfin.ne, mul_comm,
      show 2 * (m : ℝ) / 2 = m by ring, edist_nndist]
    rfl
  p_pos := by positivity
  q_pos := by positivity

/-- **Kolmogorov–Chentsov**: a continuous pre-Brownian process is a.s. `β`-Hölder on `[0, n+1)` for `β < (m−1)/(2m)`. -/
theorem ae_holderOnWith_of_preBrownian (hX : IsPreBrownianReal X P) (hXm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t => X t ω) (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ β : ℝ≥0, 0 < β → (β : ℝ) < ((m : ℝ) - 1) / (2 * m) →
      ∃ C, HolderOnWith C β (fun t => X t ω) (Ico (0 : ℝ≥0) (n + 1)) := by
  have hcov := isCoverWithBoundedCoveringNumber_Ico_nnreal
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨Y, -, hYeq, hYhol, -⟩ := exists_modification_holder'' (hcov.hasBoundedCoveringNumber n) (hcov.isOpen n)
    (isKolmogorovProcess_of_preBrownian hX hXm m (by omega)) (hcov.c_ne_top n) one_pos (by simpa using hm1)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ Ico (0 : ℝ≥0) (n + 1) ∩ D, Y t ω = X t ω := by
    rw [ae_ball_iff (hDc.mono inter_subset_right)]
    exact fun t ht => hYeq t ht.1
  filter_upwards [hae] with ω hω β hβ hβq
  obtain ⟨C, hC⟩ := hYhol β hβ (by simpa using hβq) ω
  have heq : EqOn (fun t => Y t ω) (fun t => X t ω) (Ico (0 : ℝ≥0) (n + 1)) :=
    Set.EqOn.of_subset_closure hω (hC.continuousOn hβ) (hc ω).continuousOn inter_subset_left
      (hDd.open_subset_closure_inter (hcov.isOpen n))
  refine ⟨C, fun x hx y hy => ?_⟩
  rw [← heq hx, ← heq hy]
  exact hC x hx y hy

/-- A continuous pre-Brownian process is a.s. locally `δ`-Hölder for every `δ < 1/2`. -/
theorem ae_holder_of_preBrownian (hX : IsPreBrownianReal X P) (hXm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t => X t ω) :
    ∀ᵐ ω ∂P, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s t : ℝ≥0, (s : ℝ) ≤ T → (t : ℝ) ≤ T → |X s ω - X t ω| ≤ C * |(s : ℝ) - t| ^ δ := by
  have h := ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun n : ℕ =>
    ae_holderOnWith_of_preBrownian hX hXm hc (m + 2) (by omega) n
  filter_upwards [h] with ω hω δ hδ T
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / (1 - 2 * δ))
  have hδm : δ < (((m + 2 : ℕ) : ℝ) - 1) / (2 * ((m + 2 : ℕ) : ℝ)) := by
    have h12 : 0 < 1 - 2 * δ := by linarith [hδ.2]
    rw [lt_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ h12] at hm
    push_cast
    nlinarith [hδ.1]
  obtain ⟨n, hn⟩ := exists_nat_gt T
  obtain ⟨C, hC⟩ := hω m n ⟨δ, hδ.1.le⟩ (by exact_mod_cast hδ.1) hδm
  refine ⟨C, C.2, fun s t hs ht => ?_⟩
  have hsU : s ∈ Ico (0 : ℝ≥0) (n + 1) := ⟨zero_le, by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith⟩
  have htU : t ∈ Ico (0 : ℝ≥0) (n + 1) := ⟨zero_le, by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith⟩
  have := hC.dist_le hsU htU
  rw [Real.dist_eq, NNReal.dist_eq] at this
  exact this

end KC

/-- **Two-sided Brownian motion is a.s. locally `δ`-Hölder for every `δ ∈ (0, 1/2)`.** -/
theorem IsBMPath.ae_holder' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → C(ℝ, ℝ)}
    (hW : GMCTilings.IsBMPath W P) :
    ∀ᵐ ω ∂P, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ,
      ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |W ω s - W ω t| ≤ C * |s - t| ^ δ := by
  have := hW.isProbabilityMeasure
  have hp := ae_holder_of_preBrownian (GMCTilings.isPreBrownianReal_incrProc hW 0 (σ := 1) (by simp))
    (GMCTilings.measurable_incrProc hW 0 1) (GMCTilings.continuous_incrProc 0 1)
  have hn := ae_holder_of_preBrownian (GMCTilings.isPreBrownianReal_incrProc hW 0 (σ := -1) (by simp))
    (GMCTilings.measurable_incrProc hW 0 (-1)) (GMCTilings.continuous_incrProc 0 (-1))
  filter_upwards [hp, hn] with ω hωp hωn δ hδ T
  obtain ⟨C₁, hC₁0, hC₁⟩ := hωp δ hδ T
  obtain ⟨C₂, hC₂0, hC₂⟩ := hωn δ hδ T
  refine ⟨C₁ + C₂, fun s hs t ht => ?_⟩
  have hdec : ∀ r : ℝ, W ω r - W ω 0 = GMCTilings.incrProc W 0 1 r.toNNReal ω +
      GMCTilings.incrProc W 0 (-1) (-r).toNNReal ω := fun r => by
    simp only [GMCTilings.incrProc, zero_add, one_mul, neg_one_mul]
    rcases le_total 0 r with hr | hr
    · rw [Real.coe_toNNReal _ hr, Real.toNNReal_of_nonpos (by linarith)]; simp
    · rw [Real.toNNReal_of_nonpos hr, Real.coe_toNNReal (-r) (by linarith)]; simp
  have h1 := hC₁ s.toNNReal t.toNNReal (by simp; constructor <;> linarith [hs.2, hs.1, ht.1]) (by
    simp; constructor <;> linarith [ht.2, hs.1, ht.1])
  have h2 := hC₂ (-s).toNNReal (-t).toNNReal (by simp; constructor <;> linarith [hs.1, hs.2, ht.2]) (by
    simp; constructor <;> linarith [ht.1, hs.2, ht.2])
  have hl1 : |((s.toNNReal : ℝ) - t.toNNReal)| ≤ |s - t| := by
    simp only [Real.coe_toNNReal']; exact abs_max_sub_max_le_abs s t 0
  have hl2 : |(((-s).toNNReal : ℝ) - (-t).toNNReal)| ≤ |s - t| := by
    simp only [Real.coe_toNNReal']
    exact (abs_max_sub_max_le_abs (-s) (-t) 0).trans (by rw [show -s - -t = -(s - t) by ring, abs_neg])
  have hp1 := Real.rpow_le_rpow (abs_nonneg _) hl1 hδ.1.le
  have hp2 := Real.rpow_le_rpow (abs_nonneg _) hl2 hδ.1.le
  calc |W ω s - W ω t| = |(W ω s - W ω 0) - (W ω t - W ω 0)| := by ring_nf
    _ = |(GMCTilings.incrProc W 0 1 s.toNNReal ω - GMCTilings.incrProc W 0 1 t.toNNReal ω) +
          (GMCTilings.incrProc W 0 (-1) (-s).toNNReal ω - GMCTilings.incrProc W 0 (-1) (-t).toNNReal ω)| := by
        rw [hdec s, hdec t]; ring_nf
    _ ≤ C₁ * |s - t| ^ δ + C₂ * |s - t| ^ δ := by
        refine (abs_add_le _ _).trans (add_le_add (h1.trans ?_) (h2.trans ?_))
        · exact mul_le_mul_of_nonneg_left hp1 hC₁0
        · exact mul_le_mul_of_nonneg_left hp2 hC₂0
    _ = _ := by ring

/-- **`BMHolderProp`** holds. -/
theorem bmHolderProp : BMHolderProp := by
  exact IsBMPath.ae_holder' GMCTilings.isBMPath_id

section TheoremA

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Theorem A** (LBM-A (A1)–(A5); prototype `theoremA`, `Prototype/TierC.lean`, statement verbatim), with no input. -/
theorem theoremA' (hd : Even d) (hd4 : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    -- (A1) `S ∈ C^𝔠`, `S^{(𝔠)}` locally `δ`-Hölder for every `δ < 1/2`
    (∀ᵐ ω ∂P, ContDiff ℝ (cD d) (sphPath (h ω) x) ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ,
      ∀ s ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T,
        |iteratedDeriv (cD d) (sphPath (h ω) x) s - iteratedDeriv (cD d) (sphPath (h ω) x) t| ≤ C * |s - t| ^ δ) ∧
    -- (A2) the moving-average law (2.4), with the a.e.-measurability of the left map (SV#03)
    AEMeasurable (fun ω => sphPath (h ω) x) P ∧
    P.map (fun ω => sphPath (h ω) x) = Copy.twoSidedWienerLaw.map (Copy.maPath d) ∧
    -- (A3)
    IsGaussianProcess (fun (p : ℝ × Fin (cD d)) ω => derivVec d (sphPath (h ω) x) p.1 p.2) P ∧
    (∀ t i, ∫ ω, derivVec d (sphPath (h ω) x) t i ∂P = 0) ∧
    (∀ r : ℝ, P.map (fun ω t => derivVec d (sphPath (h ω) x) (t + r)) = P.map (fun ω t => derivVec d (sphPath (h ω) x) t)) ∧
    (∀ t u : ℝ, 0 ≤ u → ∀ i j, cov[fun ω => derivVec d (sphPath (h ω) x) (t + u) i,
      fun ω => derivVec d (sphPath (h ω) x) t j; P] = (NormedSpace.exp (u • matA d) * sigmaInf d) i j) ∧
    (∀ t r : ℝ, 0 ≤ r →
      IndepFun (fun ω => derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t))
        (fun ω (u : Set.Iic t) => derivVec d (sphPath (h ω) x) u) P ∧
      ∀ i j, cov[fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t)) i,
        fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t)) j; P] = sigmaR d r i j) ∧
    (∀ t r : ℝ, 0 ≤ r →
      IndepFun (fun ω => derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t))
        (fun ω (p : Set.Iic t × Set.Iic t) =>
          drivingPath d (sphPath (h ω) x) p.1 - drivingPath d (sphPath (h ω) x) p.2) P ∧
      ∀ i j, cov[fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t)) i,
        fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t)) j; P] = sigmaR d r i j) ∧
    -- (A4)
    (∃ W : Ω → C(ℝ, ℝ), Copy.IsBMPath W P ∧ ∀ᵐ ω ∂P, W ω = drivingPath d (sphPath (h ω) x)) ∧
    (∀ᵐ ω ∂P, SolvesLangevin d (derivVec d (sphPath (h ω) x)) (drivingPath d (sphPath (h ω) x)) ∧
      sphPath (h ω) x = Copy.maPath d (drivingPath d (sphPath (h ω) x)) ∧
      ∀ t, derivVec d (sphPath (h ω) x) t = xiFlat d (drivingPath d (sphPath (h ω) x)) t) ∧
    -- (A5)
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W : Ω' → C(ℝ, ℝ))
      (Y : Ω' → C(ℝ, Fin (cD d) → ℝ)), Copy.IsBMPath W P' → Measurable Y →
      (∀ᵐ ω ∂P', SolvesLangevin d (Y ω) (W ω)) →
      IsTightMeasureSet {μ | ∃ s ≤ (0 : ℝ), μ = P'.map fun ω => Y ω s} →
      (∀ᵐ ω ∂P', ∀ t, Y ω t = xiFlat d (W ω) t) ∧
      P'.map (fun ω t => Y ω t) = P.map (fun ω t => derivVec d (sphPath (h ω) x) t)) :=
  theoremA_of_holder bmHolderProp hd hd4 hh x

end TheoremA

end LBMHigherDim
