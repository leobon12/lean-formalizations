import MinkowskiContent.Positivity.Constant
import CriticalCase.MK.Cube.Interfaces

/-! # POS0 (δ = 0): (12.1)–(12.2) for `ψ₀` from the fractional moments, and `c_{ψ₀} > 0`

MK §13.3, l. 2048–2150 (`s13.3-psi0-admissible`, `s13.3-c-rho-positive#c-psi0-positive`). At criticality the
subcritical route through the full-cube moment (`χ(Q/ξ) > d`, i.e. `√(2d) < Q`) is not available; the profile estimate
(12.2) for `ψ₀` uses the **fractional** moments (7.6) at exponent `1/2` instead (MK l. 2108–2110), i.e. the interface
`FracHalfAt` (TT-2's adapter):

* `exists_lintegral_tcount_sqrt_le_of_frac` (`s13.3-psi0-admissible#fractional-moments`): for the `1 + m^d` cubes of the
  unit characteristic, `E[N_ε(C_i; D_X^{3C_i})^{1/2}] ≤ 1 + C ε^{-p}` (from `N ≤ 1 + V`,
  `(1 + V)^{1/2} ≤ 1 + V^{1/2}` and `FracHalfAt` at sides `1` and `1/m`);
* `profChar_psi0_crit` (`s13.3-psi0-admissible`, with `#profile-estimate` and `#lambda-continuous`): `ψ₀` satisfies
  `ProfChar` for every `r ≥ 1/2` with `κ = 1/2`; a copy of `MinkowskiContent.Positivity.profChar_psi0` in which the
  B-FRAC bound comes from the previous lemma;
* `exists_cPhi_psi0_pos_crit` (`s13.3-c-rho-positive#c-psi0-positive`): `c_{ψ₀} > 0` for some cut-off `K ≥ 0`; a copy
  of `MinkowskiContent.Positivity.exists_cPhi_psi0_pos` (the positivity part `exists_lintegral_lamE_pos`,
  `lintegral_lamE_winLaw_pos`, `lintegral_lamE_profLaw_pos`, `cPhi_pos_of_lintegral` is δ-free and reused).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric MinkowskiContent.Positivity
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (PBall extendP extendP_apply ProfChar cPhi profLaw)
open MinkowskiContent.Cube (UIdx ucorner uside profR profR_pos MarkSp IsGoodField tcount)
open MinkowskiContent.Field (fieldXLaw fieldX)

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

local notation "stdP" => LQGDimension.ExistAsm.stdP
local notation "stdWN" => ConformalDimension.Field.stdWN

/-- **B-FRAC for the unit characteristic at δ = 0** (`s13.3-psi0-admissible#fractional-moments`): from the fractional
moments (7.6) at exponent `1/2` (`FracHalfAt`), `E[N_ε(C_i; D_X^{3C_i})^{1/2}] ≤ 1 + C ε^{-p}` for the cubes `C_i` of
the unit characteristic (sides `1` and `1/m`). -/
theorem exists_lintegral_tcount_sqrt_le_of_frac (hFrac : FracHalfAt stdP (stdWN d) D) {m : ℕ} (hm : 0 < m) :
    ∃ p C : ℝ, 0 < p ∧ 0 ≤ C ∧ ∀ (i : UIdx d m) (ε : ℝ), 0 < ε →
      ∫⁻ ω, (tcount (D (fieldX stdP (stdWN d) ω)) (ucorner m i) (uside m i) ε : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂stdP ≤
        1 + ENNReal.ofReal (C * ε ^ (-p)) := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have := hW.isProbabilityMeasure
  obtain ⟨p, hp, hF⟩ := hFrac
  have hC : ∀ i : UIdx d m, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, Scale.cubeExcess (D (fieldX stdP (stdWN d) ω)) ε (ucorner m i) (uside m i) ^ (1 / 2 : ℝ) ∂stdP ≤
        ENNReal.ofReal (C * ε ^ (-p)) := fun i =>
    hF (ucorner m i) (uside m i) (Cube.uside_pos hm i) (uside_le_one hm i)
  choose C hC0 hCb using hC
  refine ⟨p, ∑ i, C i, hp, Finset.sum_nonneg fun i _ => hC0 i, fun i ε hε => ?_⟩
  calc ∫⁻ ω, (tcount (D (fieldX stdP (stdWN d) ω)) (ucorner m i) (uside m i) ε : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂stdP
      ≤ ∫⁻ ω, (1 + Scale.cubeExcess (D (fieldX stdP (stdWN d) ω)) ε (ucorner m i) (uside m i) ^ (1 / 2 : ℝ))
          ∂stdP := by
        refine lintegral_mono fun ω => ?_
        calc (tcount (D (fieldX stdP (stdWN d) ω)) (ucorner m i) (uside m i) ε : ℝ≥0∞) ^ (1 / 2 : ℝ)
            ≤ (1 + Scale.cubeExcess (D (fieldX stdP (stdWN d) ω)) ε (ucorner m i) (uside m i)) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow (Scale.cubeCount_le_one_add_cubeExcess _ _ _ _) (by norm_num)
          _ ≤ 1 ^ (1 / 2 : ℝ) + Scale.cubeExcess (D (fieldX stdP (stdWN d) ω)) ε (ucorner m i) (uside m i) ^
                (1 / 2 : ℝ) := ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
          _ = _ := by rw [ENNReal.one_rpow]
    _ = 1 + ∫⁻ ω, Scale.cubeExcess (D (fieldX stdP (stdWN d) ω)) ε (ucorner m i) (uside m i) ^ (1 / 2 : ℝ)
          ∂stdP := by
        rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + ENNReal.ofReal (C i * ε ^ (-p)) := by gcongr; exact hCb i ε hε
    _ ≤ 1 + ENNReal.ofReal ((∑ i, C i) * ε ^ (-p)) := by
        gcongr
        exact Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)

theorem profChar_psi0_crit {Q : ℝ} (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hFrac : FracHalfAt stdP (stdWN d) D)
    {m : ℕ} (hm : 0 < m) {γ η K : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 / 2 ≤ r → ProfChar (markLawF D ξ m) (psi0 m K) γ η (1 / 2) C r := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  obtain ⟨p, CB, hp, hCB, hB⟩ := exists_lintegral_tcount_sqrt_le_of_frac hFrac hm
  set N : ℝ := (Fintype.card (UIdx d m) : ℝ)
  set E : ℝ := Real.exp ((γ + η) * K)
  set A : ℝ := CB * Real.exp (p * ξ * (K + 1))
  have hE : 0 < E := Real.exp_pos _
  have hA : 0 ≤ A := by positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set C : ℝ := max (E * (Real.sqrt 2 * N * (1 + A))) (max E (p * ξ))
  have hCE : E ≤ C := le_trans (le_max_left E (p * ξ)) (le_max_right _ _)
  have hC0 : 0 ≤ C := hE.le.trans hCE
  have hCb : p * ξ ≤ C := le_trans (le_max_right E (p * ξ)) (le_max_right _ _)
  have hCA : E * (Real.sqrt 2 * N * (1 + A)) ≤ C := le_max_left _ _
  refine ⟨C, hC0, fun r hr => ⟨measurable_psi0 m K, fun u g => ?_, fun u g g' => ?_⟩⟩
  · -- (12.1)
    have hr0 : 0 < r := by linarith
    by_cases hu : u ∈ Icc (-K) K
    · calc ∫⁻ z, ENNReal.ofReal (|psi0 m K u g z| ^ r) ∂(markLawF D ξ m) ≤ ∫⁻ _z, 1 ∂(markLawF D ξ m) := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one (abs_nonneg _) ?_ hr0.le)
            rw [abs_of_nonneg (psi0_nonneg m K u g z)]
            exact psi0_le_one m K u g z
        _ = 1 := by simp
        _ ≤ ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := one_le_exp_mul_of_mem hγ hη hu
            have h2 : 1 ≤ Real.exp (C * ‖g‖) := Real.one_le_exp_iff.2 (by positivity)
            calc (1 : ℝ) ≤ E * Real.exp (-(γ * u) - η * |u|) := h1
              _ ≤ C * Real.exp (-(γ * u) - η * |u|) := mul_le_mul_of_nonneg_right hCE (Real.exp_pos _).le
              _ ≤ C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le h2) hC0
    · calc ∫⁻ z, ENNReal.ofReal (|psi0 m K u g z| ^ r) ∂(markLawF D ξ m) = ∫⁻ _z, 0 ∂(markLawF D ξ m) := by
            refine lintegral_congr fun z => ?_
            rw [psi0_eq_zero_of_notMem m hu, abs_zero, Real.zero_rpow hr0.ne', ENNReal.ofReal_zero]
        _ = 0 := lintegral_zero
        _ ≤ _ := zero_le
  · -- (12.2)
    have hr0 : 0 < r := by linarith
    set θ := ‖g - g'‖ with hθdef
    have hθ0 : 0 ≤ θ := norm_nonneg _
    have hθ' : ‖g' - g‖ = θ := norm_sub_rev g' g
    by_cases hu : u ∈ Icc (-K) K
    swap
    · calc ∫⁻ z, ENNReal.ofReal (|psi0 m K u g z - psi0 m K u g' z| ^ r) ∂(markLawF D ξ m) =
            ∫⁻ _z, 0 ∂(markLawF D ξ m) := by
            refine lintegral_congr fun z => ?_
            rw [psi0_eq_zero_of_notMem m hu, psi0_eq_zero_of_notMem m hu, sub_self, abs_zero,
              Real.zero_rpow hr0.ne', ENNReal.ofReal_zero]
        _ = 0 := lintegral_zero
        _ ≤ _ := zero_le
    have h1 := one_le_exp_mul_of_mem hγ hη hu
    have hG : 1 ≤ Real.exp (C * (‖g‖ + ‖g'‖)) := Real.one_le_exp_iff.2 (by positivity)
    have hexp : 0 < Real.exp (-(γ * u) - η * |u|) := Real.exp_pos _
    by_cases hθ1 : 1 ≤ θ
    · calc ∫⁻ z, ENNReal.ofReal (|psi0 m K u g z - psi0 m K u g' z| ^ r) ∂(markLawF D ξ m) ≤
            ∫⁻ _z, 1 ∂(markLawF D ξ m) := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one (abs_nonneg _) ?_ hr0.le)
            rw [abs_le]
            constructor <;> linarith [psi0_nonneg m K u g z, psi0_le_one m K u g z, psi0_nonneg m K u g' z,
              psi0_le_one m K u g' z]
        _ = 1 := by simp
        _ ≤ _ := by
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have hθr : 1 ≤ θ ^ (1 / 2 : ℝ) := Real.one_le_rpow hθ1 (by norm_num)
            calc (1 : ℝ) ≤ E * Real.exp (-(γ * u) - η * |u|) := h1
              _ ≤ C * Real.exp (-(γ * u) - η * |u|) := mul_le_mul_of_nonneg_right hCE hexp.le
              _ ≤ C * θ ^ (1 / 2 : ℝ) * Real.exp (C * (‖g‖ + ‖g'‖)) * Real.exp (-(γ * u) - η * |u|) := by
                  refine mul_le_mul_of_nonneg_right ?_ hexp.le
                  calc C = C * 1 * 1 := by ring
                    _ ≤ C * θ ^ (1 / 2 : ℝ) * Real.exp (C * (‖g‖ + ‖g'‖)) := by gcongr
    push Not at hθ1
    set ε₁ : ℝ := Real.exp (-(ξ * (K + 1 + ‖g‖)))
    have hε₁ : 0 < ε₁ := Real.exp_pos _
    set T : UIdx d m → DistRd d → ℝ≥0∞ := fun i k => (tcount (D k) (ucorner m i) (uside m i) ε₁ : ℝ≥0∞)
    have hmeasF : Measurable fun z : MarkSp d m => ENNReal.ofReal (|psi0 m K u g z - psi0 m K u g' z| ^ r) := by
      have h1 := (measurable_psi0 (d := d) m K).comp (f := fun z : MarkSp d m => (u, g, z))
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have h2 := (measurable_psi0 (d := d) m K).comp (f := fun z : MarkSp d m => (u, g', z))
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact ENNReal.measurable_ofReal.comp (((h1.sub h2).abs).pow_const r)
    rw [lintegral_markLawF hD.measurable ξ m hmeasF]
    -- the pointwise bound on good fields
    have hpt : ∀ k : DistRd d, IsGoodField ξ D k →
        ENNReal.ofReal (|psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ^ r) ≤
          ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) * ∑ i : UIdx d m, T i k ^ (1 / 2 : ℝ) := by
      intro k hk
      set Df : C(PBall d (profR d), ℝ) → ContMetric d := fun g => D (addFun k (extendP profR_pos g))
      have hW' : ∀ (g : C(PBall d (profR d), ℝ)) x y, ENNReal.ofReal ((Df g).1 (x, y)) =
          weylScale ξ (extendP profR_pos g) (D k) x y := fun g x y => (hk.weyl _ x y).symm
      set Fi : UIdx d m → ℝ≥0∞ := fun i => (fcount (Df g) (ucorner m i) (uside m i)
        (Real.exp (ξ * (u - θ))) : ℝ≥0∞)
      have hFT : ∀ i, Fi i ≤ T i k := by
        intro i
        have hs := Cube.uside_pos hm i
        have hUR := (Cube.tripleCube_ucorner_subset (d := d) hm i).trans ball_subset_closedBall
        have h1 : fcount (Df g) (ucorner m i) (uside m i) (Real.exp (ξ * (u - θ))) ≤
            tcount (Df g) (ucorner m i) (uside m i) (Real.exp (ξ * (u - θ))) := fcount_le_tcount _ _ _ _
        have h2 := Cube.tcount_le_of_norm_le profR_pos hW' hs hUR 0 g (le_of_eq (by rw [sub_zero]))
          (Real.exp (ξ * (u - θ)))
        have e0 : Df 0 = D k := by simp only [Df, extendP_zero, addFun_zero]
        rw [e0] at h2
        have h3 : tcount (D k) (ucorner m i) (uside m i) (Real.exp (ξ * (u - θ)) / Real.exp (|ξ| * ‖g‖)) ≤
            tcount (D k) (ucorner m i) (uside m i) ε₁ := by
          refine Cube.tcount_anti _ _ _ ?_
          rw [abs_of_pos hξ, ← Real.exp_sub, Real.exp_le_exp]
          have : -(K + 1 + ‖g‖) ≤ u - θ - ‖g‖ := by linarith [hu.1]
          nlinarith
        exact ENat.toENNReal_le.2 (h1.trans (h2.trans h3))
      have hFfin : ∀ i, Fi i ≠ ⊤ := fun i => ENat.toENNReal_ne_top.2
        (fcount_lt_top (hk.length _) _ (Cube.uside_pos hm i) (Real.exp_pos _)).ne
      have hY0 : 0 ≤ 2 * θ * ∑ i : UIdx d m, (Fi i).toReal := by positivity
      have habs := abs_psi0_sub_le hξ hm hk K u g g'
      rw [hθ'] at habs
      -- `|·|^r ≤ Y^{1/2}`
      have hmin0 : 0 ≤ min 1 (2 * θ * ∑ i : UIdx d m, (Fi i).toReal) := le_min zero_le_one hY0
      have hstep : |psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ^ r ≤
          (2 * θ * ∑ i : UIdx d m, (Fi i).toReal) ^ (1 / 2 : ℝ) := by
        calc |psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ^ r
            ≤ (min 1 (2 * θ * ∑ i : UIdx d m, (Fi i).toReal)) ^ r :=
              Real.rpow_le_rpow (abs_nonneg _) habs hr0.le
          _ ≤ (min 1 (2 * θ * ∑ i : UIdx d m, (Fi i).toReal)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' hmin0 (min_le_left _ _) (by norm_num) hr
          _ ≤ (2 * θ * ∑ i : UIdx d m, (Fi i).toReal) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hmin0 (min_le_right _ _) (by norm_num)
      calc ENNReal.ofReal (|psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ^ r)
          ≤ ENNReal.ofReal ((2 * θ * ∑ i : UIdx d m, (Fi i).toReal) ^ (1 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal hstep
        _ = (ENNReal.ofReal (2 * θ) * ∑ i : UIdx d m, Fi i) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg hY0 (by norm_num), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
            simp only [ENNReal.ofReal_toReal (hFfin _)]
        _ ≤ (ENNReal.ofReal (2 * θ) * ∑ i : UIdx d m, T i k) ^ (1 / 2 : ℝ) := by
            gcongr with i
            exact hFT i
        _ = ENNReal.ofReal (2 * θ) ^ (1 / 2 : ℝ) * (∑ i : UIdx d m, T i k) ^ (1 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ ≤ ENNReal.ofReal (2 * θ) ^ (1 / 2 : ℝ) * ∑ i : UIdx d m, T i k ^ (1 / 2 : ℝ) := by
            gcongr
            exact rpow_finsetSum_le _ _ (by norm_num) (by norm_num)
        _ = ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) * ∑ i : UIdx d m, T i k ^ (1 / 2 : ℝ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    have hgood := Cube.ae_isGoodField hD stdP (Field.isLGFPlusCont_fieldX hW)
    have hTm : ∀ i, AEMeasurable (fun ω => T i (fieldX stdP (stdWN d) ω) ^ (1 / 2 : ℝ)) stdP := fun i =>
      (Scale.aemeasurable_cubeCount (hD.measurable.comp (Field.measurable_fieldX hW)).aemeasurable
        (Field.ae_isLength_fieldX hD hW) ε₁ (ucorner m i) (Cube.uside_pos hm i)).pow_const _
    calc ∫⁻ ω, ENNReal.ofReal (|psi0 m K u g (markMapF D ξ m (fieldX stdP (stdWN d) ω)) -
            psi0 m K u g' (markMapF D ξ m (fieldX stdP (stdWN d) ω))| ^ r) ∂stdP
        ≤ ∫⁻ ω, ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) *
            ∑ i : UIdx d m, T i (fieldX stdP (stdWN d) ω) ^ (1 / 2 : ℝ) ∂stdP :=
          lintegral_mono_ae (hgood.mono fun ω hω => hpt _ hω)
      _ = ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) *
            ∑ i : UIdx d m, ∫⁻ ω, T i (fieldX stdP (stdWN d) ω) ^ (1 / 2 : ℝ) ∂stdP := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i _ => hTm i]
      _ ≤ ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) *
            ∑ _i : UIdx d m, (1 + ENNReal.ofReal (CB * ε₁ ^ (-p))) := by
          gcongr with i
          exact hB i ε₁ hε₁
      _ = ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ) * (N * (1 + A * Real.exp (p * ξ * ‖g‖)))) := by
          have e1 : CB * ε₁ ^ (-p) = A * Real.exp (p * ξ * ‖g‖) := by
            have hε1p : ε₁ ^ (-p) = Real.exp (p * ξ * (K + 1 + ‖g‖)) := by
              rw [← Real.exp_mul]; congr 1; ring
            rw [hε1p]
            simp only [A]
            rw [mul_assoc CB, ← Real.exp_add]
            congr 2
            ring
          rw [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hx0 : 0 ≤ (2 * θ) ^ (1 / 2 : ℝ) := by positivity
          have hAe : 0 ≤ A * Real.exp (p * ξ * ‖g‖) := by positivity
          rw [ENNReal.ofReal_mul (p := (2 * θ) ^ (1 / 2 : ℝ)) (q := N * (1 + A * Real.exp (p * ξ * ‖g‖))) hx0,
            ENNReal.ofReal_mul (p := N) (q := 1 + A * Real.exp (p * ξ * ‖g‖)) hN,
            ENNReal.ofReal_add (p := 1) (q := A * Real.exp (p * ξ * ‖g‖)) zero_le_one hAe, ENNReal.ofReal_one]
          simp only [N, ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          set b : ℝ := p * ξ
          have hb : 0 ≤ b := by positivity
          have heb : 1 ≤ Real.exp (b * ‖g‖) := Real.one_le_exp_iff.2 (by positivity)
          have hebC : Real.exp (b * ‖g‖) ≤ Real.exp (C * (‖g‖ + ‖g'‖)) := by
            rw [Real.exp_le_exp]
            have : b * ‖g‖ ≤ C * ‖g‖ := mul_le_mul_of_nonneg_right hCb (norm_nonneg _)
            nlinarith [norm_nonneg g', hC0]
          have hsq : (2 * θ) ^ (1 / 2 : ℝ) = Real.sqrt 2 * θ ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hθ0, Real.sqrt_eq_rpow]
          have hθr : 0 ≤ θ ^ (1 / 2 : ℝ) := by positivity
          have hkey : Real.sqrt 2 * N * (1 + A) ≤ C * Real.exp (-(γ * u) - η * |u|) := by
            have hpos : 0 ≤ Real.sqrt 2 * N * (1 + A) := by positivity
            calc Real.sqrt 2 * N * (1 + A) ≤ Real.sqrt 2 * N * (1 + A) * (E * Real.exp (-(γ * u) - η * |u|)) :=
                  le_mul_of_one_le_right hpos h1
              _ = E * (Real.sqrt 2 * N * (1 + A)) * Real.exp (-(γ * u) - η * |u|) := by ring
              _ ≤ C * Real.exp (-(γ * u) - η * |u|) := mul_le_mul_of_nonneg_right hCA hexp.le
          rw [hsq]
          calc Real.sqrt 2 * θ ^ (1 / 2 : ℝ) * (N * (1 + A * Real.exp (b * ‖g‖)))
              ≤ Real.sqrt 2 * θ ^ (1 / 2 : ℝ) * (N * ((1 + A) * Real.exp (b * ‖g‖))) := by
                gcongr
                nlinarith
            _ = θ ^ (1 / 2 : ℝ) * (Real.sqrt 2 * N * (1 + A)) * Real.exp (b * ‖g‖) := by ring
            _ ≤ θ ^ (1 / 2 : ℝ) * (C * Real.exp (-(γ * u) - η * |u|)) * Real.exp (C * (‖g‖ + ‖g'‖)) := by
                gcongr
            _ = C * θ ^ (1 / 2 : ℝ) * Real.exp (C * (‖g‖ + ‖g'‖)) * Real.exp (-(γ * u) - η * |u|) := by ring


/-- **`c_{ψ₀} > 0` at δ = 0** (`s13.3-c-rho-positive#c-psi0-positive`): for some cut-off `K ≥ 0`,
`cPhi (log m) γ (profLaw) (markLawF D ξ m) (psi0 m K) > 0`. Copy of
`MinkowskiContent.Positivity.exists_cPhi_psi0_pos` with `profChar_psi0_crit`. -/
theorem exists_cPhi_psi0_pos_crit {Q : ℝ} (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hFrac : FracHalfAt stdP (stdWN d) D) {m : ℕ} (hm : 2 ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ K : ℝ, 0 ≤ K ∧ 0 < cPhi (Real.log m) γ (profLaw d (profR d) γ) (markLawF D ξ m) (psi0 m K) := by
  obtain ⟨t, ht, x, K, hK, hpos⟩ := exists_lintegral_lamE_pos hξ hD hm hγ
  obtain ⟨C, hC, hφ⟩ := profChar_psi0_crit (K := K) hξ hD hFrac (m := m) (by omega) hγ zero_le_one
  have hφ1 := hφ 1 (by norm_num)
  have h1 := lintegral_lamE_winLaw_pos ht x hpos
  have h2 := lintegral_lamE_profLaw_pos hφ1 hC one_pos (by norm_num) ht h1
  have hℓ : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  exact ⟨K, hK, cPhi_pos_of_lintegral hφ1 hγ hℓ h2⟩

end CriticalCase.MK.Crit
