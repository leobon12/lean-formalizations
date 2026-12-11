import MinkowskiContent.Toll.CapMoment
import MinkowskiContent.Toll.Measurable

/-!
# (9.3) with the cap moments, uniformly over white noises: the input of packet MB-4 (packet MB-3)

Source: [MC] §9 ((9.3), Lemma 9.1 (b)); blueprint `blueprint/B.md` §5.1–5.3.

* `lintegral_tollB_rpow_eq_law`: `E[B(D_{X+g})^p]` is an integral against MA-1's fixed law `fieldXLaw d` of `X`
  (it does not depend on the white noise);
* **`tollBound`**: for `d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0`, a strong metric at `(ξ, d/γ + γ/2)` and `m ≥ 1`, there are
  `P̂ > 1` and `C ≥ 0` such that for **every** white noise and every continuous `g` with `|g| ≤ L` on `3A` (`A = [0,1]^d`)
  the cap `B = 1 + Σ_κ B_{A_κ}` of `D_{X+g}` is a.e.-measurable with `E[B^{P̂}] ≤ C e^{CL}`, and for all `ε > 0`,
  `0 < η < 1/4`, a.s. `A_ε ≤ C (B + η U_ε + Z_{ηε})` ((9.3) with `min{J_ε, η U_ε} ≤ η U_ε`). This is, after unfolding
  definitions, packet MB-4's hypothesis `MinkowskiContent.Prop92.TollBoundStatement d D m`
  (`Prop92.tollA m D ε = Toll.tollA D m 0 1 ε`, `Prop92.excessU m D ε = Toll.tollU D m 0 1 ε`,
  `Prop92.bdryZ m D ε = Toll.tollZ D m 0 1 ε` by `rfl`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric diamIn setDistIn addFun)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (gen subCorner skeleton isOpen_tripleCube cube_subset_tripleCube cubeExcess)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

section Law

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- **Law transfer** of the cap moments: `E[B(D_{X+g})^p] = ∫ (1 + Σ_k capBB_k(D(h + g)))^p d(law of X)(h)`. -/
theorem lintegral_tollB_rpow_eq_law (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ)) {a : Fin d → ℝ} {s : ℝ}
    (hs : 0 < s) {m : ℕ} (hm : 0 < m) (p : ℝ) :
    ∫⁻ ω, tollB (D (addFun (fieldX P W ω) g)) m a s ^ p ∂P =
      ∫⁻ h, (1 + ∑ k ∈ gen d m 1, capBB (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) (D (addFun h g))) ^ p
        ∂(MinkowskiContent.Field.fieldXLaw d) := by
  have hDg : Measurable fun h : DistRd d => D (addFun h g) :=
    hD.measurable.comp (HigherDimLQGMetric.measurable_addFun_left g)
  have hG : Measurable fun h : DistRd d =>
      (1 + ∑ k ∈ gen d m 1, capBB (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) (D (addFun h g))) ^ p :=
    (measurable_const.add (Finset.measurable_sum _ fun k _ => (measurable_capBB _ _).comp hDg)).pow_const p
  calc ∫⁻ ω, tollB (D (addFun (fieldX P W ω) g)) m a s ^ p ∂P
      = ∫⁻ ω, (1 + ∑ k ∈ gen d m 1, capBB (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)
          (D (addFun (fieldX P W ω) g))) ^ p ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_isLength_addFun hD hW g] with ω hω
        simp only [tollB]
        congr 2
        exact Finset.sum_congr rfl fun k _ => capB_eq_capBB hω (child_side_pos hs hm)
    _ = ∫⁻ h, (1 + ∑ k ∈ gen d m 1, capBB (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) (D (addFun h g))) ^ p
          ∂(P.map (fieldX P W)) := (lintegral_map hG (MinkowskiContent.Field.measurable_fieldX hW)).symm
    _ = _ := by rw [MinkowskiContent.Field.map_fieldX hW]

end Law

/-- **(9.3) and Lemma 9.1 (b), uniformly over white noises** (the input `TollBoundStatement` of packet MB-4): see the
module docstring. -/
theorem tollBound [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) {m : ℕ} (hm : 0 < m) :
    ∃ Pc C : ℝ, 1 < Pc ∧ 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
          ∃ B : Ω → ℝ≥0∞, AEMeasurable B P ∧ ∫⁻ ω, B ω ^ Pc ∂P ≤ ENNReal.ofReal (C * Real.exp (C * L)) ∧
            ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → η < 1 / 4 → ∀ᵐ ω ∂P,
              tollA (D (addFun (fieldX P W ω) g)) m 0 1 ε ≤ ENNReal.ofReal C * (B ω +
                ENNReal.ofReal η * tollU (D (addFun (fieldX P W ω) g)) m 0 1 ε +
                  tollZ (D (addFun (fieldX P W ω) g)) m 0 1 (η * ε)) := by
  set Q : ℝ := (d : ℝ) / γ + γ / 2 with hQdef
  have hΔ : 1 < γ / ξ := MinkowskiContent.Moments.one_lt_gamma_div_xi hd hγ hξ hD
  obtain ⟨q, Pm, α, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    MinkowskiContent.Boundary.exists_boundary_params hd hγ hγd hξ hΔ
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq0 : 0 < q := lt_trans (by positivity) h1
  have hχ0 : 0 < chi ξ Q q := lt_of_le_of_lt (by positivity) h3
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) h7
  have hα : ((d : ℝ) - 1) * q < chi ξ Q q * α := by
    have := (div_lt_iff₀ hχ0).1 h7; linarith
  have hQ0 : 0 ≤ Q := by rw [hQdef]; positivity
  set Pc : ℝ := (1 + Pm) / 2 with hPc
  have hPc1 : 1 < Pc := by rw [hPc]; linarith
  have hPcP : Pc < Pm := by rw [hPc]; linarith
  -- the reference white noise
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hPχ : ((d : ℝ) - 1) * Pm < chi ξ Q q := by rw [mul_comm]; exact h6
  obtain ⟨C₀, hC₀, hcap⟩ := lintegral_tollB_rpow_le hd hξ hQ0 hD hW₀ hq0 h2 h5.le hα0 h9.le hα hPχ
    (by linarith : 0 < Pc) hPcP (0 : Fin d → ℝ) one_pos le_rfl hm
  set M : ℝ := ((gen d m 1).card : ℝ) with hM
  refine ⟨Pc, max (max C₀ (2 * Pc * α * ξ)) (M + 2), hPc1, le_max_of_le_left (le_max_of_le_left hC₀),
    fun {Ω} _ P W hW g L hL hg => ?_⟩
  have hP := hW.isProbabilityMeasure
  set C := max (max C₀ (2 * Pc * α * ξ)) (M + 2) with hC
  have hlo : ∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, -(ξ * L) ≤ ξ * g x := fun x hx => by
    have := (abs_le.1 (hg x hx)).1; nlinarith
  have hhi : ∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, ξ * g x ≤ ξ * L := fun x hx => by
    have := (abs_le.1 (hg x hx)).2; nlinarith
  refine ⟨fun ω => tollB (D (addFun (fieldX P W ω) g)) m 0 1, aemeasurable_tollB_addFun hD hW g one_pos hm, ?_, ?_⟩
  · -- the cap moment, transferred to the reference white noise
    have hlaw := lintegral_tollB_rpow_eq_law hD hW g (a := 0) one_pos hm Pc
    have hlaw₀ := lintegral_tollB_rpow_eq_law hD hW₀ g (a := 0) one_pos hm Pc
    rw [hlaw, ← hlaw₀]
    refine (hcap g (-(ξ * L)) (ξ * L) hlo hhi).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (Pc * α * (ξ * L - -(ξ * L))) ≤ Real.exp (C * L) := by
      refine Real.exp_le_exp.2 ?_
      have : 2 * Pc * α * ξ ≤ C := le_max_of_le_left (le_max_right _ _)
      nlinarith
    exact mul_le_mul (le_max_of_le_left (le_max_left _ _)) hexp (Real.exp_pos _).le
      (le_max_of_le_left (le_max_of_le_left hC₀))
  · intro ε hε η hη hη4
    filter_upwards [ae_isLength_addFun hD hW g] with ω hω
    have h93 := toll_le_93 hω one_pos hm hε hη (a := 0)
    refine h93.trans ?_
    have hMC : ((gen d m 1).card + 2 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      have : ((gen d m 1).card + 2 : ℝ≥0∞) = ENNReal.ofReal (M + 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num), hM, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      rw [this]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    refine mul_le_mul' hMC (add_le_add (add_le_add le_rfl (min_le_right _ _)) le_rfl)

end MinkowskiContent.Toll
