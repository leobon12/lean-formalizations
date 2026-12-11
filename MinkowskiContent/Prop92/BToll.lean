import MinkowskiContent.Prop92.Lip
import MinkowskiContent.Cube.Interfaces

/-!
# Proposition 9.2′ (packet MB-4): the interface B-TOLL of blueprint A §A13.I

`BTollStatement d ξ γ D m` (MA-6's `MinkowskiContent/Cube/Interfaces.lean`): for every smooth probability density `ρ`
supported in `[vl, vu] ⊂ (0, ∞)`, the characteristic `φ_ρ = phiRho ξ m` satisfies (12.1)–(12.2) (`ProfChar`, for
`r = 1` and `r = p > 1`) under the mark law `markLaw D ρ m`.

*Proof.* Under `markLaw D ρ m` (the law of `markMap(X)`, `X` the fine field of the standard white noise),
`φ_ρ(u, g, Z) = χ̄_{e^{ξu}}([0,1]^d; D_{X + ĝ})` a.s. (MA-6's `ae_phiRho_markMap`, `ĝ = extendP g`), and
`|ĝ| ≤ ‖g‖`, `|ĝ − ĝ'| ≤ ‖g − g'‖` on `3A ⊆ B(0, profR d)`. Proposition 9.2′ (`prop92_rpow`) and (9.8) (`lip_rpow`) at
`R ∈ {1, P}` and `ε = e^{ξu}` give (12.1)–(12.2), since `ε^{−Δ} min{ε^κ, ε^{−κ}} = e^{−γu − ξκ|u|}` (`ξΔ = γ`): the decay
rate is `η = ξκ/2`, the Hölder exponent `θ`, the moment exponent `P`.

The MB-3 input (`TollBoundStatement`, blueprint (9.3) + Lemma 9.1 (b)) is a hypothesis until packet MB-3 lands.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Prop92

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Cube (chiBar IsRadDensity BTollStatement markLaw markMap MarkSp phiRho profR profR_pos
  ae_phiRho_markMap lintegral_markLaw measurable_phiRho measurable_markMap)
open MinkowskiContent.Profile (ProfChar PBall extendP extendP_apply)
open MinkowskiContent.Field (fieldX fieldXLaw)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

/-! ## Profiles on the triple of the unit cube -/

theorem tripleCube_unit_subset_closedBall : tripleCube (0 : Fin d → ℝ) 1 ⊆ closedBall 0 (profR d) := by
  have h := MinkowskiContent.Cube.tripleCube_ucorner_subset (d := d) (m := 1) one_pos none
  exact h.trans ball_subset_closedBall

theorem abs_extendP_le (g : C(PBall d (profR d), ℝ)) {x : Rd d} (hx : x ∈ tripleCube (0 : Fin d → ℝ) 1) :
    |extendP profR_pos g x| ≤ ‖g‖ := by
  have hx' := tripleCube_unit_subset_closedBall hx
  have e := extendP_apply profR_pos g ⟨x, hx'⟩
  simp only at e
  rw [e, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm g _

theorem abs_extendP_sub_le (g g' : C(PBall d (profR d), ℝ)) {x : Rd d}
    (hx : x ∈ tripleCube (0 : Fin d → ℝ) 1) :
    |extendP profR_pos g x - extendP profR_pos g' x| ≤ ‖g - g'‖ := by
  have hx' := tripleCube_unit_subset_closedBall hx
  have e := extendP_apply profR_pos g ⟨x, hx'⟩
  have e' := extendP_apply profR_pos g' ⟨x, hx'⟩
  simp only at e e'
  rw [e, e', ← Real.norm_eq_abs]
  have := ContinuousMap.norm_coe_le_norm (g - g') ⟨x, hx'⟩
  simpa using this

/-! ## The budget at `ε = e^{ξu}` -/

theorem budget_exp {γ ξ κ : ℝ} (hξ : 0 < ξ) (hκ : 0 ≤ κ) (u : ℝ) :
    budget (γ / ξ) κ (Real.exp (ξ * u)) = Real.exp (-(γ * u) - ξ * κ * |u|) := by
  unfold budget
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
  have e1 : ξ * u * -(γ / ξ) = -(γ * u) := by field_simp
  rw [e1]
  rcases le_total 0 u with hu | hu
  · have h : Real.exp (ξ * u * -κ) ≤ Real.exp (ξ * u * κ) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hξ.le hu])
    rw [min_eq_right h, ← Real.exp_add, abs_of_nonneg hu]
    congr 1; ring
  · have h : Real.exp (ξ * u * κ) ≤ Real.exp (ξ * u * -κ) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hξ.le (neg_nonneg.2 hu)])
    rw [min_eq_left h, ← Real.exp_add, abs_of_nonpos hu]
    congr 1; ring

/-! ## Integrals against the mark law -/

section Mark

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- For a white noise `(P, W)` and a measurable `Φ`: `∫ Φ d(markLaw) = E Φ(markMap(X))`. -/
theorem lintegral_markLaw_eq (hD : IsStrongExpMetric d ξ Q D) {ρ : ℝ → ℝ} (hρ : Measurable ρ) (m : ℕ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {Φ : MarkSp d m → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, Φ z ∂(markLaw D ρ m) = ∫⁻ ω, Φ (markMap D ρ m (fieldX P W ω)) ∂P := by
  rw [lintegral_markLaw hD.measurable hρ m hΦ, ← MinkowskiContent.Field.map_fieldX hW]
  have h1 : Measurable fun k => Φ (markMap D ρ m k) := by
    have h2 := hΦ.comp (measurable_markMap hD.measurable hρ m)
    exact h2
  exact lintegral_map h1 (MinkowskiContent.Field.measurable_fieldX hW)

omit [NeZero d] in
theorem measurable_phiRho_apply (ξ : ℝ) (m : ℕ) (u : ℝ) (g : C(PBall d (profR d), ℝ)) :
    Measurable fun z : MarkSp d m => phiRho ξ m u g z := by
  have h1 := measurable_phiRho (d := d) ξ m
  have h2 : Measurable fun z : MarkSp d m => (u, g, z) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h3 := h1.comp h2
  exact h3

end Mark

/-! ## B-TOLL -/

section BToll

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- **B-TOLL** (blueprint A §A13.I; Proposition 9.2′ + (9.8)), from the MB-3 input `TollBoundStatement`. -/
theorem bTollStatement_of_tollBound (hd : 2 ≤ d) (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) {m : ℕ} (hm : 1 ≤ m) (hT : TollBoundStatement d D m) :
    BTollStatement d ξ γ D m := by
  intro ρ vl vu hρ
  obtain ⟨Pc, CT, hPc, hCT, hT'⟩ := hT
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hPr := hW₀.isProbabilityMeasure
  have hTB := hT' LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) hW₀
  obtain ⟨pa⟩ := exists_params hd hγ hγd hξ (MinkowskiContent.Moments.one_lt_gamma_div_xi hd hγ hξ hD) hPc
  obtain ⟨C₁, hC₁, h₁⟩ := prop92_rpow hd hγ hξ hD hW₀ hm hCT hTB pa hρ le_rfl pa.one_le_P
  obtain ⟨C₂, hC₂, h₂⟩ := prop92_rpow hd hγ hξ hD hW₀ hm hCT hTB pa hρ pa.one_le_P le_rfl
  obtain ⟨C₃, hC₃, h₃⟩ := lip_rpow hd hγ hξ hD hW₀ hm hCT hTB pa hρ le_rfl pa.one_le_P
  obtain ⟨C₄, hC₄, h₄⟩ := lip_rpow hd hγ hξ hD hW₀ hm hCT hTB pa hρ pa.one_le_P le_rfl
  have hκ0 := pa.hκ0
  set C : ℝ := C₁ + C₂ + C₃ + C₄ with hC
  have hC0 : 0 ≤ C := by positivity
  set η : ℝ := ξ * (pa.κ / 2) with hη
  have hη0 : 0 < η := by positivity
  have hm0 : 0 < m := hm
  -- the decay factor
  have hdecay : ∀ (κ' : ℝ), pa.κ / 2 ≤ κ' → ∀ u : ℝ,
      budget (γ / ξ) κ' (Real.exp (ξ * u)) ≤ Real.exp (-(γ * u) - η * |u|) := by
    intro κ' hκ' u
    rw [budget_exp hξ (by linarith) u]
    refine Real.exp_le_exp.2 ?_
    have : η * |u| ≤ ξ * κ' * |u| := by
      rw [hη]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ' hξ.le) (abs_nonneg u)
    linarith
  -- evaluation of the integrands under the mark law
  have hev := ae_phiRho_markMap hD hρ hm0 LQGDimension.ExistAsm.stdP
    (MinkowskiContent.Field.isLGFPlusCont_fieldX hW₀)
  have hbound : ∀ (r Cr : ℝ), 0 ≤ Cr → Cr ≤ C →
      (∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, ENNReal.ofReal (|chiBar ρ m (D (addFun (fieldX LQGDimension.ExistAsm.stdP
          (ConformalDimension.Field.stdWN d) ω) g)) 0 1 ε| ^ r) ∂LQGDimension.ExistAsm.stdP ≤
          ENNReal.ofReal (Cr * Real.exp (Cr * L) * budget (γ / ξ) pa.κ ε)) →
      ∀ (u : ℝ) (g : C(PBall d (profR d), ℝ)),
        ∫⁻ z, ENNReal.ofReal (|phiRho ξ m u g z| ^ r) ∂(markLaw D ρ m) ≤
          ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
    intro r Cr hCr0 hCrC hr u g
    have hΦ : Measurable fun z : MarkSp d m => ENNReal.ofReal (|phiRho ξ m u g z| ^ r) :=
      ((measurable_phiRho_apply ξ m u g).abs.pow_const r).ennreal_ofReal
    rw [lintegral_markLaw_eq hD hρ.measurable m hW₀ hΦ]
    have hcongr : (fun ω => ENNReal.ofReal (|phiRho ξ m u g (markMap D ρ m
        (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω))| ^ r)) =ᵐ[LQGDimension.ExistAsm.stdP]
        fun ω => ENNReal.ofReal (|chiBar ρ m (D (addFun (fieldX LQGDimension.ExistAsm.stdP
          (ConformalDimension.Field.stdWN d) ω) (extendP profR_pos g))) 0 1 (Real.exp (ξ * u))| ^ r) := by
      filter_upwards [hev] with ω hω
      rw [hω u g]
    rw [lintegral_congr_ae hcongr]
    refine (hr (extendP profR_pos g) ‖g‖ (norm_nonneg g) (fun x hx => abs_extendP_le g hx) _
      (Real.exp_pos _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := budget_nonneg (Δ := γ / ξ) (κ := pa.κ) (Real.exp_pos (ξ * u))
    have h1 : budget (γ / ξ) pa.κ (Real.exp (ξ * u)) ≤ Real.exp (-(γ * u) - η * |u|) :=
      hdecay pa.κ (by linarith) u
    have h2 : Real.exp (Cr * ‖g‖) ≤ Real.exp (C * ‖g‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCrC (norm_nonneg g))
    gcongr
  have hlip : ∀ (r Cr : ℝ), 0 ≤ Cr → Cr ≤ C →
      (∀ (g g' : C(Rd d, ℝ)) (L L' ϑ : ℝ), 0 ≤ L → 0 ≤ L' → 0 ≤ ϑ →
        (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g' x| ≤ L') →
        (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x - g' x| ≤ ϑ) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, ENNReal.ofReal (|chiBar ρ m (D (addFun (fieldX LQGDimension.ExistAsm.stdP
            (ConformalDimension.Field.stdWN d) ω) g)) 0 1 ε - chiBar ρ m (D (addFun (fieldX LQGDimension.ExistAsm.stdP
            (ConformalDimension.Field.stdWN d) ω) g')) 0 1 ε| ^ r) ∂LQGDimension.ExistAsm.stdP ≤
          ENNReal.ofReal (Cr * ϑ ^ pa.θ * Real.exp (Cr * (L + L')) * budget (γ / ξ) (pa.κ / 2) ε)) →
      ∀ (u : ℝ) (g g' : C(PBall d (profR d), ℝ)),
        ∫⁻ z, ENNReal.ofReal (|phiRho ξ m u g z - phiRho ξ m u g' z| ^ r) ∂(markLaw D ρ m) ≤
          ENNReal.ofReal (C * ‖g - g'‖ ^ pa.θ * Real.exp (C * (‖g‖ + ‖g'‖)) *
            Real.exp (-(γ * u) - η * |u|)) := by
    intro r Cr hCr0 hCrC hr u g g'
    have hΦ : Measurable fun z : MarkSp d m => ENNReal.ofReal (|phiRho ξ m u g z - phiRho ξ m u g' z| ^ r) :=
      (((measurable_phiRho_apply ξ m u g).sub (measurable_phiRho_apply ξ m u g')).abs.pow_const r).ennreal_ofReal
    rw [lintegral_markLaw_eq hD hρ.measurable m hW₀ hΦ]
    have hcongr : (fun ω => ENNReal.ofReal (|phiRho ξ m u g (markMap D ρ m
        (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω)) - phiRho ξ m u g' (markMap D ρ m
        (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω))| ^ r)) =ᵐ[LQGDimension.ExistAsm.stdP]
        fun ω => ENNReal.ofReal (|chiBar ρ m (D (addFun (fieldX LQGDimension.ExistAsm.stdP
          (ConformalDimension.Field.stdWN d) ω) (extendP profR_pos g))) 0 1 (Real.exp (ξ * u)) -
          chiBar ρ m (D (addFun (fieldX LQGDimension.ExistAsm.stdP
          (ConformalDimension.Field.stdWN d) ω) (extendP profR_pos g'))) 0 1 (Real.exp (ξ * u))| ^ r) := by
      filter_upwards [hev] with ω hω
      rw [hω u g, hω u g']
    rw [lintegral_congr_ae hcongr]
    refine (hr (extendP profR_pos g) (extendP profR_pos g') ‖g‖ ‖g'‖ ‖g - g'‖ (norm_nonneg g) (norm_nonneg g')
      (norm_nonneg _) (fun x hx => abs_extendP_le g hx) (fun x hx => abs_extendP_le g' hx)
      (fun x hx => abs_extendP_sub_le g g' hx) _ (Real.exp_pos _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := budget_nonneg (Δ := γ / ξ) (κ := pa.κ / 2) (Real.exp_pos (ξ * u))
    have h1 : budget (γ / ξ) (pa.κ / 2) (Real.exp (ξ * u)) ≤ Real.exp (-(γ * u) - η * |u|) :=
      hdecay (pa.κ / 2) le_rfl u
    have h2 : Real.exp (Cr * (‖g‖ + ‖g'‖)) ≤ Real.exp (C * (‖g‖ + ‖g'‖)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCrC (by positivity))
    have h3 : 0 ≤ ‖g - g'‖ ^ pa.θ := Real.rpow_nonneg (norm_nonneg _) _
    gcongr
  refine ⟨η, pa.θ, C, pa.P, hη0, pa.hθ0, hC0, pa.hP1, ⟨measurable_phiRho ξ m, ?_, ?_⟩,
    ⟨measurable_phiRho ξ m, ?_, ?_⟩⟩
  · exact hbound 1 C₁ hC₁ (by rw [hC]; linarith) h₁
  · exact hlip 1 C₃ hC₃ (by rw [hC]; linarith) h₃
  · exact hbound pa.P C₂ hC₂ (by rw [hC]; linarith) h₂
  · exact hlip pa.P C₄ hC₄ (by rw [hC]; linarith) h₄

/-- **B-TOLL for the parameters of MA-6's `cube_content` / `dyadic_content`** (`IsParam d γ δ Q`, a strong metric at
`(ξ, Q)`, `m ≥ 2`), from the MB-3 input. -/
theorem bTollStatement_holds {δ Q : ℝ} (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hp : MinkowskiContent.Chaos.IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m) (hT : TollBoundStatement d D m) :
    BTollStatement d ξ γ D m := by
  have hγ := hp.γ_pos
  have hQ : Q = (d : ℝ) / γ + γ / 2 := by
    have h := hp.hd
    field_simp
    linarith
  have hγd : γ < Real.sqrt (2 * d) := by
    have h1 : γ ^ 2 < 2 * d := by
      have h2 := hp.hd
      have h3 := hp.Q_eq
      have h4 := hp.δ_pos
      nlinarith
    rw [← Real.sqrt_sq hγ.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  subst hQ
  exact bTollStatement_of_tollBound hd hγ hγd hξ hD (by omega) hT

end BToll

/-! ## The input `hToll` of the final chain (`Final.theorem11_of_three_at`) -/

/-- **The MB-3 input at base `m`, for every parameter of the final chain**: `TollBoundStatement d D m` for every
`d ≥ 2`, `0 < γ`, `γ² < 2d`, `ξ > 0` and strong metric `D` at `(ξ, d/γ + γ/2)`. -/
def MB3Input (m : ℕ) : Prop :=
  ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D → TollBoundStatement d D m

/-- **`hToll` of `Final.theorem11_of_three_at m`** (any base `m ≥ 1`), from the MB-3 input. -/
theorem hToll_of_mb3_at {m : ℕ} (hm : 1 ≤ m) (hMB3 : MB3Input m) :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BTollStatement d ξ γ D m := by
  intro d _ γ ξ hd hγ hγ2 hξ D hD
  have hγd : γ < Real.sqrt (2 * d) := by
    rw [← Real.sqrt_sq hγ.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hγ2
  exact bTollStatement_of_tollBound hd hγ hγd hξ hD hm (hMB3 d γ ξ hd hγ hγ2 hξ D hD)

/-- **`hToll` of `Final.theorem11_of_three`** (base `m = 2`), from the MB-3 input. Its conclusion is exactly the type of
the hypothesis `hToll` of `MinkowskiContent.Final.theorem11_of_three`. -/
theorem hToll_of_mb3 (hMB3 : MB3Input 2) :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BTollStatement d ξ γ D 2 :=
  hToll_of_mb3_at (by norm_num) hMB3

end MinkowskiContent.Prop92
