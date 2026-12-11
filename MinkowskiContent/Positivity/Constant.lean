import MinkowskiContent.Positivity.Descendant
import MinkowskiContent.Positivity.SmallBall
import MinkowskiContent.Profile.Constant

/-!
# Strict positivity (packet MA-7): `c_{ψ₀} > 0` (blueprint A §A13.8 (g)–(l))

* (g) smoothing (`psiL_eq_lintegral`, `lintegral_psiL_eq`): `ψ̃_u = ∫_0^1 ψ_{e^{ξ(u+w)}} dw` and
  `∫ ψ̃_u du = ∫ ψ_{e^{ξv}} dv`, so `Leb{ψ_{e^{ξ·}} > 0} > 0 ⇒ ∫ min(1, ψ̃) > 0`; the cut-off `K` by continuity from below;
* (i) `Λ(g) = ∫ e^{γu} E_ν ψ₀(u, g, ·) du` (`lamE`, real version `lam`) is continuous (MC-5's
  `ProfChar.abs_integral_sub_le`), so `{Λ > 0}` is open; `E Λ(g_{t*,x*}) > 0` (independence of the profile and the fine
  mark);
* (j) the tilt (`lintegral_tilt_prof_eq_winLaw`): `∫ Λ d(winLaw t*) > 0`;
* (l) with the small balls of the past (SmallBall) and `g_* = g^{[t*]}_* + past` (independent):
  `∫ Λ d(profLaw) > 0`, i.e. `c_{ψ₀} = cPhi (log m) γ profLaw ν^F ψ₀ > 0` (`exists_cPhi_psi0_pos`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Positivity

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (PBall extendP extendP_apply prof ProfChar cPhi profLaw winLaw gStar gWin)
open MinkowskiContent.Cube (UIdx ucorner uside profR profR_pos MarkSp IsGoodField)
open MinkowskiContent.Field (fieldX fieldXLaw fineShift)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## (g) Smoothing identities -/

theorem measurable_psiC_exp {ξ : ℝ} (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s : ℝ) :
    Measurable fun v : ℝ => psiC D m a s (Real.exp (ξ * v)) :=
  (measurable_psiC_comp (G := fun _ : Unit => D) measurable_const ξ m a s).comp
    (f := fun v : ℝ => ((), v)) (measurable_const.prodMk measurable_id)

/-- `ψ̃_u = ∫_0^1 ψ_{e^{ξ(u+w)}}([0,1]^d) dw` (length metrics). -/
theorem psiL_eq_lintegral {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 0 < m)
    (u : ℝ) : psiL ξ m D u = ∫⁻ w in Icc (0 : ℝ) 1, psiC D m 0 1 (Real.exp (ξ * (u + w))) := by
  have hmeas : ∀ κ ∈ descIdx d m 1, Measurable fun w : ℝ =>
      (fcount D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) (Real.exp (ξ * (u + w))) : ℝ≥0∞) := fun κ _ =>
    (measurable_fcount_exp ξ _ _).comp (f := fun w : ℝ => (D, u + w))
      (measurable_const.prodMk (measurable_const.add measurable_id))
  have hg : Measurable fun w : ℝ => ∑ κ ∈ descIdx d m 1,
      (fcount D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) (Real.exp (ξ * (u + w))) : ℝ≥0∞) :=
    Finset.measurable_sum _ hmeas
  have hsum : ∫⁻ w in Icc (0 : ℝ) 1, ∑ κ ∈ descIdx d m 1,
      (fcount D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) (Real.exp (ξ * (u + w))) : ℝ≥0∞) =
      ∑ κ : descIdx d m 1, flog ξ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u := by
    rw [lintegral_finsetSum _ hmeas, ← Finset.sum_coe_sort (descIdx d m 1)]
    rfl
  have hfin : ∫⁻ w in Icc (0 : ℝ) 1, ∑ κ ∈ descIdx d m 1,
      (fcount D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) (Real.exp (ξ * (u + w))) : ℝ≥0∞) ≠ ⊤ := by
    rw [hsum]
    exact ENNReal.sum_ne_top.2 fun κ _ => (flog_lt_top hξ hD _ (by positivity) u).ne
  have hle : ∀ w : ℝ, ∑ κ ∈ descIdx d m 1,
      (fcount D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) (Real.exp (ξ * (u + w))) : ℝ≥0∞) ≤
        (fcount D 0 1 (Real.exp (ξ * (u + w))) : ℝ≥0∞) := fun w => by
    have h := sum_fcount_children_le hD (0 : Fin d → ℝ) one_pos hm (Real.exp (ξ * (u + w)))
    have h' := ENat.toENNReal_le.2 h
    rwa [toENNReal_finsetSum] at h'
  unfold psiC
  rw [lintegral_sub hg hfin (Eventually.of_forall hle), hsum]
  rfl

/-- `∫ ψ̃_u du = ∫ ψ_{e^{ξv}}([0,1]^d) dv` (length metrics). -/
theorem lintegral_psiL_eq {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 0 < m) :
    ∫⁻ u, psiL ξ m D u = ∫⁻ v, psiC D m 0 1 (Real.exp (ξ * v)) := by
  have hf := measurable_psiC_exp (ξ := ξ) D m 0 1
  simp_rw [psiL_eq_lintegral hξ hD hm]
  have hmeas2 : Measurable (Function.uncurry fun u w : ℝ => psiC D m 0 1 (Real.exp (ξ * (u + w)))) :=
    hf.comp (measurable_fst.add measurable_snd)
  rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  have h : ∀ w : ℝ, ∫⁻ u, psiC D m 0 1 (Real.exp (ξ * (u + w))) = ∫⁻ v, psiC D m 0 1 (Real.exp (ξ * v)) :=
    fun w => lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun v => psiC D m 0 1 (Real.exp (ξ * v))) w
  simp_rw [h]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

theorem measurable_psiL (ξ : ℝ) (m : ℕ) :
    Measurable fun q : ContMetric d × ℝ => psiL ξ m q.1 q.2 := by
  have h0 := measurable_flog (d := d) ξ 0 1
  have h1 : Measurable fun q : ContMetric d × ℝ =>
      ∑ κ : descIdx d m 1, flog ξ q.1 (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) q.2 :=
    Finset.measurable_sum (f := fun (κ : descIdx d m 1) (q : ContMetric d × ℝ) =>
      flog ξ q.1 (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) q.2) _ fun κ _ => measurable_flog ξ _ _
  exact h0.sub h1

/-- **(g)**: `Leb{v : ψ_{e^{ξv}}([0,1]^d) > 0} > 0 ⇒ Leb{u : ψ̃_u > 0} > 0`. -/
theorem volume_psiL_pos {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 0 < m)
    (h : 0 < volume {v : ℝ | 0 < psiC D m 0 1 (Real.exp (ξ * v))}) : 0 < volume {u : ℝ | 0 < psiL ξ m D u} := by
  have hf := measurable_psiC_exp (ξ := ξ) D m 0 1
  have hg : Measurable fun u => psiL ξ m D u :=
    (measurable_psiL (d := d) ξ m).comp (g := fun q : ContMetric d × ℝ => psiL ξ m q.1 q.2)
      (f := fun u : ℝ => (D, u)) (measurable_const.prodMk measurable_id)
  have h1 : 0 < ∫⁻ v, psiC D m 0 1 (Real.exp (ξ * v)) := by
    rw [lintegral_pos_iff_support hf]
    refine lt_of_lt_of_le h (measure_mono fun v hv => ?_)
    exact (ne_of_gt hv)
  rw [← lintegral_psiL_eq hξ hD hm, lintegral_pos_iff_support hg] at h1
  refine lt_of_lt_of_le h1 (measure_mono fun u hu => ?_)
  exact pos_iff_ne_zero.2 hu

/-! ## Independence -/

/-- For independent `X`, `Y`: `E H(X, Y) = E ∫ H(X, y) d(law Y)(y)`. -/
theorem lintegral_comp_indep {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) {H : α × β → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ b, H (X ω, b) ∂(P.map Y) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY
  have h1 : ∫⁻ ω, H (X ω, Y ω) ∂P = ∫⁻ p, H p ∂(P.map fun ω => (X ω, Y ω)) :=
    (lintegral_map hH (hX.prodMk hY)).symm
  rw [h1, hmap, lintegral_prod _ hH.aemeasurable, lintegral_map (hH.lintegral_prod_right') hX]

/-! ## (i) The functional `Λ` -/

section Lam

variable [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d} {m : ℕ} {K γ η κ C : ℝ}

/-- `Λ(g) = ∫ e^{γu} E_ν ψ₀(u, g, ·) du` (in `[0, ∞]`; `ν = markLawF D ξ m`). -/
def lamE (D : DistRd d → ContMetric d) (ξ : ℝ) (m : ℕ) (K γ : ℝ) (g : C(PBall d (profR d), ℝ)) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (γ * u)) * ∫⁻ z, ENNReal.ofReal (psi0 m K u g z) ∂(markLawF D ξ m)

/-- The real version `Λ(g) = ∫ e^{γu} ∫ ψ₀(u, g, z) ν(dz) du`. -/
def lam (D : DistRd d → ContMetric d) (ξ : ℝ) (m : ℕ) (K γ : ℝ) (g : C(PBall d (profR d), ℝ)) : ℝ :=
  ∫ u, Real.exp (γ * u) * ∫ z, psi0 m K u g z ∂(markLawF D ξ m)

theorem measurable_inner_psi0 (D : DistRd d → ContMetric d) (ξ : ℝ) (m : ℕ) (K : ℝ) :
    Measurable fun p : ℝ × C(PBall d (profR d), ℝ) =>
      ∫⁻ z, ENNReal.ofReal (psi0 m K p.1 p.2 z) ∂(markLawF D ξ m) := by
  have h1 : Measurable fun q : (ℝ × C(PBall d (profR d), ℝ)) × MarkSp d m =>
      ENNReal.ofReal (psi0 m K q.1.1 q.1.2 q.2) :=
    ENNReal.measurable_ofReal.comp ((measurable_psi0 m K).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact h1.lintegral_prod_right'

theorem measurable_lamE (D : DistRd d → ContMetric d) (ξ : ℝ) (m : ℕ) (K γ : ℝ) :
    Measurable (lamE D ξ m K γ) := by
  have h2 := measurable_inner_psi0 D ξ m K
  have h3 : Measurable fun q : C(PBall d (profR d), ℝ) × ℝ => ENNReal.ofReal (Real.exp (γ * q.2)) *
      ∫⁻ z, ENNReal.ofReal (psi0 m K q.2 q.1 z) ∂(markLawF D ξ m) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_snd))).mul
      (h2.comp (measurable_snd.prodMk measurable_fst))
  exact h3.lintegral_prod_right'

theorem integrable_lam_integrand (hφ : ProfChar (markLawF D ξ m) (psi0 m K) γ η κ C 1) (hC : 0 ≤ C) (hη : 0 < η)
    (g : C(PBall d (profR d), ℝ)) :
    Integrable fun u => Real.exp (γ * u) * ∫ z, psi0 m K u g z ∂(markLawF D ξ m) := by
  refine Integrable.mono' ((Profile.integrable_exp_neg_mul_abs hη).const_mul (C * Real.exp (C * ‖g‖))) ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
      ((hφ.stronglyMeasurable_integral.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  · refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (γ * u) * |∫ z, psi0 m K u g z ∂(markLawF D ξ m)|
        ≤ Real.exp (γ * u) * (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) :=
          mul_le_mul_of_nonneg_left (hφ.abs_integral_le hC u g) (Real.exp_pos _).le
      _ = C * Real.exp (C * ‖g‖) * Real.exp (-(η * |u|)) := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring

theorem lamE_eq_ofReal_lam (hφ : ProfChar (markLawF D ξ m) (psi0 m K) γ η κ C 1) (hC : 0 ≤ C) (hη : 0 < η)
    (g : C(PBall d (profR d), ℝ)) : lamE D ξ m K γ g = ENNReal.ofReal (lam D ξ m K γ g) := by
  have hJ : ∀ u, ∫⁻ z, ENNReal.ofReal (psi0 m K u g z) ∂(markLawF D ξ m) =
      ENNReal.ofReal (∫ z, psi0 m K u g z ∂(markLawF D ξ m)) := fun u =>
    (ofReal_integral_eq_lintegral_ofReal (hφ.integrable u g) (ae_of_all _ (psi0_nonneg m K u g))).symm
  have hnn : 0 ≤ᵐ[volume] fun u => Real.exp (γ * u) * ∫ z, psi0 m K u g z ∂(markLawF D ξ m) :=
    ae_of_all _ fun u => mul_nonneg (Real.exp_pos _).le (integral_nonneg (psi0_nonneg m K u g))
  rw [lamE, lam, ofReal_integral_eq_lintegral_ofReal (integrable_lam_integrand hφ hC hη g) hnn]
  refine lintegral_congr fun u => ?_
  rw [hJ, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem abs_lam_sub_le (hφ : ProfChar (markLawF D ξ m) (psi0 m K) γ η κ C 1) (hC : 0 ≤ C) (hη : 0 < η)
    (g g' : C(PBall d (profR d), ℝ)) :
    |lam D ξ m K γ g - lam D ξ m K γ g'| ≤
      C * ‖g - g'‖ ^ κ * Real.exp (C * (‖g‖ + ‖g'‖)) * ∫ u, Real.exp (-(η * |u|)) := by
  rw [lam, lam, ← integral_sub (integrable_lam_integrand hφ hC hη g) (integrable_lam_integrand hφ hC hη g'),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((Profile.integrable_exp_neg_mul_abs hη).const_mul _)) ?_
  refine Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (γ * u) * |∫ z, psi0 m K u g z ∂(markLawF D ξ m) - ∫ z, psi0 m K u g' z ∂(markLawF D ξ m)|
      ≤ Real.exp (γ * u) * (C * ‖g - g'‖ ^ κ * Real.exp (C * (‖g‖ + ‖g'‖)) * Real.exp (-(γ * u) - η * |u|)) :=
        mul_le_mul_of_nonneg_left (hφ.abs_integral_sub_le hC u g g') (Real.exp_pos _).le
    _ = C * ‖g - g'‖ ^ κ * Real.exp (C * (‖g‖ + ‖g'‖)) * Real.exp (-(η * |u|)) := by
        rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **(i)**: `Λ` is continuous on `C(U)`. -/
theorem continuous_lam (hφ : ProfChar (markLawF D ξ m) (psi0 m K) γ η κ C 1) (hC : 0 ≤ C) (hη : 0 < η)
    (hκ : 0 < κ) : Continuous (lam D ξ m K γ) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  set A : ℝ := C * ∫ u, Real.exp (-(η * |u|))
  have hB : Continuous fun g : C(PBall d (profR d), ℝ) =>
      A * ‖g - g₀‖ ^ κ * Real.exp (C * (‖g‖ + ‖g₀‖)) :=
    (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ => Or.inr hκ.le)).mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.add continuous_const)))
  have hB0 : Tendsto (fun g : C(PBall d (profR d), ℝ) => A * ‖g - g₀‖ ^ κ * Real.exp (C * (‖g‖ + ‖g₀‖)))
      (𝓝 g₀) (𝓝 0) := by
    have := hB.tendsto g₀
    simpa [Real.zero_rpow hκ.ne'] using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) hB0
  rw [Real.norm_eq_abs]
  calc |lam D ξ m K γ g - lam D ξ m K γ g₀| ≤
      C * ‖g - g₀‖ ^ κ * Real.exp (C * (‖g‖ + ‖g₀‖)) * ∫ u, Real.exp (-(η * |u|)) := abs_lam_sub_le hφ hC hη g g₀
    _ = A * ‖g - g₀‖ ^ κ * Real.exp (C * (‖g‖ + ‖g₀‖)) := by simp only [A]; ring

theorem isOpen_lamE_pos (hφ : ProfChar (markLawF D ξ m) (psi0 m K) γ η κ C 1) (hC : 0 ≤ C) (hη : 0 < η)
    (hκ : 0 < κ) : IsOpen {g : C(PBall d (profR d), ℝ) | 0 < lamE D ξ m K γ g} := by
  have e : {g : C(PBall d (profR d), ℝ) | 0 < lamE D ξ m K γ g} = lam D ξ m K γ ⁻¹' Ioi 0 := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, lamE_eq_ofReal_lam hφ hC hη g, ENNReal.ofReal_pos]
  rw [e]
  exact isOpen_Ioi.preimage (continuous_lam hφ hC hη hκ)

end Lam

/-! ## (j) The tilt, (l) the convolution with the past, and `c_{ψ₀}` -/

section Pos

variable [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d} {m : ℕ} {K γ η κ C : ℝ}

local notation "stdP" => LQGDimension.ExistAsm.stdP
local notation "stdWN" => ConformalDimension.Field.stdWN

/-- **(j)**: positivity of `E Λ(g_{t,x})` transfers to the tilted law `winLaw t`. -/
theorem lintegral_lamE_winLaw_pos {t : ℝ} (ht : 0 ≤ t) (x : Rd d)
    (h : 0 < ∫⁻ ω, lamE D ξ m K γ (prof stdP (stdWN d) (profR d) t x ω) ∂stdP) :
    0 < ∫⁻ g, lamE D ξ m K γ g ∂(winLaw d (profR d) γ t) := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hL := measurable_lamE (d := d) D ξ m K γ
  rw [← Profile.lintegral_tilt_prof_eq_winLaw hW (profR d) ht x γ hL]
  have hg : Measurable fun ω => lamE D ξ m K γ (prof stdP (stdWN d) (profR d) t x ω) :=
    hL.comp (Profile.measurable_prof (profR d) t x)
  have hf : Measurable fun ω => lamE D ξ m K γ (prof stdP (stdWN d) (profR d) t x ω) *
      ENNReal.ofReal (Real.exp (γ * bandField stdP (stdWN d) t x ω - γ ^ 2 * t / 2)) :=
    hg.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (Field.measurable_bandField t x)).sub_const _)))
  rw [lintegral_pos_iff_support hg] at h
  rw [lintegral_pos_iff_support hf]
  refine lt_of_lt_of_le h (measure_mono fun ω hω => ?_)
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hω ⊢
  exact ⟨hω, (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'⟩

/-- **(l)**: positivity under `winLaw t` transfers to `profLaw` (`g_* = g^{[t]}_* + past`, independent; small balls of
the past; `{Λ > 0}` open). -/
theorem lintegral_lamE_profLaw_pos (hφ : ProfChar (markLawF D ξ m) (psi0 m K) γ η κ C 1) (hC : 0 ≤ C) (hη : 0 < η)
    (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) (h : 0 < ∫⁻ g, lamE D ξ m K γ g ∂(winLaw d (profR d) γ t)) :
    0 < ∫⁻ g, lamE D ξ m K γ g ∂(profLaw d (profR d) γ) := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hL := measurable_lamE (d := d) D ξ m K γ
  set Gw := gWin stdP (stdWN d) (profR d) γ t
  set Pa : (ℕ → ℝ) → C(PBall d (profR d), ℝ) := fun ω => gStar stdP (stdWN d) (profR d) γ ω - Gw ω
  have hGw : Measurable Gw := Profile.measurable_gWin _ _ _
  have hPa : Measurable Pa := (Profile.measurable_gStar _ _).sub hGw
  have hind : IndepFun Gw Pa stdP := Profile.indepFun_gWin_past hW (profR d) γ ht
  have hadd : Measurable fun q : C(PBall d (profR d), ℝ) × C(PBall d (profR d), ℝ) => lamE D ξ m K γ (q.1 + q.2) :=
    hL.comp continuous_add.measurable
  -- `∫ Λ dprofLaw = ∫ F d(winLaw)`, `F(g) = E Λ(g + past)`
  have e1 : ∫⁻ g, lamE D ξ m K γ g ∂(profLaw d (profR d) γ) =
      ∫⁻ g, ∫⁻ p, lamE D ξ m K γ (g + p) ∂(Measure.map Pa stdP) ∂(winLaw d (profR d) γ t) := by
    rw [← Profile.map_gStar hW (profR d) γ, lintegral_map hL (Profile.measurable_gStar _ _)]
    have e2 : ∀ ω, gStar stdP (stdWN d) (profR d) γ ω = Gw ω + Pa ω := fun ω => by simp only [Pa]; abel
    simp_rw [e2]
    rw [lintegral_comp_indep (H := fun q => lamE D ξ m K γ (q.1 + q.2)) hGw hPa hind hadd,
      ← Profile.map_gWin hW (profR d) γ ht, lintegral_map hadd.lintegral_prod_right' hGw]
  rw [e1]
  have hF : Measurable fun g => ∫⁻ p, lamE D ξ m K γ (g + p) ∂(Measure.map Pa stdP) :=
    hadd.lintegral_prod_right'
  rw [lintegral_pos_iff_support hF]
  rw [lintegral_pos_iff_support hL] at h
  refine lt_of_lt_of_le h (measure_mono fun g hg => ?_)
  have hO := isOpen_lamE_pos hφ hC hη hκ (γ := γ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO g (pos_iff_ne_zero.2 hg)
  have hsm : Measurable fun p => lamE D ξ m K γ (g + p) := hL.comp (measurable_const.add measurable_id)
  simp only [Function.mem_support, ne_eq]
  apply ne_of_gt
  rw [lintegral_pos_iff_support hsm]
  have hsub : {p : C(PBall d (profR d), ℝ) | ‖p‖ < δ} ⊆ Function.support fun p => lamE D ξ m K γ (g + p) := by
    intro p hp
    have : g + p ∈ ball g δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hp
    exact (hball this).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.map_apply hPa (isOpen_lt continuous_norm continuous_const).measurableSet]
  exact measure_norm_past_lt_pos hW (profR d) γ ht hδ

/-- **`c_{ψ₀} > 0`** from `∫ Λ dμ > 0` (`μ` a probability on profiles, `ℓ > 0`). -/
theorem cPhi_pos_of_lintegral (hφ : ProfChar (markLawF D ξ m) (psi0 m K) γ η κ C 1) (hγ : 0 ≤ γ) {ℓ : ℝ}
    (hℓ : 0 < ℓ)
    {μ : Measure C(PBall d (profR d), ℝ)} [IsProbabilityMeasure μ] (h : 0 < ∫⁻ g, lamE D ξ m K γ g ∂μ) :
    0 < cPhi ℓ γ μ (markLawF D ξ m) (psi0 m K) := by
  have hJm := hφ.stronglyMeasurable_integral
  -- the inner integrals `J(u, g) ∈ [0, 1]`, `0` off `[-K, K]`
  have hJ01 : ∀ u g, ∫ z, psi0 m K u g z ∂(markLawF D ξ m) ∈ Icc (0 : ℝ) 1 := fun u g =>
    ⟨integral_nonneg (psi0_nonneg m K u g), by
      calc ∫ z, psi0 m K u g z ∂(markLawF D ξ m) ≤ ∫ _z, (1 : ℝ) ∂(markLawF D ξ m) :=
            integral_mono (hφ.integrable u g) (integrable_const 1) (psi0_le_one m K u g)
        _ = 1 := by simp⟩
  have hJ0 : ∀ u, u ∉ Icc (-K) K → ∀ g, ∫ z, psi0 m K u g z ∂(markLawF D ξ m) = 0 := fun u hu g => by
    simp [psi0_eq_zero_of_notMem m hu]
  set J : ℝ → C(PBall d (profR d), ℝ) → ℝ := fun u g => ∫ z, psi0 m K u g z ∂(markLawF D ξ m)
  have hJu : ∀ u, Integrable (J u) μ := fun u =>
    Integrable.of_mem_Icc 0 1 ((hJm.comp_measurable (measurable_const.prodMk measurable_id)).measurable.aemeasurable)
      (Eventually.of_forall fun g => hJ01 u g)
  have hIJ : ∀ u, ENNReal.ofReal (∫ g, J u g ∂μ) = ∫⁻ g, ∫⁻ z, ENNReal.ofReal (psi0 m K u g z) ∂(markLawF D ξ m) ∂μ :=
    fun u => by
      rw [ofReal_integral_eq_lintegral_ofReal (hJu u) (Eventually.of_forall fun g => (hJ01 u g).1)]
      refine lintegral_congr fun g => ?_
      exact ofReal_integral_eq_lintegral_ofReal (hφ.integrable u g) (ae_of_all _ (psi0_nonneg m K u g))
  set F : ℝ → ℝ := fun u => Real.exp (γ * u) * ∫ g, J u g ∂μ
  have hF0 : ∀ u, 0 ≤ F u := fun u => mul_nonneg (Real.exp_pos _).le (integral_nonneg fun g => (hJ01 u g).1)
  have hFm : Measurable F := by
    refine (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul ?_
    exact (hJm.integral_prod_right' (ν := μ)).measurable
  -- `∫⁻ ofReal F = ∫ Λ dμ`
  have hlin : ∫⁻ u, ENNReal.ofReal (F u) = ∫⁻ g, lamE D ξ m K γ g ∂μ := by
    have hin := measurable_inner_psi0 D ξ m K
    have hm2 : Measurable (Function.uncurry fun (u : ℝ) (g : C(PBall d (profR d), ℝ)) =>
        ENNReal.ofReal (Real.exp (γ * u)) * ∫⁻ z, ENNReal.ofReal (psi0 m K u g z) ∂(markLawF D ξ m)) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul hin
    calc ∫⁻ u, ENNReal.ofReal (F u) = ∫⁻ u, ∫⁻ g, ENNReal.ofReal (Real.exp (γ * u)) *
          ∫⁻ z, ENNReal.ofReal (psi0 m K u g z) ∂(markLawF D ξ m) ∂μ := by
          refine lintegral_congr fun u => ?_
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hIJ u, ← lintegral_const_mul
            (f := fun g => ∫⁻ z, ENNReal.ofReal (psi0 m K u g z) ∂(markLawF D ξ m)) _
            (hin.comp (f := fun g : C(PBall d (profR d), ℝ) => (u, g)) (measurable_const.prodMk measurable_id))]
      _ = ∫⁻ g, lamE D ξ m K γ g ∂μ := lintegral_lintegral_swap hm2.aemeasurable
  -- finiteness
  have hfin : ∫⁻ u, ENNReal.ofReal (F u) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ u in Icc (-K) K, ENNReal.ofReal (Real.exp (γ * K))) ?_ ?_
    · rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    · rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun u => ?_
      by_cases hu : u ∈ Icc (-K) K
      · rw [indicator_of_mem hu]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ∫ g, J u g ∂μ ≤ 1 := by
          calc ∫ g, J u g ∂μ ≤ ∫ _g, (1 : ℝ) ∂μ := integral_mono (hJu u) (integrable_const 1) fun g => (hJ01 u g).2
            _ = 1 := by simp
        calc F u ≤ Real.exp (γ * u) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ ≤ Real.exp (γ * K) := by
              rw [mul_one]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hγ)
      · rw [indicator_of_notMem hu]
        have : F u = 0 := by simp only [F, J, hJ0 u hu, integral_zero, mul_zero]
        rw [this, ENNReal.ofReal_zero]
  have hint : Integrable F := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
    exact lt_top_iff_ne_top.2 hfin
  have hpos : 0 < ∫ u, F u := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFm.aestronglyMeasurable]
    exact ENNReal.toReal_pos (by rw [hlin]; exact h.ne') hfin
  unfold cPhi
  exact mul_pos (div_pos two_pos hℓ) hpos

/-- `Λ(g) = ∫ H(g, k) d(law X)(k)` with `H(g, k) = ∫ e^{γu} ψ₀(u, g, markMapF k) du`. -/
theorem lamE_eq_lintegral (hDm : Measurable D) (g : C(PBall d (profR d), ℝ)) :
    lamE D ξ m K γ g = ∫⁻ k, (∫⁻ u, ENNReal.ofReal (Real.exp (γ * u)) *
      ENNReal.ofReal (psi0 m K u g (markMapF D ξ m k))) ∂(fieldXLaw d) := by
  have hM := measurable_markMapF hDm ξ m
  have hF : ∀ u, Measurable fun z : MarkSp d m => ENNReal.ofReal (psi0 m K u g z) := fun u =>
    ENNReal.measurable_ofReal.comp ((measurable_psi0 m K).comp (f := fun z : MarkSp d m => (u, g, z))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hm2 : Measurable (Function.uncurry fun (u : ℝ) (k : DistRd d) =>
      ENNReal.ofReal (Real.exp (γ * u)) * ENNReal.ofReal (psi0 m K u g (markMapF D ξ m k))) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_psi0 m K).comp (measurable_fst.prodMk
        (measurable_const.prodMk (hM.comp measurable_snd)))))
  rw [lamE, ← lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [markLawF, lintegral_map (hF u) hM, ← lintegral_const_mul
    (f := fun a => ENNReal.ofReal (psi0 m K u g (markMapF D ξ m a))) _ ((hF u).comp hM)]

omit [NeZero d] in
theorem measurable_H (hDm : Measurable D) :
    Measurable fun q : C(PBall d (profR d), ℝ) × DistRd d => ∫⁻ u, ENNReal.ofReal (Real.exp (γ * u)) *
      ENNReal.ofReal (psi0 m K u q.1 (markMapF D ξ m q.2)) := by
  have hM := measurable_markMapF hDm ξ m
  have h : Measurable fun p : (C(PBall d (profR d), ℝ) × DistRd d) × ℝ => ENNReal.ofReal (Real.exp (γ * p.2)) *
      ENNReal.ofReal (psi0 m K p.2 p.1.1 (markMapF D ξ m p.1.2)) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_snd))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_psi0 m K).comp (measurable_snd.prodMk
        (measurable_fst.fst.prodMk (hM.comp measurable_fst.snd)))))
  exact h.lintegral_prod_right'

/-- The metric `D_{X'_{t,x} + g_{t,x}}` on the standard white noise. -/
def dgOf (D : DistRd d → ContMetric d) (t : ℝ) (x : Rd d) (ω : ℕ → ℝ) : ContMetric d :=
  D (addFun (fineShift stdP (stdWN d) t x ω) (extendP profR_pos (prof stdP (stdWN d) (profR d) t x ω)))

omit [NeZero d] in
theorem measurable_psiL_comp {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ContMetric d} (hG : Measurable G) (ξ : ℝ)
    (m : ℕ) : Measurable fun q : Ω × ℝ => psiL ξ m (G q.1) q.2 :=
  (measurable_psiL ξ m).comp (g := fun q : ContMetric d × ℝ => psiL ξ m q.1 q.2)
    (f := fun q : Ω × ℝ => (G q.1, q.2)) ((hG.comp measurable_fst).prodMk measurable_snd)

/-- **(e)–(i)**: for some `t ≥ 0`, `x`, `K ≥ 0`: `E Λ(g_{t,x}) > 0` (standard white noise). -/
theorem exists_lintegral_lamE_pos {Q : ℝ} (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hm : 2 ≤ m)
    (hγ : 0 ≤ γ) : ∃ t : ℝ, 0 ≤ t ∧ ∃ x : Rd d, ∃ K : ℝ, 0 ≤ K ∧
      0 < ∫⁻ ω, lamE D ξ m K γ (prof stdP (stdWN d) (profR d) t x ω) ∂stdP := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hm0 : 0 < m := by omega
  obtain ⟨t, ht, x, hpos⟩ := exists_lintegral_volume_psiC_pos hD hW hξ hm
  refine ⟨t, ht, x, ?_⟩
  have hX' : Measurable (fineShift stdP (stdWN d) t x) := Field.measurable_fineShift hW t x
  have hg : Measurable (prof stdP (stdWN d) (profR d) t x) := Profile.measurable_prof (profR d) t x
  have hDg : Measurable (dgOf D t x) := hD.measurable.comp (HigherDimLQGMetric.measurable_addFun.comp
    (hX'.prodMk ((Profile.measurable_extendP profR_pos).comp hg)))
  have hgood : ∀ᵐ ω ∂stdP, IsGoodField ξ D (fineShift stdP (stdWN d) t x ω) :=
    Cube.ae_isGoodField hD stdP (Field.isLGFPlusCont_fineShift hW t x)
  have hpos' : 0 < ∫⁻ ω, volume {w : ℝ | 0 < psiC (dgOf D t x ω) m 0 1 (Real.exp (ξ * w))} ∂stdP := hpos
  -- the set `S = {(ω, u) : ψ̃_u > 0}` has positive measure
  have hS : MeasurableSet {q : (ℕ → ℝ) × ℝ | 0 < psiL ξ m (dgOf D t x q.1) q.2} :=
    measurableSet_lt measurable_const (measurable_psiL_comp hDg ξ m)
  have hA : MeasurableSet {q : (ℕ → ℝ) × ℝ | 0 < psiC (dgOf D t x q.1) m 0 1 (Real.exp (ξ * q.2))} :=
    measurableSet_lt measurable_const (measurable_psiC_comp hDg ξ m 0 1)
  have hvA : Measurable fun ω => volume {w : ℝ | 0 < psiC (dgOf D t x ω) m 0 1 (Real.exp (ξ * w))} :=
    measurable_measure_prodMk_left hA
  have hvS : Measurable fun ω => volume {u : ℝ | 0 < psiL ξ m (dgOf D t x ω) u} :=
    measurable_measure_prodMk_left hS
  have hSpos : 0 < (Measure.prod stdP volume) {q : (ℕ → ℝ) × ℝ | 0 < psiL ξ m (dgOf D t x q.1) q.2} := by
    rw [Measure.prod_apply hS]
    show 0 < ∫⁻ ω, volume {u : ℝ | 0 < psiL ξ m (dgOf D t x ω) u} ∂stdP
    rw [lintegral_pos_iff_support hvS]
    rw [lintegral_pos_iff_support hvA] at hpos'
    refine lt_of_lt_of_le hpos' (measure_mono_ae ?_)
    filter_upwards [hgood] with ω hω hωA
    exact (volume_psiL_pos hξ.le (hω.length _) hm0 (pos_iff_ne_zero.2 hωA)).ne'
  -- the cut-off `K`
  obtain ⟨K, hKpos⟩ : ∃ K : ℕ, 0 < (Measure.prod stdP volume)
      ({q : (ℕ → ℝ) × ℝ | 0 < psiL ξ m (dgOf D t x q.1) q.2} ∩ univ ×ˢ Icc (-(K : ℝ)) K) := by
    by_contra hno
    push Not at hno
    have hU : {q : (ℕ → ℝ) × ℝ | 0 < psiL ξ m (dgOf D t x q.1) q.2} ⊆
        ⋃ K : ℕ, {q : (ℕ → ℝ) × ℝ | 0 < psiL ξ m (dgOf D t x q.1) q.2} ∩ univ ×ˢ Icc (-(K : ℝ)) K := by
      intro q hq
      obtain ⟨K, hK⟩ := exists_nat_ge |q.2|
      exact mem_iUnion.2 ⟨K, hq, mem_univ _, by linarith [neg_abs_le q.2], (le_abs_self q.2).trans hK⟩
    have h0 := measure_mono_null hU (measure_iUnion_null fun K => le_antisymm (hno K) zero_le)
    exact hSpos.ne' h0
  refine ⟨K, Nat.cast_nonneg K, ?_⟩
  -- `E Λ(g) = E H(g, X')` (independence)
  have hind : IndepFun (prof stdP (stdWN d) (profR d) t x) (fineShift stdP (stdWN d) t x) stdP :=
    (Field.indepFun_fineShift_filt hW ht x (Profile.measurable_prof_filt hW (profR d) le_rfl x)).symm
  have hH := measurable_H (D := D) (ξ := ξ) (m := m) (K := (K : ℝ)) (γ := γ) hD.measurable
  have e1 : ∫⁻ ω, lamE D ξ m K γ (prof stdP (stdWN d) (profR d) t x ω) ∂stdP =
      ∫⁻ ω, (∫⁻ u, ENNReal.ofReal (Real.exp (γ * u)) * ENNReal.ofReal (psi0 m K u
        (prof stdP (stdWN d) (profR d) t x ω) (markMapF D ξ m (fineShift stdP (stdWN d) t x ω)))) ∂stdP := by
    rw [lintegral_comp_indep hg hX' hind hH, Field.map_fineShift_eq_fieldXLaw hW ht x]
    exact lintegral_congr fun ω => lamE_eq_lintegral hD.measurable _
  rw [e1]
  -- the lower bound by `e^{−γK} ∫_{[-K,K]} min(1, ψ̃)`
  set f : (ℕ → ℝ) × ℝ → ℝ≥0∞ := (univ ×ˢ Icc (-(K : ℝ)) K).indicator fun q =>
    ENNReal.ofReal (Real.exp (-(γ * K))) * min 1 (psiL ξ m (dgOf D t x q.1) q.2) with hfdef
  have hfm : Measurable f :=
    (measurable_const.mul (measurable_const.min (measurable_psiL_comp hDg ξ m))).indicator
      (MeasurableSet.univ.prod measurableSet_Icc)
  have hfpos : 0 < ∫⁻ q, f q ∂(Measure.prod stdP volume) := by
    rw [lintegral_pos_iff_support hfm]
    refine lt_of_lt_of_le hKpos (measure_mono fun q hq => ?_)
    simp only [f, Function.mem_support, indicator_of_mem hq.2, ne_eq, mul_eq_zero, not_or]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', (lt_min one_pos hq.1).ne'⟩
  refine lt_of_lt_of_le hfpos ?_
  rw [lintegral_prod _ hfm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [hgood] with ω hω
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ Icc (-(K : ℝ)) K
  · have hq : (ω, u) ∈ (univ ×ˢ Icc (-(K : ℝ)) K : Set ((ℕ → ℝ) × ℝ)) := ⟨mem_univ _, hu⟩
    rw [hfdef, indicator_of_mem hq, psi0_markMapF hξ hm0 hω]
    simp only [hu, ite_true]
    have hfin : min 1 (psiL ξ m (dgOf D t x ω) u) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    have e2 : min 1 (psiL ξ m (D (addFun (fineShift stdP (stdWN d) t x ω)
        (extendP profR_pos (prof stdP (stdWN d) (profR d) t x ω)))) u) =
        min 1 (psiL ξ m (dgOf D t x ω) u) := rfl
    rw [e2, ENNReal.ofReal_toReal hfin]
    gcongr
    have := mul_le_mul_of_nonneg_left hu.1 hγ
    linarith
  · have hq : (ω, u) ∉ (univ ×ˢ Icc (-(K : ℝ)) K : Set ((ℕ → ℝ) × ℝ)) := fun h => hu h.2
    rw [hfdef, indicator_of_notMem hq]
    exact zero_le

/-- **`c_{ψ₀} > 0`** (blueprint A §A13.8 (e)–(l)): for some cut-off `K ≥ 0`,
`cPhi (log m) γ (profLaw) (markLawF D ξ m) (psi0 m K) > 0`. -/
theorem exists_cPhi_psi0_pos {Q : ℝ} (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hQ : Real.sqrt (2 * d) < Q) (hm : 2 ≤ m) (hγ : 0 ≤ γ) :
    ∃ K : ℝ, 0 ≤ K ∧ 0 < cPhi (Real.log m) γ (profLaw d (profR d) γ) (markLawF D ξ m) (psi0 m K) := by
  obtain ⟨t, ht, x, K, hK, hpos⟩ := exists_lintegral_lamE_pos hξ hD hm hγ
  obtain ⟨C, hC, hφ⟩ := profChar_psi0 (K := K) hd hξ hD hQ (m := m) (by omega) hγ zero_le_one
  have hφ1 := hφ 1 (by norm_num)
  have h1 := lintegral_lamE_winLaw_pos ht x hpos
  have h2 := lintegral_lamE_profLaw_pos hφ1 hC one_pos (by norm_num) ht h1
  have hℓ : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  exact ⟨K, hK, cPhi_pos_of_lintegral hφ1 hγ hℓ h2⟩

end Pos

end MinkowskiContent.Positivity
