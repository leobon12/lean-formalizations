import AlmostSureLFPP.SkelB6
import AlmostSureLFPP.Fat0Main
import AlmostSureLFPP.SlfMain
import StrongConfluence.SucProb
import StrongConfluence.PlaneCoord
import StrongConfluence.StatementCheckCanonical

/-!
# Step B11: contact with one constant in infinitely many shells `A_{4^j}(0)`

* `sInf_of_exp`: for every assignment with (M1) to (M3) of `StrongConfluence` and the rule for constants, every `d ≥ 2`. The success of `A_r(0)` has a probability `p(C)` which does not depend on `r`, `p(C) → 1` (`Suc.exists_const`); J16
  gives infinitely many `j` with probability `≥ p(C)`; countably many `C`.
* `main_two`: `StB11 2`, for every real `q`.
* `main_ch`: B11 in every dimension when `q` is the charge (`IsCh`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addConst)
open StrongConfluence (IsExponentialMetric PinDensity Dist)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Shl
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Success of a shell is contact -/

/-- Success in the open shell gives contact in the larger buffer. -/
theorem contact_of_shSucc {F : ExtMetric (Space d)} {z : Space d} {r C : ℝ} (hr : 0 < r) (h : StrongConfluence.Tkt.ShSucc F z r 1 2 C) : Contact F z r (C / 2) := by
  have e1 : r * (1 : ℝ) = r := mul_one r
  have e2 : r * 2 = 2 * r := mul_comm r 2
  have hS : StrongConfluence.Nrm.cshl z r 1 2 = Skel.shl z r := by rw [StrongConfluence.Nrm.cshl, Skel.shl, e1, e2]
  have hU : StrongConfluence.Nrm.shl z r 1 2 ⊆ buf z r := fun x hx =>
    ⟨fun i => (hx.1 i).trans (by linarith), fun h' => hx.2 fun i => (h' i).trans (by linarith)⟩
  have hc : ∀ {P : ℝ → Space d} {a b : ℝ}, IsArm F z r P a b → StrongConfluence.Tkt.IsCrossing F (StrongConfluence.Nrm.cshl z r 1 2) (HigherDimLQGMetric.DGZ.lsph z (r * 1)) (HigherDimLQGMetric.DGZ.lsph z (r * 2)) P a b :=
    fun hP => ⟨hP.curve, hP.finite, hS ▸ hP.mapsTo, e1.symm ▸ hP.left, e2.symm ▸ hP.right⟩
  intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
  refine le_trans ?_ (h P₁ a₁ b₁ P₂ a₂ b₂ (hc h₁) (hc h₂))
  set U := StrongConfluence.Nrm.shl z r 1 2
  have h3 : intSetDist F (buf z r) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂) ≤ intSetDist F (buf z r) (tr P₁ a₁ b₁ ∩ U) (tr P₂ a₂ b₂ ∩ U) :=
    (intSetDist_mono_left F _ _ inter_subset_left).trans (intSetDist_mono_right F _ _ inter_subset_left)
  exact h3.trans (iInf₂_mono fun x _ => iInf₂_mono fun y _ => StrongConfluence.Tkt.intDist_anti hU x y)

/-! ### Exponential metrics -/

/-- **B11 for exponential metrics.** -/
theorem sInf_of_exp (hd : 2 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {ρ : PinDensity (Space d)} {D : Distribution d → LSCMetric (Space d)} (hD : IsExponentialMetric ξ q ρ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    (hc : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : Space d), D (addConst (h ω) c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D (h ω) (x, y)) :
    ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric := by
  have hf : AllChargeCovariance.IsWholeSpaceField h P := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 hh.1
  -- the normal form of `D` is `D` itself
  have hn : ∀ᵐ ω ∂P, StrongConfluence.Nrm.nrm ξ ρ D (h ω) = D (h ω) := by
    filter_upwards [hc] with ω hω
    refine StrongConfluence.Nrm.lsc_ext fun ⟨x, y⟩ => ?_
    have h1 : D (StrongConfluence.Lfp.repin ρ (h ω)) (x, y) = _ := hω (-(h ω ρ.toFun)) x y
    rw [StrongConfluence.Nrm.nrm_apply, h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  -- for every `n` a constant with failure probability `≤ 1/(n+1)` in infinitely many shells
  have key : ∀ n : ℕ, ∃ K : ℝ, P {ω | ∃ᶠ j : ℕ in atTop, StrongConfluence.Tkt.ShSucc (StrongConfluence.Nrm.nrm ξ ρ D (h ω)).toExtMetric 0 (4 ^ j) 1 2 K}ᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hp1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨K, -, hK⟩ := StrongConfluence.Suc.exists_const hd hξ hD (a := 1) (b := 2) one_pos one_lt_two (by norm_num) (p := 1 - 1 / ((n : ℝ) + 1)) (by linarith)
    refine ⟨K, ?_⟩
    have h1 := Fat0.main P (fun j _ => {ω | StrongConfluence.Tkt.ShSucc (StrongConfluence.Nrm.nrm ξ ρ D (h ω)).toExtMetric 0 (4 ^ j) 1 2 K}) (ENNReal.ofReal (1 / ((n : ℝ) + 1))) (fun _ => antitone_const) fun _ => Eventually.of_forall fun j => by
      rw [prob_compl_eq_one_sub₀ (StrongConfluence.Suc.nullMeasurable_field hd hD hf 0 _ 1 2 K), StrongConfluence.Suc.prob_shSucc hd hD hf 0 (by positivity) 1 2 K]
      refine (tsub_le_tsub_left (hK K le_rfl) 1).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]
    have e : {ω | ∃ᶠ j : ℕ in atTop, StrongConfluence.Tkt.ShSucc (StrongConfluence.Nrm.nrm ξ ρ D (h ω)).toExtMetric 0 (4 ^ j) 1 2 K} =
        {ω | ∀ _ : ℕ, ∃ᶠ j : ℕ in atTop, ω ∈ {ω | StrongConfluence.Tkt.ShSucc (StrongConfluence.Nrm.nrm ξ ρ D (h ω)).toExtMetric 0 (4 ^ j) 1 2 K}} := Set.ext fun ω => ⟨fun h _ => h, fun h => h 0⟩
    rw [e]; exact h1
  choose K hK using key
  have h2 : ∀ᵐ ω ∂P, ∃ n : ℕ, ∃ᶠ j : ℕ in atTop, StrongConfluence.Tkt.ShSucc (StrongConfluence.Nrm.nrm ξ ρ D (h ω)).toExtMetric 0 (4 ^ j) 1 2 (K n) := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ fun n => (measure_mono (show {ω | ∃ n : ℕ, ∃ᶠ j : ℕ in atTop, StrongConfluence.Tkt.ShSucc (StrongConfluence.Nrm.nrm ξ ρ D (h ω)).toExtMetric 0 (4 ^ j) 1 2 (K n)}ᶜ ⊆ _ from fun ω hω h' => hω ⟨n, h'⟩)).trans (hK n)) bot_le
    have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at h
  filter_upwards [h2, hn] with ω ⟨n, hω⟩ e
  rw [e] at hω
  exact ⟨K n / 2, hω.mono fun j hj => contact_of_shSucc (by positivity) hj⟩

/-! ### The plane, every `q` -/

theorem ofPlane_eq_carry (D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric) : ofPlane D = StrongConfluence.Plane.carry StrongConfluence.Plane.toSpace fun g => LSCMetric.ofPlanar (D g) := rfl

/-- The library's `canonical_isExponentialMetric_plane` without its hypothesis that `q` is the exponent of the crossings (its proof does not use it). -/
theorem exp_plane {ξ : Ioi (0 : ℝ)} {q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ξ q D) (ρ : PinDensity ℂ) :
    IsExponentialMetric (E := ℂ) ξ q ρ fun g => LSCMetric.ofPlanar (D g) := by
  open StrongConfluence StrongConfluence.Plane AllChargeCovariance in
  have hL : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → LQGMetric.DistC}, IsPinnedField ρ h P → LQGMetric.IsWholePlaneGFF h P := fun hh => (ST.isWholeSpaceField_iff_GFF _ _).1 hh.field
  refine ⟨fun P _ h hh => ((Lm2.measurable_ofPlanar.comp hD.1).comp (hL hh).measurable).aemeasurable, fun P _ h hh => ae_length hD P (isGFFPlusCont (hL hh)), fun P _ h hh => ?_,
    fun P _ h hh => Lm2.ae_oneFiniteComponent_plane hD P h (isGFFPlusCont (hL hh)), fun P _ h hh c => ?_, fun P _ h hh f => ?_, fun P _ h hh z r hr => ?_⟩
  · filter_upwards [ae_curves hD P (isGFFPlusCont (hL hh))] with ω hω γ a b hγ _ using hω γ a b hγ
  · filter_upwards [ae_const hD P (isGFFPlusCont (hL hh))] with ω hω x y using hω c x y
  · filter_upwards [ae_smooth hD P (isGFFPlusCont (hL hh))] with ω hω x y using hω ⟨f, f.contDiff.continuous⟩ x y
  · have hm : Measurable fun ω => similar (E := ℂ) hr z (h ω) ρ.toFun := by
      simp only [similar_eq_plane]
      exact ST.measurable_cylinder_iff.1 ((hL hh).affineComp hr z).measurable ρ.toFun
    filter_upwards [ae_scaling hD P (hL hh) z hr hm] with ω h1 u v
    have h2 := h1 u v
    rw [← similar_eq_plane hr] at h2
    exact h2

/-- **B11 for `d = 2`**, every real `q`. -/
theorem main_two : StB11 2 := by
  intro hd ψ q D hD Ω _ P _ h hh
  cases hD with
  | higher _ h3 => omega
  | @plane hψ D hD =>
    obtain ⟨ρ⟩ := StrongConfluence.Pin.nonempty_pin 2
    have hA := StrongConfluence.Plane.measurePreserving_toSpace
    have hE := StrongConfluence.Plane.isExponentialMetric_carry hA (exp_plane hD (StrongConfluence.Plane.pushPin StrongConfluence.Plane.measurePreserving_toSpace_symm ρ))
    rw [← ofPlane_eq_carry] at hE
    refine sInf_of_exp hd hψ hE P h hh ?_
    filter_upwards [StrongConfluence.Plane.ae_const hD P (ST.isGFFPlusCont_toPlane hh)] with ω hω c x y
    have h1 := hω c (planeIso.symm x) (planeIso.symm y)
    rw [← Slf.toPlane_addConst] at h1
    exact h1

/-! ### Dimension `d ≥ 3` -/

/-- **B11 for `d ≥ 3` at the charge of the library**, every sign. -/
theorem higher (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : AllChargeCovariance.IsStrongMetric ψ (AllChargeCovariance.setCharge K ψ) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric := by
  obtain ⟨ρ⟩ := StrongConfluence.Pin.nonempty_pin d
  exact sInf_of_exp (by omega) hψ (StrongConfluence.Can.isExponentialMetric hd K hψ hD ρ) P h hh (hD.strong.addConst P h (ST.isLGFPlusCont_of_normalized hh))

/-- the statement B11 with the hypothesis that `q` is the charge -/
def StB11c (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d),
  IsNormalizedLGF h P → ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric

/-- **B11 at the charge, `d ≥ 2`, every sign.** -/
theorem main_ch (d : ℕ) : StB11c d := by
  intro hd ψ q D hc hD Ω _ P _ h hh
  rcases hc with ⟨h3, hc⟩ | ⟨rfl, -⟩
  · obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
    cases hD with
    | plane _ _ => omega
    | higher hψ _ hD => exact higher h3 K hψ (hc K ▸ hD) P h hh
  · exact main_two hd ψ q D hD P h hh

end AlmostSureLFPP.Shl
