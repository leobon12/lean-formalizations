import AlmostSureLFPP.DirCrit
import AlmostSureLFPP.NzrMetric
import AlmostSureLFPP.NzrFinite
import AlmostSureLFPP.SkelVocB
import NonposCharge.Proofs.S15AtoLine

/-!
# J20, eighth part: Weyl scaling for all continuous functions at once, and the removal of the shift

* `ae_weyl`: almost surely `D_{h+f} = e^{ψf}·D_h` for all continuous `f`, in dimension 2 and in dimension `d ≥ 3`.
* `expWeight_shift`: `e^{ψf}·D = e^{ψc} e^{ψ(f-c)}·D`.
* `epi_perturb`, `lsc_perturb`: a factor between `e^{-η}` and `e^{η}`, `η → 0`, does not change a limit in the lsc topology.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont)
open scoped ENNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-! ### The plane -/

/-- `g + f` in the coordinates of `ℂ` -/
theorem toPlane_addFun (g : Distribution 2) (f : C(Space 2, ℝ)) : toPlane (addFun g f) = LQGMetric.addFun (toPlane g) (f.comp ⟨planeIso, planeIso.continuous⟩) := by
  ext χ
  change g (pushTest χ) + ofCont f (pushTest χ) = g (pushTest χ) + LQGMetric.ofCont (f.comp ⟨planeIso, planeIso.continuous⟩) χ
  congr 1
  change (Distribution.ofFun ⊤ (f : Space 2 → ℝ) volume ⊤) (pushTest χ) = (Distribution.ofFun ⊤ (fun z : ℂ => f (planeIso z)) volume ⊤) χ
  have h1 : LocallyIntegrable (fun z : ℂ => f (planeIso z)) := (f.continuous.comp planeIso.continuous).locallyIntegrable
  rw [Distribution.ofFun_apply (f.continuous.locallyIntegrable.locallyIntegrableOn _), Distribution.ofFun_apply (h1.locallyIntegrableOn _), ← ST.integral_planeIso]
  simp only [ST.pushTest_apply, planeIso.symm_apply_apply]

/-- The planar action of `e^{ψf}` (unit speed curves) is the action of the text, if `D`-convergence implies Euclidean convergence. -/
theorem weylScale_eq {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} {g : Distribution 2} (hM : Continuous (SupercriticalConformalCovariance.Domain.forget (D (toPlane g)))) (ψ : ℝ) (f : C(Space 2, ℝ)) (x y : Space 2) :
    SupercriticalLQGUniqueness.weylScale ψ (f.comp ⟨planeIso, planeIso.continuous⟩) (D (toPlane g)) (planeIso.symm x, planeIso.symm y) = expWeight ψ f (ofPlane D g) (x, y) := by
  have hw : Continuous ((fun z => Real.exp (ψ * f z)) ∘ (ofPlane D g).toExtMetric.val) :=
    Real.continuous_exp.comp (continuous_const.mul (f.continuous.comp (Nzr.continuous_val_ofPlane hM)))
  let e : (ofPlane D g).toExtMetric.Space → (D (toPlane g)).Space := planeIso.symm
  let e' : (D (toPlane g)).Space → (ofPlane D g).toExtMetric.Space := planeIso
  have he : Isometry e := fun a b => rfl
  have hee : ∀ z, e (e' z) = z := planeIso.symm_apply_apply
  have he' : Isometry e' := fun a b => by rw [← he.edist_eq, hee, hee]
  unfold expWeight
  rw [weyl_eq_weightedDistOn _ hw fun _ => Real.exp_pos _, ExtMetric.weightedDistOn_eq_iInf_unitSpeed _ _ _ hw.continuousOn fun _ _ => Real.exp_pos _]
  apply le_antisymm
  · refine le_iInf fun L => le_iInf fun P => le_iInf fun hL => le_iInf fun hc => le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
    refine iInf_le_of_le (e ∘ P) <| iInf_le_of_le L <| iInf_le_of_le (show (D (toPlane g)).IsCurve (e ∘ P) 0 L from ⟨hL, he.continuous.comp_continuousOn hc⟩) <| iInf_le_of_le hu <|
      iInf_le_of_le (congrArg planeIso.symm h0) <| iInf_le_of_le (congrArg planeIso.symm h1) (le_of_eq ?_)
    refine lintegral_congr fun t => ?_
    have h2 : planeIso (e (P t)) = (ofPlane D g).toExtMetric.val (P t) := planeIso.apply_symm_apply _
    exact congrArg (fun z => ENNReal.ofReal (Real.exp (ψ * f z))) h2
  · unfold SupercriticalLQGUniqueness.weylScale
    refine le_iInf fun P => le_iInf fun L => le_iInf fun hc => le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => ?_
    have hu' : HasUnitSpeedOn (e ∘ e' ∘ P) (Icc 0 L) := by
      have : e ∘ e' ∘ P = P := funext fun t => hee _
      rw [this]; exact hu
    exact iInf_le_of_le L <| iInf_le_of_le (e' ∘ P) <| iInf_le_of_le hc.1 <| iInf_le_of_le (he'.continuous.comp_continuousOn hc.2) <| iInf_le_of_le hu' <|
      iInf_le_of_le ((congrArg planeIso h0).trans (planeIso.apply_symm_apply x)) <| iInf_le_of_le ((congrArg planeIso h1).trans (planeIso.apply_symm_apply y)) <|
      iInf_le_of_le (fun t _ => ⟨planeIso (P t), mem_univ _, rfl⟩) le_rfl

/-! ### Both dimensions -/

/-- **Weyl scaling for all continuous `f` on one event.** -/
theorem ae_weyl {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ (f : C(Space d, ℝ)) (p : Space d × Space d), D (addFun (h ω) f) p = expWeight ψ f (D (h ω)) p := by
  cases hD with
  | plane hψ hD =>
    filter_upwards [SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P _ (ST.isGFFPlusCont_toPlane hh)] with ω hω f p
    have h1 := congrFun (hω.2.2 (f.comp ⟨planeIso, planeIso.continuous⟩)) (planeIso.symm p.1, planeIso.symm p.2)
    rw [← weylScale_eq hω.1 ψ f p.1 p.2]
    refine Eq.trans ?_ h1.symm
    rw [← toPlane_addFun]; rfl
  | higher hψ hd hD => exact (hD.strong.weyl P h (ST.isLGFPlusCont_of_normalized hh)).mono fun ω hω f p => hω f p.1 p.2

theorem pos_of_isLQGMetric {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : 0 < ψ := by
  cases hD with
  | plane hψ _ => exact hψ
  | higher hψ _ _ => exact hψ

/-- `e^{ψf}·D = e^{ψc} (e^{ψ(f-c)}·D)` -/
theorem expWeight_shift (ψ c : ℝ) (f : C(Space d, ℝ)) (D : LSCMetric (Space d)) (p : Space d × Space d) :
    expWeight ψ f D p = ENNReal.ofReal (Real.exp (ψ * c)) * expWeight ψ (f - ContinuousMap.const (Space d) c) D p := by
  have e : ∀ x, Real.exp (ψ * f x) = Real.exp (ψ * c) * Real.exp (ψ * (f - ContinuousMap.const (Space d) c) x) := fun x => by
    rw [← Real.exp_add]; congr 1; change _ = ψ * c + ψ * (f x - c); ring
  refine le_antisymm (weyl_le_mul _ (Real.exp_pos _) (fun x => (e x).le) p) ?_
  have h1 := weyl_le_mul D.toExtMetric (w := fun x => Real.exp (ψ * f x)) (w' := fun x => Real.exp (ψ * (f - ContinuousMap.const (Space d) c) x)) (Real.exp_pos (-(ψ * c))) (fun x => by
    rw [e x, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]) p
  refine (mul_le_mul_right h1 (ENNReal.ofReal (Real.exp (ψ * c)))).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]; rfl

/-! ### Factors close to `1` -/

theorem le_of_exp_mul {a b : ℝ≥0∞} (h : ∀ η : ℝ, 0 < η → a ≤ ENNReal.ofReal (Real.exp η) * b) : a ≤ b := by
  have h0 : Continuous fun η : ℝ => ENNReal.ofReal (Real.exp η) := ENNReal.continuous_ofReal.comp Real.continuous_exp
  have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp η) * b) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp 0) * b)) :=
    ENNReal.Tendsto.mul_const ((h0.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
  exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun η hη => h η hη)

theorem liminf_le_of_exp {u v : ℕ → ℝ≥0∞} (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal (Real.exp η) * v n) : liminf u atTop ≤ liminf v atTop :=
  le_of_exp_mul fun η hη => (liminf_le_liminf (h η hη)).trans (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).le

theorem limsup_le_of_exp {u v : ℕ → ℝ≥0∞} (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal (Real.exp η) * v n) : limsup u atTop ≤ limsup v atTop :=
  le_of_exp_mul fun η hη => (limsup_le_limsup (h η hη)).trans (ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top).le

/-- the same limits, up to the factor `K` -/
def Near {ι : Type*} (l : Filter ι) (K : ℝ≥0∞) (T T' : ι → Space d × Space d → ℝ≥0∞) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ p, T i p ≤ ENNReal.ofReal (Real.exp η) * (K * T' i p) ∧ K * T' i p ≤ ENNReal.ofReal (Real.exp η) * T i p

theorem epi_perturb {K : ℝ≥0∞} (hK : K ≠ ∞) {T T' : ℕ → Space d × Space d → ℝ≥0∞} {D : Space d × Space d → ℝ≥0∞} (hT : Near atTop K T T') (h : Assembly.EpiConverges T' D) :
    Assembly.EpiConverges T fun p => K * D p := by
  refine ⟨fun z x hz => ?_, fun x => ?_⟩
  · refine le_trans ?_ (liminf_le_of_exp (u := fun n => K * T' n (z n)) fun η hη => (hT η hη).mono fun n hn => (hn (z n)).2)
    rw [ENNReal.liminf_const_mul_of_ne_top hK]
    exact mul_le_mul_right (h.1 z x hz) K
  · obtain ⟨z, hz, hl⟩ := h.2 x
    have h1 : Tendsto (fun n => K * T' n (z n)) atTop (𝓝 (K * D x)) := ENNReal.Tendsto.const_mul hl (Or.inr hK)
    refine ⟨z, hz, tendsto_of_le_liminf_of_limsup_le ?_ ?_⟩
    · change K * D x ≤ _; rw [← h1.liminf_eq]; exact liminf_le_of_exp fun η hη => (hT η hη).mono fun n hn => (hn (z n)).2
    · change _ ≤ K * D x; rw [← h1.limsup_eq]; exact limsup_le_of_exp fun η hη => (hT η hη).mono fun n hn => (hn (z n)).1

theorem lsc_iff_epi {T : Scale → Space d × Space d → ℝ≥0∞} {D : Space d × Space d → ℝ≥0∞} : LscConverges T D ↔ ∀ s : ℕ → Scale, Tendsto s atTop Assembly.smallScales → Assembly.EpiConverges (fun n => T (s n)) D := by
  constructor
  · intro h s hs
    have hs' := ST.tendsto_smallScales.1 hs
    refine ⟨fun z x hz => h.lower s hs' x.1 x.2 _ _ hz.fst_nhds hz.snd_nhds, fun x => ?_⟩
    obtain ⟨xs, ys, hx, hy, hl⟩ := h.recovery s hs' x.1 x.2
    exact ⟨fun n => (xs n, ys n), hx.prodMk_nhds hy, hl⟩
  · intro h
    refine ⟨fun s hs x y xs ys hx hy => (h s (ST.tendsto_smallScales.2 hs)).1 (fun n => (xs n, ys n)) (x, y) (hx.prodMk_nhds hy), fun s hs x y => ?_⟩
    obtain ⟨z, hz, hl⟩ := (h s (ST.tendsto_smallScales.2 hs)).2 (x, y)
    exact ⟨fun n => (z n).1, fun n => (z n).2, hz.fst_nhds, hz.snd_nhds, hl⟩

theorem lsc_perturb {K : ℝ≥0∞} (hK : K ≠ ∞) {T T' : Scale → Space d × Space d → ℝ≥0∞} {D : Space d × Space d → ℝ≥0∞} (hT : Near Assembly.smallScales K T T') (h : LscConverges T' D) :
    LscConverges T fun p => K * D p :=
  lsc_iff_epi.2 fun s hs => epi_perturb hK (fun η hη => hs.eventually (hT η hη)) (lsc_iff_epi.1 h s hs)

/-- **the shift**: `φ + f` against `φ' = φ + (g_ε - c)`, `g_ε → f` uniformly -/
theorem near_shift {ι : Type*} {l : Filter ι} {ψ c : ℝ} (hψ : 0 < ψ) (φ : ι → C(Space d, ℝ)) (f : C(Space d, ℝ)) (g : ι → C(Space d, ℝ)) (hg : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ x, |g i x - f x| ≤ η) :
    Near l (ENNReal.ofReal (Real.exp (ψ * c))) (fun i p => lfppDist ψ (φ i + f : C(Space d, ℝ)) p) (fun i p => lfppDist ψ (φ i + (g i - ContinuousMap.const _ c) : C(Space d, ℝ)) p) := by
  intro η hη
  filter_upwards [hg (η / ψ) (by positivity)] with i hi p
  have h1 : ∀ x, |ψ * g i x - ψ * f x| ≤ η := fun x => by
    rw [← mul_sub, abs_mul, abs_of_pos hψ]
    exact (mul_le_mul_of_nonneg_left (hi x) hψ.le).trans (mul_div_cancel₀ _ hψ.ne').le
  have e : ∀ x, (φ i + (g i - ContinuousMap.const (Space d) c)) x = φ i x + (g i x - c) := fun x => rfl
  have e' : ∀ x, (φ i + f) x = φ i x + f x := fun x => rfl
  constructor
  · have h2 := Nzr.weightedDistanceIn_le_mul (ψ := ψ) (η := η + ψ * c) (f := (φ i + f : C(Space d, ℝ))) (g := (φ i + (g i - ContinuousMap.const (Space d) c) : C(Space d, ℝ))) (U := univ) (fun x _ => by
      rw [e, e']; have := (abs_le.1 (h1 x)).1; linarith) p.1 p.2
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc] at h2
    exact h2
  · have h2 := Nzr.weightedDistanceIn_le_mul (ψ := ψ) (η := η - ψ * c) (f := (φ i + (g i - ContinuousMap.const (Space d) c) : C(Space d, ℝ))) (g := (φ i + f : C(Space d, ℝ))) (U := univ) (fun x _ => by
      rw [e, e']; have := (abs_le.1 (h1 x)).2; linarith) p.1 p.2
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_sub_cancel]; rfl

end AlmostSureLFPP.Dir
