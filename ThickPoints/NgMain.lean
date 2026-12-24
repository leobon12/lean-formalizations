import ThickPoints.SkelRT1
import ThickPoints.SkelRT5
import ThickPoints.PiMain
import ThickPoints.HaField
import ThickPoints.StatementCheckBall

/-! The steps F10a, F10b and D10: the thick sets, and their traces on an affine plane, through the bands.

They are proved from: `RT1.StF8as` (size of the bands on balls) and `RT1.StF9b` (the field and its bands on a plane).
* `exists_trace`: a log field `h` on `ℝ^j` whose slopes, at all points and along all curves at once, are the lower slopes of the functions `H_n ∘ ι`.
* `trace_law`, `bands_law`: the same in terms of the laws `normLGFLaw`; no measurability of the property is needed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw)
open scoped unitInterval NNReal

namespace ThickPoints.Ng

variable {d j : ℕ}

/-- The error `C √n` is `o(n)`. -/
theorem small_sqrt (C : ℝ) : RT4.Small fun n => C * √n := by
  have h : Tendsto (fun n : ℕ => C / √(n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  refine h.congr fun n => ?_
  rw [mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]

/-- A curve of `ℝ^j` in the plane `ι(ℝ^j)`. -/
def push (ι : Space j →ᵃⁱ[ℝ] Space d) (P : Curve j) : Curve d := ⟨fun t => ι (P t), ι.continuous.comp P.continuous⟩

/-- For continuous functions the two words for the lower slope along a curve agree. -/
theorem lowCurveSlope_eq {H : ℕ → Space d → ℝ} (hH : ∀ n, Continuous (H n)) (P : Curve d) : RT4.lowCurveSlope H P = bandCurveSlope H P := by
  unfold RT4.lowCurveSlope bandCurveSlope
  congr 1
  ext n
  have hc : Continuous fun t : I => H n (P t) := (hH n).comp P.continuous
  obtain ⟨t₀, -, h0⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hmin : ∀ t, H n (P t₀) ≤ H n (P t) := fun t => h0 (mem_univ t)
  have e : height (H n) P = H n (P t₀) := le_antisymm (ciInf_le ⟨_, by rintro _ ⟨t, rfl⟩; exact hmin t⟩ t₀) (le_ciInf hmin)
  rw [e]
  refine le_antisymm (iInf_le _ t₀) (le_iInf fun t => EReal.coe_le_coe_iff.2 ?_)
  exact div_le_div_of_nonneg_right (hmin t) (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num)))

/-- **Strong form**: one log field `h` on `ℝ^j`, on the space of `W`, such that for every density, almost surely, at all points and along all curves at once, the lower slopes of `h` are those of the bands on the plane. -/
theorem exists_trace (h8 : RT1.StF8as) (h9 : RT1.StF9b) (K : Space d → ℝ) (ι : Space j →ᵃⁱ[ℝ] Space d) (hK : IsBandKernel K) (hj : 1 ≤ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ) (hM : RT1.Model K P W H) :
    ∃ h : Ω → Distribution j, IsLogField h P ∧ ∀ ρ : SmoothDensity j, ∀ᵐ ω ∂P,
      (∀ x, slope ρ (h ω) x = bandSlope (fun n z => H n z ω) (ι x)) ∧ ∀ Q : Curve j, curveSlope ρ (h ω) Q = bandCurveSlope (fun n z => H n z ω) (push ι Q) := by
  obtain ⟨h, hh, hc⟩ := h9 K ι hK hj P W H hM
  refine ⟨h, hh, fun ρ => ?_⟩
  filter_upwards [hc ρ, h8 K hK P W H hM] with ω h1 h2
  have c1 : Pi.Close ρ (h ω) (fun n x => H n (ι x) ω) 0 := fun R => by
    obtain ⟨C, hC⟩ := h1 R
    exact ⟨_, small_sqrt C, 1, fun n hn ε e1 e2 x hx => by rw [sub_zero]; exact hC n hn ε e1 e2 x hx⟩
  have c2 : ∀ R : ℝ, ∃ C : ℝ, ∀ n x, ‖x‖ ≤ R → |H n (ι x) ω| ≤ C * (n + 1) := fun R => by
    obtain ⟨R', hR'⟩ := exists_nat_ge (R + ‖ι 0‖)
    obtain ⟨C, hC⟩ := h2 R' 0
    refine ⟨C, fun n x hx => (hC n (ι x) ?_).1⟩
    have : ‖ι x - ι 0‖ = ‖x‖ := by rw [← dist_eq_norm, ι.dist_map, dist_zero_right]
    linarith [norm_le_norm_sub_add (ι x) (ι 0)]
  refine ⟨fun x => Pi.slope_eq_lowSlope c1 c2 x, fun Q => (Pi.curveSlope_eq_lowCurveSlope c1 c2 Q).trans ?_⟩
  exact lowCurveSlope_eq (H := fun n z => H n z ω) (fun n => (hM.bands n).continuous ω) (push ι Q)

/-- **Equality of the slopes.** For `ι = id` and the ball kernel it is `exists_field_of_bands`, for `Ω : Type`. -/
theorem slope_eq_bandSlope (h8 : RT1.StF8as) (h9 : RT1.StF9b) : ∀ {d j : ℕ} (K : Space d → ℝ) (ι : Space j →ᵃⁱ[ℝ] Space d), IsBandKernel K → 1 ≤ j →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), RT1.Model K P W H →
      ∃ h : Ω → Distribution j, IsLogField h P ∧ ∀ ρ : SmoothDensity j, ∀ᵐ ω ∂P, ∀ x : Space j, slope ρ (h ω) x = bandSlope (fun n z => H n z ω) (ι x) := by
  intro d j K ι hK hj Ω _ P W H hM
  obtain ⟨h, hh, h1⟩ := exists_trace h8 h9 K ι hK hj P W H hM
  exact ⟨h, hh, fun ρ => (h1 ρ).mono fun ω hω => hω.1⟩

/-- **F10a.** -/
theorem main_F10a (h8 : RT1.StF8as) (h9 : RT1.StF9b) : RT1.StF10a := by
  intro d j K ι hK hj Ω _ P W H hM
  obtain ⟨h, hh, h1⟩ := exists_trace h8 h9 K ι hK hj P W H hM
  refine ⟨h, hh, fun ρ => (h1 ρ).mono fun ω hω α x => ?_⟩
  change (α : EReal) ≤ slope ρ (h ω) x ↔ _
  rw [hω.1 x]; rfl

theorem curveSlope_addConst' (ρ : SmoothDensity d) (h : Distribution d) (c : ℝ) : curveSlope ρ (HigherDimLQGMetric.addConst h c) = curveSlope ρ h :=
  funext fun P => ST.curveSlope_addConst ρ h c P

theorem slope_addConst' (ρ : SmoothDensity d) (h : Distribution d) (c : ℝ) : slope ρ (HigherDimLQGMetric.addConst h c) = slope ρ h :=
  funext fun x => ST.slope_addConst ρ h c x

/-- **From the bands to the law of the field**, for one white noise on `ℕ → ℝ`, any kernel, any versions of the bands, with the slopes at points and along curves together. -/
theorem bands_law (h8 : RT1.StF8as) (h9 : RT1.StF9b) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hM : RT1.Model K P W H)
    {Φ : (Space d → EReal) → (Curve d → EReal) → Prop} (hΦ : ∀ᵐ ω ∂P, Φ (bandSlope fun n z => H n z ω) (bandCurveSlope fun n z => H n z ω)) (ρ : SmoothDensity d) :
    ∀ᵐ g ∂normLGFLaw d, Φ (slope ρ g) (curveSlope ρ g) := by
  obtain ⟨h, hh, h1⟩ := exists_trace h8 h9 K AffineIsometry.id hK (by omega) P W H hM
  refine (Ha.ae_every_field.{0, 0} hd hh (Φ := fun g => Φ (slope ρ g) (curveSlope ρ g)) (fun g c hg => ?_) ?_).1
  · rwa [slope_addConst', curveSlope_addConst'] at hg
  · filter_upwards [h1 ρ, hΦ] with ω h2 h3
    have e1 : slope ρ (h ω) = bandSlope fun n z => H n z ω := funext h2.1
    have e2 : curveSlope ρ (h ω) = bandCurveSlope fun n z => H n z ω := funext h2.2
    rwa [e1, e2]

/-- **Traces in terms of laws**: the slopes of the field of `ℝ^d` on an affine plane, at points and along curves, have every almost sure property of the slopes of the field of `ℝ^j`. -/
theorem trace_law (h8 : RT1.StF8as) (h9 : RT1.StF9b) (ι : Space j →ᵃⁱ[ℝ] Space d) (ρ : SmoothDensity d) (ρ' : SmoothDensity j) (hj : 2 ≤ j) (hjd : j ≤ d)
    {Φ : (Space j → EReal) → (Curve j → EReal) → Prop} (hΦ : ∀ᵐ g ∂normLGFLaw j, Φ (slope ρ' g) (curveSlope ρ' g)) :
    ∀ᵐ g ∂normLGFLaw d, Φ (fun x => slope ρ g (ι x)) (fun Q => curveSlope ρ g (push ι Q)) := by
  have : NeZero d := ⟨by omega⟩
  have hK : IsBandKernel (ballKernel d) := ST.isBandKernel_ballKernel
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  have hM : RT1.Model (ballKernel d) _ W H := ⟨hW, hH⟩
  obtain ⟨h, hh, h1⟩ := exists_trace h8 h9 _ ι hK (by omega) _ W H hM
  refine bands_law h8 h9 (hj.trans hjd) hK hM (Φ := fun s c => Φ (fun x => s (ι x)) fun Q => c (push ι Q)) ?_ ρ
  have h2 := ST.ae_field hj (Φ := fun g => Φ (slope ρ' g) (curveSlope ρ' g)) (fun g c hg => by rwa [slope_addConst', curveSlope_addConst'] at hg) hΦ hh
  filter_upwards [h1 ρ', h2] with ω h3 h4
  have e1 : slope ρ' (h ω) = fun x => bandSlope (fun n z => H n z ω) (ι x) := funext h3.1
  have e2 : curveSlope ρ' (h ω) = fun Q => bandCurveSlope (fun n z => H n z ω) (push ι Q) := funext h3.2
  rwa [e1, e2] at h4

/-- **F10b.** -/
theorem main_F10b (h8 : RT1.StF8as) (h9 : RT1.StF9b) : RT1.StF10b := by
  intro d j ι ρ ρ' hj hjd Φ hΦ
  exact trace_law h8 h9 ι ρ ρ' hj hjd (Φ := fun s _ => Φ fun α => {x | (α : EReal) ≤ s x}) hΦ

/-- **D10.** -/
theorem main_D10 (h8 : RT1.StF8as) (h9 : RT1.StF9b) : RT5.StD10 := by
  intro d hd Φ hΦ ρ
  have : NeZero d := ⟨by omega⟩
  have hK : IsBandKernel (ballKernel d) := ST.isBandKernel_ballKernel
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  exact bands_law h8 h9 hd hK ⟨hW, hH⟩ (Φ := fun s _ => Φ s) (hΦ _ W H hW hH) ρ

end ThickPoints.Ng
