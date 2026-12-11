import MinkowskiContent.Profile.Defs
import MinkowskiContent.Field.Filtration

/-!
# Measurability and locality of the profiles (blueprint C §C.12.P (P1); packet MC-5)

* Joint measurability in `(x, ω)` of the profile `g_{t,x}`, the band increment `B_L(t,x)`, the window `g^{[L]}_{t,x}` and the
  past `R_{t,L,x}` (as `C(U, ℝ)`-valued maps; `measurable_prof_uncurry`, …).
* **Adaptedness**: `g_{t,x}` is `𝓕_{t'}`-measurable for `t ≤ t'` (`measurable_prof_filt`), the past `R_{t,L,x}` is
  `𝓕_{t−L}`-measurable (`measurable_pastProf_filt`); `𝓕_t = MinkowskiContent.Field.filt P W t` (MA-1).
* **Locality of the window** (`measurable_winPair_wnsSigma`): for `s, L ≥ 0`, `0 ≤ ρ`, `ρ + 1 ≤ R`, the pair
  `(B_L(s+L, x), g^{[L]}_{s+L,x})` is measurable for `𝒢_s(B(x, R e^{-s})) = wnsSigma P W (B(x, R e^{-s})) (e^{-s})`
  (the noise of scales `(e^{-s-L}, e^{-s})` near `x`).
* `wnsSigma_mono_scale`: `𝒢(S', b') ≤ 𝒢(S, b)` for `S' ⊆ S`, `b' ≤ b`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma wnsSigma0 wnsNoiseSpace wnsComplete)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt measurable_bandField)

namespace MinkowskiContent.Profile

variable {d : ℕ}

section Noise

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `𝒢(S', b') ≤ 𝒢(S, b)` for `S' ⊆ S`, `b' ≤ b`. -/
theorem wnsSigma_mono_scale {S S' : Set (Rd d)} (hS : S' ⊆ S) {b b' : ℝ} (hb : b' ≤ b) :
    wnsSigma P W S' b' ≤ wnsSigma P W S b := by
  have hincl : wnsNoiseSpace (d := d) S' b' ⊆ wnsNoiseSpace S b := fun f hf => by
    filter_upwards [show ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p ∉ Ioo 0 b' ×ˢ S' →
        (f : ℝ × Rd d → ℝ) p = 0 from hf] with p hp hpn
    refine hp fun h => hpn (mem_prod.2 ⟨⟨(mem_prod.1 h).1.1, lt_of_lt_of_le (mem_prod.1 h).1.2 hb⟩,
      hS (mem_prod.1 h).2⟩)
  have h : Measurable[wnsSigma0 W S b] (fun ω (g : wnsNoiseSpace (d := d) S b) => W g ω) :=
    comap_measurable _
  have hres : Measurable fun (F : wnsNoiseSpace (d := d) S b → ℝ) (f : wnsNoiseSpace (d := d) S' b') =>
      F ⟨f, hincl f.2⟩ :=
    Measurable.of_eval fun f => measurable_pi_apply _
  exact MinkowskiContent.Field.wnsComplete_mono (hres.comp h).comap_le

end Noise

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Joint measurability -/

/-- The band field at a fixed time is jointly measurable in `(x, ω)` (no hypothesis on `W`). -/
theorem measurable_bandField_uncurry (t : ℝ) :
    Measurable fun q : Rd d × Ω => bandField P W t q.1 q.2 :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω => (MinkowskiContent.Field.continuous_bandField ω).comp (continuous_const.prodMk continuous_id))
    fun x => measurable_bandField t x

theorem measurable_bandField_affine_uncurry (t : ℝ) (v : Rd d) :
    Measurable fun q : Rd d × Ω => bandField P W t (q.1 + v) q.2 :=
  (measurable_bandField_uncurry t).comp ((measurable_fst.add_const v).prodMk measurable_snd)

theorem measurable_prof_uncurry (ρ t : ℝ) : Measurable fun q : Rd d × Ω => prof P W ρ t q.1 q.2 :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    (measurable_bandField_affine_uncurry t _).sub (measurable_bandField_uncurry t)

theorem measurable_prof (ρ t : ℝ) (x : Rd d) : Measurable (prof P W ρ t x) :=
  (measurable_prof_uncurry ρ t).comp (measurable_const.prodMk measurable_id)

theorem measurable_winIncr_uncurry (L t : ℝ) : Measurable fun q : Rd d × Ω => winIncr P W L t q.1 q.2 :=
  (measurable_bandField_uncurry t).sub (measurable_bandField_uncurry (t - L))

theorem measurable_winIncr (L t : ℝ) (x : Rd d) : Measurable (winIncr P W L t x) :=
  (measurable_bandField t x).sub (measurable_bandField (t - L) x)

theorem measurable_winProf_uncurry (ρ L t : ℝ) : Measurable fun q : Rd d × Ω => winProf P W ρ L t q.1 q.2 :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    ((measurable_bandField_affine_uncurry t _).sub (measurable_bandField_affine_uncurry (t - L) _)).sub
      (measurable_winIncr_uncurry L t)

theorem measurable_winProf (ρ L t : ℝ) (x : Rd d) : Measurable (winProf P W ρ L t x) :=
  (measurable_winProf_uncurry ρ L t).comp (measurable_const.prodMk measurable_id)

theorem measurable_pastProf_uncurry (ρ L t : ℝ) : Measurable fun q : Rd d × Ω => pastProf P W ρ L t q.1 q.2 :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    (measurable_bandField_affine_uncurry (t - L) _).sub (measurable_bandField_uncurry (t - L))

theorem measurable_pastProf (ρ L t : ℝ) (x : Rd d) : Measurable (pastProf P W ρ L t x) :=
  (measurable_pastProf_uncurry ρ L t).comp (measurable_const.prodMk measurable_id)

/-! ## Adaptedness -/

/-- **`g_{t,x}` is `𝓕_{t'}`-measurable** (`t ≤ t'`). -/
theorem measurable_prof_filt (hW : IsWhiteNoise P W) (ρ : ℝ) {t t' : ℝ} (htt : t ≤ t') (x : Rd d) :
    Measurable[filt P W t'] (prof P W ρ t x) :=
  (@ContinuousMap.measurable_iff_eval (PBall d ρ) ℝ _ _ _ _ _ _ _ _ Ω (filt P W t') (prof P W ρ t x)).2
    fun _ => (MinkowskiContent.Field.measurable_bandField_filt hW htt _).sub
      (MinkowskiContent.Field.measurable_bandField_filt hW htt x)

/-- **The past `R_{t,L,x}` is `𝓕_{t'}`-measurable** for `t − L ≤ t'`. -/
theorem measurable_pastProf_filt (hW : IsWhiteNoise P W) (ρ : ℝ) {L t t' : ℝ} (htt : t - L ≤ t') (x : Rd d) :
    Measurable[filt P W t'] (pastProf P W ρ L t x) :=
  (@ContinuousMap.measurable_iff_eval (PBall d ρ) ℝ _ _ _ _ _ _ _ _ Ω (filt P W t') (pastProf P W ρ L t x)).2
    fun _ => (MinkowskiContent.Field.measurable_bandField_filt hW htt _).sub
      (MinkowskiContent.Field.measurable_bandField_filt hW htt x)

/-- The window pair `(B_L(t, x), g^{[L]}_{t,x})` is `𝓕_{t'}`-measurable for `t ≤ t'` (`L ≥ 0`). -/
theorem measurable_winPair_filt (hW : IsWhiteNoise P W) (ρ : ℝ) {L t t' : ℝ} (hL : 0 ≤ L) (htt : t ≤ t')
    (x : Rd d) :
    Measurable[filt P W t'] fun ω => (winIncr P W L t x ω, winProf P W ρ L t x ω) := by
  have h1 : ∀ y, Measurable[filt P W t'] (winIncr P W L t y) := fun y =>
    (MinkowskiContent.Field.measurable_bandField_filt hW htt y).sub
      (MinkowskiContent.Field.measurable_bandField_filt hW (by linarith) y)
  refine Measurable.prodMk (m := filt P W t') (h1 x) ?_
  exact (@ContinuousMap.measurable_iff_eval (PBall d ρ) ℝ _ _ _ _ _ _ _ _ Ω (filt P W t')
    (winProf P W ρ L t x)).2 fun _ => (h1 _).sub (h1 x)

/-! ## Locality of the window -/

theorem ball_subset_ball_of_le {x y : Rd d} {s ρ R : ℝ} (hxy : ‖y - x‖ ≤ ρ * Real.exp (-s)) (hR : ρ + 1 ≤ R) :
    ball y (Real.exp (-s)) ⊆ ball x (R * Real.exp (-s)) := by
  intro p hp
  rw [mem_ball] at hp ⊢
  have h1 : dist y x = ‖y - x‖ := dist_eq_norm y x
  calc dist p x ≤ dist p y + dist y x := dist_triangle _ _ _
    _ < Real.exp (-s) + ρ * Real.exp (-s) := by linarith
    _ ≤ R * Real.exp (-s) := by nlinarith [Real.exp_pos (-s)]

/-- The band increment `B_L(s+L, y)` is `𝒢_s(B(x, R e^{-s}))`-measurable when `‖y − x‖ ≤ ρ e^{-s}`, `ρ + 1 ≤ R`. -/
theorem measurable_winIncr_wnsSigma (hW : IsWhiteNoise P W) {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) {x y : Rd d}
    {ρ R : ℝ} (hxy : ‖y - x‖ ≤ ρ * Real.exp (-s)) (hR : ρ + 1 ≤ R) :
    Measurable[wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))] (winIncr P W L (s + L) y) := by
  have h := MinkowskiContent.Field.measurable_bandField_sub_wnsSigma_ball hW hs (by linarith : s ≤ s + L) y
  have e : winIncr P W L (s + L) y = fun ω => bandField P W (s + L) y ω - bandField P W s y ω := by
    funext ω
    rw [winIncr, add_sub_cancel_right]
  rw [e]
  exact h.mono (wnsSigma_mono_scale (ball_subset_ball_of_le hxy hR) le_rfl) le_rfl

/-- **Locality of the window pair**: `(B_L(s+L, x), g^{[L]}_{s+L,x})` is `𝒢_s(B(x, R e^{-s}))`-measurable for
`s, L ≥ 0`, `0 ≤ ρ`, `ρ + 1 ≤ R`. -/
theorem measurable_winPair_wnsSigma (hW : IsWhiteNoise P W) {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (x : Rd d)
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : ρ + 1 ≤ R) :
    Measurable[wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))]
      fun ω => (winIncr P W L (s + L) x ω, winProf P W ρ L (s + L) x ω) := by
  have hx : Measurable[wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))] (winIncr P W L (s + L) x) :=
    measurable_winIncr_wnsSigma hW hs hL (by rw [sub_self, norm_zero]; positivity) hR
  have hy : ∀ z : PBall d ρ, Measurable[wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))]
      (winIncr P W L (s + L) (x + Real.exp (-(s + L)) • (z : Rd d))) := by
    intro z
    refine measurable_winIncr_wnsSigma hW hs hL ?_ hR
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp (-(s + L)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
    have h2 := norm_pball_le z
    calc Real.exp (-(s + L)) * ‖(z : Rd d)‖ ≤ Real.exp (-s) * ρ :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = ρ * Real.exp (-s) := mul_comm _ _
  refine Measurable.prodMk (m := wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))) hx ?_
  exact (@ContinuousMap.measurable_iff_eval (PBall d ρ) ℝ _ _ _ _ _ _ _ _ Ω
    (wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))) (winProf P W ρ L (s + L) x)).2
    fun z => (hy z).sub hx

end MinkowskiContent.Profile
