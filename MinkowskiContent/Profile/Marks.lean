import MinkowskiContent.Profile.Window
import MinkowskiContent.Field.MetricScaling

/-!
# The marks (blueprint C §C.12.M, (G*3) with marks; packet MC-5)

Fix a bounded open set `V ⊆ B(0, R₀)` (the neighbourhood of the profile box on which part A reads the field).

* `mark P W V t x`: **the mark `Z_{t,x}`** = the rescaled fine field `X'_{t,x} = X^{<e^{-t}}(e^{-t} · + x)` (MA-1's
  `fineShift`) restricted to `V`, an element of `𝒟'(V)` (HigherDimLQGMetric's `DistOn V` with its cylinder σ-algebra,
  the σ-algebra of the locality axiom (II));
* **(M1)** `measurable_mark_uncurry`: `(x, ω) ↦ Z_{t,x}(ω)` is jointly measurable;
* **(M2)** `measurable_mark_wnsSigma`: `Z_{t,x}` is `𝒢_t(B(x, R e^{-t}))`-measurable (`R₀ + 1 ≤ R`, `t ≥ 0`): the noise of
  scales `< e^{-t}` within `e^{-t}` of `x + e^{-t} V` (MA-1's finite range `fieldSigmaOn_fineShift_le`);
* **(M3)** `map_mark`: `Z_{t,x}` has the law `markLaw d V` (the law of `X|_V`) for all `t ≥ 0`, `x`; `indepFun_mark_filt`:
  `Z_{t,x}` is independent of `𝓕_t`;
* **(M4)** the window marks `winMark P W ρ V L s x = ((B_L(s+L,x), g^{[L]}_{s+L,x}), Z_{s+L,x})` satisfy (Z1)
  (`measurable_winMark_uncurry`), (Z2) at time `s` with radius `R ≥ max(ρ, R₀) + 1` (`measurable_winMark_wnsSigma`) and
  (Z3) with the law `winMarkLaw d ρ V L = refPairLaw d ρ L ⊗ markLaw d V` (`map_winMark`);
* **(G*3) with marks**: `lintegral_tilt_winMarkLaw`: `∫ e^{λβ − λ²L/2} F(β, g, z) d(winMarkLaw) = ∫ F d(tiltPairLaw ⊗ ν)`,
  `lintegral_tilt_winMark` (the field version), `lintegral_tilt_winMark_snd`: `E[e^{λB_L−λ²L/2} F(g^{[L]}, Z)] =
  ∫ F d(winLaw d ρ λ L ⊗ ν)` — the identity `c_{ψ_L} = c^{[L]}` of C.12.1 Step 4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistOn TestOn TestRd restrictTo fieldSigmaOn wnsSigma)
open MinkowskiContent.Field (fineShift fieldXLaw filt)

namespace MinkowskiContent.Profile

variable {d : ℕ}

/-- **The mark law** `ν`: the law of the fine field `X` restricted to `V`. -/
def markLaw (d : ℕ) [NeZero d] (V : Opens (Rd d)) : Measure (DistOn V) := (fieldXLaw d).map (restrictTo V)

instance [NeZero d] (V : Opens (Rd d)) : IsProbabilityMeasure (markLaw d V) := by
  unfold markLaw
  infer_instance

/-- The law of the window marks: `refPairLaw d ρ L ⊗ markLaw d V`. -/
def winMarkLaw (d : ℕ) [NeZero d] (ρ : ℝ) (V : Opens (Rd d)) (L : ℝ) :
    Measure ((ℝ × C(PBall d ρ, ℝ)) × DistOn V) :=
  (refPairLaw d ρ L).prod (markLaw d V)

instance [NeZero d] (ρ : ℝ) (V : Opens (Rd d)) (L : ℝ) : IsProbabilityMeasure (winMarkLaw d ρ V L) := by
  unfold winMarkLaw
  infer_instance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The mark** `Z_{t,x} = X'_{t,x}|_V` (the rescaled fine field restricted to `V`). -/
def mark [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (V : Opens (Rd d)) (t : ℝ) (x : Rd d) (ω : Ω) :
    DistOn V :=
  restrictTo V (fineShift P W t x ω)

/-- The window mark `Z^{(L)}_{s,x} = ((B_L(s+L,x), g^{[L]}_{s+L,x}), Z_{s+L,x})`. -/
def winMark [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ : ℝ) (V : Opens (Rd d)) (L s : ℝ) (x : Rd d)
    (ω : Ω) : (ℝ × C(PBall d ρ, ℝ)) × DistOn V :=
  ((winIncr P W L (s + L) x ω, winProf P W ρ L (s + L) x ω), mark P W V (s + L) x ω)

/-! ## (M1)–(M3) -/

/-- **(M1)**: the marks are jointly measurable in `(x, ω)`. -/
theorem measurable_mark_uncurry [NeZero d] (hW : IsWhiteNoise P W) (V : Opens (Rd d)) (t : ℝ) :
    Measurable fun q : Rd d × Ω => mark P W V t q.1 q.2 :=
  (HigherDimLQGMetric.measurable_restrictTo V).comp
    ((MinkowskiContent.Field.measurable_affineComp_uncurry (Real.exp_pos (-t))).comp
      (measurable_fst.prodMk ((MinkowskiContent.Field.measurable_fineX hW t).comp measurable_snd)))

theorem measurable_mark [NeZero d] (hW : IsWhiteNoise P W) (V : Opens (Rd d)) (t : ℝ) (x : Rd d) :
    Measurable (mark P W V t x) :=
  (HigherDimLQGMetric.measurable_restrictTo V).comp (MinkowskiContent.Field.measurable_fineShift hW t x)

/-- The mark is measurable for `σ(X'_{t,x}|_V)`. -/
theorem measurable_mark_fieldSigmaOn [NeZero d] (V : Opens (Rd d)) (t : ℝ) (x : Rd d) :
    Measurable[fieldSigmaOn (fineShift P W t x) V] (mark P W V t x) := by
  refine (@HigherDimLQGMetric.measurable_distOn_iff d V Ω (fieldSigmaOn (fineShift P W t x) V)
    (mark P W V t x)).2 fun φ => ?_
  have hsupp : tsupport (⇑(HigherDimLQGMetric.testIncl V φ)) ⊆ V := by
    rw [HigherDimLQGMetric.coe_testIncl]
    exact φ.tsupport_subset
  have h : Measurable[fieldSigmaOn (fineShift P W t x) V]
      (fun ω (ψ : {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ V}) => fineShift P W t x ω ψ.1) :=
    comap_measurable _
  exact (measurable_pi_apply (⟨HigherDimLQGMetric.testIncl V φ, hsupp⟩ :
    {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ V})).comp h

theorem thickening_image_subset_ball {V : Set (Rd d)} {R₀ R : ℝ} (hV : V ⊆ ball 0 R₀) (hR : R₀ + 1 ≤ R) (t : ℝ)
    (x : Rd d) :
    thickening (Real.exp (-t)) ((fun u => Real.exp (-t) • u + x) '' V) ⊆ ball x (R * Real.exp (-t)) := by
  intro p hp
  rw [mem_thickening_iff] at hp
  obtain ⟨q, ⟨v, hv, rfl⟩, hpq⟩ := hp
  rw [mem_ball]
  have hv' : ‖v‖ < R₀ := by
    have := hV hv
    rwa [mem_ball, dist_zero_right] at this
  have h1 : dist (Real.exp (-t) • v + x) x = Real.exp (-t) * ‖v‖ := by
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have he := Real.exp_pos (-t)
  calc dist p x ≤ dist p (Real.exp (-t) • v + x) + dist (Real.exp (-t) • v + x) x := dist_triangle _ _ _
    _ < Real.exp (-t) + Real.exp (-t) * R₀ := by
        rw [h1]
        have := mul_lt_mul_of_pos_left hv' he
        linarith
    _ ≤ R * Real.exp (-t) := by nlinarith

/-- **(M2)**: `Z_{t,x}` is measurable for `𝒢_t(B(x, R e^{-t}))` (`t ≥ 0`, `V ⊆ B(0, R₀)`, `R₀ + 1 ≤ R`). -/
theorem measurable_mark_wnsSigma [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) {V : Opens (Rd d)}
    {R₀ R : ℝ} (hV : (V : Set (Rd d)) ⊆ ball 0 R₀) (hR : R₀ + 1 ≤ R) (x : Rd d) :
    Measurable[wnsSigma P W (ball x (R * Real.exp (-t))) (Real.exp (-t))] (mark P W V t x) :=
  (measurable_mark_fieldSigmaOn V t x).mono
    ((MinkowskiContent.Field.fieldSigmaOn_fineShift_le hW ht x V).trans
      (wnsSigma_mono_scale (thickening_image_subset_ball hV hR t x) le_rfl)) le_rfl

/-- **(M3)**: the mark has the law `markLaw d V` (`t ≥ 0`). -/
theorem map_mark [NeZero d] (hW : IsWhiteNoise P W) (V : Opens (Rd d)) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) :
    P.map (mark P W V t x) = markLaw d V := by
  rw [markLaw, ← MinkowskiContent.Field.map_fineShift_eq_fieldXLaw hW ht x,
    Measure.map_map (HigherDimLQGMetric.measurable_restrictTo V) (MinkowskiContent.Field.measurable_fineShift hW t x)]
  rfl

/-- The mark `Z_{t,x}` is independent of every `𝓕_t`-measurable variable (`t ≥ 0`). -/
theorem indepFun_mark_filt [NeZero d] (hW : IsWhiteNoise P W) (V : Opens (Rd d)) {t : ℝ} (ht : 0 ≤ t) (x : Rd d)
    {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[filt P W t] Y) :
    IndepFun (mark P W V t x) Y P :=
  (MinkowskiContent.Field.indepFun_fineShift_filt hW ht x hY).comp (HigherDimLQGMetric.measurable_restrictTo V)
    measurable_id

/-! ## (M4): the window marks -/

/-- **(M4) (Z1)**: the window marks are jointly measurable in `(x, ω)`. -/
theorem measurable_winMark_uncurry [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) (V : Opens (Rd d)) (L s : ℝ) :
    Measurable fun q : Rd d × Ω => winMark P W ρ V L s q.1 q.2 :=
  ((measurable_winIncr_uncurry L (s + L)).prodMk (measurable_winProf_uncurry ρ L (s + L))).prodMk
    (measurable_mark_uncurry hW V (s + L))

theorem measurable_winMark [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) (V : Opens (Rd d)) (L s : ℝ) (x : Rd d) :
    Measurable (winMark P W ρ V L s x) :=
  ((measurable_winIncr L (s + L) x).prodMk (measurable_winProf ρ L (s + L) x)).prodMk
    (measurable_mark hW V (s + L) x)

/-- **(M4) (Z2)**: the window mark `Z^{(L)}_{s,x}` is `𝒢_s(B(x, R e^{-s}))`-measurable (`s, L ≥ 0`, `0 ≤ ρ`,
`V ⊆ B(0, R₀)`, `ρ + 1 ≤ R`, `R₀ + 1 ≤ R`). -/
theorem measurable_winMark_wnsSigma [NeZero d] (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 ≤ ρ) {V : Opens (Rd d)}
    {R₀ R : ℝ} (hV : (V : Set (Rd d)) ⊆ ball 0 R₀) (hR₁ : ρ + 1 ≤ R) (hR₂ : R₀ + 1 ≤ R) {L s : ℝ} (hs : 0 ≤ s)
    (hL : 0 ≤ L) (x : Rd d) :
    Measurable[wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))] (winMark P W ρ V L s x) := by
  have h1 := measurable_winPair_wnsSigma hW hs hL x hρ hR₁
  have hR : 0 ≤ R := by linarith
  have hexp : Real.exp (-(s + L)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  have h2 : Measurable[wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))] (mark P W V (s + L) x) :=
    (measurable_mark_wnsSigma hW (by linarith) hV hR₂ x).mono
      (wnsSigma_mono_scale (ball_subset_ball (mul_le_mul_of_nonneg_left hexp hR)) hexp) le_rfl
  exact Measurable.prodMk (m := wnsSigma P W (ball x (R * Real.exp (-s))) (Real.exp (-s))) h1 h2

/-- **(M4) (Z3)**: the window mark has the law `winMarkLaw d ρ V L` (independent of `s`, `x`, `W`). -/
theorem map_winMark [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) (V : Opens (Rd d)) {L s : ℝ} (hs : 0 ≤ s)
    (hL : 0 ≤ L) (x : Rd d) : P.map (winMark P W ρ V L s x) = winMarkLaw d ρ V L := by
  have := hW.isProbabilityMeasure
  have hind : IndepFun (fun ω => (winIncr P W L (s + L) x ω, winProf P W ρ L (s + L) x ω))
      (mark P W V (s + L) x) P :=
    (indepFun_mark_filt hW V (by linarith) x (measurable_winPair_filt hW ρ hL le_rfl x)).symm
  have e : winMark P W ρ V L s x = fun ω =>
      ((fun ω => (winIncr P W L (s + L) x ω, winProf P W ρ L (s + L) x ω)) ω, mark P W V (s + L) x ω) := rfl
  rw [winMarkLaw, ← map_winPair hW ρ hs hL x, ← map_mark hW V (by linarith : 0 ≤ s + L) x, e]
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_winPair ρ L (s + L) x).aemeasurable
    (measurable_mark hW V (s + L) x).aemeasurable).1 hind

/-! ## (G*3) with marks -/

/-- **(G*3) with marks**: `∫ e^{λβ − λ²L/2} F(β, g, z) d(winMarkLaw) = ∫ F d(tiltPairLaw ⊗ ν)` (`L ≥ 0`). -/
theorem lintegral_tilt_winMarkLaw [NeZero d] (ρ : ℝ) (V : Opens (Rd d)) {L : ℝ} (hL : 0 ≤ L) (lam : ℝ)
    {F : (ℝ × C(PBall d ρ, ℝ)) × DistOn V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, ENNReal.ofReal (Real.exp (lam * q.1.1 - lam ^ 2 * L / 2)) * F q ∂(winMarkLaw d ρ V L) =
      ∫⁻ q, F q ∂((tiltPairLaw d ρ lam L).prod (markLaw d V)) := by
  have hmeas : Measurable fun q : (ℝ × C(PBall d ρ, ℝ)) × DistOn V =>
      ENNReal.ofReal (Real.exp (lam * q.1.1 - lam ^ 2 * L / 2)) * F q :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul measurable_fst.fst).sub_const _))).mul hF
  rw [winMarkLaw, lintegral_prod_symm _ hmeas.aemeasurable, lintegral_prod_symm _ hF.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [← lintegral_tilt_refPairLaw ρ hL lam (Ψ := fun p => F (p, z)) (hF.comp (measurable_id.prodMk measurable_const))]
  exact lintegral_congr fun p => mul_comm _ _

/-- **(G*3) with marks, field version**: `E[e^{λB_L − λ²L/2} F(Z^{(L)}_{s,x})] = ∫ F d(tiltPairLaw ⊗ ν)`. -/
theorem lintegral_tilt_winMark [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) (V : Opens (Rd d)) {L s : ℝ}
    (hs : 0 ≤ s) (hL : 0 ≤ L) (x : Rd d) (lam : ℝ) {F : (ℝ × C(PBall d ρ, ℝ)) × DistOn V → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * winIncr P W L (s + L) x ω - lam ^ 2 * L / 2)) *
        F (winMark P W ρ V L s x ω) ∂P =
      ∫⁻ q, F q ∂((tiltPairLaw d ρ lam L).prod (markLaw d V)) := by
  have hmeas : Measurable fun q : (ℝ × C(PBall d ρ, ℝ)) × DistOn V =>
      ENNReal.ofReal (Real.exp (lam * q.1.1 - lam ^ 2 * L / 2)) * F q :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul measurable_fst.fst).sub_const _))).mul hF
  rw [← lintegral_tilt_winMarkLaw ρ V hL lam hF, ← map_winMark hW ρ V hs hL x,
    lintegral_map hmeas (measurable_winMark hW ρ V L s x)]
  rfl

/-- **(G*3) with marks, the form of C.12.1 Step 4**: `E[e^{λB_L − λ²L/2} F(g^{[L]}_{s+L,x}, Z_{s+L,x})] =
∫ F d(winLaw d ρ λ L ⊗ ν)` (the tilted window has the law of `g^{[L]}_*` and is independent of the mark). -/
theorem lintegral_tilt_winMark_snd [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) (V : Opens (Rd d)) {L s : ℝ}
    (hs : 0 ≤ s) (hL : 0 ≤ L) (x : Rd d) (lam : ℝ) {F : C(PBall d ρ, ℝ) × DistOn V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * winIncr P W L (s + L) x ω - lam ^ 2 * L / 2)) *
        F (winProf P W ρ L (s + L) x ω, mark P W V (s + L) x ω) ∂P =
      ∫⁻ q, F q ∂((winLaw d ρ lam L).prod (markLaw d V)) := by
  have hF' : Measurable fun q : (ℝ × C(PBall d ρ, ℝ)) × DistOn V => F (q.1.2, q.2) :=
    hF.comp (measurable_fst.snd.prodMk measurable_snd)
  have h := lintegral_tilt_winMark hW ρ V hs hL x lam hF'
  refine h.trans ?_
  have hmap : ((tiltPairLaw d ρ lam L).prod (markLaw d V)).map (Prod.map Prod.snd id) =
      (winLaw d ρ lam L).prod (markLaw d V) := by
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, map_snd_tiltPairLaw, Measure.map_id]
  rw [← hmap, lintegral_map hF (measurable_snd.prodMap measurable_id)]
  rfl

end MinkowskiContent.Profile
