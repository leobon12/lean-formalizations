import PositiveQMetric.S09.B_23
import PositiveQMetric.S06.Concentration

/-!
# SV-09.22–23 with the Lemma 6.1 energies supplied by SV-06.11

Proposition 9.3, (9.8), paper p. 36, text lines 1957–1967; Lemma 6.1,
pp. 26–27, text lines 1423–1437.

`B_22`/`B_23` take the two Lemma 6.1 energy bounds as the named inputs
`S06FullEnergyInput` and `S06CoarseEnergyInput`. The SV-06 provider
`s06_logF_sectional_lipschitz` (`S06/Concentration.lean`) proves exactly
these sectional Cameron–Martin bounds for the literal network functional
`log(F/Cₙ)` (`s06_logRatioF`) of every shift-covariant coordinate realization
of the fields. Its single constant `D` comes before every cutoff, target
datum, base field and `λ`. This file connects the two:

* `s09_energy_inputs_of_covariant`: both energy inputs, with one constant `D`,
  for the full realization (`k = n`) and, for almost every fine sample, for
  the coarse realization (`k = K`, projected terminal kernel).
* `network_bernstein_of_realizations`: (9.8) on the canonical coordinate
  space, for the literal `log(F/Cₙ)`. The Lemma 6.1 energies are no longer
  hypotheses. What remains are the field realizations (§2, SV-09.1), the
  integrability of `log F` (SV-09.6) and the variance bound (9.15) (SV-09.20).
* `network_bernstein_of_whiteNoise`: (9.8) for the literal `log Fₙ,ₘ,λ` on any
  probability space carrying white noise whose fields are almost surely that
  realization of their white-noise coordinates, as in
  `S02CoordinateRealizationInput`. `log(F/Cₙ) = log F − log Cₙ` has the same
  deviation events as `log F` (`s06_logRatioF_deviation_set_eq`).
This file is separate from `B_22`/`B_23` so that they do not import the
SV-06 modules.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal

namespace PositiveQMetric

/-- Measurability of the literal `log(F/Cₙ)` along a measurable field realization. -/
theorem measurable_s06_logRatioF_comp {d : ℕ} (T : NetworkGeometry d) (ξ α : ℝ)
    (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter)
    {Ω : Type*} [MeasurableSpace Ω] {R : Ω → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ)}
    (hR : Measurable R) :
    Measurable (fun ω => s06_logRatioF T ξ α m n C lam (R ω)) := by
  have hX : Measurable (fun ω => (R ω).2) := measurable_snd.comp hR
  have hH (k : ℕ) : Measurable (fun ω => (R ω).1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp hR)
  exact Real.measurable_log.comp ((measurable_s06_fieldF T hX hH ξ α m n C lam).div_const _)

/-- **SV-06.11 → the two energy inputs of SV-09.22.** One constant `D`, chosen
before `m,n,k`, the target datum, the kernels and `λ`. For a shift-covariant
realization with terminal kernel bound `‖q‖² ≤ V(k+1)`, `log(F/Cₙ)` satisfies
`S06FullEnergyInput` at depth `k`. If such a realization of the coarse
coordinates is given for almost every fine sample, it satisfies
`S06CoarseEnergyInput` at depth `k`. -/
theorem s09_energy_inputs_of_covariant {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) (ξ : ℝ) {V : ℝ} (hV : 0 < V) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m n k : ℕ) (T : NetworkGeometry d), m ≤ n →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) →
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i) →
      ∀ (α : ℝ) (q : C(Space d, WhiteNoiseIndex d)),
      (∀ x ∈ T.ambient, ‖q x‖ ^ 2 ≤ V * ((k : ℝ) + 1)) →
      ∀ (C : Scale) (lam : NetworkPenaltyParameter) (v : ℕ → WhiteNoiseIndex d),
      Orthonormal ℝ v →
      (∀ R : Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ),
        S06CoordinateCovariant K q v R →
        S06FullEnergyInput (fun y => s06_logRatioF T ξ α m n C lam (R y))
          (Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam.val ^ 2)))) k lam.val D) ∧
      (∀ {F : Type*} [MeasurableSpace F] (μF : Measure F)
        (R : Coord × F → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ)),
        (∀ᵐ f ∂μF, S06CoordinateCovariant K q v (fun y => R (y, f))) →
        S06CoarseEnergyInput μF (fun p => s06_logRatioF T ξ α m n C lam (R p))
          (Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam.val ^ 2)))) k lam.val D) := by
  obtain ⟨D, hD, hsec⟩ := s06_logF_sectional_lipschitz K hCW hcI ξ hV
  refine ⟨D, hD, ?_⟩
  intro m n k T hmn htarget hlen α q hq C lam v hv
  have hL2 : ((Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam.val ^ 2))) : ℝ≥0) : ℝ) ^ 2 =
      D * ((k : ℝ) + 1 + lam.val ^ 2) := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  refine ⟨fun R hR => ⟨hsec m n k T hmn htarget hlen α q hq C lam v hv R hR, hL2.le⟩, ?_⟩
  intro F _ μF R hR
  refine ⟨?_, hL2.le⟩
  filter_upwards [hR] with f hf
  exact hsec m n k T hmn htarget hlen α q hq C lam v hv (fun y => R (y, f)) hf

/-- **Proposition 9.3, (9.8), on the canonical coordinate space, with the
Lemma 6.1 energies proved (SV-06.11).**

`Rf n` realizes the fields `(Hₖ)ₖ, Xₙ` from the white-noise coordinates. It is
measurable and shift-covariant with terminal kernel `q n`, `‖q n‖² ≤ V(n+1)`
(§2, (2.1)). `split n K` is the measure-preserving coarse × fine coordinate
map of SV-09.1. `Rc n K` realizes the same fields in those coordinates. For
almost every fine sample it is shift-covariant in the coarse coordinates with
the projected kernel `qc n K`, `‖qc n K‖² ≤ V(K+1)`. The remaining inputs are
the integrability of `log F` (SV-09.6) and the SV-09.20 variance bound (9.15)
for the literal coarse average. The constants `C,c,κ₀` precede
`n,m,T,λ,t`. -/
theorem network_bernstein_of_realizations
    {d : ℕ} (K : NoiseKernel d) {CW cI V ξ α : ℝ}
    (hCW : 0 ≤ CW) (hcI : 0 < cI) (hV : 0 < V)
    {F : Type*} [MeasurableSpace F] (μF : Measure F) [IsProbabilityMeasure μF]
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    (v : ℕ → ℕ → WhiteNoiseIndex d) (hv : ∀ n, Orthonormal ℝ (v n))
    (q : ℕ → C(Space d, WhiteNoiseIndex d))
    (hq : ∀ n x, ‖q n x‖ ^ 2 ≤ V * ((n : ℝ) + 1))
    (Rf : ℕ → Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRfm : ∀ n, Measurable (Rf n))
    (hRf : ∀ n, S06CoordinateCovariant K (q n) (v n) (Rf n))
    (vc : ℕ → ℕ → ℕ → WhiteNoiseIndex d) (hvc : ∀ n k, Orthonormal ℝ (vc n k))
    (qc : ℕ → ℕ → C(Space d, WhiteNoiseIndex d))
    (hqc : ∀ n k x, ‖qc n k x‖ ^ 2 ≤ V * ((k : ℝ) + 1))
    (Rc : ℕ → ℕ → Coord × F → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRcm : ∀ n k, Measurable (Rc n k))
    (hRc : ∀ n k, k ≤ n →
      ∀ᵐ f ∂μF, S06CoordinateCovariant K (qc n k) (vc n k) (fun y => Rc n k (y, f)))
    (split : ℕ → ℕ → Coord → Coord × F)
    (hsp : ∀ n k, k ≤ n → MeasurePreserving (split n k) stdP (stdP.prod μF))
    (hsplit : ∀ n k, k ≤ n → Rf n =ᵐ[stdP] fun y => Rc n k (split n k y))
    (hYi : ∀ n m T (lam : NetworkPenaltyParameter), InFamily m T → m ≤ n →
      Integrable (fun y => s06_logRatioF T ξ α m n (Cs n) lam (Rf n y)) stdP)
    {Cv a₁ a₂ C₁ C₂ C₃ : ℝ}
    (hCv : 0 ≤ Cv) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (C₀ L₀ : ℕ)
    (hvariance : ∀ n m T (lam : NetworkPenaltyParameter) (k L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ k → k ≤ n → L₀ ≤ L →
      S09FineVarianceInput μF
        (coarseAverage stdP (fun p => s06_logRatioF T ξ α m n (Cs n) lam (Rc n k p)))
        (∫ y, s06_logRatioF T ξ α m n (Cs n) lam (Rf n y) ∂stdP)
        (R n) (1 + Real.log (R n)) lam.val m k L Cv a₁ a₂ C₁ C₂ C₃) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          stdP {y | t < |s06_logRatioF T ξ α m n (Cs n) lam (Rf n y) -
              ∫ y', s06_logRatioF T ξ α m n (Cs n) lam (Rf n y') ∂stdP|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  obtain ⟨D, hD, henergy⟩ := s09_energy_inputs_of_covariant K hCW hcI ξ hV
  -- the literal functionals, extended by `0` to `λ < 1`
  let Y : ℕ → ℕ → NetworkGeometry d → ℝ → Coord → ℝ := fun n m T lam y =>
    if h : 1 ≤ lam then s06_logRatioF T ξ α m n (Cs n) ⟨lam, h⟩ (Rf n y) else 0
  let Ys : ℕ → ℕ → NetworkGeometry d → ℝ → ℕ → Coord × F → ℝ := fun n m T lam k p =>
    if h : 1 ≤ lam then s06_logRatioF T ξ α m n (Cs n) ⟨lam, h⟩ (Rc n k p) else 0
  have hY : ∀ n m T lam (hlam : 1 ≤ lam),
      Y n m T lam = fun y => s06_logRatioF T ξ α m n (Cs n) ⟨lam, hlam⟩ (Rf n y) :=
    fun n m T lam hlam => funext fun y => dite_eq_left hlam
  have hYs : ∀ n m T lam k (hlam : 1 ≤ lam),
      Ys n m T lam k = fun p => s06_logRatioF T ξ α m n (Cs n) ⟨lam, hlam⟩ (Rc n k p) :=
    fun n m T lam k hlam => funext fun p => dite_eq_left hlam
  have hYm : ∀ n m T lam, InFamily m T → 1 ≤ lam → m ≤ n → Measurable (Y n m T lam) := by
    intro n m T lam _ hlam _
    rw [hY n m T lam hlam]
    exact measurable_s06_logRatioF_comp T ξ α m n (Cs n) _ (hRfm n)
  have hYi' : ∀ n m T lam, InFamily m T → 1 ≤ lam → m ≤ n →
      Integrable (Y n m T lam) stdP := by
    intro n m T lam hT hlam hmn
    rw [hY n m T lam hlam]
    exact hYi n m T ⟨lam, hlam⟩ hT hmn
  have hsm : ∀ n m T lam k, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ k → k ≤ n →
      Measurable (Ys n m T lam k) := by
    intro n m T lam k _ hlam _ _ _
    rw [hYs n m T lam k hlam]
    exact measurable_s06_logRatioF_comp T ξ α m n (Cs n) _ (hRcm n k)
  have hrealize : ∀ n m T lam k, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ k → k ≤ n →
      Y n m T lam =ᵐ[stdP] fun y => Ys n m T lam k (split n k y) := by
    intro n m T lam k _ hlam _ _ hkn
    rw [hY n m T lam hlam, hYs n m T lam k hlam]
    filter_upwards [hsplit n k hkn] with y hy
    simp only [hy]
  have hsi : ∀ n m T lam k, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ k → k ≤ n →
      Integrable (Ys n m T lam k) (stdP.prod μF) := by
    intro n m T lam k hT hlam hmn hmk hkn
    have h₁ : Integrable (fun y => Ys n m T lam k (split n k y)) stdP :=
      (hYi' n m T lam hT hlam hmn).congr (hrealize n m T lam k hT hlam hmn hmk hkn)
    rw [← (hsp n k hkn).map_eq]
    exact (integrable_map_measure (hsm n m T lam k hT hlam hmn hmk hkn).aestronglyMeasurable
      (hsp n k hkn).measurable.aemeasurable).mpr h₁
  have hfull : ∀ n m T lam, InFamily m T → 1 ≤ lam → m ≤ n →
      S06FullEnergyInput (Y n m T lam)
        (Real.toNNReal (Real.sqrt (D * ((n : ℝ) + 1 + lam ^ 2)))) n lam D := by
    intro n m T lam hT hlam hmn
    rw [hY n m T lam hlam]
    obtain ⟨htarget, hlen⟩ := hfam m T hT
    exact (henergy m n n T hmn htarget hlen α (q n) (fun x _ => hq n x) (Cs n) ⟨lam, hlam⟩
      (v n) (hv n)).1 (Rf n) (hRf n)
  have hcoarse : ∀ n m T lam k, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ k → k ≤ n →
      S06CoarseEnergyInput μF (Ys n m T lam k)
        (Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam ^ 2)))) k lam D := by
    intro n m T lam k hT hlam hmn _ hkn
    rw [hYs n m T lam k hlam]
    obtain ⟨htarget, hlen⟩ := hfam m T hT
    exact (henergy m n k T hmn htarget hlen α (qc n k) (fun x _ => hqc n k x) (Cs n)
      ⟨lam, hlam⟩ (vc n k) (hvc n k)).2 μF (Rc n k) (hRc n k hkn)
  have hvar : ∀ n m T lam k L, InFamily m T → 1 ≤ lam → m ≤ n →
      m + C₀ ≤ k → k ≤ n → L₀ ≤ L →
      S09FineVarianceInput μF (coarseAverage stdP (Ys n m T lam k))
        (∫ y, Y n m T lam y ∂stdP) (R n) (1 + Real.log (R n)) lam m k L
        Cv a₁ a₂ C₁ C₂ C₃ := by
    intro n m T lam k L hT hlam hmn hk hkn hL
    rw [hY n m T lam hlam, hYs n m T lam k hlam]
    exact hvariance n m T ⟨lam, hlam⟩ k L hT hmn hk hkn hL
  obtain ⟨C, c, κ₀, hC, hc, hκ, hmain⟩ := network_bernstein_of_energy_inputs μF R hR
    InFamily Y Ys (fun n _ _ _ k => split n k)
    (fun n _ _ lam => Real.toNNReal (Real.sqrt (D * ((n : ℝ) + 1 + lam ^ 2))))
    (fun _ _ _ lam k => Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam ^ 2))))
    hCv ha₁ ha₂ hC₁ hC₂ hC₃ hD.le C₀ L₀ hYm hYi' hsm hsi
    (fun n _ _ _ k _ _ _ _ hkn => hsp n k hkn) hrealize hfull hcoarse hvar
  refine ⟨C, c, κ₀, hC, hc, hκ, ?_⟩
  intro n m T lam hT hmn hm t ht
  have h := hmain n m T lam.val hT lam.property hmn hm t ht
  rw [hY n m T lam.val lam.property] at h
  exact h

/-- Deviation events and their centering transfer along a random variable
with a given law. -/
theorem measure_abs_sub_integral_comp_of_hasLaw {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {μ : Measure E} {Z : Ω → E} (hZ : HasLaw Z μ P)
    {G : E → ℝ} (hG : Measurable G) (t : ℝ) :
    P {ω | t < |G (Z ω) - ∫ ω', G (Z ω') ∂P|} = μ {y | t < |G y - ∫ y', G y' ∂μ|} := by
  have hint : ∫ ω', G (Z ω') ∂P = ∫ y', G y' ∂μ :=
    hZ.integral_comp (f := G) hG.aestronglyMeasurable
  rw [hint]
  exact hZ.measure_eq (p := fun y => t < |G y - ∫ y', G y' ∂μ|)
    (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hG.sub measurable_const)))

/-- `log(F/Cₙ) = log F − log Cₙ`, so the literal `log Fₙ,ₘ,λ` and
`log(Fₙ,ₘ,λ/Cₙ)` have the same centered deviation events. -/
theorem s06_logRatioF_deviation_set_eq {d : ℕ} (T : NetworkGeometry d) (ξ α : ℝ)
    (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Ω → ℕ → C(Space d, ℝ)) (X : Ω → C(Space d, ℝ))
    (hi : Integrable (fun ω => s06_logRatioF T ξ α m n C lam (H ω, X ω)) P) (t : ℝ) :
    {ω | t < |s06_logRatioF T ξ α m n C lam (H ω, X ω) -
        ∫ ω', s06_logRatioF T ξ α m n C lam (H ω', X ω') ∂P|} =
      {ω | t < |Real.log (s06_fieldF T ξ α (H ω) (X ω) m n C lam) -
        ∫ ω', Real.log (s06_fieldF T ξ α (H ω') (X ω') m n C lam) ∂P|} := by
  have hpt : ∀ ω, s06_logRatioF T ξ α m n C lam (H ω, X ω) =
      Real.log (s06_fieldF T ξ α (H ω) (X ω) m n C lam) - Real.log C.val := fun ω =>
    Real.log_div (networkF_pos T _ _ C lam).ne' C.property.ne'
  have hi' : Integrable (fun ω => Real.log (s06_fieldF T ξ α (H ω) (X ω) m n C lam)) P :=
    (hi.add (integrable_const (Real.log C.val))).congr
      (Filter.Eventually.of_forall fun ω => by simp only [Pi.add_apply, hpt, sub_add_cancel])
  have hint : ∫ ω', s06_logRatioF T ξ α m n C lam (H ω', X ω') ∂P =
      ∫ ω', Real.log (s06_fieldF T ξ α (H ω') (X ω') m n C lam) ∂P - Real.log C.val := by
    simp only [hpt]
    rw [integral_sub hi' (integrable_const _)]
    simp
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hint, hpt, sub_sub_sub_cancel_right]

/-- **Proposition 9.3, (9.8), on the source probability space.** Under the
hypotheses of `network_bernstein_of_realizations`, let `W` be a white noise on
`(Ω, P)` whose fields `(Hₖ)ₖ, Xₙ` are almost surely `Rf n` of the white-noise
coordinates `(W(v n i))ᵢ`, as in `S02CoordinateRealizationInput`. Then the
literal `log Fₙ,ₘ,λ` of these fields satisfies (9.8) with the same constants.
The integrability input is stated on `Ω` for `log(F/Cₙ)`, as in
`s06_logF_concentration`. -/
theorem network_bernstein_of_whiteNoise
    {d : ℕ} (K : NoiseKernel d) {CW cI V ξ α : ℝ}
    (hCW : 0 ≤ CW) (hcI : 0 < cI) (hV : 0 < V)
    {F : Type*} [MeasurableSpace F] (μF : Measure F) [IsProbabilityMeasure μF]
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    (v : ℕ → ℕ → WhiteNoiseIndex d) (hv : ∀ n, Orthonormal ℝ (v n))
    (q : ℕ → C(Space d, WhiteNoiseIndex d))
    (hq : ∀ n x, ‖q n x‖ ^ 2 ≤ V * ((n : ℝ) + 1))
    (Rf : ℕ → Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRfm : ∀ n, Measurable (Rf n))
    (hRf : ∀ n, S06CoordinateCovariant K (q n) (v n) (Rf n))
    (vc : ℕ → ℕ → ℕ → WhiteNoiseIndex d) (hvc : ∀ n k, Orthonormal ℝ (vc n k))
    (qc : ℕ → ℕ → C(Space d, WhiteNoiseIndex d))
    (hqc : ∀ n k x, ‖qc n k x‖ ^ 2 ≤ V * ((k : ℝ) + 1))
    (Rc : ℕ → ℕ → Coord × F → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRcm : ∀ n k, Measurable (Rc n k))
    (hRc : ∀ n k, k ≤ n →
      ∀ᵐ f ∂μF, S06CoordinateCovariant K (qc n k) (vc n k) (fun y => Rc n k (y, f)))
    (split : ℕ → ℕ → Coord → Coord × F)
    (hsp : ∀ n k, k ≤ n → MeasurePreserving (split n k) stdP (stdP.prod μF))
    (hsplit : ∀ n k, k ≤ n → Rf n =ᵐ[stdP] fun y => Rc n k (split n k y))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ)) (X : ℕ → Ω → C(Space d, ℝ))
    (hHX : ∀ n, ∀ᵐ ω ∂P, ((fun k => H k ω), X n ω) = Rf n (fun i => W (v n i) ω))
    (hYi : ∀ n m T (lam : NetworkPenaltyParameter), InFamily m T → m ≤ n →
      Integrable (fun ω => s06_logRatioF T ξ α m n (Cs n) lam ((fun k => H k ω), X n ω)) P)
    {Cv a₁ a₂ C₁ C₂ C₃ : ℝ}
    (hCv : 0 ≤ Cv) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (C₀ L₀ : ℕ)
    (hvariance : ∀ n m T (lam : NetworkPenaltyParameter) (k L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ k → k ≤ n → L₀ ≤ L →
      S09FineVarianceInput μF
        (coarseAverage stdP (fun p => s06_logRatioF T ξ α m n (Cs n) lam (Rc n k p)))
        (∫ y, s06_logRatioF T ξ α m n (Cs n) lam (Rf n y) ∂stdP)
        (R n) (1 + Real.log (R n)) lam.val m k L Cv a₁ a₂ C₁ C₂ C₃) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (X n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (X n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hlaw : ∀ n, HasLaw (fun ω i => W (v n i) ω) stdP P :=
    fun n => Lit.whiteNoise_orthonormal_hasLaw hW (hv n)
  -- the fields equal the coordinate functional almost surely
  have hae : ∀ n m T (lam : NetworkPenaltyParameter),
      (fun ω => s06_logRatioF T ξ α m n (Cs n) lam ((fun k => H k ω), X n ω)) =ᵐ[P]
        fun ω => s06_logRatioF T ξ α m n (Cs n) lam (Rf n (fun i => W (v n i) ω)) := by
    intro n m T lam
    filter_upwards [hHX n] with ω hω
    rw [hω]
  have hYi' : ∀ n m T (lam : NetworkPenaltyParameter), InFamily m T → m ≤ n →
      Integrable (fun y => s06_logRatioF T ξ α m n (Cs n) lam (Rf n y)) stdP := by
    intro n m T lam hT hmn
    have hGm := measurable_s06_logRatioF_comp T ξ α m n (Cs n) lam (hRfm n)
    have h₁ := (hYi n m T lam hT hmn).congr (hae n m T lam)
    rw [← (hlaw n).map_eq]
    exact (integrable_map_measure hGm.aestronglyMeasurable (hlaw n).aemeasurable).mpr h₁
  obtain ⟨C, c, κ₀, hC, hc, hκ, hmain⟩ := network_bernstein_of_realizations K hCW hcI hV
    μF R hR Cs InFamily hfam v hv q hq Rf hRfm hRf vc hvc qc hqc Rc hRcm hRc split hsp hsplit
    hYi' hCv ha₁ ha₂ hC₁ hC₂ hC₃ C₀ L₀ hvariance
  refine ⟨C, c, κ₀, hC, hc, hκ, ?_⟩
  intro n m T lam hT hmn hm t ht
  refine le_of_eq_of_le (congrArg P (s06_logRatioF_deviation_set_eq T ξ α m n (Cs n) lam
    (fun ω k => H k ω) (fun ω => X n ω) (hYi n m T lam hT hmn) t).symm) ?_
  have hGm := measurable_s06_logRatioF_comp T ξ α m n (Cs n) lam (hRfm n)
  have hint : ∫ ω', s06_logRatioF T ξ α m n (Cs n) lam ((fun k => H k ω'), X n ω') ∂P =
      ∫ ω', s06_logRatioF T ξ α m n (Cs n) lam (Rf n (fun i => W (v n i) ω')) ∂P :=
    integral_congr_ae (hae n m T lam)
  have hevent : P {ω | t < |s06_logRatioF T ξ α m n (Cs n) lam ((fun k => H k ω), X n ω) -
        ∫ ω', s06_logRatioF T ξ α m n (Cs n) lam ((fun k => H k ω'), X n ω') ∂P|} =
      P {ω | t < |s06_logRatioF T ξ α m n (Cs n) lam (Rf n (fun i => W (v n i) ω)) -
        ∫ ω', s06_logRatioF T ξ α m n (Cs n) lam (Rf n (fun i => W (v n i) ω')) ∂P|} := by
    rw [hint]
    apply measure_congr
    filter_upwards [hae n m T lam] with ω hω
    rw [hω]
  rw [hevent, measure_abs_sub_integral_comp_of_hasLaw (hlaw n) hGm t]
  exact hmain n m T lam hT hmn hm t ht

end PositiveQMetric

#print axioms PositiveQMetric.measurable_s06_logRatioF_comp
#print axioms PositiveQMetric.s09_energy_inputs_of_covariant
#print axioms PositiveQMetric.network_bernstein_of_realizations
#print axioms PositiveQMetric.measure_abs_sub_integral_comp_of_hasLaw
#print axioms PositiveQMetric.s06_logRatioF_deviation_set_eq
#print axioms PositiveQMetric.network_bernstein_of_whiteNoise
