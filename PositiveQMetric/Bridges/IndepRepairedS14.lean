import PositiveQMetric.Bridges.IndepRepairedE24
import PositiveQMetric.Bridges.IndepS14

/-!
# INDEP-1, repairs F1 + F2: §13.2's consumers with the repaired independence input

* `annularMixedDensity_of_coarse_first_repaired`: S14's `annularMixedDensity_of_coarse_first`
  (SV-14.18's density input, Corollary 13.9, text lines 3213–3223) with its named input
  `FineMixedFailureIndependenceInput` (independence of the literal fine failures at every real
  annulus) replaced by the repaired input `IntrinsicBlocks` for the actual fine metrics
  `e24Fine (D ω) … (G r z · ω)` (coarse field anchored at the center). The labels are the
  intrinsic tests at rational centers and dyadic radii; their failure probability comes from
  S14's own deletion argument applied directly at the rational center, through the sandwich
  (S); the transfer is (I) followed by S14's restoration.
* `meshCoreEventBound_of_blocks`: S14's `meshCoreEventBound_of_literal_labels` (SV-14.11–13,
  Lemma 13.7) with its separated-label independence `hind` supplied by
  `SeparatedLabelIndependence_holds` from `SeparatedEdgeBlocksInput`. The literal SV-14.11 labels
  are finite conditions on measurable fine edge distances, so finding F1 does not concern them.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open HigherDimLFPP S14

/-- **SV-14.18's density input from the intrinsic tests (repairs F1 + F2).** -/
theorem annularMixedDensity_of_coarse_first_repaired {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    (hDL : ∀ ω, (D ω).toExtMetric.IsLength) (hEL : ∀ ω, (E ω).toExtMetric.IsLength)
    (hvalD : ∀ ω, Continuous (D ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E ω).toExtMetric.val)
    {ξ : ℝ} (hξ : 0 < ξ) (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r)
    (hfull : FullMixedEventBound P D E (fun r => cE r / cD r))
    (G : Scale → Rd d → Rd d → Ω → ℝ) (μ0 : ProbabilityMeasure (Rd d))
    (hG : ∀ r z, E24IsCoarseIncrement P W K (e24SplitScale γ r) μ0 z (G r z))
    (hIB : IntrinsicBlocks P
      (fun a ω => e24Fine (D ω) (hvalD ω) ξ (fun x => G a.radius a.center x ω)
        ((hG a.radius a.center).1 ω))
      (fun a ω => e24Fine (E ω) (hvalE ω) ξ (fun x => G a.radius a.center x ω)
        ((hG a.radius a.center).1 ω))
      (e24WorkRegion d) (1 / 64)) :
    AnnularMixedDensityInput P (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric)
      cD cE := by
  obtain ⟨L, κ, N, hL, hκ, hκa, hN, hdens⟩ :=
    e24_every_point_rational_grid P W hW K γ (R := 3) (a := 1 / 4) (b := 4)
      (δ := 1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (e24WorkRegion d) (fun u hu => hu)
  refine ⟨L, 1 / 4, hL, by norm_num, by norm_num, fun ε hε q hq => ?_⟩
  obtain ⟨M, p, hM, hp, hev⟩ := hdens q hq
  have hGc : ∀ r z ω, Continuous fun x => G r z x ω := fun r z ω => (hG r z).1 ω
  set ε' : ℝ := ε * Real.exp (-(2 * (ξ * M))) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨M₂, hM₂, hosc2⟩ := e24_coarse_osc_small K γ (p / 2) (by positivity)
  set ε'' : ℝ := ε' * Real.exp (-(2 * (ξ * M₂))) with hε''
  obtain ⟨K0, hK0, hfullev⟩ := hfull ε'' (p / 2) (by positivity) (by positivity)
  set K' : ℝ := Real.exp (2 * (ξ * M₂)) * K0 with hK'
  set Kf : ℝ := Real.exp (2 * (ξ * M)) * (2 * K') with hKf
  refine ⟨Kf, 3, by positivity, by norm_num, ?_⟩
  have hw : ∀ (g : Rd d → ℝ), Continuous g → ∀ (s : ℝ) (Mt : LSCMetric (Fin d → ℝ)),
      Continuous Mt.toExtMetric.val →
      Continuous ((fun x => Real.exp (s * g (coordEquiv d x))) ∘ Mt.toExtMetric.val) :=
    fun g hg s Mt hv => (Real.continuous_exp.comp (continuous_const.mul
      (hg.comp (continuous_coordEquiv d)))).comp hv
  -- regularity of the fine metrics
  have hvf : ∀ (Mt : LSCMetric (Fin d → ℝ)) (hv : Continuous Mt.toExtMetric.val)
      (g : Rd d → ℝ) (hg : Continuous g), Continuous (e24Fine Mt hv ξ g hg).val :=
    fun Mt hv g hg => hv.comp (Mt.toExtMetric.continuous_from_weighted _ _ _)
  have hfL : ∀ (Mt : LSCMetric (Fin d → ℝ)) (hv : Continuous Mt.toExtMetric.val)
      (g : Rd d → ℝ) (hg : Continuous g), (e24Fine Mt hv ξ g hg).IsLength :=
    fun Mt hv g hg => Mt.toExtMetric.weighted_isLength _ _ _
  -- literal fine failure probability ≤ p (deletion, SV-14.17), as in S14
  have hfail : ∀ (r : Scale) (z : Rd d),
      P (e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' r z) ≤ ENNReal.ofReal p := by
    intro r z
    obtain ⟨ev, hev', hevω⟩ := hfullev (WithLp.ofLp z) r.1 r.2
    have hsub : e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' r z ⊆
        evᶜ ∪ {ω | M₂ < ⨆ u : Osc.box (0 : Rd d) 3, |G r z (z + r.1 • (u : Rd d)) ω|} := by
      intro ω hω
      by_contra hno
      simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_lt] at hno
      apply hω
      have hosc : ∀ x ∈ workingAnnulus (WithLp.ofLp z) r.1,
          |G r z (coordEquiv d x) ω - G r z (coordEquiv d (WithLp.ofLp z)) ω| ≤ M₂ := by
        intro x hx
        have h0 : G r z (coordEquiv d (WithLp.ofLp z)) ω = 0 := (hG r z).2.2.1 ω
        rw [h0, sub_zero]
        exact (abs_le_boxSup (fun y => G r z y ω) (hGc r z ω) r.2 hx).trans hno.2
      have hfine := mixedSuccess_fine_of_full (D ω).toExtMetric (E ω).toExtMetric (hEL ω)
        hξ.le (fun x => G r z (coordEquiv d x) ω)
        (hw _ (hGc r z ω) (-ξ) (D ω) (hvalD ω)) (hw _ (hGc r z ω) (-ξ) (E ω) (hvalE ω))
        r.2 (by positivity) (mul_nonneg hK0.le (div_pos (hcE _ r.2) (hcD _ r.2)).le) hosc
        (hevω ω hno.1)
      have e1 : Real.exp (2 * (ξ * M₂)) * ε'' = ε' := by
        rw [hε'', mul_comm ε', ← mul_assoc, ← Real.exp_add]; simp
      have e2 : Real.exp (2 * (ξ * M₂)) * (K0 * (cE r.1 / cD r.1)) = K' * (cE r.1 / cD r.1) := by
        rw [hK']; ring
      rw [e1, e2] at hfine
      exact hfine
    calc P (e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' r z)
        ≤ P evᶜ + P {ω | M₂ < ⨆ u : Osc.box (0 : Rd d) 3, |G r z (z + r.1 • (u : Rd d)) ω|} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) :=
          add_le_add hev' (hosc2 P W hW r μ0 z (G r z) (hG r z))
      _ = ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- the intrinsic labels of the stage candidates (rational centers)
  let ann : ∀ s (_z : Rd d) (_i : Fin (s / L + 1)), RatAnnulus d := fun s z i =>
    toRatAnnulus z (s + L * i.val)
  let Acoef : RatAnnulus d → ℝ := fun a' => 2 * K' * (cE a'.radius / cD a'.radius)
  let bad : ∀ s (_z : Rd d) (_i : Fin (s / L + 1)), Set Ω := fun s z i =>
    hIB.bad ε' (Acoef (ann s z i)) 3 (ann s z i)
  let full : ∀ s (_z : Rd d) (_i : Fin (s / L + 1)), Set Ω := fun s z i =>
    {ω | MixedSuccess (D ω).toExtMetric (E ω).toExtMetric ε
      (Kf * dyadicProfileRatio cD cE (s + L * i.val)) 3 (WithLp.ofLp z)
      ((2⁻¹ : ℝ) ^ (s + L * i.val))}
  have hI (s : ℕ) (z : Rd d) (hz : RatCenter z)
      (hS : Pairwise (fun i j => Disjoint (e24Footprint (e24WorkRegion d) (1 / 64) z
        (e24StageRadius L s i)) (e24Footprint (e24WorkRegion d) (1 / 64) z
          (e24StageRadius L s j)))) : iIndepSet (bad s z) P := by
    have hS' : Pairwise fun i j => Disjoint
        (e24Footprint (e24WorkRegion d) (1 / 64) (ann s z i).center (ann s z i).radius)
        (e24Footprint (e24WorkRegion d) (1 / 64) (ann s z j).center (ann s z j).radius) := by
      intro i j hij
      have h := hS hij
      simp only [ann, center_toRatAnnulus hz]
      exact h
    exact hIB.iIndepSet_bad (fun _ => ε') Acoef (fun _ => 3) (ann s z) hS'
  have hb (s : ℕ) (z : Rd d) (i : Fin (s / L + 1)) (hz : RatCenter z) :
      P.real (bad s z i) ≤ p := by
    set a' := ann s z i with ha'
    have hr0 : 0 < (a'.radius : ℝ) := a'.radius.2
    have hratio : 0 < cE a'.radius / cD a'.radius := div_pos (hcE _ hr0) (hcD _ hr0)
    have hsub : bad s z i ⊆ e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' a'.radius
        a'.center ∪ {ω | ¬ hIB.Ident a' ω} := by
      intro ω hωb
      by_contra hcon
      simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hcon
      obtain ⟨hlit, hid⟩ := hcon
      simp only [e24FineFailure, mem_ofPred_eq, not_not] at hlit
      have htest := intrinsic_of_mixedSuccess _ _ (hvf _ _ _ _) (hfL _ _ _ _) hr0
        (workingExhaustion (WithLp.ofLp a'.center) a'.radius)
        (exists_workingExhaustion _ hr0) _ _ _ hid.1 hid.2.1 hid.2.2 (le_refl ε')
        (mul_pos (by positivity : 0 < K') hratio).le
        (by
          change K' * (cE a'.radius / cD a'.radius) < 2 * K' * (cE a'.radius / cD a'.radius)
          nlinarith [mul_pos (by positivity : 0 < K') hratio])
        le_rfl hlit
      have hnot : ω ∉ bad s z i := by
        simp only [bad, IntrinsicBlocks.bad, mem_union, mem_ofPred_eq, not_or, not_not]
        exact ⟨htest, hid⟩
      exact hnot hωb
    have hnull : P {ω | ¬ hIB.Ident a' ω} = 0 := ae_iff.mp (hIB.ae_ident a')
    have hle : P (bad s z i) ≤ ENNReal.ofReal p :=
      calc P (bad s z i) ≤ P (e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' a'.radius
            a'.center ∪ {ω | ¬ hIB.Ident a' ω}) := measure_mono hsub
        _ ≤ P (e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' a'.radius a'.center) +
            P {ω | ¬ hIB.Ident a' ω} := measure_union_le _ _
        _ ≤ ENNReal.ofReal p := by rw [hnull, add_zero]; exact hfail _ _
    exact ENNReal.toReal_le_of_le_ofReal hp.le hle
  have htrans (s : ℕ) (z : Rd d) (i : Fin (s / L + 1)) (ω : Ω) (hz : RatCenter z)
      (hωb : ω ∉ bad s z i)
      (hbox : ∀ u v : Osc.box (0 : Rd d) 3,
        |G (e24StageRadius L s i) z (z + (e24StageRadius L s i).1 • (u : Rd d)) ω -
          G (e24StageRadius L s i) z (z + (e24StageRadius L s i).1 • (v : Rd d)) ω| ≤ M) :
      ω ∈ full s z i := by
    set a' := ann s z i with ha'
    have hcen : a'.center = z := center_toRatAnnulus hz _
    have hr0 : 0 < (a'.radius : ℝ) := a'.radius.2
    have hrad : a'.radius = e24StageRadius L s i := rfl
    simp only [bad, IntrinsicBlocks.bad, mem_union, mem_ofPred_eq, not_or, not_not] at hωb
    obtain ⟨htest, hid⟩ := hωb
    have hfs := mixedSuccess_of_intrinsic _ _ (hvf _ _ _ _) (hvf _ _ _ _) hr0
      (workingExhaustion (WithLp.ofLp a'.center) a'.radius)
      (workingExhaustion_subset _ hr0) _ _ _ hid.1 hid.2.1 hid.2.2 htest
    rw [← hcen, ← hrad] at hbox
    have hosc : ∀ x ∈ workingAnnulus (WithLp.ofLp a'.center) a'.radius.1,
        |G a'.radius a'.center (coordEquiv d x) ω -
          G a'.radius a'.center (coordEquiv d (WithLp.ofLp a'.center)) ω| ≤ M := by
      intro x hx
      obtain ⟨hu, hxe⟩ := working_mem_box hr0 hx
      have h0box : (0 : Rd d) ∈ Osc.box (0 : Rd d) 3 := fun j => by simp
      have := hbox ⟨_, hu⟩ ⟨0, h0box⟩
      simp only [smul_zero, add_zero] at this
      rw [hxe]
      exact this
    have hres := mixedSuccess_full_of_fine (D ω).toExtMetric (E ω).toExtMetric (hDL ω) (hEL ω)
      hξ.le (fun x => G a'.radius a'.center (coordEquiv d x) ω)
      (hw _ (hGc _ _ ω) (-ξ) (D ω) (hvalD ω)) (hw _ (hGc _ _ ω) (-ξ) (E ω) (hvalE ω))
      (hw _ (hGc _ _ ω) ξ (D ω) (hvalD ω)) (hw _ (hGc _ _ ω) ξ (E ω) (hvalE ω))
      hr0 hε'0.le (mul_nonneg (by positivity) (div_pos (hcE _ hr0) (hcD _ hr0)).le) hosc hfs
    have hr1 : (a'.radius : ℝ) = (2⁻¹ : ℝ) ^ (s + L * i.val) := by
      rw [hrad]; simp [e24StageRadius]
    have hratio : cE a'.radius / cD a'.radius = dyadicProfileRatio cD cE (s + L * i.val) := by
      rw [dyadicProfileRatio, two_rpow_neg_nat, hr1]
    have e1 : Real.exp (2 * (ξ * M)) * ε' = ε := by
      rw [hε', mul_comm ε, ← mul_assoc, ← Real.exp_add]; simp
    have e2 : Real.exp (2 * (ξ * M)) * (2 * K' * (cE a'.radius / cD a'.radius)) =
        Kf * dyadicProfileRatio cD cE (s + L * i.val) := by
      rw [hKf, ← hratio]; ring
    rw [e1, e2, hr1, hcen] at hres
    exact hres
  have hae := hev (fun _ _ _ => μ0) (fun s z i => G (e24StageRadius L s i) z) bad full
    (fun s z i _ => hG _ _) hI hb htrans
  filter_upwards [hae] with ω hω
  intro R
  filter_upwards [hω R] with s hs
  intro x hx
  have hxbox : coordEquiv d x ∈ Osc.box (0 : Rd d) R := by
    intro j
    have := (norm_le_pi_norm x j).trans hx
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.zero_apply, sub_zero]
    exact this
  obtain ⟨z, -, -, hclose, -, hcount⟩ := hs (coordEquiv d x) hxbox
  refine ⟨WithLp.ofLp z, fun i => ?_, ?_⟩
  · have h := (hclose i).2
    have hr1 : (e24StageRadius L s i).1 = (2⁻¹ : ℝ) ^ (s + L * i.val) := by
      simp [e24StageRadius]
    rw [hr1] at h
    have heq : WithLp.ofLp (coordEquiv d x - z) = x - WithLp.ofLp z := rfl
    rw [heq] at h
    linarith
  · convert hcount using 3
    rfl

/-- **SV-14.11–13 jointly with the repaired independence input.** S14's
`meshCoreEventBound_of_literal_labels` with its separated-label independence supplied by
`SeparatedLabelIndependence_holds` (canonical fine blocks of the lattice sites, every
separation `R ≥ 2ρ`). All other hypotheses are S14's own. -/
theorem meshCoreEventBound_of_blocks {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hns : ∀ q, ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r n x, Measurable (G z r n x))
    (hGa : ∀ z r n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r m a i neg, (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hblocks : SeparatedEdgeBlocksInput P E ξ G cE ρ)
    (R : ℕ) (hR : 2 * ρ ≤ R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBound P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) :=
  meshCoreEventBound_of_literal_labels hd P hW K h hh hsph D E hξ hQ hτ ha hdecay hC₀ hCprof
    cD cE hcD hcE hprofE hprofR hns G hGc hGm hGa hcont hp Cm hCm hYm hmomY R
    (SeparatedLabelIndependence_holds hρ hblocks R hR) Cinv hCinv Lm hY hmom

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.annularMixedDensity_of_coarse_first_repaired
#print axioms PositiveQMetric.Bridges.meshCoreEventBound_of_blocks
