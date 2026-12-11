import PositiveQMetric.Bridges.IndepArrayBlocks
import PositiveQMetric.Bridges.IndepRepairedS14

/-!
# INDEP-1: E-24's and §13.2's density consumers from the array input

The repaired consumers of `IndepRepairedE24.lean` and `IndepRepairedS14.lean`, with the named input
`IntrinsicBlocks` (identification with closed-set constrained metrics) replaced by `ArrayBlocks`:
identification of the fine metrics' internal metrics on **open** sets by lower envelopes of
rational arrays read off the blocks. This is the form in which an enhanced limit identifies its
metric (Proposition 12.11, `ae_code`). The proofs are those of the repaired consumers, with the
sandwich applied through `ArrayBlocks.test_of_mixedSuccess` (S') and
`ArrayBlocks.mixedSuccess_of_test` (I'). Conclusions verbatim: `S14.AnnularMixedDensityInput`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open HigherDimLFPP S14

/-- **E-24's Lemma 2.9 for the §13.2 labels from the array input.** -/
theorem e24_annularMixedDensityInput_arrays {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (W : WN d → Ω → ℝ) (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {a b δ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hab : a < b) (hδ : 0 ≤ δ) (hsmall : δ < a/8)
    (U : Set (Rd d)) (hU : ∀ u ∈ U, a < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < b)
    (D E : Ω → LSCMetric (Fin d → ℝ)) (cD cE R : ℝ → ℝ)
    (hRm : ∀ m : ℕ, R ((2⁻¹ : ℝ) ^ m) = S14.dyadicProfileRatio cD cE m)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (G : ℝ → Ω → (Fin d → ℝ) → ℝ)
    (hGD : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (D ω).toExtMetric.val))
    (hGE : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (E ω).toExtMetric.val))
    (hGD' : ∀ r ω, Continuous ((fun x => Real.exp (ξ * G r ω x)) ∘ (D ω).toExtMetric.val))
    (hGE' : ∀ r ω, Continuous ((fun x => Real.exp (ξ * G r ω x)) ∘ (E ω).toExtMetric.val))
    (hDL : ∀ ω, (D ω).toExtMetric.IsLength) (hEL : ∀ ω, (E ω).toExtMetric.IsLength)
    (hvalD : ∀ ω, Continuous (D ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E ω).toExtMetric.val)
    (hR : ∀ r, 0 < r → 0 < R r)
    (hfull : S14.FullMixedEventBound P D E R)
    (hcoarse : E24CoarseFieldInput P W K γ G)
    (hIB : ArrayBlocks P
      (fun a ω => (D ω).toExtMetric.weighted _ (hGD a.radius ω) (fun _ => Real.exp_pos _))
      (fun a ω => (E ω).toExtMetric.weighted _ (hGE a.radius ω) (fun _ => Real.exp_pos _)) U δ) :
    S14.AnnularMixedDensityInput P (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric)
      cD cE := by
  -- regularity of the fine metrics
  have hvfD : ∀ r ω, Continuous ((D ω).toExtMetric.weighted _ (hGD r ω)
      (fun _ => Real.exp_pos _)).val := fun r ω =>
    (hvalD ω).comp ((D ω).toExtMetric.continuous_from_weighted _ (hGD r ω) _)
  have hvfE : ∀ r ω, Continuous ((E ω).toExtMetric.weighted _ (hGE r ω)
      (fun _ => Real.exp_pos _)).val := fun r ω =>
    (hvalE ω).comp ((E ω).toExtMetric.continuous_from_weighted _ (hGE r ω) _)
  have hfEL : ∀ r ω, ((E ω).toExtMetric.weighted _ (hGE r ω) (fun _ => Real.exp_pos _)).IsLength :=
    fun r ω => (E ω).toExtMetric.weighted_isLength _ (hGE r ω) _
  obtain ⟨L, κ, N, hL, hκ, hκa, hN, hdens⟩ :=
    e24_every_point_rational_grid P W hW K γ (R := 3) (by norm_num) ha hab hδ hsmall U hU
  refine ⟨L, 1/8, hL, by norm_num, by norm_num, fun ε hε q hq => ?_⟩
  obtain ⟨M, p, hM, hp, ht⟩ := hdens q hq
  set c : ℝ := Real.exp (2 * (ξ * M)) with hc
  have hcpos : 0 < c := Real.exp_pos _
  obtain ⟨K', M', hK', -, hfine⟩ := S14.exists_fine_mixedSuccess P D E R hξ G hGD hGE hEL hR
    hfull (e24_coarseOscillationInput hW hcoarse) (ε / c) p (div_pos hε hcpos) hp
  refine ⟨c * (2 * K'), 3, by positivity, by norm_num, ?_⟩
  have hrad (s : ℕ) (i : Fin (s/L+1)) :
      (e24StageRadius L s i).1 = (2⁻¹ : ℝ) ^ (s + L * i.val) := by
    change (1/2 : ℝ) ^ _ = _
    rw [one_div]
  let ann : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), RatAnnulus d := fun s z i =>
    toRatAnnulus z (s + L * i.val)
  let Acoef : RatAnnulus d → ℝ := fun a' => 2 * K' * R a'.radius
  let bad : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Set Ω := fun s z i =>
    hIB.bad (ε / c) (Acoef (ann s z i)) 3 (ann s z i)
  let full : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Set Ω := fun s z i =>
    {ω | S14.MixedSuccess (D ω).toExtMetric (E ω).toExtMetric ε
      (c * (2 * K') * S14.dyadicProfileRatio cD cE (s + L * i.val)) 3 (WithLp.ofLp z)
      ((2⁻¹ : ℝ) ^ (s + L * i.val))}
  let Gs : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Rd d → Ω → ℝ := fun s z i x ω =>
    G (e24StageRadius L s i).1 ω (WithLp.ofLp x) - G (e24StageRadius L s i).1 ω (WithLp.ofLp z)
  have hver (s : ℕ) (z : Rd d) (i : Fin (s/L+1)) (_hz : RatCenter z) :
      E24IsCoarseIncrement P W K (e24SplitScale γ (e24StageRadius L s i))
        (Measure.dirac 0).toProbabilityMeasure z (Gs s z i) :=
    e24_coarseIncrement_of_input hcoarse _ z
  have hI (s : ℕ) (z : Rd d) (hz : RatCenter z)
      (hS : Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
        (e24Footprint U δ z (e24StageRadius L s j)))) : iIndepSet (bad s z) P := by
    have hS' : Pairwise fun i j => Disjoint
        (e24Footprint U δ (ann s z i).center (ann s z i).radius)
        (e24Footprint U δ (ann s z j).center (ann s z j).radius) := by
      intro i j hij
      have h := hS hij
      simp only [ann, center_toRatAnnulus hz]
      exact h
    exact hIB.iIndepSet_bad (fun _ => ε / c) Acoef (fun _ => 3) (ann s z) hS'
  have hb (s : ℕ) (z : Rd d) (i : Fin (s/L+1)) (hz : RatCenter z) :
      P.real (bad s z i) ≤ p := by
    set a' := ann s z i with ha'
    have hr0 : 0 < (e24StageRadius L s i).1 := (e24StageRadius L s i).2
    obtain ⟨event, hev, hω⟩ := hfine (WithLp.ofLp z) (e24StageRadius L s i).1 hr0
    have hRr : 0 < R (e24StageRadius L s i).1 := hR _ hr0
    have hsub : bad s z i ⊆ eventᶜ ∪ {ω | ¬ hIB.Ident a' ω} := by
      intro ω hωb
      by_contra hcon
      simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq] at hcon
      obtain ⟨hωe, hid⟩ := hcon
      have hlit := (hω ω hωe).2
      have hcen : WithLp.ofLp a'.center = WithLp.ofLp z := by
        rw [ha', center_toRatAnnulus hz]
      have htest : IntrinsicSuccess (hIB.dA a' (hIB.blocks.Y a' ω)) (hIB.eA a' (hIB.blocks.Y a' ω))
          (hIB.eK a' (hIB.blocks.Y a' ω)) (ε / c) (Acoef a') 3 (WithLp.ofLp a'.center)
          a'.radius := by
        refine hIB.test_of_mixedSuccess a' ω hid (hvfE _ ω) (hfEL _ ω) le_rfl
          (mul_nonneg hK'.le hRr.le) ?_ le_rfl ?_
        · change K' * R (e24StageRadius L s i).1 < 2 * K' * R (e24StageRadius L s i).1
          nlinarith [mul_pos hK' hRr]
        · rw [hcen]
          exact hlit
      have hnot : ω ∉ bad s z i := by
        simp only [bad, ArrayBlocks.bad, mem_union, mem_ofPred_eq, not_or, not_not]
        exact ⟨htest, hid⟩
      exact hnot hωb
    have hnull : P {ω | ¬ hIB.Ident a' ω} = 0 := ae_iff.mp (hIB.ae_ident a')
    have hle : P (bad s z i) ≤ ENNReal.ofReal p :=
      calc P (bad s z i) ≤ P (eventᶜ ∪ {ω | ¬ hIB.Ident a' ω}) := measure_mono hsub
        _ ≤ P eventᶜ + P {ω | ¬ hIB.Ident a' ω} := measure_union_le _ _
        _ = P eventᶜ := by rw [hnull, add_zero]
        _ ≤ ENNReal.ofReal p := hev
    exact ENNReal.toReal_le_of_le_ofReal hp.le hle
  have htr (s : ℕ) (z : Rd d) (i : Fin (s/L+1)) (ω : Ω) (hz : RatCenter z)
      (hωb : ω ∉ bad s z i)
      (hosc' : ∀ u v : Osc.box (0 : Rd d) 3,
        |Gs s z i (z+(e24StageRadius L s i).1 • (u : Rd d)) ω -
          Gs s z i (z+(e24StageRadius L s i).1 • (v : Rd d)) ω| ≤ M) :
      ω ∈ full s z i := by
    set a' := ann s z i with ha'
    set r := (e24StageRadius L s i).1 with hr
    have hr0 : 0 < r := (e24StageRadius L s i).2
    have hcen : WithLp.ofLp a'.center = WithLp.ofLp z := by
      rw [ha', center_toRatAnnulus hz]
    simp only [bad, ArrayBlocks.bad, mem_union, mem_ofPred_eq, not_or, not_not] at hωb
    obtain ⟨htest, hid⟩ := hωb
    have hfs0 := hIB.mixedSuccess_of_test a' ω hid (hvfD _ ω) (hvfE _ ω) htest
    rw [hcen] at hfs0
    have hfs : S14.MixedSuccess
        ((D ω).toExtMetric.weighted _ (hGD r ω) (fun _ => Real.exp_pos _))
        ((E ω).toExtMetric.weighted _ (hGE r ω) (fun _ => Real.exp_pos _))
        (ε / c) (2 * K' * R r) 3 (WithLp.ofLp z) r := hfs0
    have hwa : ∀ x ∈ S14.workingAnnulus (WithLp.ofLp z) r,
        |G r ω x - G r ω (WithLp.ofLp z)| ≤ M := by
      intro x hx
      let u : Rd d := WithLp.toLp 2 (r⁻¹ • (x - WithLp.ofLp z))
      have hu : u ∈ Osc.box (0 : Rd d) 3 := by
        intro j
        have hj : |x j - WithLp.ofLp z j| ≤ ‖x - WithLp.ofLp z‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - WithLp.ofLp z) j
        have hlt := hx.2
        change |r⁻¹ * (x j - WithLp.ofLp z j) - 0| ≤ 3
        rw [sub_zero, abs_mul, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0]
        linarith
      have h0 : (0 : Rd d) ∈ Osc.box (0 : Rd d) 3 := by
        intro j
        simp
      have hux : WithLp.ofLp (z + r • u) = x := by
        simp only [u, WithLp.ofLp_add, WithLp.ofLp_smul, smul_smul,
          mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
      have h := hosc' ⟨u, hu⟩ ⟨0, h0⟩
      simp only [Gs, smul_zero, add_zero, sub_self, hux] at h
      simpa using h
    have hRr : 0 < R r := hR r hr0
    have hfull' := S14.mixedSuccess_full_of_fine (D ω).toExtMetric (E ω).toExtMetric
      (hDL ω) (hEL ω) hξ (G r ω) (hGD r ω) (hGE r ω) (hGD' r ω) (hGE' r ω) hr0
      (div_pos hε hcpos).le (by positivity) hwa hfs
    have e1 : Real.exp (2 * (ξ * M)) * (ε / c) = ε := by
      rw [← hc]; field_simp
    have e2 : Real.exp (2 * (ξ * M)) * (2 * K' * R r) =
        c * (2 * K') * S14.dyadicProfileRatio cD cE (s + L * i.val) := by
      rw [← hc, hr, hrad, hRm]; ring
    rw [e1, e2, hr, hrad] at hfull'
    exact hfull'
  have hae := ht (fun _ _ _ => (Measure.dirac 0).toProbabilityMeasure) Gs bad full
    hver hI hb htr
  filter_upwards [hae] with ω hω
  intro Rb
  filter_upwards [hω Rb] with s hs
  intro x hx
  have hxbox : WithLp.toLp 2 x ∈ Osc.box (0 : Rd d) Rb := by
    intro j
    have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    change |x j - 0| ≤ (Rb : ℝ)
    rw [sub_zero]
    exact hj.trans hx
  obtain ⟨z, -, -, hclose, -, hcount⟩ := hs (WithLp.toLp 2 x) hxbox
  refine ⟨WithLp.ofLp z, fun i => ?_, ?_⟩
  · have h1 := (hclose i).1
    have he : ‖x - WithLp.ofLp z‖ = ‖WithLp.ofLp (z - WithLp.toLp 2 x)‖ := by
      rw [norm_sub_rev, WithLp.ofLp_sub, WithLp.ofLp_toLp]
    rw [he, ← hrad]
    have hr0 := (e24StageRadius L s i).2
    calc ‖WithLp.ofLp (z - WithLp.toLp 2 x)‖ ≤ κ * (e24StageRadius L s i).1 := h1
      _ < 1/8 * (e24StageRadius L s i).1 := by
        apply mul_lt_mul_of_pos_right _ hr0
        linarith
  · exact hcount


/-- **SV-14.18's density input from the array input.** -/
theorem annularMixedDensity_of_coarse_first_arrays {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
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
    (hIB : ArrayBlocks P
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
      have htest := hIB.test_of_mixedSuccess a' ω hid (hvf _ _ _ _) (hfL _ _ _ _) (le_refl ε')
        (mul_pos (by positivity : 0 < K') hratio).le
        (by
          change K' * (cE a'.radius / cD a'.radius) < 2 * K' * (cE a'.radius / cD a'.radius)
          nlinarith [mul_pos (by positivity : 0 < K') hratio])
        le_rfl hlit
      have hnot : ω ∉ bad s z i := by
        simp only [bad, ArrayBlocks.bad, mem_union, mem_ofPred_eq, not_or, not_not]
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
    simp only [bad, ArrayBlocks.bad, mem_union, mem_ofPred_eq, not_or, not_not] at hωb
    obtain ⟨htest, hid⟩ := hωb
    have hfs := hIB.mixedSuccess_of_test a' ω hid (hvf _ _ _ _) (hvf _ _ _ _) htest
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

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.e24_annularMixedDensityInput_arrays
#print axioms PositiveQMetric.Bridges.annularMixedDensity_of_coarse_first_arrays
