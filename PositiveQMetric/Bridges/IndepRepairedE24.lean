import PositiveQMetric.Bridges.IndepRepaired
import PositiveQMetric.Prelim.E24MixedDensity

/-!
# INDEP-1, repairs F1 + F2: E-24's mixed-success density from the intrinsic tests

E-24's `e24_annularMixedDensityInput` derives `S14.AnnularMixedDensityInput` (Lemma 2.9 for the
§13.2 mixed-success labels) from the named input `E24FineMixedIndependenceInput`, which asks for
independence of the literal fine failure events at every real annulus (findings F1, F2).

`e24_annularMixedDensityInput_repaired` reaches the same conclusion with the paper's labels:

* the fine label of a candidate annulus is the **intrinsic** test failure of its block
  (`IntrinsicBlocks.bad`), which is universally measurable in the block code; their
  independence on disjoint footprints is `IntrinsicBlocks.iIndepSet_bad` (Proposition 12.17 /
  SV-12.16 through the enhanced limit);
* labels are needed only at **rational centers and dyadic radii**
  (`e24_every_point_rational_grid`, repair F2);
* the failure probability comes from the literal fine success with the smaller D-coefficient
  `K'·R(r)` (SV-14.17, `S14.exists_fine_mixedSuccess`) and the sandwich (S)
  `intrinsic_of_mixedSuccess` at coefficient `2K'·R(r)`;
* the transfer is (I) `mixedSuccess_of_intrinsic` followed by S14's restoration
  `mixedSuccess_full_of_fine`.

Compared with E-24's theorem, the named input `hind` is replaced by `IntrinsicBlocks` for the
actual fine metrics `e^{-ξ G_r}·D`, `e^{-ξ G_r}·E`, and continuity of the identity maps of `D`
and `E` to the Euclidean topology is added (as in S14's bridged density theorem, `hvalD`,
`hvalE`; Proposition 12.7 / Corollary 12.12 for canonical metrics).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open HigherDimLFPP

/-- The rational annulus with center `z` (rational coordinates read off `z`) and radius
`2^{-n}`. -/
def toRatAnnulus {d : ℕ} (z : Rd d) (n : ℕ) : RatAnnulus d :=
  (fun i => if h : ∃ q : ℚ, z i = q then h.choose else 0, n)

theorem center_toRatAnnulus {d : ℕ} {z : Rd d} (hz : RatCenter z) (n : ℕ) :
    (toRatAnnulus z n).center = z := by
  ext i
  simp only [RatAnnulus.center, toRatAnnulus, PiLp.toLp_apply]
  rw [dite_eq_left_of_eq_true (eq_true (hz i))]
  exact (hz i).choose_spec.symm

/-- **E-24's Lemma 2.9 for the §13.2 labels, repaired (F1 + F2).** -/
theorem e24_annularMixedDensityInput_repaired {Ω : Type*} [MeasurableSpace Ω]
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
    (hIB : IntrinsicBlocks P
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
        refine intrinsic_of_mixedSuccess _ _ (hvfE _ ω) (hfEL _ ω) a'.radius.2
          (workingExhaustion (WithLp.ofLp a'.center) a'.radius)
          (exists_workingExhaustion _ a'.radius.2) _ _ _ hid.1 hid.2.1 hid.2.2 le_rfl
          (mul_nonneg hK'.le hRr.le) ?_ le_rfl ?_
        · change K' * R (e24StageRadius L s i).1 < 2 * K' * R (e24StageRadius L s i).1
          nlinarith [mul_pos hK' hRr]
        · rw [hcen]
          exact hlit
      have hnot : ω ∉ bad s z i := by
        simp only [bad, IntrinsicBlocks.bad, mem_union, mem_ofPred_eq, not_or, not_not]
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
    simp only [bad, IntrinsicBlocks.bad, mem_union, mem_ofPred_eq, not_or, not_not] at hωb
    obtain ⟨htest, hid⟩ := hωb
    have hfs0 := mixedSuccess_of_intrinsic _ _ (hvfD _ ω) (hvfE _ ω) a'.radius.2
      (workingExhaustion (WithLp.ofLp a'.center) a'.radius)
      (workingExhaustion_subset _ a'.radius.2) _ _ _ hid.1 hid.2.1 hid.2.2 htest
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

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.center_toRatAnnulus
#print axioms PositiveQMetric.Bridges.e24_annularMixedDensityInput_repaired
