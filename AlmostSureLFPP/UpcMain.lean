import AlmostSureLFPP.UpcFub
import AlmostSureLFPP.UpcTrans
import AlmostSureLFPP.UpcPlane

/-!
# Step C4 (UPPER)

`up_of_dec`: the decomposition `Dec` and the convergence of the comparison family give `UpRow`. The closeness on the product (`near_prod`) is transferred to the convolution of the given field: by `Dec` the fields have the same law up to constants, and the constants are recovered from the pairing with one test function `θ`, `∫θ = 1`, which converges in probability on both sides.

`main_a : Skel.StC4a d`, `main_b : Skel.StC4b`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Upc
variable {d : ℕ}

local instance upcMeasurableSpaceLSC' : MeasurableSpace (LSC d) := borel _
local instance upcBorelSpaceLSC' : BorelSpace (LSC d) := ⟨rfl⟩

/-! ### Constants -/

/-- `∫ φ X` -/
def par (φ : Test d) (X : C(Space d, ℝ)) : ℝ := ∫ x, φ x * X x

theorem measurable_par (φ : Test d) : Measurable (par φ) := by
  have : Measurable fun q : C(Space d, ℝ) × Space d => φ q.2 * q.1 q.2 := (φ.continuous.measurable.comp measurable_snd).mul (continuous_eval.measurable)
  exact this.stronglyMeasurable.integral_prod_right'.measurable

theorem par_int (φ : Test d) (X : C(Space d, ℝ)) : Integrable fun x => φ x * X x := (φ.continuous.mul X.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

theorem par_add (φ : Test d) (X Y : C(Space d, ℝ)) : par φ (X + Y) = par φ X + par φ Y := by
  unfold par
  rw [← integral_add (par_int φ X) (par_int φ Y)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [ContinuousMap.add_apply]; ring)

theorem par_const (φ : Test d) (c : ℝ) : par φ (ContinuousMap.const _ c) = (∫ x, φ x) * c := by
  unfold par; simp only [ContinuousMap.const_apply]; rw [integral_mul_const]

theorem par_pin0 (φ : Test d) (X : C(Space d, ℝ)) : par φ (pin0 X) = par φ X - (∫ x, φ x) * X 0 := by
  have h : X = pin0 X + ContinuousMap.const _ (X 0) := by ext x; simp
  have h1 := congrArg (par φ) h
  rw [par_add, par_const] at h1
  linarith

/-- `X` minus its pairing with `θ` -/
def cen (θ : Test d) (X : C(Space d, ℝ)) : C(Space d, ℝ) := X - ContinuousMap.const _ (par θ X)

theorem cen_pin0 {θ : Test d} (hθ : ∫ x, θ x = 1) (X : C(Space d, ℝ)) : cen θ (pin0 X) = cen θ X := by
  ext x
  simp only [cen, par_pin0, hθ, ContinuousMap.sub_apply, ContinuousMap.const_apply, pin0_apply]
  ring

theorem measurable_cen (θ : Test d) : Measurable (cen θ) := ContinuousMap.measurable_iff_eval.2 fun x => (measurable_eval x).sub (measurable_par θ)

theorem pLSC_const (ψ c : ℝ) (X : C(Space d, ℝ)) : pLSC ψ (X + ContinuousMap.const _ c) = scl (ψ * c) (pLSC ψ X) := lsc_ext fun p => by
  rw [scl_apply]
  change pathMet ψ _ (p.1, p.2) = _ * pathMet ψ _ (p.1, p.2)
  rw [pathMet_apply, pathMet_apply]
  exact PositiveQMetric.Bridges.weightedDistanceIn_add_const ψ X.continuous c univ p.1 p.2

/-- the second coordinate as a function of the field up to constants -/
def outE (θ : Test d) (ψ b : ℝ) (f : ℕ → C(Space d, ℝ)) (X : C(Space d, ℝ)) (i : ℕ) : LSC d := pLSC ψ (nfld ψ b (cen θ X) + f i)

theorem measurable_outE (θ : Test d) (ψ b : ℝ) (f : ℕ → C(Space d, ℝ)) : Measurable (outE θ ψ b f) := measurable_pi_iff.2 fun _ =>
  (Ner.measurable_pLSC ψ).comp (ContinuousMap.measurable_iff_eval.2 fun x => ((measurable_eval x).comp ((measurable_nfld ψ b).comp (measurable_cen θ))).add_const _)

theorem outE_eq (θ : Test d) (ψ b : ℝ) (f : ℕ → C(Space d, ℝ)) (X : C(Space d, ℝ)) (i : ℕ) : outE θ ψ b f X i = scl (-ψ * par θ X) (pLSC ψ (nfld ψ b X + f i)) := by
  rw [neg_mul, ← mul_neg, ← pLSC_const, outE]
  congr 1
  ext x
  simp only [nfld, cen, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

/-! ### The distribution up to constants -/

/-- `h(φ) - (∫φ) h(θ)` -/
def rel (θ : Test d) (h : Distribution d) (φ : Test d) : ℝ := h φ - (∫ x, φ x) * h θ

theorem measurable_rel (θ : Test d) : Measurable (rel θ) := measurable_pi_iff.2 fun φ =>
  (HigherDimLQGMetric.measurable_distOn_apply φ).sub ((HigherDimLQGMetric.measurable_distOn_apply θ).const_mul _)

/-- a measurable function of `h - h(θ)` is a measurable function of the numbers `h(φ) - (∫φ) h(θ)` -/
theorem exists_rel (θ : Test d) {A : Type} [TopologicalSpace A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] {G : Distribution d → A} (hG : Measurable G) :
    ∃ G' : (Test d → ℝ) → A, Measurable G' ∧ ∀ h, G' (rel θ h) = G (addFun h (ContinuousMap.const _ (-h θ))) := by
  let ev : Distribution d → Test d → ℝ := fun h φ => h φ
  have h1 : Measurable[MeasurableSpace.pi.comap ev] G := by
    have h2 : Measurable[MeasurableSpace.pi.comap ev] (id : Distribution d → Distribution d) := by
      let _ : MeasurableSpace (Distribution d) := MeasurableSpace.pi.comap ev
      exact HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => (measurable_pi_apply φ).comp (comap_measurable ev)
    exact hG.comp h2
  obtain ⟨G', h3, h4⟩ := h1.exists_eq_measurable_comp
  refine ⟨G', h3, fun h => ?_⟩
  rw [h4]
  change _ = G' (ev _)
  congr 1
  funext φ
  change _ = h φ + ofCont _ φ
  rw [HigherDimLQGMetric.ofCont_const_apply, rel]
  ring

/-- the first coordinate up to constants -/
theorem out_ew {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (θ : Test d) :
    ∀ᵐ ω ∂P, ∀ f : C(Space d, ℝ), (D (addFun (addFun (h ω) (ContinuousMap.const _ (-h ω θ))) f)).toEpigraph = scl (-ψ * h ω θ) (ewLSC ψ f (D (h ω))) := by
  filter_upwards [ae_ew hD hh] with ω h1 f
  rw [Dir.addFun_add, ← (h1 _).2.2]
  refine lsc_ext fun p => ?_
  rw [(h1 _).2.1, scl_apply, (h1 _).2.1, Dir.expWeight_shift ψ (-h ω θ), neg_mul, ← mul_neg]
  congr 3
  ext x; simp

/-! ### The assembly -/

theorem lift_fst {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₁] {F : ℕ → Ω₁ → ℝ} {G : Ω₁ → ℝ} (h : TendstoInMeasure P₁ F atTop G) :
    TendstoInMeasure (P₁.prod P₂) (fun n p => F n p.1) atTop fun p => G p.1 := fun ε hε => by
  refine (h ε hε).congr fun n => ?_
  have : {p : Ω₁ × Ω₂ | ε ≤ edist (F n p.1) (G p.1)} = {ω | ε ≤ edist (F n ω) (G ω)} ×ˢ univ := by ext p; simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]

theorem up_of_dec [NeZero d] (hd : 2 ≤ d) {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hs : 0 < s) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (W' : World (d := d) P') (κ ϱ : Mollifier d) (k : ℝ)
    (hdec : Dec W' (some κ) k ϱ) (hN : ConvP P' ψ (W'.med (some κ) ψ s) (W'.cut (some κ)) (fun ω => D (W'.h ω))) : UpRow ψ s D ϱ W' (some κ) k := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : SecondCountableTopology (LSC d) := inferInstance
  have : PolishSpace (LSC d) := inferInstance
  have : Nonempty (LSC d) := ⟨pLSC ψ 0⟩
  obtain ⟨Ω₂, _, P₂, _, V, σ, hV, hlaw, -, hpair⟩ := hdec
  intro B hB
  refine ⟨B * (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)), by positivity, @fun Ω _ P _ h hh v b hv hb hbB f _ => ⟨Eventually.of_forall fun n => ((measurable_nfld ψ _).comp ((measurable_mollifiedField ϱ _).comp hh.1.measurable)).aemeasurable, ?_⟩⟩
  set C := B * (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2))
  let w : ℕ → ℝ := fun n => v n - k
  have hw : Tendsto w atTop atTop := tendsto_atTop_add_const_right _ _ hv
  have hr := tendsto_two_rpow hw
  have hh' := W'.isNormalizedLGF
  have hN1 := near_prod hd hD hs W' κ hN hV hw hb hB hbB f
  let Y : ℕ → Ω' × Ω₂ → C(Space d, ℝ) := fun n p => W'.cut (some κ) (dep (w n)) p.1 + dil ((2 : ℝ) ^ (w n)) (V p.2)
  let X : ℕ → Ω → C(Space d, ℝ) := fun n ω => mollifiedField ϱ (dep (v n)) (h ω)
  have hY : ∀ n, Measurable (Y n) := fun n => ContinuousMap.measurable_iff_eval.2 fun x =>
    ((measurable_eval x).comp ((measurable_cut W' κ _).comp measurable_fst)).add ((measurable_eval x).comp ((measurable_dil _).comp (hV.gauss.measurable.comp measurable_snd)))
  have hX : ∀ n, Measurable (X n) := fun n => (measurable_mollifiedField ϱ _).comp hh.1.measurable
  -- pairings
  have pX : ∀ φ : Test d, TendstoInMeasure P (fun n ω => par φ (X n ω)) atTop fun ω => h ω φ := fun φ =>
    tendstoInMeasure_of_tendsto_ae (fun n => ((measurable_par φ).comp (hX n)).aestronglyMeasurable) (Eventually.of_forall fun ω => tendsto_pair ϱ _ φ (tendsto_dep hv))
  have pY : ∀ φ : Test d, TendstoInMeasure (P'.prod P₂) (fun n p => par φ (Y n p)) atTop fun p => W'.h p.1 φ := fun φ => by
    have h1 := hV.pair_small φ hr (P₁ := P'.prod P₂) (X := fun n p => dil ((2 : ℝ) ^ (w n)) (V p.2)) (Eventually.of_forall fun n => ⟨(measurable_dil _).comp (hV.gauss.measurable.comp measurable_snd), by
      have h3 := Measure.map_map (μ := P'.prod P₂) ((measurable_dil ((2 : ℝ) ^ (w n))).comp hV.gauss.measurable) measurable_snd
      rw [(measurePreserving_snd (μ := P') (ν := P₂)).map_eq] at h3
      exact h3.symm⟩)
    have h2 := tendstoInMeasure_add (lift_fst (P₂ := P₂) (hpair φ w hw)) h1
    simp only [add_zero] at h2
    refine h2.congr' (Eventually.of_forall fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun _ => rfl)
    exact (par_add φ _ _).symm
  -- the test function
  let θ : Test d := mollifierTest ϱ (dep 0) 0
  have hθ : ∫ x, θ x = 1 := integral_mollifierTest _ _ _
  obtain ⟨G', hG', hG⟩ := exists_rel θ (measurable_pi_iff.2 fun i => measurable_epi hD (f i) : Measurable fun (g : Distribution d) (i : ℕ) => (D (addFun g (f i))).toEpigraph)
  have aX : ∀ᵐ ω ∂P, G' (rel θ (h ω)) = fun i => scl (-ψ * h ω θ) (ewLSC ψ (f i) (D (h ω))) := (out_ew hD hh θ).mono fun ω h1 => by rw [hG]; exact funext fun i => h1 (f i)
  have aY0 : ∀ᵐ ω ∂P', G' (rel θ (W'.h ω)) = fun i => scl (-ψ * W'.h ω θ) (ewLSC ψ (f i) (D (W'.h ω))) := (out_ew hD hh' θ).mono fun ω h1 => by rw [hG]; exact funext fun i => h1 (f i)
  have aY : ∀ᵐ p ∂(P'.prod P₂), G' (rel θ (W'.h p.1)) = fun i => scl (-ψ * W'.h p.1 θ) (ewLSC ψ (f i) (D (W'.h p.1))) :=
    Measure.quasiMeasurePreserving_fst.ae aY0
  let K : Set ((ℕ → LSC d) × (ℕ → LSC d)) := {p | (fun i => (p.1 i, p.2 i)) ∈ KUp d C}
  have hK : IsClosed K := (isClosed_KUp C).preimage (by fun_prop)
  have hscl : ∀ t (A E : LSC d), (∀ x, E x ≤ ENNReal.ofReal C * A x) → ∀ x, scl t E x ≤ ENNReal.ofReal C * scl t A x := fun t A E h1 x => by
    rw [scl_apply, scl_apply, mul_left_comm]; exact mul_le_mul' le_rfl (h1 x)
  -- the product, up to constants
  have s1 : Nr (P'.prod P₂) K fun n p => (G' (rel θ (W'.h p.1)), outE θ ψ (b n) f (pin0 (Y n p))) := by
    refine Nr.congr (nr_image (isClosed_KUp C) (K' := K) (Φ := fun z => (fun i => scl (-ψ * z.1.1) (z.2 i).1, fun i => scl (-ψ * z.1.2) (z.2 i).2)) ?_ (fun t x hx i => hscl _ _ _ (hx i)) hN1
      (((HigherDimLQGMetric.measurable_distOn_apply θ).comp hh'.1.measurable).comp measurable_fst) (pY θ)) (Eventually.of_forall fun n => aY.mono fun p hp => ?_)
    · refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
      · exact continuous_scl.comp ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))
      · exact continuous_scl.comp ((continuous_const.mul (continuous_snd.comp continuous_fst)).prodMk (continuous_snd.comp ((continuous_apply i).comp continuous_snd)))
    · rw [hp]
      refine Prod.ext rfl (funext fun i => ?_)
      have h1 : outE θ ψ (b n) f (pin0 (Y n p)) = outE θ ψ (b n) f (Y n p) := by unfold outE; rw [cen_pin0 hθ]
      rw [h1]; exact (outE_eq θ ψ (b n) f (Y n p) i).symm
  -- the transfer
  let r : ℕ → C(Space d, ℝ) → Test d → ℝ := fun _ Z φ => par φ Z + -(∫ x, φ x) * par θ Z
  have hrp : ∀ n Z φ, r n (pin0 Z) φ = r n Z φ := fun n Z φ => by simp only [r, par_pin0, hθ]; ring
  have s2 : Nr P K fun n ω => (G' (rel θ (h ω)), outE θ ψ (b n) f (pin0 (X n ω))) := by
    refine transfer_near (P := P) (P' := P'.prod P₂) (H := fun ω => rel θ (h ω)) (H' := fun p => rel θ (W'.h p.1)) (e := fun n ω => pin0 (X n ω)) (e' := fun n p => pin0 (Y n p)) (r := r) ((measurable_rel θ).comp hh.1.measurable) (((measurable_rel θ).comp hh'.1.measurable).comp measurable_fst)
      (fun n => measurable_pin0.comp (hX n)) (fun n => measurable_pin0.comp (hY n)) ?_ (fun n => measurable_pi_iff.2 fun φ => (measurable_par φ).add ((measurable_par θ).const_mul _)) (fun φ => ?_) (fun φ => ?_) hG' (fun n => measurable_outE θ ψ (b n) f) hK s1
    · filter_upwards [hw.eventually_ge_atTop 0] with n hn
      have := hlaw (w n) hn P h hh
      rwa [sub_add_cancel] at this
    · simp only [hrp]
      refine (tendstoInMeasure_add (pX φ) (tendstoInMeasure_const_mul (pX θ) (-(∫ x, φ x)))).congr' (Eventually.of_forall fun n => Eventually.of_forall fun ω => rfl) (Eventually.of_forall fun ω => ?_)
      simp only [rel]; ring
    · simp only [hrp]
      refine (tendstoInMeasure_add (pY φ) (tendstoInMeasure_const_mul (pY θ) (-(∫ x, φ x)))).congr' (Eventually.of_forall fun n => Eventually.of_forall fun ω => rfl) (Eventually.of_forall fun ω => ?_)
      simp only [rel]; ring
  -- the constants back
  refine Nr.congr (nr_image hK (K' := KUp d C) (Φ := fun z i => (scl (ψ * z.1.1) (z.2.1 i), scl (ψ * z.1.2) (z.2.2 i))) ?_ (fun t x hx i => hscl _ _ _ (hx i)) s2 ((HigherDimLQGMetric.measurable_distOn_apply θ).comp hh.1.measurable) (pX θ))
    (Eventually.of_forall fun n => aX.mono fun ω hω => ?_)
  · refine continuous_pi fun i => Continuous.prodMk ?_ ?_
    · exact continuous_scl.comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × (ℕ → LSC d) × (ℕ → LSC d) => (ψ * z.1.1, z.2.1 i))
    · exact continuous_scl.comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × (ℕ → LSC d) × (ℕ → LSC d) => (ψ * z.1.2, z.2.2 i))
  · funext i
    have h1 : outE θ ψ (b n) f (pin0 (X n ω)) i = scl (-ψ * par θ (X n ω)) (pLSC ψ (nfld ψ (b n) (X n ω) + f i)) := by rw [← outE_eq]; unfold outE; rw [cen_pin0 hθ]
    refine Prod.ext ?_ ?_
    · simp only [hω, Function.comp_apply, scl_scl, neg_mul, add_neg_cancel, scl_zero]
    · simp only [h1, scl_scl, neg_mul, add_neg_cancel, scl_zero]; rfl

/-- **C4 (UPPER), `d ≥ 3`** -/
theorem main_a (d : ℕ) [NeZero d] : Skel.StC4a d := by
  intro hd K ϱ ψ q D s _ hD hs _ _ k Ω' _ P' _ W' hW hN
  cases W' with
  | field h hh => cases hW
  | noise hd' K₁ S hS => exact up_of_dec (by omega) hD hs _ _ ϱ k (dec_noise hd' K₁ S hS k ϱ) hN

/-- **C4 (UPPER), `d = 2`** -/
theorem main_b : Skel.StC4b := by
  intro ϱ κ k hle ψ q D s _ hD hs _ _ Ω' _ P' _ W' hW hN
  cases W' with
  | noise hd' K₁ S hS => cases hW
  | field h hh => exact up_of_dec le_rfl hD hs _ κ ϱ k (dec_field ϱ κ k hle h hh) hN

end AlmostSureLFPP.Upc
