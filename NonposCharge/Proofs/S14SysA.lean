import NonposCharge.Proofs.S14Tai
import NonposCharge.Proofs.S10Canon

/-!
# Proposition 14.4 (`prop:axsystem`), first part: the law of `(W, D̄, Ē)`

`γ = noiseLaw S` is the law of the noise and `S₀ = setup₀ S` the setup on the space of noises.
* `IsBar S X B`: `B` is a version of `w ↦ X(H_{0,∞}(w))` on the space of noises which is regular for every outcome and measurable with respect to the noise at `0 < u ≤ 1`; `exists_bar`.
* `law_eq`: the law in Proposition 14.4 is the image of `γ` under `w ↦ (w, B_X w, B_D w)`.
* `ax_noise`, `ax_regular`, `ax_field`: the first two fields, and `D = V.barMet X`, `E = V.barMet D` almost surely for all versions `V` of the fields.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys14
open S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X D : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_{0,∞}` is a function of the noise at `0 < u ≤ 1`. -/
theorem measurable_Hfine_low {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P') :
    Measurable[noiseBlockSigma P' S.W (lowS d)] S.Hfine := by
  refine (@measurable_distOn_iff d ⊤ Ω' (noiseBlockSigma P' S.W (lowS d)) _).2 fun φ => ?_
  refine measurable_noiseBlockSigma ((measurable_distOn_apply φ).comp S.fine.measurable) (f := fineVector K ⟨1, zero_lt_one⟩ φ) ?_ (S.fine.ae_pairing φ)
  filter_upwards [coeFn_fineVector K ⟨1, zero_lt_one⟩ φ] with p hp hpn
  rw [hp, KernelBand.wnsFn]
  exact indicator_of_notMem (fun h : p.1 ∈ Ioo (0 : ℝ) 1 => hpn ⟨⟨h.1, h.2.le⟩, mem_univ _⟩) _

/-- `B` is a version of `w ↦ X(H_{0,∞}(w))` on the space of noises. -/
structure IsBar (S : Setup K P) (X : Distribution d → LSCMetric (Space d)) (B : Noise d → ExtMetric (Space d)) : Prop where
  regular : ∀ w, IsLocallyRegular (B w)
  measurable : Measurable B
  low : Measurable[noiseBlockSigma (noiseLaw S) (setup₀ S).W (lowS d)] B
  ae_eq : ∀ᵐ w ∂noiseLaw S, B w = (setup₀ S).barMet X w

theorem exists_bar (hd : 3 ≤ d) (hξ : 0 < ξ) {q : ℝ} (hX : IsStrongExpMetric ξ q X) (S : Setup K P) : ∃ B, IsBar S X B := by
  classical
  set S₀ := setup₀ S
  have hr := ae_isLocallyRegular_barMet hd hξ hX S₀
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hr)
  have hG : ∀ w, w ∉ N → IsLocallyRegular (S₀.barMet X w) := fun w hw => by_contra fun h => hw (hN h)
  let B : Noise d → ExtMetric (Space d) := fun w => if w ∈ N then pathMet 1 0 else S₀.barMet X w
  have hreg : ∀ w, IsLocallyRegular (B w) := fun w => by
    by_cases hw : w ∈ N
    · simp only [B, ite_eq_left hw]; exact pathMet_isLocallyRegular 1 0
    · simp only [B, ite_eq_right hw]; exact hG w hw
  have hlow : Measurable[noiseBlockSigma (noiseLaw S) S₀.W (lowS d)] B := by
    refine @measurable_extMetric_of_regular d _ (noiseBlockSigma (noiseLaw S) S₀.W (lowS d)) _ hreg ?_
    have hm : Measurable[noiseBlockSigma (noiseLaw S) S₀.W (lowS d)] fun w => (S₀.barMet X w).fam :=
      (@measurable_pi_iff _ _ _ (noiseBlockSigma (noiseLaw S) S₀.W (lowS d)) _ _).2 fun F =>
        (measurable_fam_lsc F).comp (hX.measurable.comp (measurable_Hfine_low S₀))
    have e : (fun w => (B w).fam) = fun w => if w ∈ N then (pathMet 1 0).fam else (S₀.barMet X w).fam := by
      funext w; simp only [B]; split_ifs <;> rfl
    rw [e]
    have hc : Measurable[noiseBlockSigma (noiseLaw S) S₀.W (lowS d)] fun _ : Noise d => (pathMet 1 0 : ExtMetric (Space d)).fam :=
      @measurable_const _ _ _ (noiseBlockSigma (noiseLaw S) S₀.W (lowS d)) _
    exact Measurable.ite (Sys.null_mem_wnsComplete hNm hN0) hc hm
  refine ⟨B, hreg, hlow.mono (wnsComplete_le _ _) le_rfl, hlow, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with w hw
  simp only [B, ite_eq_right hw]; rfl

/-- `X(H_{0,∞})` for any setup is the same function of the noise. -/
theorem IsBar.ae_setup {S : Setup K P} {B : Noise d → ExtMetric (Space d)} (hB : IsBar S X B) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (S' : Setup K P') : ∀ᵐ ω ∂P', S'.barMet X ω = B fun v => S'.W v ω := by
  have hm := (measurable_noise S').aemeasurable (μ := P')
  have hl : P'.map (fun ω v => S'.W v ω) = noiseLaw S := noiseLaw_eq S S'
  have hF : IsFineVersion P' S'.W K ⟨1, zero_lt_one⟩ fun ω => (setup₀ S).Hfine fun v => S'.W v ω := by
    refine ⟨(setup₀ S).fine.measurable.comp (measurable_noise S'), fun φ => ?_⟩
    have h := (setup₀ S).fine.ae_pairing φ
    rw [setup₀_W] at h
    exact ae_of_ae_map hm (by rw [hl]; exact h)
  filter_upwards [fineVersion_ae_eq S'.fine hF, ae_of_ae_map hm (by rw [hl]; exact hB.ae_eq)] with ω h1 h2
  rw [h2, Setup.barMet, h1]; rfl

/-- `(w, B_X w, B_D w)`. -/
def trp (B B' : Noise d → ExtMetric (Space d)) (w : Noise d) : Triple d := (w, B w, B' w)

section Law

variable {S : Setup K P} {B B' : Noise d → ExtMetric (Space d)}

theorem measurable_trp (hB : IsBar S X B) (hB' : IsBar S D B') : Measurable (trp B B') := measurable_id.prodMk (hB.measurable.prodMk hB'.measurable)

theorem law_eq (hB : IsBar S X B) (hB' : IsBar S D B') (ξ : ℝ) (u : Unit) : (S.axData ξ X D).law u = (noiseLaw S).map (trp B B') := by
  rw [noiseLaw, Measure.map_map (measurable_trp hB hB') (measurable_noise S)]
  refine Measure.map_congr ?_
  filter_upwards [hB.ae_setup S, hB'.ae_setup S] with ω h1 h2
  change (_, S.barMet X ω, S.barMet D ω) = (_, _, _)
  rw [h1, h2]

theorem law_fst (hB : IsBar S X B) (hB' : IsBar S D B') : ((noiseLaw S).map (trp B B')).map Prod.fst = noiseLaw S := by
  rw [Measure.map_map measurable_fst (measurable_trp hB hB')]
  exact Measure.map_id

theorem ax_noise (hB : IsBar S X B) (hB' : IsBar S D B') : IsWhiteNoise ((noiseLaw S).map (trp B B')) fun v p => p.1 v :=
  isWhiteNoise_map (W := fun v (p : Triple d) => p.1 v) (fun f => (measurable_pi_apply f).comp measurable_fst) (measurable_trp hB hB') (noiseLaw_isWhiteNoise S)

theorem ax_regular (hB : IsBar S X B) (hB' : IsBar S D B') : ∀ᵐ p ∂(noiseLaw S).map (trp B B'), IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2 := by
  have hm : MeasurableSet {p : Triple d | IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2} :=
    ((measurable_fst.comp measurable_snd) measurableSet_isLocallyRegular).inter ((measurable_snd.comp measurable_snd) measurableSet_isLocallyRegular)
  exact (ae_map_iff (measurable_trp hB hB').aemeasurable hm).2 (Eventually.of_forall fun w => ⟨hB.regular w, hB'.regular w⟩)

/-- Under the law of `(W, D̄, Ē)` the metrics are the functions `B`, `B'` of the noise. -/
theorem ax_bar (hB : IsBar S X B) (hB' : IsBar S D B') : ∀ᵐ p ∂(noiseLaw S).map (trp B B'), p.2.1 = B p.1 ∧ p.2.2 = B' p.1 := by
  have := S10Can.std (d := d)
  have key : ∀ (C : Noise d → ExtMetric (Space d)) (_ : Measurable C) (_ : ∀ w, IsLocallyRegular (C w)) (π : Triple d → ExtMetric (Space d)) (_ : Measurable π)
      (_ : ∀ w, π (trp B B' w) = C w), ∀ᵐ p ∂(noiseLaw S).map (trp B B'), π p = C p.1 := by
    intro C hC hCr π hπ hπC
    have hm : MeasurableSet {p : Triple d | IsLocallyRegular (π p) ∧ (π p).fam = (C p.1).fam} :=
      (hπ measurableSet_isLocallyRegular).inter (measurableSet_eq_fun (measurable_fam.comp hπ) (measurable_fam.comp (hC.comp measurable_fst)))
    have h1 : ∀ᵐ p ∂(noiseLaw S).map (trp B B'), IsLocallyRegular (π p) ∧ (π p).fam = (C p.1).fam :=
      (ae_map_iff (measurable_trp hB hB').aemeasurable hm).2 (Eventually.of_forall fun w => by rw [hπC]; exact ⟨hCr w, rfl⟩)
    filter_upwards [h1] with p hp
    rw [← NonposCharge.famMet_fam hp.1, hp.2, NonposCharge.famMet_fam (hCr _)]
  exact (key B hB.measurable hB.regular _ (measurable_fst.comp measurable_snd) fun _ => rfl).and
    (key B' hB'.measurable hB'.regular _ (measurable_snd.comp measurable_snd) fun _ => rfl)

/-- The metrics are computed from any version of the fields. -/
theorem ax_field (hB : IsBar S X B) (hB' : IsBar S D B') (V : Setup K ((noiseLaw S).map (trp B B'))) (hV : V.W = fun v p => p.1 v) :
    ∀ᵐ p ∂(noiseLaw S).map (trp B B'), p.2.1 = V.barMet X p ∧ p.2.2 = V.barMet D p := by
  filter_upwards [ax_bar hB hB', hB.ae_setup V, hB'.ae_setup V] with p h1 h2 h3
  rw [hV] at h2 h3
  exact ⟨h1.1.trans h2.symm, h1.2.trans h3.symm⟩

theorem ax_lev (hB : IsBar S X B) (hB' : IsBar S D B') (V : Setup K ((noiseLaw S).map (trp B B'))) (hV : V.W = fun v p => p.1 v) :
    ∀ᵐ p ∂(noiseLaw S).map (trp B B'), V.levels p = fun i => (lev S p.1 i : Space d → ℝ) := by
  filter_upwards [ae_levels V (setup₀ S) measurable_fst.aemeasurable (law_fst hB hB') fun v p => by rw [setup₀_W, hV]] with p h
  funext i x
  exact congrArg (fun g : C(Space d, ℝ) => g x) (h i)

end Law

end NonposCharge.Proofs.Sys14
