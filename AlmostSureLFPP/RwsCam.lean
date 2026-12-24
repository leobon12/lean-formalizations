import AlmostSureLFPP.RwsCpt

/-!
# C7: the limit law of a scheme, and (S2)

`T3` is the map `(W, M, M') ↦ (W, inf_F M^F, inf_F M'^F)`; `law ν` the image law. `cam`: the Cameron-Martin formula (S2).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can
open scoped NNReal ENNReal unitInterval BoundedContinuousFunction

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

def T3 (p : Noise d × FamLSC d × FamLSC d) : Triple d := (p.1, famMet p.2.1, famMet p.2.2)

/-- the law of `(W, D, E)` -/
def law (ν : NoiseLaw d (FamLSC d × FamLSC d)) : Measure (Triple d) := ν.toMeasure.map T3

theorem LimO.psi {M : FamLSC d} (h : LimO M) : IsLocallyRegular (famMet M) ∧ (famMet M).fam = psi M := ⟨h.reg, S10Loc.famMet_fam h.reg h.out⟩

theorem aemeasurable_T3 {μ : Measure (Noise d × FamLSC d × FamLSC d)} (h : ∀ᵐ p ∂μ, LimO p.2.1 ∧ LimO p.2.2) : AEMeasurable T3 μ :=
  measurable_fst.aemeasurable.prodMk ((aemeasurable_famMet (measurable_fst.comp measurable_snd) (h.mono fun _ hp => hp.1.psi)).prodMk
    (aemeasurable_famMet (measurable_snd.comp measurable_snd) (h.mono fun _ hp => hp.2.psi)))

variable [NeZero d] {K : NoiseKernel d} {γ : Measure (Noise d)} {S₀ : Setup K γ} {ξ : ℝ} {e₁ e₂ : ℕ → ℕ → Noise d → ExtMetric (Space d)} {k₁ k₂ : ℕ → ℕ → PosReal} {κ₁ κ₂ : ℕ → PosReal}
  {ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)}

section Law
variable (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν)
include H

theorem IsSch.prob (j : ℕ) : IsProbabilityMeasure (ν j).toMeasure :=
  isProbabilityMeasure_of_tendsto (fun n => S₀.isProbabilityMeasure_lawWith ((H.c₁.meas n j).prodMk (H.c₂.meas n j)).aemeasurable) (H.lim j)

theorem IsSch.fst (j : ℕ) : (ν j).toMeasure.map Prod.fst = γ := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have h : ν j ∈ lawSet (noiseLaw S₀) (FamLSC d × FamLSC d) := mem_lawSet_of_tendsto (fun n => lawWith_mem S₀ ((H.c₁.meas n j).prodMk (H.c₂.meas n j))) (H.lim j)
  exact Eq.trans h (noiseLaw_self H.W)

theorem IsSch.aem (j : ℕ) : AEMeasurable T3 (ν j).toMeasure := aemeasurable_T3 (H.lo j)

theorem IsSch.law_prob (j : ℕ) : IsProbabilityMeasure (law (ν j)) :=
  have := H.prob j
  (Measure.isProbabilityMeasure_map_iff (H.aem j)).2 inferInstance

theorem IsSch.law_fst (j : ℕ) : (law (ν j)).map Prod.fst = γ := by
  rw [law, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (H.aem j)]
  exact H.fst j

theorem IsSch.law_reg (j : ℕ) : ∀ᵐ p ∂law (ν j), IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2 := by
  have hm : MeasurableSet {p : Triple d | IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2} :=
    ((measurable_fst.comp measurable_snd) measurableSet_isLocallyRegular).inter ((measurable_snd.comp measurable_snd) measurableSet_isLocallyRegular)
  exact (ae_map_iff (H.aem j) hm).2 ((H.lo j).mono fun p hp => ⟨hp.1.reg, hp.2.reg⟩)

theorem IsSch.law_noise (j : ℕ) : IsWhiteNoise (law (ν j)) fun v p => p.1 v := by
  have hγ := noiseLaw_isWhiteNoise S₀
  rw [noiseLaw_self H.W] at hγ
  refine ⟨fun f => (measurable_pi_apply f).comp measurable_fst, fun {ι} _ f c => ?_⟩
  have hs : Measurable fun w : Noise d => ∑ i, c i * w (f i) := Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply (f i))
  refine ⟨(hs.comp measurable_fst).aemeasurable, ?_⟩
  have h2 : (law (ν j)).map (fun p => ∑ i, c i * p.1 (f i)) = ((law (ν j)).map Prod.fst).map fun w => ∑ i, c i * w (f i) := (Measure.map_map hs measurable_fst).symm
  rw [h2, H.law_fst]
  exact (hγ.hasLaw f c).map_eq

theorem IsSch.lev (j : ℕ) (V : Setup K (law (ν j))) (hV : V.W = fun v p => p.1 v) : ∀ᵐ p ∂law (ν j), ∀ i : ℕ, V.sharp i p = S₀.sharp i p.1 :=
  ae_levels V S₀ measurable_fst.aemeasurable (H.law_fst j) fun v p => by rw [H.W, hV]

end Law

/-! ### (S2) -/

omit [NeZero d] in
theorem ew_shift (ξ : ℝ) (v : TestNoise d) : ew (ξ • TC v K) = fun x => Real.exp (ξ * v.T K x) := rfl

/-- the weight rule for deterministic weights -/
theorem ae_weyl_det {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {f : ℕ → Noise d → X} (hf : ∀ n, Measurable (f n)) {μ : NoiseLaw d X}
    (hlim : Tendsto (fun n => S₀.lawWith (f n)) atTop (𝓝 μ)) {a b : X → FamLSC d}
    (ha : Continuous a) (ham : Measurable a) (hb : Continuous b) (hbm : Measurable b) {E : ℕ → Noise d → ExtMetric (Space d)} (hE : ∀ n ω, IsLocallyRegular (E n ω))
    {h : ℕ → C(Space d, ℝ)} {h₀ : C(Space d, ℝ)} (hh : Tendsto h atTop (𝓝 h₀)) (haf : ∀ n ω, a (f n ω) = (E n ω).fam)
    (hbf : ∀ n ω, b (f n ω) = (weylMet (E n ω) (ew (h n))).fam) (hLa : ∀ᵐ p ∂μ.toMeasure, LimO (a p.2)) (hLb : ∀ᵐ p ∂μ.toMeasure, LimO (b p.2)) :
    ∀ᵐ p ∂μ.toMeasure, famMet (b p.2) = weylMet (famMet (a p.2)) (ew h₀) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  filter_upwards [ae_limit S₀ hf hlim (g := fun x => (a x, b x)) (ha.prodMk hb) (ham.prodMk hbm) (𝒢 := {fun _ => univ})
    (fun ε _ => ⟨_, rfl, fun n => by rw [compl_univ, measure_empty]; exact zero_le⟩), hLa, hLb] with p hp ha' hb'
  obtain ⟨_, -, n, ω, hn, -, G⟩ := hp
  have h2 : Tendsto (fun k => a (f (n k) (ω k))) atTop (𝓝 (a p.2)) := (continuous_fst.tendsto _).comp G
  have h3 : Tendsto (fun k => b (f (n k) (ω k))) atTop (𝓝 (b p.2)) := (continuous_snd.tendsto _).comp G
  simp only [haf, hbf] at h2 h3
  exact famMet_weyl (fun k => hE (n k) (ω k)) (tendsto_pi_nhds.1 h2) ha' (hh.comp (tendsto_atTop_mono hn tendsto_id)) (tendsto_pi_nhds.1 h3) hb'

theorem cam_approx (hW : S₀.W = fun v w => w v) (v : WhiteNoiseIndex d) {X : Type*} [MeasurableSpace X] {a b : Noise d → X} (ha : Measurable a) (h : ∀ᵐ w ∂γ, b w = a (shiftNoise v w)) :
    γ.map (fun w => (shiftNoise v fun u => S₀.W u w, b w)) = (S₀.lawWith a).toMeasure.withDensity fun p => cmDensity v p.1 := by
  have hs := measurable_shiftNoise (d := d) v
  have h1 := Sys14.noiseLaw_shift S₀ v
  rw [noiseLaw_self hW] at h1
  have hP : Measurable fun w => (w, a w) := measurable_id.prodMk ha
  have e : γ.map (fun w => (shiftNoise v fun u => S₀.W u w, b w)) = (γ.map (shiftNoise v)).map fun w => (w, a w) := by
    rw [Measure.map_map hP hs]
    refine Measure.map_congr ?_
    filter_upwards [h] with w hw
    rw [hW, hw]; rfl
  rw [e, h1, lawWith_self hW]
  exact map_withDensity_comp γ hP (g := fun p : Noise d × X => cmDensity v p.1) ((measurable_cmDensity v).comp measurable_fst)

/-- **(S2)** -/
theorem IsSch.cam (hξ : 0 < ξ) (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) (v : TestNoise d) :
    (law (ν 0)).map (fun p => (shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x), weylMet p.2.2 fun x => Real.exp (ξ * v.T K x))) =
      (law (ν 0)).withDensity fun p => cmDensity v.toL2 p.1 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨f₁, ft₁, fs₁⟩ := H.c₁.shift v
  obtain ⟨f₂, ft₂, fs₂⟩ := H.c₂.shift v
  let a : ℕ → Noise d → FamLSC d × FamLSC d := fun n => pr e₁ e₂ n 0
  let b : ℕ → Noise d → FamLSC d × FamLSC d := fun n w => ((weylMet (e₁ n 0 w) (ew (ξ • f₁ n))).fam, (weylMet (e₂ n 0 w) (ew (ξ • f₂ n))).fam)
  have ha : ∀ n, Measurable (a n) := fun n => (H.c₁.meas n 0).prodMk (H.c₂.meas n 0)
  have hb : ∀ n, Measurable (b n) := fun n => (measurable_weyl (H.c₁.reg n 0) (H.c₁.meas n 0) (f := fun _ => ξ • f₁ n) measurable_const).prodMk
    (measurable_weyl (H.c₂.reg n 0) (H.c₂.meas n 0) (f := fun _ => ξ • f₂ n) measurable_const)
  obtain ⟨φ, hφ, μ, hμm, hμ⟩ := exists_subseq S₀ (f := fun n w => (a n w, b n w)) fun n => (ha n).prodMk (hb n)
  have hφ' := hφ.tendsto_atTop
  have hμP := isProbabilityMeasure_of_mem hμm
  have hν := (H.lim 0).comp hφ'
  have hab : ∀ n, Measurable fun w => (a (φ n) w, b (φ n) w) := fun n => (ha _).prodMk (hb _)
  have hf1 : Measurable (Prod.map id Prod.fst : Noise d × (FamLSC d × FamLSC d) × (FamLSC d × FamLSC d) → _) := measurable_id.prodMap measurable_fst
  have hmarg : μ.toMeasure.map (Prod.map id Prod.fst) = (ν 0).toMeasure := marg_eq S₀ hab hμ continuous_fst measurable_fst hν
  have hshift := shift_limit S₀ (fun n => ha (φ n)) (fun n => hb (φ n)) hμ hν v.toL2 (by
    filter_upwards [hφ'.eventually fs₁, hφ'.eventually fs₂] with n h1 h2
    refine cam_approx H.W v.toL2 (ha _) ?_
    filter_upwards [h1, h2] with w h3 h4
    exact Prod.ext (congrArg ExtMetric.fam h3.symm) (congrArg ExtMetric.fam h4.symm))
  have hA : Measurable fun p : Noise d × (FamLSC d × FamLSC d) × (FamLSC d × FamLSC d) => (shiftNoise v.toL2 p.1, p.2.2) :=
    ((measurable_shiftNoise _).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hla : ∀ᵐ p ∂μ.toMeasure, LimO p.2.1.1 ∧ LimO p.2.1.2 := ae_of_ae_map hf1.aemeasurable (hmarg ▸ H.lo 0)
  have hac := withDensity_absolutelyContinuous (ν 0).toMeasure fun p => cmDensity v.toL2 p.1
  have hlb : ∀ᵐ p ∂μ.toMeasure, LimO p.2.2.1 ∧ LimO p.2.2.2 := ae_of_ae_map hA.aemeasurable (hshift ▸ hac.ae_le (H.lo 0))
  have w₁ := ae_weyl_det hab hμ (a := fun q => q.1.1) (b := fun q => q.2.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (E := fun n => e₁ (φ n) 0) (fun n => H.c₁.reg _ _)
    ((ft₁.comp hφ').const_smul ξ) (fun _ _ => rfl) (fun _ _ => rfl) (hla.mono fun p hp => hp.1) (hlb.mono fun p hp => hp.1)
  have w₂ := ae_weyl_det hab hμ (a := fun q => q.1.2) (b := fun q => q.2.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (E := fun n => e₂ (φ n) 0) (fun n => H.c₂.reg _ _)
    ((ft₂.comp hφ').const_smul ξ) (fun _ _ => rfl) (fun _ _ => rfl) (hla.mono fun p hp => hp.2) (hlb.mono fun p hp => hp.2)
  -- the images
  have hreg := H.law_reg 0
  have hR : AEMeasurable (fun p : Triple d => ((shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x), weylMet p.2.2 fun x => Real.exp (ξ * v.T K x)) : Triple d)) (law (ν 0)) :=
    ((measurable_shiftNoise _).comp measurable_fst).aemeasurable.prodMk
      ((Win.aemeasurable_tilt hξ.le (g := fun _ => TC v K) aemeasurable_const (measurable_fst.comp measurable_snd).aemeasurable (hreg.mono fun p hp => hp.1)).prodMk
        (Win.aemeasurable_tilt hξ.le (g := fun _ => TC v K) aemeasurable_const (measurable_snd.comp measurable_snd).aemeasurable (hreg.mono fun p hp => hp.2)))
  have hT := H.aem 0
  have hT' : AEMeasurable T3 ((ν 0).toMeasure.withDensity fun p => cmDensity v.toL2 p.1) := hT.mono_ac hac
  have e2 : (law (ν 0)).withDensity (fun p => cmDensity v.toL2 p.1) = ((ν 0).toMeasure.withDensity fun p => cmDensity v.toL2 p.1).map T3 :=
    (map_withDensity_ae (g := fun p : Triple d => cmDensity v.toL2 p.1) hT ((measurable_cmDensity _).comp measurable_fst)).symm
  have hRT := hR.comp_aemeasurable hT
  rw [e2, law, AEMeasurable.map_map_of_aemeasurable hR hT]
  rw [← hshift] at hT' ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hT' hA.aemeasurable]
  rw [← hmarg] at hRT ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hRT hf1.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [w₁, w₂] with p h1 h2
  exact Prod.ext rfl (Prod.ext h1.symm h2.symm)

end AlmostSureLFPP.Rws
