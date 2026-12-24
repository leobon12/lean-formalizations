import AlmostSureLFPP.RwsJoi
import AlmostSureLFPP.RwsCam

/-!
# C7: (S4)

`lcl`: the tilted metrics in disjoint noise boxes are independent. The blocks are functions of the limits `(e^{w_i}·M)^G`, `G ⊂ U_i`, and before the limit these are functions of the noise in the boxes.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can
open scoped NNReal ENNReal unitInterval BoundedContinuousFunction

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

theorem smulMet_inv (c : PosReal) (D : ExtMetric (Space d)) : smulMet c⁻¹ (smulMet c D) = D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [smulMet_apply, smulMet_apply, ← mul_assoc, ← Nor.ofReal_mul, inv_mul_cancel, Positive.val_one, ENNReal.ofReal_one, one_mul]

/-- the factor between the two weights -/
def fac (ξ : ℝ) (j : ℕ) (κ : PosReal) : PosReal := (expPos (ξ * (ξ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ))))⁻¹

theorem tilt_fam (ξ : ℝ) (j : ℕ) (κ : PosReal) (f : C(Space d, ℝ)) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (F : Polycube d) :
    (weylMet D fun x => Real.exp (-ξ * f x)).fam F = smulF (fac ξ j κ) F ((weylMet D (ew (wt ξ j κ f))).fam F) := by
  have h0 : (fun x => Real.exp (-ξ * f x)) = ew (ξ • -f) := funext fun x => congrArg Real.exp (by change _ = ξ * -(f x); ring)
  have h1 : wt ξ j κ f = ξ • -f + ContinuousMap.const _ (ξ * (ξ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ))) := by
    rw [wt, shC, smul_add]; rfl
  have hr := weylMet_isLocallyRegular hD (ew_cont (ξ • -f)) (ew_pos (ξ • -f))
  rw [h0, h1, weyl_ew_add hD, ← smulMet_fam (Nor.isLocallyRegular_smulMet hr _), fac, smulMet_inv]

/-- the coordinates which belong to the block `o` -/
def coJ {m : ℕ} (U : Fin m → Set (Space d)) (o : Option (Fin m)) (k : Kap U o) : C(XJ d m, ℝ) where
  toFun x := eL k.2.1.1 (sel k.2.2.1 (x.2.2 k.1.1) k.2.1.1) k.2.2.2
  continuous_toFun := by
    have h1 : Continuous fun x : XJ d m => sel k.2.2.1 (x.2.2 k.1.1) := (continuous_sel _).comp ((continuous_apply k.1.1).comp (continuous_snd.comp continuous_snd))
    exact continuous_subtype_val.comp ((continuous_apply k.2.2.2).comp ((isEmbedding_eL k.2.1.1).continuous.comp ((continuous_apply k.2.1.1).comp h1)))

variable [NeZero d] {K : NoiseKernel d} {γ : Measure (Noise d)} {S₀ : Setup K γ} {ξ : ℝ} {e₁ e₂ : ℕ → ℕ → Noise d → ExtMetric (Space d)} {k₁ k₂ : ℕ → ℕ → PosReal} {κ₁ κ₂ : ℕ → PosReal}
  {ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)}

/-- **(S4)** -/
theorem IsSch.lcl (hξ : 0 < ξ) (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) (V : Setup K (law (ν 0))) (hV : V.W = fun v p => p.1 v)
    (R : ℝ) (hR : IsKernelRadius K R) (m : ℕ) (U : Fin m → Set (Space d)) (j : Fin m → ℕ) (hU : ∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i))
    (hdis : Pairwise (fun i i' => Disjoint (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))))
      (noiseBox (U i') (R * (2 : ℝ) ^ (-(j i' : ℝ))) 0 ((2 : ℝ) ^ (-(j i' : ℝ)))))) :
    iIndep (fun o : Option (Fin m) => o.elim
      (noiseBlockSigma (law (ν 0)) V.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i, noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))))
      fun i => noiseBlockSigma (law (ν 0)) V.W (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))) ⊔
        ⨆ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U i),
          MeasurableSpace.comap (fun p => (weylMet p.2.1 fun x => Real.exp (-ξ * V.H 0 (j i) x p)).fam F) inferInstance ⊔
          MeasurableSpace.comap (fun p => (weylMet p.2.2 fun x => Real.exp (-ξ * V.H 0 (j i) x p)).fam F) inferInstance)
      (law (ν 0)) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨f, μ, J⟩ := exists_joint hξ H j
  set E₀ : Set (ℝ × Space d) := (Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i, noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))) with hE₀
  let E : Option (Fin m) → Set (ℝ × Space d) := fun o => o.elim E₀ fun i => noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))
  have hE : Pairwise fun o o' => Disjoint (E o) (E o') := by
    have h1 : ∀ i, Disjoint E₀ (E (some i)) := fun i => disjoint_left.2 fun x hx hx' => hx.2 (mem_iUnion.2 ⟨i, hx'⟩)
    rintro (_ | i) (_ | i') h
    · exact absurd rfl h
    · exact h1 i'
    · exact (h1 i).symm
    · exact hdis fun h' => h (congrArg some h')
  have hind := iIndepFun_limit S₀ J.meas J.lim hE (coJ U) fun o k => by
    obtain ⟨⟨i, rfl⟩, G, β, n⟩ := k
    have h2 : Measurable fun q : LSCOn G.1.1 => (eL G.1 q n : ℝ) :=
      measurable_subtype_coe.comp ((measurable_pi_apply n).comp (isEmbedding_eL G.1).continuous.measurable)
    cases β
    · exact (J.loc₂ i R hR (U i) (hU i).1 (hU i).2 G.1 G.2).mono fun n' h => h2.comp h
    · exact (J.loc₁ i R hR (U i) (hU i).1 (hU i).2 G.1 G.2).mono fun n' h => h2.comp h
  -- the map to `(W,D,E)`
  have hc : Measurable fun p : Noise d × XJ d m => (p.1, p.2.2.1) := measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hf0 := H.aem 0
  have hla : ∀ᵐ p ∂μ.toMeasure, LimO p.2.2.1.1 ∧ LimO p.2.2.1.2 := ae_of_ae_map hc.aemeasurable (J.marg ▸ H.lo 0)
  let T : Noise d × XJ d m → Triple d := fun p => (p.1, famMet p.2.2.1.1, famMet p.2.2.1.2)
  have hTm : AEMeasurable T μ.toMeasure := by
    rw [J.marg] at hf0
    exact hf0.comp_measurable hc
  have hlaw : law (ν 0) = μ.toMeasure.map T := by
    rw [law]
    rw [J.marg] at hf0 ⊢
    exact AEMeasurable.map_map_of_aemeasurable hf0 hc.aemeasurable
  have hreg := H.law_reg 0
  have hlevV := H.lev 0 V hV
  -- measurability of the tilted metrics
  have hsh : ∀ i, Measurable fun p => -V.sharp (j i : ℝ≥0) p := fun i => ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 (V.measurable_sharp _)) x).neg
  have hexp : ∀ i p, (fun x => Real.exp (ξ * (-V.sharp (j i : ℝ≥0) p) x)) = fun x => Real.exp (-ξ * V.H 0 (j i) x p) := fun i p =>
    funext fun x => congrArg Real.exp (by change ξ * -V.H 0 (j i) x p = _; ring)
  have hmD : ∀ (π : Triple d → ExtMetric (Space d)), Measurable π → (∀ᵐ p ∂law (ν 0), IsLocallyRegular (π p)) → ∀ i (F : Polycube d),
      AEMeasurable (fun p : Triple d => (weylMet (π p) fun x => Real.exp (-ξ * V.H 0 (j i) x p)).fam F) (law (ν 0)) := fun π hπ hr i F => by
    have h := (measurable_pi_apply F).comp_aemeasurable (measurable_fam.comp_aemeasurable (Win.aemeasurable_tilt hξ.le (hsh i).aemeasurable hπ.aemeasurable hr))
    refine h.congr (Eventually.of_forall fun p => ?_)
    exact congrArg (fun w => (weylMet (π p) w).fam F) (hexp i p)
  have hlevT : ∀ᵐ p ∂μ.toMeasure, ∀ i, (fun x => Real.exp (-ξ * V.H 0 (j i) x (T p))) = fun x => Real.exp (-ξ * S₀.sharp (j i) p.1 x) := by
    filter_upwards [ae_of_eq hlaw hTm hlevV] with p hp i
    exact funext fun x => congrArg (fun g : C(Space d, ℝ) => Real.exp (-ξ * g x)) (hp (j i))
  -- the noise
  have hnoise : ∀ o, noiseBlockSigma (law (ν 0)) V.W (E o) ≤ pushSigma (MeasurableSpace.comap (vec (E o) (coJ U o)) inferInstance) μ.toMeasure T := fun o =>
    noise_le_of_eq _ hlaw hTm fun v => by
      have h1 : (fun p => V.W v (T p)) = fun p => vec (E o) (coJ U o) p (Sum.inl v) := by rw [hV]; rfl
      rw [h1]
      exact (measurable_pi_apply (Sum.inl v)).comp (comap_measurable (vec (E o) (coJ U o)))
  -- the metrics
  have hlim : ∀ i β (F : Polycube d) (c : PosReal), Measurable[MeasurableSpace.comap (vec (E (some i)) (coJ U (some i))) inferInstance]
      fun p : Noise d × XJ d m => smulF c F (resPsi (U i) F fun G => sel β (p.2.2.2 i) G.1) := fun i β F c => by
    refine (continuous_smulF c F).measurable.comp ((measurable_resPsi (U i) F).comp ((@measurable_pi_iff _ _ _ (_) _ _).2 fun G => ?_))
    refine @measurable_of_eL d _ (_) G.1 _ fun n => ?_
    exact (measurable_pi_apply (Sum.inr ⟨⟨i, rfl⟩, G, β, n⟩)).comp (comap_measurable (vec (E (some i)) (coJ U (some i))))
  refine iIndep_of_eq hlaw hTm hind fun o => ?_
  rcases o with _ | i
  · exact hnoise none
  · refine sup_le (hnoise (some i)) (iSup₂_le fun F hF => sup_le ?_ ?_)
    · refine comap_le_of_eq _ hlaw (hmD _ (measurable_fst.comp measurable_snd) (hreg.mono fun p hp => hp.1) i F) (hlim i true F (fac ξ (j i) (κ₁ (j i)))) ?_
      filter_upwards [J.w₁ i, hlevT, hla] with p h1 h2 h3
      rw [h2 i, tilt_fam ξ (j i) (κ₁ (j i)) _ h3.1.reg F]
      exact congrArg (smulF _ F) ((congrArg (fun D : ExtMetric (Space d) => D.fam F) h1.1.symm).trans (h1.2 (U i) F (hU i).1 hF))
    · refine comap_le_of_eq _ hlaw (hmD _ (measurable_snd.comp measurable_snd) (hreg.mono fun p hp => hp.2) i F) (hlim i false F (fac ξ (j i) (κ₂ (j i)))) ?_
      filter_upwards [J.w₂ i, hlevT, hla] with p h1 h2 h3
      rw [h2 i, tilt_fam ξ (j i) (κ₂ (j i)) _ h3.2.reg F]
      exact congrArg (smulF _ F) ((congrArg (fun D : ExtMetric (Space d) => D.fam F) h1.1.symm).trans (h1.2 (U i) F (hU i).1 hF))

end AlmostSureLFPP.Rws
