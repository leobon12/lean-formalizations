import NonposCharge.Proofs.S10SclA
import NonposCharge.Proofs.S10SclB
import NonposCharge.Proofs.S09ApxRed

/-!
# Proposition 10.5, part `PartScaling`: the approximations in new coordinates

`zoom_approx`: `D^{z,j}` for `D = d_t` and `κ_j = a_{t-j}/a_t` is `d_{t-j}` for the noise `W^{z,j}`. `lawWith_dMet`: the law of `(W, d_t, d_s)` does not depend on the setup.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Scl
open S10Loc S10Lim S10Can

variable {d : ℕ}

/-! ### The metrics `D^{z,j}` with the constant in the weight -/

/-- `-f + ξ⁻¹ log(2^j/κ)`. -/
def shC (ξ : ℝ) (j : ℕ) (κ : PosReal) (f : C(Space d, ℝ)) : C(Space d, ℝ) :=
  -f + ContinuousMap.const _ (ξ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ))

theorem continuous_shC (ξ : ℝ) (j : ℕ) : Continuous fun q : PosReal × C(Space d, ℝ) => shC ξ j q.1 q.2 := by
  have h1 : Continuous fun q : PosReal × C(Space d, ℝ) => ((twoPow (j : ℝ) * q.1⁻¹ : PosReal) : ℝ) :=
    continuous_const.mul ((continuous_subtype_val.comp continuous_fst).inv₀ fun q => q.1.2.ne')
  have h2 : Continuous fun q : PosReal × C(Space d, ℝ) => ξ⁻¹ * Real.log ((twoPow (j : ℝ) * q.1⁻¹ : PosReal) : ℝ) :=
    continuous_const.mul (h1.log fun q => (twoPow (j : ℝ) * q.1⁻¹).2.ne')
  exact continuous_snd.neg.add (ContinuousMap.continuous_const'.comp h2)

theorem rat_eq (j : ℕ) : rat (-(j : ℤ)) = twoPow (-(j : ℝ)) := by rw [rat]; push_cast; rfl

theorem zoomMet_eq_tilt {ξ : ℝ} (hξ : 0 < ξ) (κ : PosReal) (f : C(Space d, ℝ)) (z : Space d) (j : ℕ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    zoomMet ξ κ f z j D = affMet 1 (rat (-(j : ℤ))) z (weylMet D fun x => Real.exp (ξ * shC ξ j κ f x)) := by
  have h1 := Sys.weyl_add_const hD ξ (ξ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ)) (-f).continuous
  have h2 : expPos (ξ * (ξ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ))) = twoPow (j : ℝ) * κ⁻¹ := Subtype.ext <| by
    change Real.exp _ = _
    rw [mul_inv_cancel_left₀ hξ.ne', Real.exp_log (twoPow (j : ℝ) * κ⁻¹).2]
  have h3 : (fun x => Real.exp (ξ * (-f) x)) = fun x => Real.exp (-ξ * f x) := funext fun x => by
    rw [ContinuousMap.neg_apply]; congr 1; ring
  rw [h2, h3] at h1
  refine Eq.trans ?_ (congrArg (affMet 1 (rat (-(j : ℤ))) z) h1.symm)
  rw [Nor.affMet_smulMet, one_mul, rat_eq]; rfl

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem zoom_approx (hd : 3 ≤ d) (S S' : Setup K P) (ξ : ℝ) (z : Space d) (j : ℕ)
    (hS' : ∀ s t : ℝ, s ≤ t → ∀ᵐ ω ∂P, ∀ y, S.H (j + s) (j + t) (Occ.aff z ((2 : ℝ) ^ (-(j : ℝ))) y) ω = S'.H s t y ω) {t : ℝ≥0} (hjt : (j : ℝ≥0) ≤ t) :
    ∀ᵐ ω ∂P, zoomMet ξ (S.kap ξ t j) (S.sharp j ω) z j (S.dMet ξ t ω) = S'.dMet ξ (t - j) ω := by
  have hsub : ((t - j : ℝ≥0) : ℝ) = t - j := by rw [NNReal.coe_sub hjt, NNReal.coe_natCast]
  filter_upwards [hS' 0 ((t - j : ℝ≥0) : ℝ) (t - j : ℝ≥0).2, ae_band_split hd S t] with ω h3 h4
  have e : ∀ x, (S.sharp t ω + -S.sharp j ω : C(Space d, ℝ)) (z + ((twoPow (-(j : ℝ)) : PosReal) : ℝ) • x) = S'.sharp (t - j) ω x := fun x => by
    have e1 := h3 x
    have e2 := h4 j hjt (z + (2 : ℝ) ^ (-(j : ℝ)) • x)
    rw [add_zero, Occ.aff, hsub, add_sub_cancel] at e1
    change S.H 0 t (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω + -S.H 0 j (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω = S'.H 0 ((t - j : ℝ≥0) : ℝ) x ω
    rw [e2, hsub, ← e1]; ring
  have ha : S.a ξ (t - j) = S'.a ξ (t - j) := S.a_eq S' ξ _
  have h5 : (fun x => Real.exp (-ξ * S.sharp j ω x)) = fun x => Real.exp (ξ * (-S.sharp j ω) x) := funext fun x => by
    rw [ContinuousMap.neg_apply]; congr 1; ring
  rw [zoomMet, h5, Setup.dMet, Nor.weylMet_smulMet, ← pathMet_add, Nor.affMet_smulMet, Apx.affMet_pathMet ξ _ _ _ _ z e, Setup.dMet, Setup.kap, ha]
  congr 1
  have h6 : twoPow (j : ℝ) * twoPow (-(j : ℝ)) = 1 := Subtype.ext <| by
    change (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) = 1
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  generalize toPos (S'.a ξ (t - j)) = B; generalize toPos (S.a ξ t) = C
  rw [mul_inv, inv_inv]
  calc twoPow (j : ℝ) * (B⁻¹ * C) * C⁻¹ * twoPow (-(j : ℝ)) = (twoPow (j : ℝ) * twoPow (-(j : ℝ))) * (C * C⁻¹) * B⁻¹ := by ac_rfl
    _ = B⁻¹ := by rw [h6, mul_inv_cancel, one_mul, one_mul]

/-! ### The law of the approximations -/

theorem ae_sharp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (S₁ : Setup K P₁) (S₂ : Setup K P₂)
    {e : Ω₁ → Ω₂} (he : AEMeasurable e P₁) (hP : P₁.map e = P₂) (hW : ∀ v ω, S₂.W v (e ω) = S₁.W v ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P₁, S₁.sharp t ω = S₂.sharp t (e ω) := by
  subst hP
  have h1 : ∀ᵐ ω ∂P₁, ∀ n : ℕ, S₁.H 0 t (denseSeq (Space d) n) ω = S₂.H 0 t (denseSeq (Space d) n) (e ω) := by
    refine ae_all_iff.2 fun n => ?_
    have h2 := (S₂.band_le t.2).ae_eq (denseSeq (Space d) n)
    filter_upwards [(S₁.band_le t.2).ae_eq (denseSeq (Space d) n), ae_of_ae_map he h2] with ω h3 h4
    exact h3.trans ((hW _ _).symm.trans h4.symm)
  filter_upwards [h1] with ω h
  refine ContinuousMap.coe_injective (Continuous.ext_on (denseRange_denseSeq (Space d)) (S₁.sharp t ω).continuous (S₂.sharp t (e ω)).continuous ?_)
  rintro _ ⟨n, rfl⟩
  exact h n

theorem noiseLaw_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') : noiseLaw S' = noiseLaw S :=
  S'.whiteNoise.map_eq S.whiteNoise id

theorem lawWith_dMet (S S' : Setup K P) (hξ : 0 ≤ ξ) (t s : ℝ≥0) :
    S'.lawWith (fun ω => ((S'.dMet ξ t ω).fam, (S'.dMet ξ s ω).fam)) = S.lawWith fun ω => ((S.dMet ξ t ω).fam, (S.dMet ξ s ω).fam) := by
  have key : ∀ S' : Setup K P,
      S'.lawWith (fun ω => ((S'.dMet ξ t ω).fam, (S'.dMet ξ s ω).fam)) =
        ⟨(noiseLaw S).map fun w => (w, ((setup₀ S).dMet ξ t w).fam, ((setup₀ S).dMet ξ s w).fam)⟩ := by
    intro S'
    refine NoiseLaw.ext ?_
    have hm : Measurable fun w : Noise d => (w, ((setup₀ S).dMet ξ t w).fam, ((setup₀ S).dMet ξ s w).fam) :=
      measurable_id.prodMk ((measurable_dMet_fam (setup₀ S) hξ t).prodMk (measurable_dMet_fam (setup₀ S) hξ s))
    refine Eq.trans ?_ (congrArg (Measure.map fun w : Noise d => (w, ((setup₀ S).dMet ξ t w).fam, ((setup₀ S).dMet ξ s w).fam)) (noiseLaw_eq S S'))
    change _ = Measure.map _ (P.map fun ω v => S'.W v ω)
    rw [Measure.map_map hm (measurable_noise S')]
    have hs : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, S'.dMet ξ t ω = (setup₀ S).dMet ξ t fun v => S'.W v ω := fun t => by
      filter_upwards [ae_sharp S' (setup₀ S) (measurable_noise S').aemeasurable (noiseLaw_eq S S') (fun v ω => by rw [setup₀_W]) t] with ω h
      rw [Setup.dMet, Setup.dMet, h, S'.a_eq (setup₀ S)]
    refine Measure.map_congr ?_
    filter_upwards [hs t, hs s] with ω h1 h2
    simp only [Function.comp_apply, h1, h2]
  rw [key S', key S]

/-! ### Maps of limits -/

theorem lawWith_map (S : Setup K P) {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E'] {f : Ω → E} (hf : Measurable f) {g : E → E'} (hg : Measurable g) :
    (⟨(S.lawWith f).toMeasure.map (Prod.map id g)⟩ : NoiseLaw d E') = S.lawWith (g ∘ f) :=
  NoiseLaw.ext (Measure.map_map (measurable_id.prodMap hg) ((measurable_noise S).prodMk hf))

/-- Two limits of the same laws. -/
theorem map_unique (S : Setup K P) {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace E'] [MeasurableSpace E'] [CompactSpace E'] [MetrizableSpace E']
    [BorelSpace E'] {f : ℕ → Ω → E} (hf : ∀ n, Measurable (f n)) {ν : NoiseLaw d E} (h : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν)) {g : E → E'} (hg : Continuous g)
    (hgm : Measurable g) {ρ : NoiseLaw d E'} (h' : Tendsto (fun n => S.lawWith (g ∘ f n)) atTop (𝓝 ρ)) : ν.toMeasure.map (Prod.map id g) = ρ.toMeasure := by
  have h1 := tendsto_map h hg hgm
  simp only [lawWith_map S (hf _) hgm] at h1
  have := isProbabilityMeasure_of_tendsto (fun n => S.isProbabilityMeasure_lawWith (hgm.comp (hf n)).aemeasurable) h1
  have := isProbabilityMeasure_of_tendsto (fun n => S.isProbabilityMeasure_lawWith (hgm.comp (hf n)).aemeasurable) h'
  exact limit_unique h1 h'

/-- `w ↦ w ∘ e`. -/
def noiseR (e : WhiteNoiseIndex d → WhiteNoiseIndex d) (w : Noise d) : Noise d := fun v => w (e v)

omit [NeZero d] in
theorem measurable_noiseR (e : WhiteNoiseIndex d → WhiteNoiseIndex d) : Measurable (noiseR e) := measurable_pi_iff.2 fun v => measurable_pi_apply (e v)

omit [NeZero d] in
theorem tendsto_noiseR {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : ℕ → NoiseLaw d E} {ν : NoiseLaw d E}
    (h : Tendsto μ atTop (𝓝 ν)) (e : WhiteNoiseIndex d → WhiteNoiseIndex d) :
    Tendsto (fun n => (⟨(μ n).toMeasure.map (Prod.map (noiseR e) id)⟩ : NoiseLaw d E)) atTop (𝓝 ⟨ν.toMeasure.map (Prod.map (noiseR e) id)⟩) := by
  refine noiseLaw_tendsto_iff.2 fun m v Φ => ?_
  have hG : Measurable (Prod.map (noiseR e) id : Noise d × E → _) := (measurable_noiseR e).prodMap measurable_id
  have hΦ : Measurable fun p : Noise d × E => Φ (fun i => p.1 (v i), p.2) := Φ.continuous.measurable.comp (measurable_co v)
  have h1 := noiseLaw_tendsto_iff.1 h m (fun i => e (v i)) Φ
  have e1 : ∀ ρ : Measure (Noise d × E), ∫ p, Φ (fun i => p.1 (v i), p.2) ∂ρ.map (Prod.map (noiseR e) id) = ∫ p, Φ (fun i => p.1 (e (v i)), p.2) ∂ρ := fun ρ =>
    integral_map hG.aemeasurable hΦ.aestronglyMeasurable
  simp only [e1]
  exact h1

end NonposCharge.Proofs.S10Scl
