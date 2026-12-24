import AlmostSureLFPP.DirWeyl
import AlmostSureLFPP.DirLaw
import AlmostSureLFPP.DirGirs

/-!
# J20, tenth part: the statement `StJ20`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont)
open scoped ENNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

theorem lfppDist_nfld {ψ a : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (φ : C(Space d, ℝ)) (p : Space d × Space d) : lfppDist ψ (Skel.nfld ψ a φ) p = (ENNReal.ofReal a)⁻¹ * lfppDist ψ φ p := by
  rw [← ENNReal.ofReal_inv_of_pos ha, ← Skel.pathMet_nfld hψ ha]; exact (pathMet_apply ψ _ p.1 p.2).symm

theorem eventually_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε : Scale in Assembly.smallScales, ε.1 ≤ δ :=
  (tendsto_comap (f := (Subtype.val : Scale → ℝ)) (x := 𝓝 0)).eventually (eventually_le_nhds hδ)

variable [NeZero d]

theorem adm_ne {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Skel.World (d := d) P} {o : Option (Mollifier d)} {ρ₀ : ℝ} (h : W.Adm o ρ₀) : W.ker = none → o ≠ none := by
  rintro hk rfl
  cases W with
  | field h' hh => exact h
  | noise hd K S hS => simp [Skel.World.ker] at hk

theorem adm_supp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Skel.World (d := d) P} {o : Option (Mollifier d)} {ρ₀ : ℝ} (h : W.Adm o ρ₀) : ∀ κ ∈ o, tsupport κ.1 ⊆ Metric.closedBall 0 (max ρ₀ 0) := by
  rintro κ hκ
  obtain rfl : o = some κ := hκ
  have h1 : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀ := by cases W <;> exact h
  exact h1.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))

/-- **one direction**: a world `W'` on an equivalent measure, whose metrics are those of `e^{ψ f_i}` up to the factor `e^{-ψc}` and up to factors close to `1` -/
theorem exists_near {k : Option (NoiseKernel d)} {f : ℕ → C(Space d, ℝ)} (hf : Skel.GirsDir d k f) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Skel.World (d := d) P) (hk : W.ker = k) (o : Option (Mollifier d)) (ρ₀ : ℝ) (ho : W.Adm o ρ₀) (a : Scale → ℝ) (i : ℕ) :
    ∃ (P' : Measure Ω) (_ : IsProbabilityMeasure P') (W' : Skel.World (d := d) P') (K : ℝ≥0∞), K ≠ ∞ ∧ P ≪ P' ∧ W'.ker = W.ker ∧ ∀ᵐ ω ∂P, (fun p => K * D (W'.h ω) p) = expWeight ψ (f i) (D (W.h ω)) ∧
      Near Assembly.smallScales K (fun ε p => lfppDist ψ (Skel.nfld ψ (a ε) (W.cut o ε ω) + f i : C(Space d, ℝ)) p) (fun ε p => lfppDist ψ (Skel.nfld ψ (a ε) (W'.cut o ε ω)) p) := by
  have hψ := pos_of_isLQGMetric hD
  obtain ⟨c, fc, hr, hw⟩ := hf.girs i
  obtain ⟨P', hP', W', -, h2, h3, h4⟩ := hw P W hk
  refine ⟨P', hP', W', ENNReal.ofReal (Real.exp (ψ * c)), ENNReal.ofReal_ne_top, h2, h3.trans hk.symm, ?_⟩
  filter_upwards [h4, ae_weyl hD W.isNormalizedLGF] with ω h5 h6
  refine ⟨funext fun p => ?_, ?_⟩
  · rw [h5.1, h6, ← expWeight_shift]
  · have hg : ∀ η : ℝ, 0 < η → ∀ᶠ ε in Assembly.smallScales, ∀ x, |fc o ε x - f i x| ≤ η := fun η hη => by
      obtain ⟨δ, hδ, h⟩ := hr η hη
      have h0 : 0 < 1 + max ρ₀ 0 := by positivity
      filter_upwards [eventually_small (div_pos hδ h0)] with ε hε
      exact h o (max ρ₀ 0) (le_max_right _ _) (adm_supp ho) ε ((le_div_iff₀ h0).1 hε)
    intro η hη
    filter_upwards [near_shift (c := c) hψ (fun ε => Skel.nfld ψ (a ε) (W.cut o ε ω)) (f i) (fc o) hg η hη, eventually_small one_pos] with ε h7 h8 p
    have e : Skel.nfld ψ (a ε) (W'.cut o ε ω) = Skel.nfld ψ (a ε) (W.cut o ε ω) + (fc o ε - ContinuousMap.const _ c) := by
      rw [h5.2 o ρ₀ ho ε h8]; unfold Skel.nfld; abel
    rw [e]; exact h7 p

/-- **J20.** -/
theorem main (d : ℕ) [NeZero d] : Skel.StJ20 d := by
  intro hd k f hf ψ q D hD Ω _ P _ W hk o ρ₀ ho a ha
  have hψ := pos_of_isLQGMetric hD
  have h0 : ∀ ε, ENNReal.ofReal (a ε) ≠ 0 := fun ε => (ENNReal.ofReal_pos.2 (ha ε)).ne'
  constructor
  · intro h ε hε
    obtain ⟨s, hs, h1⟩ := h ε hε
    refine ⟨s, hs, ae_all_iff.2 fun i => ?_⟩
    obtain ⟨P', _, W', K, hK, h2, h3, h4⟩ := exists_near hf hD P W hk o ρ₀ ho a i
    have h5 := world_epi hd hD W W' h3 o (adm_ne ho) (fun n => h0 (ε (s n))) (fun _ => ENNReal.ofReal_ne_top) (fun n => ε (s n)) (by simpa only [ENNReal.ofReal_inv_of_pos (ha _)] using h1)
    filter_upwards [h4, h2.ae_le h5] with ω h6 h7
    rw [← h6.1]
    refine epi_perturb hK (fun η hη => (hε.comp hs.tendsto_atTop).eventually (h6.2 η hη)) ?_
    simp only [Function.comp_apply, lfppDist_nfld hψ (ha _)]; exact h7
  · intro h
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨P', _, W', K, hK, h2, h3, h4⟩ := exists_near hf hD P W hk o ρ₀ ho a i
    have h5 := world_conv hd hD W W' h3 o (adm_ne ho) h0 (fun _ => ENNReal.ofReal_ne_top) (by simpa only [Skel.ConvAS, lfppDist_nfld hψ (ha _)] using h)
    filter_upwards [h4, h2.ae_le h5] with ω h6 h7
    rw [← h6.1]
    refine lsc_perturb hK h6.2 ?_
    simp only [lfppDist_nfld hψ (ha _)]; exact h7

end AlmostSureLFPP.Dir
