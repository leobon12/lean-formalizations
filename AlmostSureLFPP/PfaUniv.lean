import AlmostSureLFPP.DirLaw
import AlmostSureLFPP.DirGirs
import AlmostSureLFPP.NerNrm
import AlmostSureLFPP.SkelC2

/-!
# C3 (`d ≥ 3`), part 2: the universal noise world

`exists_univ`: for a kernel `K` there is a world `U` on the space of noises such that EVERY world with the kernel `K` is a pull-back of `U` by a measure preserving map `T`: its field and all its cutoffs are those of `U ∘ T`, almost surely, for all cutoffs at once. So
* an event of outer probability `≤ p` for `U` has outer probability `≤ p` for every world (`Univ.pkg`; no measurability of the package is needed), an almost sure property of `U` holds almost surely for every world (`Univ.ae`);
* the medians are the same (`med_eq`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF ofCont addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Pfa
open AlmostSureLFPP.Skel
variable {d : ℕ} [NeZero d]

/-- every world with the kernel of `U` is a pull-back of `U` -/
def Univ {E : Type} [MeasurableSpace E] {μ : Measure E} (U : World (d := d) μ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = U.ker →
    ∃ T : Ω → E, Measurable T ∧ P.map T = μ ∧ ∀ᵐ ω ∂P, U.h (T ω) = W.h ω ∧ ∀ (o : Option (Mollifier d)) (ε : Scale), U.cut o ε (T ω) = W.cut o ε ω

theorem exists_univ (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ (E : Type) (_ : MeasurableSpace E) (μ : Measure E) (_ : IsProbabilityMeasure μ) (U : World (d := d) μ), U.ker = some K ∧ Univ U := by
  obtain ⟨Ω, _, P, hP, S, hS, -⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (S : Setup K P) (hS : HasJointSharpField S), (World.noise hd K S hS).ker = some K := by
    obtain ⟨S, -, hS⟩ := Jsh.exists_hasJointSharpField K (isWhiteNoise_canonical (d := d))
    exact ⟨_, _, _, S.isProbabilityMeasure, S, hS, rfl⟩
  obtain ⟨S₀, h0, hS₀⟩ := Jsh.exists_hasJointSharpField K (S10Can.noiseLaw_isWhiteNoise S)
  refine ⟨Noise d, inferInstance, S10Lim.noiseLaw S, S₀.isProbabilityMeasure, .noise hd K S₀ hS₀, rfl, fun {Ω'} _ P' _ W hW => ?_⟩
  cases W with
  | field h hh => exact absurd hW (by simp [World.ker])
  | noise hd'' K' S' hS' =>
    obtain rfl : K' = K := Option.some.inj hW
    have hT := S10Lim.measurable_noise S'
    have hl : P'.map (fun ω v => S'.W v ω) = S10Lim.noiseLaw S := S10Scl.noiseLaw_eq S S'
    refine ⟨_, hT, hl, ?_⟩
    generalize S10Lim.noiseLaw S = μ at hl S₀
    subst hl
    filter_upwards [Dir.ae_pull hT S' hS' S₀ hS₀ fun f => ae_of_all _ fun ω => by rw [h0]] with ω hω
    refine ⟨hω.1, fun o ε => ?_⟩
    have h1 := hω.2 o ε
    cases o <;> exact h1

section
variable {E : Type} [MeasurableSpace E] {μ : Measure E} {U : World (d := d) μ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- outer probabilities pass from `U` to every world -/
theorem Univ.measure_le (hU : Univ U) (W : World (d := d) P) (hW : W.ker = U.ker) (X : Distribution d → (Option (Mollifier d) → Scale → C(Space d, ℝ)) → Prop) :
    P {ω | X (W.h ω) fun o ε => W.cut o ε ω} ≤ μ {e | X (U.h e) fun o ε => U.cut o ε e} := by
  obtain ⟨T, hT, hμ, he⟩ := hU P W hW
  calc _ ≤ P (T ⁻¹' {e | X (U.h e) fun o ε => U.cut o ε e}) := measure_mono_ae (by
        filter_upwards [he] with ω h1 h2
        change X (U.h (T ω)) fun o ε => U.cut o ε (T ω)
        rw [h1.1, show (fun o ε => U.cut o ε (T ω)) = fun o ε => W.cut o ε ω from funext fun o => funext fun ε => h1.2 o ε]; exact h2)
    _ ≤ P.map T {e | X (U.h e) fun o ε => U.cut o ε e} := Measure.le_map_apply hT.aemeasurable _
    _ = _ := by rw [hμ]

theorem Univ.ae (hU : Univ U) (W : World (d := d) P) (hW : W.ker = U.ker) (X : Distribution d → (Option (Mollifier d) → Scale → C(Space d, ℝ)) → Prop)
    (h : ∀ᵐ e ∂μ, X (U.h e) fun o ε => U.cut o ε e) : ∀ᵐ ω ∂P, X (W.h ω) fun o ε => W.cut o ε ω :=
  le_antisymm ((hU.measure_le W hW fun g c => ¬ X g c).trans (ae_iff.1 h).le) zero_le

omit [NeZero d] in
theorem measurable_cross (ψ s : ℝ) : Measurable fun φ : C(Space d, ℝ) => crossT (lfppDist ψ φ) s (2 * s) := ST.measurable_setDist_lfppDist ψ _ _

omit [IsProbabilityMeasure P] in
theorem adm_of_ker {W : World (d := d) P} (hW : W.ker = U.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) : U.Adm o ρ₀ := by
  cases W <;> cases U <;> cases o <;> first | exact ho | exact trivial | cases hW

theorem med_eq [IsProbabilityMeasure μ] (W : World (d := d) P) (hW : W.ker = U.ker) (hd : 2 ≤ d) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (ψ s : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    W.med o ψ s (dep v) = U.med o ψ s (dep v) := by
  have hv' : (dep v).1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  obtain ⟨h1, h2⟩ := Slf.main_law d hd P μ W U hW o ρ₀ ho (dep v) (.inr hv')
  obtain ⟨h3, -⟩ := Slf.main_law d hd μ μ U U rfl o ρ₀ (adm_of_ker hW ho) (dep v) (.inr hv')
  unfold World.med lowerMed
  congr 2; ext m
  have hS : MeasurableSet {x : Distribution d × C(Space d, ℝ) | crossT (lfppDist ψ x.2) s (2 * s) ≤ m} := ((measurable_cross ψ s).comp measurable_snd) measurableSet_Iic
  have h4 := congrArg (fun ν => ν {x : Distribution d × C(Space d, ℝ) | crossT (lfppDist ψ x.2) s (2 * s) ≤ m}) h2
  simp only [Measure.map_apply_of_aemeasurable h1 hS, Measure.map_apply_of_aemeasurable h3 hS] at h4
  exact iff_of_eq (congrArg (2⁻¹ ≤ ·) h4)

/-- **the package passes from `U` to every world** -/
theorem Univ.pkg [IsProbabilityMeasure μ] (hU : Univ U) (W : World (d := d) P) (hW : W.ker = U.ker) (hd : 2 ≤ d) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {ψ s Λ p v : ℝ} (hv : 0 ≤ v) {D : Distribution d → LSCMetric (Space d)}
    (h : U.Pkg o ψ (U.med o ψ s) D Λ p v) : W.Pkg o ψ (W.med o ψ s) D Λ p v := by
  unfold World.Pkg at h ⊢
  simp only [World.M, World.T, World.φ] at h ⊢
  rw [med_eq W hW hd ho ψ s hv]
  exact (hU.measure_le W hW fun g c => ¬ PkgEv (D g).toExtMetric (pathMet ψ (nfld ψ (U.med o ψ s (dep v)) (c o (dep v)))) Λ (gap v)).trans h

end

end AlmostSureLFPP.Pfa
