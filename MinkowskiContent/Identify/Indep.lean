import MinkowskiContent.Identify.Setup
import MinkowskiContent.Filtration.Spatial
import LBMHigherDim.GMC.Ident.Sigma
import LBMHigherDim.ConeLBM.Covariant.SphMolCont

/-!
# The conditioning σ-algebras `𝓖_t = 𝓕_t ∨ σ(X₁(0))` and the independence of the fine mollified field (packet MC-7)

* `gSigma P W t = 𝓕_t ⊔ σ(X₁(0))` (`filt` of MA-1 plus the random constant `xAvg`); `gFilt hW` is the filtration
  `n ↦ 𝓖_n` (`n ∈ ℕ`).
* `measurable_xAvg_sup`: `X₁(0)` is measurable for `𝓕_t ⊔ σ(X^{<e^{-t}}|_{V₂})`, `V₂` any annulus `||y| − 1| < ε` around the
  unit sphere: `X₁(0) = (X^{<e^{-t}})₁(0) + (X_t)₁(0)` a.s., the first term is an a.s. limit of pairings with the sphere
  mollifiers `sphMol 2^{-k} 0 1` (supported in `V₂` for large `k`), and `𝓕_t` is complete.
* **`indep_fieldSigmaOn_gSigma`**: if `η ≤ ||x| − 1|`, `δ ≤ η/4` and `e^{-t} ≤ η/8`, the fine field near `x`,
  `σ(X^{<e^{-t}}|_{B(x, 2δ)})`, is independent of `𝓖_t` (MA-1's joint independence of disjoint fine regions and `𝓕_t`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- the σ-algebras below are used through `MeasurableSet[...]`/`Measurable[...]`, not as instances
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont addFun addConst affineComp sphereAvg sphereAvgSeq unitSphereProb
  fieldSigmaOn sphMol)
open ConformalDimension.Field (lgfReal)
open ConformalDimension.Chaos (hbar)
open MinkowskiContent.Field
open GMCTilings (mollField mollTest gmcDens gmcInt gmcConst)

namespace MinkowskiContent.Identify

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Generic facts on `fieldSigmaOn` -/

theorem fieldSigmaOn_le {h : Ω → DistRd d} (hh : Measurable h) (V : Set (Rd d)) :
    fieldSigmaOn h V ≤ ‹MeasurableSpace Ω› :=
  (measurable_pi_iff.2 fun ψ : {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ V} =>
    (HigherDimLQGMetric.measurable_distOn_apply ψ.1).comp hh).comap_le

omit [MeasurableSpace Ω] in
theorem measurable_apply_fieldSigmaOn (h : Ω → DistRd d) {V : Set (Rd d)} {φ : TestRd d}
    (hφ : tsupport (φ : Rd d → ℝ) ⊆ V) : Measurable[fieldSigmaOn h V] fun ω => h ω φ := by
  have hm : Measurable[fieldSigmaOn h V]
      (fun ω (ψ : {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ V}) => h ω ψ.1) := comap_measurable _
  exact (measurable_pi_apply (⟨φ, hφ⟩ : {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ V})).comp hm

/-- The unit-sphere mollifier `sphMol ε 0 1` is supported in the closed annulus `||y| − 1| ≤ ε`. -/
theorem tsupport_sphMol_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (sphMol ε (0 : Rd d) 1 : Rd d → ℝ) ⊆ {y | |‖y‖ - 1| ≤ ε} := by
  refine closure_minimal (fun y hy => ?_) (isClosed_le (by fun_prop) continuous_const)
  by_contra hn
  exact hy (LBMHigherDim.sphMol_eq_zero_of_le hε zero_le_one (not_le.1 hn).le)

/-! ## The σ-algebras `𝓖_t` -/

/-- **`𝓖_t = 𝓕_t ⊔ σ(X₁(0))`**. -/
def gSigma [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  filt P W t ⊔ MeasurableSpace.comap (xAvg P W) inferInstance

theorem gSigma_le [NeZero d] (hW : IsWhiteNoise P W) (t : ℝ) : gSigma P W t ≤ ‹MeasurableSpace Ω› :=
  sup_le (filt_le t) (measurable_xAvg hW).comap_le

theorem gSigma_mono [NeZero d] {s t : ℝ} (hst : s ≤ t) : gSigma P W s ≤ gSigma P W t :=
  sup_le_sup_right (filt_mono hst) _

theorem filt_le_gSigma [NeZero d] (t : ℝ) : filt P W t ≤ gSigma P W t := le_sup_left

theorem measurable_xAvg_gSigma [NeZero d] (t : ℝ) : Measurable[gSigma P W t] (xAvg P W) :=
  fun _ hB => le_sup_right (a := filt P W t) _ ⟨_, hB, rfl⟩

/-- **The filtration `n ↦ 𝓖_n`** (`n ∈ ℕ`). -/
def gFilt [NeZero d] (hW : IsWhiteNoise P W) : Filtration ℕ ‹MeasurableSpace Ω› :=
  ⟨fun n => gSigma P W n, fun _ _ hij => gSigma_mono (Nat.cast_le.2 hij), fun n => gSigma_le hW n⟩

theorem gFilt_apply [NeZero d] (hW : IsWhiteNoise P W) (n : ℕ) : (gFilt hW : ℕ → MeasurableSpace Ω) n =
    gSigma P W n := rfl

/-! ## `X₁(0)` is measurable for `𝓕_t ⊔ σ(X^{<e^{-t}}|_{V₂})` -/

/-- The unit-sphere average of the fine field `X^{<e^{-t}}` at `0` is a.e. strongly measurable for the restriction of
the fine field to the annulus `||y| − 1| < ε`. -/
theorem aestronglyMeasurable_sphereAvg_fineX [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable[fieldSigmaOn (fineX P W t) {y | |‖y‖ - 1| < ε}]
      (fun ω => sphereAvg (fineX P W t ω) 1 0) P := by
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  set V : Set (Rd d) := {y | |‖y‖ - 1| < ε} with hV
  refine LBMHigherDim.aestronglyMeasurable_of_tendsto_ae_sub
    (F := fun k ω => sphereAvgSeq (fineX P W t ω) 1 0 (k + k₀)) (fun k => ?_) ?_
  · have hpos : (0 : ℝ) < ((2 : ℝ) ^ (k + k₀))⁻¹ := by positivity
    have hlt : ((2 : ℝ) ^ (k + k₀))⁻¹ < ε := by
      calc ((2 : ℝ) ^ (k + k₀))⁻¹ = (1 / 2) ^ (k + k₀) := by rw [one_div, inv_pow]
        _ ≤ (1 / 2) ^ k₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _)
        _ < ε := hk₀
    have hsupp : tsupport (sphMol ((2 : ℝ) ^ (k + k₀))⁻¹ (0 : Rd d) 1 : Rd d → ℝ) ⊆ V :=
      (tsupport_sphMol_subset hpos).trans fun y hy => lt_of_le_of_lt hy hlt
    have hm := measurable_apply_fieldSigmaOn (fineX P W t) hsupp
    have e : (fun ω => sphereAvgSeq (fineX P W t ω) 1 0 (k + k₀)) =
        fun ω => fineX P W t ω (sphMol ((2 : ℝ) ^ (k + k₀))⁻¹ 0 1) := by
      funext ω; exact HigherDimLQGMetric.sphereAvgSeq_eq_apply_sphMol _ _ _ _
    rw [e]
    exact ⟨_, hm.stronglyMeasurable, EventuallyEq.rfl⟩
  · filter_upwards [ae_mem_goodSet hd hW] with ω hω
    have h := tendsto_sphereAvgSeq_fineX hω t
    rw [← HigherDimLQGMetric.sphereAvg_eq_of_tendsto h] at h
    exact h.comp (tendsto_add_atTop_nat k₀)

/-- **`X₁(0)` is `𝓕_t ⊔ σ(X^{<e^{-t}}|_{V₂})`-measurable**, `V₂ = {||y| − 1| < ε}`. -/
theorem measurable_xAvg_sup [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Measurable[filt P W t ⊔ fieldSigmaOn (fineX P W t) {y | |‖y‖ - 1| < ε}] (xAvg P W) := by
  have hmle : fieldSigmaOn (fineX P W t) {y | |‖y‖ - 1| < ε} ≤ ‹MeasurableSpace Ω› :=
    fieldSigmaOn_le (measurable_fineX hW t) _
  obtain ⟨g, hg, hgae⟩ := aestronglyMeasurable_sphereAvg_fineX hd hW t hε
  have hS : Measurable[filt P W t] fun ω => sphereAvg (ofCont (coarseC P W t ω)) 1 0 :=
    @HigherDimLQGMetric.Measurable.sphereAvg d Ω (filt P W t) _
      (@HigherDimLQGMetric.Measurable.ofCont d Ω (filt P W t) _ (measurable_coarseC_filt hW le_rfl)) 1 0
  have hg' : Measurable[filt P W t ⊔ fieldSigmaOn (fineX P W t) {y | |‖y‖ - 1| < ε}] g :=
    hg.measurable.mono le_sup_right le_rfl
  have hS' : Measurable[filt P W t ⊔ fieldSigmaOn (fineX P W t) {y | |‖y‖ - 1| < ε}]
      fun ω => sphereAvg (ofCont (coarseC P W t ω)) 1 0 :=
    hS.mono le_sup_left le_rfl
  refine MinkowskiContent.Filtration.measurable_filt_sup_of_ae_eq hmle (measurable_xAvg hW)
    (hg'.add hS') ?_
  filter_upwards [ae_mem_goodSet hd hW, hgae] with ω hω hgω
  have h := tendsto_sphereAvgSeq_fineX hω t
  rw [HigherDimLQGMetric.sphereAvg_eq_of_tendsto h] at hgω
  simp only [Pi.add_apply, ← hgω, sphereAvg_ofCont_one_zero]
  ring

/-! ## Independence -/

/-- The two fine regions are far apart. -/
theorem disjoint_thickening_ball_annulus {η δ τ : ℝ} (hδη : δ ≤ η / 4) (hτη : τ ≤ η / 8) {x : Rd d}
    (hx : η ≤ |‖x‖ - 1|) :
    Disjoint (Metric.thickening τ (Metric.ball x (2 * δ)))
      (Metric.thickening τ {y : Rd d | |‖y‖ - 1| < η / 4}) := by
  refine Set.disjoint_left.2 fun y hy1 hy2 => ?_
  obtain ⟨z₁, hz₁, hyz₁⟩ := Metric.mem_thickening_iff.1 hy1
  obtain ⟨z₂, hz₂, hyz₂⟩ := Metric.mem_thickening_iff.1 hy2
  rw [Metric.mem_ball] at hz₁
  simp only [Set.mem_ofPred_eq] at hz₂
  have h1 : ‖x - y‖ < η / 2 + η / 8 := by
    have : dist x y ≤ dist x z₁ + dist z₁ y := dist_triangle _ _ _
    rw [dist_comm] at hz₁
    rw [dist_comm z₁ y] at this
    rw [← dist_eq_norm]
    linarith
  have h2 : |‖y‖ - 1| < η / 4 + η / 8 := by
    have h3 : |‖y‖ - ‖z₂‖| ≤ ‖y - z₂‖ := abs_norm_sub_norm_le _ _
    rw [← dist_eq_norm] at h3
    calc |‖y‖ - 1| = |(‖y‖ - ‖z₂‖) + (‖z₂‖ - 1)| := by ring_nf
      _ ≤ |‖y‖ - ‖z₂‖| + |‖z₂‖ - 1| := abs_add_le _ _
      _ < η / 8 + η / 4 := by linarith
      _ = η / 4 + η / 8 := by ring
  have h4 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le _ _
  have h5 : |‖x‖ - 1| ≤ |‖x‖ - ‖y‖| + |‖y‖ - 1| := by
    calc |‖x‖ - 1| = |(‖x‖ - ‖y‖) + (‖y‖ - 1)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

/-- **The fine field near `x` is independent of `𝓖_t`** when `x` is at distance `≥ η` from the unit sphere,
`δ ≤ η/4`, `e^{-t} ≤ η/8`. -/
theorem indep_fieldSigmaOn_gSigma [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    {η δ : ℝ} (hη : 0 < η) (hδη : δ ≤ η / 4) (htη : Real.exp (-t) ≤ η / 8) {x : Rd d}
    (hx : η ≤ |‖x‖ - 1|) :
    Indep (fieldSigmaOn (fineX P W t) (Metric.ball x (2 * δ))) (gSigma P W t) P := by
  set V₁ : Set (Rd d) := Metric.ball x (2 * δ) with hV₁
  set V₂ : Set (Rd d) := {y | |‖y‖ - 1| < η / 4} with hV₂
  set V : Bool → Set (Rd d) := fun b => bif b then V₁ else V₂ with hV
  have hdisj := disjoint_thickening_ball_annulus (d := d) hδη htη hx
  have hV' : Pairwise fun i j => Disjoint (Metric.thickening (Real.exp (-t)) (V i))
      (Metric.thickening (Real.exp (-t)) (V j)) := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hdisj.symm
    · exact hdisj
    · exact absurd rfl hij
  have hI := iIndep_fieldSigmaOn_fineX_filt hW ht hV'
  set m : Option Bool → MeasurableSpace Ω :=
    fun k => Option.elim k (filt P W t) fun i => fieldSigmaOn (fineX P W t) (V i) with hmdef
  have hle : ∀ k, m k ≤ ‹MeasurableSpace Ω› := by
    intro k
    rcases k with _ | b
    · exact filt_le t
    · exact fieldSigmaOn_le (measurable_fineX hW t) _
  have hST : Disjoint ({some true} : Set (Option Bool)) {none, some false} := by
    rw [Set.disjoint_singleton_left]
    simp
  have hInd := indep_iSup_of_disjoint hle hI hST
  have h1 : fieldSigmaOn (fineX P W t) V₁ ≤ ⨆ k ∈ ({some true} : Set (Option Bool)), m k :=
    le_biSup m (show some true ∈ ({some true} : Set (Option Bool)) from rfl)
  have h2 : gSigma P W t ≤ ⨆ k ∈ ({none, some false} : Set (Option Bool)), m k := by
    have hA : filt P W t ≤ ⨆ k ∈ ({none, some false} : Set (Option Bool)), m k :=
      le_biSup m (show none ∈ ({none, some false} : Set (Option Bool)) by simp)
    have hB : fieldSigmaOn (fineX P W t) V₂ ≤ ⨆ k ∈ ({none, some false} : Set (Option Bool)), m k :=
      le_biSup m (show some false ∈ ({none, some false} : Set (Option Bool)) by simp)
    have hx₁ := measurable_xAvg_sup hd hW t (ε := η / 4) (by positivity)
    refine sup_le hA ?_
    exact (hx₁.comap_le).trans (sup_le hA hB)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hInd h1) h2

end MinkowskiContent.Identify
