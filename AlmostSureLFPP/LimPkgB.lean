import AlmostSureLFPP.LimPkg
import AlmostSureLFPP.LimBor
import AlmostSureLFPP.LimDet
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.SlfMain

/-!
# Step B6n: the package depends on the law of the world only, second part

* `exists_pkg_set`: on pairs of metrics for which the curves are continuous, the package event is a set which is null-measurable for every finite measure.
* `pkg_transfer`: worlds with the same kernel have the same package (the half of `StC10b` about `World.Pkg`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Lim
variable {d : ℕ}

theorem countable_solidCtr : (solidCtr d).Countable := by
  refine (countable_range fun k : Fin d → ℤ => (WithLp.toLp 2 fun i => (k i : ℝ) / 16 : Space d)).mono ?_
  rintro w ⟨⟨k, hk⟩, -⟩
  exact ⟨k, by ext i; exact (hk i).symm⟩

/-- **The package event is null-measurable.** -/
theorem exists_pkg_set (Λ ρ : ℝ) : ∃ R : Set (LSCMetric (Space d) × LSCMetric (Space d)), (∀ μ : Measure (LSCMetric (Space d) × LSCMetric (Space d)), IsFiniteMeasure μ → NullMeasurableSet R μ) ∧
    ∀ M₁ M₂ : LSCMetric (Space d), EucCont M₁.toExtMetric → EucCont M₂.toExtMetric → ((M₁, M₂) ∈ R ↔ PkgEv M₁.toExtMetric M₂.toExtMetric Λ ρ) := by
  obtain ⟨F, hF, h1, h2⟩ := exists_exhaustion (isOpen_buf (0 : Space d) 1)
  let N : ℝ → Set (LSCMetric (Space d) × LSCMetric (Space d)) := fun ρ => {M | ∃ p, (M, p) ∈ bad F 1 1 Λ ρ}
  have hN : ∀ (ρ : ℝ) (g : LSCMetric (Space d) × LSCMetric (Space d) → LSCMetric (Space d) × LSCMetric (Space d)), Measurable g → ∀ μ : Measure (LSCMetric (Space d) × LSCMetric (Space d)), IsFiniteMeasure μ → NullMeasurableSet (g ⁻¹' N ρ) μ := fun ρ g hg μ _ =>
    (nullMeas_proj (measurableSet_bad hF 1 1 Λ ρ) (μ.map g)).preimage ⟨hg, Measure.AbsolutelyContinuous.rfl⟩
  let H : Set (LSCMetric (Space d)) := {M | (ENNReal.ofReal Λ⁻¹ ≤ intSetDist M.toExtMetric (shl 0 1) (lsph 0 1) (lsph 0 2) ∧ intSetDist M.toExtMetric (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal Λ) ∧
    ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, ⨅ n, intSetDist M.toExtMetric (F n) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal Λ}
  have hH : MeasurableSet H := by
    have a1 := measurable_intSetDist (isCompact_shl (0 : Space d) 1) (isCompact_lsph 0 1) (isCompact_lsph 0 2)
    refine ((measurableSet_le measurable_const a1).inter (measurableSet_le a1 measurable_const)).inter ?_
    have a2 : MeasurableSet (⋂ w ∈ solidCtr d, ⋂ w' ∈ solidCtr d, {M : LSCMetric (Space d) | ⨅ n, intSetDist M.toExtMetric (F n) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal Λ}) :=
      MeasurableSet.biInter countable_solidCtr fun w _ => MeasurableSet.biInter countable_solidCtr fun w' _ =>
        measurableSet_le (Measurable.iInf fun n => measurable_intSetDist (hF n) (isCompact_cbox _ _) (isCompact_cbox _ _)) measurable_const
    have e : {M : LSCMetric (Space d) | ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, ⨅ n, intSetDist M.toExtMetric (F n) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal Λ} = ⋂ w ∈ solidCtr d, ⋂ w' ∈ solidCtr d, {M | ⨅ n, intSetDist M.toExtMetric (F n) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal Λ} := by
      ext M; simp only [mem_iInter]; rfl
    rw [← e] at a2; exact a2
  have hhalf : ∀ M : LSCMetric (Space d), EucCont M.toExtMetric → (M ∈ H ∧ (M, M) ∉ N 0 ↔ Half M.toExtMetric Λ) := fun M hM => by
    have e : (M, M) ∉ N 0 ↔ Contact M.toExtMetric 0 1 Λ := by rw [contact_iff, ← not_iff_not, not_not, mixed_iff h1 h2 hM hM]; rfl
    rw [e]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, e⟩
      exact ⟨a, b, fun w hw w' hw' => by rw [← intSetDist_open h1 h2 hM]; exact c w hw w' hw', e⟩
    · rintro ⟨a, b, c, e⟩
      exact ⟨⟨⟨a, b⟩, fun w hw w' hw' => by rw [intSetDist_open h1 h2 hM]; exact c w hw w' hw'⟩, e⟩
  refine ⟨((Prod.fst ⁻¹' H ∩ ((fun q => (q.1, q.1)) ⁻¹' N 0)ᶜ) ∩ (Prod.snd ⁻¹' H ∩ ((fun q => (q.2, q.2)) ⁻¹' N 0)ᶜ)) ∩ ((id ⁻¹' N ρ)ᶜ ∩ (Prod.swap ⁻¹' N ρ)ᶜ), fun μ hμ => ?_, fun M₁ M₂ hM₁ hM₂ => ?_⟩
  · exact (((measurable_fst hH).nullMeasurableSet.inter (hN 0 _ (by fun_prop) μ hμ).compl).inter ((measurable_snd hH).nullMeasurableSet.inter (hN 0 _ (by fun_prop) μ hμ).compl)).inter
      ((hN ρ _ measurable_id μ hμ).compl.inter (hN ρ _ measurable_swap μ hμ).compl)
  · have e1 : (M₁, M₂) ∉ N ρ ↔ MixedContact M₁.toExtMetric M₂.toExtMetric 1 0 1 Λ ρ := by rw [← not_iff_not, not_not, mixed_iff h1 h2 hM₁ hM₂]; rfl
    have e2 : (M₂, M₁) ∉ N ρ ↔ MixedContact M₂.toExtMetric M₁.toExtMetric 1 0 1 Λ ρ := by rw [← not_iff_not, not_not, mixed_iff h1 h2 hM₂ hM₁]; rfl
    constructor
    · rintro ⟨⟨a, b⟩, c, e⟩
      exact ⟨(hhalf M₁ hM₁).1 a, (hhalf M₂ hM₂).1 b, e1.1 c, e2.1 e⟩
    · rintro ⟨a, b, c, e⟩
      exact ⟨⟨(hhalf M₁ hM₁).2 a, (hhalf M₂ hM₂).2 b⟩, e1.2 c, e2.2 e⟩

/-! ### Worlds -/

/-- the path metric as an lsc metric -/
def plM (ψ : ℝ) (φ : C(Space d, ℝ)) : LSCMetric (Space d) := ⟨pathMet ψ φ, (pathMet ψ φ).2, (pLSC ψ φ).2⟩

theorem measurable_plM (ψ : ℝ) : Measurable (plM (d := d) ψ) := measurable_of_toEpi (Ner.measurable_pLSC ψ)

variable [NeZero d]

theorem adm_congr {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {W : World (d := d) P} {W' : World (d := d) P'} (h : W.ker = W'.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) : W'.Adm o ρ₀ := by
  match W, W', o, h, ho with
  | .field _ _, .field _ _, some _, _, ho => exact ho
  | .noise _ _ _ _, .noise _ _ _ _, none, _, _ => trivial
  | .noise _ _ _ _, .noise _ _ _ _, some _, _, ho => exact ho

theorem adm_supp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : World (d := d) P} {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) : ∀ κ ∈ o, tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀ := by
  match W, o, ho with
  | .field _ _, some κ, ho => rintro _ ⟨⟩; exact ho
  | .noise _ _ _ _, none, _ => rintro _ ⟨⟩
  | .noise _ _ _ _, some κ, ho => rintro _ ⟨⟩; exact ho

theorem dep_le_one {v : ℝ} (hv : 0 ≤ v) : (dep v).1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

/-- the probability that the package fails is the measure of one set under the law of the pair of metrics -/
theorem pkg_eq (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {R : Set (LSCMetric (Space d) × LSCMetric (Space d))} {Λ v : ℝ}
    (hR : ∀ μ : Measure (LSCMetric (Space d) × LSCMetric (Space d)), IsFiniteMeasure μ → NullMeasurableSet R μ)
    (hR' : ∀ M₁ M₂ : LSCMetric (Space d), EucCont M₁.toExtMetric → EucCont M₂.toExtMetric → ((M₁, M₂) ∈ R ↔ PkgEv M₁.toExtMetric M₂.toExtMetric Λ (gap v)))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : World (d := d) P} {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (hv : 0 ≤ v) (a : Scale → ℝ) :
    P {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v)} = ((P.map fun ω => (W.h ω, W.cut o (dep v) ω)).map fun x => (D x.1, plM ψ (nfld ψ (a (dep v)) x.2))) Rᶜ := by
  have h1 := (Slf.main_law d hd P P W W rfl o ρ₀ ho (dep v) (Or.inr (dep_le_one hv))).1
  have hG : Measurable fun x : Distribution d × C(Space d, ℝ) => (D x.1, plM ψ (nfld ψ (a (dep v)) x.2)) :=
    ((measurable_D hD).comp measurable_fst).prodMk ((measurable_plM ψ).comp (measurable_snd.sub_const _))
  have : IsProbabilityMeasure (P.map fun ω => (W.h ω, W.cut o (dep v) ω)) := ⟨by rw [Measure.map_apply_of_aemeasurable h1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have h2 := (hR ((P.map fun ω => (W.h ω, W.cut o (dep v) ω)).map fun x => (D x.1, plM ψ (nfld ψ (a (dep v)) x.2))) inferInstance).compl
  rw [AEMeasurable.map_map_of_aemeasurable hG.aemeasurable h1] at h2 ⊢
  rw [Measure.map_apply₀ (hG.comp_aemeasurable h1) h2]
  refine measure_congr ?_
  filter_upwards [Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF] with ω hω
  exact propext (not_congr (hR' (D (W.h ω)) (plM ψ (W.φ o ψ a v ω)) (eucCont_of hω) (eucCont_pathMet ψ _)).symm)

/-- **Worlds with the same kernel have the same package.** -/
theorem pkg_transfer (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {W : World (d := d) P} {W' : World (d := d) P'} (hk : W.ker = W'.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {a : Scale → ℝ} {Λ p v : ℝ} (hv : 0 ≤ v) (h : W.Pkg o ψ a D Λ p v) : W'.Pkg o ψ a D Λ p v := by
  obtain ⟨R, hR, hR'⟩ := exists_pkg_set (d := d) Λ (gap v)
  rw [World.Pkg, pkg_eq hd hD hR hR' ho hv a, (Slf.main_law d hd P P' W W' hk o ρ₀ ho (dep v) (Or.inr (dep_le_one hv))).2] at h
  rwa [World.Pkg, pkg_eq hd hD hR hR' (adm_congr hk ho) hv a]

end AlmostSureLFPP.Lim
