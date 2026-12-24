import SubcriticalLimit.Cn1N1
import HigherDimLQGContinuity.Frozen.Theorem11Metric
import HigherDimLQGContinuity.Median.MedianOneStrong
import HigherDimLQGMetric.Thm13.MetricTotal

/-!
# The same-field modification, continuous on `(0,c)` (Lemma 8.1 and Theorem B)

* `exists_modification_Ioo`: the modification without the clause at `ζ = c`. It comes from `HigherDimLQGContinuity.theorem11_metric`, which is written in the parameter `γ ∈ [0,√(2d))` with `Q_d(ζ) = d/γ + γ/2`, and has the continuity and "every
  member is a metric" on one event; `gam d ζ = Q - √(Q² - 2d)` is the change of parameter, continuous on `(0,c)`. Off the event the value is the Euclidean metric.
* `N4_of_critical`: with a measurable version `Dc` of the critical metric, a modification on `(0,c]` in the sense of `IsModification`.
* `exists_critical_version`: such a `Dc` exists as soon as almost every realization of the critical metric is an element of `ContMetric d` (Theorem A with `Cn2.N3`); `N4_of_ae`: the modification from this.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ContMetric l8_toContMetric)
open HigherDimLQGContinuity (supDistLU)
open scoped ENNReal

namespace SubcriticalLimit.Cn1

variable {d : ℕ}

/-! ### The change of parameter -/

open Classical in
/-- `γ(ζ) = Q - √(Q² - 2d)`, `Q = Q_d(ζ)`, for `0 < ζ < c`; `0` otherwise. -/
def gam (d : ℕ) (ζ : ℝ) : ℝ := (Ioo 0 (zetaC d)).piecewise (fun ζ => Q d ζ - √(Q d ζ ^ 2 - 2 * d)) (fun _ => 0) ζ

theorem gam_of_mem {ζ : ℝ} (hζ : ζ ∈ Ioo 0 (zetaC d)) : gam d ζ = Q d ζ - √(Q d ζ ^ 2 - 2 * d) := piecewise_eq_of_mem _ _ _ hζ

theorem gam_spec (hd : 2 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 (zetaC d)) : gam d ζ ∈ Ioo 0 √(2 * d) ∧ Q d ζ = d / gam d ζ + gam d ζ / 2 := by
  obtain ⟨γ, ⟨h0, h1⟩, h2⟩ := HigherDimLQGContinuity.exists_gammaQ_eq (d := d) (by omega) ((ST.subcritical_iff hd hζ.1).2 hζ.2)
  have h2 : (d : ℝ) / γ + γ / 2 = Q d ζ := h2
  have h3 : γ ^ 2 < 2 * d := (Real.lt_sqrt h0.le).1 h1
  have h4 : 0 ≤ d / γ - γ / 2 := by
    have h5 : d / γ - γ / 2 = (2 * d - γ ^ 2) / (2 * γ) := by field_simp
    rw [h5]; exact div_nonneg (by linarith) (by linarith)
  have h5 : Q d ζ ^ 2 - 2 * d = (d / γ - γ / 2) ^ 2 := by rw [← h2]; field_simp; ring
  have h6 : gam d ζ = γ := by rw [gam_of_mem hζ, h5, Real.sqrt_sq h4, ← h2]; ring
  rw [h6]; exact ⟨⟨h0, h1⟩, h2.symm⟩

theorem continuousOn_gam_aux (hd : 2 ≤ d) : ContinuousOn (fun ζ => Q d ζ - √(Q d ζ ^ 2 - 2 * d)) (Ioo 0 (zetaC d)) := by
  have h : ContinuousOn (Q d) (Ioo 0 (zetaC d)) := (ST.Q_continuousOn hd).mono fun _ h => h.1
  exact h.sub (((h.pow 2).sub continuousOn_const).sqrt)

theorem measurable_gam (hd : 2 ≤ d) : Measurable (gam d) := by
  classical
  exact (continuousOn_gam_aux hd).measurable_piecewise continuousOn_const measurableSet_Ioo

theorem continuousAt_gam (hd : 2 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 (zetaC d)) : ContinuousAt (gam d) ζ := by
  have hn := Ioo_mem_nhds hζ.1 hζ.2
  refine ((continuousOn_gam_aux hd).continuousAt hn).congr ?_
  filter_upwards [hn] with z hz using (gam_of_mem hz).symm

/-! ### The modification on `(0,c)` -/

theorem supDiff_le_supDistLU {K : Set (Space d)} {R : ℝ} (hK : K ⊆ Metric.closedBall 0 R) (M N : ContMetric d) : supDiff K M N ≤ supDistLU d R M.1 N.1 := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  rw [← Real.dist_eq, ← edist_dist]
  exact le_iSup₂_of_le (f := fun p (_ : p ∈ Metric.closedBall (0 : Space d) R ×ˢ Metric.closedBall (0 : Space d) R) => edist (M.1 p) (N.1 p)) (x, y) ⟨hK hx, hK hy⟩ le_rfl

/-- **The modification on `(0,c)`.** -/
theorem exists_modification_Ioo (hd : 3 ≤ d) : ∃ Dhat : ℝ → Distribution d → ContMetric d, (Measurable fun p : ℝ × Distribution d => Dhat p.1 p.2) ∧
    (∀ ζ ∈ Ioo 0 (zetaC d), ∀ D : Distribution d → LSCMetric (Space d), IsMedianMetric d ζ D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = ENNReal.ofReal ((Dhat ζ (h ω)).1 (x, y))) ∧
    ∀ᵐ g ∂normLGFLaw d, ∀ ζ₀ ∈ Ioo 0 (zetaC d), ∀ K : Set (Space d), IsCompact K → Tendsto (fun ζ => supDiff K (Dhat ζ g) (Dhat ζ₀ g)) (𝓝 ζ₀) (𝓝 0) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨D, hD, -, hver, hcont⟩ := HigherDimLQGContinuity.theorem11_metric d hd
  refine ⟨fun ζ g => l8_toContMetric (D (gam d ζ) g), ?_, ?_, ?_⟩
  · exact HigherDimLQGMetric.l8_measurable_toContMetric.comp (hD.comp (((measurable_gam hd2).comp measurable_fst).prodMk measurable_snd))
  · intro ζ hζ D' hD' Ω _ P _ h hh
    obtain ⟨hγ, hQ⟩ := gam_spec hd2 hζ
    obtain ⟨E, hE, hm⟩ := HigherDimLQGContinuity.medianOneStrong_holds d hd ζ hζ.1 ((ST.subcritical_iff hd2 hζ.1).2 hζ.2)
    obtain ⟨D₁, hD₁, he⟩ := N1 hd hζ hE hm
    filter_upwards [ST.isMedianMetric_unique hd (Ioo_subset_Ioc_self hζ) hD₁ hD' P h hh, hver _ hγ.1 hγ.2 ζ hζ.1 hQ E hE hm P h hh] with ω h1 h2 x y
    rw [h1, he, h2, HigherDimLQGMetric.l8_toContMetric_coe]
  · have := ST.isProbabilityMeasure_law hd2
    filter_upwards [hcont (normLGFLaw d) id (ST.isNormalizedLGF_law hd2)] with g hg ζ₀ hζ₀ K hK
    obtain ⟨hc, hM⟩ := hg
    have hv : ∀ ζ ∈ Ioo 0 (zetaC d), (l8_toContMetric (D (gam d ζ) g)).1 = D (gam d ζ) g := fun ζ hζ => by
      obtain ⟨M, hM, -⟩ := hM _ (Ioo_subset_Ico_self (gam_spec hd2 hζ).1)
      rw [show D (gam d ζ) g = M.1 from hM.symm, HigherDimLQGMetric.l8_toContMetric_coe]
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
    have hR' : K ⊆ Metric.closedBall 0 (max R 1) := hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hn := Ioo_mem_nhds hζ₀.1 hζ₀.2
    have ht : Tendsto (gam d) (𝓝 ζ₀) (𝓝[Ico 0 √(2 * d)] gam d ζ₀) :=
      tendsto_nhdsWithin_iff.2 ⟨continuousAt_gam hd2 hζ₀, by filter_upwards [hn] with z hz using Ioo_subset_Ico_self (gam_spec hd2 hz).1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((hc _ (Ioo_subset_Ico_self (gam_spec hd2 hζ₀).1) (max R 1) (by positivity)).comp ht) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hn] with ζ hζ
    refine (supDiff_le_supDistLU hR' _ _).trans_eq ?_
    rw [hv ζ hζ, hv ζ₀ hζ₀]; rfl

/-! ### The endpoint -/

/-- **The modification on `(0,c]` from a measurable version `Dc` of the critical metric.** The hypothesis `hDc` concerns one critical metric with median one and the law of the field only. -/
theorem N4_of_critical (hd : 3 ≤ d) {Dc : Distribution d → ContMetric d} (hm : Measurable Dc) {D : Distribution d → LSCMetric (Space d)} (hD : IsMedianMetric d (zetaC d) D)
    (hDc : ∀ᵐ g ∂normLGFLaw d, ∀ x y : Space d, D g (x, y) = ENNReal.ofReal ((Dc g).1 (x, y))) :
    ∃ Dhat : ℝ → Distribution d → ContMetric d, IsModification d Dhat ∧ (∀ᵐ g ∂normLGFLaw d,
      ∀ ζ₀ ∈ Ioo 0 (zetaC d), ∀ K : Set (Space d), IsCompact K → Tendsto (fun ζ => supDiff K (Dhat ζ g) (Dhat ζ₀ g)) (𝓝 ζ₀) (𝓝 0)) ∧ Dhat (zetaC d) = Dc := by
  classical
  have hd2 : 2 ≤ d := by omega
  obtain ⟨D₀, h1, h2, h3⟩ := exists_modification_Ioo hd
  refine ⟨fun ζ g => if ζ = zetaC d then Dc g else D₀ ζ g, ⟨?_, ?_⟩, ?_, funext fun g => ite_eq_left rfl⟩
  · exact Measurable.ite (measurable_fst (measurableSet_singleton (zetaC d))) (hm.comp measurable_snd) h1
  · intro ζ hζ D' hD' Ω _ P _ h hh
    rcases hζ.2.lt_or_eq with hlt | rfl
    · filter_upwards [h2 ζ ⟨hζ.1, hlt⟩ D' hD' P h hh] with ω hω x y
      rw [hω x y, ite_eq_right hlt.ne]
    · have h4 : ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = ENNReal.ofReal ((Dc (h ω)).1 (x, y)) :=
        ae_of_ae_map hh.1.measurable.aemeasurable (by rw [ST.map_eq_normLGFLaw hd2 hh]; exact hDc)
      filter_upwards [h4, ST.isMedianMetric_unique hd hζ hD hD' P h hh] with ω h5 h6 x y
      rw [h6, h5, ite_eq_left rfl]
  · filter_upwards [h3] with g hg ζ₀ hζ₀ K hK
    refine (hg ζ₀ hζ₀ K hK).congr' ?_
    filter_upwards [Ioo_mem_nhds hζ₀.1 hζ₀.2] with ζ hζ
    rw [ite_eq_right hζ.2.ne, ite_eq_right hζ₀.2.ne]

theorem ofCont_injective : Function.Injective (ofCont (d := d)) := fun M N h => Subtype.ext <| ContinuousMap.ext fun p => by
  have h1 : ENNReal.ofReal (M.1 p) = ENNReal.ofReal (N.1 p) := congrArg (fun D : LSCMetric (Space d) => D p) h
  exact (ENNReal.ofReal_eq_ofReal_iff (HigherDimLQGMetric.ContMetric.nonneg M _ _) (HigherDimLQGMetric.ContMetric.nonneg N _ _)).1 h1

/-- **A measurable version**: if almost every value of the Borel map `D` is an element of `ContMetric d`, then `D` has a Borel version with values in `ContMetric d`. -/
theorem exists_critical_version {D : Distribution d → LSCMetric (Space d)} (hD : Measurable D) {μ : Measure (Distribution d)}
    (h : ∀ᵐ g ∂μ, ∃ M : ContMetric d, ∀ x y, D g (x, y) = ENNReal.ofReal (M.1 (x, y))) :
    ∃ Dc : Distribution d → ContMetric d, Measurable Dc ∧ ∀ᵐ g ∂μ, ∀ x y : Space d, D g (x, y) = ENNReal.ofReal ((Dc g).1 (x, y)) := by
  have : SecondCountableTopology (LSCMetric (Space d)) := LSCMetric.isEmbedding_toEpigraph.secondCountableTopology
  have he : MeasurableEmbedding (ofCont (d := d)) := measurable_ofCont.measurableEmbedding ofCont_injective
  obtain ⟨r, hr, hr'⟩ := he.exists_measurable_extend measurable_id fun _ => ⟨HigherDimLQGMetric.l8_euclidMetric⟩
  refine ⟨r ∘ D, hr.comp hD, h.mono fun g ⟨M, hM⟩ x y => ?_⟩
  have h1 : D g = ofCont M := Subtype.ext (funext fun p => hM p.1 p.2)
  have h2 : r (ofCont M) = M := congrFun hr' M
  rw [Function.comp_apply, h1, h2]; rfl

/-- **The modification on `(0,c]`, from Theorem A with `Cn2.N3`**: it is enough that almost every realization of one critical metric with median one is an element of `ContMetric d`. -/
theorem N4_of_ae (hd : 3 ≤ d) {D : Distribution d → LSCMetric (Space d)} (hD : IsMedianMetric d (zetaC d) D) (h : ∀ᵐ g ∂normLGFLaw d, ∃ M : ContMetric d, ∀ x y, D g (x, y) = ENNReal.ofReal (M.1 (x, y))) :
    ∃ Dhat : ℝ → Distribution d → ContMetric d, IsModification d Dhat ∧ ∀ᵐ g ∂normLGFLaw d,
      ∀ ζ₀ ∈ Ioo 0 (zetaC d), ∀ K : Set (Space d), IsCompact K → Tendsto (fun ζ => supDiff K (Dhat ζ g) (Dhat ζ₀ g)) (𝓝 ζ₀) (𝓝 0) := by
  obtain ⟨Dc, hm, hDc⟩ := exists_critical_version hD.strong.strong.measurable h
  obtain ⟨Dhat, h1, h2, -⟩ := N4_of_critical hd hm hD hDc
  exact ⟨Dhat, h1, h2⟩

end SubcriticalLimit.Cn1
