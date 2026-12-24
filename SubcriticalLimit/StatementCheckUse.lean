import SubcriticalLimit.StatementCheckForms
import SubcriticalLimit.StatementCheckMetric

/-!
# What the two theorems say in other words

All theorems here are proved; the conclusions of the main theorems enter as hypotheses, nothing uses their open bodies.

* `const_hasSubcriticalLimit`: a constant family satisfies `HasSubcriticalLimit`, so this structure is not contradictory.
* `modification_unique`: the family of Theorem B is determined: two such families are almost surely equal, for all `ζ ∈ (0, c]` at once.
* `limit_to_critical`: (1.3) with the critical metric `D^c_h` itself in the place of `Dhat c h`: one event for all `K`.
* `modulus_literal`: (1.4) in the order of the quantifiers of the paper: for every `θ` there is a deterministic `ε_θ > 0` such that almost surely, for every `K`, ...
* `fixed_parameter`: for every fixed `ζ ∈ (0, c]` the metric `D^ζ_h` is almost surely finite and induces the Euclidean topology.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (IsNormalizedLGF ContMetric)
open scoped ENNReal

namespace SubcriticalLimit.ST

variable {d : ℕ}

theorem contMetric_nonneg (M : ContMetric d) (x y : Space d) : 0 ≤ M.1 (x, y) := by
  have h1 := M.2.triangle x y x
  rw [M.2.self_eq_zero, M.2.symm y x] at h1
  linarith

/-- The Euclidean metric in `ContMetric d`. -/
def euclidCont (d : ℕ) : ContMetric d :=
  ⟨⟨fun p => ‖p.1 - p.2‖, by fun_prop⟩, ⟨⟨fun x => by simp, fun x y h => sub_eq_zero.1 (norm_eq_zero.1 h), fun x y => norm_sub_rev x y, fun x y z => norm_sub_le_norm_sub_add_norm_sub x y z⟩, fun _ e he => ⟨e, he, fun _ h => h⟩⟩⟩

theorem supDiff_self (K : Set (Space d)) (M : ContMetric d) : supDiff K M M = 0 := by simp [supDiff]

/-- **`HasSubcriticalLimit` can be satisfied.** -/
theorem const_hasSubcriticalLimit (ε : ℝ → ℝ) : HasSubcriticalLimit ε fun _ => euclidCont d where
  continuous _ _ K _ := by simp only [supDiff_self]; exact tendsto_const_nhds
  limit K _ := by simp only [supDiff_self]; exact tendsto_const_nhds
  modulus θ hθ _ _ := ⟨θ ^ θ, fun _ _ _ _ _ _ h0 h1 => le_logModulus hθ.1 h0 h1⟩

/-- `ζ ↦ M ζ (x,y)` is continuous on `(0, c)`. -/
theorem continuousAt_apply {ε : ℝ → ℝ} {M : ℝ → ContMetric d} (hM : HasSubcriticalLimit ε M) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 (zetaC d)) (x y : Space d) :
    Tendsto (fun ζ => (M ζ).1 (x, y)) (𝓝 ζ) (𝓝 ((M ζ).1 (x, y))) :=
  ((tendsto_supDiff_iff _ _ _).1 (hM.continuous ζ hζ {x, y} (toFinite _).isCompact)).tendsto_at (by simp)

/-- **The family of Theorem B is unique up to one null set.** -/
theorem modification_unique (hd : 3 ≤ d) {Dhat Dhat' : ℝ → Distribution d → ContMetric d} {ε ε' : ℝ → ℝ} (hD : IsModification d Dhat) (hD' : IsModification d Dhat')
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    (hL : ∀ᵐ ω ∂P, HasSubcriticalLimit ε fun ζ => Dhat ζ (h ω)) (hL' : ∀ᵐ ω ∂P, HasSubcriticalLimit ε' fun ζ => Dhat' ζ (h ω)) :
    ∀ᵐ ω ∂P, ∀ ζ ∈ Ioc 0 (zetaC d), Dhat ζ (h ω) = Dhat' ζ (h ω) := by
  have h1 : ∀ ζ ∈ Ioc 0 (zetaC d), ∀ᵐ ω ∂P, Dhat ζ (h ω) = Dhat' ζ (h ω) := fun ζ hζ => by
    obtain ⟨D, hDm⟩ := exists_isMedianMetric hd hζ
    filter_upwards [hD.eq_metric ζ hζ D hDm P h hh, hD'.eq_metric ζ hζ D hDm P h hh] with ω h1 h2
    refine Subtype.ext (ContinuousMap.ext fun p => ?_)
    have h3 := (h1 p.1 p.2).symm.trans (h2 p.1 p.2)
    exact (ENNReal.ofReal_eq_ofReal_iff (contMetric_nonneg _ _ _) (contMetric_nonneg _ _ _)).1 h3
  have h2 : ∀ᵐ ω ∂P, ∀ r : ℚ, (r : ℝ) ∈ Ioc 0 (zetaC d) → Dhat r (h ω) = Dhat' r (h ω) :=
    ae_all_iff.2 fun r => by
      by_cases hr : (r : ℝ) ∈ Ioc 0 (zetaC d)
      · filter_upwards [h1 r hr] with ω hω _ using hω
      · exact Eventually.of_forall fun ω h => absurd h hr
  filter_upwards [hL, hL', h2, h1 _ ⟨zetaC_pos (by omega), le_rfl⟩] with ω a b hq hc ζ hζ
  rcases hζ.2.lt_or_eq with hlt | rfl
  · refine Subtype.ext (ContinuousMap.ext fun p => ?_)
    have hf : ∃ᶠ ξ in 𝓝 ζ, ξ ∈ range ((↑) : ℚ → ℝ) := mem_closure_iff_frequently.1 (Rat.denseRange_cast ζ)
    refine tendsto_nhds_unique_of_frequently_eq (continuousAt_apply a ⟨hζ.1, hlt⟩ p.1 p.2) (continuousAt_apply b ⟨hζ.1, hlt⟩ p.1 p.2) ?_
    refine (hf.and_eventually (Ioo_mem_nhds hζ.1 hlt)).mono ?_
    rintro _ ⟨⟨r, rfl⟩, h0⟩
    rw [hq r ⟨h0.1, h0.2.le⟩]
  · exact hc

/-- **(1.3) with the critical metric itself**: `D^c_h` is finite, and the distances `Dhat ζ h` converge to it uniformly on `K × K`, for every compact `K`, on one event. -/
theorem limit_to_critical (hd : 3 ≤ d) {Dhat : ℝ → Distribution d → ContMetric d} {ε : ℝ → ℝ} (hD : IsModification d Dhat) {D : Distribution d → LSCMetric (Space d)} (hDc : IsMedianMetric d (zetaC d) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (hL : ∀ᵐ ω ∂P, HasSubcriticalLimit ε fun ζ => Dhat ζ (h ω)) :
    ∀ᵐ ω ∂P, (∀ p, D (h ω) p < ∞) ∧ ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn (fun ζ p => (Dhat ζ (h ω)).1 p) (fun p => (D (h ω) p).toReal) (𝓝[<] zetaC d) (K ×ˢ K) := by
  filter_upwards [hL, hD.eq_metric _ ⟨zetaC_pos (by omega), le_rfl⟩ D hDc P h hh] with ω h1 h2
  refine ⟨fun p => (h2 p.1 p.2).trans_lt ENNReal.ofReal_lt_top, fun K hK => ?_⟩
  refine ((tendsto_supDiff_iff _ _ _).1 (h1.limit K hK)).congr_right fun p _ => ?_
  rw [show D (h ω) p = _ from h2 p.1 p.2, ENNReal.toReal_ofReal (contMetric_nonneg _ _ _)]

/-- **(1.4) in the words of the paper**, from the conclusion of `subcritical_limit`. -/
theorem modulus_literal {Dhat : ℝ → Distribution d → ContMetric d} {ε : ℝ → ℝ} (hε : ∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), 0 < ε θ ∧ ε θ < zetaC d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Distribution d) (hL : ∀ᵐ ω ∂P, HasSubcriticalLimit ε fun ζ => Dhat ζ (h ω)) :
    ∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), ∃ e : ℝ, 0 < e ∧ ∀ᵐ ω ∂P, ∀ K : Set (Space d), IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
      ⨆ ζ ∈ Icc (zetaC d - e) (zetaC d), ENNReal.ofReal ((Dhat ζ (h ω)).1 (x, y)) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ)) := fun θ hθ => by
  refine ⟨ε θ, (hε θ hθ).1, ?_⟩
  filter_upwards [hL] with ω hω K hK
  obtain ⟨C, hC⟩ := hω.modulus θ hθ K hK
  exact ⟨C, fun x hx y hy h0 h1 => iSup₂_le fun ζ hζ => ENNReal.ofReal_le_ofReal (hC ζ hζ x hx y hy h0 h1)⟩

/-- A metric in `ContMetric d`, read in `[0,∞]`, induces the Euclidean topology in the sense of `InducesEuclideanTopology`. -/
theorem contMetric_inducesEuclideanTopology (M : ContMetric d) {D : LSCMetric (Space d)} (h : ∀ x y, D (x, y) = ENNReal.ofReal (M.1 (x, y))) : InducesEuclideanTopology D := fun U => by
  constructor
  · intro hU x hx
    obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨δ, hδ, h1⟩ := M.2.euclidean_of_small x e he
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, fun y hy => hb ?_⟩
    have h2 : D (x, y) < ENNReal.ofReal δ := hy
    rw [h, ENNReal.ofReal_lt_ofReal_iff hδ] at h2
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h1 y h2
  · intro hU
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨r, hr, hb⟩ := hU x hx
    have h1 : Continuous fun y => ENNReal.ofReal (M.1 (x, y)) := ENNReal.continuous_ofReal.comp (M.1.continuous.comp (Continuous.prodMk_right x))
    have h2 : ENNReal.ofReal (M.1 (x, x)) < r := by rw [M.2.self_eq_zero, ENNReal.ofReal_zero]; exact hr
    filter_upwards [(h1.tendsto x).eventually (gt_mem_nhds h2)] with y hy
    exact hb ((h x y).trans_lt hy)

/-- **Every fixed parameter**: `D^ζ_h` is finite and induces the Euclidean topology, `0 < ζ ≤ c` (Section 5, page 10). -/
theorem fixed_parameter {Dhat : ℝ → Distribution d → ContMetric d} (hD : IsModification d Dhat) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D : Distribution d → LSCMetric (Space d)} (hDm : IsMedianMetric d ζ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, (∀ p, D (h ω) p < ∞) ∧ InducesEuclideanTopology (D (h ω)) := by
  filter_upwards [hD.eq_metric ζ hζ D hDm P h hh] with ω hω
  exact ⟨fun p => (hω p.1 p.2).trans_lt ENNReal.ofReal_lt_top, contMetric_inducesEuclideanTopology _ hω⟩

end SubcriticalLimit.ST
