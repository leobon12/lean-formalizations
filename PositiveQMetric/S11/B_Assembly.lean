import PositiveQMetric.S11.LimitConnectors
import PositiveQMetric.S11.LocalDensity
import PositiveQMetric.S11.AnnularDensity

/-!
# SV-11.22–23 with the landed forward providers substituted

Lemma 12.9 (PDF pp. 44–45, text lines 2375–2395) and Lemma 12.10 (PDF p. 45,
text lines 2397–2407). The backward files `B_22` and `B_23` state these steps
from the named interfaces in `B_Inputs`. Since then the forward prover landed
SV-11.3, .10, .12, .14–.16, .19 and .20. This file replaces every named input
that now has a proved provider by that provider:

* `B_GeodesicInput` (SV-11.14) by `exists_geodesic_with_prelimit_of_confinement`;
* `B_BoundedBallsInput` (SV-11.15) by
  `LSCMetric.metric_ball_euclidean_bounded_of_retained_crossings`;
* `B_FinitePathRecoveryInput` (SV-11.19) by `finite_path_recovery`, with its
  local rational density from `local_intrinsic_rational_density` (SV-11.16) and
  its rational-pair convergence from `tendsto_rational_pair` (SV-11.10);
* `B_ActualConnectorInput` (SV-11.20) by `retained_success_actual_connector`;
* SV-11.12 confinement by `eventual_prelimit_confinement_of_retained_crossings`;
* `B_AnnularDensityInput` (SV-11.3) on the dyadic grid carrier by
  `s11_successful_annuli_every_point` (`B_annularDensityInput_of_grid`).

What remains in the assembled statements are realization-level facts: the
epigraph convergence (SV-11.7), the smooth prelimit length-metric properties,
the retained large barriers (SV-11.4), the retained rational array and menu
errors (SV-11.2/.9), the retained annular success certificate (SV-11.3), and
the prelimit attachment/connector events of Proposition 11.2 (SV-11.1).
For SV-11.22 the all-outcomes prelimit network bound 8.2/11.1(4) also remains.
No statement of `B_22`/`B_23` is changed, and nothing is strengthened: the
SV-11.22 output is still one network for each finite arm family (XR-1 F02).

Two bands are used, exactly as in `retained_success_actual_connector`: the
prelimit events live on the narrow band `(inner0, outer0)`; limiting arms and
the germ argument use the wider band `(inner1, outer1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

section Geometry
variable {d : ℕ}

/-- The narrow band lies in the wider band when the inner holes and outer cubes
are strictly buffered. -/
theorem B_band_mono {I0 O0 I1 O1 : RationalCube d}
    (h10 : closure I1.openSet ⊆ I0.openSet) (h01 : closure O0.openSet ⊆ O1.openSet) :
    B_band I0 O0 ⊆ B_band I1 O1 := by
  rintro y ⟨hyO, hyI⟩
  refine ⟨?_, fun h => hyI (h10 (subset_closure h))⟩
  rw [← O0.closure_openSet_eq_closedSet] at hyO
  rw [← O1.closure_openSet_eq_closedSet]
  exact subset_closure (h01 hyO)

/-- The inner/outer clearance of the wider band, from the three strict buffers. -/
theorem B_wide_clearance {I0 O0 I1 O1 : RationalCube d}
    (h10 : closure I1.openSet ⊆ I0.openSet) (h00 : closure I0.openSet ⊆ O0.openSet)
    (h01 : closure O0.openSet ⊆ O1.openSet) : closure I1.openSet ⊆ O1.openSet :=
  fun _ hy => h01 (subset_closure (h00 (subset_closure (h10 hy))))

/-- Annular density with smaller inner holes gives it with larger ones. -/
theorem B_annularDensityInput_mono {A : Type*} {inner1 inner0 : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop}
    (h : ∀ ann, (inner1 ann).openSet ⊆ (inner0 ann).openSet)
    (hD : B_AnnularDensityInput inner1 work success) :
    B_AnnularDensityInput inner0 work success := by
  intro x N r hr
  obtain ⟨ann, hs, hx, hw, hdisj⟩ := hD x N r hr
  exact ⟨ann, hs, fun i => h _ (hx i), hw, hdisj⟩

end Geometry

section Providers
variable {d : ℕ}

open Classical in
/-- SV-11.3 provider: on the deterministic grid-success event, the forward
theorem `s11_successful_annuli_every_point` is exactly `B_AnnularDensityInput`
for the dyadic carrier with literal inner cubes `s11AnnularInner a`. The
filter predicate uses classical decidability, exactly as in `AnnularDensity`. -/
theorem B_annularDensityInput_of_grid {L Cg : ℕ} (hL : 0 < L) (hCg : 0 < Cg)
    (a : {r : ℚ // 0 < r}) {b : ℝ} (hb : 0 < b) (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (success : (Fin d → ℚ) → ℕ → Prop)
    (hgrid : ∀ R : ℕ, ∀ᶠ k in atTop,
      ∀ z ∈ s11RationalGrid d (R + 1) Cg k,
        (1 / (4 * (L : ℝ))) * k ≤
          (((Finset.univ : Finset (Fin (k / L + 1))).filter
            (fun i : Fin (k / L + 1) => success z (k + L * i.val))).card : ℝ))
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ))) :
    B_AnnularDensityInput (s11AnnularInner a) work
      (fun A : S11AnnularIndex d => success A.1 A.2.2) :=
  s11_successful_annuli_every_point hL hCg a hb hmesh success hgrid work hwork

/-- SV-11.12 confinement, in the hypothesis form used by SV-11.14/.16, from
the retained large barriers of SV-11.4. -/
theorem B_confinement_of_retained_crossings (Dn : ℕ → ExtMetric (Space d))
    (bin bout : ℕ → Set (Space d)) (hbout : ∀ j, IsCompact (closure (bout j)))
    (hexhaust : ∀ K : Set (Space d), IsCompact K → ∀ᶠ j in atTop, K ⊆ bin j)
    (crossing_n : ℕ → ℕ → ℝ≥0∞) (crossing : ℕ → ℝ≥0∞)
    (hcrossing : ∀ j, Tendsto (fun n => crossing_n n j) atTop (𝓝 (crossing j)))
    (hlarge : Tendsto crossing atTop (𝓝 ∞))
    (hcross : ∀ n j (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)), x ∈ bin j →
      (∃ t, (Dn n).val (γ t) ∉ bout j) → crossing_n n j ≤ pathLength γ) :
    ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K :=
  fun K₀ hK₀ L hL => eventual_prelimit_confinement_of_retained_crossings Dn bin bout hbout
    hexhaust crossing_n crossing hcrossing hlarge hcross K₀ hK₀ L hL

/-- SV-11.15 provider: `B_BoundedBallsInput` from the retained large barriers. -/
theorem B_boundedBallsInput_of_retained_crossings
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (bin bout : ℕ → Set (Space d)) (hbin : ∀ j, IsOpen (bin j))
    (hbout : ∀ j, IsCompact (closure (bout j)))
    (hexhaust : ∀ K : Set (Space d), IsCompact K → ∀ᶠ j in atTop, K ⊆ bin j)
    (crossing_n : ℕ → ℕ → ℝ≥0∞) (crossing : ℕ → ℝ≥0∞)
    (hcrossing : ∀ j, Tendsto (fun n => crossing_n n j) atTop (𝓝 (crossing j)))
    (hlarge : Tendsto crossing atTop (𝓝 ∞))
    (hcross : ∀ n j (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)), x ∈ bin j →
      (∃ t, (Dn n).val (γ t) ∉ bout j) → crossing_n n j ≤ pathLength γ) :
    B_BoundedBallsInput D.toExtMetric := fun x R _ =>
  D.metric_ball_euclidean_bounded_of_retained_crossings Dn hD hLen hfinite bin bout hbin hbout
    (fun z => (hexhaust {z} isCompact_singleton).mono fun _ h => h rfl)
    crossing_n crossing hcrossing hlarge hcross x (ENNReal.ofReal R) ENNReal.ofReal_lt_top

/-- The reversed unit-ball form of `B_BoundedBallsInput` used by the forward files. -/
theorem B_boundedBalls_symm (D : LSCMetric (Space d))
    (hBound : B_BoundedBallsInput D.toExtMetric) :
    ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1} := fun z => by
  have heq : {y : Space d | D (y, z) ≤ 1} =
      {y | D.toExtMetric (z, y) ≤ ENNReal.ofReal 1} := by
    ext y
    change D.toExtMetric (y, z) ≤ 1 ↔ D.toExtMetric (z, y) ≤ ENNReal.ofReal 1
    rw [D.toExtMetric.comm y z, ENNReal.ofReal_one]
  rw [heq]
  exact hBound z 1 zero_le_one

/-- SV-11.14 provider: `B_GeodesicInput` from the geodesic with retained
prelimit realization; the metric path is read as a curve on `[0,1]`. -/
theorem B_geodesicInput_of_confinement
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val)
    (hconfine : ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K) :
    B_GeodesicInput D.toExtMetric := by
  intro x y hxy
  obtain ⟨-, -, -, -, δ, -, -, -, -, -, -, hspeed, hδlen, -, -⟩ :=
    exists_geodesic_with_prelimit_of_confinement D Dn hD hLen hfinite hval hconfine x y hxy
  refine ⟨pathCurve D.toExtMetric δ, pathCurve_isCurve _ δ, pathCurve_zero _ δ,
    pathCurve_one _ δ, (pathCurve_len _ δ).trans hδlen, fun s hs t ht => ?_⟩
  have hPs : pathCurve D.toExtMetric δ s = D.toExtMetric.val (δ ⟨s, hs⟩) := by
    simp only [pathCurve, Path.extend_apply δ hs]
  have hPt : pathCurve D.toExtMetric δ t = D.toExtMetric.val (δ ⟨t, ht⟩) := by
    simp only [pathCurve, Path.extend_apply δ ht]
  rw [hPs, hPt]
  have h := hspeed ⟨s, hs⟩ ⟨t, ht⟩
  have he : edist (⟨s, hs⟩ : unitInterval) ⟨t, ht⟩ = ENNReal.ofReal |s - t| := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
  rw [he] at h
  exact h

/-- SV-11.16 provider, in the rational-density form consumed by
`finite_path_recovery`. -/
theorem B_rationalDensity_of_attachment {A : Type*} (hd : 0 < d)
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val)
    (hconfine : ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K)
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0) :
    ∀ x : Space d, D.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ D (x, HigherDimLFPP.ratPt q) < θ := by
  intro x hx r hr θ hθ
  obtain ⟨η, hη0, hηθ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hθ
  have hη : (0 : ℝ) < η := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hη0)
  obtain ⟨q, hqU, -, -, -, γ, -, hγ, -⟩ := local_intrinsic_rational_density hd D Dn hD hLen
    hfinite hval hconfine inner outer work success menu C0 hIO hband hDensity hAttach hx
    Metric.isOpen_ball (Metric.mem_ball_self hr) hη
  refine ⟨q, Metric.mem_ball.mp hqU, ?_⟩
  calc D (x, HigherDimLFPP.ratPt q)
      = edist (D.toExtMetric.pt x) (D.toExtMetric.pt (HigherDimLFPP.ratPt q)) := rfl
    _ ≤ pathLength γ := edist_le_pathLength γ
    _ < ENNReal.ofReal (η : ℝ) := hγ
    _ = (η : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    _ < θ := hηθ

/-- SV-11.19 provider: `B_FinitePathRecoveryInput` from `finite_path_recovery`,
with SV-11.16 density and SV-11.10 rational-pair convergence substituted. -/
theorem B_finitePathRecoveryInput_of_annuli {A : Type*} (hd : 0 < d)
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val) (hpt : ∀ n, Continuous (Dn n).pt)
    (hBound : B_BoundedBallsInput D.toExtMetric)
    (hconfine : ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K)
    (R : (Fin d → ℚ) → (Fin d → ℚ) → ℝ≥0∞)
    (hR : ∀ p q, Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))
      atTop (𝓝 (R p q)))
    (hRfin : ∀ p q, R p q < ∞)
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hExact : ∀ (p : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ ann : Fin N → A, (∀ i, success (ann i)) ∧
        (∀ i, HigherDimLFPP.ratPt p ∈ (inner (ann i)).openSet) ∧
        (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt p) r) ∧
        Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) ∧
        (∀ i, ∀ v ∈ menu (ann i), R p v < δ))
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0) :
    B_FinitePathRecoveryInput D.toExtMetric Dn :=
  finite_path_recovery D Dn hD hLen hfinite hval hpt (B_boundedBalls_symm D hBound)
    (B_rationalDensity_of_attachment hd D Dn hD hLen hfinite hval hconfine inner outer work
      success menu C0 hIO hband hDensity hAttach)
    (fun p q => (tendsto_rational_pair hd Dn hLen hfinite hval D hD R hR hRfin inner outer work
      success menu C0 hIO hband hExact hAttach p q).1)

end Providers

/-- SV-11.23 / Lemma 12.10 with every named predecessor interface replaced by
its landed provider. The conclusion is literally that of
`bounded_path_germ_access_conditional` for the wider band. -/
theorem bounded_path_germ_access_assembled {d : ℕ} {A : Type*} (hd : 3 ≤ d)
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    -- SV-11.7: lower/recovery epigraph convergence.
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    -- Smooth prelimit length metrics inducing the Euclidean topology.
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val) (hpt : ∀ n, Continuous (Dn n).pt)
    -- SV-11.4: retained large barriers.
    (bin bout : ℕ → Set (Space d)) (hbin : ∀ j, IsOpen (bin j))
    (hbout : ∀ j, IsCompact (closure (bout j)))
    (hexhaust : ∀ K : Set (Space d), IsCompact K → ∀ᶠ j in atTop, K ⊆ bin j)
    (crossing_n : ℕ → ℕ → ℝ≥0∞) (crossing : ℕ → ℝ≥0∞)
    (hcrossing : ∀ j, Tendsto (fun n => crossing_n n j) atTop (𝓝 (crossing j)))
    (hlarge : Tendsto crossing atTop (𝓝 ∞))
    (hcross : ∀ n j (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)), x ∈ bin j →
      (∃ t, (Dn n).val (γ t) ∉ bout j) → crossing_n n j ≤ pathLength γ)
    -- SV-11.2/.9: retained rational array.
    (R : (Fin d → ℚ) → (Fin d → ℚ) → ℝ≥0∞)
    (hR : ∀ p q, Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))
      atTop (𝓝 (R p q)))
    (hRfin : ∀ p q, R p q < ∞)
    -- Retained annuli: narrow prelimit band 0 strictly inside wide limiting band 1.
    (inner0 outer0 inner1 outer1 : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hwork : ∀ ann, IsCompact (work ann))
    (h10 : ∀ ann, closure (inner1 ann).openSet ⊆ (inner0 ann).openSet)
    (h00 : ∀ ann, closure (inner0 ann).openSet ⊆ (outer0 ann).openSet)
    (h01 : ∀ ann, closure (outer0 ann).openSet ⊆ (outer1 ann).openSet)
    (hband : ∀ ann, B_band (inner1 ann) (outer1 ann) ⊆ work ann)
    -- SV-11.3: every-point and exact-rational-center annular density.
    (hDensity : B_AnnularDensityInput inner1 work success)
    (hExact : ∀ (p : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ ann : Fin N → A, (∀ i, success (ann i)) ∧
        (∀ i, HigherDimLFPP.ratPt p ∈ (inner0 (ann i)).openSet) ∧
        (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt p) r) ∧
        Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) ∧
        (∀ i, ∀ v ∈ menu (ann i), R p v < δ))
    -- SV-11.1 / Proposition 11.2: eventual prelimit events at retained successes.
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner0 ann) (outer0 ann) (work ann) (menu ann) C0)
    (hConn : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitConnectorEvent (Dn n) (inner0 ann) (outer0 ann) (work ann) C0)
    {x : Space d} (hx : D.toExtMetric.Nonsingular x)
    {U W : Set (Space d)} (hU : IsOpen U) (hxU : x ∈ U)
    (hW : IsOpen W) (hxW : x ∈ W) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧
      closure (HigherDimLFPP.DGZ.obox x r) ⊆ U ∩ W ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve P a b →
        D.toExtMetric.len P a b < ∞ → (D.toExtMetric.len P a b).toReal ≤ T →
        ((P '' Icc a b) ∩ HigherDimLFPP.DGZ.obox x ρ).Nonempty →
        ((P '' Icc a b) \ HigherDimLFPP.DGZ.obox x r).Nonempty →
        ∃ (y : Space d), y ∈ P '' Icc a b ∧ ∃ hy : y ∈ U ∩ W,
          ∃ γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y),
            (∀ u, D.toExtMetric.val (γ u) ∈ U ∩ W) ∧
            pathLength γ < ENNReal.ofReal η ∧
            D.toExtMetric.internal (U ∩ W) (⟨x, hxU, hxW⟩, ⟨y, hy⟩) <
              ENNReal.ofReal η := by
  have hd0 : 0 < d := by omega
  have hconfine := B_confinement_of_retained_crossings Dn bin bout hbout hexhaust crossing_n
    crossing hcrossing hlarge hcross
  have hBound := B_boundedBallsInput_of_retained_crossings D Dn hD hLen hfinite bin bout hbin
    hbout hexhaust crossing_n crossing hcrossing hlarge hcross
  have hGeo := B_geodesicInput_of_confinement D Dn hD hLen hfinite hval hconfine
  have hband0 : ∀ ann, B_band (inner0 ann) (outer0 ann) ⊆ work ann := fun ann =>
    (B_band_mono (h10 ann) (h01 ann)).trans (hband ann)
  have hDensity0 : B_AnnularDensityInput inner0 work success :=
    B_annularDensityInput_mono (fun ann _ hy => h10 ann (subset_closure hy)) hDensity
  have hrec := B_finitePathRecoveryInput_of_annuli hd0 D Dn hD hLen hfinite hval hpt hBound
    hconfine R hR hRfin inner0 outer0 work success menu C0 h00 hband0 hDensity0 hExact hAttach
  have hActual : B_ActualConnectorInput D.toExtMetric inner1 outer1 work success C0 :=
    retained_success_actual_connector D Dn hD hval (B_boundedBalls_symm D hBound) hrec
      inner0 outer0 inner1 outer1 work success C0 hwork h10 h00 h01 hConn
  exact bounded_path_germ_access_conditional hd D inner1 outer1 work success C0
    (fun ann => B_wide_clearance (h10 ann) (h00 ann) (h01 ann)) hband hDensity hGeo hBound
    hActual hx hU hxU hW hxW T hη

/-- SV-11.22 (Lemma 12.9 common-core clause) with SV-11.19 recovery and the
SV-11.21 reduction both replaced by their landed providers. The annular family
`(inner, outer, work, success, menu)` serves only path recovery; the fixed core
annulus is `(I, O)` with prelimit band `(Ipre, Opre)`. The output is one
connected confined network for each finite arm family, with one retained `M`. -/
theorem finite_arm_common_mass_limit_assembled {d : ℕ} {A : Type*} (hd : 0 < d)
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val) (hpt : ∀ n, Continuous (Dn n).pt)
    (bin bout : ℕ → Set (Space d)) (hbin : ∀ j, IsOpen (bin j))
    (hbout : ∀ j, IsCompact (closure (bout j)))
    (hexhaust : ∀ K : Set (Space d), IsCompact K → ∀ᶠ j in atTop, K ⊆ bin j)
    (crossing_n : ℕ → ℕ → ℝ≥0∞) (crossing : ℕ → ℝ≥0∞)
    (hcrossing : ∀ j, Tendsto (fun n => crossing_n n j) atTop (𝓝 (crossing j)))
    (hlarge : Tendsto crossing atTop (𝓝 ∞))
    (hcross : ∀ n j (x y : Space d) (γ : Path ((Dn n).pt x) ((Dn n).pt y)), x ∈ bin j →
      (∃ t, (Dn n).val (γ t) ∉ bout j) → crossing_n n j ≤ pathLength γ)
    (R : (Fin d → ℚ) → (Fin d → ℚ) → ℝ≥0∞)
    (hR : ∀ p q, Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))
      atTop (𝓝 (R p q)))
    (hRfin : ∀ p q, R p q < ∞)
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hExact : ∀ (p : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ ann : Fin N → A, (∀ i, success (ann i)) ∧
        (∀ i, HigherDimLFPP.ratPt p ∈ (inner (ann i)).openSet) ∧
        (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt p) r) ∧
        Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) ∧
        (∀ i, ∀ v ∈ menu (ann i), R p v < δ))
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0)
    (I O Ipre Opre : RationalCube d)
    (hIbuffer : closure I.openSet ⊆ Ipre.openSet)
    (hObuffer : closure Opre.openSet ⊆ O.openSet)
    (hIOpre : closure Ipre.openSet ⊆ Opre.openSet)
    {K : Set (Space d)} (hK : IsCompact K)
    (αn Mn : ℕ → ℝ≥0∞) {α M : ℝ≥0∞}
    (hα : Tendsto αn atTop (𝓝 α)) (hM : Tendsto Mn atTop (𝓝 M))
    (hαfin : α < ∞) (hMfin : M < ∞)
    (hPre : B_PrelimitCoreNetworkInput Dn Ipre Opre K αn Mn)
    (k : ℕ) (P : Fin k → ℝ → Space d) (a b : Fin k → ℝ)
    (hArm : ∀ i, B_IsArm D.toExtMetric I O (P i) (a i) (b i)) :
    ∃ (v : ℕ) (loc : Fin v → Space d) (net : FinitePathNetwork D.toExtMetric K loc)
      (contact : Fin k → Fin v),
      (∀ i, contact i ∈ net.vertices ∧ ∃ t ∈ Icc (a i) (b i), loc (contact i) = P i t) ∧
      net.total ≤ α * ∑ i, D.toExtMetric.len (P i) (a i) (b i) + M := by
  have hconfine := B_confinement_of_retained_crossings Dn bin bout hbout hexhaust crossing_n
    crossing hcrossing hlarge hcross
  have hBound := B_boundedBallsInput_of_retained_crossings D Dn hD hLen hfinite bin bout hbin
    hbout hexhaust crossing_n crossing hcrossing hlarge hcross
  have hrec := B_finitePathRecoveryInput_of_annuli hd D Dn hD hLen hfinite hval hpt hBound
    hconfine R hR hRfin inner outer work success menu C0 hIO hband hDensity hExact hAttach
  exact finite_arm_common_mass_limit_reduced D Dn hD hval hrec I O Ipre Opre hIbuffer hObuffer
    hIOpre hK αn Mn hα hM hαfin hMfin hPre k P a b hArm

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.B_annularDensityInput_of_grid
#print axioms PositiveQMetric.S11.B_geodesicInput_of_confinement
#print axioms PositiveQMetric.S11.B_boundedBallsInput_of_retained_crossings
#print axioms PositiveQMetric.S11.B_finitePathRecoveryInput_of_annuli
#print axioms PositiveQMetric.S11.bounded_path_germ_access_assembled
#print axioms PositiveQMetric.S11.finite_arm_common_mass_limit_assembled
