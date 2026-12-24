import ThickPoints.PjRay

/-!
# P10: Theorem 1.1, (1.2) and the paragraph after it, for one outcome, from the package

`main_P10 : RT4.StP10`, without hypothesis. The pieces hold for an arbitrary set `T` or for an arbitrary distribution `h`.
`max_in_open`: (1.2) inside a connected open set `U`, from the first clause of `RT4.StP7a`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pj

variable {d : ℕ}

/-! ### The four properties -/

theorem hasPathToInfinity_mono {T S : Set (Space d)} (h : HasPathToInfinity T) (hTS : T ⊆ S) : HasPathToInfinity S :=
  let ⟨P, hP, hlim⟩ := h
  ⟨P, fun t => hTS (hP t), hlim⟩

theorem hasNonconstantPath_of_ray {T : Set (Space d)} (h : HasPathToInfinity T) : HasNonconstantPath T := by
  obtain ⟨P, hP, hlim⟩ := h
  obtain ⟨r, hr⟩ := (hlim.eventually_gt_atTop ‖P 0‖).exists
  let u : I → ℝ≥0 := fun t => ⟨t, t.2.1⟩
  have hu : Continuous u := continuous_subtype_val.subtype_mk _
  let c : Curve d := ⟨fun t => P (r * u t), P.continuous.comp (continuous_const.mul hu)⟩
  refine ⟨c, fun t => hP _, 0, 1, fun h => hr.ne ?_⟩
  have h0 : c 0 = P 0 := by
    change P (r * u 0) = P 0; rw [show u 0 = 0 from NNReal.eq rfl, mul_zero]
  have h1 : c 1 = P r := by
    change P (r * u 1) = P r; rw [show u 1 = 1 from NNReal.eq rfl, mul_one]
  rw [← h0, ← h1, h]

theorem hasUnboundedComponent_of_ray {T : Set (Space d)} (h : HasPathToInfinity T) : HasUnboundedComponent T := by
  obtain ⟨P, hP, hlim⟩ := h
  refine ⟨P 0, hP 0, fun hb => ?_⟩
  have hsub : range P ⊆ connectedComponentIn T (P 0) :=
    (isPreconnected_range P.continuous).subset_connectedComponentIn ⟨0, rfl⟩ (range_subset_iff.2 hP)
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨r, hr⟩ := (hlim.eventually_gt_atTop C).exists
  exact absurd (hC _ (hsub ⟨r, rfl⟩)) (not_le.2 hr)

theorem hasNonsingletonComponent_of_unbounded {T : Set (Space d)} (h : HasUnboundedComponent T) : HasNonsingletonComponent T := by
  obtain ⟨x, hx, hb⟩ := h
  refine ⟨x, hx, ?_⟩
  by_contra hs
  exact hb (not_nontrivial_iff.1 hs).finite.isBounded

theorem not_hasNonsingletonComponent {T : Set (Space d)} (hT : IsTotallyDisconnected T) : ¬ HasNonsingletonComponent T :=
  fun ⟨x, _, h⟩ => not_nontrivial_iff.2 (hT _ (connectedComponentIn_subset T x) isPreconnected_connectedComponentIn) h

/-- A curve in a totally disconnected set is constant. -/
theorem curve_const {T : Set (Space d)} (hT : IsTotallyDisconnected T) (P : Curve d) (hP : ∀ t, P t ∈ T) (s t : I) : P s = P t :=
  hT _ (range_subset_iff.2 hP) (isPreconnected_range P.continuous) ⟨s, rfl⟩ ⟨t, rfl⟩

theorem not_hasNonconstantPath {T : Set (Space d)} (hT : IsTotallyDisconnected T) : ¬ HasNonconstantPath T :=
  fun ⟨P, hP, s, t, h⟩ => h (curve_const hT P hP s t)

/-! ### Slopes -/

theorem curveSlope_le_slope (ρ : SmoothDensity d) (h : Distribution d) (P : Curve d) (t : I) : curveSlope ρ h P ≤ slope ρ h (P t) :=
  liminf_le_liminf (Eventually.of_forall fun _ => iInf_le _ t)

theorem thick_anti (ρ : SmoothDensity d) (h : Distribution d) {α β : ℝ} (hαβ : α ≤ β) : thick ρ h β ⊆ thick ρ h α :=
  fun _ hx => (EReal.coe_le_coe_iff.2 hαβ).trans hx

/-- The upper bound in (1.2) needs only that the levels above `a` are totally disconnected. -/
theorem curveSlope_le (ρ : SmoothDensity d) (h : Distribution d) (a : ℝ) (hT : ∀ α > a, IsTotallyDisconnected (thick ρ h α)) (P : Curve d)
    (hP : ∃ s t, P s ≠ P t) : curveSlope ρ h P ≤ min (a : EReal) (min (slope ρ h (P 0)) (slope ρ h (P 1))) := by
  refine le_min ?_ (le_min (curveSlope_le_slope ρ h P 0) (curveSlope_le_slope ρ h P 1))
  by_contra hlt
  obtain ⟨α, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  obtain ⟨s, t, hst⟩ := hP
  exact hst (curve_const (hT α (EReal.coe_lt_coe_iff.1 h1)) P (fun u => h2.le.trans (curveSlope_le_slope ρ h P u)) s t)

/-! ### The levels -/

section Package
variable {ρ : SmoothDensity d} {h : Distribution d} {a : ℝ}

theorem isTotallyDisconnected_thick (H : RT4.Package ρ h a) {α : ℝ} (hα : a < α) : IsTotallyDisconnected (thick ρ h α) :=
  isTotallyDisconnected_of_coveringDim_le_zero (H.2 α hα)

theorem approx_thick (H : RT4.Package ρ h a) {α : ℝ} (hα : α ≤ a) : RT4.Approx fun Q : Curve d => ∀ t ∈ Ioo (0 : I) 1, Q t ∈ thick ρ h α :=
  fun P δ hδ => let ⟨Q, h0, h1, hd, hQ, _⟩ := H.1 P δ hδ
    ⟨Q, h0, h1, hd, fun t ht => thick_anti ρ h hα (hQ t ht)⟩

theorem hasPathToInfinity_thick (hd : 1 ≤ d) (H : RT4.Package ρ h a) {α : ℝ} (hα : α ≤ a) : HasPathToInfinity (thick ρ h α) :=
  exists_ray hd (approx_thick H hα)

/-- The four sets of levels. -/
theorem levels (hd : 1 ≤ d) (H : RT4.Package ρ h a) :
    {α | HasNonsingletonComponent (thick ρ h α)} = Iic a ∧ {α | HasNonconstantPath (thick ρ h α)} = Iic a ∧
      {α | HasUnboundedComponent (thick ρ h α)} = Iic a ∧ {α | HasPathToInfinity (thick ρ h α)} = Iic a := by
  have key : ∀ p : Set (Space d) → Prop, (∀ T, HasPathToInfinity T → p T) → (∀ T, IsTotallyDisconnected T → ¬ p T) →
      {α | p (thick ρ h α)} = Iic a := fun p h1 h2 => by
    ext α
    refine ⟨fun hα => ?_, fun hα => h1 _ (hasPathToInfinity_thick hd H hα)⟩
    by_contra hlt
    exact h2 _ (isTotallyDisconnected_thick H (not_le.1 hlt)) hα
  exact ⟨key _ (fun _ hT => hasNonsingletonComponent_of_unbounded (hasUnboundedComponent_of_ray hT)) fun _ hT => not_hasNonsingletonComponent hT,
    key _ (fun _ hT => hasNonconstantPath_of_ray hT) fun _ hT => not_hasNonconstantPath hT,
    key _ (fun _ hT => hasUnboundedComponent_of_ray hT) fun _ hT hU => not_hasNonsingletonComponent hT (hasNonsingletonComponent_of_unbounded hU),
    key _ (fun _ hT => hT) fun _ hT hU => not_hasNonconstantPath hT (hasNonconstantPath_of_ray hU)⟩

/-- The number `a` of a package is determined by the distribution and `ρ`. -/
theorem package_unique (hd : 1 ≤ d) {b : ℝ} (H : RT4.Package ρ h a) (H' : RT4.Package ρ h b) : a = b :=
  Iic_injective ((levels hd H).1.symm.trans (levels hd H').1)

/-- (1.2) with a connected open set `U`; from the first clause of `RT4.StP7a`. -/
theorem max_in_open (h7 : RT4.StP7a) (hd : 1 ≤ d) (H : RT4.Package ρ h a) (U : Set (Space d)) (hU : IsOpen U) (hUc : IsConnected U)
    (x : Space d) (hx : x ∈ U) (y : Space d) (hy : y ∈ U) (hxy : x ≠ y) :
    (∀ γ : Curve d, γ 0 = x → γ 1 = y → (∀ t, γ t ∈ U) → curveSlope ρ h γ ≤ min (a : EReal) (min (slope ρ h x) (slope ρ h y))) ∧
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ h a) ∧
        curveSlope ρ h γ = min (a : EReal) (min (slope ρ h x) (slope ρ h y)) := by
  have up : ∀ γ : Curve d, γ 0 = x → γ 1 = y → curveSlope ρ h γ ≤ min (a : EReal) (min (slope ρ h x) (slope ρ h y)) := by
    rintro γ rfl rfl
    exact curveSlope_le ρ h a (fun α hα => isTotallyDisconnected_thick H hα) γ ⟨0, 1, hxy⟩
  refine ⟨fun γ h0 h1 _ => up γ h0 h1, ?_⟩
  obtain ⟨γ, h0, h1, hγ, hT, hs⟩ := (h7 hd).1 _ H.1 U hU hUc x hx y hy
  rw [h0, h1] at hs
  exact ⟨γ, h0, h1, hγ, hT, (up γ h0 h1).antisymm hs⟩

end Package

/-- **P10**: Theorem 1.1, (1.2) and the paragraph after it for one outcome, from the package. -/
theorem main_P10 : RT4.StP10 := by
  intro d ρ h a hd H
  have hT : ∀ α > a, IsTotallyDisconnected (thick ρ h α) := fun α hα => isTotallyDisconnected_thick H hα
  refine ⟨fun α hα => ⟨hT α hα, fun hne => coveringDim_le_zero_iff_eq_zero.1 (H.2 α hα) hne.to_subtype⟩, levels hd H,
    fun P hP => curveSlope_le ρ h a hT P ⟨0, 1, hP⟩, fun P hP δ hδ => ?_⟩
  obtain ⟨Q, h0, h1, hd, hQ, hs⟩ := H.1 P δ hδ
  have up := curveSlope_le ρ h a hT Q ⟨0, 1, by rwa [h0, h1]⟩
  rw [h0, h1] at hs up
  exact ⟨Q, h0, h1, hd, hQ, up.antisymm hs⟩

end ThickPoints.Pj
