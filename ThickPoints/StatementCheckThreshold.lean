import ThickPoints.StatementCheckField
import ThickPoints.StatementDim

/-!
# Checks of `StatementDefs.lean`: the four properties and `α_c(d)`

* `hasNonsingletonComponent_iff`: a set has a nonsingleton component if and only if it contains a connected set with two points; `not_hasNonsingletonComponent_iff`: if and only if it is not totally disconnected.
* `alphaC_eq`: **a number `a` with the two halves of Theorem 1.1 is `α_c(d)`.** In particular `α_c(d)` is independent of `ρ` and of the field, and there is only one number with the properties of the theorem.
* `four_iff`: (ii) and (iii) of Theorem 1.1 imply `four_suprema`; each property at the levels `≤ a`, none above.
* `not_component_of_subsingleton`: extreme cases, the empty set and one-point sets.
* `totallyDisconnected_of_dim`: covering dimension zero implies totally disconnected.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw)
open scoped unitInterval NNReal

namespace ThickPoints.ST

variable {d : ℕ}

/-! ### The four properties -/

theorem hasNonsingletonComponent_iff {T : Set (Space d)} : HasNonsingletonComponent T ↔ ∃ S ⊆ T, IsPreconnected S ∧ S.Nontrivial := by
  constructor
  · rintro ⟨x, -, h⟩
    exact ⟨_, connectedComponentIn_subset T x, isPreconnected_connectedComponentIn, h⟩
  · rintro ⟨S, hS, hc, hn⟩
    obtain ⟨x, hx⟩ := hn.nonempty
    exact ⟨x, hS hx, hn.mono (hc.subset_connectedComponentIn hx hS)⟩

/-- "Totally disconnected" is the negation of the first property. -/
theorem not_hasNonsingletonComponent_iff {T : Set (Space d)} : ¬ HasNonsingletonComponent T ↔ IsTotallyDisconnected T := by
  rw [hasNonsingletonComponent_iff]
  constructor
  · intro h S hS hc
    by_contra hn
    exact h ⟨S, hS, hc, not_subsingleton_iff.1 hn⟩
  · rintro h ⟨S, hS, hc, hn⟩
    exact not_subsingleton_iff.2 hn (h S hS hc)

theorem component_mono {T T' : Set (Space d)} (h : HasNonsingletonComponent T) (hT : T ⊆ T') : HasNonsingletonComponent T' := by
  rw [hasNonsingletonComponent_iff] at h ⊢
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, hS.trans hT, h⟩

theorem component_of_path {T : Set (Space d)} (h : HasNonconstantPath T) : HasNonsingletonComponent T := by
  obtain ⟨P, hP, s, t, hst⟩ := h
  exact hasNonsingletonComponent_iff.2 ⟨range P, range_subset_iff.2 hP, isPreconnected_range P.continuous, P s, mem_range_self s, P t, mem_range_self t, hst⟩

theorem component_of_unbounded {T : Set (Space d)} (h : HasUnboundedComponent T) : HasNonsingletonComponent T := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, hx, not_subsingleton_iff.1 fun hs => h hs.finite.isBounded⟩

theorem unbounded_of_infinity {T : Set (Space d)} (h : HasPathToInfinity T) : HasUnboundedComponent T := by
  obtain ⟨P, hP, hlim⟩ := h
  refine ⟨P 0, hP 0, fun hb => ?_⟩
  have h1 : range P ⊆ connectedComponentIn T (P 0) := (isPreconnected_range P.continuous).subset_connectedComponentIn (mem_range_self 0) (range_subset_iff.2 hP)
  obtain ⟨C, hC⟩ := (hb.subset h1).exists_norm_le
  obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop C).exists
  exact (hC _ (mem_range_self t)).not_gt ht

/-- No one-point set and not the empty set has any of the four properties. -/
theorem not_component_of_subsingleton {T : Set (Space d)} (h : T.Subsingleton) : ¬ HasNonsingletonComponent T :=
  not_hasNonsingletonComponent_iff.2 fun _ hS _ => h.anti hS

/-- A dense path connected set, with a path to infinity from every point, has all four properties. -/
theorem four_of_connected {T : Set (Space d)} (h1 : IsPathConnected T)
    (h2 : ∀ x ∈ T, ∃ γ : C(ℝ≥0, Space d), γ 0 = x ∧ (∀ t, γ t ∈ T) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) :
    HasNonsingletonComponent T ∧ HasNonconstantPath T ∧ HasUnboundedComponent T ∧ HasPathToInfinity T := by
  obtain ⟨x, hx⟩ := h1.nonempty
  obtain ⟨γ, h0, hγ, hlim⟩ := h2 x hx
  have hinf : HasPathToInfinity T := ⟨γ, hγ, hlim⟩
  refine ⟨component_of_unbounded (unbounded_of_infinity hinf), ?_, unbounded_of_infinity hinf, hinf⟩
  obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop ‖x‖).exists
  obtain ⟨p, hp⟩ := h1.joinedIn x hx (γ t) (hγ t)
  refine ⟨p.toContinuousMap, hp, 0, 1, fun h => ?_⟩
  have h3 : x = γ t := by simpa using h
  rw [← h3] at ht
  exact lt_irrefl _ ht

/-- **(ii) and (iii) of Theorem 1.1 imply the statement on the four suprema**, for one realization. -/
theorem four_iff {T : ℝ → Set (Space d)} {a : ℝ}
    (h1 : ∀ α ≤ a, IsPathConnected (T α) ∧ ∀ x ∈ T α, ∃ γ : C(ℝ≥0, Space d), γ 0 = x ∧ (∀ t, γ t ∈ T α) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop)
    (h2 : ∀ α > a, IsTotallyDisconnected (T α)) :
    {α | HasNonsingletonComponent (T α)} = Iic a ∧ {α | HasNonconstantPath (T α)} = Iic a ∧
    {α | HasUnboundedComponent (T α)} = Iic a ∧ {α | HasPathToInfinity (T α)} = Iic a := by
  have h3 : ∀ α, HasNonsingletonComponent (T α) → α ≤ a := fun α h => by
    by_contra hα
    exact not_hasNonsingletonComponent_iff.2 (h2 α (not_le.1 hα)) h
  have h4 := fun α (hα : α ≤ a) => four_of_connected (h1 α hα).1 (h1 α hα).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext α <;> simp only [mem_ofPred_eq, mem_Iic]
  · exact ⟨h3 α, fun h => (h4 α h).1⟩
  · exact ⟨fun h => h3 α (component_of_path h), fun h => (h4 α h).2.1⟩
  · exact ⟨fun h => h3 α (component_of_unbounded h), fun h => (h4 α h).2.2.1⟩
  · exact ⟨fun h => h3 α (component_of_unbounded (unbounded_of_infinity h)), fun h => (h4 α h).2.2.2⟩

/-! ### The number `α_c(d)` -/

/-- **Characterization of `α_c(d)`**: let `a` be a real number such that for every `ρ`, almost surely, `T_α` has a nonsingleton component for `α ≤ a`, and for one `ρ`, for each `α > a`, `T_α` is almost surely totally disconnected. Then `α_c(d) = a`. -/
theorem alphaC_eq (hd : 2 ≤ d) {a : ℝ} (h1 : ∀ ρ : SmoothDensity d, ∀ᵐ h ∂normLGFLaw d, HasNonsingletonComponent (thick ρ h a))
    (ρ₀ : SmoothDensity d) (h2 : ∀ α > a, ∀ᵐ h ∂normLGFLaw d, IsTotallyDisconnected (thick ρ₀ h α)) : alphaC d = a := by
  have := isProbabilityMeasure_law hd
  have h3 : {α : ℝ | ∀ ρ : SmoothDensity d, ∀ᵐ h ∂normLGFLaw d, HasNonsingletonComponent (thick ρ h α)} = Iic a := by
    ext α
    simp only [mem_ofPred_eq, mem_Iic]
    refine ⟨fun h => ?_, fun h ρ => (h1 ρ).mono fun g hg => component_mono hg (thick_antitone ρ g h)⟩
    by_contra hα
    obtain ⟨g, hg1, hg2⟩ := ((h ρ₀).and (h2 α (not_le.1 hα))).exists
    exact not_hasNonsingletonComponent_iff.2 hg2 hg1
  rw [alphaC, h3, csSup_Iic]

/-- The two halves of Theorem 1.1, for the pinned law, with a number `a` in place of `α_c(d)`, identify `a`: this is how the theorem is proved from `a = lim a_n / t_n`. -/
theorem alphaC_eq_of_dichotomy (hd : 2 ≤ d) {a : ℝ} (h : ∀ ρ : SmoothDensity d, ∀ᵐ h ∂normLGFLaw d, {α | HasNonsingletonComponent (thick ρ h α)} = Iic a) : alphaC d = a := by
  obtain ⟨ρ₀⟩ := nonempty_smoothDensity (d := d) (by omega)
  refine alphaC_eq hd (fun ρ => (h ρ).mono fun g hg => ?_) ρ₀ fun α hα => (h ρ₀).mono fun g hg => ?_
  · have h1 : a ∈ {α | HasNonsingletonComponent (thick ρ g α)} := by rw [hg]; exact mem_Iic.2 le_rfl
    exact h1
  · refine not_hasNonsingletonComponent_iff.1 fun h1 => ?_
    have h2 : α ∈ Iic a := by rw [← hg]; exact h1
    exact (mem_Iic.1 h2).not_gt hα

/-- Covering dimension zero, and "totally disconnected", agree with the words of (iii): the first implies the second for every set. -/
theorem totallyDisconnected_of_dim {T : Set (Space d)} (h : T.Nonempty → coveringDim T = 0) : IsTotallyDisconnected T :=
  isTotallyDisconnected_of_coveringDim_le_zero (coveringDim_le_zero_iff_eq_zero.2 fun hne => h (nonempty_coe_sort.1 hne))

end ThickPoints.ST
