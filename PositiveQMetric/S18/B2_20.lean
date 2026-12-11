import PositiveQMetric.S18.B2_21
import PositiveQMetric.S01.Scaling
import HigherDimLQGMetric.Field.SphereAvgBasic

/-!
# SV-18.20: all shifted outputs use one path and one visited universe (second backward prover)

Blueprint `SV-18.20`, Proposition 13.31, first half of the shifted-output count,
paper text lines 4401–4410 and 4462–4466 (PDF pp. 83–84):

> For fixed h evaluate `A_Z` at `h+f_Z` in the unpinned representative. Its
> discounted metric is exactly `D_h` by the simultaneous Weyl rule, so its
> selected geometric path is the same normalized constrained geodesic `P` of
> `D_h` for every `Z`. The micro units are unchanged by **all** selected
> shifts: the averaging sphere of each label lies in its own support's inner
> hole and avoids all other possible supports in the bin. The macro sphere
> avoids every possible support. Verify this deterministic separation in the
> label geometry. A subsequent global repinning multiplies all metrics and
> units by the same scalar.
>
> For any nonempty shifted-output family, (13.29) gives
> `D[K]_(h+f_Z)(q₁,q₂) ≥ L` [...] Each visited label charges at least `a qS` on
> an untouched confined shell along `P`. Because the bin has disjoint working
> regions these charged intervals have disjoint interiors. Therefore the
> common visited universe `V(h)` has `|V(h)| ≤ H₀/q`.

Proved here:

* `s18b2_addFun_discount`, `s18b2_discounted_rule_eq` — the discounted field
  of the shifted field `h + f_Z` is literally `h`, so every rule (metric,
  constrained distances, selector input) evaluated at it is that of `h`;
* `s18b2_normalized_scale_eq`, `s18b2_selected_path_common` — a selector
  that reads the metric divided by the macro unit returns literally the same
  path for every shift, and after any common positive repinning factor;
* `s18b2_sphereAvg_addFun_of_vanish`, `s18b2_sphereAvg_addFun_sum_of_vanish`,
  `s18b2_unit_unchanged` — a unit `c_r exp(ξ h_r(z))` is unchanged by every sum
  of profiles that vanish on its averaging sphere;
* `s18b2_sphere_avoids_bin_supports`, `s18b2_macro_sphere_avoids_supports` —
  the deterministic label geometry: a label's averaging sphere (radius
  `σρ` with `σ` below the inner-hole radius) avoids its own annular support and
  the supports of all labels of the bin whose centres are `λρ`-separated with
  `λ > σ + R_out`; a macro sphere outside every support ball avoids them all;
* `s18b2_shifted_distance_ge` — (13.29) at `h+f_Z` gives `D_{h+f_Z}[K] ≥ L`;
* `s18b2_visited_card_of_regions` — charged intervals in pairwise disjoint
  working regions give `|V| ≤ (M/a)/q`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-! ## The discounted field and the common selected path -/

/-- The discounted field of the shifted field `h + f` is `h` itself. -/
theorem s18b2_addFun_discount {d : ℕ} (g : Distribution d) (f : C(Space d, ℝ)) :
    addFun (addFun g f) (-f) = g := by
  rw [addFun_addFun, add_neg_cancel, addFun_zero]

/-- SV-18.20: "Its discounted metric is exactly `D_h`": any rule evaluated at
the discounted field of `h + f_Z` is the rule at `h`. -/
theorem s18b2_discounted_rule_eq {d : ℕ} {Y : Type*} (D : Distribution d → Y)
    (g : Distribution d) (f : C(Space d, ℝ)) :
    D (addFun (addFun g f) (-f)) = D g := by
  rw [s18b2_addFun_discount]

/-- Dividing by the unit is invariant under a common positive factor of the
metric and the unit. -/
theorem s18b2_normalized_scale_eq {X : Type*} (D : ExtMetric X) {c S : ℝ}
    (hc : 0 < c) (hS : 0 < S) :
    (D.scale c hc).scale (c * S)⁻¹ (inv_pos.mpr (mul_pos hc hS)) =
      D.scale S⁻¹ (inv_pos.mpr hS) := by
  ext p
  simp only [ExtMetric.scale_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hc hS).le)]
  congr 2
  field_simp

/-- SV-18.20, common selected path. Let `sel` select a path from the
normalized constrained problem (the metric divided by the macro unit, and the
endpoints). At the shifted field `h + f_Z` the discounted metric is `D_h` and
the macro unit is unchanged (`hS`), so the selected path is literally the
same for every `Z`; a further common repinning factor `c` of metric and unit
does not change it either. -/
theorem s18b2_selected_path_common {d : ℕ} {Path : Type*}
    (D : Distribution d → ExtMetric (Space d)) (unit : Distribution d → ℝ)
    (sel : ExtMetric (Space d) → Space d → Space d → Path)
    (g : Distribution d) (f : C(Space d, ℝ)) (hpos : ∀ g', 0 < unit g')
    (hS : unit (addFun g f) = unit g) (q₁ q₂ : Space d) :
    sel ((D (addFun (addFun g f) (-f))).scale (unit (addFun g f))⁻¹
        (inv_pos.mpr (hpos _))) q₁ q₂ =
      sel ((D g).scale (unit g)⁻¹ (inv_pos.mpr (hpos _))) q₁ q₂ ∧
    ∀ (c : ℝ) (hc : 0 < c),
      sel (((D g).scale c hc).scale (c * unit g)⁻¹ (inv_pos.mpr (mul_pos hc (hpos _)))) q₁ q₂ =
        sel ((D g).scale (unit g)⁻¹ (inv_pos.mpr (hpos _))) q₁ q₂ := by
  refine ⟨?_, fun c hc => by rw [s18b2_normalized_scale_eq (D g) hc (hpos g)]⟩
  have hD : D (addFun (addFun g f) (-f)) = D g := s18b2_discounted_rule_eq D g f
  have e : (D (addFun (addFun g f) (-f))).scale (unit (addFun g f))⁻¹
        (inv_pos.mpr (hpos _)) = (D g).scale (unit g)⁻¹ (inv_pos.mpr (hpos _)) := by
    ext p
    simp only [ExtMetric.scale_apply, hD, hS]
  rw [e]

/-! ## Units are unchanged by the counting shifts -/

/-- A continuous function vanishing on the averaging sphere `∂B_r(z)` does not
change the sphere average `h_r(z)`, wherever the defining limit exists. -/
theorem s18b2_sphereAvg_addFun_of_vanish {d : ℕ} {g : Distribution d} {r : ℝ}
    {z : Space d} (hconv : ∃ a, Tendsto (sphereAvgSeq g r z) atTop (𝓝 a))
    (f : C(Space d, ℝ)) (hvan : ∀ u ∈ sphere (0 : Space d) 1, f (z + r • u) = 0) :
    sphereAvg (addFun g f) r z = sphereAvg g r z := by
  obtain ⟨a, ha⟩ := hconv
  rw [sphereAvg_addFun_of_tendsto ha f]
  have h0 : ∫ u, f (z + r • u) ∂(unitSphereProb d) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_unitSphereProb_mem_sphere d] with u hu
    exact hvan u hu
  rw [h0, add_zero]

/-- The same for a finite sum of profiles, each vanishing on the sphere. -/
theorem s18b2_sphereAvg_addFun_sum_of_vanish {d : ℕ} {g : Distribution d} {r : ℝ}
    {z : Space d} (hconv : ∃ a, Tendsto (sphereAvgSeq g r z) atTop (𝓝 a))
    {L : Type*} (Z : Finset L) (f : L → C(Space d, ℝ))
    (hvan : ∀ i ∈ Z, ∀ u ∈ sphere (0 : Space d) 1, f i (z + r • u) = 0) :
    sphereAvg (addFun g (∑ i ∈ Z, f i)) r z = sphereAvg g r z := by
  apply s18b2_sphereAvg_addFun_of_vanish hconv
  intro u hu
  simp only [ContinuousMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hvan i hi u hu

/-- SV-18.20: every unit `κ exp(ξ h_r(z))` (micro unit `s_i = c_r e^{ξh_r(z)}`
or macro unit `S = c_R e^{ξh_{L*R}(0)}`) is unchanged by the shift by any sum of
profiles vanishing on its averaging sphere. -/
theorem s18b2_unit_unchanged {d : ℕ} {g : Distribution d} {r : ℝ}
    {z : Space d} (hconv : ∃ a, Tendsto (sphereAvgSeq g r z) atTop (𝓝 a))
    {L : Type*} (Z : Finset L) (f : L → C(Space d, ℝ))
    (hvan : ∀ i ∈ Z, ∀ u ∈ sphere (0 : Space d) 1, f i (z + r • u) = 0) (ξ κ : ℝ) :
    κ * Real.exp (ξ * sphereAvg (addFun g (∑ i ∈ Z, f i)) r z) =
      κ * Real.exp (ξ * sphereAvg g r z) := by
  rw [s18b2_sphereAvg_addFun_sum_of_vanish hconv Z f hvan]

/-- SV-18.20, the deterministic label geometry. In one bin all labels have the
same radius `ρ > 0`; label `j`'s profile is supported in the annulus
`R_in ρ ≤ ‖x − z_j‖ ≤ R_out ρ`; distinct centres are `λρ`-separated. The
averaging sphere of label `i`, of radius `σρ` with `σ < R_in` (inside its own
support's inner hole) and `σ + R_out < λ`, avoids the support of every label
of the bin, its own included. -/
theorem s18b2_sphere_avoids_bin_supports {d : ℕ} {L : Type*} (Z : Finset L)
    (zc : L → Space d) (f : L → C(Space d, ℝ)) {ρ σ Rin Rout lam : ℝ}
    (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hσin : σ < Rin) (hsep : σ + Rout < lam)
    (hsupp : ∀ j ∈ Z, ∀ x, f j x ≠ 0 → Rin * ρ ≤ ‖x - zc j‖ ∧ ‖x - zc j‖ ≤ Rout * ρ)
    (hcent : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → lam * ρ ≤ ‖zc i - zc j‖)
    (i : L) (hi : i ∈ Z) :
    ∀ j ∈ Z, ∀ u ∈ sphere (0 : Space d) 1, f j (zc i + (σ * ρ) • u) = 0 := by
  intro j hj u hu
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hnorm : ‖(σ * ρ) • u‖ = σ * ρ := by
    rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg (mul_nonneg hσ hρ.le)]
  by_contra hne
  obtain ⟨hlow, hhigh⟩ := hsupp j hj _ hne
  by_cases hij : i = j
  · subst hij
    rw [add_sub_cancel_left, hnorm] at hlow
    have : σ * ρ < Rin * ρ := mul_lt_mul_of_pos_right hσin hρ
    linarith
  · have hc := hcent i hi j hj hij
    have htri : ‖zc i - zc j‖ ≤ ‖zc i + (σ * ρ) • u - zc j‖ + ‖(σ * ρ) • u‖ := by
      have e : zc i - zc j = (zc i + (σ * ρ) • u - zc j) - (σ * ρ) • u := by abel
      rw [e]
      exact norm_sub_le _ _
    rw [hnorm] at htri
    have : (σ + Rout) * ρ < lam * ρ := mul_lt_mul_of_pos_right hsep hρ
    nlinarith

/-- The macro averaging sphere `∂B_{r₀}(z₀)` avoids every support contained in
a ball `B(z_j, R_out ρ)` that lies strictly inside it or strictly outside it. -/
theorem s18b2_macro_sphere_avoids_supports {d : ℕ} {L : Type*} (Z : Finset L)
    (zc : L → Space d) (f : L → C(Space d, ℝ)) {ρ Rout r₀ : ℝ} (z₀ : Space d)
    (hr₀ : 0 ≤ r₀)
    (hsupp : ∀ j ∈ Z, ∀ x, f j x ≠ 0 → ‖x - zc j‖ ≤ Rout * ρ)
    (hfar : ∀ j ∈ Z, ‖zc j - z₀‖ + Rout * ρ < r₀ ∨ r₀ + Rout * ρ < ‖zc j - z₀‖) :
    ∀ j ∈ Z, ∀ u ∈ sphere (0 : Space d) 1, f j (z₀ + r₀ • u) = 0 := by
  intro j hj u hu
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hnorm : ‖r₀ • u‖ = r₀ := by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr₀]
  by_contra hne
  have hx := hsupp j hj _ hne
  rcases hfar j hj with h | h
  · have htri := norm_add_le (z₀ + r₀ • u - zc j) (zc j - z₀)
    have e : z₀ + r₀ • u - zc j + (zc j - z₀) = r₀ • u := by abel
    rw [e, hnorm] at htri
    linarith
  · have htri := norm_add_le (zc j - (z₀ + r₀ • u)) (r₀ • u)
    have e : zc j - (z₀ + r₀ • u) + r₀ • u = zc j - z₀ := by abel
    rw [e, hnorm, norm_sub_rev (zc j) (z₀ + r₀ • u)] at htri
    linarith

/-! ## The shifted distance and the visited universe -/

/-- SV-18.20: (13.29) at the shifted field, `D_h[K](q₁,q₂) + gmqS ≤ D_{h+f_Z}[K](q₁,q₂)`
(the discounted metric being `D_h`), gives `D_{h+f_Z}[K](q₁,q₂) ≥ L`. -/
theorem s18b2_shifted_distance_ge {Dh Dshift : ℝ≥0∞} {L drop : ℝ}
    (hL : Dh = ENNReal.ofReal L) (hdrop : Dh + ENNReal.ofReal drop ≤ Dshift) :
    ENNReal.ofReal L ≤ Dshift :=
  hL ▸ le_trans le_self_add hdrop

/-- SV-18.20: "Each visited label charges at least `a qS` on an untouched
confined shell along `P`. Because the bin has disjoint working regions these
charged intervals have disjoint interiors. Therefore `|V(h)| ≤ H₀/q`", with
`H₀ = M/a` from the shifted cap `L ≤ MS`. -/
theorem s18b2_visited_card_of_regions {X ι : Type*} (P : ℝ → X) (V : Finset ι)
    (α β : ι → ℝ) (W : ι → Set X) {L M S q a : ℝ}
    (hq : 0 < q) (hS : 0 < S) (ha : 0 < a)
    (hsub : ∀ i ∈ V, 0 ≤ α i ∧ β i ≤ L)
    (hmaps : ∀ i ∈ V, ∀ τ ∈ Icc (α i) (β i), P τ ∈ W i)
    (hW : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Disjoint (W i) (W j))
    (hlen : ∀ i ∈ V, a * q * S ≤ β i - α i)
    (hL : 0 ≤ L) (hcap : L ≤ M * S) :
    (V.card : ℝ) ≤ (M / a) / q := by
  have hab : ∀ i ∈ V, α i ≤ β i := fun i hi => by
    have := hlen i hi
    have : 0 < a * q * S := by positivity
    linarith
  have hord := s18b2_shortcut_intervals_ordered P V α β W hab hmaps hW
  have hdisj : (V : Set ι).PairwiseDisjoint fun i => Ioo (α i) (β i) := by
    intro i hi j hj hij
    simp only [Function.onFun]
    rcases hord i hi j hj hij with h | h
    · exact Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.2, hx'.1]
    · exact Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.1, hx'.2]
  exact visited_universe_card_le V α β hq hS ha hsub hlen hdisj hL hcap

end PositiveQMetric

#print axioms PositiveQMetric.s18b2_addFun_discount
#print axioms PositiveQMetric.s18b2_discounted_rule_eq
#print axioms PositiveQMetric.s18b2_normalized_scale_eq
#print axioms PositiveQMetric.s18b2_selected_path_common
#print axioms PositiveQMetric.s18b2_sphereAvg_addFun_of_vanish
#print axioms PositiveQMetric.s18b2_sphereAvg_addFun_sum_of_vanish
#print axioms PositiveQMetric.s18b2_unit_unchanged
#print axioms PositiveQMetric.s18b2_sphere_avoids_bin_supports
#print axioms PositiveQMetric.s18b2_macro_sphere_avoids_supports
#print axioms PositiveQMetric.s18b2_shifted_distance_ge
#print axioms PositiveQMetric.s18b2_visited_card_of_regions
