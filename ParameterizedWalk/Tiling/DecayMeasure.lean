import ParameterizedWalk.Tiling.ZeroPerimeter
import ParameterizedWalk.Prototype.Revuz
import BouRabeeGwynne.HalfspaceBoundary

/-!
# Measures with the decay condition and tilings

Blueprint W1 Lemma 1.5(i) (paper Remark 1.5): for `μ` with the decay condition (1.14),

* `measure_le_hausdorffMeasure`: `μ(A) ≤ C' H^{d-δ}(A)` for `A ⊆ D`;
* `measure_lt_top_of_isBounded`: `μ(D) < ∞` for bounded `D`;
* `measure_inter_hyperplane_eq_zero`: `μ(S ∩ D) = 0` for `S` in a hyperplane;
* `measure_frontier_inter_eq_zero`: `μ(∂P ∩ D) = 0` for a polytope `P`;
* `tsum_measure_cell_inter_le`: `∑_v μ(P_v ∩ D) ≤ μ(D)` for each tiling; `measure_iUnion_cell_inter`: additivity.

The clause "`μ` does not charge polar sets" of Lemma 1.5(i) rests on a capacity estimate that the blueprint cites
(`UNVERIFIED`); polar sets are not defined here. What is proved is the reduction,
`measure_eq_zero_of_hausdorffMeasure_eq_zero`: `μ(A) = 0` whenever `H^{d-δ}(A) = 0`.

Everything applies to the two parts `ν₁, ν₂` of a signed measure `ν = ν₁ - ν₂`, each with the decay condition
(`|ν|` has the decay condition iff both parts have it), which gives the statements for `|ν|`.
-/

open Set MeasureTheory Filter Module
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}

theorem DecayCondition.exponent_pos (h : DecayCondition D μ δ C) (hd : 1 ≤ d) : 0 < (d : ℝ) - δ := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith [h.2.1]

/-- Under the decay condition, points of `D` are `μ`-null (blueprint W1 Lemma 1.5(i), proof). -/
theorem DecayCondition.measure_singleton (h : DecayCondition D μ δ C) (hd : 1 ≤ d) {a : Euc d}
    (ha : a ∈ D) : μ {a} = 0 := by
  have hs := h.exponent_pos hd
  have hball := h.2.2.2
  have hlim : Tendsto (fun ρ : ℝ => ENNReal.ofReal (C * ρ ^ ((d : ℝ) - δ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ρ : ℝ => C * ρ ^ ((d : ℝ) - δ) :=
      continuous_const.mul (Real.continuous_rpow_const hs.le)
    have h0 := (ENNReal.continuous_ofReal.comp hc).tendsto 0
    simp only [Function.comp, Real.zero_rpow hs.ne', mul_zero, ENNReal.ofReal_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
  exact (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hρ.1))).trans (hball a ha ρ hρ.1.le hρ.2)

/-- Blueprint W1 Lemma 1.5(i): `μ(A) ≤ C' H^{d-δ}(A)` for `A ⊆ D`, with `C' = C 2^{d-δ}`. Any `A ⊆ D`; a cover
of `A` by small sets is replaced by balls of twice the diameter, centred in `A`. -/
theorem measure_le_hausdorffMeasure (h : DecayCondition D μ δ C) (hd : 1 ≤ d) {A : Set (Euc d)}
    (hA : A ⊆ D) :
    μ A ≤ ENNReal.ofReal (C * 2 ^ ((d : ℝ) - δ)) * μH[(d : ℝ) - δ] A := by
  have hs := h.exponent_pos hd
  have hCpos : 0 < C := h.2.2.1
  set s := (d : ℝ) - δ with hsdef
  set K := ENNReal.ofReal (C * 2 ^ s) with hK
  have hquarter : (0 : ℝ≥0∞) < 1 / 4 := by simp
  rw [Measure.hausdorffMeasure_apply]
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) => ⨅ (t : ℕ → Set (Euc d))
    (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s)
    (1 / 4 : ℝ≥0∞) hquarter) _)
  rw [ENNReal.mul_iInf_of_ne (by simpa [hK] using by positivity) ENNReal.ofReal_ne_top]
  refine le_iInf fun t => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa [hK] using by positivity) ENNReal.ofReal_ne_top]
  refine le_iInf fun hcover => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa [hK] using by positivity) ENNReal.ofReal_ne_top]
  refine le_iInf fun hdiam => ?_
  rw [← ENNReal.tsum_mul_left]
  have hsub : A ⊆ ⋃ n, t n ∩ A := fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨n, hn, hx⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  rcases (t n ∩ A).eq_empty_or_nonempty with hemp | ⟨a, hat, haA⟩
  · simp [hemp]
  have hne : (t n).Nonempty := ⟨a, hat⟩
  rw [iSup_pos hne]
  have hefin : Metric.ediam (t n) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (hdiam n)
  set e := (Metric.ediam (t n)).toReal with he
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have he4 : e ≤ 1 / 4 := by
    have := ENNReal.toReal_mono (by simp) (hdiam n)
    simpa [he] using this
  have hcl : t n ∩ A ⊆ Metric.closedBall a e := by
    rintro x ⟨hxt, -⟩
    rw [Metric.mem_closedBall, dist_edist]
    exact ENNReal.toReal_mono hefin (Metric.edist_le_ediam_of_mem hxt hat)
  rcases he0.eq_or_lt with he00 | hepos
  · have hsing : t n ∩ A ⊆ {a} := by
      rw [← he00, Metric.closedBall_zero] at hcl
      exact hcl
    have h0 : μ (t n ∩ A) = 0 := measure_mono_null hsing (h.measure_singleton hd (hA haA))
    simp [h0]
  · have hball : t n ∩ A ⊆ Metric.ball a (2 * e) :=
      hcl.trans (Metric.closedBall_subset_ball (by linarith))
    refine (measure_mono hball).trans ((h.2.2.2 a (hA haA) (2 * e) (by positivity) (by linarith)).trans ?_)
    have heq : ENNReal.ofReal (C * (2 * e) ^ s) = K * ENNReal.ofReal (e ^ s) := by
      rw [hK, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) he0]
      ring_nf
    rw [heq, ← ENNReal.ofReal_rpow_of_nonneg he0 hs.le, he, ENNReal.ofReal_toReal hefin]

/-- Blueprint W1 Lemma 1.5(i): `μ` vanishes on subsets of `D` with `H^{d-δ}(A) = 0`; this is the reduction of the
clause on polar sets to the capacity estimate. -/
theorem measure_eq_zero_of_hausdorffMeasure_eq_zero (h : DecayCondition D μ δ C) (hd : 1 ≤ d)
    {A : Set (Euc d)} (hA : A ⊆ D) (h0 : μH[(d : ℝ) - δ] A = 0) : μ A = 0 := by
  have := measure_le_hausdorffMeasure h hd hA
  rw [h0, mul_zero] at this
  exact le_antisymm this bot_le

/-- Blueprint W1 Lemma 1.5(i): `μ(D) < ∞` for bounded `D`. -/
theorem measure_lt_top_of_isBounded (h : DecayCondition D μ δ C) (hD : Bornology.IsBounded D) :
    μ D < ⊤ := by
  obtain ⟨t, htD, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (hD.isCompact_closure.totallyBounded.subset subset_closure) (1 / 2)
    (by norm_num)
  refine (measure_mono hcover).trans_lt ((measure_biUnion_lt_top htfin) fun x hx => ?_)
  exact (h.2.2.2 x (htD hx) (1 / 2) (by norm_num) (by norm_num)).trans_lt ENNReal.ofReal_lt_top

/-- Blueprint W1 Lemma 1.5(i): `μ(S) = 0` for `S` in a hyperplane (with `μ(S)` read as `μ(S ∩ D)`). The
boundedness of `S` in the blueprint is not needed. -/
theorem measure_inter_hyperplane_eq_zero (h : DecayCondition D μ δ C) (hd : 1 ≤ d) {n : Euc d}
    (hn : n ≠ 0) (c : ℝ) : μ ({x : Euc d | ⟪n, x⟫ = c} ∩ D) = 0 := by
  refine measure_eq_zero_of_hausdorffMeasure_eq_zero h hd inter_subset_right
    (measure_mono_null inter_subset_left (hausdorffMeasure_hyperplane_eq_zero hd hn c ?_))
  have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [h1]
  linarith [h.2.1]

/-- Blueprint W1 Lemma 1.5(i): `μ(∂P ∩ D) = 0` for each polytope `P`. -/
theorem measure_frontier_inter_eq_zero (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (P : ConvexPolytope d) :
    μ (frontier P.carrier ∩ D) = 0 := by
  have hsub : frontier P.carrier ∩ D ⊆ ⋃ p ∈ P.halfspaces, ⋃ _ : p.1 ≠ 0,
      {x : Euc d | ⟪p.1, x⟫ = p.2} ∩ D := by
    rintro x ⟨hx, hxD⟩
    obtain ⟨-, p, hp, hpn, hpx⟩ := P.mem_frontier_iff.mp hx
    simp only [mem_iUnion]
    exact ⟨p, hp, hpn, hpx, hxD⟩
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff P.halfspaces.countable_toSet).mpr fun p _ => ?_
  exact measure_iUnion_null fun hpn => measure_inter_hyperplane_eq_zero h hd hpn _

/-- Under the decay condition `μ(P ∩ D) = μ(int P ∩ D)`. -/
theorem measure_carrier_inter_eq (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (P : ConvexPolytope d) :
    μ (P.carrier ∩ D) = μ (interior P.carrier ∩ D) := by
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_left _ interior_subset))
  have hsub : P.carrier ∩ D ⊆ (interior P.carrier ∩ D) ∪ (frontier P.carrier ∩ D) := by
    rintro x ⟨hx, hxD⟩
    by_cases hi : x ∈ interior P.carrier
    · exact Or.inl ⟨hi, hxD⟩
    · exact Or.inr ⟨⟨subset_closure hx, hi⟩, hxD⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [measure_frontier_inter_eq_zero h hd P, add_zero]

variable (T : OrthogonalTiling d)

/-- Blueprint W1 Lemma 1.5(i): `∑_v μ(P_v ∩ D) ≤ μ(D)` for each tiling graph. -/
theorem tsum_measure_cell_inter_le (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (hDo : MeasurableSet D) :
    ∑' v, μ ((T.cell v).carrier ∩ D) ≤ μ D := by
  simp_rw [measure_carrier_inter_eq h hd]
  refine (tsum_meas_le_meas_iUnion_of_disjoint μ (fun v => isOpen_interior.measurableSet.inter hDo) ?_).trans
    (measure_mono (iUnion_subset fun v => inter_subset_right))
  intro v w hvw
  exact (T.interiors_pairwise_disjoint hvw).mono inter_subset_left inter_subset_left

/-- Blueprint W1 Lemma 1.5(i), "the tiles do not overlap for `μ`": for `A ⊆ V`,
`μ(P_A ∩ D) = ∑_{v ∈ A} μ(P_v ∩ D)`. -/
theorem measure_iUnion_cell_inter (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (hDo : MeasurableSet D)
    (A : Set T.V) :
    μ (⋃ v : A, (T.cell v).carrier ∩ D) = ∑' v : A, μ ((T.cell v).carrier ∩ D) := by
  have := countable_vertices T
  refine le_antisymm (measure_iUnion_le _) ?_
  simp_rw [measure_carrier_inter_eq h hd]
  refine (tsum_meas_le_meas_iUnion_of_disjoint μ (fun v : A => isOpen_interior.measurableSet.inter hDo) ?_).trans
    (measure_mono (iUnion_mono fun v => inter_subset_inter_left _ interior_subset))
  intro v w hvw
  exact (T.interiors_pairwise_disjoint (fun h => hvw (Subtype.ext h))).mono inter_subset_left inter_subset_left

/-- The singular set of a tiling with zero perimeter at `∞` is `μ`-null in `D`. (`H^{d-1}(X) = 0` and
`d - δ > d - 1`; blueprint W1 Lemma 1.5(i) with Lemma 1.2.A.) -/
theorem measure_singularSet_inter_eq_zero (h : DecayCondition D μ δ C) (hd : 2 ≤ d)
    (hZ : ZeroPerimeterAtInfinity T) : μ (singularSet T ∩ D) = 0 := by
  refine measure_eq_zero_of_hausdorffMeasure_eq_zero h (by omega) inter_subset_right
    (measure_mono_null inter_subset_left ?_)
  refine le_antisymm ?_ bot_le
  have hle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) - δ := by
    have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1]
    linarith [h.2.1]
  exact (Measure.hausdorffMeasure_mono hle _).trans (hausdorffMeasure_singularSet_eq_zero T hd hZ).le

/-- For a cell inside `D`, `μ(P_v) = μ(int P_v)`: the cell mass ignores the boundary (blueprint W1 Lemma 1.5(i),
used for `cellMass`). -/
theorem measure_cell_eq_interior (h : DecayCondition D μ δ C) (hd : 1 ≤ d) {v : T.V}
    (hv : (T.cell v).carrier ⊆ D) : μ (T.cell v).carrier = μ (interior (T.cell v).carrier) := by
  have h1 := measure_carrier_inter_eq h hd (T.cell v)
  rwa [inter_eq_left.mpr hv, inter_eq_left.mpr (interior_subset.trans hv)] at h1

/-- A cell inside `D` has finite mass: `μ(P_v) < ∞`, by compactness. -/
theorem measure_cell_lt_top (h : DecayCondition D μ δ C) {v : T.V}
    (hv : (T.cell v).carrier ⊆ D) : μ (T.cell v).carrier < ⊤ := by
  obtain ⟨t, htP, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (T.cell v).compact.totallyBounded (1 / 2) (by norm_num)
  refine (measure_mono hcover).trans_lt ((measure_biUnion_lt_top htfin) fun x hx => ?_)
  exact (h.2.2.2 x (hv (htP hx)) (1 / 2) (by norm_num) (by norm_num)).trans_lt ENNReal.ofReal_lt_top

/-! ### The same statements when `μ` lives on `D` (`μ(Dᶜ) = 0`, as in blueprint W1 Def 1.3) -/

section LivesOnD

variable (hμD : μ Dᶜ = 0)
include hμD

/-- Blueprint W1 Lemma 1.5(i): `μ(S) = 0` for `S` in a hyperplane, for `μ` living on `D`. -/
theorem measure_hyperplane_eq_zero (h : DecayCondition D μ δ C) (hd : 1 ≤ d) {n : Euc d} (hn : n ≠ 0)
    (c : ℝ) : μ {x : Euc d | ⟪n, x⟫ = c} = 0 := by
  rw [← measure_inter_conull hμD]
  exact measure_inter_hyperplane_eq_zero h hd hn c

/-- Blueprint W1 Lemma 1.5(i): `μ(∂P) = 0` for each polytope `P`, for `μ` living on `D`. -/
theorem measure_frontier_eq_zero (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (P : ConvexPolytope d) :
    μ (frontier P.carrier) = 0 := by
  rw [← measure_inter_conull hμD]
  exact measure_frontier_inter_eq_zero h hd P

/-- Blueprint W1 Lemma 1.5(i): `∑_v μ(P_v) ≤ μ(D)`, for `μ` living on `D`. -/
theorem tsum_measure_cell_le_of_decayCondition (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (hDo : MeasurableSet D) :
    ∑' v, μ (T.cell v).carrier ≤ μ D := by
  simp_rw [← measure_inter_conull (s := (T.cell _).carrier) hμD]
  exact tsum_measure_cell_inter_le T h hd hDo

/-- Blueprint W1 Lemma 1.5(i) as needed for the rate of the walk (Prop 2.17): the masses of the cells of any set of
vertices sum to at most `μ(D)`. -/
theorem tsum_subtype_measure_cell_le (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (hDo : MeasurableSet D)
    (A : Set T.V) : ∑' v : A, μ (T.cell v).carrier ≤ μ D :=
  (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun v => μ (T.cell v).carrier)).trans (tsum_measure_cell_le_of_decayCondition T hμD h hd hDo)

end LivesOnD

end ParameterizedWalk
