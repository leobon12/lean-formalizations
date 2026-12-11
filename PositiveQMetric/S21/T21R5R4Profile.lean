import PositiveQMetric.S18.NormalizedExit
import HigherDimLQGMetric.LogEnergy.CM

/-!
# R5-F3Bundle: the profile shape of the label certificate (QAUDIT-9 §G2.3), repaired

QAUDIT-9 §G2.3 types the deterministic profile shape with `supp` (support in the closed annulus
`{ρ₁ ≤ ‖·‖_∞ ≤ ρ₂}`) and `lower` (`prof ≥ c₀ > 0` on the **same** closed annulus) together with
continuity. For `d ≥ 1` these contradict each other at `‖y‖_∞ = ρ₁`: the profile vanishes for
`‖y‖_∞ < ρ₁` and is continuous, so it vanishes at `‖y‖_∞ = ρ₁` too
(`t21r5r4_profileShapeQ9_isEmpty`). The verbatim form is kept here as `T21R5ProfileShapeQ9`.

Repair (orchestrator addendum, R5-F3Bundle): an inner annulus `ρ₁ < ρ₁' < ρ₂' < ρ₂`; `supp` stays on
`[ρ₁, ρ₂]` (§G3's support annulus `(7/4, 12/5)`), `lower` moves to `[ρ₁', ρ₂']`. The structure
`T21R5ProfileShape` is inhabited by a smooth compactly supported profile at the §G3 constants
(`t21r5r4_profileShape_witness`), whose Cameron–Martin bound is `IsCMBounded`
(`HigherDimLQGMetric.LogEnergy.Basic`, the notion `s21B_cm_bound_output` uses) through
`HigherDimLQGMetric.exists_isCMBounded`.
-/

open Set Filter Topology

namespace PositiveQMetric

open HigherDimLQGMetric

/-- **QAUDIT-9 §G2.3's profile shape, verbatim** (uninhabited for `d ≥ 1`,
`t21r5r4_profileShapeQ9_isEmpty`). -/
structure T21R5ProfileShapeQ9 (d : ℕ) where
  prof : Space d → ℝ
  ρ₁ : ℝ
  ρ₂ : ℝ
  c₀ : ℝ
  M₁ : ℝ
  one_lt : 1 < ρ₁
  lt : ρ₁ < ρ₂
  lt_four : ρ₂ < 4
  c₀_pos : 0 < c₀
  nonneg : ∀ y, 0 ≤ prof y
  cont : Continuous prof
  supp : ∀ y, prof y ≠ 0 → ρ₁ ≤ cubicalRadius y ∧ cubicalRadius y ≤ ρ₂
  lower : ∀ y, ρ₁ ≤ cubicalRadius y → cubicalRadius y ≤ ρ₂ → c₀ ≤ prof y
  cm : IsCMBounded prof M₁

/-- The cubical radius of `t • e_{i₀}` is `|t|`. -/
theorem t21r5r4_cubicalRadius_smul_single {d : ℕ} (i₀ : Fin d) (t : ℝ) :
    cubicalRadius (t • EuclideanSpace.single i₀ (1 : ℝ) : Space d) = |t| := by
  unfold cubicalRadius
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).2 fun i => ?_
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  · have := norm_le_pi_norm (fun i : Fin d =>
      (t • EuclideanSpace.single i₀ (1 : ℝ) : Space d) i) i₀
    simpa using this

/-- **§G2.3's shape is uninhabited for `d ≥ 1`**: along the ray `t ↦ t·e₁`, the profile vanishes
for `0 < t < ρ₁` (`supp`), hence at `t = ρ₁` (continuity), while `lower` asks `prof ≥ c₀ > 0`
there. -/
theorem t21r5r4_profileShapeQ9_isEmpty {d : ℕ} (hd : 1 ≤ d) : IsEmpty (T21R5ProfileShapeQ9 d) := by
  refine ⟨fun P => ?_⟩
  set i₀ : Fin d := ⟨0, hd⟩
  set e : ℝ → Space d := fun t => t • EuclideanSpace.single i₀ (1 : ℝ) with he_def
  have he : Continuous e := continuous_id.smul continuous_const
  have hr : ∀ t, cubicalRadius (e t) = |t| := fun t => t21r5r4_cubicalRadius_smul_single i₀ t
  have hρ0 : 0 < P.ρ₁ := by linarith [P.one_lt]
  have hz : Ioo 0 P.ρ₁ ⊆ {t | P.prof (e t) = 0} := by
    intro t ht
    by_contra h
    have := (P.supp _ h).1
    rw [hr, abs_of_pos ht.1] at this
    linarith [ht.2]
  have hcl : IsClosed {t | P.prof (e t) = 0} := isClosed_eq (P.cont.comp he) continuous_const
  have hsub : closure (Ioo 0 P.ρ₁) ⊆ {t | P.prof (e t) = 0} := closure_minimal hz hcl
  rw [closure_Ioo hρ0.ne] at hsub
  have h0 : P.prof (e P.ρ₁) = 0 := hsub ⟨hρ0.le, le_rfl⟩
  have hlow := P.lower (e P.ρ₁) (by rw [hr, abs_of_pos hρ0]) (by rw [hr, abs_of_pos hρ0]; exact P.lt.le)
  linarith [P.c₀_pos]

/-- **The deterministic profile shape, repaired** (Prop. 13.42's family at unit scale, one shape;
the label `(z, j)` uses `y ↦ prof ((y − z) / 64^j)`): nonnegative, continuous, carried in the
annulus `{ρ₁ ≤ ‖·‖_∞ ≤ ρ₂}` with `1 < ρ₁ < ρ₂ < 4`, at least `c₀ > 0` on the **inner** annulus
`{ρ₁' ≤ ‖·‖_∞ ≤ ρ₂'}` with `ρ₁ < ρ₁' < ρ₂' < ρ₂`, Cameron–Martin bounded. -/
structure T21R5ProfileShape (d : ℕ) where
  prof : Space d → ℝ
  ρ₁ : ℝ
  ρ₂ : ℝ
  ρ₁' : ℝ
  ρ₂' : ℝ
  c₀ : ℝ
  M₁ : ℝ
  one_lt : 1 < ρ₁
  lt_inner : ρ₁ < ρ₁'
  inner_lt : ρ₁' < ρ₂'
  inner_lt' : ρ₂' < ρ₂
  lt_four : ρ₂ < 4
  c₀_pos : 0 < c₀
  nonneg : ∀ y, 0 ≤ prof y
  cont : Continuous prof
  supp : ∀ y, prof y ≠ 0 → ρ₁ ≤ cubicalRadius y ∧ cubicalRadius y ≤ ρ₂
  lower : ∀ y, ρ₁' ≤ cubicalRadius y → cubicalRadius y ≤ ρ₂' → c₀ ≤ prof y
  cm : IsCMBounded prof M₁

/-- The profile of the label `(z, j)` (§G2.3's `T21R5ProfileShape.at`; renamed, `at` is a
keyword). -/
noncomputable def T21R5ProfileShape.atLabel {d : ℕ} (P : T21R5ProfileShape d) (z : Space d) (j : ℤ) :
    Space d → ℝ :=
  fun y => P.prof (((64 : ℝ) ^ j)⁻¹ • (y - z))

theorem T21R5ProfileShape.lt {d : ℕ} (P : T21R5ProfileShape d) : P.ρ₁ < P.ρ₂ :=
  P.lt_inner.trans (P.inner_lt.trans P.inner_lt')

/-! ### The inhabitation witness at the §G3 constants -/

/-- The one-dimensional plateau `χ` (`= 1` on `[−a, a]`, `= 0` off `(−b, b)`, values in `[0, 1]`). -/
noncomputable def t21r5r4Bump (a b : ℝ) (ha : 0 < a) (hab : a < b) : ContDiffBump (0 : ℝ) :=
  ⟨a, b, ha, hab⟩

/-- **The witness profile**: `y ↦ ∏ᵢ χ_{ρ₂',ρ₂}(yᵢ) − ∏ᵢ χ_{ρ₁,ρ₁'}(yᵢ)`. -/
noncomputable def t21r5r4WitnessProf (d : ℕ) (ρ₁ ρ₁' ρ₂' ρ₂ : ℝ) (h1 : 0 < ρ₁) (h2 : ρ₁ < ρ₁')
    (h3 : 0 < ρ₂') (h4 : ρ₂' < ρ₂) : Space d → ℝ :=
  fun y => (∏ i : Fin d, t21r5r4Bump ρ₂' ρ₂ h3 h4 (y i)) -
    ∏ i : Fin d, t21r5r4Bump ρ₁ ρ₁' h1 h2 (y i)

section Witness

variable {d : ℕ} {ρ₁ ρ₁' ρ₂' ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : ρ₁ < ρ₁') (h3 : 0 < ρ₂')
  (h4 : ρ₂' < ρ₂)

include h1 h2 h3 h4 in
theorem t21r5r4WitnessProf_contDiff (n : ℕ∞) :
    ContDiff ℝ n (t21r5r4WitnessProf d ρ₁ ρ₁' ρ₂' ρ₂ h1 h2 h3 h4) := by
  unfold t21r5r4WitnessProf
  have hcoord : ∀ i : Fin d, ContDiff ℝ (n : WithTop ℕ∞) (fun y : Space d => y i) := fun i =>
    (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).contDiff
  refine ContDiff.sub (contDiff_prod fun i _ => ?_) (contDiff_prod fun i _ => ?_)
  · exact (t21r5r4Bump ρ₂' ρ₂ h3 h4).contDiff.comp (hcoord i)
  · exact (t21r5r4Bump ρ₁ ρ₁' h1 h2).contDiff.comp (hcoord i)

theorem t21r5r4Bump_eq_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {t : ℝ} (ht : |t| ≤ a) :
    t21r5r4Bump a b ha hab t = 1 :=
  (t21r5r4Bump a b ha hab).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)

theorem t21r5r4Bump_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {t : ℝ} (ht : b ≤ |t|) :
    t21r5r4Bump a b ha hab t = 0 :=
  (t21r5r4Bump a b ha hab).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)

/-- The inner product of plateaus is below the outer one (`χ_{ρ₁,ρ₁'} ≤ χ_{ρ₂',ρ₂}` pointwise
since `ρ₁' < ρ₂'`). -/
theorem t21r5r4WitnessProf_nonneg (h5 : ρ₁' < ρ₂') (y : Space d) :
    0 ≤ t21r5r4WitnessProf d ρ₁ ρ₁' ρ₂' ρ₂ h1 h2 h3 h4 y := by
  unfold t21r5r4WitnessProf
  rw [sub_nonneg]
  refine Finset.prod_le_prod₀ (fun i _ => (t21r5r4Bump ρ₁ ρ₁' h1 h2).nonneg) fun i _ => ?_
  by_cases hi : |y i| < ρ₁'
  · rw [t21r5r4Bump_eq_one h3 h4 (by linarith)]
    exact (t21r5r4Bump ρ₁ ρ₁' h1 h2).le_one
  · rw [t21r5r4Bump_eq_zero h1 h2 (not_lt.mp hi)]
    exact (t21r5r4Bump ρ₂' ρ₂ h3 h4).nonneg

include h1 h2 h3 h4 in
theorem t21r5r4WitnessProf_eq_zero_of_lt (h5 : ρ₁' < ρ₂') {y : Space d}
    (hy : cubicalRadius y < ρ₁) : t21r5r4WitnessProf d ρ₁ ρ₁' ρ₂' ρ₂ h1 h2 h3 h4 y = 0 := by
  unfold t21r5r4WitnessProf
  have hc : ∀ i, |y i| < ρ₁ := fun i =>
    (norm_le_pi_norm (fun i : Fin d => y i) i).trans_lt hy
  rw [Finset.prod_eq_one fun i _ => t21r5r4Bump_eq_one h3 h4 (by linarith [hc i]),
    Finset.prod_eq_one fun i _ => t21r5r4Bump_eq_one h1 h2 (hc i).le, sub_self]

include h1 h2 h3 h4 in
theorem t21r5r4WitnessProf_eq_zero_of_gt (h5 : ρ₁' < ρ₂') {y : Space d}
    (hy : ρ₂ < cubicalRadius y) : t21r5r4WitnessProf d ρ₁ ρ₁' ρ₂' ρ₂ h1 h2 h3 h4 y = 0 := by
  unfold t21r5r4WitnessProf
  have hρ₂ : 0 ≤ ρ₂ := by linarith
  obtain ⟨i, hi⟩ : ∃ i, ρ₂ < |y i| := by
    by_contra h
    push Not at h
    exact absurd ((pi_norm_le_iff_of_nonneg hρ₂).2 fun i => by
      simpa [Real.norm_eq_abs] using h i) (not_le.mpr hy)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (t21r5r4Bump_eq_zero h3 h4 hi.le),
    Finset.prod_eq_zero (Finset.mem_univ i) (t21r5r4Bump_eq_zero h1 h2 (by linarith)), sub_self]

include h1 h2 h3 h4 in
theorem t21r5r4WitnessProf_eq_one (_h5 : ρ₁' < ρ₂') {y : Space d}
    (hy₁ : ρ₁' ≤ cubicalRadius y) (hy₂ : cubicalRadius y ≤ ρ₂') :
    t21r5r4WitnessProf d ρ₁ ρ₁' ρ₂' ρ₂ h1 h2 h3 h4 y = 1 := by
  unfold t21r5r4WitnessProf
  have hc : ∀ i, |y i| ≤ ρ₂' := fun i => (norm_le_pi_norm (fun i : Fin d => y i) i).trans hy₂
  obtain ⟨i, hi⟩ : ∃ i, ρ₁' ≤ |y i| := by
    by_contra h
    push Not at h
    exact absurd ((pi_norm_lt_iff (by linarith)).2 fun i => by
      simpa [Real.norm_eq_abs] using h i) (not_lt.mpr hy₁)
  rw [Finset.prod_eq_one fun i _ => t21r5r4Bump_eq_one h3 h4 (hc i),
    Finset.prod_eq_zero (Finset.mem_univ i) (t21r5r4Bump_eq_zero h1 h2 hi), sub_zero]

include h1 h2 h3 h4 in
theorem t21r5r4WitnessProf_hasCompactSupport (h5 : ρ₁' < ρ₂') :
    HasCompactSupport (t21r5r4WitnessProf d ρ₁ ρ₁' ρ₂' ρ₂ h1 h2 h3 h4) := by
  set T : Space d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : Fin d → ℝ) ρ₂).image
    T.symm.continuous) fun y hy => ?_
  refine t21r5r4WitnessProf_eq_zero_of_gt h1 h2 h3 h4 h5 (not_le.mp fun hle => hy ?_)
  refine ⟨T y, ?_, T.symm_apply_apply y⟩
  rw [mem_closedBall_zero_iff]
  exact hle

end Witness

/-- **The repaired shape is inhabited** (the probe of the new structure, at the §G3 constants
`(ρ₁, ρ₂) = (7/4, 12/5)` with inner annulus `(ρ₁', ρ₂') = (15/8, 9/4)`, `c₀ = 1`): a smooth
compactly supported profile, Cameron–Martin bounded by `exists_isCMBounded`. -/
theorem t21r5r4_profileShape_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : T21R5ProfileShape d, P.ρ₁ = 7 / 4 ∧ P.ρ₂ = 12 / 5 ∧ P.ρ₁' = 15 / 8 ∧ P.ρ₂' = 9 / 4 ∧
      P.c₀ = 1 ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P.prof ∧ HasCompactSupport P.prof := by
  have h1 : (0 : ℝ) < 7 / 4 := by norm_num
  have h2 : (7 / 4 : ℝ) < 15 / 8 := by norm_num
  have h3 : (0 : ℝ) < 9 / 4 := by norm_num
  have h4 : (9 / 4 : ℝ) < 12 / 5 := by norm_num
  have h5 : (15 / 8 : ℝ) < 9 / 4 := by norm_num
  set F := t21r5r4WitnessProf d (7 / 4) (15 / 8) (9 / 4) (12 / 5) h1 h2 h3 h4 with hF
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := t21r5r4WitnessProf_contDiff h1 h2 h3 h4 _
  have hcs : HasCompactSupport F := t21r5r4WitnessProf_hasCompactSupport h1 h2 h3 h4 h5
  obtain ⟨M, -, hM⟩ := exists_isCMBounded hd hsmooth hcs
  let P : T21R5ProfileShape d :=
    { prof := F
      ρ₁ := 7 / 4
      ρ₂ := 12 / 5
      ρ₁' := 15 / 8
      ρ₂' := 9 / 4
      c₀ := 1
      M₁ := M
      one_lt := by norm_num
      lt_inner := h2
      inner_lt := h5
      inner_lt' := h4
      lt_four := by norm_num
      c₀_pos := one_pos
      nonneg := t21r5r4WitnessProf_nonneg h1 h2 h3 h4 h5
      cont := hsmooth.continuous
      supp := fun y hy =>
        ⟨not_lt.mp fun hlt => hy (t21r5r4WitnessProf_eq_zero_of_lt h1 h2 h3 h4 h5 hlt),
          not_lt.mp fun hlt => hy (t21r5r4WitnessProf_eq_zero_of_gt h1 h2 h3 h4 h5 hlt)⟩
      lower := fun y hy₁ hy₂ => (t21r5r4WitnessProf_eq_one h1 h2 h3 h4 h5 hy₁ hy₂).ge
      cm := hM }
  exact ⟨P, rfl, rfl, rfl, rfl, rfl, hsmooth, hcs⟩

/-- `T21R5ProfileShape d` is nonempty for `d ≥ 1`. -/
theorem t21r5r4_profileShape_nonempty {d : ℕ} (hd : 1 ≤ d) : Nonempty (T21R5ProfileShape d) :=
  let ⟨P, _⟩ := t21r5r4_profileShape_witness hd; ⟨P⟩

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4_profileShapeQ9_isEmpty
#print axioms PositiveQMetric.t21r5r4_profileShape_witness
#print axioms PositiveQMetric.t21r5r4_profileShape_nonempty
