import AlmostSureLFPP.LocCore
import AlmostSureLFPP.NzrCharge
import AlmostSureLFPP.NzrMedian
import AlmostSureLFPP.DirShift
import NonposCharge.Proofs.S15AtoQua
import NonposCharge.Proofs.S15AtoLine
import NonposCharge.Proofs.S10Cmp

/-!
# Step D2, first part: the normalizers of a weighted metric

* `exists_sets`: every normalizer `N(D)` is at least `D(A,B)` for two disjoint compact sets, `A ≠ ∅`, and `e₁ ∉ A`.
* `exists_direction`: a function `f ∈ C_c^∞`, `0 ≤ f ≤ 1`, equal to `1` on a neighbourhood of `A` which every curve from `A` to `B` has to leave, with average `< 1` over the unit sphere (it vanishes at `e₁`). One construction for the three normalizers; no shell is needed.
* `normalizer_weight_le`: `N(e^{ψg}·D)` changes by a factor `≤ e^{ψη}` if `g` changes by `≤ η`.
* `normalizer_tendsto`: `N(e^{ψvg}·D) → ∞` as `v → ∞`, if `g ≥ κ > 0` on the neighbourhood of `A`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (unitSphereProb)
open Metric (infDist)
open scoped ENNReal

namespace AlmostSureLFPP.Mun

variable {d : ℕ}

/-! ### The sets -/

theorem exists_sets (hd : 0 < d) {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) : ∃ A B : Set (Space d), IsCompact A ∧ IsCompact B ∧ A.Nonempty ∧ Disjoint A B ∧ HigherDimLFPP.e₁ d ∉ A ∧
    ∀ D : ExtMetric (Space d), setDist D A B ≤ N (AllChargeCovariance.intDist D) := by
  cases hN with
  | @shell _ a ha ha' =>
    refine ⟨cbox 0 a, lsph 0 (2 * a), isCompact_cbox 0 a, isCompact_lsph 0 _, cbox_nonempty ha.le, disjoint_cbox_lsph (by linarith), fun h => ?_, fun D => iInf₂_mono fun x _ => iInf₂_mono fun y _ => AllChargeCovariance.Plane.le_intDist_self D univ x y⟩
    have h1 : (1 : ℝ) ≤ a := by simpa [HigherDimLFPP.e₁] using h ⟨0, hd⟩
    have h2 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
    have h3 : 1 / (100 * √d) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  | @point _ hq =>
    refine ⟨{0}, {HigherDimLFPP.e₁ d}, isCompact_singleton, isCompact_singleton, singleton_nonempty _, disjoint_singleton.2 (HigherDimLFPP.e₁_ne_zero hd).symm, HigherDimLFPP.e₁_ne_zero hd, fun D => ?_⟩
    simp only [setDist, iInf_singleton]
    exact AllChargeCovariance.Plane.le_intDist_self D _ _ _
  | square =>
    refine ⟨ST.leftEdge, ST.rightEdge, ST.isCompact_leftEdge, ST.isCompact_rightEdge, ⟨0, rfl, le_rfl, zero_le_one⟩, Set.disjoint_left.2 fun z hz hz' => zero_ne_one (hz.1.symm.trans hz'.1), fun h => ?_, fun D => ?_⟩
    · have h1 : HigherDimLFPP.e₁ 2 0 = 0 := h.1
      simp [HigherDimLFPP.e₁] at h1
    · exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => AllChargeCovariance.Plane.le_intDist_self D _ x y

/-! ### The direction -/

/-- open sets which meet the unit sphere have positive measure -/
theorem sphere_pos (hd : 0 < d) {O : Set (Space d)} (hO : IsOpen O) {u : Space d} (hu : ‖u‖ = 1) (huO : u ∈ O) : 0 < unitSphereProb d O := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : 0 < (volume : Measure (Space d)).toSphere (Subtype.val ⁻¹' O) := (hO.preimage continuous_subtype_val).measure_pos _ ⟨⟨u, by simpa using hu⟩, huO⟩
  rw [unitSphereProb, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hO.measurableSet, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) h1.ne'

theorem exists_direction (hd : 0 < d) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hne : A.Nonempty) (hAB : Disjoint A B) (he : HigherDimLFPP.e₁ d ∉ A) :
    ∃ (r : ℝ) (f : C(Space d, ℝ)), 0 < r ∧ (∀ y ∈ B, 3 * r ≤ infDist y A) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, infDist x A ≤ 3 * r → f x = 1) ∧ Dir.sav f < 1 := by
  obtain ⟨y₀, hy₀, hmin⟩ := (hB.insert (HigherDimLFPP.e₁ d)).exists_isMinOn (insert_nonempty _ _) (Metric.continuous_infDist_pt A).continuousOn
  have hpos : 0 < infDist y₀ A := by
    refine (hA.isClosed.notMem_iff_infDist_pos hne).1 fun h => ?_
    rcases hy₀ with rfl | h'
    · exact he h
    · exact disjoint_left.1 hAB h h'
  set r := infDist y₀ A / 4 with hr
  have hr0 : 0 < r := by positivity
  have h4 : ∀ y ∈ insert (HigherDimLFPP.e₁ d) B, 4 * r ≤ infDist y A := fun y hy => by
    have : infDist y₀ A ≤ infDist y A := hmin hy
    rw [hr]; linarith
  obtain ⟨φ, h0, h1, h2, h3⟩ := exists_test_bump (Loc.isCompact_infDist_le hA hne (3 * r)) (isOpen_lt (Metric.continuous_infDist_pt A) (continuous_const (y := 4 * r)))
    ((Loc.isCompact_infDist_le hA hne (4 * r)).isBounded.subset fun x (hx : infDist x A < 4 * r) => hx.le) fun x (hx : infDist x A ≤ 3 * r) => lt_of_le_of_lt hx (by linarith)
  have hcs : HasCompactSupport (testC φ) := φ.hasCompactSupport
  refine ⟨r, testC φ, hr0, fun y hy => (by linarith : 3 * r ≤ 4 * r).trans (h4 y (mem_insert_of_mem _ hy)), φ.contDiff, hcs, fun x => ⟨h0 x, h1 x⟩, fun x hx => h2 x hx, ?_⟩
  have := HigherDimLQGMetric.isProbabilityMeasure_unitSphereProb (d := d) hd
  have hi : Integrable (testC φ) (unitSphereProb d) := (testC φ).continuous.integrable_of_hasCompactSupport hcs
  have hle : Dir.sav (testC φ) ≤ 1 := by
    have h : ∫ x, testC φ x ∂(unitSphereProb d) ≤ ∫ _, (1 : ℝ) ∂(unitSphereProb d) := integral_mono hi (integrable_const _) h1
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  refine lt_of_le_of_ne hle fun heq => ?_
  have h5 : ∫ x, (1 - testC φ x) ∂(unitSphereProb d) = 0 := by
    rw [integral_sub (integrable_const _) hi, show ∫ x, testC φ x ∂(unitSphereProb d) = 1 from heq]; simp
  have h6 := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (h1 x)) ((integrable_const _).sub hi)).1 h5
  have h7 : 0 < unitSphereProb d {x | testC φ x < 1} := sphere_pos hd (isOpen_lt (testC φ).continuous continuous_const) (HigherDimLFPP.norm_e₁ hd) (by
    change φ _ < 1
    rw [h3 _ (not_lt.2 (h4 _ (mem_insert _ _)))]; exact one_pos)
  refine h7.ne' (measure_mono_null (fun x hx => ?_) h6)
  have hx' : testC φ x < 1 := hx
  change ¬ (1 - testC φ x = 0)
  linarith

/-! ### Weights and normalizers -/

theorem normalizer_le_mul {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) {c : ℝ} (hc : 0 < c) {D E : ExtMetric (Space d)} (h : ∀ p, E p ≤ ENNReal.ofReal c * D p) :
    N (AllChargeCovariance.intDist E) ≤ ENNReal.ofReal c * N (AllChargeCovariance.intDist D) := by
  rw [← Nzr.normalizer_smul hN (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  exact Nzr.normalizer_mono hN fun U x y => NonposCharge.Proofs.S10Cmp.intDist_le_mul hc (fun x y => h (x, y)) U x y

/-- the weighted metrics for `f` and `f'`, `ψ|f - f'| ≤ η` -/
theorem normalizer_weight_le {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) {ψ η : ℝ} {f f' : Space d → ℝ} (hf : ∀ x, ψ * f x ≤ η + ψ * f' x) {D : LSCMetric (Space d)} {E E' : ExtMetric (Space d)}
    (hE : ∀ p, E p = expWeight ψ f D p) (hE' : ∀ p, E' p = expWeight ψ f' D p) :
    N (AllChargeCovariance.intDist E) ≤ ENNReal.ofReal (Real.exp η) * N (AllChargeCovariance.intDist E') :=
  normalizer_le_mul hN (Real.exp_pos _) fun p => by
    rw [hE, hE']
    exact weyl_le_mul _ (Real.exp_pos _) (fun x => by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hf x)) p

/-- `v ↦ N(e^{ψvg}·D)` is continuous for bounded `g`. -/
theorem normalizer_continuous {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) {ψ C : ℝ} (hψ : 0 < ψ) {g : Space d → ℝ} (hg : ∀ x, |g x| ≤ C) {D : LSCMetric (Space d)} {E : ℝ → ExtMetric (Space d)}
    (hE : ∀ v p, E v p = expWeight ψ (fun x => v * g x) D p) : Continuous fun v => N (AllChargeCovariance.intDist (E v)) := by
  have key : ∀ v w : ℝ, N (AllChargeCovariance.intDist (E v)) ≤ ENNReal.ofReal (Real.exp (ψ * (|v - w| * C))) * N (AllChargeCovariance.intDist (E w)) := fun v w => by
    refine normalizer_weight_le hN (fun x => ?_) (hE v) (hE w)
    have h1 : (v - w) * g x ≤ |v - w| * C := (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)))
    have h2 := mul_le_mul_of_nonneg_left h1 hψ.le
    linarith
  refine continuous_iff_continuousAt.2 fun w => ?_
  have hlim : ∀ s : ℝ, Tendsto (fun v : ℝ => ENNReal.ofReal (Real.exp (s * (ψ * (|v - w| * C)))) * N (AllChargeCovariance.intDist (E w))) (𝓝 w) (𝓝 (N (AllChargeCovariance.intDist (E w)))) := fun s => by
    have h1 : Continuous fun v : ℝ => ENNReal.ofReal (Real.exp (s * (ψ * (|v - w| * C)))) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have h2 := ENNReal.Tendsto.mul_const (b := N (AllChargeCovariance.intDist (E w))) (h1.tendsto w) (Or.inl (by simp))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim (-1)) (hlim 1) (fun v => ?_) fun v => ?_
  · have h1 := mul_le_mul_right (key w v) (ENNReal.ofReal (Real.exp (-1 * (ψ * (|v - w| * C)))))
    refine h1.trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, abs_sub_comm w v, neg_one_mul, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · simpa only [one_mul] using key v w

/-- **`N(e^{ψvg}·D) → ∞`**: every curve from `A` to `B` crosses a layer on which `g ≥ κ`. -/
theorem normalizer_tendsto {N : InternalDist d → ℝ≥0∞} {A B : Set (Space d)} (hA : IsCompact A) (hne : A.Nonempty) (hN : ∀ D : ExtMetric (Space d), setDist D A B ≤ N (AllChargeCovariance.intDist D)) {r : ℝ} (hr : 0 < r)
    (hB : ∀ y ∈ B, 3 * r ≤ infDist y A) {ψ κ : ℝ} (hψ : 0 < ψ) (hκ : 0 < κ) {g : Space d → ℝ} (hg : ∀ x, infDist x A ≤ 3 * r → κ ≤ g x) {D : LSCMetric (Space d)} (hc : Continuous D.toExtMetric.val) {E : ℝ → ExtMetric (Space d)}
    (hE : ∀ v p, E v p = expWeight ψ (fun x => v * g x) D p) : Tendsto (fun v => N (AllChargeCovariance.intDist (E v))) atTop (𝓝 ∞) := by
  obtain ⟨c, hc0, H⟩ := Loc.exists_layer_cost D (fun P a b hP _ => hc.comp_continuousOn hP.2) hA hne hr
  have h1 : Tendsto (fun v : ℝ => ENNReal.ofReal (Real.exp (ψ * (v * κ))) * ENNReal.ofReal c) atTop (𝓝 ∞) := by
    have h2 : Tendsto (fun v : ℝ => Real.exp (ψ * (v * κ)) * c) atTop atTop :=
      (Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_mul_const hκ).const_mul_atTop hψ)).atTop_mul_const hc0
    exact (ENNReal.tendsto_ofReal_atTop.comp h2).congr fun v => ENNReal.ofReal_mul (Real.exp_pos _).le
  refine tendsto_nhds_top_mono h1 ((eventually_ge_atTop 0).mono fun v hv => ?_)
  refine le_trans ?_ (hN (E v))
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  change _ ≤ E v (x, y)
  rw [hE]
  refine le_weyl fun P a b hP hL ha hb => H _ _ (fun z _ hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg z hz) hv) hψ.le)) P a b hP hL ?_ ⟨b, right_mem_Icc.2 hP.1, ?_⟩
  · rw [ha, Metric.infDist_zero_of_mem hx]; positivity
  · rw [hb]; exact hB y hy

end AlmostSureLFPP.Mun
