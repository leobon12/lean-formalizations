import StrongConfluence.LemCond
import StrongConfluence.NoiZoom
import StrongConfluence.NoiShift
import StrongConfluence.NoiLaw
import StrongConfluence.NoiCanon
import NonposCharge.Proofs.S13ResRep

/-!
# The conditional zero-one law for the white noise and a region `E`

* `HasShifts S`: every `u ∈ L²` has a shift map on the probability space of `S`; true for `Noi.canon K` (`hasShifts_canon`), and passes to `Noi.zoom S z hr`.
* `Null E u`: `u` is a shift with bounded support, scales in a compact subset of `(0,∞)`, which vanishes on `E`.
* `measurable_of_invariant`: a random element which is a function of the noise at positive scales and is almost surely unchanged by the shifts by all `u` with `Null E u` is a function of the noise in `E` (completed).
* `measurable_field_pos`, `measurable_H_pos`: `h` and `H_r` are functions of the noise at positive scales.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric StrongConfluence.Noi
open HigherDimLFPP (scaleKernel)
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Lem

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem isGauss {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) : IsGauss P W where
  measurable := hW.measurable
  law v := by
    have h := (hW.hasLaw (fun _ : Fin 1 => v) fun _ => 1).map_eq
    simpa using h
  lin a b v w := by
    filter_upwards [hW.add_ae (a • v) (b • w), hW.smul_ae a v, hW.smul_ae b w] with ω h1 h2 h3
    rw [h1, h2, h3]

/-! ### Vectors on a region -/

/-- the positive scales -/
def pos (d : ℕ) : Set (ℝ × Space d) := {p | 0 < p.1}

theorem measurableSet_pos : MeasurableSet (pos d) := measurableSet_lt measurable_const measurable_fst

/-- `v = 0` off `E` -/
def onE (E : Set (ℝ × Space d)) : Submodule ℝ (WhiteNoiseIndex d) where
  carrier := supportedNoiseVectors E
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × Space d))] with p h _
    rw [h]; rfl
  add_mem' {v w} hv hw := by
    filter_upwards [hv, hw, Lp.coeFn_add v w] with p h1 h2 h3 hp
    rw [h3, Pi.add_apply, h1 hp, h2 hp, add_zero]
  smul_mem' a v hv := by
    filter_upwards [hv, Lp.coeFn_smul a v] with p h1 h2 hp
    rw [h2, Pi.smul_apply, h1 hp, smul_zero]

/-- `u` has bounded support, scales in a compact subset of `(0,∞)`, and vanishes on `E`. -/
def Null (E : Set (ℝ × Space d)) (u : WhiteNoiseIndex d) : Prop := (∃ a b R, IsBoxed u a b R) ∧ ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∈ E → u p = 0

theorem Null.mono {E E' : Set (ℝ × Space d)} {u : WhiteNoiseIndex d} (h : Null E' u) (hE : E ⊆ E') : Null E u := ⟨h.1, h.2.mono fun _ h1 h2 => h1 (hE h2)⟩

/-- the subspace of these shifts -/
def offE (E : Set (ℝ × Space d)) : Submodule ℝ (WhiteNoiseIndex d) where
  carrier := {u | Null E u}
  zero_mem' := by
    have h := Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × Space d))
    exact ⟨⟨1, 1, 1, one_pos, h.mono fun p h _ => by rw [h]; rfl⟩, h.mono fun p h _ => by rw [h]; rfl⟩
  add_mem' := by
    rintro v w ⟨⟨a, b, R, hv⟩, hv'⟩ ⟨⟨a', b', R', hw⟩, hw'⟩
    have h1 := hv.mono (a' := min a a') (b' := max b b') (R' := max R R') (lt_min hv.pos hw.pos) (min_le_left _ _) (le_max_left _ _) (le_max_left _ _)
    have h2 := hw.mono (a' := min a a') (b' := max b b') (R' := max R R') (lt_min hv.pos hw.pos) (min_le_right _ _) (le_max_right _ _) (le_max_right _ _)
    refine ⟨⟨min a a', max b b', max R R', h1.pos, ?_⟩, ?_⟩
    · filter_upwards [h1.supp, h2.supp, Lp.coeFn_add v w] with p e1 e2 e3 hp
      rw [e3, Pi.add_apply, e1 hp, e2 hp, add_zero]
    · filter_upwards [hv', hw', Lp.coeFn_add v w] with p e1 e2 e3 hp
      rw [e3, Pi.add_apply, e1 hp, e2 hp, add_zero]
  smul_mem' := by
    rintro a v ⟨⟨a', b, R, hv⟩, hv'⟩
    refine ⟨⟨a', b, R, hv.pos, ?_⟩, ?_⟩
    · filter_upwards [hv.supp, Lp.coeFn_smul a v] with p h1 h2 hp
      rw [h2, Pi.smul_apply, h1 hp, smul_zero]
    · filter_upwards [hv', Lp.coeFn_smul a v] with p h1 h2 hp
      rw [h2, Pi.smul_apply, h1 hp, smul_zero]

theorem inner_eq_zero {E : Set (ℝ × Space d)} {v u : WhiteNoiseIndex d} (hv : v ∈ onE E) (hu : Null E u) : ⟪v, u⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [show v ∈ supportedNoiseVectors E from hv, hu.2] with p h1 h2
  by_cases hp : p ∈ E
  · rw [h2 hp, inner_zero_right]; rfl
  · rw [h1 hp, inner_zero_left]; rfl

/-- the boxes `[1/(n+1), n+1] × closedBall 0 (n+1)` -/
def bx (d n : ℕ) : Set (ℝ × Space d) := Icc (1 / ((n : ℝ) + 1)) (n + 1) ×ˢ Metric.closedBall 0 (n + 1)

theorem measurableSet_bx (n : ℕ) : MeasurableSet (bx d n) := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet

theorem eventually_mem_bx {p : ℝ × Space d} (hp : p ∈ pos d) : ∀ᶠ n in atTop, p ∈ bx d n := by
  have h0 : 0 < p.1 := hp
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds h0)
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max p.1 ‖p.2‖)
  filter_upwards [h1, h2] with n a1 a2
  have a3 := (le_max_left _ _).trans a2
  have a4 := (le_max_right _ _).trans a2
  exact ⟨⟨a1.le, by linarith⟩, by rw [mem_closedBall_zero_iff]; linarith⟩

theorem tendsto_cutN_bx {v : WhiteNoiseIndex d} (hv : v ∈ supportedNoiseVectors (pos d)) : Tendsto (fun n => cutN (measurableSet_bx (d := d) n) v) atTop (𝓝 v) := by
  have h : Tendsto (fun n => ‖cutN (measurableSet_bx (d := d) n) v - v‖ ^ 2) atTop (𝓝 0) := by
    have e : ∀ n, ‖cutN (measurableSet_bx (d := d) n) v - v‖ ^ 2 = ∫ p, (bx d n)ᶜ.indicator (fun p => v p ^ 2) p := fun n => by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (cutN (measurableSet_bx (d := d) n) v) v, coeFn_cutN (measurableSet_bx (d := d) n) v] with p h1 h2
      simp only [h1, Pi.sub_apply, h2, RCLike.inner_apply, conj_trivial]
      by_cases hp : p ∈ bx d n
      · rw [indicator_of_mem hp, indicator_of_notMem (show p ∉ (bx d n)ᶜ from fun h => h hp)]; ring
      · rw [indicator_of_notMem hp, indicator_of_mem (show p ∈ (bx d n)ᶜ from hp)]; ring
    simp only [e]
    rw [show (0 : ℝ) = ∫ _ : ℝ × Space d, (0 : ℝ) by simp]
    have hi : Integrable fun p => v p ^ 2 := (Lp.memLp v).integrable_sq
    refine tendsto_integral_of_dominated_convergence (fun p => v p ^ 2) (fun n => (hi.indicator (measurableSet_bx n).compl).aestronglyMeasurable) hi
      (fun n => ae_of_all _ fun p => ?_) ?_
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
    · filter_upwards [hv] with p hp
      by_cases h : p ∈ pos d
      · refine tendsto_const_nhds.congr' ((eventually_mem_bx h).mono fun n hn => ?_)
        exact (indicator_of_notMem (show p ∉ (bx d n)ᶜ from fun h => h hn) _).symm
      · refine tendsto_const_nhds.congr fun n => ?_
        have : (bx d n)ᶜ.indicator (fun p => v p ^ 2) p = 0 := indicator_apply_eq_zero.2 fun _ => by rw [hp h]; ring
        exact this.symm
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 := h.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h1

/-- The vectors on `E ∪ pos` are limits of sums `v + u`, `v` on `E`, `u` a shift which vanishes on `E`. -/
theorem subset_closure {E : Set (ℝ × Space d)} (hE : MeasurableSet E) : supportedNoiseVectors (E ∪ pos d) ⊆ closure ((onE E ⊔ offE E : Submodule ℝ (WhiteNoiseIndex d)) : Set (WhiteNoiseIndex d)) := by
  intro v hv
  have hv' : cutN hE.compl v ∈ supportedNoiseVectors (pos d) := by
    filter_upwards [hv, coeFn_cutN hE.compl v] with p h1 h2 hp
    rw [h2]
    exact indicator_apply_eq_zero.2 fun h3 => h1 fun h4 => h4.elim h3 hp
  have h := (tendsto_cutN_bx hv').const_add (cutN hE v)
  rw [cutN_add_compl] at h
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n => Submodule.add_mem_sup (cutN_supported hE v) ⟨⟨1 / ((n : ℝ) + 1), n + 1, n + 1, by positivity, ?_⟩, ?_⟩)
  · filter_upwards [cutN_supported (measurableSet_bx (d := d) n) (cutN hE.compl v)] with p h1 h2
    exact h1 fun h3 => h2 ⟨h3.1, mem_closedBall_zero_iff.1 h3.2⟩
  · filter_upwards [coeFn_cutN (measurableSet_bx (d := d) n) (cutN hE.compl v), coeFn_cutN hE.compl v] with p h1 h2 hp
    rw [h1]
    exact indicator_apply_eq_zero.2 fun _ => by rw [h2, indicator_of_notMem (not_not.2 hp : p ∉ Eᶜ)]

/-! ### The law -/

variable [NeZero d] {K : NoiseKernel d}

/-- Every `u ∈ L²` has a shift map. -/
def HasShifts (S : Setup K P) : Prop := ∀ u : WhiteNoiseIndex d, ∃ θ, IsShift S u θ

theorem hasShifts_canon (K : NoiseKernel d) : HasShifts (canon K) := fun u => ⟨_, canon_shift K u⟩

theorem HasShifts.zoom {S : Setup K P} (hS : HasShifts S) (z : Space d) {r : ℝ} (hr : 0 < r) : HasShifts (Noi.zoom S z hr) := fun u => by
  obtain ⟨θ, hθ⟩ := hS (simV z hr u)
  refine ⟨θ, hθ.measurable, ?_, fun v => ?_⟩
  · rw [hθ.law, (simV z hr).norm_map]; rfl
  · filter_upwards [hθ.noise (simV z hr v)] with ω h
    rw [zoom_W, h, (simV z hr).inner_map_map]

/-- A function of the noise in `E` is unchanged by the shifts which vanish on `E`. -/
theorem preimage_ae_eq {S : Setup K P} {u : WhiteNoiseIndex d} {θ : Ω → Ω} (hθ : IsShift S u θ) {E : Set (ℝ × Space d)} (hu : Null E u) {A : Set Ω}
    (hA : MeasurableSet[noiseBlockSigma P S.W E] A) : θ ⁻¹' A =ᵐ[P] A := by
  have hW := isGauss S.whiteNoise
  obtain ⟨hAm, B, ⟨C, hC, rfl⟩, hAB⟩ := hA
  -- it suffices to treat events of the noise itself; the family is uncountable, so compare measures of cylinders
  have key : ∀ C : Set (supportedNoiseVectors E → ℝ), MeasurableSet C → θ ⁻¹' (fullNoiseRestriction S.W E ⁻¹' C) =ᵐ[P] fullNoiseRestriction S.W E ⁻¹' C := by
    intro C hC
    refine MeasurableSpace.induction_on_inter (C := fun C _ => θ ⁻¹' (fullNoiseRestriction S.W E ⁻¹' C) =ᵐ[P] fullNoiseRestriction S.W E ⁻¹' C)
      (generateFrom_measurableCylinders (α := fun _ : supportedNoiseVectors E => ℝ)).symm isPiSystem_measurableCylinders EventuallyEqSet.rfl ?_ (fun C _ h => h.compl) (fun f _ _ h => ?_) C hC
    · intro C hC
      obtain ⟨J, T, hT, rfl⟩ := (mem_measurableCylinders _).1 hC
      have h1 : ∀ᵐ ω ∂P, ∀ v ∈ J, S.W v (θ ω) = S.W v ω := (ae_ball_iff J.countable_toSet).2 fun v _ => by
        filter_upwards [hθ.noise v] with ω h
        rw [h, inner_eq_zero v.2 hu, add_zero]
      refine eventuallyEqSet_iff.2 (h1.mono fun ω hω => ?_)
      have h2 : J.restrict (fullNoiseRestriction S.W E (θ ω)) = J.restrict (fullNoiseRestriction S.W E ω) := funext fun v => hω v v.2
      simp only [mem_preimage, mem_cylinder, h2]
    · simp only [preimage_iUnion]
      exact EventuallyEqSet.countable_iUnion h
  have h1 : θ ⁻¹' A =ᵐ[P] θ ⁻¹' (fullNoiseRestriction S.W E ⁻¹' C) := eventuallyEqSet_iff.2 (hθ.ae (eventuallyEqSet_iff.1 hAB))
  exact h1.trans ((key C hC).trans hAB.symm)

/-- **The conditional zero-one law for the noise.** `Z` is a function of the noise in `E` and at positive scales. If almost surely `Z(θω) = Z(ω)` for the shift by every `u` which vanishes on `E` (bounded support, scales in a
compact subset of `(0,∞)`), then `Z` is a function of the noise in `E`. -/
theorem measurable_of_invariant {S : Setup K P} (hS : HasShifts S) {E : Set (ℝ × Space d)} (hE : MeasurableSet E) {Y : Type*} [MeasurableSpace Y] {Z : Ω → Y}
    (hZ : Measurable[noiseBlockSigma P S.W (E ∪ pos d)] Z) (hinv : ∀ u θ, Null E u → IsShift S u θ → ∀ᵐ ω ∂P, Z (θ ω) = Z ω) : Measurable[noiseBlockSigma P S.W E] Z := by
  intro B hB
  obtain ⟨hAm, B', hB', hAB⟩ := hZ hB
  refine ⟨hAm, ?_⟩
  refine (isGauss S.whiteNoise).exists_local_event (V₀ := onE E) (V₁ := offE E) (subset_closure hE) hAm ⟨B', hB', hAB⟩ fun u hu => ?_
  obtain ⟨θ, hθ⟩ := hS u
  refine ⟨θ, ⟨hθ.measurable, hθ.law, fun v hv => ?_⟩, eventuallyEqSet_iff.2 ((hinv u θ hu hθ).mono fun ω h => ?_)⟩
  · filter_upwards [hθ.noise v] with ω h
    rw [h, inner_eq_zero hv hu, add_zero]
  · simp only [mem_preimage, h]

/-- the form for almost sure equality -/
theorem exists_local {S : Setup K P} (hS : HasShifts S) {E : Set (ℝ × Space d)} (hE : MeasurableSet E) {Y : Type*} [MeasurableSpace Y] {Z : Ω → Y}
    (hZ : ∃ Z', Measurable[noiseBlockSigma P S.W (E ∪ pos d)] Z' ∧ ∀ᵐ ω ∂P, Z ω = Z' ω) (hinv : ∀ u θ, Null E u → IsShift S u θ → ∀ᵐ ω ∂P, Z (θ ω) = Z ω) :
    ∃ G, Measurable[noiseBlockSigma P S.W E] G ∧ ∀ᵐ ω ∂P, Z ω = G ω := by
  obtain ⟨Z', h1, h2⟩ := hZ
  refine ⟨Z', measurable_of_invariant hS hE h1 fun u θ hu hθ => ?_, h2⟩
  filter_upwards [hinv u θ hu hθ, h2, hθ.ae h2] with ω a1 a2 a3
  exact a3.symm.trans (a1.trans a2)

/-! ### `h` and `H_r` are functions of the noise at positive scales -/

theorem measurable_field_pos (S : Setup K P) : Measurable[noiseBlockSigma P S.W (pos d)] (field S) := by
  refine (@measurable_distOn_iff d ⊤ Ω (noiseBlockSigma P S.W _) _).2 fun φ => ?_
  refine measurable_noiseBlockSigma ((measurable_distOn_apply φ).comp (measurable_field S)) ?_ (S.isPrePinned.ae_pairing φ)
  filter_upwards [S13Res.coeFn_prePinnedVector K φ] with p h hp
  have h0 : p.1 ∉ Ioi (0 : ℝ) := hp
  have h1 : p.1 ∉ Ici (1 : ℝ) := fun h => h0 (one_pos.trans_le (mem_Ici.1 h))
  rw [h, S13Res.tfun_eq K (integrable_testOn φ), indicator_of_notMem h0, indicator_of_notMem h1, mul_zero, sub_zero]

omit [NeZero d] in
theorem measurable_cmap {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → C(Space d, ℝ)} (h : ∀ x, Measurable fun ω => f ω x) : Measurable f := ContinuousMap.measurable_iff_eval.2 h

theorem measurable_H_pos (S : Setup K P) {r : ℝ} (hr : 0 < r) : Measurable[noiseBlockSigma P S.W (pos d)] (H S r) := by
  refine measurable_cmap (m := noiseBlockSigma P S.W (pos d)) fun x => ?_
  refine measurable_noiseBlockSigma ((ContinuousMap.measurable_iff_eval.1 (measurable_H S r)) x) ?_ (H_ae S hr x)
  filter_upwards [coeFn_hvec K hr x] with p h hp
  have h1 : p.1 ≤ 0 := not_lt.1 hp
  rw [h, indicator_of_notMem (show p.1 ∉ Ici r from fun h2 => (hr.trans_le h2).not_ge h1), indicator_of_notMem (show p.1 ∉ Ici (1 : ℝ) from fun h2 => (one_pos.trans_le h2).not_ge h1), sub_zero]

end StrongConfluence.Lem
