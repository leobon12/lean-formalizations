import MinkowskiContent.Cube.Borel
import MinkowskiContent.Profile.Measurability

/-!
# Cube assembly (packet MA-6): translation averages, the a.e. telescope and the a.e. scaling identity

Root `cube z L`, averaging box `Z₀ = cube b η`, grid `t_n = −log L + n log m` (`e^{-t_n} = L / m^n`), radii
`ε_j = e^{−ξ√j}`.

* (13.3) `lintegral_sum_desc_eq`, `integral_sum_desc_eq`: `∫_{Z₀} Σ_{κ ∈ D_n} G(z + r_n κ) dz = ∫ Σ_κ 1_{Z₀}(x − r_n κ) G(x) dx`.
* (13.4), a.e. form `ae_ae_chiBar_eq_phiRho`: a.s., for every `n`, for a.e. `x`, for every `j`,
  `χ̄_{ε_j}(x + r_n[0,1]^d; D_X) = φ_ρ(Q t_n − X_{t_n}(x) − √j, g_{t_n,x}, Z_n(x))` (Tonelli from the fixed-`x` form).
* (13.1), a.e. form `ae_ae_hasSum_chiBar`: a.s., for a.e. `z`, for every `ε > 0`,
  `Σ_n Σ_{κ ∈ D_n} χ̄_ε(C_κ) = V̄_ε(cube z L)` (finitely many nonzero terms: the descendants shrink, MA-4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (prof)
open MinkowskiContent.Field (fieldX fineShift)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## The grid -/

/-- `t_n = −log L + n log m`. -/
def tgrid (L : ℝ) (m n : ℕ) : ℝ := -Real.log L + n * Real.log m

theorem exp_neg_tgrid {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.exp (-tgrid L m n) = L / m ^ n := by
  rw [tgrid, show -(-Real.log L + n * Real.log m) = Real.log L - n * Real.log m by ring, Real.exp_sub,
    Real.exp_log hL, ← Real.log_pow, Real.exp_log (by positivity)]

theorem tgrid_nonneg {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) {m : ℕ} (hm : 0 < m) (n : ℕ) : 0 ≤ tgrid L m n := by
  have h1 : Real.log L ≤ 0 := Real.log_nonpos hL.le hL1
  have h2 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  unfold tgrid; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem descCorner_eq_latPt (z : Rd d) (L : ℝ) (m n : ℕ) (κ : Fin d → ℕ) :
    descCorner (fun i => z i) L m n κ = fun i => (z + latPt (L / m ^ n) κ) i := by
  funext i; simp [descCorner, latPt]

/-! ## Translation averages (13.3) -/

theorem lintegral_sum_desc_eq (b : Fin d → ℝ) (η r : ℝ) (S : Finset (Fin d → ℕ)) {G : Rd d → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ z in cube b η, ∑ κ ∈ S, G (z + latPt r κ) =
      ∫⁻ x, ∑ κ ∈ S, (cube b η).indicator 1 (x - latPt r κ) * G x := by
  have hZ : MeasurableSet (cube b η) := (Scale.isCompact_cube b η).isClosed.measurableSet
  have e1 : (cube b η).indicator (fun z => ∑ κ ∈ S, G (z + latPt r κ)) =
      fun z => ∑ κ ∈ S, (cube b η).indicator 1 z * G (z + latPt r κ) := by
    funext z
    by_cases hz : z ∈ cube b η
    · simp [hz]
    · simp [hz]
  calc ∫⁻ z in cube b η, ∑ κ ∈ S, G (z + latPt r κ)
      = ∫⁻ z, ∑ κ ∈ S, (cube b η).indicator 1 z * G (z + latPt r κ) := by rw [← lintegral_indicator hZ, e1]
    _ = ∑ κ ∈ S, ∫⁻ z, (cube b η).indicator 1 z * G (z + latPt r κ) :=
        lintegral_finsetSum _ fun κ _ => (measurable_one.indicator hZ).mul (hG.comp (measurable_add_const _))
    _ = ∑ κ ∈ S, ∫⁻ x, (cube b η).indicator 1 (x - latPt r κ) * G x := by
        refine Finset.sum_congr rfl fun κ _ => ?_
        have := lintegral_add_right_eq_self (μ := (volume : Measure (Rd d)))
          (fun x => (cube b η).indicator 1 (x - latPt r κ) * G x) (latPt r κ)
        simp only [add_sub_cancel_right] at this
        exact this
    _ = ∫⁻ x, ∑ κ ∈ S, (cube b η).indicator 1 (x - latPt r κ) * G x :=
        (lintegral_finsetSum _ fun κ _ => ((measurable_one.indicator hZ).comp (measurable_id.sub_const _)).mul hG).symm

theorem integral_sum_desc_eq (b : Fin d → ℝ) (η r : ℝ) (S : Finset (Fin d → ℕ)) {G : Rd d → ℝ}
    (hG : Measurable G) (hfin : ∫⁻ x, ∑ κ ∈ S, (cube b η).indicator 1 (x - latPt r κ) * ‖G x‖ₑ < ⊤) :
    ∫ z in cube b η, ∑ κ ∈ S, G (z + latPt r κ) =
      ∫ x, (∑ κ ∈ S, (cube b η).indicator 1 (x - latPt r κ)) * G x := by
  have hZ : MeasurableSet (cube b η) := (Scale.isCompact_cube b η).isClosed.measurableSet
  have hm1 : ∀ κ, Measurable fun x : Rd d => (cube b η).indicator (1 : Rd d → ℝ) (x - latPt r κ) := fun κ =>
    (measurable_one.indicator hZ).comp (measurable_id.sub_const _)
  have hint : ∀ κ ∈ S, Integrable (fun x => (cube b η).indicator (1 : Rd d → ℝ) (x - latPt r κ) * G x) := by
    intro κ hκ
    refine ⟨((hm1 κ).mul hG).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt ?_ hfin
    refine lintegral_mono fun x => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun κ => (cube b η).indicator 1 (x - latPt r κ) * ‖G x‖ₑ)
      (fun _ _ => zero_le) hκ)
    rw [enorm_mul]
    by_cases h : x - latPt r κ ∈ cube b η <;> simp [h]
  rw [← integral_indicator hZ]
  have : (cube b η).indicator (fun z => ∑ κ ∈ S, G (z + latPt r κ)) =
      fun z => ∑ κ ∈ S, (cube b η).indicator (1 : Rd d → ℝ) z * G (z + latPt r κ) := by
    funext z
    by_cases hz : z ∈ cube b η
    · simp [hz]
    · simp [hz]
  rw [this, integral_finsetSum]
  · simp only [Finset.sum_mul]
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have := integral_add_right_eq_self (μ := (volume : Measure (Rd d)))
      (fun x => (cube b η).indicator (1 : Rd d → ℝ) (x - latPt r κ) * G x) (latPt r κ)
    simp only [add_sub_cancel_right] at this
    exact this
  · intro κ hκ
    have h := (hint κ hκ).comp_add_right (latPt r κ)
    simpa only [Function.comp_def, add_sub_cancel_right] using h

/-! ## The a.e. scaling identity -/

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(13.4), a.e. form**: a.s., for all `n`, for a.e. `x`, for all `j`. -/
theorem ae_ae_chiBar_eq_phiRho (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {ρ : ℝ → ℝ}
    {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 0 < m) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ j : ℕ,
      chiBar ρ m (D (fieldX P W ω)) (fun i => x i) (L / m ^ n) (Real.exp (-(ξ * Real.sqrt j))) =
        phiRho ξ m (Q * tgrid L m n - bandField P W (tgrid L m n) x ω - Real.sqrt j)
          (prof P W (profR d) (tgrid L m n) x ω) (fineMark P W D ρ m (-Real.log L) (Real.log m) n x ω) := by
  have := hW.isProbabilityMeasure
  obtain ⟨SB, hSB, hSBae⟩ := exists_measurable_scount hD hW hρ.measurable
  refine ae_all_iff.2 fun n => ?_
  set r := L / (m : ℝ) ^ n
  have hr : 0 < r := by positivity
  have hrt : Real.exp (-tgrid L m n) = r := exp_neg_tgrid hL hm n
  -- the measurable set of good pairs `(ω, x)`
  let S : Set (Ω × Rd d) := {p | ∀ j : ℕ, chiBarB SB m p.1 (fun i => p.2 i) r (Real.exp (-(ξ * Real.sqrt j))) =
    phiRho ξ m (Q * tgrid L m n - bandField P W (tgrid L m n) p.2 p.1 - Real.sqrt j)
      (prof P W (profR d) (tgrid L m n) p.2 p.1) (fineMark P W D ρ m (-Real.log L) (Real.log m) n p.2 p.1)}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_eq_fun ?_ ?_
    · exact (measurable_chiBarB hSB m r _).comp (measurable_fst.prodMk
        ((WithLp.measurable_ofLp 2 _).comp measurable_snd))
    · have hu : Measurable fun p : Ω × Rd d => Q * tgrid L m n - bandField P W (tgrid L m n) p.2 p.1 - Real.sqrt j :=
        (measurable_const.sub ((Profile.measurable_bandField_uncurry (P := P) (W := W) (tgrid L m n)).comp
          (measurable_snd.prodMk measurable_fst))).sub_const _
      have hg : Measurable fun p : Ω × Rd d => prof P W (profR d) (tgrid L m n) p.2 p.1 :=
        (Profile.measurable_prof_uncurry (P := P) (W := W) (profR d) (tgrid L m n)).comp (measurable_snd.prodMk measurable_fst)
      have ht₀ : 0 ≤ -Real.log L := by have := Real.log_nonpos hL.le hL1; linarith
      have hℓ : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
      have hmk := isLocalMarks_fineMark hD hW hρ.measurable hm ht₀ hℓ
      have hZ0 : Measurable fun p : Rd d × Ω => fineMark P W D ρ m (-Real.log L) (Real.log m) n p.1 p.2 :=
        hmk.meas n
      have hZ : Measurable ((fun p : Rd d × Ω => fineMark P W D ρ m (-Real.log L) (Real.log m) n p.1 p.2) ∘
          Prod.swap) := hZ0.comp measurable_swap
      have hcomb := hu.prodMk (hg.prodMk hZ)
      have h3 := (measurable_phiRho ξ m).comp hcomb
      exact h3
  have hx : ∀ x : Rd d, ∀ᵐ ω ∂P, (ω, x) ∈ S := fun x => by
    filter_upwards [hSBae, ae_chiBar_eq_phiRho hD hW hρ hm (tgrid L m n) x] with ω hω hsc j
    have h1 := hsc (Real.sqrt j)
    rw [hrt, chiBar_eq_chiBarB hm hω _ hr] at h1
    exact h1
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure (Rd d)), (ω, x) ∈ S :=
    (Measure.ae_ae_comm (p := fun ω x => (ω, x) ∈ S) hS).2 (Eventually.of_forall hx)
  filter_upwards [h2, hSBae] with ω hω hω'
  filter_upwards [hω] with x hx j
  rw [chiBar_eq_chiBarB hm hω' _ hr]
  exact hx j

end MinkowskiContent.Cube

/-! ## The a.e. telescope -/

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

/-- **(13.1)**, deterministic: if the descendants' diameters tend to `0`, the telescope is a finite sum. -/
theorem hasSum_chiBar_desc {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 0 < m)
    (D : ContMetric d) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε)
    (h : Tendsto (fun n => ⨆ κ : descIdx d m n, diamIn D (tripleCube (descCorner a L m n κ) (L / m ^ n))
      (cube (descCorner a L m n κ) (L / m ^ n))) atTop (𝓝 0)) :
    HasSum (fun n => ∑ κ ∈ descIdx d m n, chiBar ρ m D (descCorner a L m n κ) (L / m ^ n) ε) (vbar ρ D a L ε) := by
  have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (vl * ε) := ENNReal.ofReal_pos.2 (mul_pos hρ.pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.eventually (Iio_mem_nhds hc)).mono fun _ h => le_of_lt h)
  have hvan : ∀ n ≥ N, ∑ κ ∈ descIdx d m n, vbar ρ D (descCorner a L m n κ) (L / m ^ n) ε = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun κ hκ => vbar_eq_zero hρ _ (by positivity) hε.le ?_
    exact (le_iSup (fun κ : descIdx d m n => diamIn D (tripleCube (descCorner a L m n κ) (L / m ^ n))
      (cube (descCorner a L m n κ) (L / m ^ n))) ⟨κ, hκ⟩).trans (hN n hn)
  have hpart := sum_chiBar_desc ρ hm D a L ε
  have hzero : ∀ n ∉ Finset.range N,
      ∑ κ ∈ descIdx d m n, chiBar ρ m D (descCorner a L m n κ) (L / m ^ n) ε = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have h1 := hpart (n + 1)
    rw [Finset.sum_range_succ, hpart n, hvan n hn, hvan (n + 1) (by omega)] at h1
    linarith
  have : HasSum (fun n => ∑ κ ∈ descIdx d m n, chiBar ρ m D (descCorner a L m n κ) (L / m ^ n) ε)
      (∑ n ∈ Finset.range N, ∑ κ ∈ descIdx d m n, chiBar ρ m D (descCorner a L m n κ) (L / m ^ n) ε) :=
    hasSum_sum_of_ne_finset_zero hzero
  rwa [hpart N, hvan N le_rfl, sub_zero] at this

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Shrinking for a.e. root position** (B-SHRINK, MA-4, plus Tonelli): a.s., for a.e. `z`, the level-`n`
descendants of `cube z L` have internal diameters `→ 0`. -/
theorem ae_ae_tendsto_diam_desc (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    {γ δ : ℝ} (hp : Chaos.IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Rd d)), Tendsto (fun n => ⨆ κ : descIdx d m n,
      diamIn (D (fieldX P W ω)) (tripleCube (descCorner (fun i => z i) L m n κ) (L / m ^ n))
        (cube (descCorner (fun i => z i) L m n κ) (L / m ^ n))) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have hQ := hp.Q_pos
  -- the exponent `q = Q/ξ`: `χ(q) = Q²/2 > d`
  have hq : 0 < Q / ξ := div_pos hQ hξ
  have hq' : Q / ξ < 2 * Q / ξ := by rw [mul_div_assoc]; linarith
  have hχ : (d : ℝ) < Coarse.chi ξ Q (Q / ξ) := by
    have h1 := hp.sqrt_lt
    have h2 : 2 * (d : ℝ) < Q ^ 2 := by
      have := Real.sqrt_lt_sqrt (by positivity) (show 2 * (d : ℝ) < 2 * d + 1 by linarith)
      have hs : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * d by positivity)]
    unfold Coarse.chi
    field_simp
    nlinarith
  obtain ⟨F, hF, hFae⟩ := Coarse.exists_measurable_diamIn_addFun hD P (Field.isLGFPlusCont_fieldX hW)
    (Scale.isOpen_tripleCube (0 : Fin d → ℝ) 1) (Scale.cube_subset_tripleCube one_pos)
    (Scale.cube_nonempty zero_le_one)
  have hdiam : ∀ᵐ ω ∂P, ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s →
      diamIn (D (fieldX P W ω)) (tripleCube a s) (cube a s) = F ((ω, 0), WithLp.toLp 2 a, s) := by
    filter_upwards [hFae] with ω hω a s hs
    have h := hω 0 (WithLp.toLp 2 a) s hs.ne'
    rwa [addFun_zero, image_affine_unit_tripleCube hs, image_affine_unit_cube hs] at h
  let Mn : ℕ → Ω × Rd d → ℝ≥0∞ := fun n p => ⨆ κ : descIdx d m n,
    F ((p.1, 0), WithLp.toLp 2 (descCorner (fun i => p.2 i) L m n κ), L / m ^ n)
  have hc : Measurable fun z : Rd d => (fun i => z i : Fin d → ℝ) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  have hMn : ∀ n, Measurable (Mn n) := fun n => Measurable.iSup fun κ => by
    have h1 : Measurable fun p : Ω × Rd d => (WithLp.toLp 2 (descCorner (fun i => p.2 i) L m n (κ : Fin d → ℕ)) :
        Rd d) := (WithLp.measurable_toLp 2 _).comp ((measurable_descCorner L m n (κ : Fin d → ℕ)).comp
          (hc.comp measurable_snd))
    exact hF.comp ((measurable_fst.prodMk measurable_const).prodMk (h1.prodMk measurable_const))
  have hS : MeasurableSet {p : Ω × Rd d | Tendsto (fun n => Mn n p) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 0) hMn
  have hz : ∀ z : Rd d, ∀ᵐ ω ∂P, Tendsto (fun n => Mn n (ω, z)) atTop (𝓝 0) := fun z => by
    filter_upwards [hdiam, Boundary.ae_tendsto_iSup_diamIn_desc hd hξ hD hW hq hq' hχ (fun i => z i) hL hL1 hm]
      with ω hω ht
    refine ht.congr fun n => ?_
    simp only [Mn]
    exact iSup_congr fun κ => hω _ _ (by positivity)
  have h2 := (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure (Rd d)))
    (p := fun ω z => Tendsto (fun n => Mn n (ω, z)) atTop (𝓝 0)) hS).2
    (Eventually.of_forall hz)
  filter_upwards [h2, hdiam] with ω hω hω'
  filter_upwards [hω] with z hz
  refine hz.congr fun n => ?_
  simp only [Mn]
  exact iSup_congr fun κ => (hω' _ _ (by positivity)).symm

end MinkowskiContent.Cube
