import LBMHigherDim.GMC.Moments.ClockKahane
import LBMHigherDim.GMC.Moments.ClockPaths
import LBMHigherDim.LBM.JointMeas

/-!
# The clock at the exit time of `B(0, 1/2)` and its two pieces (blueprint L1B, Theorem L1B.8, Steps 0–1)

* `halfClockApprox ν k ω = A^{2^{−k}}_{τ_{1/2}}[ν](ω)` and `halfClock ν ω = F_{τ_{1/2}}[ν](ω)` (`pcafClock`);
  locality (`halfClockApprox_congr`), joint measurability, and `A^{2^{−k}} → F` on `ClockExists` (`tendsto_halfClockApprox`).
* The two pieces of a path `b` from `0` (blueprint: Step 0 of Thm L1B.8, with the radii `1/16`, `3/8`, `1/2` and the scale
  `r = 1/8` so that the rescaled pieces are again paths up to `τ_{1/2}` and dyadic levels stay dyadic):
  piece A = `[0, ℓ_A]`, `ℓ_A = r² τ_{1/2}(S_{0,r} b)` (`= τ_{1/16}(b)`); piece B = `θ_T b` on `[0, ℓ_B]`, `T = τ_{3/8}(b)`,
  `ℓ_B = r² τ_{1/2}(S_{b_T, r} θ_T b)`. `halfClockApprox_ge_pieces`: `A^δ_{ℓ_A}(b) + A^δ_{ℓ_B}(θ_T b) ≤ A^δ_{τ_{1/2}}(b)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### The clock at `τ_{1/2}` -/

/-- `A^{2^{−k}}_{τ_{1/2}}[ν](ω)` (time `0` if `τ_{1/2} = ∞`). -/
noncomputable def halfClockApprox (ν : Measure (Euc d)) (k : ℕ) (ω : BrownianPath d) : ℝ :=
  GMCTilings.clockApprox ν ((1 / 2) ^ k) ω (exitBall (1 / 2) ω).toNNReal

/-- `F_{τ_{1/2}}[ν](ω)` (real part of `pcafClock`). -/
noncomputable def halfClock (ν : Measure (Euc d)) (ω : BrownianPath d) : ℝ :=
  (pcafClock ν ω (exitBall (1 / 2) ω).toNNReal).toReal

theorem halfClockApprox_nonneg (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (k : ℕ) (ω : BrownianPath d) :
    0 ≤ halfClockApprox ν k ω :=
  GMCTilings.clockApprox_nonneg ν (GMCTilings.dyadic_pos k) ω _

theorem halfClock_nonneg (ν : Measure (Euc d)) (ω : BrownianPath d) : 0 ≤ halfClock ν ω := ENNReal.toReal_nonneg

/-- Locality: `A^δ_{τ_{1/2}}(ω)` only depends on `ω` up to `τ_{1/2}(ω)`. -/
theorem halfClockApprox_congr (ν : Measure (Euc d)) (k : ℕ) {ω ω' : BrownianPath d} {t : ℝ≥0}
    (h : ∀ s ≤ t, ω s = ω' s) (hle : exitBall (1 / 2) ω ≤ t) : halfClockApprox ν k ω' = halfClockApprox ν k ω := by
  unfold halfClockApprox
  rw [exitBall_congr h hle]
  have hfin : exitBall (1 / 2) ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hτt : (exitBall (1 / 2) ω).toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]; exact hle
  exact (GMCTilings.clockApprox_congr ν (GMCTilings.dyadic_pos k) ω (fun u hu => h u (hu.trans hτt))).symm

section Family

variable {X : Type*} [MeasurableSpace X] {M : X → Measure (Euc d)}

/-- `(x, ω, t) ↦ A^ε_t[M x](ω)` is jointly measurable. -/
theorem measurable_clockApprox_family_time (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) {ε : ℝ}
    (hε : 0 < ε) : Measurable fun p : (X × BrownianPath d) × ℝ≥0 => GMCTilings.clockApprox (M p.1.1) ε p.1.2 p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ≥0) (q : X × BrownianPath d) => GMCTilings.clockApprox (M q.1) ε q.2 t)
    (fun q => by have := hlf q.1; exact GMCTilings.continuous_clockApprox (M q.1) hε q.2)
    (fun t => measurable_clockApprox_family hM hlf hε t)
  exact h.comp (measurable_snd.prodMk measurable_fst)

theorem measurable_halfClockApprox_family (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) (k : ℕ) :
    Measurable fun q : X × BrownianPath d => halfClockApprox (M q.1) k q.2 :=
  (measurable_clockApprox_family_time hM hlf (GMCTilings.dyadic_pos k)).comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp ((PCAF.measurable_exitBall (1 / 2)).comp measurable_snd)))

theorem measurable_halfClock_family (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) :
    Measurable fun q : X × BrownianPath d => halfClock (M q.1) q.2 := by
  have h : Measurable fun q : X × BrownianPath d =>
      limsup (fun k : ℕ => ENNReal.ofReal (halfClockApprox (M q.1) k q.2)) atTop :=
    Measurable.limsup fun k => (measurable_halfClockApprox_family hM hlf k).ennreal_ofReal
  exact h.ennreal_toReal

end Family

/-- On `ClockExists`, `A^{2^{−k}}_t → (F_t).toReal` for every `t`. -/
theorem tendsto_clockApprox_pcafClock {ν : Measure (Euc d)} {ω : BrownianPath d} (hex : GMCTilings.ClockExists ν ω)
    (t : ℝ≥0) : Tendsto (fun k : ℕ => GMCTilings.clockApprox ν ((1 / 2) ^ k) ω t) atTop
      (𝓝 (pcafClock ν ω t).toReal) := by
  obtain ⟨F, hF⟩ := hex
  have h := GMCTilings.tendsto_at_of_tendstoLocallyUniformly hF t
  have hnn : 0 ≤ F t := by
    refine ge_of_tendsto' h fun k => ?_
    unfold GMCTilings.clockApprox
    refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun u _ => ?_
    exact integral_nonneg fun y => GMCTilings.mollTest_nonneg (GMCTilings.dyadic_pos k) _ _
  have hp : pcafClock ν ω t = ENNReal.ofReal (F t) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp h).limsup_eq
  rw [hp, ENNReal.toReal_ofReal hnn]
  exact h

theorem tendsto_halfClockApprox {ν : Measure (Euc d)} {ω : BrownianPath d} (hex : GMCTilings.ClockExists ν ω) :
    Tendsto (fun k => halfClockApprox ν k ω) atTop (𝓝 (halfClock ν ω)) :=
  tendsto_clockApprox_pcafClock hex _

/-! ### The two pieces of a path from `0` -/

/-- `T = τ_{3/8}`. -/
noncomputable def pieceT (b : BrownianPath d) : ℝ≥0 := (exitBall (3 / 8) b).toNNReal

/-- `z = B_T`. -/
noncomputable def pieceZ (b : BrownianPath d) : Euc d := b (pieceT b)

/-- `θ_T b`. -/
noncomputable def pieceW (b : BrownianPath d) : BrownianPath d := shiftPath (pieceT b) b

/-- The rescaled piece A: `S_{0,1/8} b`. -/
noncomputable def pieceA (b : BrownianPath d) : BrownianPath d := GMCTilings.scalePath 0 (1 / 8) b

/-- The rescaled piece B: `S_{z,1/8} θ_T b`. -/
noncomputable def pieceB (b : BrownianPath d) : BrownianPath d := GMCTilings.scalePath (pieceZ b) (1 / 8) (pieceW b)

/-- `ℓ_A = r² τ_{1/2}(S_{0,r} b)`. -/
noncomputable def lenA (b : BrownianPath d) : ℝ≥0 := (1 / 8) ^ 2 * (exitBall (1 / 2) (pieceA b)).toNNReal

/-- `ℓ_B = r² τ_{1/2}(S_{z,r} θ_T b)`. -/
noncomputable def lenB (b : BrownianPath d) : ℝ≥0 := (1 / 8) ^ 2 * (exitBall (1 / 2) (pieceB b)).toNNReal

/-- The good paths: `b_0 = 0` and `τ_{1/2}(b) < ∞`. -/
def GoodPath (b : BrownianPath d) : Prop := b 0 = 0 ∧ exitBall (1 / 2) b ≠ ⊤

theorem shiftPath_apply_eq (s t : ℝ≥0) (ω : BrownianPath d) : shiftPath s ω t = ω (s + t) := rfl

theorem pieceW_zero (b : BrownianPath d) : pieceW b 0 = pieceZ b := shiftPath_apply_zero' _ _

theorem scale_eighth_mul (τ : ℝ≥0) : (1 / 8 : ℝ≥0) ^ 2 * (64 * τ) = τ := by
  rw [← mul_assoc]; norm_num

section Geometry

variable {b : BrownianPath d} (hb : GoodPath b)
include hb

theorem GoodPath.exitBall38_ne_top : exitBall (3 / 8) b ≠ ⊤ :=
  ne_top_of_le_ne_top hb.2 (exitBall_mono (by norm_num) b)

theorem GoodPath.coe_pieceT : (pieceT b : ℝ≥0∞) = exitBall (3 / 8) b :=
  ENNReal.coe_toNNReal hb.exitBall38_ne_top

theorem GoodPath.norm_pieceZ_le : ‖pieceZ b‖ ≤ 3 / 8 :=
  norm_le_of_le_exitBall (by rw [hb.1, norm_zero]; norm_num) hb.coe_pieceT.le

theorem GoodPath.le_norm_pieceZ : 3 / 8 ≤ ‖pieceZ b‖ := by
  have h := PCAF.exitBall_not_mem hb.exitBall38_ne_top
  simpa [pieceZ, pieceT, mem_ball_zero_iff] using h

theorem GoodPath.le_norm_exit : 1 / 2 ≤ ‖b (exitBall (1 / 2) b).toNNReal‖ := by
  have h := PCAF.exitBall_not_mem hb.2
  simpa [mem_ball_zero_iff] using h

theorem GoodPath.exitBall_pieceA_ne_top : exitBall (1 / 2) (pieceA b) ≠ ⊤ := by
  set τ := (exitBall (1 / 2) b).toNNReal
  refine ne_top_of_le_ne_top ENNReal.coe_ne_top (PCAF.exitBall_le_of_not_mem (s := 64 * τ) ?_)
  rw [mem_ball_zero_iff, not_lt, pieceA, GMCTilings.scalePath_apply, scale_eighth_mul, sub_zero, norm_smul]
  have h := hb.le_norm_exit
  norm_num
  linarith

theorem GoodPath.pieceT_le : pieceT b ≤ (exitBall (1 / 2) b).toNNReal :=
  ENNReal.toNNReal_mono hb.2 (exitBall_mono (by norm_num) b)

theorem GoodPath.exitBall_pieceB_ne_top : exitBall (1 / 2) (pieceB b) ≠ ⊤ := by
  set τ := (exitBall (1 / 2) b).toNNReal
  refine ne_top_of_le_ne_top ENNReal.coe_ne_top (PCAF.exitBall_le_of_not_mem (s := 64 * (τ - pieceT b)) ?_)
  rw [mem_ball_zero_iff, not_lt, pieceB, GMCTilings.scalePath_apply, scale_eighth_mul, pieceW,
    shiftPath_apply_eq, add_tsub_cancel_of_le hb.pieceT_le, norm_smul]
  have h1 := hb.le_norm_exit
  have h2 := hb.norm_pieceZ_le
  have h3 : ‖b τ‖ - ‖pieceZ b‖ ≤ ‖b τ - pieceZ b‖ := norm_sub_norm_le _ _
  norm_num
  linarith

/-- Piece A lies in `B̄(0, r/2)`, `r = 1/8`. -/
theorem GoodPath.norm_le_of_le_lenA {s : ℝ≥0} (hs : s ≤ lenA b) : ‖b s - 0‖ ≤ ((1 / 8 : ℝ≥0) : ℝ) / 2 := by
  have h := norm_sub_le_of_le_scale (R := 1 / 2) (by norm_num) (r := 1 / 8) (by norm_num) hb.1 hs
    hb.exitBall_pieceA_ne_top
  linarith

/-- Piece B lies in `B̄(z, r/2)`. -/
theorem GoodPath.norm_le_of_le_lenB {s : ℝ≥0} (hs : s ≤ lenB b) :
    ‖pieceW b s - pieceZ b‖ ≤ ((1 / 8 : ℝ≥0) : ℝ) / 2 := by
  have h := norm_sub_le_of_le_scale (R := 1 / 2) (by norm_num) (r := 1 / 8) (by norm_num) (pieceW_zero b) hs
    hb.exitBall_pieceB_ne_top
  linarith

theorem GoodPath.lenA_le : lenA b ≤ pieceT b := by
  have h : (lenA b : ℝ≥0∞) ≤ exitBall (3 / 8) b := by
    refine PCAF.le_exitBall_of_forall fun s hs => ?_
    have h1 := hb.norm_le_of_le_lenA (s := s) (by exact_mod_cast hs.le)
    rw [mem_ball_zero_iff]
    rw [sub_zero] at h1
    norm_num at h1
    linarith
  rw [← hb.coe_pieceT] at h
  exact_mod_cast h

theorem GoodPath.pieceT_add_lenB_le : pieceT b + lenB b ≤ (exitBall (1 / 2) b).toNNReal := by
  have h : ((pieceT b + lenB b : ℝ≥0) : ℝ≥0∞) ≤ exitBall (1 / 2) b := by
    refine PCAF.le_exitBall_of_forall fun s hs => ?_
    rw [mem_ball_zero_iff]
    rcases lt_or_ge s (pieceT b) with hsT | hsT
    · have h1 : (s : ℝ≥0∞) < exitBall (3 / 8) b := by rw [← hb.coe_pieceT]; exact_mod_cast hsT
      have h2 := mem_ball_zero_iff.1 (PCAF.mem_ball_of_lt_exitBall h1)
      linarith
    · have hu : s - pieceT b ≤ lenB b := by
        have : s < pieceT b + lenB b := by exact_mod_cast hs
        exact (tsub_le_iff_left.2 this.le)
      have h1 := hb.norm_le_of_le_lenB hu
      rw [pieceW, shiftPath_apply_eq, add_tsub_cancel_of_le hsT] at h1
      have h2 := hb.norm_pieceZ_le
      have h3 : ‖b s‖ ≤ ‖b s - pieceZ b‖ + ‖pieceZ b‖ := norm_le_norm_sub_add _ _
      norm_num at h1
      linarith
  have h' := ENNReal.toNNReal_mono hb.2 h
  rwa [ENNReal.toNNReal_coe] at h'

/-- **The two pieces** (blueprint L1B, Theorem L1B.8 Step 1, first display): `A^δ_{ℓ_A}(b) + A^δ_{ℓ_B}(θ_T b) ≤ A^δ_{τ_{1/2}}(b)`. -/
theorem GoodPath.clockApprox_pieces_le (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (k : ℕ) :
    GMCTilings.clockApprox ν ((1 / 2) ^ k) b (lenA b) + GMCTilings.clockApprox ν ((1 / 2) ^ k) (pieceW b) (lenB b) ≤
      halfClockApprox ν k b := by
  have hk := GMCTilings.dyadic_pos k
  have hmono := GMCTilings.monotone_clockApprox ν hk b
  calc GMCTilings.clockApprox ν ((1 / 2) ^ k) b (lenA b) +
        GMCTilings.clockApprox ν ((1 / 2) ^ k) (pieceW b) (lenB b)
      ≤ GMCTilings.clockApprox ν ((1 / 2) ^ k) b (pieceT b) +
        GMCTilings.clockApprox ν ((1 / 2) ^ k) (pieceW b) (lenB b) := by
        gcongr; exact hmono hb.lenA_le
    _ = GMCTilings.clockApprox ν ((1 / 2) ^ k) b (pieceT b + lenB b) :=
        (GMCTilings.clockApprox_add ν hk b _ _).symm
    _ ≤ halfClockApprox ν k b := hmono hb.pieceT_add_lenB_le

end Geometry

end LBMHigherDim
