import ChargeContinuity.C11Det
import ChargeContinuity.C11Law
import ChargeContinuity.A2xPin
import ChargeContinuity.A3Shift
import ChargeContinuity.C10
import ChargeContinuity.SkelCJoin3
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# `StC11`, Proposition 3.1: `sup_{t ∈ I} R_t(β) < ∞`

* `main_t`: `Skel.StC11t`, the transfer from the two centres to any two points of an edge, from `StB7`(a).
* `main`: `Skel.StC11` from the statements of `StC9`, `StC8` and `StB2`, `StB6`, `StB7`.

The transfer: `T x = w + ρ O x` moves the centres `(z₀,z₁)` to `(z,z')`. `X` plus a continuous function `f₀`, and `X(w + ρO·)` plus a continuous function `f`, are the field pinned by `pinA d`, so they have the same law; `|f₀|, |f| ≤ M` on `V̄` off a small probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open HigherDimLFPP.Perc (Zd LAdj)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.C11

variable {d : ℕ}

/-- a linear isometry which moves `u` to a given vector of the same norm -/
theorem exists_iso {u v : Space d} (h : ‖u‖ = ‖v‖) : ∃ O : Space d ≃ₗᵢ[ℝ] Space d, O u = v := ⟨_, Submodule.reflection_sub h⟩

/-- **A bounded change of the field**: `D' = e^{tf}·D`, `|f| ≤ M` on `F` -/
theorem punD_weyl {D D' : LSCMetric (Space d)} (hD : Tkt.Reg D.toExtMetric) {f : C(Space d, ℝ)} {t b M : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) (hD' : ∀ x y, D' (x, y) = NonposCharge.weyl D.toExtMetric (fun x => Real.exp (t * f x)) (x, y))
    {F : Set (Space d)} (hf : ∀ x ∈ F, |f x| ≤ M) (w : Space d → ℝ) (z z' : Space d) (a : ℝ) :
    punD D'.toExtMetric w F z z' a ≤ ENNReal.ofReal (Real.exp (b * M)) * punD D.toExtMetric w F z z' a := by
  have h := punD_map (D := D.toExtMetric) (D' := D'.toExtMetric) (w := w) (w' := w) (F := F) (F' := F) (T := id) (z := z) (z' := z') (ρ := 1) (a := a) (κ := 1) (c := Real.toNNReal (Real.exp (b * M)))
    one_pos (Real.toNNReal_pos.2 (Real.exp_pos _)) (fun x y => (one_mul _).symm) one_pos (mapsTo_id _)
    (fun P u v hP hm => dom_weyl hD (f := fun x => t * f x) (continuous_const.mul f.continuous) hD' (fun x hx => ?_) hP hm) (fun x _ _ _ => (one_mul _).ge)
  · rw [one_mul, ENNReal.ofReal_one, mul_one] at h
    exact h
  · rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    have h1 := hf x hx
    exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) ht).trans (mul_le_mul_of_nonneg_right htb ((abs_nonneg _).trans h1)))

theorem norm_le_sum (x : Space d) : ‖x‖ ≤ ∑ j, |x j| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- the points of a unit edge -/
theorem edge_pts [NeZero d] {k' : ℕ} {i' : Zd d} (h : IsEdge 0 0 k' i') {z z' : Space d} (hz : z ∈ sball 0 (0 : Zd d)) (hz' : z' ∈ sball k' i') : k' ≤ 1 ∧ ‖z‖ ≤ 1 / 32 ∧ 1 ≤ ‖z - z'‖ ∧ ‖z - z'‖ ≤ 33 / 4 := by
  have h0 : sctr 0 (0 : Zd d) = 0 := HigherDimLFPP.DGZ.latPt_zero _
  have hz1 := hz
  rw [sball, h0, mem_closedBall_zero_iff, msh_zero] at hz1
  have hz2 := hz'
  rw [sball, Metric.mem_closedBall, dist_eq_norm] at hz2
  have h2 := msh_le_one k'
  have h1 : ‖sctr k' i'‖ ≤ 8 := by
    have h4 : ∑ j, |i' j| = 1 := by
      rcases h with ⟨-, h⟩ | ⟨-, rfl⟩
      · have h5 : ∑ j, |(0 : Zd d) j - i' j| = 1 := h
        simpa using h5
      · have h5 : ∀ j, |child (0 : Zd d) j| = if j = 0 then 1 else 0 := fun j => by
          by_cases hj : j = 0 <;> simp [child, e1, hj]
        simp [h5]
    have h5 : ∑ j, |(i' j : ℝ)| = 1 := by exact_mod_cast h4
    refine (norm_le_sum _).trans ?_
    have h6 : ∀ j, |sctr k' i' j| = 8 * msh k' * |(i' j : ℝ)| := fun j => by
      rw [sctr, HigherDimLFPP.DGZ.latPt_apply, abs_mul, abs_of_nonneg (by have := msh_pos k'; positivity)]
    rw [Finset.sum_congr rfl fun j _ => h6 j, ← Finset.mul_sum, h5]
    linarith
  refine ⟨(C10.edge_facts h).1, hz1, C10.edge_sep h z hz z' hz', ?_⟩
  have h3 : ‖z - z'‖ ≤ ‖z‖ + (‖z' - sctr k' i'‖ + ‖sctr k' i'‖) := (norm_sub_le _ _).trans (add_le_add le_rfl (by simpa using norm_add_le (z' - sctr k' i') (sctr k' i')))
  linarith

theorem norm_center_le {T : Tgt d} (hT : T.Ok) (i : Fin 2) : ‖T.z i‖ ≤ 5 / 2 * √d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ j ∈ Finset.univ, ‖T.z i j‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := fun j _ => by
    have h1 := hT.mem i j
    rw [PiLp.zero_apply, sub_zero] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]

variable [NeZero d] {K : NoiseKernel d}

/-- **`StC11`, transfer to the edges** -/
theorem main_t (h7 : ∀ K : NoiseKernel d, StB7 d K) : StC11t d := by
  intro hd K
  refine ⟨1, one_pos, fun Y hY _ _ p hp => ?_⟩
  have hd1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hdd : √(d : ℝ) ≤ d := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
  have hb : 0 < Y.b := hY.a_pos.trans_le hY.a_le
  -- the exponents
  set Λ : ℝ := |Y.χ Y.a| + √(2 * d) * (Y.b - Y.a) with hΛ
  have hχ : ∀ t ∈ Icc Y.a Y.b, |Y.χ t| ≤ Λ := fun t ht => by
    have h1 := (h7 K hd Y.χ Y.D hY.fam).1 Y.a t hY.a_pos (hY.a_pos.trans_le ht.1)
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h1
    have h2 : √(2 * (d : ℝ)) * (t - Y.a) ≤ √(2 * d) * (Y.b - Y.a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
    linarith [abs_sub_abs_le_abs_sub (Y.χ t) (Y.χ Y.a)]
  -- the scales
  set r₀ : ℝ := 1 / (5 * √d) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀1 : r₀ ≤ 1 := by rw [hr₀, div_le_one (by positivity)]; linarith
  set Lg : ℝ := max (Real.log 33) (-Real.log r₀) with hLg
  have hLg0 : 0 ≤ Lg := (Real.log_nonneg (by norm_num)).trans (le_max_left _ _)
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hχ Y.a ⟨le_rfl, hY.a_le⟩)
  obtain ⟨M, hM, hMf⟩ := A2x.main_t K hd (pinA d) (L0 d) r₀ 33 hr₀0 (p / 2) (half_pos hp)
  obtain ⟨C, hC, hW⟩ := Wb_le K 33
  have hβ := hY.beta_pos
  have hM0 : 0 ≤ Y.b * M + (Y.b * M + (Λ * Lg + Y.b * Y.β * C)) := by positivity
  refine ⟨Real.exp (Y.b * M + (Y.b * M + (Λ * Lg + Y.b * Y.β * C))), r₀ / 16, Real.one_le_exp hM0, by positivity, fun t ht T hT c q hc hq hyp {Ω _ P} S k' i' he z hz z' hz' a' ha' => ?_⟩
  have hprob : IsProbabilityMeasure P := S.whiteNoise.isProbabilityMeasure
  have ht0 : 0 < t := hY.a_pos.trans_le ht.1
  have hD := hY.fam t ht0
  obtain ⟨hk1, hz1, hzz, hzz'⟩ := edge_pts he hz hz'
  have hc0 := norm_center_le hT 0
  have hc1 := norm_center_le hT 1
  -- the similarity
  set l : ℝ := ‖T.z 1 - T.z 0‖ with hl
  have hl1 : 1 / 4 ≤ l := by rw [hl, norm_sub_rev]; exact hT.sep
  have hl0 : 0 < l := by linarith
  have hl2 : l ≤ 5 * √d := (norm_sub_le _ _).trans (by linarith)
  set ρ : ℝ := ‖z - z'‖ / l with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hl0
  have hρ1 : ρ ≤ 33 := by rw [hρ, div_le_iff₀ hl0]; linarith
  have hρ2 : r₀ ≤ ρ := div_le_div₀ (by linarith) hzz hl0 hl2
  obtain ⟨O, hO⟩ : ∃ O : Space d ≃ₗᵢ[ℝ] Space d, O (ρ • (T.z 1 - T.z 0)) = z' - z := by
    refine exists_iso ?_
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, ← hl, hρ, div_mul_cancel₀ _ hl0.ne', norm_sub_rev]
  set w : Space d := z - ρ • O (T.z 0) with hw
  let τ : Space d → Space d := fun x => w + ρ • O x
  have hτ0 : τ (T.z 0) = z := by change w + ρ • O (T.z 0) = z; rw [hw]; abel
  have hτ1 : τ (T.z 1) = z' := by
    change w + ρ • O (T.z 1) = z'
    rw [map_smul, map_sub, smul_sub] at hO
    have h1 : ρ • O (T.z 1) = z' - z + ρ • O (T.z 0) := by rw [← hO]; abel
    rw [h1, hw]; abel
  have hτ : ∀ x y, ‖τ x - τ y‖ = ρ * ‖x - y‖ := fun x y => by
    change ‖w + ρ • O x - (w + ρ • O y)‖ = _
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, O.norm_map, Real.norm_of_nonneg hρ0.le]
  have hwL : ‖w‖ ≤ L0 d := by
    have h1 : ‖w‖ ≤ ‖z‖ + ρ * ‖T.z 0‖ := (norm_sub_le _ _).trans_eq (by rw [norm_smul, O.norm_map, Real.norm_of_nonneg hρ0.le])
    have h2 : ρ * ‖T.z 0‖ ≤ 33 * (5 / 2 * √d) := mul_le_mul hρ1 hc0 (norm_nonneg _) (by norm_num)
    rw [L0]; linarith
  have hV : V3c d ⊆ Metric.closedBall (0 : Space d) (L0 d) := Metric.closedBall_subset_closedBall (by rw [L0]; linarith)
  have hτF : MapsTo τ (V3c d) (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) := fun x hx => by
    have h0 : sctr 0 (0 : Zd d) = 0 := HigherDimLFPP.DGZ.latPt_zero _
    rw [V3c, mem_closedBall_zero_iff] at hx
    rw [h0, mem_closedBall_zero_iff]
    have h1 : ‖τ x‖ ≤ ‖z‖ + ρ * ‖x - T.z 0‖ := by
      rw [← hτ, hτ0]; simpa using norm_add_le z (τ x - z)
    have h2 : ρ * ‖x - T.z 0‖ ≤ 33 * (6 * √d + 5 / 2 * √d) := mul_le_mul hρ1 ((norm_sub_le _ _).trans (add_le_add hx hc0)) (norm_nonneg _) (by norm_num)
    rw [L0]; linarith
  -- the puncture
  set a : ℝ := a' / ρ with ha
  have haa : a ∈ Ioc (0 : ℝ) (1 / 16) := ⟨div_pos ha'.1 hρ0, by
    rw [ha, div_le_iff₀ hρ0]; linarith [ha'.2]⟩
  have haρ : ρ * a = a' := by rw [ha]; field_simp
  set W := Wb K t Y.β 0 (T.z 0) (T.z 1) with hWdef
  let c₁ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Y.b * M)) * ENNReal.ofReal c
  let Q : Distr d → Prop := fun g => punD (Y.D t g).toExtMetric W (V3c d) (T.z 0) (T.z 1) a ≤ c₁
  -- the noise on a standard Borel space, in the standard frame
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  obtain ⟨f₀, -, hf₀, hp₀, hfM₀⟩ := hMf S₀ 0 1 one_pos (LinearIsometryEquiv.refl ℝ _) (by rw [norm_zero, L0]; positivity) hr₀1 (by norm_num)
  have hX₀ : ∀ ω, similarO one_pos (LinearIsometryEquiv.refl ℝ _) 0 (S₀.Hfine ω) = S₀.Hfine ω := fun ω => by
    rw [A2.similarO_refl, Can.similar_eq (NeZero.pos d)]
    have h2 := HigherDimLQGMetric.affineComp_inv_affineComp (r := 1) one_ne_zero (0 : Space d) (S₀.Hfine ω)
    rw [HigherDimLQGMetric.affineComp_affineComp] at h2
    simpa only [inv_one, mul_one, smul_zero, neg_zero, add_zero, one_ne_zero] using h2
  have step1 : Off P₀ (q + p / 2) fun ω => Q (A2.pinO (pinA d) one_pos (LinearIsometryEquiv.refl ℝ _) 0 (S₀.h ω)) := by
    refine ((hyp S₀).and hfM₀ hq (half_pos hp).le).of_ae ?_
    have hadm := ST.isAdmissible_X S₀
    filter_upwards [hD.weyl P₀ _ hadm, A7.ae_reg hD P₀ _ hadm] with ω h1 h2 ⟨h3, h4⟩
    have h5 := punD_weyl (D' := Y.D t (A2.pinO (pinA d) one_pos (LinearIsometryEquiv.refl ℝ _) 0 (S₀.h ω))) h2 (f := f₀ ω) (M := M) ht0.le ht.2 (fun x y => by rw [← hf₀, hX₀]; exact h1 (f₀ ω) x y)
      (fun x hx => h4 x (hV hx)) W (T.z 0) (T.z 1) a
    exact h5.trans (mul_le_mul' le_rfl (h3 a haa))
  -- the same law
  obtain ⟨f, -, hf, hpf, hfM⟩ := hMf S w ρ hρ0 O hwL hρ2 hρ1
  have hlaw : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (r : ℝ) (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d),
      Measurable (fun ω => A2.pinO (pinA d) hr O z (S.h ω)) ∧ P.map (fun ω => A2.pinO (pinA d) hr O z (S.h ω)) = Nrm.law (pinA d) := fun S z r hr O => by
    have h1 := A2.isPinnedField_pinO (by omega) (pinA d) (A2.isSpherePinnedField_h hd S).field hr O z
    exact ⟨h1.1.field.measurable, h1.2⟩
  have : StandardBorelSpace (Distr d) := HigherDimLQGMetric.standardBorelSpace_distOn (U := ⊤)
  have hdiag : MeasurableSet (diagonal (Distr d)) := measurableSet_diagonal
  have step2 : Off P (q + p / 2) fun ω => Q (A2.pinO (pinA d) hρ0 O w (S.h ω)) :=
    off_transfer (Q := Q) hdiag (hlaw S₀ 0 1 one_pos _).1 (hlaw S w ρ hρ0 O).1 ((hlaw S w ρ hρ0 O).2.trans (hlaw S₀ 0 1 one_pos _).2.symm) step1
  -- back to `X`
  refine ((step2.and hfM (by positivity) (half_pos hp).le).le (by linarith)).of_ae ?_
  have hadm := ST.isAdmissible_of_field (A2.isPinnedField_pinO (by omega) (pinA d) (A2.isSpherePinnedField_h hd S).field hρ0 O w).1.field
  filter_upwards [hD.weyl P _ hadm, A7.ae_reg hD P _ hadm, hD.similarity P _ (ST.isAdmissible_X S) w ρ hρ0 O] with ω h1 h2 h3 ⟨h4, h5⟩
  have h6 := punD_weyl (D' := Y.D t (similarO hρ0 O w (S.Hfine ω))) h2 (f := -f ω) (M := M) ht0.le ht.2 (fun x y => by
      rw [← h1, ← hf, A3.addF_neg]) (fun x hx => by rw [ContinuousMap.neg_apply, abs_neg]; exact h5 x (hV hx)) W (T.z 0) (T.z 1) a
  have hτβ : 0 ≤ t * Y.β := by positivity
  have h7 := punD_map (D := (Y.D t (similarO hρ0 O w (S.Hfine ω))).toExtMetric) (D' := (Y.D t (S.Hfine ω)).toExtMetric) (w := W) (w' := Wb K t Y.β k' z z') (F := V3c d)
    (F' := Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) (T := τ) (z := T.z 0) (z' := T.z 1) (ρ := ρ) (a := a) (κ := Real.exp (t * Y.β * C)) (c := Real.toNNReal (ρ ^ Y.χ t))
    (Real.exp_pos _) (Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hρ0 _)) hτ hρ0 hτF (fun P u v hP _ => dom_sim h3 hP) (fun x _ hx0 hx1 => by
      have e0 : x ≠ T.z 0 := by rintro rfl; exact hx0 (Metric.mem_ball_self (half_pos haa.1))
      have e1 : x ≠ T.z 1 := by rintro rfl; exact hx1 (Metric.mem_ball_self (half_pos haa.1))
      have h8 := hW t Y.β hτβ k' hk1 τ ρ hρ0 hρ1 hτ (T.z 0) (T.z 1) x e0 e1
      rwa [hτ0, hτ1] at h8)
  rw [hτ0, hτ1, haρ] at h7
  refine h7.trans ((mul_le_mul' le_rfl (h6.trans (mul_le_mul' le_rfl h4))).trans ?_)
  -- the constants
  have hρχ : ρ ^ Y.χ t ≤ Real.exp (Λ * Lg) := by
    rw [Real.rpow_def_of_pos hρ0]
    refine Real.exp_le_exp.2 ?_
    have h8 : |Real.log ρ| ≤ Lg := abs_le.2 ⟨by linarith [Real.log_le_log hr₀0 hρ2, le_max_right (Real.log 33) (-Real.log r₀)], (Real.log_le_log hρ0 hρ1).trans (le_max_left _ _)⟩
    calc Real.log ρ * Y.χ t ≤ |Real.log ρ * Y.χ t| := le_abs_self _
      _ = |Y.χ t| * |Real.log ρ| := by rw [abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul (hχ t ht) h8 (abs_nonneg _) hΛ0
  have hexp : Real.exp (t * Y.β * C) ≤ Real.exp (Y.b * Y.β * C) := Real.exp_le_exp.2 (by gcongr; exact ht.2)
  change ENNReal.ofReal (ρ ^ Y.χ t) * ENNReal.ofReal (Real.exp (t * Y.β * C)) * (ENNReal.ofReal (Real.exp (Y.b * M)) * (ENNReal.ofReal (Real.exp (Y.b * M)) * ENNReal.ofReal c)) ≤ _
  have hr0 := Real.rpow_nonneg hρ0.le (Y.χ t)
  rw [← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_add]
  calc _ ≤ Real.exp (Λ * Lg) * Real.exp (Y.b * Y.β * C) * (Real.exp (Y.b * M) * (Real.exp (Y.b * M) * c)) := by gcongr
    _ = _ := by ring

/-- **`StC11`, Proposition 3.1**, from the statements of `StC9`, `StC8` (its parts `StC1`, `StC8m`) and `StB2`, `StB6`, `StB7` of Section 2 -/
theorem main (hC1 : StC1 d) (hC8m : StC8m d) (hC9 : StC9 d) (hB2 : ∀ K : NoiseKernel d, StB2 d K) (hB6 : ∀ K : NoiseKernel d, StB6 d K) (hB7 : ∀ K : NoiseKernel d, StB7 d K) : StC11 d :=
  SkelC.c11_all hC1 hC8m hC9 (C10.stC10 d) (main_t hB7) (main_q d) hB2 hB6 hB7

/-- **`StC11`, halving**, from `StC8` and `StC9` -/
theorem main_h (hC8 : StC8 d) (hC9 : StC9 d) (hB7 : ∀ K : NoiseKernel d, StB7 d K) : StC11h d := SkelC.c11h_of hC8 hC9 (C10.stC10 d) (main_t hB7) (main_q d)

end ChargeContinuity.C11
