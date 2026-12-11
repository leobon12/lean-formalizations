import ParameterizedWalk.Revised.S6Joint
import ParameterizedWalk.Revised.S6ExitBound
import ParameterizedWalk.Joint.WindowChoice

/-!
# §6.1.1 of the revised paper: `µ = λ_d` (Proposition 6.9, Lemma 6.10, Corollary 6.11; packet PW2-S6)

Revised paper of 7 Dec 2026, §6.1.1 (PDF pp. 41–42): "Throughout this subsection we assume `µ = λ_d`". The old project
proved these results with the rate `2d e^{-r²/(64 d ε)}` of the elementary Lemma 6.8 (`eventually_measure_hitT_far_le`) and
with strict thresholds (`StepExceeds`, `WindowExceeds`: `> δ^{1/4}`). The revised text prints the constant `256` (independent
of `d`) and the thresholds `≥ δ^{1/4}`. Here:

* `eventually_measure_hitT_far_le_cap`: Proposition 6.9 with the rate `|N| e^{-r²/(256 ε)}`, from the Lemma 6.8 of every
  dimension (`integral_exp_neg_mul_pathExitTime_le_capCover_of_ball_subset`), `λ = r²/(256 ε²)` as in the paper;
* `farTime`: the printed `T^n_r = inf{t ≥ 0 : X^n_t ∉ B_r(X^n_0) ∪ {∞}}`;
* `stepOsc`, `StepEventPrinted`: the printed `A^n_{k,δ}` of (6.20) (supremum `≥ δ^{1/4}`, `T^n ≥ δk`);
  `forall_exists_eventually_measure_stepExceeds_half_le`: the old Lemma 6.10 rerun with threshold `δ^{1/4}/2`;
* `windowOsc`: the printed supremum of (6.25); `exists_windowSequence_printed`: Corollary 6.11 with `≥ δ_n^{1/4}` (the
  diagonal argument `exists_windowSequence_of_steps` applied to the positions `2·pos`, i.e. to the threshold `δ^{1/4}/2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace ParameterizedWalk.Revised.S6

open BouRabeeGwynne ParameterizedWalk ReflectedWalk

variable {d : ℕ}

/-! ## Proposition 6.9 with the printed rate -/

section Prop69

variable {D U₀ : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- **The arithmetic of the proof of Proposition 6.9**: for `λ = r²/(256 ε²)`,
`e^{λε} · N e^{-(r/4)√λ/2} = N e^{-r²/(256 ε)}`. -/
theorem exp_mul_capCover_exp_eq (N : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Real.exp ((r / (16 * ε)) ^ 2 * ε) * (N * Real.exp (-(r / 4 * Real.sqrt ((r / (16 * ε)) ^ 2) / 2))) =
      N * Real.exp (-(r ^ 2 / (256 * ε))) := by
  rw [Real.sqrt_sq (by positivity), mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Paper Prop 6.9 with the printed rate** (`µ = λ_d`). Let `K ⊆ U₀` be compact, `r, ε > 0`, with `\overline{B_r(x)} ⊆ U₀`
for `x ∈ K`. Then for every `θ > |N| e^{-r²/(256 ε)}` (`N = capCover d`), eventually `P_v[T^n_r ≤ ε] ≤ θ` for every vertex
`v` with position in `K`, where `T^n_r` is the first time the walk is at distance `≥ r` from its start. The proof of
`eventually_measure_hitT_far_le` with Lemma 6.8 of every dimension and `λ = r²/(256 ε²)`. -/
theorem eventually_measure_hitT_far_le_cap (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ (volume.restrict D) α)
    (hC1 : FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) α)
    (hC2 : ExitLaplaceStability D (lebesguePCAF D)) (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ (volume.restrict D) (𝓧 n))
    {K : Set (Euc d)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) (hKr : ∀ x ∈ K, closedBall x r ⊆ U₀) {ε : ℝ≥0}
    (hε : 0 < ε) (θ : ℝ) (hθ : (capCover d).card * Real.exp (-(r ^ 2 / (256 * ε))) < θ) :
    ∀ᶠ n in atTop, ∀ v : closedCellsMeeting (G n) U₀, (G n).pos v ∈ K →
      (𝓧 n).P v {ζ | hitT {y : closedCellsMeeting (G n) U₀ | r ≤ dist ((G n).pos y) ((G n).pos v)}
        ((𝓧 n).trajectory ζ) ≤ (ε : WithTop ℝ≥0)} ≤ ENNReal.ofReal θ := by
  have hεpos : (0 : ℝ) < ε := hε
  set N : ℝ := ((capCover d).card : ℝ) with hN
  -- the choice of `λ`
  set lam : ℝ := (r / (16 * ε)) ^ 2 with hlam_def
  have hlam : 0 ≤ lam := sq_nonneg _
  have hkey := exp_mul_capCover_exp_eq N hr hεpos
  rw [← hlam_def] at hkey
  set κ : ℝ := (θ - N * Real.exp (-(r ^ 2 / (256 * ε)))) / Real.exp (lam * ε) with hκ_def
  have hκ : 0 < κ := div_pos (by linarith) (Real.exp_pos _)
  -- a finite cover of `K` by balls of radius `r/4`
  obtain ⟨t, htK, htfin, hcover⟩ := hK.finite_cover_balls (e := r / 4) (by positivity)
  have hBi : ∀ x ∈ t, closure (ball x (r / 2)) ⊆ U₀ := fun x hx => by
    rw [closure_ball x (by positivity : r / 2 ≠ 0)]
    exact (closedBall_subset_closedBall (by linarith)).trans (hKr x (htK hx))
  -- (6.12) for every ball of the cover
  have hlaplace : ∀ x ∈ t, ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x (r / 2)),
      |∫ ζ, laplaceTop (lam.toNNReal : ℝ) (hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ))
          ∂(𝓧 n).P v - ballExitLaplace (lebesguePCAF D) (ball x (r / 2)) (fun _ => 1) (lam.toNNReal : ℝ)
            ((G n).pos v)| ≤ κ := fun x hx =>
    eventually_abs_integral_laplaceTop_sub_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D
      (volume_restrict_compl D hDo.measurableSet) (decayCondition_volume_restrict D) (isRevuzPCAF_lebesguePCAF hDo) hL
      hC1 hC2 (by positivity) (hBi x hx) 𝓧 h𝓧 lam.toNNReal κ hκ
  have hall := (htfin.eventually_all).2 hlaplace
  have hconn := hG.connected_refGraph hd hU₀o hU₀c (subset_closure.trans hU₀D)
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  have hbd : ∀ x ∈ t, ∀ᶠ n in atTop, (ballBoundary (G n) U₀ (ball x (r / 2))).Nonempty := fun x hx =>
    hG.eventually_ballBoundary_nonempty hd hDo (by positivity) ((hBi x hx).trans hU₀D')
      (subset_closure.trans (hBi x hx))
  have hbdall := (htfin.eventually_all).2 hbd
  filter_upwards [hall, hbdall, h𝓧, hG.eventually_mesh_lt (ε := r / 4) (by positivity)] with n hn hbdn hX hmesh v hvK
  obtain ⟨x, hxt, hvx⟩ : ∃ x ∈ t, (G n).pos v ∈ ball x (r / 4) := by
    have := hcover hvK
    simp only [mem_iUnion] at this
    obtain ⟨x, hx, hv⟩ := this
    exact ⟨x, hx, hv⟩
  have hBU : ball x (r / 2) ⊆ U₀ := subset_closure.trans (hBi x hxt)
  have hvB : v ∈ ballCells (G n) U₀ (ball x (r / 2)) :=
    ⟨(G n).pos v, interior_subset ((G n).pos_mem_interior v), ball_subset_ball (by linarith) hvx⟩
  have hs := summable_cellMass_refGraph (decayCondition_volume_restrict D) (volume_restrict_compl D hDo.measurableSet)
    (by omega) hDb (G n) U₀
  have hmass : ∀ w : closedCellsMeeting (G n) U₀, 0 < cellMass (G n) (volume.restrict D) w := hX.cellMass_pos
  have := hX.nontrivial v
  -- `T_i ≤ T_r` a.s., by (W4)
  have hW4 := hX.ae_mem_ballCells_of_lt_hitT (hconn n) hmass hs hBU hvB
  have hle : ∀ᵐ ζ ∂(𝓧 n).P v, hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ) ≤
      hitT {y : closedCellsMeeting (G n) U₀ | r ≤ dist ((G n).pos y) ((G n).pos v)} ((𝓧 n).trajectory ζ) := by
    filter_upwards [hW4] with ζ hζ
    refine le_hitT_of_forall fun s y hy hsy => ?_
    by_contra hlt
    rw [not_le] at hlt
    rcases hζ s hlt with hnone | ⟨y', hy'B, hsy'⟩
    · rw [hnone] at hsy
      exact absurd hsy (by simp)
    · rw [hsy] at hsy'
      have hyy : y = y' := Option.some.inj hsy'
      subst hyy
      obtain ⟨p, hpcell, hpB⟩ := hy'B
      have hd1 : dist ((G n).pos y) p ≤ (G n).mesh.toReal :=
        (G n).toTilingData.dist_le_mesh (interior_subset ((G n).pos_mem_interior y)) hpcell hmesh.1
      have hd2 : dist p x < r / 2 := hpB
      have hd3 : dist ((G n).pos v) x < r / 4 := hvx
      have hfar : r ≤ dist ((G n).pos y) ((G n).pos v) := hy
      have h₁ := dist_triangle ((G n).pos y) p x
      have h₂ := dist_triangle_right ((G n).pos y) ((G n).pos v) x
      linarith [hmesh.2]
  -- Chernoff, with the measurability of `e^{-λ T_i}`
  obtain ⟨hmin, hrw⟩ := hX
  have hmeas := aestronglyMeasurable_laplaceTop_hitT hrw v (hbdn x hxt) (lam.toNNReal : ℝ)
  have hcher := measure_le_le_exp_mul_integral_laplaceTop (P := (𝓧 n).P v)
    (T := fun ζ => hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ)) (lam.toNNReal).coe_nonneg
    hmeas ε
  -- the Brownian bound (Lemma 6.8 of every dimension)
  have hbm : ballExitLaplace (lebesguePCAF D) (ball x (r / 2)) (fun _ => 1) (lam.toNNReal : ℝ) ((G n).pos v) ≤
      N * Real.exp (-(r / 4 * Real.sqrt lam / 2)) := by
    rw [ballExitLaplace_lebesguePCAF hDo isOpen_ball (hBU.trans hU₀D'), Real.coe_toNNReal _ hlam]
    refine integral_exp_neg_mul_pathExitTime_le_capCover_of_ball_subset (by omega) _ (by positivity) hlam isOpen_ball
      isBounded_ball (ball_subset_ball' ?_)
    have : dist ((G n).pos v) x < r / 4 := hvx
    linarith
  have hclose := hn x hxt v hvB
  have hint : ∫ ζ, laplaceTop (lam.toNNReal : ℝ) (hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ))
      ∂(𝓧 n).P v ≤ N * Real.exp (-(r / 4 * Real.sqrt lam / 2)) + κ := by
    linarith [(abs_le.1 hclose).2]
  have hlam' : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ hlam
  have hfinal : Real.exp (lam.toNNReal * ε) * ∫ ζ, laplaceTop (lam.toNNReal : ℝ)
      (hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ)) ∂(𝓧 n).P v ≤ θ := by
    rw [hlam'] at hint ⊢
    calc Real.exp (lam * ε) * ∫ ζ, laplaceTop lam
          (hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ)) ∂(𝓧 n).P v
        ≤ Real.exp (lam * ε) * (N * Real.exp (-(r / 4 * Real.sqrt lam / 2)) + κ) :=
          mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
      _ = Real.exp (lam * ε) * (N * Real.exp (-(r / 4 * Real.sqrt lam / 2))) + Real.exp (lam * ε) * κ := by ring
      _ = θ := by
          rw [hkey, hκ_def, mul_div_cancel₀ _ (Real.exp_pos _).ne']
          ring
  calc (𝓧 n).P v {ζ | hitT {y : closedCellsMeeting (G n) U₀ | r ≤ dist ((G n).pos y) ((G n).pos v)}
        ((𝓧 n).trajectory ζ) ≤ (ε : WithTop ℝ≥0)}
      ≤ (𝓧 n).P v {ζ | hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ) ≤ (ε : WithTop ℝ≥0)} := by
        refine measure_mono_ae ?_
        filter_upwards [hle] with ζ hζ hT
        exact hζ.trans hT
    _ ≤ _ := hcher
    _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal hfinal

end Prop69

/-! ## Lemma 6.10 with the threshold `δ^{1/4}/2` -/

section Lemma610

variable {D U₀ : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- **Paper Lemma 6.10, (6.21), with the threshold `δ^{1/4}/2`** (`µ = λ`): the proof of
`forall_exists_eventually_measure_stepExceeds_le` with `r = δ^{1/4}/2`; the per-step bound of Proposition 6.9 becomes
`2d e^{-1/(256 d √δ)}`, which is at most the term of `windowBound (4d)`. -/
theorem forall_exists_eventually_measure_stepExceeds_half_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d)
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀)
    (hU₀b : Bornology.IsBounded U₀) (hU₀D : closure U₀ ⊆ D) {α : ℝ≥0}
    (hL : LInftyOnBalls G hG.locallyFinite U₀ (volume.restrict D) α)
    (hC1 : FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) α)
    (hC2 : ExitLaplaceStability D (lebesguePCAF D)) (hC3 : ExitClockBounded D (lebesguePCAF D))
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ (volume.restrict D) (𝓧 n))
    {x₀ : Euc d} {R : ℝ} (hR : 0 < R) (hB : closure (ball x₀ R) ⊆ U₀) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ → ∀ᶠ n in atTop,
      ∀ v ∈ ballCells (G n) U₀ (ball x₀ R), (𝓧 n).P v {ζ | ∃ k, StepExceeds
        (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball x₀ R)) δ
          ((δ : ℝ) ^ (1 / 4 : ℝ) / 2) k ((𝓧 n).trajectory ζ)} ≤ η := by
  intro η hη
  by_cases hηtop : η = ⊤
  · exact ⟨1, one_pos, fun δ _ _ => Eventually.of_forall fun n v _ => hηtop ▸ le_top⟩
  set η' : ℝ := η.toReal with hη'
  have hη'pos : 0 < η' := ENNReal.toReal_pos hη.ne' hηtop
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc := one_sub_exp_neg_one_pos
  have hBU : ball x₀ R ⊆ U₀ := subset_closure.trans hB
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  -- room around the ball
  obtain ⟨ρ, hρ, hsubρ⟩ : ∃ ρ, 0 < ρ ∧ closedBall x₀ (R + 2 * ρ) ⊆ U₀ := by
    have hB' := hB
    rw [closure_ball x₀ hR.ne'] at hB'
    obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall x₀ R).exists_cthickening_subset_open hU₀o hB'
    refine ⟨δ / 2, by positivity, ?_⟩
    rw [show R + 2 * (δ / 2) = δ + R by ring, ← cthickening_closedBall hδ.le hR.le]
    exact hδsub
  -- (6.12′) for `μ = λ`
  obtain ⟨C, hC0, hCtail⟩ := exists_eventually_measure_hitT_ge_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D
    (volume_restrict_compl D hDo.measurableSet) (decayCondition_volume_restrict D) (isRevuzPCAF_lebesguePCAF hDo) hL hC1
    hC2 hC3 hR hB 𝓧 h𝓧
  set K' : ℝ := C / (1 - Real.exp (-1)) with hK'
  have hK'0 : 0 ≤ K' := div_nonneg hC0 hc.le
  have hd4 : (0 : ℝ) < 4 * d := by positivity
  obtain ⟨δ₁, hδ₁, hwin⟩ := exists_forall_windowBound_le hd4 hK'0 (θ := η' / 2) (by positivity)
  refine ⟨(min δ₁ (ρ ^ 4)).toNNReal, Real.toNNReal_pos.2 (lt_min hδ₁ (by positivity)), fun δ hδ hδle => ?_⟩
  have hδr : (0 : ℝ) < δ := hδ
  have hδmin : (δ : ℝ) ≤ min δ₁ (ρ ^ 4) := by
    have := NNReal.coe_le_coe.2 hδle
    rwa [Real.coe_toNNReal _ (le_min hδ₁.le (by positivity))] at this
  have hδ₁' : (δ : ℝ) ≤ δ₁ := hδmin.trans (min_le_left _ _)
  have hδρ : (δ : ℝ) ≤ ρ ^ 4 := hδmin.trans (min_le_right _ _)
  set q : ℝ := (δ : ℝ) ^ (1 / 4 : ℝ) with hq
  set r : ℝ := q / 2 with hr
  have hqpos : 0 < q := Real.rpow_pos_of_pos hδr _
  have hrpos : 0 < r := by positivity
  have hqρ : q ≤ ρ := by
    calc q ≤ (ρ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hδr.le hδρ (by norm_num)
      _ = ρ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
        norm_num
  have hrρ : r ≤ ρ := by linarith
  set J : ℕ := windowSteps δ with hJ
  have hJge : ((δ : ℝ) ^ 2)⁻¹ ≤ (J : ℝ) := Nat.le_ceil _
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJge
  set a : ℝ := 2 * d * Real.exp (-(r ^ 2 / (64 * d * δ))) with ha
  have ha' : a = 2 * d * Real.exp (-(1 / (64 * (4 * d) * Real.sqrt δ))) := by
    rw [ha, hr, div_pow, div_div, show (2 : ℝ) ^ 2 * (64 * d * δ) = 64 * (4 * d) * δ by ring,
      rpow_quarter_sq_div hδr (by positivity : (0 : ℝ) < 64 * (4 * d))]
  have ha0 : 0 ≤ a := by positivity
  have haW : a ≤ 2 * (4 * d) * Real.exp (-(1 / (64 * (4 * d) * Real.sqrt δ))) := by
    rw [ha']
    gcongr
    linarith
  -- Prop 6.9 on `K = \overline{B_{R+ρ}(x₀)}`
  have hKr : ∀ x ∈ closedBall x₀ (R + ρ), closedBall x r ⊆ U₀ := fun x hx => by
    refine (closedBall_subset_closedBall' ?_).trans hsubρ
    have := mem_closedBall.1 hx
    linarith
  set θ₁ : ℝ := a + η' / (4 * (J + 1)) with hθ₁
  have hθ₁0 : 0 ≤ θ₁ := by positivity
  have h69 := eventually_measure_hitT_far_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hL hC1 hC2 𝓧 h𝓧
    (isCompact_closedBall x₀ (R + ρ)) hrpos hKr hδ θ₁ (by
      have : 0 < η' / (4 * (J + 1)) := by positivity
      linarith)
  -- (6.12′) at `t = J δ`
  set t : ℝ≥0 := (J : ℝ≥0) * δ with ht
  have htpos : 0 < t := mul_pos (by exact_mod_cast hJpos) hδ
  have htr : (t : ℝ) = J * δ := by rw [ht, NNReal.coe_mul, NNReal.coe_natCast]
  set θ₂ : ℝ := C / t / (1 - Real.exp (-1)) + η' / 4 with hθ₂
  have hθ₂0 : 0 ≤ θ₂ := by
    have : 0 ≤ C / t / (1 - Real.exp (-1)) := div_nonneg (div_nonneg hC0 (NNReal.coe_nonneg t)) hc.le
    positivity
  have h612 := hCtail t htpos θ₂ (by linarith [show 0 < η' / 4 by positivity])
  filter_upwards [h69, h612, h𝓧, hG.eventually_mesh_lt (ε := ρ / 2) (by positivity)] with n hn69 hn612 hX hmesh v hv
  have hconn := hG.connected_refGraph hd hU₀o hU₀c hU₀D' n
  have hs := summable_cellMass_refGraph (decayCondition_volume_restrict D) (volume_restrict_compl D hDo.measurableSet)
    (by omega) hDb (G n) U₀
  have hmass := hX.cellMass_pos
  have := hX.nontrivial v
  have hgrid := hX.ae_grid_mem_ballCells_of_lt_hitT hconn hmass hs hBU hv δ
  obtain ⟨hmin, hrw⟩ := hX
  -- each grid step, by the Markov property at `kδ` and Prop 6.9
  have hstep : ∀ k, (𝓧 n).P v {ζ | StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
      (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)} ≤ ENNReal.ofReal θ₁ := by
    intro k
    refine measure_stepExceeds_le hrw _ _ δ r k v (Q := ballCells (G n) U₀ (ball x₀ R)) ?_ ?_
    · filter_upwards [hgrid] with ζ hζ hstepk
      exact hζ k hstepk.1
    · intro x hx
      refine hn69 x ?_
      have h₁ := mem_closedBall_of_exists_dist_le (exists_dist_le_of_mem_ballCells hmesh.1 hx)
      exact closedBall_subset_closedBall (by linarith [hmesh.2]) h₁
  -- the union bound
  have hcover : {ζ | ∃ k, StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
      (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)} ⊆
      (⋃ k ∈ Finset.range J, {ζ | StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)}) ∪
      {ζ | (t : WithTop ℝ≥0) ≤ hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)} := by
    rintro ζ ⟨k, hk⟩
    by_cases hkJ : k < J
    · exact Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hkJ)) hk)
    · refine Or.inr ?_
      have hle : (t : WithTop ℝ≥0) ≤ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) := by
        refine WithTop.coe_le_coe.2 ?_
        rw [ht]
        gcongr
        exact_mod_cast not_lt.1 hkJ
      exact hle.trans hk.1.le
  have harith : (J : ℝ) * θ₁ + θ₂ ≤ η' := by
    have hW := hwin δ hδr hδ₁'
    rw [windowBound, ← hJ] at hW
    have h₁ : C / t / (1 - Real.exp (-1)) = K' / (δ * J) := by
      rw [htr, hK']
      field_simp
    have h₂ : (J : ℝ) * (η' / (4 * (J + 1))) ≤ η' / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h₃ : ((J : ℝ) + 1) * a ≤ ((J : ℝ) + 1) * (2 * (4 * d) * Real.exp (-(1 / (64 * (4 * d) * Real.sqrt δ)))) :=
      mul_le_mul_of_nonneg_left haW (by positivity)
    calc (J : ℝ) * θ₁ + θ₂ = J * a + J * (η' / (4 * (J + 1))) + (K' / (δ * J) + η' / 4) := by
          rw [hθ₁, hθ₂, h₁]
          ring
      _ ≤ (J + 1) * a + η' / 4 + (K' / (δ * J) + η' / 4) := by
          have : (J : ℝ) * a ≤ (J + 1) * a := by nlinarith
          linarith
      _ ≤ η' := by linarith
  calc (𝓧 n).P v {ζ | ∃ k, StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)}
      ≤ (𝓧 n).P v (⋃ k ∈ Finset.range J, {ζ | StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
          (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)}) +
        (𝓧 n).P v {ζ | (t : WithTop ℝ≥0) ≤ hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)} :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ (∑ k ∈ Finset.range J, ENNReal.ofReal θ₁) + ENNReal.ofReal θ₂ := by
        refine add_le_add ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => hstep k)) ?_
        exact hn612 v hv
    _ = ENNReal.ofReal ((J : ℝ) * θ₁ + θ₂) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_add (by positivity) hθ₂0,
          ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal η' := ENNReal.ofReal_le_ofReal harith
    _ = η := ENNReal.ofReal_toReal hηtop

end Lemma610

/-! ## The printed events -/

section Printed

variable {V : Type*}

/-- The printed `T_r = inf{t ≥ 0 : X_t ∉ B_r(X_0) ∪ {∞}}` of a trajectory: the hitting time of the vertices at distance
`≥ r` from `X_0` (`∞` on the null event `X_0 = ∞`). -/
noncomputable def farTime (pos : V → Euc d) (r : ℝ) (γ : Trajectory V) : WithTop ℝ≥0 :=
  match γ 0 with
  | some x => hitT {y | r ≤ dist (pos y) (pos x)} γ
  | none => ⊤

/-- The printed `sup_{δk ≤ t ≤ δ(k+1), X_t ≠ ∞} |X_t - X_{δk}|` of (6.20), in `[0, ∞]` (`0` on the null event
`X_{δk} = ∞`). -/
noncomputable def stepOsc (pos : V → Euc d) (δ : ℝ≥0) (k : ℕ) (γ : Trajectory V) : ℝ≥0∞ :=
  ⨆ (y₀ : V) (_ : γ ((k : ℝ≥0) * δ) = some y₀) (t : ℝ≥0) (_ : (k : ℝ≥0) * δ ≤ t ∧ t ≤ ((k + 1 : ℕ) : ℝ≥0) * δ)
    (y : V) (_ : γ t = some y), edist (pos y) (pos y₀)

/-- **The printed event `A^n_{k,δ}` of (6.20)**: `{sup_{δk ≤ t ≤ δ(k+1), X_t ≠ ∞} |X_t - X_{δk}| ≥ δ^{1/4}} ∩ {T ≥ δk}`,
`T` the hitting time of `A`. -/
def StepEventPrinted (pos : V → Euc d) (A : Set V) (δ : ℝ≥0) (k : ℕ) (γ : Trajectory V) : Prop :=
  ENNReal.ofReal ((δ : ℝ) ^ (1 / 4 : ℝ)) ≤ stepOsc pos δ k γ ∧
    (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) ≤ hitT A γ

/-- The printed `sup_{S - δ ≤ t ≤ S, X_t ≠ ∞} |X_t - X_{S - δ}|` of (6.25), `S = δ⌈T/δ⌉`, in `[0, ∞]` (`0` on the null
events `S = ∞`, `X_{S-δ} = ∞`). -/
noncomputable def windowOsc (pos : V → Euc d) (A : Set V) (δ : ℝ≥0) (γ : Trajectory V) : ℝ≥0∞ :=
  ⨆ (S : ℝ≥0) (_ : samplingTime A δ γ = S) (y₀ : V) (_ : γ (S - δ) = some y₀) (t : ℝ≥0) (_ : S - δ ≤ t ∧ t ≤ S)
    (y : V) (_ : γ t = some y), edist (pos y) (pos y₀)

lemma half_lt_of_ofReal_le {a : ℝ} (ha : 0 < a) {x : ℝ≥0∞} (h : ENNReal.ofReal a ≤ x) : ENNReal.ofReal (a / 2) < x :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha).2 (by linarith)) h

/-- **The printed `A^n_{k,δ}` is (up to `T = kδ`) the strict event with threshold `δ^{1/4}/2`**. -/
theorem stepExceeds_half_of_stepEventPrinted {pos : V → Euc d} {A : Set V} {δ : ℝ≥0} (hδ : 0 < δ) {k : ℕ}
    {γ : Trajectory V} (h : StepEventPrinted pos A δ k γ)
    (hne : hitT A γ ≠ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0)) :
    StepExceeds pos A δ ((δ : ℝ) ^ (1 / 4 : ℝ) / 2) k γ := by
  obtain ⟨hosc, hT⟩ := h
  have hlt := half_lt_of_ofReal_le (Real.rpow_pos_of_pos (show (0 : ℝ) < δ from hδ) _) hosc
  simp only [stepOsc, lt_iSup_iff] at hlt
  obtain ⟨y₀, hy₀, t, ht, y, hy, hlt⟩ := hlt
  refine ⟨lt_of_le_of_ne hT (Ne.symm hne), t, ht, y, y₀, hy, hy₀, ?_⟩
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hlt

/-- **The printed window event of (6.25)** implies the strict window event with threshold `δ^{1/4}/2`. -/
theorem windowExceeds_half_of_le_windowOsc {pos : V → Euc d} {A : Set V} {δ : ℝ≥0} (hδ : 0 < δ) {γ : Trajectory V}
    (h : ENNReal.ofReal ((δ : ℝ) ^ (1 / 4 : ℝ)) ≤ windowOsc pos A δ γ) :
    WindowExceeds pos A δ ((δ : ℝ) ^ (1 / 4 : ℝ) / 2) γ := by
  have hlt := half_lt_of_ofReal_le (Real.rpow_pos_of_pos (show (0 : ℝ) < δ from hδ) _) h
  simp only [windowOsc, lt_iSup_iff] at hlt
  obtain ⟨S, hS, y₀, hy₀, t, ht, y, hy, hlt⟩ := hlt
  refine ⟨S, hS, t, ht, y, y₀, hy, hy₀, ?_⟩
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hlt

/-- The strict window event `{Win > r}` is contained in the printed event `{windowOsc ≥ r}`. -/
theorem le_windowOsc_of_windowExceeds {pos : V → Euc d} {A : Set V} {δ : ℝ≥0} {r : ℝ} {γ : Trajectory V}
    (h : WindowExceeds pos A δ r γ) : ENNReal.ofReal r ≤ windowOsc pos A δ γ := by
  obtain ⟨S, hS, t, ht, y, y₀, hy, hy₀, hlt⟩ := h
  refine le_trans ?_ (le_iSup₂_of_le S hS (le_iSup₂_of_le y₀ hy₀ (le_iSup₂_of_le t ht (le_iSup₂_of_le y hy le_rfl))))
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hlt.le

/-- Doubling the positions halves the threshold. -/
lemma stepExceeds_two_smul_iff {pos : V → Euc d} {A : Set V} {δ : ℝ≥0} {r : ℝ} {k : ℕ} {γ : Trajectory V} :
    StepExceeds (fun v => (2 : ℝ) • pos v) A δ r k γ ↔ StepExceeds pos A δ (r / 2) k γ := by
  have hdist : ∀ a b : Euc d, dist ((2 : ℝ) • a) ((2 : ℝ) • b) = 2 * dist a b := fun a b => by
    rw [dist_smul₀, Real.norm_two]
  simp only [StepExceeds, hdist]
  constructor
  · rintro ⟨h1, t, ht, y, y₀, hy, hy₀, hlt⟩
    exact ⟨h1, t, ht, y, y₀, hy, hy₀, by linarith⟩
  · rintro ⟨h1, t, ht, y, y₀, hy, hy₀, hlt⟩
    exact ⟨h1, t, ht, y, y₀, hy, hy₀, by linarith⟩

lemma windowExceeds_two_smul_iff {pos : V → Euc d} {A : Set V} {δ : ℝ≥0} {r : ℝ} {γ : Trajectory V} :
    WindowExceeds (fun v => (2 : ℝ) • pos v) A δ r γ ↔ WindowExceeds pos A δ (r / 2) γ := by
  have hdist : ∀ a b : Euc d, dist ((2 : ℝ) • a) ((2 : ℝ) • b) = 2 * dist a b := fun a b => by
    rw [dist_smul₀, Real.norm_two]
  simp only [WindowExceeds, hdist]
  constructor
  · rintro ⟨S, hS, t, ht, y, y₀, hy, hy₀, hlt⟩
    exact ⟨S, hS, t, ht, y, y₀, hy, hy₀, by linarith⟩
  · rintro ⟨S, hS, t, ht, y, y₀, hy, hy₀, hlt⟩
    exact ⟨S, hS, t, ht, y, y₀, hy, hy₀, by linarith⟩

end Printed

/-! ## The printed Proposition 6.9, Lemma 6.10, Corollary 6.11 -/

section Main

variable {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- **(6.21)** for `B = B_R(x₀)`: `lim_{δ → 0} limsup_n sup_{v ∈ V_n[B]} P_v[⋃_k A^n_{k,δ}] = 0` (`δ → 0+`; the
probability of a possibly non-measurable event is its outer measure). -/
def Eq621 (G : ℕ → OrthogonalTiling d) (U : Set (Euc d)) (x₀ : Euc d) (R : ℝ)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)) : Prop :=
  Tendsto (fun δ : ℝ≥0 => limsup (fun n => ⨆ v ∈ ballCells (G n) U (ball x₀ R), (𝓧 n).P v {ζ | ∃ k : ℕ,
      StepEventPrinted (fun w : closedCellsMeeting (G n) U => (G n).pos w) (ballBoundary (G n) U (ball x₀ R)) δ k
        ((𝓧 n).trajectory ζ)}) atTop) (𝓝[>] 0) (𝓝 0)

/-- **(6.25)** for `B = B_R(x₀)` and the sequence `δ_n`:
`lim_n sup_{v ∈ V_n[B]} P_v[sup_{S^n - δ_n ≤ t ≤ S^n, X^n_t ≠ ∞} |X^n_t - X^n_{S^n - δ_n}| ≥ δ_n^{1/4}] = 0`. -/
def Eq625 (G : ℕ → OrthogonalTiling d) (U : Set (Euc d)) (x₀ : Euc d) (R : ℝ)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)) (δ : ℕ → ℝ≥0) : Prop :=
  Tendsto (fun n => ⨆ v ∈ ballCells (G n) U (ball x₀ R), (𝓧 n).P v {ζ |
      ENNReal.ofReal (((δ n : ℝ≥0) : ℝ) ^ (1 / 4 : ℝ)) ≤ windowOsc (fun w : closedCellsMeeting (G n) U => (G n).pos w)
        (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)}) atTop (𝓝 0)

/-- The inputs of §6.1.1 (`µ = λ_d`, `A_t = t ∧ τ_D`) from the setting. -/
theorem Setup.lebesgue (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D)
    (hcase : CaseHyp G D (volume.restrict D)) :
    ∃ α : ℝ≥0, LInftyOnBalls G hG.locallyFinite U (volume.restrict D) α ∧
      FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) α ∧ ExitLaplaceStability D (lebesguePCAF D) ∧
      ExitClockBounded D (lebesguePCAF D) := by
  obtain ⟨-, -, α, -, -, -, hL, hC1, hC2, hC3, -, -⟩ := hS.inputs (isAdmissible_volume_restrict hS.isOpen_D) hG hcase
    (isRevuzPCAF_lebesguePCAF hS.isOpen_D)
  exact ⟨α, hL, hC1, hC2, hC3⟩

/-- **Proposition 6.9 in the printed form** (`µ = λ_d`, ball `B_R(x₀)`): for `r, ε > 0` with `B_{R+r}(x₀) ⋐ U`,
`limsup_n sup_{v ∈ V_n[B_R(x₀)]} P_v[T^n_r < ε] ≤ |N| e^{-r²/(256 ε)}`, `N = capCover d` (a constant depending only on
`d`). -/
theorem limsup_farTime_le (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D)
    (hcase : CaseHyp G D (volume.restrict D)) (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hrU : closure (ball x₀ (R + r)) ⊆ U) :
    limsup (fun n => ⨆ v ∈ ballCells (G n) U (ball x₀ R), (𝓧 n).P v {ζ |
      farTime (fun w : closedCellsMeeting (G n) U => (G n).pos w) r ((𝓧 n).trajectory ζ) <
        ((ε.toNNReal : ℝ≥0) : WithTop ℝ≥0)}) atTop ≤
      ENNReal.ofReal ((capCover d).card * Real.exp (-(r ^ 2 / (256 * ε)))) := by
  obtain ⟨α, hL, hC1, hC2, -⟩ := hS.lebesgue hG hcase
  have hRr : 0 < R + r := by linarith [hS.radius_pos]
  have hcl : closedBall x₀ (R + r) ⊆ U := by
    rw [← closure_ball x₀ hRr.ne']
    exact hrU
  obtain ⟨η, hη, hηU⟩ := (isCompact_closedBall x₀ (R + r)).exists_cthickening_subset_open hS.isOpen_U hcl
  have hKr : ∀ x ∈ closedBall x₀ (R + η), closedBall x r ⊆ U := fun x hx => by
    refine (closedBall_subset_closedBall' ?_).trans
      ((cthickening_closedBall hη.le hRr.le (x := x₀)).symm.subset.trans hηU)
    have := mem_closedBall.1 hx
    linarith
  have hεε : ((ε.toNNReal : ℝ≥0) : ℝ) = ε := Real.coe_toNNReal _ hε.le
  set c : ℝ := (capCover d).card * Real.exp (-(r ^ 2 / (256 * ε))) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hc0 ε'.coe_nonneg]
  have hθ : (capCover d).card * Real.exp (-(r ^ 2 / (256 * ((ε.toNNReal : ℝ≥0) : ℝ)))) < c + ε' := by
    rw [hεε, ← hc]
    exact lt_add_of_pos_right _ hε'
  have h69 := eventually_measure_hitT_far_le_cap hG hS.two_le hS.isOpen_D hS.bounded_D hS.isOpen_U hS.isConnected_U
    hS.bounded_U hS.closure_U_subset hL hC1 hC2 𝓧 h𝓧 (isCompact_closedBall x₀ (R + η)) hr hKr
    (Real.toNNReal_pos.2 hε) (c + ε') hθ
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h69, h𝓧, hG.eventually_mesh_lt (ε := η / 2) (by positivity)] with n hn hX hmesh
  refine iSup₂_le fun v hv => ?_
  have hvK : (G n).pos v ∈ closedBall x₀ (R + η) := by
    have h₁ := mem_closedBall_of_exists_dist_le (exists_dist_le_of_mem_ballCells hmesh.1 hv)
    exact closedBall_subset_closedBall (by linarith [hmesh.2]) h₁
  refine le_trans (measure_mono_ae ?_) (hn v hvK)
  obtain ⟨hmin, hrw⟩ := hX
  filter_upwards [(hrw v).1] with ζ h0 hζ
  have hζ' : farTime (fun w : closedCellsMeeting (G n) U => (G n).pos w) r ((𝓧 n).trajectory ζ) <
      ((ε.toNNReal : ℝ≥0) : WithTop ℝ≥0) := hζ
  have h0' : (𝓧 n).trajectory ζ 0 = some v := h0
  simp only [farTime, h0'] at hζ'
  exact hζ'.le

/-- **Lemma 6.10 in the printed form** (`µ = λ_d`, ball `B_R(x₀)`): (6.21). -/
theorem eq621 (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D) (hcase : CaseHyp G D (volume.restrict D))
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) :
    Eq621 G U x₀ R 𝓧 := by
  obtain ⟨α, hL, hC1, hC2, hC3⟩ := hS.lebesgue hG hcase
  rw [Eq621, ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ₀, hδ₀, hstep⟩ := forall_exists_eventually_measure_stepExceeds_half_le hG hS.two_le hS.isOpen_D
    hS.bounded_D hS.isOpen_U hS.isConnected_U hS.bounded_U hS.closure_U_subset hL hC1 hC2 hC3 𝓧 h𝓧 hS.radius_pos
    hS.closure_ball_subset η hη
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hstep δ hδ.1 hδ.2, h𝓧] with n hn hX
  refine iSup₂_le fun v hv => le_trans (measure_mono_ae ?_) (hn v hv)
  obtain ⟨hmin, hrw⟩ := hX
  filter_upwards [ae_hitT_ne_grid hrw (notMem_ballBoundary_of_mem hv) δ] with ζ hgrid hζ
  obtain ⟨k, hk⟩ := hζ
  exact ⟨k, stepExceeds_half_of_stepEventPrinted hδ.1 hk (hgrid k)⟩

/-- **Corollary 6.11 in the printed form** (`µ = λ_d`, ball `B_R(x₀)`): there is `δ_n → 0`, `δ_n > 0`, with (6.25). The
diagonal argument `exists_windowSequence_of_steps` for the positions `2·pos` (threshold `δ^{1/4}` for `2·pos` is threshold
`δ^{1/4}/2` for `pos`), fed with `forall_exists_eventually_measure_stepExceeds_half_le`; the walk exists only for large
`n`, so the sequence is shifted. -/
theorem exists_eq625 (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D) (hcase : CaseHyp G D (volume.restrict D))
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) :
    ∃ δ : ℕ → ℝ≥0, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ Eq625 G U x₀ R 𝓧 δ := by
  obtain ⟨α, hL, hC1, hC2, hC3⟩ := hS.lebesgue hG hcase
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h𝓧
  obtain ⟨δ', hδ'pos, hδ'lim, hδ'win⟩ := exists_windowSequence_of_steps (ι := Unit)
    (V := fun n => closedCellsMeeting (G (n + N₀)) U) (fun n => 𝓧 (n + N₀))
    (fun n v => (2 : ℝ) • (G (n + N₀)).pos v) (fun n _ => ballBoundary (G (n + N₀)) U (ball x₀ R))
    (fun n _ => ballCells (G (n + N₀)) U (ball x₀ R))
    (fun n i v hv => by
      obtain ⟨hmin, hrw⟩ := hN₀ (n + N₀) (by omega)
      exact ae_hitT_pos hrw (notMem_ballBoundary_of_mem hv))
    (fun i η hη => by
      obtain ⟨δ₀, hδ₀, h⟩ := forall_exists_eventually_measure_stepExceeds_half_le hG hS.two_le hS.isOpen_D
        hS.bounded_D hS.isOpen_U hS.isConnected_U hS.bounded_U hS.closure_U_subset hL hC1 hC2 hC3 𝓧 h𝓧
        hS.radius_pos hS.closure_ball_subset η hη
      refine ⟨δ₀, hδ₀, fun δ hδ hδle => ?_⟩
      filter_upwards [(tendsto_add_atTop_nat N₀).eventually (h δ hδ hδle)] with n hn v hv
      refine le_trans (measure_mono fun ζ hζ => ?_) (hn v hv)
      obtain ⟨k, hk⟩ := hζ
      exact ⟨k, stepExceeds_two_smul_iff.1 hk⟩)
  refine ⟨fun n => δ' (n - N₀), fun n => hδ'pos _, hδ'lim.comp (tendsto_sub_atTop_nat N₀), ?_⟩
  rw [Eq625, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hδ'win () ε hε)
  refine eventually_atTop.2 ⟨m₀ + N₀, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + N₀ := ⟨n - N₀, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine iSup₂_le fun v hv => le_trans (measure_mono fun ζ hζ => ?_) (hm₀ m (by omega) v hv)
  exact windowExceeds_two_smul_iff.2 (windowExceeds_half_of_le_windowOsc (hδ'pos m) hζ)

end Main

end ParameterizedWalk.Revised.S6
