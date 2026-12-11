import ParameterizedWalk.Joint.BallExitTime
import ParameterizedWalk.Joint.ExitLaplace
import ParameterizedWalk.Joint.SamplingTime
import ParameterizedWalk.NonVacuity.LebesguePCAF

/-!
# The walk leaves small balls slowly (Paper Prop 6.9, case (A))

Blueprint W4 §6.1.1, Proposition 6.9, valid for `μ = λ` only (ruling W11, hypothesis (A)). For a start `v` of the walk,
`T^n_r` is the hitting time of `{y : |y - v| ≥ r}` (the exit time from `B_r(X_0) ∪ {∞}`).

* `aestronglyMeasurable_laplaceTop_hitT`: `e^{-λ T_B}` is a.e.-measurable for every non-empty set `B` of vertices, finite or
  not (a limit along a finite exhaustion of the hitting functionals of PW-WP3B);
* `le_hitT_of_forall`: a lower bound for a hitting time;
* `ballExitLaplace_lebesguePCAF`: for `μ = λ`, the exit functional of a ball is `E_z[e^{-λ T_B}]`;
* `eventually_measure_hitT_far_le`: **Paper Prop 6.9**, `limsup_n sup_{v ∈ V°_n ∩ K} P_v[T^n_r ≤ ε] ≤ 2d e^{-r²/(64 d ε)}`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-! ## Hitting times -/

section Hitting

variable {V : Type*}

/-- A lower bound for a hitting time: if every visit to `A` happens at a time `≥ c`, then `T_A ≥ c`. -/
lemma le_hitT_of_forall {A : Set V} {γ : Trajectory V} {c : WithTop ℝ≥0}
    (h : ∀ s : ℝ≥0, ∀ y ∈ A, γ s = some y → c ≤ (s : WithTop ℝ≥0)) : c ≤ hitT A γ := by
  rw [hitT, hittingAfter]
  split_ifs with hex
  · obtain ⟨j, -, y, hy, hjy⟩ := hex
    induction c using WithTop.recTopCoe with
    | top => exact absurd (h j y hy hjy.symm) (by rw [top_le_iff]; exact WithTop.coe_ne_top)
    | coe c =>
      refine WithTop.coe_le_coe.2 (le_csInf ⟨j, zero_le, y, hy, hjy⟩ ?_)
      rintro b ⟨-, y', hy', hby⟩
      exact WithTop.coe_le_coe.1 (h b y' hy' hby.symm)
  · exact le_top

variable [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- `e^{-λ T_B}` is a.e.-strongly measurable under a reflected walk, for every non-empty set `B` of vertices: along a finite
exhaustion `F_m ↑ B`, `e^{-λ T_{F_m}} → e^{-λ T_B}` pathwise (PW-WP3B's `tendsto_laplaceTop_hitT`), and each
`e^{-λ T_{F_m}}` is a.s. PW-WP3B's hitting functional with `g ≡ 1`. -/
theorem aestronglyMeasurable_laplaceTop_hitT (h : IsReflectedWalk G w hmin 𝓧) (z : V) {B : Set V} (hB : B.Nonempty)
    (lam : ℝ) : AEStronglyMeasurable (fun ζ => laplaceTop lam (hitT B (𝓧.trajectory ζ))) (𝓧.P z) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨F₀, hF₀mono, hF₀B, hF₀cov⟩ := exists_finset_exhaustion B
  obtain ⟨a₀, ha₀⟩ := hB
  obtain ⟨m₀, hm₀⟩ := hF₀cov a₀ ha₀
  let F : ℕ → Finset V := fun m => F₀ (m + m₀)
  have hFmono : Monotone F := fun a b hab => hF₀mono (by omega)
  have hFB : ∀ m, (↑(F m) : Set V) ⊆ B := fun m => hF₀B _
  have hFne : ∀ m, (F m).Nonempty := fun m => ⟨a₀, hF₀mono (by omega) hm₀⟩
  have hFcov : ∀ x ∈ B, ∃ m, x ∈ F m := fun x hx => by
    obtain ⟨m, hm⟩ := hF₀cov x hx
    exact ⟨m, hF₀mono (by omega) hm⟩
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun m ζ => laplaceTop lam (hitT (↑(F m) : Set V) (𝓧.trajectory ζ))) (fun m => ?_)
    (Eventually.of_forall fun ζ => tendsto_laplaceTop_hitT hFmono hFB hFcov lam _)
  refine (aestronglyMeasurable_hitFunctional h z (hFne m) (fun _ => 1) lam).congr ?_
  filter_upwards [ae_hitT_attained h z (hFne m)] with ζ hζ
  obtain ⟨t, ht, y, -, hyt⟩ := hζ
  have hval : (𝓧.trajectory ζ (hitT (↑(F m) : Set V) (𝓧.trajectory ζ)).untopA) = some y := by
    rw [ht]
    exact hyt
  simp only [hitFunctional, hval, Option.elim_some, one_mul]

end Hitting

/-! ## The Brownian side for `μ = λ` -/

/-- For the Lebesgue PCAF `A_t = t ∧ τ_D` and an open ball `B ⊆ D`, the exit functional with `g ≡ 1` is `E_z[e^{-λ T_B}]`. -/
lemma ballExitLaplace_lebesguePCAF {D B : Set (Euc d)} (hD : IsOpen D) (hB : IsOpen B) (hBD : B ⊆ D) (lam : ℝ)
    (z : Euc d) :
    ballExitLaplace (lebesguePCAF D) B (fun _ => 1) lam z =
      ∫ ζ, Real.exp (-lam * (pathExitTime B (startAt z ζ)).toReal) ∂euclideanWienerLaw d := by
  rw [ballExitLaplace_eq_integral (isRevuzPCAF_lebesguePCAF hD).measurable hB continuous_const]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  have hcont := (lebesguePCAF_pathwise D (startAt z ζ)).2.2.1
  have hle : (exitNN B (startAt z ζ) : ℝ≥0∞) ≤ pathExitTime D (startAt z ζ) := by
    by_cases htop : pathExitTime B (startAt z ζ) = ⊤
    · rw [exitNN, htop]
      simp
    · rw [exitNN, ENNReal.coe_toNNReal htop]
      exact pathExitTime_mono hBD _
  have hclock : clockAt (lebesguePCAF D) (startAt z ζ) (exitNN B (startAt z ζ)) = exitNN B (startAt z ζ) := by
    rw [clockAt_eq_of_continuous hcont, ← ENNReal.coe_inj, coe_lebesguePCAF, min_eq_left hle]
  simp only [ballVal, one_mul]
  rw [hclock, exitNN, ENNReal.coe_toNNReal_eq_toReal]

/-! ## Paper Prop 6.9 -/

section Main

variable {D U₀ : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

lemma volume_restrict_compl (D : Set (Euc d)) (hD : MeasurableSet D) : (volume.restrict D) Dᶜ = 0 := by
  rw [Measure.restrict_apply hD.compl, compl_inter_self, measure_empty]

/-- **Paper Prop 6.9** (case (A), `μ = λ`; ruling W11). Let `K ⊆ U₀` be compact, `r, ε > 0`, with `\overline{B_r(x)} ⊆ U₀` for
`x ∈ K`. Then `limsup_n sup_{v ∈ V°_n, v ∈ K} P_v[T^n_r ≤ ε] ≤ 2d e^{-r²/(64 d ε)}`, where `T^n_r` is the first time the
walk is at distance `≥ r` from its start. The inputs (L), (C1), (C2) are for the Lebesgue PCAF `A_t = t ∧ τ_D`. -/
theorem eventually_measure_hitT_far_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ (volume.restrict D) α)
    (hC1 : FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) α)
    (hC2 : ExitLaplaceStability D (lebesguePCAF D)) (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ (volume.restrict D) (𝓧 n))
    {K : Set (Euc d)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) (hKr : ∀ x ∈ K, closedBall x r ⊆ U₀) {ε : ℝ≥0}
    (hε : 0 < ε) (θ : ℝ) (hθ : 2 * d * Real.exp (-(r ^ 2 / (64 * d * ε))) < θ) :
    ∀ᶠ n in atTop, ∀ v : closedCellsMeeting (G n) U₀, (G n).pos v ∈ K →
      (𝓧 n).P v {ζ | hitT {y : closedCellsMeeting (G n) U₀ | r ≤ dist ((G n).pos y) ((G n).pos v)} ((𝓧 n).trajectory ζ) ≤ (ε : WithTop ℝ≥0)} ≤
        ENNReal.ofReal θ := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hεpos : (0 : ℝ) < ε := hε
  -- the choice of `λ`
  set lam : ℝ := (r / (8 * Real.sqrt d * ε)) ^ 2 with hlam_def
  have hlam : 0 ≤ lam := sq_nonneg _
  have hkey := exp_mul_two_d_exp_eq hdpos hr hεpos
  rw [← hlam_def] at hkey
  set κ : ℝ := (θ - 2 * d * Real.exp (-(r ^ 2 / (64 * d * ε)))) / Real.exp (lam * ε) with hκ_def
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
  -- `v ∈ V_n[B_i]`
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
  -- the Brownian bound (Paper Lemma 6.8, PW-WP8A)
  have hbm : ballExitLaplace (lebesguePCAF D) (ball x (r / 2)) (fun _ => 1) (lam.toNNReal : ℝ) ((G n).pos v) ≤
      2 * d * Real.exp (-(r / 4 * Real.sqrt (lam / d))) := by
    rw [ballExitLaplace_lebesguePCAF hDo isOpen_ball (hBU.trans hU₀D'), Real.coe_toNNReal _ hlam]
    refine integral_exp_neg_mul_pathExitTime_le_of_ball_subset (by omega) _ (by positivity) hlam isOpen_ball
      isBounded_ball (ball_subset_ball' ?_)
    have : dist ((G n).pos v) x < r / 4 := hvx
    linarith
  have hclose := hn x hxt v hvB
  have hint : ∫ ζ, laplaceTop (lam.toNNReal : ℝ) (hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ))
      ∂(𝓧 n).P v ≤ 2 * d * Real.exp (-(r / 4 * Real.sqrt (lam / d))) + κ := by
    linarith [(abs_le.1 hclose).2]
  have hlam' : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ hlam
  have hfinal : Real.exp (lam.toNNReal * ε) * ∫ ζ, laplaceTop (lam.toNNReal : ℝ)
      (hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ)) ∂(𝓧 n).P v ≤ θ := by
    rw [hlam'] at hint ⊢
    calc Real.exp (lam * ε) * ∫ ζ, laplaceTop lam
          (hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ)) ∂(𝓧 n).P v
        ≤ Real.exp (lam * ε) * (2 * d * Real.exp (-(r / 4 * Real.sqrt (lam / d))) + κ) :=
          mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
      _ = Real.exp (lam * ε) * (2 * d * Real.exp (-(r / 4 * Real.sqrt (lam / d)))) +
            Real.exp (lam * ε) * κ := by ring
      _ = θ := by
          rw [hkey, hκ_def, mul_div_cancel₀ _ (Real.exp_pos _).ne']
          ring
  calc (𝓧 n).P v {ζ | hitT {y : closedCellsMeeting (G n) U₀ | r ≤ dist ((G n).pos y) ((G n).pos v)} ((𝓧 n).trajectory ζ) ≤ (ε : WithTop ℝ≥0)}
      ≤ (𝓧 n).P v {ζ | hitT (ballBoundary (G n) U₀ (ball x (r / 2))) ((𝓧 n).trajectory ζ) ≤ (ε : WithTop ℝ≥0)} := by
        refine measure_mono_ae ?_
        filter_upwards [hle] with ζ hζ hT
        exact hζ.trans hT
    _ ≤ _ := hcher
    _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal hfinal

end Main

end ParameterizedWalk
