import ChargeContinuity.C9Path
import ChargeContinuity.P4Det
import ChargeContinuity.SkelRDef
import ChargeContinuity.SkelD
import ChargeContinuity.SepPoints

/-!
# `StR1`, part 3: one realization, and numbers

* `exists_bad`: if the test `𝓗(b')` fails there is a pair `|x| = 1`, `|y| = 2` on a parent, with `D_0(x,y) ≤ M`, `b' D_0(x,y) ≤ E_0(x,y)`.
* `isRun_ball`: the parent is a guarded path near each of its points in the collars.
* `replace`: the pair may be replaced by near points.
* `near`: the clause `join` of `StD1` for `D_0`; `cost_le`, `exists_net`: numbers and the grid.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open StrongConfluence.Tkt (Reg)
open scoped ENNReal NNReal

namespace ChargeContinuity.R1

variable {d : ℕ} {D E : ExtMetric (Space d)} {w₀ : Space d → ℝ}

theorem plat_sub_ann : platA d ⊆ annA d := fun x hx => by
  have h := mem_platA.1 hx
  exact mem_annA.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- the failing crossing -/
theorem exists_bad (hD : Reg D) (hE : Reg E) (h1 : ∀ x ∈ annA d, 1 ≤ w₀ x) (h2 : ∀ x ∈ platA d, w₀ x = 1) {M b' : ℝ} (hH : ¬ HTest D E M b') :
    ∃ (P : ℝ → Space d) (u v : ℝ) (x y : Space d), IsQGeo D (annA d) 2 P u v ∧ ((‖P u‖ = 1 / 2 ∧ ‖P v‖ = 3) ∨ (‖P u‖ = 3 ∧ ‖P v‖ = 1 / 2)) ∧ D.len P u v ≤ ENNReal.ofReal M ∧ x ∈ P '' Icc u v ∧ y ∈ P '' Icc u v ∧ ‖x‖ = 1 ∧ ‖y‖ = 2 ∧
      wdist D w₀ (annA d) x y ≤ ENNReal.ofReal M ∧ ENNReal.ofReal b' * wdist D w₀ (annA d) x y ≤ wdist E w₀ (annA d) x y := by
  unfold HTest at hH
  push Not at hH
  obtain ⟨P, u, v, hP, hQ, hL, s, t, hs, hst, ht, hA, hbad⟩ := hH
  have hends := hP.ends
  have hA' := hA.ends
  simp only [gau, sub_zero, one_mul] at hends hA'
  have hin : MapsTo P (Icc s t) (platA d) := fun r hr => by
    have h3 := hA.mapsTo hr
    simp only [cband, gau, sub_zero, one_mul, mem_ofPred_eq] at h3
    exact mem_platA.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hlen : wdist D w₀ (annA d) (P s) (P t) ≤ D.len P s t := by
    refine (A6.wdist_le hA.toIsPath (hin.mono_right plat_sub_ann)).trans ((A6.wlen_le (c := 1) hA.toIsPath fun r hr => (h2 _ (hin hr)).le).trans_eq ?_)
    rw [ENNReal.ofReal_one, one_mul]
  have hlM : wdist D w₀ (annA d) (P s) (P t) ≤ ENNReal.ofReal M := hlen.trans ((eVariationOn.mono _ (Icc_subset_Icc hs ht)).trans hL)
  have hbad' : ENNReal.ofReal b' * wdist D w₀ (annA d) (P s) (P t) ≤ wdist E w₀ (annA d) (P s) (P t) :=
    (mul_le_mul_right hlen _).trans (hbad.le.trans (A6.intDist_le_wdist h1 _ _))
  have ms : P s ∈ P '' Icc u v := ⟨s, ⟨hs, hst.trans ht⟩, rfl⟩
  have mt : P t ∈ P '' Icc u v := ⟨t, ⟨hs.trans hst, ht⟩, rfl⟩
  rcases hA' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨P, u, v, P s, P t, hQ, hends, hL, ms, mt, h3, h4, hlM, hbad'⟩
  · refine ⟨P, u, v, P t, P s, hQ, hends, hL, mt, ms, h4, h3, ?_, ?_⟩
    · rwa [C9.wdist_symm hD]
    · rwa [C9.wdist_symm hD, C9.wdist_symm hE]

/-- the parent near one of its points in the collars -/
theorem isRun_ball (hD : Reg D) {P : ℝ → Space d} {u v : ℝ} (hQ : IsQGeo D (annA d) 2 P u v) {x : Space d} (hx : ‖x‖ = 1 ∨ ‖x‖ = 2) :
    IsRun D (Metric.ball x (1 / 4)) (Metric.ball x (1 / 4)) 2 P (fun s => (D.len P u s).toReal) u v := by
  have hsub : Metric.ball x (1 / 4) ⊆ annA d := fun y hy => by
    have h1 := mem_ball_iff_norm.1 hy
    have h2 := norm_sub_norm_le y x
    have h3 := norm_sub_norm_le x y
    rw [norm_sub_rev] at h3
    refine mem_annA.2 ?_
    rcases hx with hx | hx <;> constructor <;> linarith
  exact (hQ.isRun (NonposCharge.Proofs.isCurve_continuousOn hD hQ.curve)).mono_sets hsub hsub le_rfl

theorem ends_far {P : ℝ → Space d} {u v : ℝ} (h : (‖P u‖ = 1 / 2 ∧ ‖P v‖ = 3) ∨ (‖P u‖ = 3 ∧ ‖P v‖ = 1 / 2)) {x : Space d} (hx : ‖x‖ = 1 ∨ ‖x‖ = 2) : 1 / 4 ≤ ‖P u - x‖ ∧ 1 / 4 ≤ ‖P v - x‖ := by
  have h1 := norm_sub_norm_le (P u) x
  have h2 := norm_sub_norm_le x (P u)
  have h3 := norm_sub_norm_le (P v) x
  have h4 := norm_sub_norm_le x (P v)
  rw [norm_sub_rev] at h2 h4
  rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases hx with hx | hx <;> constructor <;> linarith

/-- near points: the estimate -/
theorem replace (hD : Reg D) (hE : Reg E) {M b' ε : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b') (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {x y X Y : Space d} (h1 : wdist D w₀ (annA d) x y ≤ ENNReal.ofReal M)
    (h2 : ENNReal.ofReal b' * wdist D w₀ (annA d) x y ≤ wdist E w₀ (annA d) x y)
    (hx : wdist D w₀ (annA d) x X ≤ ENNReal.ofReal (ε / 2)) (hy : wdist D w₀ (annA d) y Y ≤ ENNReal.ofReal (ε / 2))
    (hx' : wdist E w₀ (annA d) x X ≤ ENNReal.ofReal (ε / 2)) (hy' : wdist E w₀ (annA d) y Y ≤ ENNReal.ofReal (ε / 2)) :
    wdist D w₀ (annA d) X Y ≤ ENNReal.ofReal (M + 1) ∧ ENNReal.ofReal b' * wdist D w₀ (annA d) X Y ≤ wdist E w₀ (annA d) X Y + ENNReal.ofReal ((1 + b') * ε) := by
  have e : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  have k1 : wdist D w₀ (annA d) X Y ≤ wdist D w₀ (annA d) x y + ENNReal.ofReal ε := by
    rw [C9.wdist_symm hD] at hx
    calc _ ≤ wdist D w₀ (annA d) X x + (wdist D w₀ (annA d) x y + wdist D w₀ (annA d) y Y) := (C9.wdist_tri hD).trans (add_le_add le_rfl (C9.wdist_tri hD))
      _ ≤ ENNReal.ofReal (ε / 2) + (wdist D w₀ (annA d) x y + ENNReal.ofReal (ε / 2)) := by gcongr
      _ = wdist D w₀ (annA d) x y + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by ring
      _ = _ := by rw [e]
  have k2 : wdist E w₀ (annA d) x y ≤ wdist E w₀ (annA d) X Y + ENNReal.ofReal ε := by
    rw [C9.wdist_symm hE] at hy'
    calc _ ≤ wdist E w₀ (annA d) x X + (wdist E w₀ (annA d) X Y + wdist E w₀ (annA d) Y y) := (C9.wdist_tri hE).trans (add_le_add le_rfl (C9.wdist_tri hE))
      _ ≤ ENNReal.ofReal (ε / 2) + (wdist E w₀ (annA d) X Y + ENNReal.ofReal (ε / 2)) := by gcongr
      _ = wdist E w₀ (annA d) X Y + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by ring
      _ = _ := by rw [e]
  constructor
  · calc _ ≤ _ := k1
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal 1 := by gcongr
      _ = _ := (ENNReal.ofReal_add hM zero_le_one).symm
  · calc _ ≤ ENNReal.ofReal b' * (wdist D w₀ (annA d) x y + ENNReal.ofReal ε) := by gcongr
      _ = ENNReal.ofReal b' * wdist D w₀ (annA d) x y + ENNReal.ofReal (b' * ε) := by rw [mul_add, ENNReal.ofReal_mul hb]
      _ ≤ (wdist E w₀ (annA d) X Y + ENNReal.ofReal ε) + ENNReal.ofReal (b' * ε) := by gcongr; exact h2.trans k2
      _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add hε (by positivity)]; congr 2; ring

/-- the clause `join` of `StD1` for `D_0` -/
theorem near {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b₁ c₁ ρ L w C N : ℝ} {Φ : ℝ → ℝ} (h : LocEv D φ g χ t b₁ c₁ ρ L w C N Φ) (hρ : 3 ≤ ρ) (h2 : ∀ x ∈ platA d, w₀ x = 1)
    {δ k₀ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk₀ : 0 ≤ k₀) {k : ℕ} (hk : C * (N + k₀) + Φ (1 / δ) ≤ k) (hk6 : 5 * msh k ≤ 1 / 10) (hc : C * Real.exp (-(c₁ * δ * k)) ≤ ε)
    {x X : Space d} (hx : 9 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 21 / 10) (hX : ‖X‖ ≤ 21 / 10) (hrx : RegPt φ g (chg χ t) δ 0 k₀ x) (hrX : RegPt φ g (chg χ t) δ 0 k₀ X) (hxX : ‖x - X‖ ≤ msh k) :
    wdist D w₀ (annA d) x X ≤ ENNReal.ofReal ε := by
  have hsub : Metric.ball x (5 * msh k) ⊆ platA d := fun y hy => by
    have h1 := mem_ball_iff_norm.1 hy
    have h2 := norm_sub_norm_le y x
    have h3 := norm_sub_norm_le x y
    rw [norm_sub_rev] at h3
    exact mem_platA.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine (P4.wdist_le_mul (hsub.trans plat_sub_ann) one_pos (fun y hy => (h2 y (hsub hy)).le) x X).trans ?_
  rw [ENNReal.ofReal_one, one_mul]
  refine (h.join δ 0 k₀ hδ hδ1 hk₀ k hk x (mem_closedBall_zero_iff.2 (by linarith [hx.2])) X (mem_closedBall_zero_iff.2 (by linarith)) hrx hrX hxX).trans (ENNReal.ofReal_le_ofReal ?_)
  rwa [mul_zero, zero_sub]

/-! ### Numbers -/

/-- regular at `t` implies regular at `s` with half the margin -/
theorem regPt_move {φ : PinDensity (Space d)} {g : Distr d} {q q' δ H k₀ : ℝ} {x : Space d} (h : RegPt φ g q δ H k₀ x) (hq : |q' - q| ≤ δ / 2) : RegPt φ g q' (δ / 2) H k₀ x := fun k hk => by
  have h1 : (0 : ℝ) ≤ k * Real.log 2 := by positivity
  have h2 : (q - δ) * (k * Real.log 2) ≤ (q' - δ / 2) * (k * Real.log 2) := mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hq).1]) h1
  linarith [h k hk]

theorem cost_le {C c Bx : ℝ} {B n : ℕ} (hB : (Bx + 1) * Real.log 2 ≤ c * B) (hn : 2 * C ≤ n) : C * Real.exp (-(c * ((B * n : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-(Bx * n)) / 2 := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : Real.exp (-(c * ((B * n : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-(Bx * n)) * ((2 : ℝ) ^ n)⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (show (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ by positivity), ← Real.exp_add, Real.log_inv, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hB hn0
    push_cast
    linarith
  have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : 0 < (2 : ℝ) ^ (-(Bx * n)) := by positivity
  have h4 : 0 < (2 : ℝ) ^ n := by positivity
  rcases le_or_gt C 0 with hC | hC
  · exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le).trans (by positivity)
  · calc _ ≤ C * ((2 : ℝ) ^ (-(Bx * n)) * ((2 : ℝ) ^ n)⁻¹) := by gcongr
      _ = (2 : ℝ) ^ (-(Bx * n)) * (C / 2 ^ n) := by ring
      _ ≤ (2 : ℝ) ^ (-(Bx * n)) * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ h3.le
          rw [div_le_iff₀ h4]; linarith
      _ = _ := by ring

/-- the grid of mesh `~2^{-k}` -/
theorem exists_net [NeZero d] (k : ℕ) : ∃ G : Finset (Space d), (G.card : ℝ) ≤ (11 * d * 2 ^ k) ^ d ∧ ∀ x : Space d, ‖x‖ ≤ 3 → ∃ c ∈ G, ‖x - c‖ ≤ msh k / 2 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  have hk := msh_pos k
  obtain ⟨G, hG, h⟩ := Sep.exists_grid (d := d) (s := msh k / d) (R := 3) (by positivity) (by norm_num)
  refine ⟨G, hG.trans (pow_le_pow_left₀ (by positivity) ?_ d), fun x hx => ⟨_, h x hx, ?_⟩⟩
  · have e : 3 / (msh k / d) = 3 * d * 2 ^ k := by rw [msh, inv_pow]; field_simp
    rw [e]
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    nlinarith [mul_le_mul hd1 h1 zero_le_one hd.le]
  · rw [norm_sub_rev]
    refine (Sep.norm_rnd_sub_le (by positivity) x).trans_eq ?_
    field_simp

end ChargeContinuity.R1
