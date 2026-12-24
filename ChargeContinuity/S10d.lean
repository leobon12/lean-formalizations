import ChargeContinuity.S8Main
import ChargeContinuity.A6Defs

/-!
# `StS10d`: finite and continuous values at given end points (deterministic)

`exit_point`: if exits from `x` are cheap for all `s ∈ T`, then `E_s(u,x) ≤ E_s(u,v) + ε` for all `v` in ONE neighbourhood of `x`, all `s ∈ T` and all `u` at distance `≥ η₀`: the path from `u` to `v` and an exit from `x` are joined in one of `N` bands about `x` (`S8.join_paths`).
`tendsto_values`: so `E_{s_n}(x,y) → Ê_t(x,y)` along every `s_n → t`, `s_n ∈ S`. `main`: a diagonal sequence gives continuity on `I`.
Of the hypotheses of `StS10d` neither the uniform continuity of `M^{(j)}_s` on `T` nor `StS7` is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric StrongConfluence ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.S10d
variable {d : ℕ} {S I T : Set ℝ} {E Eh : ℝ → LSCMetric (Space d)} {p C : ℝ} {w : ℕ → Space d → ℝ} {Rg : Set (Space d)} {t : ℝ} {x y : Space d}

theorem comm' (D : LSCMetric (Space d)) (x y : Space d) : D (x, y) = D (y, x) := D.toExtMetric.comm x y

/-- cheap exits from the points of `Rg`, uniformly in `s ∈ T` (`StS6c`) -/
def Exits (E : ℝ → LSCMetric (Space d)) (T : Set ℝ) (Rg : Set (Space d)) : Prop := ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ T, ∀ x ∈ Rg, ∃ y : Space d, ρ ≤ ‖y - x‖ ∧ E s (x, y) ≤ ENNReal.ofReal ε

/-- **An end point near `x` may be replaced by `x`**, uniformly in `s ∈ T`. -/
theorem exit_point (h : SimEvent S I E p w C) (hT : T ⊆ S) (hE : Exits E T Rg) (hx : x ∈ Rg) {η c ε : ℝ} (hη : 0 < η) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ s ∈ T, ∀ u v : Space d, η ≤ ‖u - x‖ → ‖v - x‖ ≤ σ → E s (u, v) < ENNReal.ofReal c → E s (u, x) ≤ ENNReal.ofReal (c + ε) := by
  have hC : 0 ≤ C := zero_le_one.trans h.one_le
  obtain ⟨ρ, hρ, h1⟩ := hE (ε / 8) (by positivity)
  obtain ⟨z, r, r1, r2, r3, r4, r5⟩ := S8.exists_bands h x (η := min η ρ / 8) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((c + ε / 4) * C / (ε / 2))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  refine ⟨r N, r1 N, fun s hs u v hu hv huv => ?_⟩
  obtain ⟨q, q1, q2⟩ := h1 s hs x hx
  have hsS := hT hs
  obtain ⟨P, L, hP, hcP, P0, P1, hL⟩ := S8.exists_arc (h.length s hsS) (h.curves s hsS) huv
  obtain ⟨Q, M, hQ, hcQ, Q0, Q1, hM⟩ := S8.exists_arc (h.length s hsS) (h.curves s hsS) (q2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith : ε / 8 < ε / 4)))
  have h2 := S8.join_paths hcP hcQ hP hQ hC r1 r2 r3 hN1 (fun i _ => r5 i s hsS) (by rw [P0]; linarith [min_le_left η ρ]) (by rw [P1]; exact hv) (by rw [Q0, sub_self, norm_zero]; exact (r1 N).le)
    (by rw [Q1]; linarith [min_le_right η ρ])
  rw [P0, Q1] at h2
  have h3 : (L + M) * (1 + C / N) ≤ c + ε / 4 + ε / 2 := by
    have h4 : (c + ε / 4) * C / N ≤ ε / 2 := by
      rw [div_le_iff₀ hN0]; rw [div_lt_iff₀ (by positivity)] at hN; linarith
    calc (L + M) * (1 + C / N) ≤ (c + ε / 4) * (1 + C / N) := by gcongr
      _ = c + ε / 4 + (c + ε / 4) * C / N := by ring
      _ ≤ _ := by linarith
  have h5 : E s (q, x) ≤ ENNReal.ofReal (ε / 8) := by rw [comm']; exact q2
  calc E s (u, x) ≤ E s (u, q) + E s (q, x) := (E s).toExtMetric.triangle _ _ _
    _ ≤ ENNReal.ofReal (c + ε / 4 + ε / 2) + ENNReal.ofReal (ε / 8) := add_le_add (h2.trans (ENNReal.ofReal_le_ofReal h3)) h5
    _ = ENNReal.ofReal (c + ε / 4 + ε / 2 + ε / 8) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The values converge** at two points of `Rg`, along `s_n → t` in `T`. -/
theorem tendsto_values (h : SimEvent S I E p w C) (hT : T ⊆ S) (hE : Exits E T Rg) (hx : x ∈ Rg) (hy : y ∈ Rg) {sn : ℕ → ℝ} (hsn : ∀ᶠ n in atTop, sn n ∈ T) {L : LSCMetric (Space d)}
    (hL : LscConverges (fun n => E (sn n)) L) (hfin : L (x, y) ≠ ∞) : Tendsto (fun n => E (sn n) (x, y)) atTop (𝓝 (L (x, y))) := by
  rcases eq_or_ne x y with rfl | hxy
  · have h0 : ∀ D : LSCMetric (Space d), D (x, x) = 0 := fun D => (D.toExtMetric.eq_zero_iff x x).2 rfl
    simp only [h0]; exact tendsto_const_nhds
  refine tendsto_of_le_liminf_of_limsup_le (hL.lower x y _ _ tendsto_const_nhds tendsto_const_nhds) (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  have hε' : (0 : ℝ) < ε := hε
  set l : ℝ := (L (x, y)).toReal with hl
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have hll : L (x, y) = ENNReal.ofReal l := (ENNReal.ofReal_toReal hfin).symm
  have hd : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  obtain ⟨xn, yn, hxn, hyn, hv⟩ := hL.recovery x y
  obtain ⟨σ, hσ, h1⟩ := exit_point h hT hE hx (half_pos hd) (c := l + ε / 4) (ε := ε / 4) (by positivity) (by positivity)
  obtain ⟨σ', hσ', h2⟩ := exit_point h hT hE hy (half_pos hd) (c := l + 3 * (ε / 4)) (ε := ε / 4) (by positivity) (by positivity)
  have e1 : ∀ᶠ n in atTop, E (sn n) (xn n, yn n) < ENNReal.ofReal (l + ε / 4) := hv.eventually (gt_mem_nhds (by rw [hll]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have e2 := hxn.eventually (Metric.ball_mem_nhds x hσ)
  have e3 := hyn.eventually (Metric.ball_mem_nhds y (lt_min hσ' (half_pos hd)))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hsn, e1, e2, e3] with n g0 g1 g2 g3
  rw [dist_eq_norm] at g2 g3
  have g4 : ‖y - x‖ / 2 ≤ ‖yn n - x‖ := by
    have : ‖y - x‖ ≤ ‖yn n - x‖ + ‖yn n - y‖ := by
      calc ‖y - x‖ = ‖(yn n - x) - (yn n - y)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith [g3.trans_le (min_le_right _ _)]
  have k1 := h1 _ g0 (yn n) (xn n) g4 g2.le (by rw [comm']; exact g1)
  have k2 := h2 _ g0 x (yn n) (by rw [norm_sub_rev x y]; linarith) (g3.trans_le (min_le_left _ _)).le (by
    rw [comm']; exact k1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  refine k2.trans ?_
  rw [hll, show l + 3 * (ε / 4 : ℝ) + ε / 4 = l + ε by ring, ENNReal.ofReal_add hl0 hε'.le, ENNReal.ofReal_coe_nnreal]

variable (d) in
/-- **The step `StS10d`** -/
theorem main [NeZero d] : StS10d d := by
  intro S I E Eh p w C h hSI hI hlim Rg ρ₀ T hRg hT hM hE t ht hη x hx y hy
  -- the bound on `T`
  obtain ⟨j, hj⟩ := exists_nat_ge ρ₀
  obtain ⟨⟨B, hB⟩, -⟩ := hM j (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hB' : ∀ s ∈ T, E s (x, y) ≤ ENNReal.ofReal B := fun s hs => (A6.le_wdist (h.tpl j).weight.one_le x y).trans (hB s hs x hx y hy)
  -- the values converge along `S` at every parameter near which `S` is in `T`
  have key : ∀ s ∈ I, (∃ η : ℝ, 0 < η ∧ ∀ s' ∈ S, |s' - s| < η → s' ∈ T) → Eh s (x, y) < ∞ ∧ Tendsto (fun s' => E s' (x, y)) (𝓝[S] s) (𝓝 (Eh s (x, y))) := by
    rintro s hs ⟨η, hη, h1⟩
    have ev : ∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 s) → ∀ᶠ n in atTop, sn n ∈ T := fun sn h2 h3 => by
      filter_upwards [h3.eventually (Metric.ball_mem_nhds s hη)] with n hn
      exact h1 _ (h2 n) (by rwa [Real.dist_eq] at hn)
    obtain ⟨σ, h2, h3⟩ := mem_closure_iff_seq_limit.1 (hI hs)
    have fin : Eh s (x, y) < ∞ := by
      refine (((hlim s hs σ h2 h3).lower x y _ _ tendsto_const_nhds tendsto_const_nhds).trans ?_).trans_lt (ENNReal.ofReal_lt_top (r := B))
      exact liminf_le_of_frequently_le' ((ev σ h2 h3).mono fun n hn => hB' _ hn).frequently
    refine ⟨fin, tendsto_iff_seq_tendsto.2 fun sn hsn => ?_⟩
    obtain ⟨a1, a2⟩ := tendsto_nhdsWithin_iff.1 hsn
    classical
    let sn' : ℕ → ℝ := fun n => if sn n ∈ S then sn n else σ n
    have b1 : ∀ n, sn' n ∈ S := fun n => by
      by_cases hn : sn n ∈ S
      · simpa only [sn', ite_eq_left hn] using hn
      · simpa only [sn', ite_eq_right hn] using h2 n
    have b2 : sn' =ᶠ[atTop] sn := a2.mono fun n hn => ite_eq_left hn
    have b3 := a1.congr' b2.symm
    exact (tendsto_values h hT hE hx hy (ev sn' b1 b3) (hlim s hs sn' b1 b3) fin.ne).congr' (b2.mono fun n hn => by simp only [Function.comp, hn])
  refine ⟨(key t ht hη).1, ?_⟩
  obtain ⟨η, hη, h1⟩ := hη
  -- continuity on `I` near `t`: `Ê_s(x,y)` is the extension by limits along `S`
  have near : ∀ s ∈ I ∩ Metric.ball t (η / 2), Tendsto (fun s' => E s' (x, y)) (𝓝[S] s) (𝓝 (Eh s (x, y))) := fun s hs =>
    (key s hs.1 ⟨η / 2, half_pos hη, fun s' a b => h1 s' a (by
      have h2 := hs.2; rw [Metric.mem_ball, Real.dist_eq] at h2; linarith [abs_sub_le s' s t])⟩).2
  have hB2 : I ∩ Metric.ball t (η / 2) ⊆ closure S := inter_subset_left.trans hI
  have hc : ContinuousOn (fun s => Eh s (x, y)) (I ∩ Metric.ball t (η / 2)) :=
    (continuousOn_extendFrom hB2 fun s hs => ⟨_, near s hs⟩).congr fun s hs => (extendFrom_eq (hB2 hs) (near s hs)).symm
  exact (continuousWithinAt_inter (Metric.ball_mem_nhds t (half_pos hη))).1 (hc t ⟨ht, Metric.mem_ball_self (half_pos hη)⟩)

end ChargeContinuity.S10d
