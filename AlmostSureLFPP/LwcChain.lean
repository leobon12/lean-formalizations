import AlmostSureLFPP.LimDet
import AlmostSureLFPP.LczMain
import AlmostSureLFPP.NerNear

/-!
# Step C5 (`Lwc`), part 8: limits of chains of paths

`T_k`, the path metrics of `e^{ψχ_k}`, tend to a length metric `E` with `S_∞` along an ultrafilter. A chain of points `x_0,y_0,x_1,y_1,…,x_J,y_J` with `x_0 → z`, `y_J → w`, jumps `|y_j - x_{j+1}| → 0` and `T_k(x_j,y_j) ≤ ℓ_j(k) → L_j` gives `E(z,w) ≤ Σ L_j` (`chain`).
The points may go to `∞`: `Reach` also allows the end `∞`, and by `S_∞` one can come back from `∞` at no cost (`back`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

theorem continuous_size : Continuous fun x : Space d => Ort.sup 0 x := by
  unfold Ort.sup
  exact (continuous_pi fun i => (PiLp.continuous_apply 2 _ i).sub continuous_const).norm

/-- one can go from `z` to `∞` at cost `a` -/
def Far (E : ExtMetric (Space d)) (z : Space d) (a : ℝ≥0∞) : Prop := ∀ R : ℝ, ∃ u, R ≤ Ort.sup 0 u ∧ E (z, u) ≤ a

theorem Far.mono {E : ExtMetric (Space d)} {z : Space d} {a b : ℝ≥0∞} (h : Far E z a) (hab : a ≤ b) : Far E z b := fun R => let ⟨u, h1, h2⟩ := h R; ⟨u, h1, h2.trans hab⟩

/-- **back from `∞`** -/
theorem back {E : ExtMetric (Space d)} (hl : E.IsLength) (hc : EucCont E) (hS : SInf E) {z w : Space d} {a b : ℝ≥0∞} (hz : Far E z a) (hw : Far E w b) : E (z, w) ≤ a + b := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  obtain ⟨C, hS⟩ := hS
  have hS' : ∃ᶠ j : ℕ in atTop, Contact E 0 (4 ^ j) (max C 0) := hS.mono fun j hj => hj.mono (le_max_left _ _)
  have key : ∀ n : ℕ, E (z, w) ≤ ENNReal.ofReal (1 + max C 0 / ((n : ℝ) + 1)) * ((a + ENNReal.ofReal (1 / ((n : ℝ) + 1))) + (b + ENNReal.ofReal (1 / ((n : ℝ) + 1)))) := fun n => by
    obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (max (Ort.sup 0 z) (Ort.sup 0 w)) (show (1 : ℝ) < 4 by norm_num)
    obtain ⟨e, he, hej⟩ := Lim.exists_levels hS' (n + 1) j₀
    have hge : ∀ i, (4 : ℝ) ^ j₀ ≤ 4 ^ e i := fun i => pow_le_pow_right₀ (by norm_num) (hej i).1
    have hR : ∀ i, 2 * (4 : ℝ) ^ e i ≤ 2 * 4 ^ e (Fin.last n) := fun i => by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) (he.monotone (Fin.le_last i)); linarith
    have hp : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨u, hu, hu'⟩ := hz (2 * 4 ^ e (Fin.last n))
    obtain ⟨v, hv, hv'⟩ := hw (2 * 4 ^ e (Fin.last n))
    obtain ⟨Q₁, a₁, b₁, q1, rfl, q3, q4⟩ := Lim.exists_curve_lt hl (hu'.trans_lt (ENNReal.lt_add_right ha hp))
    obtain ⟨Q₂, a₂, b₂, r1, r2, r3, r4⟩ := Lim.exists_curve_lt hl (((E.comm v w).trans_le hv').trans_lt (ENNReal.lt_add_right hb hp))
    rw [← r3]
    have h := Lim.joined hc q1 q4.ne_top r1 r4.ne_top (Nat.succ_pos n) (le_max_right C 0) he (fun i => (hej i).2) (fun i => ((le_max_left _ _).trans hj₀.le).trans (hge i)) (fun i => by rw [q3]; exact (hR i).trans hu)
      (fun i => by rw [r3]; exact ((le_max_right _ _).trans hj₀.le).trans (hge i)) (fun i => by rw [r2]; exact (hR i).trans hv)
    refine h.trans ?_
    push_cast
    gcongr
  have t1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal t1
  have t3 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + max C 0 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + max C 0 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 + max C 0 * 0)) := (t1.const_mul _).const_add _
    simpa [div_eq_mul_inv] using ENNReal.tendsto_ofReal this
  have t4 := ENNReal.Tendsto.mul t3 (.inl one_ne_zero) ((t2.const_add a).add (t2.const_add b)) (.inr ENNReal.one_ne_top)
  rw [add_zero, add_zero, one_mul] at t4
  exact ge_of_tendsto' t4 key

/-! ### Limits along an ultrafilter -/

theorem dich (U : Ultrafilter ℕ) (x : ℕ → Space d) : Tendsto (fun k => Ort.sup 0 (x k)) U atTop ∨ ∃ w, Tendsto x U (𝓝 w) := by
  by_cases h : Tendsto (fun k => Ort.sup 0 (x k)) U atTop
  · exact .inl h
  · simp only [tendsto_atTop, not_forall] at h
    obtain ⟨R, hR⟩ := h
    rw [Ultrafilter.eventually_not.symm] at hR
    have h1 : ∀ᶠ k in (U : Filter ℕ), x k ∈ cbox (0 : Space d) (max R 0) := hR.mono fun k hk => (Ort.mem_cbox_iff (le_max_right _ _)).2 ((not_le.1 hk).le.trans (le_max_left _ _))
    obtain ⟨w, -, hw⟩ := (NonposCharge.isCompact_cbox (0 : Space d) (max R 0)).ultrafilter_le_nhds (U.map x) (le_principal_iff.2 h1)
    exact .inr ⟨w, hw⟩

theorem lsc_lim {l : Filter ℕ} [l.NeBot] {F : ℕ → LSC d} {E : LSC d} (hF : Tendsto F l (𝓝 E)) {p : ℕ → Space d × Space d} {q : Space d × Space d} (hp : Tendsto p l (𝓝 q)) {ℓ : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hℓ : Tendsto ℓ l (𝓝 L)) (h : ∀ᶠ k in l, F k (p k) ≤ ℓ k) : E q ≤ L := by
  refine le_of_forall_lt fun c hc => ?_
  have h0 : LowerSemicontinuous fun r : LSC d × (Space d × Space d) => r.1 r.2 := Appendix.EpigraphFun.lowerSemicontinuous_eval
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have h3 := (hF.prodMk_nhds hp).eventually (h0 (E, q) c' h2)
  exact h1.trans_le (ge_of_tendsto hℓ ((h3.and h).mono fun k hk => (hk.1.trans_le hk.2).le))

/-- a path to a far point crosses every sphere -/
theorem exit {ψ : ℝ} (χ : C(Space d, ℝ)) {x y : Space d} {c : ℝ≥0∞} (h : pathMet ψ χ (x, y) < c) {R : ℝ} (hx : Ort.sup 0 x ≤ R) (hy : R ≤ Ort.sup 0 y) : ∃ u, Ort.sup 0 u = R ∧ pathMet ψ χ (x, u) < c := by
  obtain ⟨Q, s, t, h1, rfl, rfl, h4⟩ := Lim.exists_curve_lt (pathMet_isLocallyRegular ψ χ).isLength h
  have hQ := Lim.eucCont_pathMet ψ χ Q s t h1 h4.ne_top
  obtain ⟨u, hu, hu', -⟩ := Lim.first_exit (g := fun τ => Ort.sup 0 (Q τ)) (continuous_size.comp_continuousOn hQ) h1.1 hx hy
  exact ⟨Q u, hu', (((pathMet ψ χ).le_len Q hu.1).trans (Bind.len_mono _ Q le_rfl hu.2)).trans_lt h4⟩

section
variable {ψ : ℝ} {U : Ultrafilter ℕ} {χ : ℕ → C(Space d, ℝ)} {E : ExtMetric (Space d)} {El : LSC d}

theorem far_out (hU : (U : Filter ℕ) ≤ atTop) (hT : Tendsto (fun k => pLSC ψ (χ k)) U (𝓝 El)) (hEl : ∀ p, El p = E p) {x y : ℕ → Space d} {w : Space d} (hx : Tendsto x U (𝓝 w)) (hy : Tendsto (fun k => Ort.sup 0 (y k)) U atTop)
    {ℓ : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hℓ : Tendsto ℓ U (𝓝 L)) (h : ∀ᶠ k in (U : Filter ℕ), pathMet ψ (χ k) (x k, y k) ≤ ℓ k) : Far E w L := by
  intro R
  rcases eq_or_ne L ∞ with rfl | hL
  · obtain ⟨k, hk⟩ := (hy.eventually_ge_atTop R).exists
    exact ⟨y k, hk, le_top⟩
  set R' := max R (Ort.sup 0 w + 1) with hR'
  have h1 : ∀ᶠ k in (U : Filter ℕ), ∃ u, Ort.sup 0 u = R' ∧ pathMet ψ (χ k) (x k, u) ≤ ℓ k + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    filter_upwards [h, hy.eventually_ge_atTop R', ((continuous_size.tendsto w).comp hx).eventually (gt_mem_nhds (lt_add_one _)), hℓ.eventually (isOpen_ne.mem_nhds hL)] with k h1 h2 h3 h4
    obtain ⟨u, hu, hu'⟩ := exit (χ k) (h1.trans_lt (ENNReal.lt_add_right h4 (ENNReal.ofReal_pos.2 (show 0 < 1 / ((k : ℝ) + 1) by positivity)).ne')) ((le_of_lt h3).trans (le_max_right R _)) h2
    exact ⟨u, hu, hu'.le⟩
  obtain ⟨u, hu⟩ := h1.choice
  rcases dich U u with h2 | ⟨v, hv⟩
  · obtain ⟨k, hk, hk'⟩ := ((h2.eventually_gt_atTop R').and hu).exists
    exact absurd hk'.1 hk.ne'
  refine ⟨v, ?_, ?_⟩
  · refine (le_max_left R _).trans (ge_of_tendsto ((continuous_size.tendsto v).comp hv) (hu.mono fun k hk => hk.1.ge))
  · rw [← hEl]
    have t2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) U (𝓝 0) := by simpa using (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hU
    have t3 := hℓ.add t2
    rw [add_zero] at t3
    exact lsc_lim hT (hx.prodMk_nhds hv) t3 (hu.mono fun k hk => hk.2)

/-- the points `x_k` tend to a point which one reaches from `z` at cost `a`, or to `∞`, which one reaches at cost `a` -/
def Reach (E : ExtMetric (Space d)) (U : Ultrafilter ℕ) (z : Space d) (x : ℕ → Space d) (a : ℝ≥0∞) : Prop :=
  (∃ w, Tendsto x U (𝓝 w) ∧ E (z, w) ≤ a) ∨ (Tendsto (fun k => Ort.sup 0 (x k)) U atTop ∧ Far E z a)

theorem Reach.step (hU : (U : Filter ℕ) ≤ atTop) (hl : E.IsLength) (hc : EucCont E) (hS : SInf E) (hT : Tendsto (fun k => pLSC ψ (χ k)) U (𝓝 El)) (hEl : ∀ p, El p = E p) {z : Space d} {x y : ℕ → Space d} {a : ℝ≥0∞} (hx : Reach E U z x a)
    {ℓ : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hℓ : Tendsto ℓ U (𝓝 L)) (h : ∀ᶠ k in (U : Filter ℕ), pathMet ψ (χ k) (x k, y k) ≤ ℓ k) : Reach E U z y (a + L) := by
  rcases hx with ⟨w, hw, hw'⟩ | ⟨hx, hx'⟩ <;> rcases dich U y with hy | ⟨v, hv⟩
  · refine .inr ⟨hy, fun R => ?_⟩
    obtain ⟨u, h1, h2⟩ := far_out hU hT hEl hw hy hℓ h R
    exact ⟨u, h1, (E.triangle z w u).trans (add_le_add hw' h2)⟩
  · refine .inl ⟨v, hv, (E.triangle z w v).trans (add_le_add hw' ?_)⟩
    rw [← hEl]
    exact lsc_lim hT (hw.prodMk_nhds hv) hℓ h
  · exact .inr ⟨hy, hx'.mono le_self_add⟩
  · exact .inl ⟨v, hv, back hl hc hS hx' (far_out hU hT hEl hv hx hℓ (h.mono fun k hk => ((pathMet ψ (χ k)).comm _ _).trans_le hk))⟩

theorem Reach.jump {z : Space d} {x y : ℕ → Space d} {a : ℝ≥0∞} (hx : Reach E U z x a) (h : Tendsto (fun k => Ort.sup (x k) (y k)) U (𝓝 0)) : Reach E U z y a := by
  rcases hx with ⟨w, hw, hw'⟩ | ⟨hx, hx'⟩
  · refine .inl ⟨w, ?_, hw'⟩
    have h1 : Tendsto (fun k => WithLp.ofLp (y k) - WithLp.ofLp (x k)) U (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 h
    have h2 := h1.add (((PiLp.continuous_ofLp 2 _).tendsto w).comp hw)
    simp only [Function.comp, sub_add_cancel, zero_add] at h2
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h2
  · refine .inr ⟨?_, hx'⟩
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1 : ℝ) hx)
    filter_upwards [h.eventually (gt_mem_nhds one_pos)] with k hk
    have := Ort.sup_triangle (x k) (y k) 0
    rw [Ort.sup_comm (y k) (x k)] at this
    linarith

/-- **the limit of a chain** -/
theorem chain (hU : (U : Filter ℕ) ≤ atTop) (hl : E.IsLength) (hc : EucCont E) (hS : SInf E) (hT : Tendsto (fun k => pLSC ψ (χ k)) U (𝓝 El)) (hEl : ∀ p, El p = E p) {x y : ℕ → ℕ → Space d} {ℓ : ℕ → ℕ → ℝ≥0∞} {L : ℕ → ℝ≥0∞} {z w : Space d} {J : ℕ}
    (hz : Tendsto (x 0) U (𝓝 z)) (hw : Tendsto (y J) U (𝓝 w)) (hℓ : ∀ j, Tendsto (ℓ j) U (𝓝 (L j))) (h : ∀ j, ∀ᶠ k in (U : Filter ℕ), pathMet ψ (χ k) (x j k, y j k) ≤ ℓ j k) (hj : ∀ j, Tendsto (fun k => Ort.sup (y j k) (x (j + 1) k)) U (𝓝 0)) :
    E (z, w) ≤ ∑ j ∈ Finset.range (J + 1), L j := by
  have h1 : ∀ j, Reach E U z (x j) (∑ i ∈ Finset.range j, L i) := fun j => by
    induction j with
    | zero => exact .inl ⟨z, hz, by rw [E.self]; exact zero_le⟩
    | succ j ih => rw [Finset.sum_range_succ]; exact (ih.step hU hl hc hS hT hEl (hℓ j) (h j)).jump (hj j)
  have h2 := (h1 J).step hU hl hc hS hT hEl (hℓ J) (h J)
  rw [← Finset.sum_range_succ] at h2
  rcases h2 with ⟨w', h3, h4⟩ | ⟨h3, -⟩
  · rwa [tendsto_nhds_unique hw h3]
  · obtain ⟨k, hk, hk'⟩ := ((h3.eventually_gt_atTop (Ort.sup 0 w + 1)).and (((continuous_size.tendsto w).comp hw).eventually (gt_mem_nhds (lt_add_one _)))).exists
    exact absurd hk hk'.not_gt

end

end AlmostSureLFPP.Lwc
