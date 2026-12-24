import ChargeContinuity.SkelQDef
import ChargeContinuity.A6Min
import ChargeContinuity.C9Path

/-!
# `StQ8`, deterministic part: the new path is cheap

For a package `QPkg M N …`, a multiplier `m` and a shift `f` near `log m / t`, the way `x → α₋ → γ₋ → β₋ → γ → β₊ → γ₊ → α₊ → y` has `e^{tf}`-weighted `N`-length `≤ a₀/(20 C₀)`, and it runs in the compact `F₀ = {1/10 ≤ |z| ≤ 2}`.
The pieces are put together by the triangle inequality for `wdist N (e^{tf}) F₀`; no path is glued.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric StrongConfluence
open Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal RealInnerProductSpace

namespace ChargeContinuity.Q8
variable {d : ℕ}

/-- the compact region of the new path -/
def F₀ (d : ℕ) : Set (Space d) := cband .round 0 1 (1 / 10) 2

theorem mem_F₀ {z : Space d} : z ∈ F₀ d ↔ 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  simp [F₀, cband, gau]

theorem wlen_const_mul {N : ExtMetric (Space d)} {W : Space d → ℝ} {c : ℝ} (hc : 0 ≤ c) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath N P u v) :
    wlen N (fun z => c * W z) P u v = ENNReal.ofReal c * wlen N W P u v := by
  rw [wlen, wlen, dite_eq_left hP, dite_eq_left hP, NonposCharge.arcIntegral, NonposCharge.arcIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => ENNReal.ofReal_mul hc

theorem ew_pos (t : ℝ) (f : Space d → ℝ) (z : Space d) : 0 < ew t f z := Real.exp_pos _
theorem ew_cont {t : ℝ} {f : Space d → ℝ} (hf : Continuous f) : Continuous (ew t f) := Real.continuous_exp.comp (continuous_const.mul hf)

/-- a subpath on which the weight is at most `c` -/
theorem piece {N : ExtMetric (Space d)} {w : Space d → ℝ} {P : ℝ → Space d} {s u c l : ℝ} (hP : IsPath N P 0 1) (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) (hF : ∀ τ ∈ Icc s u, P τ ∈ F₀ d)
    (hw : ∀ τ ∈ Icc s u, w (P τ) ≤ c) (hc : 0 ≤ c) (hl : N.len P 0 1 ≤ ENNReal.ofReal l) : wdist N w (F₀ d) (P s) (P u) ≤ ENNReal.ofReal (c * l) := by
  have h1 := A7.isPath_sub hP hs hsu hu
  refine (A6.wdist_le h1 hF).trans ((A6.wlen_le h1 hw).trans ?_)
  rw [ENNReal.ofReal_mul hc]
  gcongr
  exact (eVariationOn.mono _ (Icc_subset_Icc hs hu)).trans hl

/-- **One side**: from the contact along the exterior path, the entrance and the lead to the end of the trial path -/
theorem side {N : ExtMetric (Space d)} (hN : Reg N) {reg : Space d → Prop} {w m : Space d → ℝ} (hw : Continuous w) (hpos : ∀ z, 0 < w z) {e x g p : Space d} {s₀ ρ Λ T h w₀ c lam' τα τβ : ℝ} {α β γ : ℝ → Space d}
    (hm : ∀ z, w z ≤ 401 / 400 * m z) (hl : 0 < lam')
    (hα : ExtPath N reg x g s₀ ρ c T α) (hβ : LeadPath N reg e g p s₀ ρ Λ T β) (hγ : Door N reg g s₀ ρ h w₀ α β τα τβ γ)
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (h1 : ∀ τ ∈ Icc (0 : ℝ) 1, α τ ∈ F₀ d) (h2 : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ F₀ d) (h3 : ∀ τ ∈ Icc (0 : ℝ) 1, β τ ∈ F₀ d)
    (m1 : ∀ τ ∈ Icc 0 τα, m (α τ) = 1) (m2 : ∀ τ ∈ Icc (0 : ℝ) 1, m (γ τ) ≤ 1) (m3 : ∀ τ ∈ Icc τβ 1, m (β τ) = lam') :
    wdist N w (F₀ d) x p ≤ ENNReal.ofReal (401 / 400 * (c + h + lam' * T)) := by
  have a1 := piece (w := w) (c := 401 / 400) hα.path le_rfl hγ.memα.1 hγ.memα.2 (fun τ hτ => h1 τ ⟨hτ.1, hτ.2.trans hγ.memα.2⟩) (fun τ hτ => by linarith [hm (α τ), m1 τ hτ]) (by norm_num) hα.cost
  have a2 := piece (w := w) (c := 401 / 400) hγ.path le_rfl zero_le_one le_rfl h2 (fun τ hτ => by linarith [hm (γ τ), m2 τ hτ]) (by norm_num) hγ.cost
  have a3 := piece (w := w) (c := 401 / 400 * lam') hβ.path hγ.memβ.1 hγ.memβ.2 le_rfl (fun τ hτ => h3 τ ⟨hγ.memβ.1.trans hτ.1, hτ.2⟩) (fun τ hτ => (hm (β τ)).trans_eq (by rw [m3 τ hτ])) (by positivity) hβ.cost
  rw [hα.left] at a1
  rw [hγ.left, hγ.right] at a2
  rw [hβ.right] at a3
  have t1 := A6.wdist_triangle hN (U := F₀ d) hw.continuousOn (fun z _ => hpos z) x (α τα) p
  have t2 := A6.wdist_triangle hN (U := F₀ d) hw.continuousOn (fun z _ => hpos z) (α τα) (β τβ) p
  refine (t1.trans (add_le_add a1 (t2.trans (add_le_add a2 a3)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- the numbers of the budget -/
theorem budget {n : QNum} (h : n.Ok) : 401 / 400 * (n.a₀ / (200 * n.C₀) + n.h + n.lam' * n.T) + (401 / 400 * n.lam * ((1 + n.v) * n.Λ) + 401 / 400 * (n.a₀ / (200 * n.C₀) + n.h + n.lam' * n.T)) ≤ n.a₀ / (20 * n.C₀) := by
  have hC : 0 < n.C₀ := by linarith [h.C₀_ge]
  have hΛ : 0 < n.Λ := by linarith [h.Λ_ge]
  set q := n.a₀ / n.C₀ with hq
  have hq0 : 0 < q := div_pos h.a₀_pos hC
  have e1 : n.a₀ / (200 * n.C₀) = q / 200 := by rw [hq]; field_simp
  have e2 : n.a₀ / (20 * n.C₀) = q / 20 := by rw [hq]; field_simp
  have e3 : n.lam * n.Λ ≤ q / 100 := h.lam_L.trans_eq (by rw [hq]; field_simp)
  have e4 : n.h < q / 8000 := h.h_lt'.trans_eq (by rw [hq]; field_simp)
  have hlΛ : 0 < n.lam * n.Λ := mul_pos h.lam_pos hΛ
  have e5 : n.lam * n.Λ⁻¹ ≤ n.lam * n.Λ := by
    gcongr
    · exact h.lam_pos.le
    · exact (inv_le_one_of_one_le₀ (by linarith [h.Λ_ge])).trans (by linarith [h.Λ_ge])
  have e6 : n.v * n.lam * n.Λ⁻¹ ≤ n.lam * n.Λ := by
    have h0 : 0 ≤ n.lam * n.Λ⁻¹ := mul_nonneg h.lam_pos.le (inv_nonneg.2 hΛ.le)
    nlinarith [h.v_lt, h.v_pos]
  have e7 : 2 * (n.lam' * n.T) ≤ q / 10000 := by nlinarith [h.lam'_T, h.lam'_pos]
  have e8 : n.lam * ((1 + n.v) * n.Λ) ≤ 101 / 100 * (q / 100) := by nlinarith [h.v_lt, h.v_pos]
  rw [e1, e2]
  nlinarith

/-- **The new path is cheap for `N`** -/
theorem cheap {M N : ExtMetric (Space d)} (hN : Reg N) {reg : Space d → Prop} {wB : Space d → ℝ} {n : QNum} {G : QGeo d} {m f : Space d → ℝ} {t s : ℝ} (ho : n.Ok) (hQ : QPkg M N reg wB n G) (hm : IsMult wB n G m)
    (hf : Continuous f) (hn : IsNear t s n.v m f) : wdist N (ew t f) (F₀ d) G.x G.y ≤ ENNReal.ofReal (n.a₀ / (20 * n.C₀)) := by
  have hρ := ho.ρ_pos
  have hρ1 := ho.ρ_le
  have hC : 0 < n.C₀ := by linarith [ho.C₀_ge]
  have hΛ : 0 < n.Λ := by linarith [ho.Λ_ge]
  have hΛi : 0 < n.Λ⁻¹ := inv_pos.2 hΛ
  have hT : 0 ≤ n.T := by linarith [ho.T_ge]
  have hc : 0 ≤ n.a₀ / (200 * n.C₀) := div_nonneg ho.a₀_pos.le (by positivity)
  have hw : ∀ z, ew t f z ≤ 401 / 400 * m z := fun z => (hn z).2.1.trans (by
    have := ho.lam'_pos.trans_le (hm.range z).1
    gcongr
    linarith [ho.v_lt])
  have hO : ∀ z ∈ G.Om ∪ G.Op ∪ Metric.ball G.o (G.r' - n.Λ⁻¹ / 5), z ∈ F₀ d := fun z hz => mem_F₀.2 ⟨(hQ.lay.hole z hz).le, by linarith [hQ.lay.inside z hz]⟩
  have hwid : 0 ≤ Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ := by unfold Q3.width; positivity
  have hs := hQ.cfg.le_s₀
  have hext : ∀ {x g : Space d} {c : ℝ} {α : ℝ → Space d}, ExtPath N reg x g G.s₀ n.ρ c n.T α → ∀ τ ∈ Icc (0 : ℝ) 1, α τ ∈ F₀ d := fun {x g c α} h τ hτ => by
    have h1 := h.height τ hτ
    have h2 : 0 ≤ dist (α τ) g := dist_nonneg
    exact mem_F₀.2 ⟨by linarith [h1.1, h2], by linarith [h1.2]⟩
  have htub : ∀ {A : Set (Space d)} {z : Space d}, A.Nonempty → Metric.infDist z A ≤ Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ / 2 → z ∈ Metric.cthickening (Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ) A := fun hA hz => by
    rw [Metric.mem_cthickening_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hA)]
    exact ENNReal.ofReal_le_ofReal (le_trans hz (by linarith))
  have hne : ∀ e g p : Space d, (Q3.lead e g p).Nonempty := fun e g p => ⟨g, Or.inl (left_mem_segment ℝ _ _)⟩
  have h8 : ∀ {g z : Space d}, z ∈ Metric.closedBall g (n.ρ / 8) → z ∈ Metric.ball g (n.ρ / 4) := fun hz => Metric.closedBall_subset_ball (by linarith) hz
  have s1 := side hN (ew_cont hf) (ew_pos t f) hw ho.lam'_pos hQ.extm hQ.leadm hQ.doorm hc ho.h_pos.le hT (hext hQ.extm)
    (fun τ hτ => hO _ (Or.inl (Or.inl (hQ.lay.entrance_m (h8 (hQ.doorm.inside hτ))).2)))
    (fun τ hτ => hO _ (Or.inl (Or.inl ((hQ.leadm.tube τ hτ).elim (fun h => (hQ.lay.entrance_m (h8 (Metric.ball_subset_closedBall h))).2) fun h => (hQ.lay.tube_m (htub (hne _ _ _) h)).2))))
    hm.ext_m hm.door_m hm.lead_m
  have s2 := side hN (ew_cont hf) (ew_pos t f) hw ho.lam'_pos hQ.extp hQ.leadp hQ.doorp hc ho.h_pos.le hT (hext hQ.extp)
    (fun τ hτ => hO _ (Or.inl (Or.inr (hQ.lay.entrance_p (h8 (hQ.doorp.inside hτ))).2)))
    (fun τ hτ => hO _ (Or.inl (Or.inr ((hQ.leadp.tube τ hτ).elim (fun h => (hQ.lay.entrance_p (h8 (Metric.ball_subset_closedBall h))).2) fun h => (hQ.lay.tube_p (htub (hne _ _ _) h)).2))))
    hm.ext_p hm.door_p hm.lead_p
  have s3 : wdist N (ew t f) (F₀ d) G.pm G.pp ≤ ENNReal.ofReal (401 / 400 * n.lam * ((1 + n.v) * n.Λ)) := by
    have hγ := hQ.trial
    have hF : MapsTo G.γ (Icc 0 1) (F₀ d) := fun τ hτ => by
      have h1 := hQ.lay.depth_center _ (Metric.closedBall_subset_closedBall (by linarith) (hγ.inside hτ))
      exact mem_F₀.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h1 := A6.wdist_le (w := ew t f) hγ.path hF
    rw [hγ.left, hγ.right] at h1
    refine h1.trans ((C9.wlen_mono (w' := fun z => 401 / 400 * n.lam * trW wB G.o G.r' z) hγ.path fun τ hτ => ?_).trans ?_)
    · have := hw (G.γ τ)
      have := hm.trial τ hτ
      nlinarith
    · rw [wlen_const_mul (by have := ho.lam_pos; positivity) hγ.path, ENNReal.ofReal_mul (p := 401 / 400 * n.lam) (by have := ho.lam_pos; positivity)]
      refine mul_le_mul' le_rfl ?_
      refine hγ.cheap.trans (ENNReal.ofReal_le_ofReal ?_)
      have := ho.v_pos
      gcongr
      exact hγ.L_le
  rw [A6.wdist_comm hN (ew_cont hf).continuousOn (fun z _ => ew_pos t f z)] at s2
  have t1 := A6.wdist_triangle hN (U := F₀ d) (ew_cont hf).continuousOn (fun z _ => ew_pos t f z) G.x G.pm G.y
  have t2 := A6.wdist_triangle hN (U := F₀ d) (ew_cont hf).continuousOn (fun z _ => ew_pos t f z) G.pm G.pp G.y
  refine (t1.trans (add_le_add s1 (t2.trans (add_le_add s3 s2)))).trans ?_
  have := ho.v_pos
  have := ho.lam_pos
  have := ho.lam'_pos
  have := ho.h_pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (budget ho)

end ChargeContinuity.Q8
