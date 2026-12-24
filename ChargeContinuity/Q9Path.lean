import ChargeContinuity.SkelQ
import ChargeContinuity.C9Path
import ChargeContinuity.P2
import ChargeContinuity.Q9Time

/-!
# `StQ9`, part 2: the visiting path `Q` in one realization

`St`: the package, the multiplier `m`, the shift `f` near `log m / t`, the visiting path `Q` of span `≤ A₀`, both metrics locally regular.
* `short`: a piece of `Q` in `{7/100 ≤ |z| ≤ 2}` on which `m ≥ B` has a displacement smaller than `w₀` and than the gap of the layout (`Barr`).
* `before`, `after`: a time in the depth `d₀ ≤ w₀` lies between two contacts (in `w₀ ≤ d₀ ≤ 2w₀`, within `ι` of `γ₋` or `γ₊`), with `d₀ ≤ 2w₀` in between.
* `stay`: between a contact and a later time, if `d₀ ≤ 3w₀`, the path stays in `O₂`.
* `slab_time`: a crossing of the slab takes at least the time `λ(1-v)L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal RealInnerProductSpace

namespace ChargeContinuity.Q9
variable {d : ℕ}

theorem wlen_const_mul {D : ExtMetric (Space d)} {P : ℝ → Space d} {u v c : ℝ} (h : IsPath D P u v) (hc : 0 ≤ c) (w : Space d → ℝ) : wlen D (fun z => c * w z) P u v = ENNReal.ofReal c * wlen D w P u v := by
  rw [wlen, dite_eq_left h, wlen, dite_eq_left h, NonposCharge.arcIntegral, NonposCharge.arcIntegral, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul hc]

/-- **the standing data** in one realization -/
structure St (M N : ExtMetric (Space d)) (reg : Space d → Prop) (wB : Space d → ℝ) (n : QNum) (G : QGeo d) (m f : Space d → ℝ) (t s : ℝ) (Q : ℝ → Space d) (p q : ℝ) : Prop where
  ok : n.Ok
  pkg : QPkg M N reg wB n G
  mult : IsMult wB n G m
  near : IsNear t s n.v m f
  vis : IsVis M (ew t f) 0 1 Q p q
  span : SpanLe Q p q 0 1 n.A₀
  regM : Reg M
  regN : Reg N
  t_pos : 0 < t
  f_cont : Continuous f

variable {M N : ExtMetric (Space d)} {reg : Space d → Prop} {wB : Space d → ℝ} {n : QNum} {G : QGeo d} {m f : Space d → ℝ} {t s : ℝ} {Q : ℝ → Space d} {p q : ℝ}

/-- **the contacts with one label** -/
def Ctc (n : QNum) (G : QGeo d) (γ : ℝ → Space d) (Q : ℝ → Space d) (p q : ℝ) : Set ℝ := {c | c ∈ Icc p q ∧ n.w₀ ≤ ‖Q c‖ - G.s₀ ∧ ‖Q c‖ - G.s₀ ≤ 2 * n.w₀ ∧ Metric.infDist (Q c) (γ '' Icc 0 1) ≤ n.ι}

/-- "between `c` and `c'` the path is in `d₀ ≤ 3w₀`" -/
def Low3 (n : QNum) (G : QGeo d) (Q : ℝ → Space d) (c c' : ℝ) : Prop := ∀ τ ∈ Icc c c', ‖Q τ‖ - G.s₀ ≤ 3 * n.w₀

namespace St
variable (H : St M N reg wB n G m f t s Q p q)
include H

theorem m_pos (z : Space d) : 0 < m z := H.ok.lam'_pos.trans_le (H.mult.range z).1

theorem s₀_ge : 9 / 10 ≤ G.s₀ := by linarith [H.pkg.cfg.le_s₀, H.ok.ρ_le]

theorem s₀_le : G.s₀ + 9 * n.ρ ≤ 1 := by linarith [H.pkg.cfg.s₀_le]

theorem w₀_le : n.w₀ ≤ 1 / 10000 := by linarith [H.ok.w₀_le, H.ok.ρ_le]

theorem ew_cont (r : ℝ) : Continuous (ew r f) := Real.continuous_exp.comp (continuous_const.mul H.f_cont)

/-- time is length, and pieces in `𝓥` are paths -/
theorem piece {u v : ℝ} (hu : p ≤ u) (huv : u ≤ v) (hv : v ≤ q) (h : MapsTo Q (Icc u v) (insp 0 1)) : IsPath M Q u v ∧ wlen M (ew t f) Q u v = ENNReal.ofReal (v - u) := by
  have h1 := H.vis.time u v hu huv hv h
  refine ⟨?_, h1⟩
  by_contra hP
  rw [wlen, dite_eq_right hP] at h1
  exact ENNReal.ofReal_ne_top h1.symm

omit H in
theorem mem_insp {z : Space d} (h1 : 7 / 100 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : z ∈ insp (0 : Space d) 1 := by
  constructor <;> simp only [gau, sub_zero] <;> linarith

/-- **The high weight cannot be crossed.** -/
theorem short {u v : ℝ} (hu : p ≤ u) (huv : u ≤ v) (hv : v ≤ q) (h : ∀ τ ∈ Icc u v, 7 / 100 ≤ ‖Q τ‖ ∧ ‖Q τ‖ ≤ 2) (hB : ∀ τ ∈ Icc u v, n.B ≤ m (Q τ)) :
    dist (Q u) (Q v) < min n.w₀ (Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ) := by
  by_contra hlt
  obtain ⟨hP, hl⟩ := H.piece hu huv hv fun τ hτ => mem_insp (h τ hτ).1 (h τ hτ).2
  have h1 := H.pkg.barr Q u v hP (fun τ hτ => by
    constructor <;> simp only [gau, sub_zero] <;> linarith [(h τ hτ).1, (h τ hτ).2]) (not_lt.1 hlt)
  have h2 : ENNReal.ofReal n.B * M.len Q u v ≤ wlen M (ew t f) Q u v := P2.le_wlen hP fun τ hτ => (hB τ hτ).trans (H.near _).1
  have hv5 : ∀ τ ∈ Icc u v, τ ∈ visits Q p q (Metric.closedBall 0 (5 * 1)) := fun τ hτ => ⟨⟨hu.trans hτ.1, hτ.2.trans hv⟩, by
    rw [mem_closedBall_zero_iff]; linarith [(h τ hτ).2]⟩
  have h3 := H.span u (hv5 u ⟨le_rfl, huv⟩) v (hv5 v ⟨huv, le_rfl⟩)
  have h4 := h1.trans (h2.trans hl.le)
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h4
  linarith [H.ok.A₀_ge]

theorem height_cont {u v : ℝ} (hu : p ≤ u) (hv : v ≤ q) : ContinuousOn (fun τ => ‖Q τ‖ - G.s₀) (Icc u v) := (H.vis.cont.mono (Icc_subset_Icc hu hv)).norm.sub continuousOn_const

theorem compact_ctc (γ : ℝ → Space d) : IsCompact (Ctc n G γ Q p q) := by
  have h1 : IsClosed (Icc p q ∩ (fun τ => ‖Q τ‖ - G.s₀) ⁻¹' Icc n.w₀ (2 * n.w₀)) := (H.height_cont le_rfl le_rfl).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
  have h2 : IsClosed (Icc p q ∩ (fun τ => Metric.infDist (Q τ) (γ '' Icc 0 1)) ⁻¹' Iic n.ι) :=
    ((Metric.continuous_infDist_pt _).comp_continuousOn H.vis.cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  refine isCompact_Icc.of_isClosed_subset (h1.inter h2) (inter_subset_left.trans inter_subset_left) |> fun h => ?_
  convert h using 1
  ext c
  exact ⟨fun ⟨a, b, c, e⟩ => ⟨⟨a, b, c⟩, a, e⟩, fun ⟨⟨a, b, c⟩, _, e⟩ => ⟨a, b, c, e⟩⟩

/-- a crossing of the barrier band contains a contact -/
theorem contact_of_band {u v : ℝ} (hu : p ≤ u) (huv : u ≤ v) (hv : v ≤ q) (h : ∀ τ ∈ Icc u v, ‖Q τ‖ - G.s₀ ∈ Icc n.w₀ (2 * n.w₀)) (hd : n.w₀ ≤ |‖Q u‖ - ‖Q v‖|) :
    ∃ c ∈ Icc u v, c ∈ Ctc n G G.γm Q p q ∪ Ctc n G G.γp Q p q := by
  by_contra hno
  push Not at hno
  have hs := H.s₀_ge
  have hs' := H.s₀_le
  have hw := H.w₀_le
  have hw0 := H.ok.w₀_pos
  have hρ := H.ok.ρ_pos
  refine absurd (H.short hu huv hv (fun τ hτ => ⟨by linarith [(h τ hτ).1], by linarith [(h τ hτ).2]⟩) fun τ hτ => ?_) (not_lt.2 ?_)
  · have h1 := hno τ hτ
    have h2 : τ ∈ Icc p q := ⟨hu.trans hτ.1, hτ.2.trans hv⟩
    refine H.mult.barrier _ (h τ hτ).1 (h τ hτ).2 ?_ ?_
    · by_contra h3; exact h1 (.inl ⟨h2, (h τ hτ).1, (h τ hτ).2, (not_le.1 h3).le⟩)
    · by_contra h3; exact h1 (.inr ⟨h2, (h τ hτ).1, (h τ hτ).2, (not_le.1 h3).le⟩)
  · refine (min_le_left _ _).trans (hd.trans ?_)
    rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _

theorem before {τ : ℝ} (hτ : τ ∈ Icc p q) (h : ‖Q τ‖ - G.s₀ ≤ n.w₀) : ∃ c ∈ Ctc n G G.γm Q p q ∪ Ctc n G G.γp Q p q, c ≤ τ ∧ Low3 n G Q c τ := by
  have hw0 := H.ok.w₀_pos
  have hl := H.vis.left
  rw [sub_zero] at hl
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := exists_drop (β := 2 * n.w₀) hτ.1 (H.height_cont le_rfl hτ.2) (by linarith) (by linarith [H.w₀_le, H.s₀_le, H.ok.ρ_pos]) h
  obtain ⟨c, hc, hc'⟩ := H.contact_of_band h1 h2 (h3.trans hτ.2) h6 (by rw [abs_of_nonneg] <;> linarith)
  exact ⟨c, hc', hc.2.trans h3, fun r hr => by linarith [h7 r ⟨hc.1.trans hr.1, hr.2⟩]⟩

theorem after {τ : ℝ} (hτ : τ ∈ Icc p q) (h : ‖Q τ‖ - G.s₀ ≤ n.w₀) : ∃ c ∈ Ctc n G G.γm Q p q ∪ Ctc n G G.γp Q p q, τ ≤ c ∧ Low3 n G Q τ c := by
  have hw0 := H.ok.w₀_pos
  have hl := H.vis.right
  rw [sub_zero] at hl
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := exists_rise (β := 2 * n.w₀) hτ.2 (H.height_cont hτ.1 le_rfl) (by linarith) h (by linarith [H.w₀_le, H.s₀_le, H.ok.ρ_pos])
  obtain ⟨c, hc, hc'⟩ := H.contact_of_band (hτ.1.trans h1) h2 h3 h6 (by rw [abs_of_nonpos] <;> linarith)
  exact ⟨c, hc', h1.trans hc.1, fun r hr => by linarith [h7 r ⟨hr.1, hr.2.trans hc.2⟩]⟩

/-- a contact lies in the entrance ball -/
theorem ctc_ball {g : Space d} {γ : ℝ → Space d} (hγ : MapsTo γ (Icc 0 1) (Metric.closedBall g (n.ρ / 8))) {c : ℝ} (hc : c ∈ Ctc n G γ Q p q) : Q c ∈ Metric.ball g (n.ρ / 4) := by
  have hρ := H.ok.ρ_pos
  have hne : (γ '' Icc (0 : ℝ) 1).Nonempty := ⟨γ 0, mem_image_of_mem γ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨y, ⟨r, hr, rfl⟩, hy⟩ := (Metric.infDist_lt_iff hne).1 (show Metric.infDist (Q c) (γ '' Icc 0 1) < n.ρ / 100 by linarith [hc.2.2.2, H.ok.ι_le, H.ok.w₀_le])
  have h1 := Metric.mem_closedBall.1 (hγ hr)
  exact Metric.mem_ball.2 (by linarith [dist_triangle (Q c) (γ r) g])

theorem O₁_of_ctc {c : ℝ} (hc : c ∈ Ctc n G G.γm Q p q ∪ Ctc n G G.γp Q p q) : Q c ∈ G.O₁ :=
  hc.elim (fun h => (H.pkg.lay.entrance_m (H.ctc_ball H.pkg.doorm.inside h)).1) fun h => (H.pkg.lay.entrance_p (H.ctc_ball H.pkg.doorp.inside h)).1

/-- **The path stays in `O₂`** -/
theorem stay {c c' : ℝ} (hc : c ∈ Ctc n G G.γm Q p q ∪ Ctc n G G.γp Q p q) (hc' : c' ≤ q) (hJ : Low3 n G Q c c') : ∀ τ ∈ Icc c c', Q τ ∈ G.Om ∪ G.Op ∪ Metric.ball G.o (G.r' - n.Λ⁻¹ / 5) := by
  intro τ hτ
  by_contra hno
  set W := Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ with hW
  have hWpos : 0 < W := H.pkg.cfg.width_pos
  have hcp : p ≤ c := hc.elim (fun h => h.1.1) fun h => h.1.1
  have hO := H.O₁_of_ctc hc
  have hne : G.O₁.Nonempty := ⟨_, hO⟩
  set g : ℝ → ℝ := fun r => Metric.infDist (Q r) G.O₁ with hg
  have hin : ∀ r, g r ≤ W → Q r ∈ G.Om ∪ G.Op ∪ Metric.ball G.o (G.r' - n.Λ⁻¹ / 5) := fun r hr => H.pkg.lay.gap <| by
    rw [Metric.mem_cthickening_iff]; exact (ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hne) hWpos.le).2 hr
  have hτW : W ≤ g τ := le_of_not_gt fun h => hno (hin τ h.le)
  have hcont : ContinuousOn g (Icc c τ) := (Metric.continuous_infDist_pt _).comp_continuousOn (H.vis.cont.mono (Icc_subset_Icc hcp (hτ.2.trans hc')))
  -- the last time at distance `0` before the first time at distance `W`
  obtain ⟨v₀, v, h1, h2, hvτ, -, hgv, -, hle⟩ := exists_rise hτ.1 hcont hWpos (Metric.infDist_zero_of_mem hO).le hτW
  have hcv : c ≤ v := h1.trans h2
  have hcl : IsCompact (Icc c v ∩ g ⁻¹' Iic 0) := isCompact_Icc.of_isClosed_subset ((hcont.mono (Icc_subset_Icc le_rfl hvτ)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u, ⟨huI, hu0⟩, humax⟩ := hcl.exists_isGreatest ⟨c, ⟨le_rfl, hcv⟩, (Metric.infDist_zero_of_mem hO).le⟩
  have hu0' : g u ≤ 0 := hu0
  have huv : u < v := lt_of_le_of_ne huI.2 (by rintro rfl; linarith)
  have hvq : v ≤ q := (hvτ.trans hτ.2).trans hc'
  have hpu : p ≤ u := hcp.trans huI.1
  have hout : ∀ r ∈ Icc u v, Q r ∉ G.O₁ := fun r hr hrO => by
    have h1 : r ≤ u := humax ⟨⟨huI.1.trans hr.1, hr.2⟩, (Metric.infDist_zero_of_mem hrO).le⟩
    obtain rfl : r = u := le_antisymm h1 hr.1
    have h2 : ∀ᶠ x in 𝓝[>] r, Q x ∈ G.O₁ := by
      have h3 := (H.vis.cont.mono (Icc_subset_Icc hpu hvq) r ⟨le_rfl, huv.le⟩).mono_left (nhdsWithin_mono r Ioc_subset_Icc_self)
      rw [nhdsWithin_Ioc_eq_nhdsGT huv] at h3
      exact h3 (H.pkg.lay.isOpen_O₁.mem_nhds hrO)
    obtain ⟨x, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT huv)).exists
    exact absurd (humax ⟨⟨huI.1.trans h4.1.le, h4.2.le⟩, (Metric.infDist_zero_of_mem h3).le⟩) (not_le.2 h4.1)
  have hO₂ : ∀ r ∈ Icc u v, Q r ∈ G.Om ∪ G.Op ∪ Metric.ball G.o (G.r' - n.Λ⁻¹ / 5) := fun r hr => hin r (hle r ⟨huI.1.trans hr.1, hr.2⟩)
  refine absurd (H.short hpu huv.le hvq (fun r hr => ⟨by linarith [H.pkg.lay.hole _ (hO₂ r hr)], by linarith [H.pkg.lay.inside _ (hO₂ r hr), H.ok.ρ_pos]⟩) fun r hr => ?_) (not_lt.2 ?_)
  · exact H.mult.high _ (hJ r ⟨huI.1.trans hr.1, (hr.2.trans hvτ).trans hτ.2⟩) (by linarith [H.pkg.lay.hole _ (hO₂ r hr)]) (hout r hr)
  · refine (min_le_right _ _).trans ?_
    have h1 : g v ≤ g u + dist (Q v) (Q u) := Metric.infDist_le_infDist_add_dist
    rw [dist_comm]; linarith

/-- **A crossing of the slab takes the time `λ(1-v)L`**, in either direction. -/
theorem slab_time {u v : ℝ} (hu : p ≤ u) (huv : u ≤ v) (hv : v ≤ q) (h : ∀ τ ∈ Icc u v, Q τ ∈ Metric.ball G.o (G.r' - n.Λ⁻¹ / 5) ∧ Q τ ∈ Q3.slab G.e₁ G.o G.pm G.pp G.r' n.Λ⁻¹)
    (he : (⟪G.e₁, Q u⟫ = ⟪G.e₁, G.pm⟫ + n.Λ⁻¹ ∧ ⟪G.e₁, Q v⟫ = ⟪G.e₁, G.pp⟫ - n.Λ⁻¹) ∨ (⟪G.e₁, Q u⟫ = ⟪G.e₁, G.pp⟫ - n.Λ⁻¹ ∧ ⟪G.e₁, Q v⟫ = ⟪G.e₁, G.pm⟫ + n.Λ⁻¹)) :
    n.lam * ((1 - n.v) * G.L) ≤ v - u := by
  have hΛ : 0 < n.Λ⁻¹ := inv_pos.2 (by linarith [H.ok.Λ_ge])
  have hball : ∀ τ ∈ Icc u v, Q τ ∈ Metric.ball G.o G.r' := fun τ hτ => Metric.ball_subset_ball (by linarith) (h τ hτ).1
  obtain ⟨hP, hl⟩ := H.piece hu huv hv fun τ hτ => by
    have h1 := H.pkg.lay.depth_center _ (Metric.ball_subset_closedBall (hball τ hτ))
    exact mem_insp (by linarith [h1.1]) (by linarith [h1.2])
  have h1 : ENNReal.ofReal ((1 - n.v) * G.L) ≤ wlen M (trW wB G.o G.r') Q u v := by
    rcases he with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact H.pkg.trial.dear Q u v hP hball h2 h3
    · obtain ⟨R, e, e', hR, h4, h5, h6, h7⟩ := C3.exists_within H.regM (trW wB G.o G.r') hP (mem_image_of_mem Q (right_mem_Icc.2 huv)) (mem_image_of_mem Q (left_mem_Icc.2 huv))
      have h8 := h7 univ MeasurableSet.univ
      rw [C3.pathMeas_univ H.regM hR, C3.pathMeas_univ H.regM hP] at h8
      refine (H.pkg.trial.dear R e e' hR (fun r hr => ?_) (by rw [h4, h3]) (by rw [h5, h2])).trans h8
      obtain ⟨τ, hτ, h9⟩ := h6 (mem_image_of_mem R hr)
      rw [← h9]; exact hball τ hτ
  have h2 : wlen M (fun z => n.lam * trW wB G.o G.r' z) Q u v ≤ wlen M (ew t f) Q u v := C9.wlen_mono hP fun τ hτ => (H.mult.slab _ (Metric.ball_subset_closedBall (h τ hτ).1) (h τ hτ).2).trans (H.near _).1
  rw [wlen_const_mul hP H.ok.lam_pos.le, hl] at h2
  have h3 := (mul_le_mul_right h1 (ENNReal.ofReal n.lam)).trans h2
  rw [← ENNReal.ofReal_mul H.ok.lam_pos.le, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
  exact h3

/-- **The time between two contacts with different labels** -/
theorem cross_time {c c' : ℝ} (hcc : c ≤ c') (hJ : Low3 n G Q c c')
    (h : (c ∈ Ctc n G G.γm Q p q ∧ c' ∈ Ctc n G G.γp Q p q) ∨ (c ∈ Ctc n G G.γp Q p q ∧ c' ∈ Ctc n G G.γm Q p q)) : n.lam * ((1 - n.v) * G.L) ≤ c' - c := by
  have hΛ : 0 < n.Λ⁻¹ := inv_pos.2 (by linarith [H.ok.Λ_ge])
  have hρ := H.ok.ρ_pos
  have hm : ∀ {r : ℝ}, r ∈ Ctc n G G.γm Q p q → Q r ∈ G.Om \ Metric.ball G.o (G.r' - n.Λ⁻¹ / 5) := fun {r} hr => by
    have h1 := H.pkg.lay.entrance_m' (Metric.ball_subset_ball (by linarith) (H.ctc_ball H.pkg.doorm.inside hr))
    exact ⟨h1.1, fun h2 => h1.2 (Metric.ball_subset_closedBall (H.pkg.lay.O₀_subset h2))⟩
  have hp : ∀ {r : ℝ}, r ∈ Ctc n G G.γp Q p q → Q r ∈ G.Op \ Metric.ball G.o (G.r' - n.Λ⁻¹ / 5) := fun {r} hr => by
    have h1 := H.pkg.lay.entrance_p' (Metric.ball_subset_ball (by linarith) (H.ctc_ball H.pkg.doorp.inside hr))
    exact ⟨h1.1, fun h2 => h1.2 (Metric.ball_subset_closedBall (H.pkg.lay.O₀_subset h2))⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, v, h3, h4, h5, h6, h7, h8⟩ := H.pkg.lay.crossing hΛ H.pkg.trial.disp hcc (H.vis.cont.mono (Icc_subset_Icc h1.1.1 h2.1.2)) (H.stay (.inl h1) h2.1.2 hJ) (hm h1) (hp h2)
    linarith [H.slab_time (h1.1.1.trans h3.le) h4.le (h5.le.trans h2.1.2) h8 (.inl ⟨h6, h7⟩)]
  · obtain ⟨u, v, h3, h4, h5, h6, h7, h8⟩ := H.pkg.lay.crossing' hΛ H.pkg.trial.disp hcc (H.vis.cont.mono (Icc_subset_Icc h1.1.1 h2.1.2)) (H.stay (.inr h1) h2.1.2 hJ) (hp h1) (hm h2)
    linarith [H.slab_time (h1.1.1.trans h3.le) h4.le (h5.le.trans h2.1.2) h8 (.inr ⟨h6, h7⟩)]

end St
end ChargeContinuity.Q9
