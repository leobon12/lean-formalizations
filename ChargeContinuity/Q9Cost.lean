import ChargeContinuity.Q9Path

/-!
# `StQ9`, part 3: the two alternatives in one realization

* `side`: from a contact to the end of the lead at `N^f`-cost `≤ (1+v/2)(3h/2 + λ'T)`, through `Snap`, `γ_±`, the lead. `mid`: the trial path costs `≤ (1+v/2)λ(1+v)L`.
* `active`: two contacts with different labels, `d₀ ≤ 3w₀` in between: the first alternative.
* `join`: two contacts with the same label are joined at `M`-cost `≤ a₀/64`, by the rough comparison `Cmp` (`StP2` for the weight one).
* `alt`: the two alternatives.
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

theorem mem_inspC {z : Space d} (h1 : 1 / 10 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : z ∈ inspC (0 : Space d) 1 := by
  constructor <;> simp only [gau, sub_zero] <;> linarith

/-- **the rough comparison with weight one**, as it is used here: from `N` to `M`, for short paths in the unit scale with regular ends -/
def Cmp (M N : ExtMetric (Space d)) (reg : Space d → Prop) (C₀ ε : ℝ) : Prop := ∀ (P : ℝ → Space d) (u v : ℝ), IsPath N P u v → MapsTo P (Icc u v) (Metric.closedBall 0 2) → Metric.cthickening (1 / 100) (P '' Icc u v) ⊆ inspC 0 1 →
  reg (P u) → reg (P v) → N.len P u v ≤ 1 → intDist M (inspC 0 1) (P u) (P v) ≤ ENNReal.ofReal C₀ * N.len P u v + ENNReal.ofReal ε

namespace St
variable {M N : ExtMetric (Space d)} {reg : Space d → Prop} {wB : Space d → ℝ} {n : QNum} {G : QGeo d} {m f : Space d → ℝ} {t s : ℝ} {Q : ℝ → Space d} {p q : ℝ}
variable (H : St M N reg wB n G m f t s Q p q)
include H

theorem ews_le (z : Space d) : ew s f z ≤ (1 + n.v / 2) * m z := (H.near z).2.2.2

/-- the entrance ball is in `F` -/
theorem ball_F {g : Space d} (hg : ‖g‖ = G.s₀) : Metric.closedBall g (n.ρ / 4) ⊆ inspC 0 1 := fun z hz => by
  have h1 : ‖z - g‖ ≤ n.ρ / 4 := mem_closedBall_iff_norm.1 hz
  have h2 := abs_le.1 ((abs_norm_sub_norm_le z g).trans h1)
  exact mem_inspC (by linarith [h2.1, H.s₀_ge, H.ok.ρ_le]) (by linarith [h2.2, H.s₀_le, H.ok.ρ_pos])

/-- the opening radius, for the weight `e^{tf}` and the path `Q` -/
theorem snap {g : Space d} {γ : ℝ → Space d} (hS : Snap M N reg g G.s₀ n.ρ n.w₀ n.A₀ (n.lam' / 2) (2 * n.B) n.ι (n.h / (2 * n.B)) γ) {c : ℝ} (hc : c ∈ Ctc n G γ Q p q) :
    reg (Q c) ∧ ∃ τ ∈ Icc (0 : ℝ) 1, intDist N (Metric.closedBall g (n.ρ / 4)) (Q c) (γ τ) ≤ ENNReal.ofReal (n.h / (2 * n.B)) := by
  refine hS (ew t f) (H.ew_cont t).continuousOn (fun z _ => ?_) Q p q H.vis H.span c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have h1 := H.near z
  have h2 := H.mult.range z
  have h3 := H.ok.lam'_pos
  have h4 := H.ok.v_lt
  have h5 := H.ok.v_pos
  exact ⟨by linarith [h1.1, h2.1], h1.2.1.trans (by nlinarith [h2.2, H.ok.B_gt])⟩

theorem hB_le : n.h / (2 * n.B) ≤ n.h / 4 := div_le_div_of_nonneg_left H.ok.h_pos.le (by norm_num) (by linarith [H.ok.B_gt])

/-- **from a contact to the end of the lead** -/
theorem side {g e P : Space d} {α β γ : ℝ → Space d} {τα τβ : ℝ} {c : ℝ} (hg : ‖g‖ = G.s₀) (hS : Snap M N reg g G.s₀ n.ρ n.w₀ n.A₀ (n.lam' / 2) (2 * n.B) n.ι (n.h / (2 * n.B)) γ)
    (hD : Door N reg g G.s₀ n.ρ n.h n.w₀ α β τα τβ γ) (hL : LeadPath N reg e g P G.s₀ n.ρ n.Λ n.T β) (hβ : ∀ τ ∈ Icc (0 : ℝ) 1, β τ ∈ inspC 0 1) (h1 : ∀ τ ∈ Icc (0 : ℝ) 1, m (γ τ) ≤ 1) (h2 : ∀ τ ∈ Icc τβ 1, m (β τ) = n.lam')
    (hc : c ∈ Ctc n G γ Q p q) : wdist N (ew s f) (inspC 0 1) (Q c) P ≤ ENNReal.ofReal ((1 + n.v / 2) * (3 / 2 * n.h + n.lam' * n.T)) := by
  obtain ⟨-, τ, hτ, h3⟩ := H.snap hS hc
  have hv := H.ok.v_pos
  have hh := H.ok.h_pos
  have hB := H.ok.B_gt
  have hl := H.ok.lam'_pos
  have hT := H.ok.T_ge
  have hv' : 0 ≤ 1 + n.v / 2 := by linarith
  have hsub : Metric.closedBall g (n.ρ / 8) ⊆ inspC 0 1 := (Metric.closedBall_subset_closedBall (by linarith [H.ok.ρ_pos])).trans (H.ball_F hg)
  have k1 : wdist N (ew s f) (inspC 0 1) (Q c) (γ τ) ≤ ENNReal.ofReal ((1 + n.v / 2) * (n.h / 2)) := by
    refine (C9.wdist_anti (H.ball_F hg)).trans ((C9.wdist_le_mul (M := (1 + n.v / 2) * n.B) (by positivity) fun z _ => (H.ews_le z).trans (mul_le_mul_of_nonneg_left (H.mult.range z).2 hv')).trans ?_)
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have k2 : wdist N (ew s f) (inspC 0 1) (γ τ) (γ 1) ≤ ENNReal.ofReal ((1 + n.v / 2) * n.h) := by
    have hP := A7.isPath_sub hD.path hτ.1 hτ.2 le_rfl
    refine (C9.wdist_le hP (fun r hr => hsub (hD.inside ⟨hτ.1.trans hr.1, hr.2⟩)) rfl rfl).trans ((C9.wlen_le_mul (M := 1 + n.v / 2) hP fun r hr => (H.ews_le _).trans ?_).trans ?_)
    · exact mul_le_of_le_one_right hv' (h1 r ⟨hτ.1.trans hr.1, hr.2⟩)
    · rw [ENNReal.ofReal_mul hv']
      exact mul_le_mul_right ((eVariationOn.mono _ (Icc_subset_Icc hτ.1 le_rfl)).trans hD.cost) _
  have k3 : wdist N (ew s f) (inspC 0 1) (γ 1) P ≤ ENNReal.ofReal ((1 + n.v / 2) * (n.lam' * n.T)) := by
    have hP := A7.isPath_sub hL.path hD.memβ.1 hD.memβ.2 le_rfl
    refine (C9.wdist_le hP (fun r hr => hβ r ⟨hD.memβ.1.trans hr.1, hr.2⟩) hD.right.symm hL.right).trans ((C9.wlen_le_mul (M := (1 + n.v / 2) * n.lam') hP fun r hr => (H.ews_le _).trans ?_).trans ?_)
    · rw [h2 r hr]
    · rw [← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + n.v / 2) * n.lam')]
      exact mul_le_mul_right ((eVariationOn.mono _ (Icc_subset_Icc hD.memβ.1 le_rfl)).trans hL.cost) _
  refine (C9.wdist_tri H.regN (y := γ 1)).trans ((add_le_add ((C9.wdist_tri H.regN (y := γ τ)).trans (add_le_add k1 k2)) k3).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

omit H in
/-- the tubes of the leads are in `F` -/
theorem lead_F {g e P : Space d} {β : ℝ → Space d} {O : Set (Space d)} (hO : ∀ z ∈ O, 1 / 10 < ‖z‖ ∧ ‖z‖ < 1) (hw : 0 < Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ) (hρ : 0 < n.ρ) (h1 : Metric.cthickening (Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ) (Q3.lead e g P) ⊆ O) (h2 : Metric.ball g (n.ρ / 4) ⊆ O)
    (hL : LeadPath N reg e g P G.s₀ n.ρ n.Λ n.T β) : ∀ τ ∈ Icc (0 : ℝ) 1, β τ ∈ inspC 0 1 := fun τ hτ => by
  have h3 : β τ ∈ O := by
    rcases hL.tube τ hτ with h | h
    · exact h2 (Metric.ball_subset_ball (by linarith) h)
    · refine h1 (Metric.thickening_subset_cthickening _ _ ((Metric.mem_thickening_iff_infDist_lt ⟨g, .inl (left_mem_segment ℝ _ _)⟩).2 (by linarith)))
  exact mem_inspC (hO _ h3).1.le (by linarith [(hO _ h3).2])

theorem side_m {c : ℝ} (hc : c ∈ Ctc n G G.γm Q p q) : wdist N (ew s f) (inspC 0 1) (Q c) G.pm ≤ ENNReal.ofReal ((1 + n.v / 2) * (3 / 2 * n.h + n.lam' * n.T)) :=
  H.side H.pkg.cfg.norm_gm H.pkg.snapm H.pkg.doorm H.pkg.leadm (lead_F (O := G.Om) (fun z hz => ⟨H.pkg.lay.hole z (.inl (.inl hz)), by linarith [H.pkg.lay.inside z (.inl (.inl hz)), H.ok.ρ_pos]⟩) H.pkg.cfg.width_pos H.ok.ρ_pos
    (H.pkg.lay.tube_m.trans inter_subset_right) (H.pkg.lay.entrance_m.trans inter_subset_right) H.pkg.leadm) H.mult.door_m H.mult.lead_m hc

theorem side_p {c : ℝ} (hc : c ∈ Ctc n G G.γp Q p q) : wdist N (ew s f) (inspC 0 1) (Q c) G.pp ≤ ENNReal.ofReal ((1 + n.v / 2) * (3 / 2 * n.h + n.lam' * n.T)) :=
  H.side H.pkg.cfg.norm_gp H.pkg.snapp H.pkg.doorp H.pkg.leadp (lead_F (O := G.Op) (fun z hz => ⟨H.pkg.lay.hole z (.inl (.inr hz)), by linarith [H.pkg.lay.inside z (.inl (.inr hz)), H.ok.ρ_pos]⟩) H.pkg.cfg.width_pos H.ok.ρ_pos
    (H.pkg.lay.tube_p.trans inter_subset_right) (H.pkg.lay.entrance_p.trans inter_subset_right) H.pkg.leadp) H.mult.door_p H.mult.lead_p hc

theorem mid : wdist N (ew s f) (inspC 0 1) G.pm G.pp ≤ ENNReal.ofReal ((1 + n.v / 2) * (n.lam * ((1 + n.v) * G.L))) := by
  have hv := H.ok.v_pos
  have hl := H.ok.lam_pos
  have hΛ : 0 < n.Λ⁻¹ := inv_pos.2 (by linarith [H.ok.Λ_ge])
  have tr := H.pkg.trial
  have hF : MapsTo G.γ (Icc 0 1) (inspC 0 1) := fun r hr => by
    have h1 := H.pkg.lay.depth_center _ (Metric.closedBall_subset_closedBall (by linarith) (tr.inside hr))
    exact mem_inspC (by linarith [h1.1]) (by linarith [h1.2])
  refine (C9.wdist_le tr.path hF tr.left tr.right).trans ((C9.wlen_mono (w' := fun z => (1 + n.v / 2) * n.lam * trW wB G.o G.r' z) tr.path fun r hr => ?_).trans ?_)
  · rw [mul_assoc]
    exact (H.ews_le _).trans (mul_le_mul_of_nonneg_left (H.mult.trial r hr) (by linarith))
  · rw [wlen_const_mul tr.path (by positivity), ← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + n.v / 2) * n.lam)]
    exact mul_le_mul_right tr.cheap _

/-- **The first alternative**: contacts with different labels -/
theorem active {c c' : ℝ} (hcc : c ≤ c') (hJ : Low3 n G Q c c') (h : (c ∈ Ctc n G G.γm Q p q ∧ c' ∈ Ctc n G G.γp Q p q) ∨ (c ∈ Ctc n G G.γp Q p q ∧ c' ∈ Ctc n G G.γm Q p q)) :
    QActive N s f 0 1 1 1 (n.lam * n.Λ⁻¹ / 2) n.v Q p q := by
  have hv := H.ok.v_pos
  have hv1 := H.ok.v_lt
  have hl := H.ok.lam_pos
  have hl' := H.ok.lam'_pos
  have hh := H.ok.h_pos
  have hT := H.ok.T_ge
  have hΛ : 0 < n.Λ⁻¹ := inv_pos.2 (by linarith [H.ok.Λ_ge])
  have hL := H.pkg.trial.L_ge
  have hL0 : 0 < G.L := hΛ.trans_le hL
  have hlL : n.lam * n.Λ⁻¹ ≤ n.lam * G.L := mul_le_mul_of_nonneg_left hL hl.le
  have hvl : n.v * n.lam * n.Λ⁻¹ ≤ n.v * (n.lam * G.L) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlL hv.le
  have htime := H.cross_time hcc hJ h
  have hcI : c ∈ Icc p q := h.elim (fun h => h.1.1) fun h => h.1.1
  have hcI' : c' ∈ Icc p q := h.elim (fun h => h.2.1) fun h => h.2.1
  have hcU : c ∈ Ctc n G G.γm Q p q ∪ Ctc n G G.γp Q p q := h.elim (fun h => .inl h.1) fun h => .inr h.1
  refine ⟨c, c', hcI.1, hcc, hcI'.2, fun τ hτ => ?_, ?_, ?_⟩
  · have h1 := H.stay hcU hcI'.2 hJ τ hτ
    have h2 := H.pkg.lay.hole _ h1
    have h3 := H.pkg.lay.inside _ h1
    have h4 := H.ok.ρ_pos
    exact ⟨mem_closedBall_zero_iff.2 (by linarith), mem_inspC h2.le (by linarith)⟩
  · have : 0 < n.lam * G.L := by positivity
    nlinarith
  · have key : wdist N (ew s f) (inspC 0 1) (Q c) (Q c') ≤ ENNReal.ofReal ((1 + n.v / 2) * (3 / 2 * n.h + n.lam' * n.T) + (1 + n.v / 2) * (n.lam * ((1 + n.v) * G.L)) + (1 + n.v / 2) * (3 / 2 * n.h + n.lam' * n.T)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine (C9.wdist_tri H.regN (y := G.pp)).trans (add_le_add ((C9.wdist_tri H.regN (y := G.pm)).trans (add_le_add (H.side_m h1) H.mid)) ?_)
        rw [C9.wdist_symm H.regN]; exact H.side_p h2
      · refine (C9.wdist_tri H.regN (y := G.pm)).trans (add_le_add ((C9.wdist_tri H.regN (y := G.pp)).trans (add_le_add (H.side_p h1) ?_)) ?_)
        · rw [C9.wdist_symm H.regN]; exact H.mid
        · rw [C9.wdist_symm H.regN]; exact H.side_m h2
    rw [mvf_unit]
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 := H.ok.lam'_T
    have e2 := H.ok.h_lt
    set A := n.lam * G.L with hA
    have hA0 : 0 < A := by positivity
    have e3 : 2 * (3 / 2 * n.h + n.lam' * n.T) ≤ n.v * A / 25 := by nlinarith
    have e4 : (1 - n.v) * A ≤ c' - c := by rw [hA]; linarith
    calc (1 + n.v / 2) * (3 / 2 * n.h + n.lam' * n.T) + (1 + n.v / 2) * (n.lam * ((1 + n.v) * G.L)) + (1 + n.v / 2) * (3 / 2 * n.h + n.lam' * n.T)
        = (1 + n.v / 2) * (2 * (3 / 2 * n.h + n.lam' * n.T) + (1 + n.v) * A) := by rw [hA]; ring
      _ ≤ (1 + n.v / 2) * (n.v * A / 25 + (1 + n.v) * A) := by gcongr
      _ ≤ (1 + 12 * n.v) * ((1 - n.v) * A) := by
          have h5 : (1 + n.v / 2) * (n.v / 25 + (1 + n.v)) ≤ (1 + 12 * n.v) * (1 - n.v) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h5 hA0.le]
      _ ≤ (1 + 12 * n.v) * (1 / 1) * (c' - c) := by rw [div_one, mul_one]; gcongr

/-- **Two contacts with the same label** are joined in `F` at `M`-cost `≤ a₀/64` -/
theorem join {C₀ : ℝ} (hC : C₀ ≤ n.C₀) (hcmp : Cmp M N reg C₀ (n.a₀ / 100)) {g : Space d} {α β γ : ℝ → Space d} {τα τβ : ℝ} (hg : ‖g‖ = G.s₀)
    (hS : Snap M N reg g G.s₀ n.ρ n.w₀ n.A₀ (n.lam' / 2) (2 * n.B) n.ι (n.h / (2 * n.B)) γ) (hD : Door N reg g G.s₀ n.ρ n.h n.w₀ α β τα τβ γ) {c c' : ℝ} (hc : c ∈ Ctc n G γ Q p q) (hc' : c' ∈ Ctc n G γ Q p q) :
    intDist M (inspC 0 1) (Q c) (Q c') ≤ ENNReal.ofReal (n.a₀ / 64) := by
  obtain ⟨r1, τ, hτ, h3⟩ := H.snap hS hc
  obtain ⟨r2, τ', hτ', h4⟩ := H.snap hS hc'
  have hh := H.ok.h_pos
  have ha := H.ok.a₀_pos
  have hC4 := H.ok.C₀_ge
  have hρ := H.ok.ρ_pos
  have hh' : n.h * n.C₀ ≤ n.a₀ / 8000 := by
    have h5 := H.ok.h_lt'.le
    rw [le_div_iff₀ (by positivity)] at h5
    linarith
  have h1 : n.h ≤ 1 / 8000 := by nlinarith [H.ok.a₀_le]
  have hb := ENNReal.ofReal_le_ofReal H.hB_le
  have hγ : intDist N (Metric.closedBall g (n.ρ / 4)) (γ τ) (γ τ') ≤ ENNReal.ofReal n.h := by
    have hm : MapsTo γ (Icc 0 1) (Metric.closedBall g (n.ρ / 4)) := hD.inside.mono_right (Metric.closedBall_subset_closedBall (by linarith))
    rcases le_total τ τ' with h | h
    · exact (Tkt.intDist_le_len' hD.path.curve hm hτ.1 h hτ'.2).trans ((eVariationOn.mono _ (Icc_subset_Icc hτ.1 hτ'.2)).trans hD.cost)
    · rw [Tkt.intDist_comm]
      exact (Tkt.intDist_le_len' hD.path.curve hm hτ'.1 h hτ.2).trans ((eVariationOn.mono _ (Icc_subset_Icc hτ'.1 hτ.2)).trans hD.cost)
  have htot : intDist N (Metric.closedBall g (n.ρ / 4)) (Q c) (Q c') < ENNReal.ofReal (2 * n.h) := by
    refine lt_of_le_of_lt ((Tkt.intDist_triangle _ (γ τ') _).trans (add_le_add ((Tkt.intDist_triangle _ (γ τ) _).trans (add_le_add (h3.trans hb) hγ)) ((Tkt.intDist_comm _ _).le.trans (h4.trans hb)))) ?_
    rw [← ENNReal.ofReal_add (by positivity) hh.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  obtain ⟨P, L, hP, h5, h6, h7⟩ := Tkt.exists_arc_lt htot
  have hs := H.s₀_ge
  have hs' := H.s₀_le
  have hnorm : ∀ z ∈ Metric.closedBall g (n.ρ / 4), G.s₀ - n.ρ / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ G.s₀ + n.ρ / 4 := fun z hz => by
    have h2 := abs_le.1 ((abs_norm_sub_norm_le z g).trans (mem_closedBall_iff_norm.1 hz))
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h8 := hcmp P 0 L (A7.isPath_of_arc hP) (fun r hr => mem_closedBall_zero_iff.2 (by linarith [(hnorm _ (hP.mapsTo hr)).2])) (fun z hz => ?_) (h5 ▸ r1) (h6 ▸ r2) ?_
  · rw [h5, h6, hP.len] at h8
    refine h8.trans ((add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) h7.le) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · obtain ⟨y, ⟨r, hr, rfl⟩, hy⟩ := Metric.mem_thickening_iff.1 (Metric.cthickening_subset_thickening' (by norm_num : (0 : ℝ) < 1 / 50) (by norm_num) _ hz)
    have h9 := hnorm _ (hP.mapsTo hr)
    have h10 := abs_le.1 ((abs_norm_sub_norm_le z (P r)).trans (dist_eq_norm z (P r) ▸ hy.le))
    exact mem_inspC (by linarith [h10.1, h9.1, H.ok.ρ_le]) (by linarith [h10.2, h9.2])
  · rw [hP.len]
    refine h7.le.trans ((ENNReal.ofReal_le_ofReal (by linarith : 2 * n.h ≤ 1)).trans_eq ENNReal.ofReal_one)

/-- a negative value of `f` is deep inside -/
theorem deep {z : Space d} (h : f z < 0) : ‖z‖ - G.s₀ < -(4 * n.w₀) := by
  refine (H.mult.deep z ((H.near z).1.trans_lt ?_)).1
  exact Real.exp_zero ▸ Real.exp_lt_exp.2 (mul_neg_of_pos_of_neg H.t_pos h)

/-- **The two alternatives in one realization.** -/
theorem alt {C₀ : ℝ} (hC : C₀ ≤ n.C₀) (hcmp : Cmp M N reg C₀ (n.a₀ / 100)) : QActive N s f 0 1 1 1 (n.lam * n.Λ⁻¹ / 2) n.v Q p q ∨ QSkip M f 0 1 (n.a₀ / 32) Q p q := by
  by_cases hA : QActive N s f 0 1 1 1 (n.lam * n.Λ⁻¹ / 2) n.v Q p q
  · exact .inl hA
  refine .inr ?_
  have hw := H.ok.w₀_pos
  have ha := H.ok.a₀_pos
  obtain ⟨k, σ, σ', hk, h1, h2, h3⟩ := comb (Z := {τ | τ ∈ Icc p q ∧ f (Q τ) < 0}) (J := Low3 n G Q) (H.compact_ctc G.γm) (H.compact_ctc G.γp) (fun a b a' h h1 _ τ hτ => h τ ⟨h1.trans hτ.1, hτ.2⟩)
    (fun a ha b hb hab hJ => hA (H.active hab hJ (.inl ⟨ha, hb⟩))) (fun a ha b hb hab hJ => hA (H.active hab hJ (.inr ⟨ha, hb⟩))) fun τ hτ => by
      have h1 := H.deep hτ.2
      obtain ⟨c, hc, h2, h3⟩ := H.before hτ.1 (by linarith)
      obtain ⟨c', hc', h4, h5⟩ := H.after hτ.1 (by linarith)
      exact ⟨c, c', hc, hc', h2, h4, fun r hr => (le_total r τ).elim (fun h => h3 r ⟨hr.1, h⟩) fun h => h5 r ⟨h, hr.2⟩⟩
  have hI : ∀ {γ : ℝ → Space d} {c : ℝ}, c ∈ Ctc n G γ Q p q → c ∈ Icc p q ∧ Q c ∈ inspC 0 1 ∧ 0 ≤ f (Q c) := fun {γ c} hc => by
    refine ⟨hc.1, mem_inspC (by linarith [hc.2.1, H.s₀_ge]) (by linarith [hc.2.2.1, H.s₀_le, H.w₀_le, H.ok.ρ_pos]), ?_⟩
    by_contra h
    linarith [H.deep (not_le.1 h), hc.2.1]
  refine ⟨k, σ, σ', hk, fun i => ?_, h2, ?_, fun τ hτ hno => ?_⟩
  · rcases (h1 i).2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> exact ⟨(hI h4).1.1, (h1 i).1, (hI h5).1.2, (hI h4).2.1, (hI h5).2.1⟩
  · have h4 : ∀ i, intDist M (inspC 0 1) (Q (σ i)) (Q (σ' i)) ≤ ENNReal.ofReal (n.a₀ / 64) := fun i => by
      rcases (h1 i).2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact H.join hC hcmp H.pkg.cfg.norm_gm H.pkg.snapm H.pkg.doorm h4 h5
      · exact H.join hC hcmp H.pkg.cfg.norm_gp H.pkg.snapp H.pkg.doorp h4 h5
    refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    have h5 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [mvf_unit]
    by_contra h
    obtain ⟨i, h4⟩ := h3 τ ⟨hτ, not_le.1 h⟩
    have h5 : 0 ≤ f (Q (σ i)) ∧ 0 ≤ f (Q (σ' i)) := by
      rcases (h1 i).2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> exact ⟨(hI h4).2.2, (hI h5).2.2⟩
    refine hno i ⟨lt_of_le_of_ne h4.1 fun h6 => h (h6 ▸ h5.1), lt_of_le_of_ne h4.2 fun h6 => h (h6 ▸ h5.2)⟩

end St
end ChargeContinuity.Q9
