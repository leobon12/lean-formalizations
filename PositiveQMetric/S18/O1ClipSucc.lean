import PositiveQMetric.S18.O1PortsArm
import PositiveQMetric.S18.O1AnnLocal
import PositiveQMetric.S15.CoreExcessProps
import PositiveQMetric.S11.B_23
import PositiveQMetric.S05.ShellCharging

/-!
# O1-Clip, part 1: a clipped all-arm success from a clipped core bound (deterministic)

Lemma 12.14's clipped connector, in the form the port menu needs (`O1ClipData.succ`): for a metric `D`, a cube
centre `c₀` and a scale `s`, the **clipped core** of the band `cbox c₀ (64 s) \ obox c₀ s` intersected with a
closed region `Kc` (§13's `(13.1)` with the intrinsic core excess, `S15.localCoreExcess`), bounded by `Hc` in the
unit `u`, and the middle-shell crossing bound `a·u` give the all-arm connector property of the clipped annulus with
hole inside `obox c₀ s`, outer cube `obox c₀ (64 s)` and constraint `F ⊇ Kc`, with the constant `2 + Hc/a`.

The arms are trimmed to the band (`S11.B_exists_crossing`), the core shortcut is `S15.shortcut_of_localCoreExcess`,
and the additive core cost is absorbed by the crossing bound.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

section Succ

variable {d : ℕ}

theorem o1clip_mem_cbox_iff {c x : Space d} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ cbox c r ↔ cubicalRadius (x - c) ≤ r := by
  unfold cubicalRadius
  rw [pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs, PiLp.sub_apply]
  rfl

theorem o1clip_mem_obox_iff {c x : Space d} {r : ℝ} (hr : 0 < r) :
    x ∈ obox c r ↔ cubicalRadius (x - c) < r := by
  unfold cubicalRadius
  rw [pi_norm_lt_iff hr]
  simp only [Real.norm_eq_abs, PiLp.sub_apply]
  rfl

/-- A curve between the two middle spheres has length at least the crossing bound. -/
theorem o1clip_len_ge_cross (D : ExtMetric (Space d)) {c₀ : Space d} {s m : ℝ} (hs : 0 < s)
    (hcross : MiddleShellLowerCrossing D c₀ (2 * s) m) {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hPc : ContinuousOn P (Icc a b)) (ha : cubicalRadius (P a - c₀) ≤ s)
    (hb : 64 * s ≤ cubicalRadius (P b - c₀)) : ENNReal.ofReal m ≤ D.len P a b := by
  have hf : ContinuousOn (fun t => cubicalRadius (P t - c₀)) (Icc a b) :=
    continuous_cubicalRadius.comp_continuousOn (hPc.sub continuousOn_const)
  have hivt := intermediate_value_Icc hab hf
  obtain ⟨τ₁, hτ₁, he₁⟩ := hivt (show 2 * s ∈ Icc (cubicalRadius (P a - c₀))
    (cubicalRadius (P b - c₀)) from ⟨by linarith, by linarith⟩)
  obtain ⟨τ₂, hτ₂, he₂⟩ := hivt (show 2 * (2 * s) ∈ Icc (cubicalRadius (P a - c₀))
    (cubicalRadius (P b - c₀)) from ⟨by linarith, by linarith⟩)
  have hD := hcross (P τ₁) (P τ₂) he₁ he₂
  rcases le_total τ₁ τ₂ with h12 | h21
  · refine hD.trans ((D.le_len P h12).trans ?_)
    exact curveLength_mono _ hτ₁.1 hτ₂.2
  · have hsymm : D (P τ₁, P τ₂) = D (P τ₂, P τ₁) := D.comm _ _
    rw [hsymm] at hD
    refine hD.trans ((D.le_len P h21).trans ?_)
    exact curveLength_mono _ hτ₂.1 hτ₁.2

/-- **The clipped all-arm success from the clipped core bound and the crossing bound** (deterministic). -/
theorem o1clip_allArm (D : ExtMetric (Space d)) (hval : Continuous D.val) {c₀ : Space d}
    {s u a Hc : ℝ} (hs : 0 < s) (hu : 0 < u) (ha : 0 < a) (hHc : 0 ≤ Hc)
    {Hh W F Kc : Set (Space d)} (hHh : Hh ⊆ obox c₀ s)
    (hFK : ∀ x ∈ F, x ∈ cbox c₀ (64 * s) → x ∉ obox c₀ s → x ∈ Kc) (hKW : Kc ⊆ W) (hKF : Kc ⊆ F)
    (hcross : MiddleShellLowerCrossing D c₀ (2 * s) (a * u))
    (hcore : S15.localCoreExcess (S15.localRho D Kc) Kc (cbox c₀ s) (obox c₀ (64 * s)) 1 u ≤
      ENNReal.ofReal Hc) :
    S15.AllArmAnnulus D Hh (obox c₀ (64 * s)) W F (2 + Hc / a) := by
  intro P Q a₁ b₁ a₂ b₂ hP hQ hPc hQc hPf hQf hPF hQF hPa hPb hQa hQb
  have hs64 : 0 < 64 * s := by positivity
  have hIO : closure (obox c₀ s) ⊆ obox c₀ (64 * s) := fun x hx => by
    have := closure_obox_subset_cbox c₀ s hx
    rw [o1clip_mem_cbox_iff hs.le] at this
    rw [o1clip_mem_obox_iff hs64]
    linarith
  -- trim both arms to the band
  have htrim : ∀ {R : ℝ → Space d} {e f : ℝ}, D.IsCurve R e f → ContinuousOn R (Icc e f) →
      MapsTo R (Icc e f) F → R e ∈ Hh → R f ∉ obox c₀ (64 * s) →
      ∃ e' f', e ≤ e' ∧ e' ≤ f' ∧ f' ≤ f ∧ MapsTo R (Icc e' f') Kc ∧ R e' ∈ cbox c₀ s ∧
        R f' ∉ obox c₀ (64 * s) := by
    intro R e f hR hRc hRF hRe hRf
    obtain ⟨e', f', he, hef, hf, hfe, hff, hband⟩ := S11.B_exists_crossing hR.1 hRc
      (HigherDimLFPP.DGZ.isOpen_obox c₀ s) (HigherDimLFPP.DGZ.isOpen_obox c₀ (64 * s)) hIO
      (hHh hRe) hRf
    refine ⟨e', f', he, hef, hf, fun t ht => ?_, closure_obox_subset_cbox c₀ s hfe.1,
      not_mem_obox_of_frontier hff⟩
    have hbt := hband ht
    exact hFK _ (hRF ⟨he.trans ht.1, ht.2.trans hf⟩)
      (closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox _ _) (by
        simp only [cbox, ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp
          (PiLp.continuous_ofLp 2 _) |>.sub continuous_const |>.abs) continuous_const) hbt.1) hbt.2
  obtain ⟨e₁, f₁, he₁, hef₁, hf₁, hK₁, hs₁, ho₁⟩ := htrim hP hPc hPF hPa hPb
  obtain ⟨e₂, f₂, he₂, hef₂, hf₂, hK₂, hs₂, ho₂⟩ := htrim hQ hQc hQF hQa hQb
  have hP' : D.IsCurve P e₁ f₁ := ⟨hef₁, hP.2.mono (Icc_subset_Icc he₁ hf₁)⟩
  have hQ' : D.IsCurve Q e₂ f₂ := ⟨hef₂, hQ.2.mono (Icc_subset_Icc he₂ hf₂)⟩
  have hL₁le : D.len P e₁ f₁ ≤ D.len P a₁ b₁ := curveLength_mono _ he₁ hf₁
  have hL₂le : D.len Q e₂ f₂ ≤ D.len Q a₂ b₂ := curveLength_mono _ he₂ hf₂
  have hfin₁ : D.len P e₁ f₁ < ∞ := hL₁le.trans_lt hPf
  have hfin₂ : D.len Q e₂ f₂ < ∞ := hL₂le.trans_lt hQf
  have hshort := S15.shortcut_of_localCoreExcess D hval (subset_refl Kc) (ε := 1) hu hP' hQ' hfin₁
    hfin₂ hK₁ hK₂ hs₁ ho₁ hs₂ ho₂
  -- the crossing lower bounds
  have hcr : ∀ {R : ℝ → Space d} {e f : ℝ}, e ≤ f → ContinuousOn R (Icc e f) → R e ∈ cbox c₀ s →
      R f ∉ obox c₀ (64 * s) → ENNReal.ofReal (a * u) ≤ D.len R e f := by
    intro R e f hef hRc he hf
    refine o1clip_len_ge_cross D hs hcross hef hRc ((o1clip_mem_cbox_iff hs.le).1 he) ?_
    rw [o1clip_mem_obox_iff hs64] at hf
    linarith
  have hc₁ := hcr hef₁ (hPc.mono (Icc_subset_Icc he₁ hf₁)) hs₁ ho₁
  have hc₂ := hcr hef₂ (hQc.mono (Icc_subset_Icc he₂ hf₂)) hs₂ ho₂
  set L : ℝ≥0∞ := D.len P e₁ f₁ + D.len Q e₂ f₂ with hLdef
  have hau : 0 < a * u := mul_pos ha hu
  have hL0 : L ≠ 0 := by
    intro h0
    have : ENNReal.ofReal (a * u) ≤ 0 := by
      calc ENNReal.ofReal (a * u) ≤ D.len P e₁ f₁ := hc₁
        _ ≤ L := le_self_add
        _ = 0 := h0
    exact (ENNReal.ofReal_pos.2 hau).ne' (le_antisymm this bot_le)
  have hLtop : L ≠ ∞ := ENNReal.add_ne_top.2 ⟨hfin₁.ne, hfin₂.ne⟩
  have hcore' : ENNReal.ofReal u * S15.localCoreExcess (S15.localRho D Kc) Kc (cbox c₀ s)
      (obox c₀ (64 * s)) 1 u ≤ ENNReal.ofReal (Hc / a) * L := by
    calc _ ≤ ENNReal.ofReal u * ENNReal.ofReal Hc := by gcongr
      _ = ENNReal.ofReal (Hc / a) * ENNReal.ofReal (a * u) := by
          rw [← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul (div_nonneg hHc ha.le)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal (Hc / a) * L := by gcongr; exact hc₁.trans le_self_add
  have hlt : (⨅ (t : Icc e₁ f₁) (t' : Icc e₂ f₂),
      internalEDist (D.pt '' Kc) (D.pt (P t)) (D.pt (Q t'))) <
        ENNReal.ofReal (2 + Hc / a) * L := by
    calc _ ≤ ENNReal.ofReal 1 * L + ENNReal.ofReal u * S15.localCoreExcess (S15.localRho D Kc) Kc
            (cbox c₀ s) (obox c₀ (64 * s)) 1 u := hshort
      _ ≤ ENNReal.ofReal 1 * L + ENNReal.ofReal (Hc / a) * L := by gcongr
      _ = ENNReal.ofReal (1 + Hc / a) * L := by
          rw [← add_mul, ← ENNReal.ofReal_add zero_le_one (div_nonneg hHc ha.le)]
      _ < ENNReal.ofReal (2 + Hc / a) * L := by
          exact ENNReal.mul_lt_mul_left hL0 hLtop
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  obtain ⟨t, ht⟩ := iInf_lt_iff.1 hlt
  obtain ⟨t', ht'⟩ := iInf_lt_iff.1 ht
  have hPt : P t ∈ Kc := hK₁ t.2
  have hQt : Q t' ∈ Kc := hK₂ t'.2
  have hint : D.internal Kc (⟨P t, hPt⟩, ⟨Q t', hQt⟩) < ENNReal.ofReal (2 + Hc / a) * L := ht'
  obtain ⟨γ, e, f, hγ, hγK, hγe, hγf, hγlen⟩ := exists_constrained_curve_lt D Kc _ hint
  refine ⟨t, Icc_subset_Icc he₁ hf₁ t.2, t', Icc_subset_Icc he₂ hf₂ t'.2, γ, e, f, hγ,
    fun x hx => ⟨hKW (hγK hx), hKF (hγK hx)⟩, hγe, hγf, ?_⟩
  refine hγlen.le.trans ?_
  gcongr
  exact add_le_add hL₁le hL₂le

end Succ

end PositiveQMetric

#print axioms PositiveQMetric.o1clip_allArm
