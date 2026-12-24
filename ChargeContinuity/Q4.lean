import ChargeContinuity.Q4Det
import ChargeContinuity.SkelQ
import ChargeContinuity.D1All
import ChargeContinuity.D2

/-!
# Entrances, exterior paths, leads

`main_of`: from the statements of `StD1`, `StD2`, `StD3` and `StB7`. `main`: only `StD3` is a hypothesis.

**Order of the constants**: `Λ₀ → (δ₁,H₁,k₁)` (points of `StD2` near a contact, so `g_±`) `→ (δ₂,H₂,k₂)` (points of `StD3`(a) in the cones at `g_±`) `→ J`, `ρ = 2^{-J}`: all thresholds are met and the exterior cost is `< c₁` `→ T = Φ(Λ) = A₀ + Φ₃(A₁Λ)`.
Only the event for `s` is used. Regular at `t` with half of the margin follows from `|t-s| ≤ 1/T`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.Q4
open A1 (InT)

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- half of the margin serves the neighbouring parameter -/
theorem reg2_of {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t s δ H k T : ℝ} {v : Space d} (h : RegPt φ g (chg χ s) δ H k v) (hδ : 0 < δ) (hts : |chg χ t - chg χ s| ≤ δ / 2) (h1 : 2 / δ ≤ T) (h2 : H ≤ T) (h3 : k ≤ T) : Reg2 φ g χ t s T v := by
  have hT : T⁻¹ ≤ δ / 2 := by rw [← inv_div]; exact inv_anti₀ (by positivity) h1
  refine ⟨fun j hj => ?_, h.mono (by linarith) h2 h3⟩
  have h4 := h j (h3.trans hj)
  have h5 : (0 : ℝ) ≤ j * Real.log 2 := by positivity
  have h6 : (chg χ s - δ) * (j * Real.log 2) ≤ (chg χ t - T⁻¹) * (j * Real.log 2) := mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hts).1]) h5
  linarith

/-- `1/w₀` -/
theorem inv_width {Λ ρ : ℝ} (hΛ : 1 ≤ Λ) (hρ : 0 < ρ) : 1 / (Q3.width Λ⁻¹ Λ⁻¹ ρ / 16) ≤ 640 * (Λ + 1 / ρ) := by
  have h1 : 1 / (Λ + 1 / ρ) ≤ min Λ⁻¹ (min Λ⁻¹ ρ) := by
    have h2 : 0 < 1 / ρ := by positivity
    have h3 : 1 / (Λ + 1 / ρ) ≤ Λ⁻¹ := by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
    have h4 : 1 / (Λ + 1 / ρ) ≤ ρ := by rw [div_le_iff₀ (by linarith), mul_add, mul_one_div_cancel hρ.ne']; nlinarith
    exact le_min h3 (le_min h3 h4)
  have h5 : 0 < 1 / (Λ + 1 / ρ) := by positivity
  calc 1 / (Q3.width Λ⁻¹ Λ⁻¹ ρ / 16) = 640 * (1 / min Λ⁻¹ (min Λ⁻¹ ρ)) := by rw [Q3.width]; field_simp; norm_num
    _ ≤ 640 * (1 / (1 / (Λ + 1 / ρ))) := by gcongr
    _ = _ := by rw [one_div_one_div]

/-- the cost of the tube part of a lead, from `StD3`(b) for a route of speed `12` and the width `w₀` of the tube -/
theorem tube_cost {φ : PinDensity (Space d)} {g : Distr d} {q N δ₂ H₂ k₂ Λ ρ : ℝ} {u v : Space d} {m : ℝ → ℝ≥0∞} {Φ : ℝ → ℝ} (hΦ : InT Φ) (hN : 1 ≤ N) (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) (hH₂ : 0 ≤ H₂) (hk₂ : 0 ≤ k₂) (hΛ : 1 ≤ Λ) (hρ : 0 < ρ)
    (h : ∀ {δ H k₀ w₀ : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → 0 < w₀ → RegPt φ g q δ H k₀ u → RegPt φ g q δ H k₀ v → m w₀ ≤ ENNReal.ofReal (Φ (N + k₀ + |H| + 1 / δ + 1 / w₀ + 12)))
    (hu : RegPt φ g q δ₂ H₂ k₂ u) (hv : RegPt φ g q Λ⁻¹ Λ Λ v) : m (Q3.width Λ⁻¹ Λ⁻¹ ρ / 16) ≤ ENNReal.ofReal (Φ ((N + k₂ + H₂ + 1 / δ₂ + 640 / ρ + 655) * Λ)) := by
  have hΛ1 : 0 < Λ := by linarith
  have hw0 : 0 < Q3.width Λ⁻¹ Λ⁻¹ ρ / 16 := div_pos (Q3.width_pos (inv_pos.2 hΛ1) (inv_pos.2 hΛ1) hρ) (by norm_num)
  have hδ : 0 < 1 / δ₂ + Λ := by positivity
  have hδa : 1 / (1 / δ₂ + Λ) ≤ δ₂ := by rw [div_le_iff₀ hδ, mul_add, mul_one_div_cancel hδ₂.ne']; linarith [mul_pos hδ₂ hΛ1]
  have hδb : 1 / (1 / δ₂ + Λ) ≤ Λ⁻¹ := by rw [one_div]; exact inv_anti₀ hΛ1 (by linarith [one_div_pos.2 hδ₂])
  refine (h (H := H₂ + Λ) (k₀ := k₂ + Λ) (one_div_pos.2 hδ) (hδa.trans hδ₂1) (add_nonneg hk₂ hΛ1.le) hw0 (hu.mono hδa (by linarith) (by linarith)) (hv.mono hδb (by linarith) (by linarith))).trans (ENNReal.ofReal_le_ofReal (hΦ.le_of_le ?_ ?_))
  · rw [one_div_one_div]
    linarith [abs_nonneg (H₂ + Λ), one_div_pos.2 hw0]
  · rw [one_div_one_div, abs_of_nonneg (by linarith)]
    have h5 := inv_width hΛ hρ
    have h6 : 640 * (Λ + 1 / ρ) = 640 * Λ + 640 / ρ := by ring
    have h7 : (N + k₂ + H₂ + 1 / δ₂ + 640 / ρ + 12) * 1 ≤ (N + k₂ + H₂ + 1 / δ₂ + 640 / ρ + 12) * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    have h8 : (N + k₂ + H₂ + 1 / δ₂ + 640 / ρ + 655) * Λ = (N + k₂ + H₂ + 1 / δ₂ + 640 / ρ + 12) * Λ + 643 * Λ := by ring
    linarith

theorem main_of (hd : 2 ≤ d) (h7 : StB7 d K) (hD1 : StD1 d) (hD2 : StD2 d) (hD3 : StD3 d) : StQ4 K := by
  obtain ⟨p₁, p₁', hp₁, hp₁', hD1⟩ := hD1 K
  obtain ⟨p₂, p₂', hp₂, hp₂', hD2⟩ := hD2 K
  obtain ⟨p₃, p₃', hp₃, hp₃', hD3⟩ := hD3 K
  refine ⟨min p₁ (min p₂ p₃), min p₁' (min p₂' p₃'), by positivity, by positivity, fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ _ p' a₁ Λ₀ cE hp' ha₁ hΛ₀ hcE => ?_⟩⟩
  have hW1 : IsWork K χ D a b β θ R p₁ p₁' := hW.mono (min_le_left _ _) (min_le_left _ _)
  have hW2 : IsWork K χ D a b β θ R p₂ p₂' := hW.mono ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _))
  have hW3 : IsWork K χ D a b β θ R p₃ p₃' := hW.mono ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have hapos := hW.pos
  have hb : 0 < b := hapos.trans_le hW.le
  set Λχ : ℝ := |χ a| + √(2 * d) * (b - a) with hΛχ
  have hΛχ0 : 0 ≤ Λχ := add_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 hW.le))
  have hχ : ∀ t ∈ Icc a b, |χ t| ≤ Λχ := fun t ht => ((hW.data t ht).isPar h7 hd hW.fam hW.pos).chi t rfl
  obtain ⟨b₁, c₁, _, hc₁, _, hD1⟩ := hD1 a b Λχ
  obtain ⟨C₁, g₁, Φ₁, hC₁, hg₁, hΦ₁, hD1⟩ := hD1 χ D β θ R hW1 hχ (.pin (pinA d)) φ 2 0 1 two_pos le_rfl one_pos
  obtain ⟨δs, _, hδs, hδs1, _, hD2⟩ := hD2 χ D a b β θ R hW2
  obtain ⟨C₂, g₂, Φ₂, hC₂, hg₂, hΦ₂, hD2⟩ := hD2 (.pin (pinA d)) φ 2 two_pos
  obtain ⟨c₃, hc₃, hc₃1, hD3⟩ := hD3 χ D a b β θ R hW3
  obtain ⟨C₃, g₃, Φ₃, hC₃, hg₃, hΦ₃, hD3⟩ := hD3 (.pin (pinA d)) φ 2 two_pos
  -- the probability
  obtain ⟨N₁, hN₁⟩ := exists_N hC₁ hg₁ (show 0 < p' / 3 by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_N hC₂ hg₂ (show 0 < p' / 3 by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_N hC₃ hg₃ (show 0 < p' / 3 by positivity)
  obtain ⟨N, hN, hNN₁, hNN₂, hNN₃⟩ : ∃ N, 1 ≤ N ∧ N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N :=
    ⟨max 1 (max N₁ (max N₂ N₃)), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  -- the data of the points
  have hΛ0 : 0 < Λ₀ := by linarith
  set δ₀ : ℝ := Λ₀⁻¹ with hδ₀
  have hδ₀0 : 0 < δ₀ := inv_pos.2 hΛ0
  have hδ₀1 : δ₀ ≤ 1 := inv_le_one_of_one_le₀ hΛ₀
  set δ₁ : ℝ := min δ₀ δs / 2 with hδ₁
  have hδ₁0 : 0 < δ₁ := half_pos (lt_min hδ₀0 hδs)
  have hδ₁₀ : δ₁ ≤ δ₀ := by linarith [min_le_left δ₀ δs, lt_min hδ₀0 hδs]
  set H₁ : ℝ := Λ₀ + C₂ with hH₁
  have hz2 : 1 ≤ 1 / δ₀ + 2816 := by linarith [one_div_pos.2 hδ₀0]
  set k₁ : ℝ := C₂ * (N + Λ₀) + Φ₂ (1 / δ₀ + 2816) with hk₁
  have hk₁0 : 0 ≤ k₁ := add_nonneg (by positivity) (hΦ₂.pos hz2).le
  have hz3 : 1 ≤ 1 / δ₁ + 1 / (1 / 256) := by norm_num; linarith [inv_pos.2 hδ₁0]
  set k₃ : ℝ := C₃ * (N + k₁) + Φ₃ (1 / δ₁ + 1 / (1 / 256)) with hk₃
  have hk₃0 : 0 ≤ k₃ := add_nonneg (by positivity) (hΦ₃.pos hz3).le
  set δ₂ : ℝ := c₃ * δ₁ with hδ₂
  have hδ₂0 : 0 < δ₂ := mul_pos hc₃ hδ₁0
  have hδ₂₁ : δ₂ ≤ δ₁ := mul_le_of_le_one_left hδ₁0.le hc₃1.le
  set H₂ : ℝ := H₁ + C₃ with hH₂
  have hH₂0 : 0 ≤ H₂ := by positivity
  set k₂ : ℝ := Λ₀ + k₁ + k₃ with hk₂
  have hk₂0 : 0 ≤ k₂ := by positivity
  obtain ⟨c₂, hc₂, hq⟩ := D2.chg_close (b := b) (L := √(2 * d)) hapos hχ (h7 hd χ D hW.fam).1 (Real.sqrt_nonneg _) hΛχ0 (half_pos hδ₂0)
  -- the costs and the scale
  set A : ℝ := Φ₃ (1 / (1 / 256)) * Real.exp (b * H₁) with hA
  have hA0 : 0 ≤ A := mul_nonneg (hΦ₃.pos (by norm_num)).le (Real.exp_pos _).le
  set S : ℝ := ∑' n : ℕ, Real.exp (-(δ₂ * n)) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => (Real.exp_pos _).le
  obtain ⟨J, hJB, hJm, hJc⟩ := exists_J (m₀ := min (1 / 100) (a₁ / 100)) (B := k₂ + (C₁ * (N + k₂) + Φ₁ (1 / δ₂))) (r := c₁ * δ₂) (r' := δ₂) (A := C₁ * Real.exp (b * H₂)) (A' := A * S) (lt_min (by norm_num) (by positivity)) (by positivity) hδ₂0 hcE
  have hρ := msh_pos J
  have hJ1 : msh J ≤ 1 / 100 := hJm.trans (min_le_left _ _)
  have hzJ : 1 ≤ 1 / δ₂ := (one_le_div hδ₂0).2 (by linarith)
  have hJ2 : 0 ≤ C₁ * (N + k₂) + Φ₁ (1 / δ₂) := add_nonneg (by positivity) (hΦ₁.pos hzJ).le
  set A₁ : ℝ := N + k₂ + H₂ + 1 / δ₂ + 640 / msh J + 655 with hA₁
  have p1 : 0 < 1 / δ₂ := by positivity
  have p2 : 0 < 640 / msh J := by positivity
  have hA₁1 : 1 ≤ A₁ := by linarith
  set A₀ : ℝ := 2 / δ₂ + H₂ + k₂ + 1 / c₂ + 1 / msh (J + 5) + A * S + 1 with hA₀
  have p3 : 0 < 2 / δ₂ := by positivity
  have p4 : 0 < 1 / c₂ := by positivity
  have p5 : 0 < 1 / msh (J + 5) := one_div_pos.2 (msh_pos _)
  have p6 : 0 ≤ A * S := mul_nonneg hA0 hS0
  have hA₀1 : 1 ≤ A₀ := by linarith
  refine ⟨msh J, fun x => A₀ + Φ₃ (A₁ * x), hρ, hJ1, hJm.trans (min_le_right _ _), (InT.const hA₀1).add (hΦ₃.comp (InT.id.const_mul hA₁1)), fun Λ hΛ t ht s hs hts {Ω _ P} W => ?_⟩
  have hs0 : 0 < s := hapos.trans_le hs.1
  have hcT : 0 < Φ₃ (A₁ * Λ) := hΦ₃.pos (one_le_mul_of_one_le_of_one_le hA₁1 hΛ)
  set T : ℝ := A₀ + Φ₃ (A₁ * Λ) with hT
  have hT0 : 0 < T := by linarith
  have := W.isProbabilityMeasure
  have hreg : ∀ᵐ ω ∂P, Tkt.Reg (D s (nf W (.pin (pinA d)) ω)).toExtMetric := A7.ae_reg (hW.fam s hs0) P (nf W (.pin (pinA d))) (A4.isAdmissible_pinF (pinA d) 0 one_pos (ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd W).field))
  have E := (((hD1 W s hs N hN).le (hN₁ N hNN₁)).and (((hD2 W s hs N hN).le (hN₂ N hNN₂)).and ((hD3 W s hs N hN).le (hN₃ N hNN₃)) (by positivity) (by positivity)) (by positivity) (by positivity)).le (show p' / 3 + (p' / 3 + p' / 3) ≤ p' by linarith)
  refine E.of_ae (hreg.mono fun ω hreg ⟨e1, ⟨_, e2⟩, e3, e4⟩ => ?_)
  have hclose : |chg χ t - chg χ s| ≤ δ₂ / 2 := hq s hs t ht (hts.trans (by rw [← one_div_one_div c₂, one_div (1 / c₂)]; exact inv_anti₀ p4 (by linarith)))
  have hball : ∀ {v : Space d}, ‖v‖ ≤ 2 → v ∈ Metric.closedBall (0 : Space d) 2 := fun h => mem_closedBall_zero_iff.2 h
  have e8 : msh (J + 8) = msh J / 256 := by rw [msh_add]; norm_num [msh]; ring
  have hsb : ∀ {H : ℝ}, 0 ≤ H → s * H ≤ b * H := fun h => mul_le_mul_of_nonneg_right hs.2 h
  refine det (M := (D s (nf W (.pin (pinA d)) ω)).toExtMetric) (Rx := Reg2 φ (nf W (.pin (pinA d)) ω) χ t s Λ₀) (Rp := Reg2 φ (nf W (.pin (pinA d)) ω) χ t s Λ) (V := RegPt φ (nf W (.pin (pinA d)) ω) (chg χ s) δ₁ H₁ k₁)
    (Good := RegPt φ (nf W (.pin (pinA d)) ω) (chg χ s) δ₂ H₂ k₂) (c := C₁ * Real.exp (b * H₂) * Real.exp (-(c₁ * δ₂ * J))) (cT := Φ₃ (A₁ * Λ)) (a := fun j => A * Real.exp (-(δ₂ * j))) hreg hJ1
    (fun x hx hxr q hq hqx ϑ hϑ => ?_) (fun v hv => hv.2.mono (hδ₂₁.trans hδ₁₀) (by linarith) (by linarith)) (fun v hv => hv.mono hδ₂₁ (by linarith) (by linarith))
    (fun v hv => reg2_of hv hδ₂0 hclose (by linarith) (by linarith) (by linarith)) (fun p q hp hq' hp' hq'' hpq => ?_) (fun v hv hv' e he => ?_) (fun p hp σ h1 h2 h3 h4 => ?_)
    (by positivity) hcT.le (fun n => by positivity) (fun j => (tail hδ₂0 j).1) (by rw [(tail hδ₂0 J).2]; linarith) ?_ hT0 ?_
  · exact e2 Λ₀⁻¹ Λ₀ Λ₀ 2816 hδ₀0 hδ₀1 hΛ0.le (by norm_num) (J + 8) (by push_cast; linarith) x (hball (by linarith)) hxr.2 q (hball hq) (by rw [e8]; linarith) ϑ hϑ
  · refine (e1.join δ₂ H₂ k₂ hδ₂0 (by linarith) hk₂0 (J + 6) (by push_cast; linarith) p (hball hp) q (hball hq') hp' hq'' hpq).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc C₁, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le
    have := hsb hH₂0
    have h5 : 0 ≤ c₁ * δ₂ * 6 := by positivity
    push_cast; linarith
  · obtain ⟨y, hy⟩ := e3 δ₁ H₁ k₁ (1 / 256) hδ₁0 (by linarith) hk₁0 (by norm_num) (by norm_num) v (hball hv) hv' e he
    refine ⟨y, fun j hj => ?_⟩
    have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
    obtain ⟨g1, g2, _, g4⟩ := hy j (by linarith)
    refine ⟨g1, g2.mono le_rfl le_rfl (by linarith), (g4 (j + 1) j.le_succ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    change _ ≤ A * Real.exp (-(δ₂ * j))
    rw [hA, mul_assoc (Φ₃ _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hΦ₃.pos (by norm_num)).le
    have := hsb (show 0 ≤ H₁ by positivity)
    linarith
  · exact tube_cost hΦ₃ hN hδ₂0 (by linarith) hH₂0 hk₂0 hΛ hρ (m := fun w => intDist (D s (nf W (.pin (pinA d)) ω)).toExtMetric (Metric.cthickening w (σ '' Icc 0 1)) (σ 0) (σ 1)) (fun f1 f2 f3 f4 f5 f6 => e4 _ _ _ 12 _ f1 f2 f3 (by norm_num) f4 σ h1 h2 f5 f6) h3 (by rw [h4]; exact hp.2)
  · rw [(tail hδ₂0 (J + 5)).2]
    have h5 : Real.exp (-(δ₂ * ((J + 5 : ℕ) : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h6 := mul_le_of_le_one_right p6 h5
    linarith
  · rw [← one_div_one_div (msh (J + 5)), one_div (1 / msh (J + 5))]
    exact inv_anti₀ p5 (by linarith)

/-- **`StQ4`.** `StD3` is the only hypothesis. -/
theorem main (hd : 2 ≤ d) (hD3 : StD3 d) : StQ4 K :=
  main_of hd (B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))) (D1.closed hd) (D2.main hd) hD3

end ChargeContinuity.Q4
