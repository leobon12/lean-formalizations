import ConformalDimension.Radial.PB11Events

/-!
# Proposition B10.1: absence of many thin bands (packet PB11)

**Main result.** `thinBand (hS : RadialSetting d ξ Q a γ D L) (hMB : MarksBufferedStatement d ξ a γ L)
(hEnv : EnvelopeStatement d ξ a γ L) : ThinBandStatement d ξ a γ L` (blueprint B Proposition B10.1, uniform in `R₀`
and in deterministic perturbations `|f| ≤ L_f`).

**Route** (blueprint B §B10 with one simplification). Put `K₀ = log(1/α)`, `h = K₀/ξ`, `c₀ = ξ⁻¹ log R₀`; the scale
`R_j = R₀α^j` sits at `û_j = c₀ − jh`, with `u_j^{±} = û_j ± 2εh`, `u_j^{±±} = û_j ± 3εh` (`uPt`), `ε = min(ζ/4, 1/12)`.
A scale is *good* if (i) `R(u_j^{±}) ≤ e^{εK₀}`, (ii) both paddings have physical duration `≥ c_E + 7`, (iii) the
marks are `≤ e^{εK₀}` on `t(I_j)`. At a good scale a thin band forces `t(u_j^+) − t(u_j^-) ≥ T_{K₀} :=
c₂ e^{(ζ − 2ε)K₀} − (2(c_E + 7) + 1)` (`scale_duration_ge`, from `thinBand_scale_bound`): the blueprint's detour through
`Y_u ≤ r_{K₀}` and (4.12) is replaced by counting the cells of the window directly (each contributing cell has
`U_k ≤ Λ²e^{2εK₀}Δ_j`, and `(b₂ − b₁)R_j ≤ Σ U_k`). If `≥ δn` scales are thin, then (`cover_of_good`) either the whole
range `[û_n + 3εh, û_0 + 3εh]` is longer than `L₁nK₀`, or `≥ δn/8` scales fail (i) at `u^-` or at `u^+`, or (with the
range short) `≥ δn/8` scales fail (ii) on the left or on the right, or `≥ δn/4` scales fail (iii); otherwise `> δn/4`
good thin scales would need total duration `> (δn/4)T_{K₀} > L₁nK₀`. Each event has probability `≤ C e^{−BnK₀} =
Cα^{Bn}` (`PB11Events`), for `K₀` large (`PB11Asymp`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB11

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **One good thin scale has a long window** (per environment `ω`): under the almost-sure data of `ω` (good set,
(M3) link, Weyl comparison, envelope geometry), if scale `j` is good and `M = Dm ω f` has a thin band there, then
`t(u_j^+) − t(u_j^-) ≥ c₂ e^{(ζ − 2ε)K₀} − (2(c_E + 7) + 1)`, `c₂ = (b₂ − b₁)/(Λ²C₀)`. -/
theorem scale_duration_ge [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (ha : 0 < a) {M D'' : ContMetric d} (hM : M.IsLength) [ProperSpace M.Space] (hD'' : D''.IsLength)
    {ω : envSpace d} (hJ : 0 < jInt ξ ω 0) {Λ : ℝ} (hΛ : 0 < Λ)
    (hw : ∀ x y, jInt ξ ω 0 * M.1 (x, y) ≤ Λ * D''.1 (x, y) ∧ D''.1 (x, y) ≤ Λ * (jInt ξ ω 0 * M.1 (x, y)))
    (hmk : ∀ t, Marks.envMark L a γ ξ t ω =
      Marks.cellMark D'' (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t))
    {cE : ℝ}
    (hpert : ∀ u : ℝ, (∀ q : Rd d, Real.exp (tClock ξ a ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤ ENNReal.ofReal Λ * envR L a γ ξ ω u * ENNReal.ofReal (M.1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * u)) * envR L a γ ξ ω u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ a ω u - cE)) ⊆ Hull.hullClosed M 0 ρ))
    {α K ε ζ b₁ b₂ C₀ R₀ : ℝ} (hα : 0 < α) (hαK : α = Real.exp (-K)) (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (hC₀ : 0 < C₀) (hR₀ : 0 < R₀)
    (hK1 : Λ ≤ b₁ * Real.exp (ε * K)) (hK2 : Λ * b₂ ≤ Real.exp (ε * K)) {j : ℕ}
    (henvm : ¬ ENNReal.ofReal (Real.exp (ε * K)) <
      envR L a γ ξ ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(2 * ε)) j))
    (henvp : ¬ ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j))
    (hpadL : ¬ tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε) + ε) j) -
      tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j) < cE + 7)
    (hpadR : ¬ tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε + ε) j) -
      tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j) < cE + 7)
    (hmarks : ¬ ∃ u ∈ Icc (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j) (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) j),
      ENNReal.ofReal (Real.exp (ε * K)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω)
    (hthin : IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ)) :
    (b₂ - b₁) / (Λ ^ 2 * C₀) * Real.exp ((ζ - 2 * ε) * K) - (2 * (cE + 7) + 1) ≤
      tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j) -
        tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(2 * ε)) j) := by
  set c₀ := Real.log R₀ / ξ with hc₀
  set h := K / ξ with hh
  set R := Hull.rScale α R₀ (j : ℤ) with hRdef
  set Eε := Real.exp (ε * K) with hEε
  have hR : 0 < R := Hull.rScale_pos hα hR₀ _
  have hRexp : R = Real.exp (Real.log R₀ - j * K) := by
    rw [hRdef, Hull.rScale, Real.exp_sub, Real.exp_log hR₀, hαK, ← Real.exp_mul, Int.cast_natCast,
      div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  have hξu : ∀ s : ℝ, ξ * uPt c₀ h s j = Real.log R₀ - j * K + s * K := by
    intro s; simp only [uPt, hc₀, hh]; field_simp
  have hum : Real.exp (ξ * uPt c₀ h (-(2 * ε)) j) * Eε ^ 2 = R := by
    rw [hξu, hEε, hRexp, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hup : Real.exp (ξ * uPt c₀ h (2 * ε) j) = R * Eε ^ 2 := by
    rw [hξu, hEε, hRexp, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e1 : uPt c₀ h (-(3 * ε) + ε) j = uPt c₀ h (-(2 * ε)) j := by simp only [uPt]; ring
  have e2 : uPt c₀ h (2 * ε + ε) j = uPt c₀ h (3 * ε) j := by simp only [uPt]; ring
  rw [e1] at hpadL
  rw [e2] at hpadR
  have hmain := thinBand_scale_bound hd hM hD'' hJ hΛ (fun x y => (hw x y).1) (fun x y => (hw x y).2) hmk
    (τ := tClock ξ a ω) (σ := uClock ξ a ω) (tClock_uClock hξ ha ω) (fun u t => tClock_le_iff hξ ha ω)
    (fun u t => le_tClock_iff hξ ha ω) hpert (R := R) (Δ := C₀ * α ^ ζ * R) (Eε := Eε)
    (um2 := uPt c₀ h (-(3 * ε)) j) (um := uPt c₀ h (-(2 * ε)) j) (up := uPt c₀ h (2 * ε) j)
    (up2 := uPt c₀ h (3 * ε) j) hR hb₁ hb (by positivity) (Real.exp_pos _) hum hup hK1 hK2
    (not_lt.1 henvm) (not_lt.1 henvp) (by linarith [not_lt.1 hpadL]) (by linarith [not_lt.1 hpadR])
    (fun u h1 h2 => not_lt.1 fun hlt => hmarks ⟨u, ⟨h1, h2⟩, hlt⟩) hthin
  -- from `(b₂ − b₁)R ≤ (X + c)Λ²E_ε²C₀α^ζR` to the duration bound
  set X := tClock ξ a ω (uPt c₀ h (2 * ε) j) - tClock ξ a ω (uPt c₀ h (-(2 * ε)) j) with hX
  set V := Λ ^ 2 * Eε ^ 2 * C₀ * α ^ ζ with hV
  have hV0 : 0 < V := by positivity
  have h1 : (b₂ - b₁) ≤ (X + (2 * (cE + 7) + 1)) * V := by
    have h2 : (b₂ - b₁) * R ≤ ((X + (2 * (cE + 7) + 1)) * V) * R := by
      calc (b₂ - b₁) * R ≤ (X + 2 * (cE + 7) + 1) * (Λ ^ 2 * Eε ^ 2 * (C₀ * α ^ ζ * R)) := hmain
        _ = ((X + (2 * (cE + 7) + 1)) * V) * R := by rw [hV]; ring
    exact le_of_mul_le_mul_right h2 hR
  have hαζ : α ^ ζ = Real.exp (-(K * ζ)) := by rw [hαK, ← Real.exp_mul]; ring_nf
  have hAV : (b₂ - b₁) / (Λ ^ 2 * C₀) * Real.exp ((ζ - 2 * ε) * K) * V = b₂ - b₁ := by
    have e3 : Real.exp ((ζ - 2 * ε) * K) * (Eε ^ 2 * α ^ ζ) = 1 := by
      rw [hαζ, hEε, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1; ring
    have hΛC : Λ ^ 2 * C₀ ≠ 0 := by positivity
    calc (b₂ - b₁) / (Λ ^ 2 * C₀) * Real.exp ((ζ - 2 * ε) * K) * V
        = (b₂ - b₁) / (Λ ^ 2 * C₀) * (Λ ^ 2 * C₀) * (Real.exp ((ζ - 2 * ε) * K) * (Eε ^ 2 * α ^ ζ)) := by
          rw [hV]; ring
      _ = b₂ - b₁ := by rw [e3, mul_one, div_mul_cancel₀ _ hΛC]
  have h3 : (b₂ - b₁) / (Λ ^ 2 * C₀) * Real.exp ((ζ - 2 * ε) * K) ≤ X + (2 * (cE + 7) + 1) := by
    refine le_of_mul_le_mul_right ?_ hV0
    rw [hAV]; exact h1
  linarith

open Classical in
/-- **The covering** (per environment `ω` with the almost-sure data): if at least `δn` of the scales `j < n` carry a
thin band of `M = Dm ω f`, then one of the six failure events of `PB11Events` occurs at `ω`: the range is long, or
`≥ δn/8` envelope failures at `u^-` (resp. `u^+`), or (range short and) `≥ δn/8` short left (resp. right) paddings,
or `≥ δn/4` mark exceedances. Otherwise more than `δn/4` scales are good and thin, and their windows (disjoint, inside
the range) would have total duration `> (δn/4)T_{K₀} > L₁nK₀ ≥` the duration of the range. -/
theorem cover_of_good [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (ha : 0 < a) {M D'' : ContMetric d} (hM : M.IsLength) [ProperSpace M.Space] (hD'' : D''.IsLength)
    {ω : envSpace d} (hJ : 0 < jInt ξ ω 0) {Λ : ℝ} (hΛ : 0 < Λ)
    (hw : ∀ x y, jInt ξ ω 0 * M.1 (x, y) ≤ Λ * D''.1 (x, y) ∧ D''.1 (x, y) ≤ Λ * (jInt ξ ω 0 * M.1 (x, y)))
    (hmk : ∀ t, Marks.envMark L a γ ξ t ω =
      Marks.cellMark D'' (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t))
    {cE : ℝ}
    (hpert : ∀ u : ℝ, (∀ q : Rd d, Real.exp (tClock ξ a ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤ ENNReal.ofReal Λ * envR L a γ ξ ω u * ENNReal.ofReal (M.1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * u)) * envR L a γ ξ ω u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ a ω u - cE)) ⊆ Hull.hullClosed M 0 ρ))
    {α K ε ζ b₁ b₂ C₀ R₀ δ L₁ : ℝ} (hα : 0 < α) (hαK : α = Real.exp (-K)) (hK0 : 0 < K) (hε : 0 < ε)
    (hε12 : ε ≤ 1 / 12) (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hC₀ : 0 < C₀) (hR₀ : 0 < R₀) (hδ : 0 < δ)
    (hK1 : Λ ≤ b₁ * Real.exp (ε * K)) (hK2 : Λ * b₂ ≤ Real.exp (ε * K)) (hL₁K : 1 ≤ L₁ * K)
    (hlong : L₁ * K < δ / 4 * ((b₂ - b₁) / (Λ ^ 2 * C₀) * Real.exp ((ζ - 2 * ε) * K) - (2 * (cE + 7) + 1)))
    {n : ℕ} (hn : 1 ≤ n)
    (hthin : δ * n ≤ ((Finset.range n).filter fun j : ℕ => IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card) :
    L₁ * n * K < tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) n + n * (K / ξ)) -
        tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) n) ∨
      δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(2 * ε)) j)).card ∨
      δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j)).card ∨
      (δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε) + ε) j) -
            tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j) < cE + 7).card ∧
        tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) 0) -
          tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) n) ≤ L₁ * n * K) ∨
      (δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε + ε) j) -
            tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j) < cE + 7).card ∧
        tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) 0) -
          tClock ξ a ω (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) n) ≤ L₁ * n * K) ∨
      δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        ∃ u ∈ Icc (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j) (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) j),
          ENNReal.ofReal (Real.exp (ε * K)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω).card := by
  set c₀ := Real.log R₀ / ξ with hc₀
  set h := K / ξ with hh
  have hh0 : 0 < h := div_pos hK0 hξ
  have hmono := (strictMono_tClock hξ ha ω).monotone
  have etop : uPt c₀ h (3 * ε) n + n * h = uPt c₀ h (3 * ε) 0 := by simp only [uPt]; ring
  rw [etop]
  by_contra hcon
  simp only [not_or, not_and, not_le, not_lt] at hcon
  obtain ⟨hdur', he1, he2, hs1, hs2, hm⟩ := hcon
  set pE1 : ℕ → Prop := fun j => ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt c₀ h (-(2 * ε)) j)
    with hpE1
  set pE2 : ℕ → Prop := fun j => ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt c₀ h (2 * ε) j)
    with hpE2
  set pL : ℕ → Prop := fun j =>
    tClock ξ a ω (uPt c₀ h (-(3 * ε) + ε) j) - tClock ξ a ω (uPt c₀ h (-(3 * ε)) j) < cE + 7 with hpL
  set pR : ℕ → Prop := fun j =>
    tClock ξ a ω (uPt c₀ h (2 * ε + ε) j) - tClock ξ a ω (uPt c₀ h (2 * ε) j) < cE + 7 with hpR
  set pM : ℕ → Prop := fun j => ∃ u ∈ Icc (uPt c₀ h (-(3 * ε)) j) (uPt c₀ h (3 * ε) j),
    ENNReal.ofReal (Real.exp (ε * K)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω with hpM
  set pT : ℕ → Prop := fun j => IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ) with hpT
  set dur := tClock ξ a ω (uPt c₀ h (3 * ε) 0) - tClock ξ a ω (uPt c₀ h (3 * ε) n) with hdur
  have hs1' : (((Finset.range n).filter pL).card : ℝ) < δ / 8 * n := by
    by_contra hc; push Not at hc; exact absurd (hs1 hc) (not_lt.2 hdur')
  have hs2' : (((Finset.range n).filter pR).card : ℝ) < δ / 8 * n := by
    by_contra hc; push Not at hc; exact absurd (hs2 hc) (not_lt.2 hdur')
  -- the good thin scales
  set gT := (Finset.range n).filter fun j => ¬ pE1 j ∧ ¬ pE2 j ∧ ¬ pL j ∧ ¬ pR j ∧ ¬ pM j ∧ pT j with hgT
  have hsub : (Finset.range n).filter pT ⊆ (Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2 ∪
      (Finset.range n).filter pL ∪ (Finset.range n).filter pR ∪ (Finset.range n).filter pM ∪ gT := by
    intro j hj
    rw [Finset.mem_filter] at hj
    simp only [Finset.mem_union, Finset.mem_filter, hgT]
    by_cases a1 : pE1 j
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hj.1, a1⟩))))
    by_cases a2 : pE2 j
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj.1, a2⟩))))
    by_cases a3 : pL j
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hj.1, a3⟩)))
    by_cases a4 : pR j
    · exact Or.inl (Or.inl (Or.inr ⟨hj.1, a4⟩))
    by_cases a5 : pM j
    · exact Or.inl (Or.inr ⟨hj.1, a5⟩)
    exact Or.inr ⟨hj.1, a1, a2, a3, a4, a5, hj.2⟩
  have hcard : ((Finset.range n).filter pT).card ≤ ((Finset.range n).filter pE1).card +
      ((Finset.range n).filter pE2).card + ((Finset.range n).filter pL).card +
      ((Finset.range n).filter pR).card + ((Finset.range n).filter pM).card + gT.card := by
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le ((Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2 ∪
      (Finset.range n).filter pL ∪ (Finset.range n).filter pR ∪ (Finset.range n).filter pM) gT
    have c3 := Finset.card_union_le ((Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2 ∪
      (Finset.range n).filter pL ∪ (Finset.range n).filter pR) ((Finset.range n).filter pM)
    have c4 := Finset.card_union_le ((Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2 ∪
      (Finset.range n).filter pL) ((Finset.range n).filter pR)
    have c5 := Finset.card_union_le ((Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2)
      ((Finset.range n).filter pL)
    have c6 := Finset.card_union_le ((Finset.range n).filter pE1) ((Finset.range n).filter pE2)
    omega
  have hcardR : (((Finset.range n).filter pT).card : ℝ) ≤ ((Finset.range n).filter pE1).card +
      ((Finset.range n).filter pE2).card + ((Finset.range n).filter pL).card +
      ((Finset.range n).filter pR).card + ((Finset.range n).filter pM).card + gT.card := by
    exact_mod_cast hcard
  have hgTcard : δ / 4 * n < gT.card := by linarith
  -- each good thin scale has a long window
  set TK := (b₂ - b₁) / (Λ ^ 2 * C₀) * Real.exp ((ζ - 2 * ε) * K) - (2 * (cE + 7) + 1) with hTK
  have hTKj : ∀ j ∈ gT, TK ≤ tClock ξ a ω (uPt c₀ h (2 * ε) j) - tClock ξ a ω (uPt c₀ h (-(2 * ε)) j) := by
    intro j hj
    simp only [hgT, Finset.mem_filter] at hj
    obtain ⟨-, a1, a2, a3, a4, a5, a6⟩ := hj
    exact scale_duration_ge hd hξ ha hM hD'' hJ hΛ hw hmk hpert hα hαK hb₁ hb hC₀ hR₀ hK1 hK2 a1 a2 a3 a4 a5 a6
  have hTKpos : 0 < TK := by
    have h0 : 0 < L₁ * K := by linarith
    by_contra hc
    push Not at hc
    have : δ / 4 * TK ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hsum_ge : (gT.card : ℝ) * TK ≤
      ∑ j ∈ gT, (tClock ξ a ω (uPt c₀ h (2 * ε) j) - tClock ξ a ω (uPt c₀ h (-(2 * ε)) j)) := by
    rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hTKj
  have hsum_le : ∑ j ∈ gT, (tClock ξ a ω (uPt c₀ h (2 * ε) j) - tClock ξ a ω (uPt c₀ h (-(2 * ε)) j)) ≤
      dur := by
    have hnn : ∀ j, 0 ≤ tClock ξ a ω (uPt c₀ h (2 * ε) j) - tClock ξ a ω (uPt c₀ h (-(2 * ε)) j) := fun j =>
      sub_nonneg.2 (hmono (uPt_le_uPt hh0.le (by linarith) j))
    calc ∑ j ∈ gT, (tClock ξ a ω (uPt c₀ h (2 * ε) j) - tClock ξ a ω (uPt c₀ h (-(2 * ε)) j))
        ≤ ∑ j ∈ Finset.range n, (tClock ξ a ω (uPt c₀ h (2 * ε) j) - tClock ξ a ω (uPt c₀ h (-(2 * ε)) j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hnn j
      _ ≤ ∑ j ∈ Finset.range n, (tClock ξ a ω (uPt c₀ h (3 * ε) j) - tClock ξ a ω (uPt c₀ h (3 * ε) (j + 1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : tClock ξ a ω (uPt c₀ h (2 * ε) j) ≤ tClock ξ a ω (uPt c₀ h (3 * ε) j) :=
            hmono (uPt_le_uPt hh0.le (by linarith) j)
          have h2 : tClock ξ a ω (uPt c₀ h (3 * ε) (j + 1)) ≤ tClock ξ a ω (uPt c₀ h (-(2 * ε)) j) :=
            hmono (uPt_succ_le hh0.le (by linarith) j)
          linarith
      _ = dur := Finset.sum_range_sub' (fun j => tClock ξ a ω (uPt c₀ h (3 * ε) j)) n
  have hfin : L₁ * n * K < (gT.card : ℝ) * TK := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc L₁ * n * K = n * (L₁ * K) := by ring
      _ < n * (δ / 4 * TK) := mul_lt_mul_of_pos_left hlong hn'
      _ = (δ / 4 * n) * TK := by ring
      _ ≤ gT.card * TK := mul_le_mul_of_nonneg_right hgTcard.le hTKpos.le
  linarith

end ConformalDimension.Radial.PB11

namespace ConformalDimension.Radial

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open PB11

variable {d : ℕ}

open Classical in
/-- **Proposition B10.1 (absence of many thin bands (4.11))** — packet PB11. Under the standing hypotheses of
blueprint B §B8–§B11, B8.1 (`MarksBufferedStatement`) and B9.1 (`EnvelopeStatement`) imply `ThinBandStatement`: for
every metric family `(D', Dm)` tied to the marks and all parameters, for all small `α` there is `C` with
`P_*[#{0 ≤ j < n : E_j(Dm ω f)} ≥ δn] ≤ C α^{Bn}`, uniformly in `n ≥ 1`, `R₀ > 0` and deterministic `|f| ≤ L_f`.
The other inputs are proved library results: B3.6 (`exists_lintegral_exp_tClock_sub_palmLaw_le`), B3.8
(`measure_short_durations_le`), PB7's (M3) for `D'`, PA-1's (2.6) and SH5/SH6, and the Weyl comparison of
`IsEnvMetricFamily` (via `EnvelopeGeometryStatement.pert`). -/
theorem thinBand [NeZero d] {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d} (hS : RadialSetting d ξ Q a γ D L)
    (hMB : MarksBufferedStatement d ξ a γ L) (hEnv : EnvelopeStatement d ξ a γ L) :
    ThinBandStatement d ξ a γ L := by
  intro D' Dm hF b₁ b₂ C₀ ζ Lf δ B hb₁ hb hC₀ hζ hLf hδ hB
  have hξ := hS.xi_pos
  have ha := hS.a_pos
  have hd := hS.two_le
  obtain ⟨hCount, hGeom⟩ := hEnv
  obtain ⟨cE, hcE, hpert⟩ := EnvelopeGeometryStatement.pert hξ ha hGeom hF
  set Λ := Real.exp (ξ * Lf) with hΛdef
  have hΛ : 0 < Λ := Real.exp_pos _
  set ε := min (ζ / 4) (1 / 12) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε12 : ε ≤ 1 / 12 := min_le_right _ _
  have hεζ : ε ≤ ζ / 4 := min_le_left _ _
  obtain ⟨L₀, Cenv, -, hCenv, hcount⟩ :=
    hCount (ε * ξ) (δ / 8) (B * ξ) (by positivity) (by positivity) (by positivity)
  obtain ⟨A₀, Cmk, -, hCmk, hmarks⟩ := hMB (6 * ε / ξ) (1 / (4 * ξ)) ε (max 1 (8 / (δ * ξ))) (4 / δ * (B + 1))
    (by positivity) (by positivity) hε (le_max_left _ _) (by positivity)
  obtain ⟨Cs, cs, hCs, hcs, hshort⟩ := measure_short_durations_le (μG := Field.residualLaw d) hξ ha
    Field.isDilationInvariant_residualLaw (cE + 7) one_pos
  obtain ⟨K₃, hK₃, hlong⟩ := exists_lintegral_exp_tClock_sub_palmLaw_le (μG := Field.residualLaw d) hξ ha
    Field.isDilationInvariant_residualLaw (c := a ^ 2 / 16) (by positivity) le_rfl
  set L₁ := B / (a ^ 2 / 16) + 2 / (a * ξ) with hL₁def
  have hL₁ : 0 < L₁ := by positivity
  set c₂ := (b₂ - b₁) / (Λ ^ 2 * C₀) with hc₂def
  have hc₂ : 0 < c₂ := div_pos (sub_pos.2 hb) (by positivity)
  -- the threshold for `K₀ = log(1/α)`
  have hev : ∀ᶠ K in atTop, 1 ≤ K ∧ Λ ≤ b₁ * Real.exp (ε * K) ∧ Λ * b₂ ≤ Real.exp (ε * K) ∧ L₀ ≤ K / ξ ∧
      A₀ ≤ K ∧ Cmk * Real.exp (-(4 / δ * (B + 1) * K)) ≤ Real.exp (-(B * K + Real.log 2) / (δ / 4)) ∧
      Cs * (1 + 8 * L₁ * K / δ) * Real.exp (-(cs * (ε * (K / ξ)) ^ 2)) ≤
        Real.exp (-(B * K + Real.log 2) / (δ / 8)) ∧
      1 ≤ L₁ * K ∧ L₁ * K < δ / 4 * (c₂ * Real.exp ((ζ - 2 * ε) * K) - (2 * (cE + 7) + 1)) := by
    have e2 := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hε)).eventually_ge_atTop (Λ * b₂)
    have e3 := (tendsto_id.atTop_div_const hξ).eventually_ge_atTop L₀
    have e6 := eventually_gauss_le (A := Cs) (g := 8 * L₁ / δ) (q := cs * (ε / ξ) ^ 2) (B * (8 / δ))
      (Real.log 2 * (8 / δ)) (by positivity) hCs.le (by positivity)
    have e8 := eventually_lt_mul_exp L₁ (2 * (cE + 7) + 1) (a₀ := δ / 4) (c₂ := c₂) (s := ζ - 2 * ε)
      (by positivity) hc₂ (by linarith)
    filter_upwards [eventually_ge_atTop 1, eventually_le_const_mul_exp Λ hb₁ hε, e2, e3, eventually_ge_atTop A₀,
      eventually_const_mul_exp_neg_le Cmk B hδ, e6, eventually_ge_atTop (1 / L₁), e8]
      with K h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, h9⟩
    · have ea : Cs * (1 + 8 * L₁ * K / δ) * Real.exp (-(cs * (ε * (K / ξ)) ^ 2)) =
          Cs * (1 + 8 * L₁ / δ * K) * Real.exp (-(cs * (ε / ξ) ^ 2 * K ^ 2)) := by
        congr 2
        · ring
        · congr 1; field_simp
      have eb : -(B * K + Real.log 2) / (δ / 8) = -(B * (8 / δ) * K + Real.log 2 * (8 / δ)) := by
        field_simp
      rw [ea, eb]; exact h7
    · rw [div_le_iff₀ hL₁] at h8; linarith
  obtain ⟨Kmin, hKmin⟩ := Filter.eventually_atTop.1 hev
  refine ⟨Real.exp (-(max Kmin 1)), Real.exp_pos _, fun α hα hαle => ?_⟩
  set K := -Real.log α with hKdef
  have hKge : Kmin ≤ K := by
    have := Real.log_le_log hα hαle
    rw [Real.log_exp] at this
    linarith [le_max_left Kmin 1]
  obtain ⟨hK1, hKa, hKb, hKL₀, hKA₀, hKC, hKs, hL₁K, hKlong⟩ := hKmin K hKge
  have hK0 : 0 < K := by linarith
  have hαK : α = Real.exp (-K) := by rw [hKdef, neg_neg, Real.exp_log hα]
  refine ⟨K₃ + 2 * Cenv + 3, by positivity, fun n hn R₀ hR₀ f hf => ?_⟩
  have := isProbabilityMeasure_palmLaw (μG := Field.residualLaw d) hξ ha
  set c₀ := Real.log R₀ / ξ with hc₀
  -- the almost-sure data, transferred to `P_*`
  have hgood : ∀ᵐ ω ∂(palmLaw d a ξ (Field.residualLaw d)),
      ω ∈ goodSet d a ∧
      (∀ t : ℝ, Marks.envMark L a γ ξ t ω =
        Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)) ∧
      (D' ω).IsLength ∧
      (∀ x y : Rd d, jInt ξ ω 0 * (Dm ω f).1 (x, y) ≤ Real.exp (ξ * Lf) * (D' ω).1 (x, y) ∧
        (D' ω).1 (x, y) ≤ Real.exp (ξ * Lf) * (jInt ξ ω 0 * (Dm ω f).1 (x, y))) ∧
      (Dm ω f).IsLength ∧ ProperSpace (Dm ω f).Space ∧
      (∀ u : ℝ, (∀ q : Rd d, Real.exp (tClock ξ a ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤
            ENNReal.ofReal (Real.exp (ξ * Lf)) * envR L a γ ξ ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * Lf)) * ENNReal.ofReal (Real.exp (ξ * u)) * envR L a γ ξ ω u ≤
            ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ a ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ)) := by
    refine palmLaw_absolutelyContinuous ?_
    filter_upwards [ae_goodSet a (Field.residualLaw d), hF.mark_eq, hF.isLength, hF.weyl f Lf hf,
      hF.isLength_pert f Lf hf, hF.proper_pert f Lf hf, hpert f Lf hf] with ω h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  -- the covering, almost surely
  have hae : {ω | δ * n ≤ (((Finset.range n).filter fun j : ℕ =>
        IsThinBand (Dm ω f) α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card : ℝ)} ≤ᵐ[palmLaw d a ξ (Field.residualLaw d)]
      ({ω | L₁ * n * K < tClock ξ a ω (uPt c₀ (K / ξ) (3 * ε) n + n * (K / ξ)) -
          tClock ξ a ω (uPt c₀ (K / ξ) (3 * ε) n)} ∪
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt c₀ (K / ξ) (-(2 * ε)) j)).card} ∪
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt c₀ (K / ξ) (2 * ε) j)).card} ∪
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
            tClock ξ a ω (uPt c₀ (K / ξ) (-(3 * ε) + ε) j) - tClock ξ a ω (uPt c₀ (K / ξ) (-(3 * ε)) j) <
              cE + 7).card ∧
          tClock ξ a ω (uPt c₀ (K / ξ) (3 * ε) 0) - tClock ξ a ω (uPt c₀ (K / ξ) (3 * ε) n) ≤ L₁ * n * K} ∪
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
            tClock ξ a ω (uPt c₀ (K / ξ) (2 * ε + ε) j) - tClock ξ a ω (uPt c₀ (K / ξ) (2 * ε) j) <
              cE + 7).card ∧
          tClock ξ a ω (uPt c₀ (K / ξ) (3 * ε) 0) - tClock ξ a ω (uPt c₀ (K / ξ) (3 * ε) n) ≤ L₁ * n * K} ∪
        {ω | δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ∃ u ∈ Icc (uPt c₀ (K / ξ) (-(3 * ε)) j) (uPt c₀ (K / ξ) (3 * ε) j),
            ENNReal.ofReal (Real.exp (ε * K)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω).card} :
        Set (envSpace d)) := by
    filter_upwards [hgood] with ω hω hE
    obtain ⟨hgs, hmk, hD'L, hw, hML, hMP, hpω⟩ := hω
    have := hMP
    have hJ := jInt_pos hξ ha hgs 0
    rcases cover_of_good hd hξ ha hML hD'L hJ hΛ hw hmk hpω hα hαK hK0 hε hε12 hb₁ hb hC₀ hR₀ hδ hKa hKb hL₁K
      hKlong hn hE with h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  -- the bounds
  set e := Real.exp (-(B * n * K)) with he
  have hlong' := measure_long_le hξ ha hlong (uPt c₀ (K / ξ) (3 * ε) n) (n * (K / ξ)) (L₁ * n * K)
    (by positivity)
  have hexp : 2 * (a ^ 2 / 16) * (n * (K / ξ)) / a - a ^ 2 / 16 * (L₁ * n * K) = -(B * n * K) := by
    rw [hL₁def]; field_simp; ring
  rw [hexp] at hlong'
  have he1 := measure_env_le (L := L) (γ := γ) hξ hcount (c₀ := c₀) (s := -(2 * ε)) hKL₀ hn
  have he2 := measure_env_le (L := L) (γ := γ) hξ hcount (c₀ := c₀) (s := 2 * ε) hKL₀ hn
  have hs1 := measure_short_le hξ hε hε12 hδ hB hCs (fun S α A u₀ U T h1 h2 h3 h4 => hshort S α A u₀ U T h1 h2 h3 h4)
    (c₀ := c₀) (s := -(3 * ε)) hK0 hL₁K hKs (by linarith) (by linarith) hn
  have hs2 := measure_short_le hξ hε hε12 hδ hB hCs (fun S α A u₀ U T h1 h2 h3 h4 => hshort S α A u₀ U T h1 h2 h3 h4)
    (c₀ := c₀) (s := 2 * ε) hK0 hL₁K hKs (by linarith) (by linarith) hn
  have hm := measure_marks_le hξ hε hε12 hδ hB hCmk hmarks (c₀ := c₀) hK0 hKA₀ hKC hn
  have hαe : α ^ (B * n) = e := by
    rw [he, Real.rpow_def_of_pos hα, hKdef]; congr 1; ring
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  refine (measure_mono_ae hae).trans ((measure_union6_le _ _ _ _ _ _ _).trans ?_)
  calc _ ≤ ENNReal.ofReal (K₃ * e) + ENNReal.ofReal (Cenv * e) + ENNReal.ofReal (Cenv * e) + ENNReal.ofReal e +
        ENNReal.ofReal e + ENNReal.ofReal e := by
        gcongr  -- the six bounds `hlong'`, `he1`, `he2`, `hs1`, `hs2`, `hm` close the goals by assumption
    _ = ENNReal.ofReal ((K₃ + 2 * Cenv + 3) * α ^ (B * n)) := by
        rw [hαe, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) he0,
          ← ENNReal.ofReal_add (by positivity) he0, ← ENNReal.ofReal_add (by positivity) he0]
        congr 1; ring

end ConformalDimension.Radial
