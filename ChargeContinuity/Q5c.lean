import ChargeContinuity.Q5cNum
import ChargeContinuity.D4All

/-!
# `StQ5c`, the opening radius (`Q5b`, part (c))

`main_of : 2 ≤ d → StB7 d K → StD1 d → StD4 d → StQ5c K`; `main : 2 ≤ d → StQ5c K`.

Constants. `N₁`, `N₄` depth for `StD1`, `StD4` with failure probability `≤ p'/2`; `K₀(X) = (C₄+1) X² (N₄ + X² + 1) + Φ₄(X²)` depth of the contacts at `t` with margin `c₁/X²`; `δ = c₁/(2X²)` their margin at `s`; level `k = ⌈Y(X)⌉` with `Y` as in `lev`; `Φ(X) = e^{Y(X)+2}`, `ι = 1/Φ(X)`, so `2ι ≤ 2^{-k}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Q5c

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- **`StQ5c`** from `StB7` (first clause), `StD1` (clause `join`), `StD4` (part (b)) -/
theorem main_of (hd : 2 ≤ d) (hB7 : StB7 d K) (hD1 : StD1 d) (hD4 : StD4 d) : StQ5c K := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := hD1 K
  obtain ⟨p₀', p₁', hp₀', hp₁', h4⟩ := hD4 K
  refine ⟨min p₀ p₀', min p₁ p₁', lt_min hp₀ hp₀', lt_min hp₁ hp₁', fun χ a b => ⟨0, fun D β θ R hW _ _ _ _ _ _ φ _ p' ρ hp' hρ hρ1 => ?_⟩⟩
  obtain ⟨b₁, c₀, -, hc₀, hc₀1, h1⟩ := h1 a b (|χ a| + √(2 * d) * (b - a))
  obtain ⟨C₁, e₁, Φ₁, hC₁, he₁, hΦ₁, h1⟩ := h1 χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) (P4.chi_bound hd hB7 hW.fam hW.pos) (.pin (pinA d)) φ 2 0 1 two_pos le_rfl one_pos
  obtain ⟨c₁, hc₁, hc₁1, h4⟩ := h4 χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  obtain ⟨C₄, e₄, Φ₄, hC₄, he₄, hΦ₄, h4⟩ := h4 (.pin (pinA d)) φ 2 two_pos
  obtain ⟨L, hL, hlip⟩ := P4.chg_lip hd hB7 hW.fam hW.pos hW.le
  obtain ⟨N₁, hN₁, hP₁⟩ := exists_depth (C := C₁) he₁ (half_pos hp')
  obtain ⟨N₄, hN₄, hP₄⟩ := exists_depth (C := C₄) he₄ (half_pos hp')
  have hb : 0 < b := hW.pos.trans_le hW.le
  have hK := inT_dep hC₄ hN₄ hΦ₄
  have hY := inT_lev hC₁ hN₁ hc₀ hc₀1 hc₁ hc₁1 hb hL hρ (by linarith) hΦ₁ hK
  refine ⟨fun X => Real.exp (lev C₁ N₁ c₀ c₁ b L ρ Φ₁ (dep C₄ N₄ Φ₄) X + 2), (hY.add (InT.const one_le_two)).exp, fun X hX => ?_, fun X hX t ht s hs hts Ω _ μ S => ?_⟩
  · linarith [(parts hC₁ hN₁ hc₀ hc₁ hc₁1 hb hL hρ hΦ₁ hK hX rfl).2.2.2.2.2.2, Real.add_one_le_exp (lev C₁ N₁ c₀ c₁ b L ρ Φ₁ (dep C₄ N₄ Φ₄) X + 2)]
  have h1 := (h1 S s hs N₁ hN₁).le hP₁
  have h4 := (h4 S t ht N₄ hN₄).le hP₄
  have hlip := hlip t ht s hs
  have hY1 := hY.one_le X hX
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := parts hC₁ hN₁ hc₀ hc₁ hc₁1 hb hL hρ hΦ₁ hK hX rfl
  obtain ⟨k1, k2⟩ := dep_ok hC₄ hN₄ hΦ₄ hX
  clear hY hK
  beta_reduce at hts hY1 ⊢
  generalize lev C₁ N₁ c₀ c₁ b L ρ Φ₁ (dep C₄ N₄ Φ₄) X = Y at hts hY1 y1 y2 y3 y4 y5 y6 y7 ⊢
  generalize dep C₄ N₄ Φ₄ X = k₀ at y1 y2 k1 k2
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hF : Y ≤ Real.exp (Y + 2) := by linarith [Real.add_one_le_exp (Y + 2)]
  have hF0 : 0 < Real.exp (Y + 2) := Real.exp_pos _
  obtain ⟨hkρ, hιk⟩ := mesh_ok hρ (zero_le_one.trans hY1) y6
  have hk : Y ≤ ⌈Y⌉₊ := Nat.le_ceil _
  generalize ⌈Y⌉₊ = k at hkρ hιk hk
  obtain ⟨m1, m2, m3⟩ := margin_ok hc₁ hc₁1 hX hF0 (y4.trans hF) (y5.trans hF) (abs_nonneg _) hts
  have hcost := cost_ok hC₁ hc₀ hc₁ hX hs.2 (y3.trans hk)
  have hδ : 0 < c₁ / (2 * X ^ 2) := by positivity
  have hδi : 1 / (c₁ / (2 * X ^ 2)) = 2 / c₁ * X ^ 2 := by field_simp
  have hδ2 : 2 * (c₁ / (2 * X ^ 2)) = c₁ / X ^ 2 := by field_simp
  generalize c₁ / (2 * X ^ 2) = δ at m1 m2 m3 hcost hδ hδi hδ2
  generalize Real.exp (Y + 2) = F at hts hF hF0 hιk m3 ⊢
  have hιX : F⁻¹ ≤ X⁻¹ / 10 := by
    rw [show X⁻¹ / 10 = (10 * X)⁻¹ by rw [mul_inv]; ring]
    exact inv_anti₀ (by positivity) (y7.trans hF)
  -- the event
  refine ((h1.and h4 (half_pos hp').le (half_pos hp').le).mono fun ω hω => ?_).le (add_halves p').le
  obtain ⟨ω1, ω4⟩ := hω
  intro g s₀ w₀ γ hs₀ hs₀' _ hw₀ hw₀' _ hγ hreg
  have hR : RegIn (D t (gA S ω)).toExtMetric φ (gA S ω) (chg χ t) (2 * δ) k₀ X := fun x hx γ' ℓ r₀ r₁ hrun h0 h0' hlen hmem =>
    ((ω4 (X ^ 2) (one_le_pow₀ hX) x hx (1 / 2) (by norm_num) (by norm_num) γ' ℓ r₀ r₁ hrun h0 h0').2 (X ^ 2) (one_le_pow₀ hX) hlen hmem).mono hδ2.le le_rfl k2
  refine snap_of (k := k) (δ := δ) (k₀ := k₀) hX hρ1 hR (hlip.trans m1) hδ m2 k1 (fun x hx y hy hxr hyr hxy => ?_) hkρ (inv_pos.2 hF0) hιk hιX m3 hF0.le (y2.trans hF) hs₀ hs₀' hw₀ hw₀' hγ hreg
  exact (ω1.join δ X k₀ hδ (m2.trans (inv_le_one_of_one_le₀ hX)) (hX0.le.trans k1) k (by rw [hδi]; exact y1.trans hk) x hx y hy hxr hyr hxy).trans (ENNReal.ofReal_le_ofReal hcost)

/-- **`StQ5c`, the opening radius**, no hypotheses but `2 ≤ d` -/
theorem main (hd : 2 ≤ d) : StQ5c K := by
  have hB5 : StB5 d K := B5.main (B3.main K)
  exact main_of hd (B7.main hB5 (B6.main hB5)) (D1.closed hd) (D4.closed hd)

end ChargeContinuity.Q5c
