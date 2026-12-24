import AlmostSureLFPP.CubAsm
import AlmostSureLFPP.CubKer

/-!
# Step CUb: CU, probabilistic (`Skel.StCUb`)

Order of the constants: `d, k` give `p₀, C₁, B` and the window constant `c`; `m₀ = 2d`, `p₁ = p₀ / (4 (20·2^{2c+2})^d)`; then `ψ, Λ` give `C`; then `ρ₀` gives `i₀ = c + ⌈log₂ ρ₀⌉`, and `R` gives `C'`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Cub

/-- the number of windows below half the depth -/
theorem exists_Q {i₀ : ℕ} (hi : 1 ≤ i₀) {x : ℝ} (hx : (tp i₀ 0 : ℝ) ≤ x) : ∃ Q, (tp i₀ Q : ℝ) ≤ x ∧ x < tp i₀ (Q + 1) := by
  classical
  have hex : ∃ q, x < tp i₀ q := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, hn.trans_le (Nat.cast_le.2 ?_)⟩
    have h1 : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
    unfold tp; nlinarith
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := fun h => absurd (h ▸ h1) (not_lt.2 hx)
  obtain ⟨Q, hQ⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact ⟨Q, not_lt.1 (Nat.find_min hex (by omega)), by rw [← Nat.succ_eq_add_one, ← hQ]; exact h1⟩

/-- the size of the start index -/
theorem start_index (c : ℕ) {ρ₀ : ℝ} (hρ : 1 ≤ ρ₀) : (2 : ℝ) ^ c * ρ₀ ≤ 2 ^ (c + ⌈Real.logb 2 ρ₀⌉₊) ∧ (2 : ℝ) ^ (c + ⌈Real.logb 2 ρ₀⌉₊) ≤ 2 ^ (c + 1) * ρ₀ := by
  have h0 : 0 < ρ₀ := by linarith
  have h1 := Nat.le_ceil (Real.logb 2 ρ₀)
  have h2 := (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hρ)).le
  have h3 : (2 : ℝ) ^ Real.logb 2 ρ₀ = ρ₀ := Real.rpow_logb two_pos (by norm_num) h0
  have h4 := Real.rpow_le_rpow_of_exponent_le one_le_two h1
  have h5 := Real.rpow_le_rpow_of_exponent_le one_le_two h2
  rw [Real.rpow_natCast, h3] at h4
  rw [Real.rpow_natCast, Real.rpow_add two_pos, h3, Real.rpow_one] at h5
  have h6 : (0 : ℝ) < 2 ^ c := by positivity
  rw [pow_add, pow_succ]
  exact ⟨by gcongr, by nlinarith⟩

theorem vk_le {c i₀ : ℕ} (hc : 5 ≤ c) {ρ₀ : ℝ} (hρ : 1 ≤ ρ₀) (h : (2 : ℝ) ^ c * ρ₀ ≤ 2 ^ i₀) : vk ρ₀ ≤ i₀ := by
  rw [vk, Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast, max_eq_left (by linarith)]
  have h1 : (2 : ℝ) ^ 5 ≤ 2 ^ c := pow_le_pow_right₀ one_le_two hc
  nlinarith

/-- the final union bound -/
theorem final_num {d : ℕ} {C₁ R v : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ R) {n w : ℕ} (hv : 0 ≤ v) (hn : (n : ℝ) ≤ v) (hw : v - 2 ≤ 16 * w) :
    (2 * ((R + 9) / (rad n : ℝ)) + 1) ^ d * (C₁ * (2 : ℝ) ^ (-(16 * ((d : ℝ) + 1) * w))) ≤ (2 * (R + 9) + 1) ^ d * C₁ * 2 ^ (2 * ((d : ℝ) + 1)) * (2 : ℝ) ^ (-v) := by
  have h1 : (2 : ℝ) ^ n ≤ 2 ^ v := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hn
  have h2 : (1 : ℝ) ≤ 2 ^ v := Real.one_le_rpow one_le_two hv
  have h3 : 2 * ((R + 9) / (rad n : ℝ)) + 1 ≤ (2 * (R + 9) + 1) * 2 ^ v := by
    rw [Mnw.rad_eq_inv, div_inv_eq_mul]
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ R + 9)
    nlinarith
  have h4 : (2 : ℝ) ^ (-(16 * ((d : ℝ) + 1) * w)) ≤ 2 ^ (-(((d : ℝ) + 1) * (v - 2))) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have h5 : ((2 : ℝ) ^ v) ^ d * 2 ^ (-(((d : ℝ) + 1) * (v - 2))) = 2 ^ (2 * ((d : ℝ) + 1)) * (2 : ℝ) ^ (-v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  have h6 : (0 : ℝ) < rad n := (rad n).2
  calc _ ≤ ((2 * (R + 9) + 1) * 2 ^ v) ^ d * (C₁ * 2 ^ (-(((d : ℝ) + 1) * (v - 2)))) := by gcongr
    _ = (2 * (R + 9) + 1) ^ d * C₁ * (((2 : ℝ) ^ v) ^ d * 2 ^ (-(((d : ℝ) + 1) * (v - 2)))) := by rw [mul_pow]; ring
    _ = _ := by rw [h5]; ring

theorem start_num (d : ℕ) {c i₀ : ℕ} {ρ₀ p₀ p₁ : ℝ} (hρ : 1 ≤ ρ₀) (hi : (2 : ℝ) ^ i₀ ≤ 2 ^ (c + 1) * ρ₀) (hp : p₁ * (20 * 2 ^ (2 * c + 2)) ^ d = p₀ / 4) (hp0 : 0 < p₁) :
    (20 * 2 ^ (2 * i₀)) ^ d * (2 * (p₁ * ρ₀⁻¹ ^ (2 * d))) ≤ p₀ / 2 := by
  have hρ0 : 0 < ρ₀ := by linarith
  have h1 : (2 : ℝ) ^ (2 * i₀) ≤ 2 ^ (2 * c + 2) * ρ₀ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hi 2
    calc (2 : ℝ) ^ (2 * i₀) = (2 ^ i₀) ^ 2 := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := this
      _ = _ := by rw [mul_pow, ← pow_mul]; congr 2; ring
  have h2 : (20 * (2 : ℝ) ^ (2 * i₀)) ^ d ≤ (20 * 2 ^ (2 * c + 2)) ^ d * ρ₀ ^ (2 * d) := by
    calc (20 * (2 : ℝ) ^ (2 * i₀)) ^ d ≤ (20 * 2 ^ (2 * c + 2) * ρ₀ ^ 2) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = _ := by rw [mul_pow, ← pow_mul]
  calc _ ≤ (20 * 2 ^ (2 * c + 2)) ^ d * ρ₀ ^ (2 * d) * (2 * (p₁ * ρ₀⁻¹ ^ (2 * d))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * (p₁ * (20 * 2 ^ (2 * c + 2)) ^ d) * (ρ₀ ^ (2 * d) * ρ₀⁻¹ ^ (2 * d)) := by ring
    _ = p₀ / 2 := by rw [← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow, hp]; ring

/-- the choice of the number of windows -/
theorem finish {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ψ lB M θ p₀ C₁ π₀ R v : ℝ} {i₀ n : ℕ} {φ U : ℕ → Ω → C(Space d, ℝ)} {G : ℕ → Space d → ℕ → Set Ω} {𝓛 : Space d → ℕ → MeasurableSpace Ω}
    (hψ : 0 < ψ) (hM : Mdl P ψ (rad n) i₀ (n + 1) φ U G 𝓛 lB M θ p₀ (16 * (d + 1)) C₁ π₀) (hWin : Win d i₀ (wn i₀) (bt i₀) (tp i₀) p₀ (16 * (d + 1)) C₁ π₀) (h50 : 50 ≤ i₀) (hbig : 4 * (i₀ : ℝ) + 2 ≤ v) (hn : (n : ℝ) ≤ v) (hn' : v < n + 1) (hR : 1 ≤ R) (b : ℝ) :
    P {ω | ¬ ∀ M' : ℝ, AllPart (pathMet ψ (nfld ψ b (φ (n + 1) ω))) (pathMet ψ (nfld ψ b (φ (n + 1) ω + U (n + 1) ω))) R M' (Real.exp ψ * Real.exp (64 * (lB * Real.exp (6 * ψ * M) + 1))) (10 * gap v) ∧
        AllPart (pathMet ψ (nfld ψ b (φ (n + 1) ω + U (n + 1) ω))) (pathMet ψ (nfld ψ b (φ (n + 1) ω))) R M' (Real.exp ψ * Real.exp (64 * (lB * Real.exp (6 * ψ * M) + 1))) (10 * gap v)} ≤
      ENNReal.ofReal ((2 * (R + 9) + 1) ^ d * C₁ * 2 ^ (2 * ((d : ℝ) + 1)) * (2 : ℝ) ^ (-v)) := by
  have h50' : (50 : ℝ) ≤ i₀ := by exact_mod_cast h50
  have hv : 0 ≤ v := by linarith
  obtain ⟨Q, hQ1, hQ2⟩ := exists_Q (i₀ := i₀) (by omega) (x := v / 2 - 1) (by simp only [tp]; push_cast; linarith)
  have hQT : tp i₀ Q + 10 ≤ n + 1 := by
    have : ((tp i₀ Q + 10 : ℕ) : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hgap : ∀ s ≤ tp i₀ Q, rs (rad n) s ≤ gap v := fun s hs => by
    have hs' : (s : ℝ) ≤ tp i₀ Q := by exact_mod_cast hs
    rw [rs, Mnw.rad_coe, ← Real.rpow_natCast, ← Real.rpow_add two_pos, gap]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hgap1 : gap v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hw : v - 2 ≤ 16 * ((tp i₀ Q - bt i₀ Q : ℕ) : ℝ) := by
    have h1 := (four_pow_le h50 Q).2.2.2
    have h2 : ((tp i₀ (Q + 1) : ℕ) : ℝ) ≤ 8 * ((tp i₀ Q - bt i₀ Q : ℕ) : ℝ) := by
      rw [tp_succ]; exact_mod_cast (by omega : 4 * tp i₀ Q ≤ 8 * (tp i₀ Q - bt i₀ Q))
    linarith
  exact (of_mdl (R := R) (rm := gap v) hψ hM hWin h50 hQT hgap (by linarith [Mnw.rad_le_one n]) (by linarith) b).trans (ENNReal.ofReal_le_ofReal (final_num hWin.nonneg.1 hR hv hn hw))

/-- **CU, probabilistic.** -/
theorem main (d : ℕ) [NeZero d] : Skel.StCUb d := by
  intro hd k
  obtain ⟨p₀, C₁, B, c₁, hp₀, hC₁, hB, H⟩ := kernel_mdl hd k
  obtain ⟨c₀, hc₀, HW⟩ := win_wn d hp₀ hC₁
  set c := max c₀ c₁
  have hcc₀ : c₀ ≤ c := le_max_left _ _
  have hcc₁ : c₁ ≤ c := le_max_right _ _
  set K₀ : ℝ := (20 * 2 ^ (2 * c + 2)) ^ d with hK₀
  have hK1 : 1 ≤ K₀ := one_le_pow₀ (by have : (1 : ℝ) ≤ 2 ^ (2 * c + 2) := one_le_pow₀ one_le_two
                                       linarith)
  have hK0 : 0 < K₀ := by linarith
  set p₁ := p₀ / (4 * K₀) with hp₁
  have hp₁0 : 0 < p₁ := by positivity
  have hp₁K : p₁ * K₀ = p₀ / 4 := by rw [hp₁]; field_simp
  have hp₁p : p₁ ≤ p₀ / 4 := by nlinarith
  refine ⟨p₁, 2 * d, hp₁0, fun ψ Λ hψ hΛ => ⟨Real.exp ψ * Real.exp (64 * (Λ * Real.exp (2 * ψ * (3 * B * √(d : ℝ))) * Real.exp (6 * ψ * (5 * B * √(d : ℝ))) + 1)), by positivity, fun ρ₀ R hρ hR => ?_⟩⟩
  obtain ⟨hi1, hi2⟩ := start_index c hρ
  set i₀ := c + ⌈Real.logb 2 ρ₀⌉₊
  have hci : c ≤ i₀ := Nat.le_add_right _ _
  have hρ0 : 0 < ρ₀ := by linarith
  refine ⟨2 ^ (4 * (i₀ : ℝ) + 2) + (2 * (R + 9) + 1) ^ d * C₁ * 2 ^ (2 * ((d : ℝ) + 1)), by positivity, ?_⟩
  intro q D hD Ω _ P _ W hk o o' a v hv hF ho' hU
  have h2v : (0 : ℝ) < 2 ^ (-v) := by positivity
  have hT : 0 ≤ (2 * (R + 9) + 1) ^ d * C₁ * 2 ^ (2 * ((d : ℝ) + 1)) := by positivity
  rcases lt_or_ge v (4 * (i₀ : ℝ) + 2) with hsm | hbig
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ 2 ^ (4 * (i₀ : ℝ) + 2) * 2 ^ (-v) := by
      rw [← Real.rpow_add two_pos]; exact Real.one_le_rpow one_le_two (by linarith)
    nlinarith [mul_nonneg hT h2v.le]
  set n := ⌊v⌋₊
  have hn : (n : ℝ) ≤ v := Nat.floor_le hv
  have hn' : v < n + 1 := Nat.lt_floor_add_one v
  have h50 : 50 ≤ i₀ := by omega
  -- the smallness of the exceptional probability
  set π₀ : ℝ := 2 * (p₁ * ρ₀⁻¹ ^ (2 * d)) with hπ₀
  have hπ : 0 ≤ π₀ := by positivity
  have hnum : (20 * 2 ^ (2 * i₀)) ^ d * π₀ ≤ p₀ / 2 := start_num d hρ hi2 hp₁K hp₁0
  have hWin := HW i₀ (hcc₀.trans hci) π₀ hπ hnum
  have hvk : vk ρ₀ ≤ i₀ := vk_le (by omega) hρ hi1
  have hi1' : (2 : ℝ) ^ c₁ * ρ₀ ≤ 2 ^ i₀ := le_trans (by gcongr; exact one_le_two) hi1
  have hradn : (rad n : ℝ) / 2 ≤ 2 ^ (-v) := by
    have h1 : (rad n : ℝ) / 2 = 2 ^ (-((n : ℝ) + 1)) := by rw [Mnw.rad_coe, neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; rfl
    rw [h1]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  obtain ⟨φ, U, G, 𝓛, θ, hM, hφ, hUU⟩ := H hψ (by linarith : (0 : ℝ) ≤ Λ) hρ hπ (hcc₁.trans hci) hi1' hv hn W hk o o' hF.adm ho'
    (fun y s hs hsn => by
      have hj : (((n - s : ℕ)) : ℝ) = n - s := Nat.cast_sub hsn
      have hs' : (i₀ : ℝ) ≤ s := by exact_mod_cast hs
      rw [rs_rad hsn]
      exact (prob_contact hd hψ hD P W hF.adm hF.nrm (j := n - s) (v := v) (by rw [hj]; linarith) (hF.pkg _ ⟨by rw [hj]; linarith, by linarith [(Nat.cast_nonneg (n - s) : (0 : ℝ) ≤ ((n - s : ℕ) : ℝ))]⟩) y).trans (ENNReal.ofReal_le_ofReal hp₁p))
    (fun z => by
      refine (measure_mono ?_).trans ((hU z).trans (ENNReal.ofReal_le_ofReal (by rw [hπ₀]; linarith)))
      rintro ω ⟨x, hx, hu⟩
      exact ⟨x, fun i => (hx i).trans hradn, hu⟩)
  have hfin := finish hψ hM hWin h50 hbig hn hn' hR (a (dep v))
  have hset : ∀ ω, W.cut o (dep v) ω + U (n + 1) ω = W.cut o' (dep v) ω := fun ω => by rw [hUU]; abel
  simp only [hφ, hset] at hfin
  refine le_trans hfin (ENNReal.ofReal_le_ofReal ?_)
  have h9 : (0 : ℝ) ≤ 2 ^ (4 * (i₀ : ℝ) + 2) * 2 ^ (-v) := by positivity
  rw [add_mul]
  exact le_add_of_nonneg_left h9

end AlmostSureLFPP.Cub
