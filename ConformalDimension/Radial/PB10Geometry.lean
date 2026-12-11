import ConformalDimension.Radial.Interfaces
import ConformalDimension.Marks.EnvMoments

/-!
# Proposition B9.1 (b): the envelope comparisons `S/J ≤ R`, `J/A ≤ R` (packet PB10)

Blueprint B §B9 (b), in the geometric form of `EnvelopeGeometryStatement` (PB-IF), with the offset `c_E = 5`.

* **Physical time** (`ofReal_jInt_mul_envR`): on `Ω_good`, with `t = t(u)`,
  `J_t · R(u) = ∫_{−∞}^t e^{ξ w(s)} M(s) ds` (change of variables `w = u(s)`, `dw = (q(s)/ξ) ds`,
  `e^{−ξ(u − u(s))} = J_s/J_t`, `q(s) J_s = e^{ξ w(s)}`).
* **Cells** `Ioc (j − 1 + Θ, j + Θ]` (`pbCell`): on cell `j` the local mark is the cell mark of index `j` (`⌈s − Θ⌉ = j`),
  so PB7's (M3) gives `e^{ξ w(s)}/M(s) ≤ Cross_j` and `C_{j+2} ≤ e^{ξ w(s)} M(s)` on the cell (length `1`).
* (b1) `∫_{−∞}^t Z/M ≤ Σ_{j ≤ ⌈t−Θ⌉} Cross_j ≤ D'(0, q)` (SH1 `tsum_cross_shells_le`) for `|q| ≥ e^{t+5}`, and the
  AM–GM form of Cauchy–Schwarz `2Z ≤ λ Z/M + λ⁻¹ Z M` gives `J_t² ≤ D'(0, q) · J_t R(u)`.
* (b2) `S(τ) ≤ Σ_{j ≤ ⌊τ−Θ−4⌋+2} C_j ≤ ∫_{−∞}^{τ−4} Z M ≤ J_t R(u)` for `τ = t − 5`, and SH4
  (`ball_subset_hullClosed_shellS`) with the shell chain `isShellChain_physPath`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB10

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The envelope in physical time -/

/-- `J_t = e^{ξ u(t)} J_0` on `Ω_good`. -/
theorem jInt_eq_exp_uClock {ξ a : ℝ} {ω : envSpace d} (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) :
    jInt ξ ω t = Real.exp (ξ * uClock ξ a ω t) * jInt ξ ω 0 := by
  have h := jInt_tClock hξ ha hω (uClock ξ a ω t)
  rwa [tClock_uClock hξ ha] at h

/-- **The envelope in physical time** (blueprint B §B9 (b)): on `Ω_good`, for every `g : ℝ → [0, ∞]` and `t = t(u)`,
`J_t · ξ ∫_{−∞}^u e^{−ξ(u−w)} g(t(w)) dw = ∫_{−∞}^t e^{ξ w(s)} g(s) ds`. -/
theorem ofReal_jInt_mul_lintegral_tClock {ξ a : ℝ} {ω : envSpace d} (hξ : 0 < ξ) (ha : 0 < a)
    (hω : ω ∈ goodSet d a) (g : ℝ → ℝ≥0∞) (u : ℝ) :
    ENNReal.ofReal (jInt ξ ω (tClock ξ a ω u)) *
        (ENNReal.ofReal ξ * ∫⁻ w in Iic u, ENNReal.ofReal (Real.exp (-(ξ * (u - w)))) * g (tClock ξ a ω w)) =
      ∫⁻ s in Iic (tClock ξ a ω u), ENNReal.ofReal (Real.exp (ξ * ω.1 s)) * g s := by
  set t := tClock ξ a ω u with ht
  have himage : uClock ξ a ω '' Iic t = Iic u := by
    rw [← coe_uIso hξ ha, OrderIso.image_Iic, coe_uIso, ht, uClock_tClock hξ ha]
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Iic t) (f := uClock ξ a ω)
    (f' := fun s => qProc ξ ω s / ξ) measurableSet_Iic
    (fun x _ => (hasDerivAt_uClock hξ ha hω x).hasDerivWithinAt) (strictMono_uClock hξ ha ω).injective.injOn
    (fun w => ENNReal.ofReal (Real.exp (-(ξ * (u - w)))) * g (tClock ξ a ω w))
  rw [himage] at hcv
  rw [hcv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Iic fun s _ => ?_
  simp only [tClock_uClock hξ ha]
  have hJt : 0 < jInt ξ ω t := jInt_pos hξ ha hω t
  have hJs : 0 < jInt ξ ω s := jInt_pos hξ ha hω s
  have hJ0 : 0 < jInt ξ ω 0 := jInt_pos hξ ha hω 0
  have hq : 0 < qProc ξ ω s := qProc_pos hξ ha hω s
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hJt.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hJt' : jInt ξ ω t = Real.exp (ξ * u) * jInt ξ ω 0 := jInt_tClock hξ ha hω u
  have hJs' : jInt ξ ω s = Real.exp (ξ * uClock ξ a ω s) * jInt ξ ω 0 := jInt_eq_exp_uClock hξ ha hω s
  rw [abs_of_pos (div_pos hq hξ), qProc, hJt', hJs', show -(ξ * (u - uClock ξ a ω s)) =
    ξ * uClock ξ a ω s - ξ * u by ring, Real.exp_sub]
  have e1 := Real.exp_pos (ξ * u)
  have e2 := Real.exp_pos (ξ * uClock ξ a ω s)
  field_simp

/-- `J_{t(u)} R(u) = ∫_{−∞}^{t(u)} e^{ξ w(s)} M(s) ds` on `Ω_good`. -/
theorem ofReal_jInt_mul_envR [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} {ω : envSpace d} (hξ : 0 < ξ)
    (ha : 0 < a) (hω : ω ∈ goodSet d a) (u : ℝ) :
    ENNReal.ofReal (jInt ξ ω (tClock ξ a ω u)) * envR L a γ ξ ω u =
      ∫⁻ s in Iic (tClock ξ a ω u), ENNReal.ofReal (Real.exp (ξ * ω.1 s)) * Marks.envMark L a γ ξ s ω :=
  ofReal_jInt_mul_lintegral_tClock hξ ha hω (fun s => Marks.envMark L a γ ξ s ω) u

/-- `J_t = ∫_{−∞}^t e^{ξ w}` as a lower integral (on `Ω_good`). -/
theorem ofReal_jInt_eq_lintegral {ξ a : ℝ} {ω : envSpace d} (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a)
    (t : ℝ) : ENNReal.ofReal (jInt ξ ω t) = ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (ξ * ω.1 s)) := by
  rw [jInt, ofReal_integral_eq_lintegral_ofReal (integrableOn_expPath_Iic hξ ha hω t)
    (ae_of_all _ fun s => (Real.exp_pos _).le)]

/-! ### Unit cells in physical time -/

/-- The physical cell `j`: `(j − 1 + Θ, j + Θ]`, the times `s` with `⌈s − Θ⌉ = j`. -/
def pbCell (Θ : ℝ) (j : ℤ) : Set ℝ := Ioc ((j : ℝ) - 1 + Θ) ((j : ℝ) + Θ)

theorem ceil_eq_of_mem_pbCell {Θ s : ℝ} {j : ℤ} (hs : s ∈ pbCell Θ j) : ⌈s - Θ⌉ = j := by
  rw [Int.ceil_eq_iff]
  obtain ⟨h1, h2⟩ := hs
  constructor <;> linarith

theorem mem_pbCell_ceil (Θ s : ℝ) : s ∈ pbCell Θ ⌈s - Θ⌉ := by
  have h1 := Int.le_ceil (s - Θ)
  have h2 := Int.ceil_lt_add_one (s - Θ)
  constructor <;> linarith

theorem volume_pbCell (Θ : ℝ) (j : ℤ) : volume (pbCell Θ j) = 1 := by
  rw [pbCell, Real.volume_Ioc, show (j : ℝ) + Θ - ((j : ℝ) - 1 + Θ) = 1 by ring, ENNReal.ofReal_one]

theorem iUnion_pbCell (Θ : ℝ) (K : ℤ) : ⋃ i : ℕ, pbCell Θ (K - i) = Iic ((K : ℝ) + Θ) := by
  ext s
  simp only [mem_iUnion, mem_Iic]
  constructor
  · rintro ⟨i, hi⟩
    have h := hi.2
    push_cast at h
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · intro hs
    refine ⟨(K - ⌈s - Θ⌉).toNat, ?_⟩
    have hK : ⌈s - Θ⌉ ≤ K := Int.ceil_le.2 (by linarith)
    have e : K - (((K - ⌈s - Θ⌉).toNat : ℕ) : ℤ) = ⌈s - Θ⌉ := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [e]
    exact mem_pbCell_ceil Θ s

theorem pairwise_disjoint_pbCell (Θ : ℝ) (K : ℤ) :
    Pairwise (Function.onFun Disjoint fun i : ℕ => pbCell Θ (K - i)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro s hsi hsj
  have h1 := ceil_eq_of_mem_pbCell hsi
  have h2 := ceil_eq_of_mem_pbCell hsj
  apply hij
  have : (K - i : ℤ) = K - j := h1.symm.trans h2
  omega

theorem lintegral_Iic_eq_tsum_pbCell (Θ : ℝ) (K : ℤ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Iic ((K : ℝ) + Θ), f s = ∑' i : ℕ, ∫⁻ s in pbCell Θ (K - i), f s := by
  rw [← iUnion_pbCell Θ K, lintegral_iUnion (s := fun i : ℕ => pbCell Θ (K - i)) (fun i => measurableSet_Ioc)
    (pairwise_disjoint_pbCell Θ K)]

theorem setLIntegral_pbCell_le {Θ : ℝ} {j : ℤ} {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ s ∈ pbCell Θ j, f s ≤ c) :
    ∫⁻ s in pbCell Θ j, f s ≤ c := by
  calc ∫⁻ s in pbCell Θ j, f s ≤ ∫⁻ _ in pbCell Θ j, c := setLIntegral_mono' measurableSet_Ioc h
    _ = c := by rw [setLIntegral_const, volume_pbCell, mul_one]

theorem le_setLIntegral_pbCell {Θ : ℝ} {j : ℤ} {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ s ∈ pbCell Θ j, c ≤ f s) :
    c ≤ ∫⁻ s in pbCell Θ j, f s := by
  calc c = ∫⁻ _ in pbCell Θ j, c := by rw [setLIntegral_const, volume_pbCell, mul_one]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc h

/-! ### (M3) on the cells -/

section M3

variable {ξ : ℝ} {D : ContMetric d} {Θ : ℝ} {w : ℝ → ℝ} {M : ℝ → ℝ≥0∞}

/-- (M3)(a) on a cell: `Z(s)/M(s) ≤ Cross_D(0; s_{j−1}, s_j)` for `s` in cell `j`. -/
theorem exp_div_le_cross (hd : 2 ≤ d) (hL : D.IsLength)
    (hM : ∀ s, M s = Marks.cellMark D Θ ⌈s - Θ⌉ (-ξ * w s)) {j : ℤ} {s : ℝ} (hs : s ∈ pbCell Θ j) :
    ENNReal.ofReal (Real.exp (ξ * w s)) / M s ≤
      ENNReal.ofReal (Hull.cross D 0 (Marks.physR Θ (j - 1)) (Marks.physR Θ j)) := by
  have h := Marks.M3_cross (ξ := ξ) hd hL (hM s)
  rw [ceil_eq_of_mem_pbCell hs] at h
  exact ENNReal.div_le_of_le_mul (h.trans_eq (mul_comm _ _))

/-- (M3)(b) on a cell: `Λ_{j+2} + 2U_{j+2} ≤ Z(s) M(s)` for `s` in cell `j`. -/
theorem cost_le_exp_mul (hd : 2 ≤ d) (hL : D.IsLength)
    (hM : ∀ s, M s = Marks.cellMark D Θ ⌈s - Θ⌉ (-ξ * w s)) {j : ℤ} {s : ℝ} (hs : s ∈ pbCell Θ j) :
    ENNReal.ofReal (Marks.physLam D Θ (j + 2) + 2 * Marks.physU D Θ (j + 2)) ≤
      ENNReal.ofReal (Real.exp (ξ * w s)) * M s := by
  have h := Marks.M3_lam_around (ξ := ξ) hd hL (hM s)
  rwa [ceil_eq_of_mem_pbCell hs] at h

/-- **(b1), crossing sum**: `∫_{−∞}^{K+Θ} Z/M ≤ Σ_{j ≤ K} Cross_j ≤ D(0, q)` when `s_K ≤ |q|`. -/
theorem lintegral_exp_div_le_metric (hd : 2 ≤ d) (hL : D.IsLength) [ProperSpace D.Space]
    (hM : ∀ s, M s = Marks.cellMark D Θ ⌈s - Θ⌉ (-ξ * w s)) (K : ℤ) {q : Rd d}
    (hq : Marks.physR Θ K ≤ ‖q‖) :
    ∫⁻ s in Iic ((K : ℝ) + Θ), ENNReal.ofReal (Real.exp (ξ * w s)) / M s ≤ ENNReal.ofReal (D.1 (0, q)) := by
  have hmono : Monotone (Marks.physR Θ) := fun i j hij => Real.exp_le_exp.2 (by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith)
  obtain ⟨hsum, hle⟩ := Hull.tsum_cross_shells_le (c := 0) (q := q) hL hmono (fun j => (Marks.physR_pos Θ j).le)
    (k := K) (by rwa [sub_zero])
  rw [lintegral_Iic_eq_tsum_pbCell]
  calc ∑' i : ℕ, ∫⁻ s in pbCell Θ (K - i), ENNReal.ofReal (Real.exp (ξ * w s)) / M s
      ≤ ∑' i : ℕ, ENNReal.ofReal (Hull.cross D 0 (Marks.physR Θ (K - 1 - i)) (Marks.physR Θ (K - i))) := by
        refine ENNReal.tsum_le_tsum fun i => setLIntegral_pbCell_le fun s hs => ?_
        have h := exp_div_le_cross hd hL hM hs
        rwa [show (K : ℤ) - (i : ℤ) - 1 = K - 1 - i by ring] at h
    _ = ENNReal.ofReal (∑' i : ℕ, Hull.cross D 0 (Marks.physR Θ (K - 1 - i)) (Marks.physR Θ (K - i))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => Hull.cross_nonneg _ _ _) hsum).symm
    _ ≤ ENNReal.ofReal (D.1 (0, q)) := ENNReal.ofReal_le_ofReal hle

/-- **(b2), cost sum**: `Σ_{j ≤ K+2} C_j ≤ ∫_{−∞}^{K+Θ} Z M` (`C_j = Λ_j + 2U_j`). -/
theorem tsum_cost_le_lintegral (hd : 2 ≤ d) (hL : D.IsLength)
    (hM : ∀ s, M s = Marks.cellMark D Θ ⌈s - Θ⌉ (-ξ * w s)) (K : ℤ) :
    ∑' i : ℕ, ENNReal.ofReal (Marks.physLam D Θ (K + 2 - i) + 2 * Marks.physU D Θ (K + 2 - i)) ≤
      ∫⁻ s in Iic ((K : ℝ) + Θ), ENNReal.ofReal (Real.exp (ξ * w s)) * M s := by
  rw [lintegral_Iic_eq_tsum_pbCell]
  refine ENNReal.tsum_le_tsum fun i => le_setLIntegral_pbCell fun s hs => ?_
  have h := cost_le_exp_mul hd hL hM hs
  rwa [show (K : ℤ) - (i : ℤ) + 2 = K + 2 - i by ring] at h

end M3

/-! ### AM–GM form of Cauchy–Schwarz -/

/-- Pointwise: `2z ≤ c z/M + c⁻¹ z M` for `z > 0`, `M ∈ [1, ∞]`, `c > 0`. -/
theorem two_mul_ofReal_le_amgm {z : ℝ} (hz : 0 < z) {M : ℝ≥0∞} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) :
    2 * ENNReal.ofReal z ≤
      ENNReal.ofReal c * (ENNReal.ofReal z / M) + ENNReal.ofReal c⁻¹ * (ENNReal.ofReal z * M) := by
  by_cases hMt : M = ⊤
  · have h1 : ENNReal.ofReal z * M = ⊤ := by rw [hMt]; exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hz).ne'
    have h2 : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal z * M) = ⊤ := by
      rw [h1]; exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne'
    rw [h2, add_top]; exact le_top
  · set m := M.toReal with hm
    have hm1 : 1 ≤ m := by
      have := ENNReal.toReal_mono hMt hM
      rwa [ENNReal.toReal_one] at this
    have hm0 : 0 < m := by linarith
    have hMe : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMt).symm
    rw [hMe, ← ENNReal.ofReal_div_of_pos hm0, ← ENNReal.ofReal_mul hz.le, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (inv_pos.2 hc).le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : 0 ≤ z * (c - m) ^ 2 / (c * m) := by positivity
    have e : c * (z / m) + c⁻¹ * (z * m) - 2 * z = z * (c - m) ^ 2 / (c * m) := by
      field_simp
      ring
    linarith

/-- If `2X ≤ cΔ + c⁻¹W` for every `c > 0` (`0 < Δ < ∞`), then `X² ≤ ΔW`. -/
theorem mul_self_le_of_amgm {X Δ W : ℝ≥0∞} (hΔ0 : Δ ≠ 0) (hΔ : Δ ≠ ⊤)
    (h : ∀ c : ℝ, 0 < c → 2 * X ≤ ENNReal.ofReal c * Δ + ENNReal.ofReal c⁻¹ * W) : X * X ≤ Δ * W := by
  by_cases hW : W = ⊤
  · rw [hW, ENNReal.mul_top hΔ0]; exact le_top
  have hX : X ≠ ⊤ := by
    intro hX
    have h1 := h 1 one_pos
    rw [hX, inv_one, ENNReal.ofReal_one, one_mul, one_mul] at h1
    exact (ENNReal.add_ne_top.2 ⟨hΔ, hW⟩) (top_le_iff.1 (le_trans (by simp) h1))
  set x := X.toReal with hx
  set δ := Δ.toReal with hδ
  set w := W.toReal with hw
  have hδ0 : 0 < δ := ENNReal.toReal_pos hΔ0 hΔ
  have hX' : X = ENNReal.ofReal x := (ENNReal.ofReal_toReal hX).symm
  have hΔ' : Δ = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hΔ).symm
  have hW' : W = ENNReal.ofReal w := (ENNReal.ofReal_toReal hW).symm
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hx0 with hx0' | hx0'
  · rw [hX', ← hx0', ENNReal.ofReal_zero, zero_mul]; exact bot_le
  have hc : 0 < x / δ := div_pos hx0' hδ0
  have h1 := h (x / δ) hc
  rw [hX', hΔ', hW', ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (inv_pos.2 hc).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  rw [hX', hΔ', hW', ← ENNReal.ofReal_mul hx0, ← ENNReal.ofReal_mul hδ0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : x / δ * δ + (x / δ)⁻¹ * w = x + δ * w / x := by
    field_simp
  rw [e] at h2
  have h3 : x ≤ δ * w / x := by linarith
  rw [le_div_iff₀ hx0'] at h3
  nlinarith

/-- **Cauchy–Schwarz in AM–GM form** on a set `S`: `2∫Z ≤ c ∫Z/M + c⁻¹ ∫ZM`. -/
theorem two_mul_lintegral_le_amgm {S : Set ℝ} {Z : ℝ → ℝ} (hZ : ∀ s, 0 < Z s) (hZm : Measurable Z)
    {M : ℝ → ℝ≥0∞} (hMm : Measurable M) (hM1 : ∀ s, 1 ≤ M s) {c : ℝ} (hc : 0 < c) :
    2 * ∫⁻ s in S, ENNReal.ofReal (Z s) ≤
      ENNReal.ofReal c * (∫⁻ s in S, ENNReal.ofReal (Z s) / M s) +
        ENNReal.ofReal c⁻¹ * ∫⁻ s in S, ENNReal.ofReal (Z s) * M s := by
  have hm : Measurable fun s => ENNReal.ofReal c * (ENNReal.ofReal (Z s) / M s) :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp hZm).div hMm)
  calc 2 * ∫⁻ s in S, ENNReal.ofReal (Z s) = ∫⁻ s in S, 2 * ENNReal.ofReal (Z s) :=
        (lintegral_const_mul' _ _ (by norm_num)).symm
    _ ≤ ∫⁻ s in S, (ENNReal.ofReal c * (ENNReal.ofReal (Z s) / M s) +
          ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (Z s) * M s)) :=
        lintegral_mono fun s => two_mul_ofReal_le_amgm (hZ s) (hM1 s) hc
    _ = (∫⁻ s in S, ENNReal.ofReal c * (ENNReal.ofReal (Z s) / M s)) +
          ∫⁻ s in S, ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (Z s) * M s) :=
        lintegral_add_left hm _
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ### Summability along shifted tails -/

/-- Summability of `i ↦ f(k − i)` does not depend on `k`. -/
theorem summable_int_shift {f : ℤ → ℝ} {k₀ : ℤ} (h : Summable fun i : ℕ => f (k₀ - i)) (k : ℤ) :
    Summable fun i : ℕ => f (k - i) := by
  rcases le_total k k₀ with hk | hk
  · set n := (k₀ - k).toNat with hn
    have hn' : (n : ℤ) = k₀ - k := Int.toNat_of_nonneg (by omega)
    have e : (fun i : ℕ => f (k - i)) = fun i : ℕ => (fun j : ℕ => f (k₀ - j)) (i + n) := by
      funext i; congr 1; push_cast; omega
    rw [e]
    exact (summable_nat_add_iff n).2 h
  · set n := (k - k₀).toNat with hn
    have hn' : (n : ℤ) = k - k₀ := Int.toNat_of_nonneg (by omega)
    have e : (fun i : ℕ => f (k₀ - i)) = fun i : ℕ => (fun j : ℕ => f (k - j)) (i + n) := by
      funext i; congr 1; push_cast; omega
    rw [e] at h
    exact (summable_nat_add_iff n).1 h

/-! ### The comparisons, pathwise -/

/-- **Proposition B9.1 (b), abstract pathwise form.** For a proper length metric `D`, a continuous path `w`, marks
`M ≥ 1` that are the cell marks of `D` (`M(s) = cellMark D Θ ⌈s − Θ⌉ (−ξ w(s))`), `J = ∫_{−∞}^t e^{ξw} ∈ (0, ∞)` and
`J R = ∫_{−∞}^t e^{ξw} M`: (1) `J ≤ R D(0, q)` for `|q| ≥ e^{t+5}`; (2) `B(0, e^{t−5}) ⊆ H•_ρ(0; D)` if `J R ≤ ρ`. -/
theorem envelope_geometry_abstract (hd : 2 ≤ d) {D : ContMetric d} (hDL : D.IsLength) [ProperSpace D.Space]
    {ξ Θ t : ℝ} {w : ℝ → ℝ} (hw : Continuous w) {M : ℝ → ℝ≥0∞} (hMm : Measurable M) (hM1 : ∀ s, 1 ≤ M s)
    (hM : ∀ s, M s = Marks.cellMark D Θ ⌈s - Θ⌉ (-ξ * w s)) {J R : ℝ≥0∞} (hJ0 : J ≠ 0) (hJt : J ≠ ⊤)
    (hJ : J = ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (ξ * w s)))
    (hW : J * R = ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (ξ * w s)) * M s) :
    (∀ q : Rd d, Real.exp (t + 5) ≤ ‖q‖ → J ≤ R * ENNReal.ofReal (D.1 (0, q))) ∧
      (∀ ρ : ℝ, J * R ≤ ENNReal.ofReal ρ → Metric.ball (0 : Rd d) (Real.exp (t - 5)) ⊆ Hull.hullClosed D 0 ρ) := by
  have hZm : Measurable fun s => Real.exp (ξ * w s) :=
    (Real.continuous_exp.comp (continuous_const.mul hw)).measurable
  have hJW : J ≤ J * R := by
    rw [hW, hJ]
    exact lintegral_mono fun s => le_mul_of_one_le_right' (hM1 s)
  constructor
  · intro q hq
    have hKt : t ≤ (⌈t - Θ⌉ : ℝ) + Θ := by have := Int.le_ceil (t - Θ); linarith
    have hKq : Marks.physR Θ ⌈t - Θ⌉ ≤ ‖q‖ := by
      refine le_trans (Real.exp_le_exp.2 ?_) hq
      have := Int.ceil_lt_add_one (t - Θ)
      linarith
    have hY : ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (ξ * w s)) / M s ≤ ENNReal.ofReal (D.1 (0, q)) :=
      (lintegral_mono_set (Iic_subset_Iic.2 hKt)).trans (lintegral_exp_div_le_metric hd hDL hM _ hKq)
    have hq0 : (0 : Rd d) ≠ q := by
      intro h
      rw [← h, norm_zero] at hq
      exact absurd hq (not_le.2 (Real.exp_pos _))
    have hΔ0 : ENNReal.ofReal (D.1 (0, q)) ≠ 0 := (ENNReal.ofReal_pos.2 (D.apply_pos hq0)).ne'
    have key : J * J ≤ ENNReal.ofReal (D.1 (0, q)) * (J * R) := by
      refine mul_self_le_of_amgm hΔ0 ENNReal.ofReal_ne_top fun c hc => ?_
      calc 2 * J = 2 * ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (ξ * w s)) := by rw [hJ]
        _ ≤ ENNReal.ofReal c * (∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (ξ * w s)) / M s) +
              ENNReal.ofReal c⁻¹ * ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (ξ * w s)) * M s :=
            two_mul_lintegral_le_amgm (fun s => Real.exp_pos _) hZm hMm hM1 hc
        _ ≤ ENNReal.ofReal c * ENNReal.ofReal (D.1 (0, q)) + ENNReal.ofReal c⁻¹ * (J * R) := by
            rw [hW]
            gcongr
    have key' : J * J ≤ J * (R * ENNReal.ofReal (D.1 (0, q))) := key.trans_eq (by ring)
    exact (ENNReal.mul_le_mul_iff_right hJ0 hJt).1 key'
  · intro ρ hρ
    have hK'le : (⌊t - 5 - (Θ + 4)⌋ : ℝ) + Θ ≤ t := by have := Int.floor_le (t - 5 - (Θ + 4)); linarith
    set K' := ⌊t - 5 - (Θ + 4)⌋ with hK'
    set C : ℤ → ℝ := fun j => Marks.physLam D Θ j + 2 * Marks.physU D Θ j with hC
    have hU : ∀ j, 0 ≤ Marks.physU D Θ j := fun j => ENNReal.toReal_nonneg
    have hC0 : ∀ j, 0 ≤ C j := fun j =>
      add_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg) (mul_nonneg zero_le_two (hU j))
    have hJpos : 0 < J := pos_iff_ne_zero.2 hJ0
    have hρpos : 0 < ρ := ENNReal.ofReal_pos.1 (lt_of_lt_of_le hJpos (hJW.trans hρ))
    have hsumE : ∑' i : ℕ, ENNReal.ofReal (C (K' + 2 - i)) ≤ ENNReal.ofReal ρ :=
      (tsum_cost_le_lintegral hd hDL hM K').trans ((lintegral_mono_set (Iic_subset_Iic.2 hK'le)).trans
        (hW ▸ hρ))
    have hsum0 : Summable fun i : ℕ => C (K' + 2 - i) := by
      have hne : ∑' i : ℕ, ENNReal.ofReal (C (K' + 2 - i)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsumE
      have := ENNReal.summable_toReal hne
      simpa only [ENNReal.toReal_ofReal (hC0 _)] using this
    have hsum : ∀ k : ℤ, Summable fun i : ℕ => Marks.physLam D Θ (k - i) + 2 * Marks.physU D Θ (k - i) :=
      fun k => summable_int_shift (f := C) hsum0 k
    have hball := Hull.ball_subset_hullClosed_shellS (Θ := Θ + 4) (Marks.isShellChain_physPath hd hDL Θ) hU hsum
      (t - 5)
    have hle : ∑' i : ℕ, C (K' + 2 - i) ≤ ρ := by
      have h3 : ENNReal.ofReal (∑' i : ℕ, C (K' + 2 - i)) ≤ ENNReal.ofReal ρ := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun i => hC0 _) hsum0]; exact hsumE
      exact (ENNReal.ofReal_le_ofReal_iff hρpos.le).1 h3
    have hshell : Hull.shellS C (Θ + 4) (t - 5) ≤ ∑' i : ℕ, C (K' + 2 - i) := by
      have hsplit : ∑' i : ℕ, C (K' + 2 - i) = C (K' + 2) + Hull.sumLE C (K' + 1) := by
        rw [hsum0.tsum_eq_zero_add, Hull.sumLE]
        congr 1
        · simp
        · exact tsum_congr fun i => by congr 1; push_cast; ring
      rw [hsplit, Hull.shellS, ← hK']
      have h1 := Int.floor_le (t - 5 - (Θ + 4))
      have h2 := Int.lt_floor_add_one (t - 5 - (Θ + 4))
      have hf1 : t - 5 - K' - (Θ + 4) ≤ 1 := by linarith
      have := mul_le_of_le_one_left (hC0 (K' + 2)) hf1
      linarith
    intro p hp
    exact Hull.hullClosed_mono (hshell.trans hle) (hball hp)

/-- **Proposition B9.1 (b), pathwise** for the environment (`c_E = 5`): on `Ω_good`, for a proper length metric `D`
whose cell marks are the local marks (PB7's (M3) link). -/
theorem envelope_geometry_pathwise [NeZero d] (hd : 2 ≤ d) {ξ a γ : ℝ} {L : DistRd d → ContMetric d}
    (hLm : Measurable L) (hξ : 0 < ξ) (ha : 0 < a) {D : ContMetric d} (hDL : D.IsLength) [ProperSpace D.Space]
    {ω : envSpace d} (hω : ω ∈ goodSet d a)
    (hmark : ∀ t : ℝ, Marks.envMark L a γ ξ t ω =
      Marks.cellMark D (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)) (u : ℝ) :
    (∀ q : Rd d, Real.exp (tClock ξ a ω u + 5) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ a ω u)) ≤ envR L a γ ξ ω u * ENNReal.ofReal (D.1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ a ω u)) * envR L a γ ξ ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ a ω u - 5)) ⊆ Hull.hullClosed D 0 ρ) := by
  have h1 : Measurable fun s : ℝ => ((s, ω) : ℝ × envSpace d) := measurable_id.prodMk measurable_const
  have hm2 := Marks.measurable_envMark hLm a γ ξ
  have hm3 := hm2.comp h1
  have hMm : Measurable fun s => Marks.envMark L a γ ξ s ω := by exact hm3
  exact envelope_geometry_abstract hd hDL ω.1.continuous hMm (fun s => Marks.one_le_markRaw _) hmark
    (ENNReal.ofReal_pos.2 (jInt_pos hξ ha hω _)).ne' ENNReal.ofReal_ne_top (ofReal_jInt_eq_lintegral hξ ha hω _)
    (ofReal_jInt_mul_envR hξ ha hω u)

end PB10

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Proposition B9.1 (b)** (`EnvelopeGeometryStatement`, with `c_E = 5`) under the standing hypotheses. -/
theorem envelopeGeometry [NeZero d] {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d}
    (hS : RadialSetting d ξ Q a γ D L) : EnvelopeGeometryStatement d ξ a γ L := by
  refine ⟨5, by norm_num, fun D' hD' => ?_⟩
  filter_upwards [hD'.mark_eq, hD'.isLength, hD'.proper, ae_goodSet a (Field.residualLaw d)]
    with ω hmark hlen hprop hgood u
  exact PB10.envelope_geometry_pathwise hS.two_le hS.covariant.measurable hS.xi_pos hS.a_pos hlen hgood hmark u

end ConformalDimension.Radial
