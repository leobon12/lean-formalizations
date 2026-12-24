import ChargeContinuity.Q9Cost
import ChargeContinuity.SkelPJoin
import ChargeContinuity.P4
import ChargeContinuity.B9
import ChargeContinuity.D1All
import ChargeContinuity.B6Main

/-!
# `StQ9`: the two alternatives

`main_of : StP2 K → StQ9 K`, `main : StQ9 K`. `St.alt` (`Q9Cost`) is the proof in one realization. `StP2` is used only for the jumps, with the weight one: for the pair `(s,t)` (from `E = D_s` to `D = D_t`), in the ball `B̄(0,2)`, with `δ = 1/X`, `H = k₀ = X`, `V = {1/150 ≤ |z| ≤ 11}` (`cmp_of`).
`n = ⌈T(1000X)⌉`, `T` from `PJoin.exists_large`; `C₁` is the constant of `StP2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped ENNReal

namespace ChargeContinuity.Q9
variable {d : ℕ}

/-- **the conclusion of `StP2` at weight one gives `Cmp`** -/
theorem cmp_of {M N : ExtMetric (Space d)} {reg rg : Space d → Prop} {C₀ ε a₀ : ℝ} (hrg : ∀ x, reg x → rg x) (hε : 0 ≤ ε) (h1 : Real.exp (-ε) ≤ 1 / 100) (h2 : Real.exp (-ε) ≤ a₀ / 100)
    (h : ∀ (P : ℝ → Space d) (u v : ℝ), IsPath N P u v → MapsTo P (Icc u v) (Metric.closedBall 0 2) → Metric.cthickening (Real.exp (-ε)) (P '' Icc u v) ⊆ inspC 0 1 → rg (P u) → rg (P v) → wlen N (fun _ => 1) P u v ≤ ENNReal.ofReal (Real.exp ε) →
      wdist M (fun _ => 1) (inspC 0 1) (P u) (P v) ≤ ENNReal.ofReal C₀ * wlen N (fun _ => 1) P u v + ENNReal.ofReal (Real.exp (-ε))) : Cmp M N reg C₀ (a₀ / 100) := by
  intro P u v hP hm hV hu hv hL
  have h3 := h P u v hP hm ((Metric.cthickening_mono h1 _).trans hV) (hrg _ hu) (hrg _ hv) (by
    rw [wlen_one hP]
    refine hL.trans ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε))
  rw [wdist_one, wlen_one hP] at h3
  exact h3.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h2))

variable [NeZero d]

/-- **`StQ9` from `StP2`** -/
theorem main_of (hd : 2 ≤ d) (K : NoiseKernel d) (hP2 : StP2 K) : StQ9 K := by
  obtain ⟨p₀, p₁, hp₀, hp₁, hP2⟩ := hP2
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ _ => ?_⟩⟩
  obtain ⟨C₀, c₀, Φ, C, c, hC₀, hc₀, hΦ, hC, hc, hP2⟩ := hP2 χ D a b β θ R hW φ 2 (by norm_num)
  refine ⟨C₀, hC₀, fun p' hp' => ?_⟩
  obtain ⟨T, hT, hlarge⟩ := PJoin.exists_large (C := C) (c := min c₀ c) hΦ (lt_min hc₀ hc) hp'
  refine ⟨fun X => max 1 (1 / c₀) * (T (1000 * X) + 1), ((hT.comp (A1.InT.id.const_mul (by norm_num : (1 : ℝ) ≤ 1000))).add (A1.InT.const le_rfl)).const_mul (le_max_left _ _), ?_⟩
  intro X hX t ht s hs hts Ω _ μ S
  have := S.isProbabilityMeasure
  have hX0 : 0 < X := by linarith
  have hkX : X ≤ 1000 * X := by linarith
  have hT0 : 0 < T (1000 * X) := hT.pos (hX.trans hkX)
  obtain ⟨e1, e2, -, e4, e5⟩ := hlarge (1000 * X) X⁻¹ (1000 * X) (hX.trans hkX) (inv_pos.2 hX0) (inv_le_one_of_one_le₀ hX) (by simpa using hkX) le_rfl ⌈T (1000 * X)⌉₊ (Nat.le_ceil _)
  set n : ℕ := ⌈T (1000 * X)⌉₊
  have hn : (n : ℝ) ≤ T (1000 * X) + 1 := (Nat.ceil_lt_add_one hT0.le).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcm : min c₀ c * X⁻¹ * n ≤ c₀ * X⁻¹ * n := by gcongr; exact min_le_left _ _
  have hnts : |s - t| * n ≤ c₀ := by
    rw [abs_sub_comm]
    have h1 : 0 < T (1000 * X) + 1 := by linarith
    have h2 : 1 ≤ c₀ * max 1 (1 / c₀) := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 (1 / c₀)) hc₀.le
      rwa [mul_one_div_cancel hc₀.ne'] at this
    have h3 : 0 < max 1 (1 / c₀) := lt_max_of_lt_left one_pos
    calc |t - s| * n ≤ (max 1 (1 / c₀) * (T (1000 * X) + 1))⁻¹ * (T (1000 * X) + 1) := by gcongr
      _ = (max 1 (1 / c₀))⁻¹ := by field_simp
      _ ≤ c₀ := by rw [inv_le_iff_one_le_mul₀ h3]; exact h2
  have hreg := fun r (hr : r ∈ Icc a b) => A7.ae_reg (hW.fam r (hW.pos_of_mem hr)) μ _ (P4.isAdmissible_nf hd S (.pin (pinA d)))
  refine ((hP2 S (gA S) (isWorkField_gA S) s hs t ht n hnts).of_ae (((hreg t ht).and (hreg s hs)).mono fun ω hr h => ?_)).le ?_
  swap
  · refine le_trans ?_ e1
    gcongr
    exact min_le_right _ _
  intro N G m f ho hB hC₁ hQ hm hf hnear Q p q hvis hspan
  have hM : Tkt.Reg (D t (gA S ω)).toExtMetric := hr.1
  have hN : Tkt.Reg (D s (gA S ω)).toExtMetric := hr.2
  set ε := c₀ * X⁻¹ * n with hε
  have h5 : 1000 * X + Φ (1 / X⁻¹) ≤ ε := e5.trans hcm
  have hΦ0 : 0 < Φ (1 / X⁻¹) := hΦ.pos (by simpa using hX)
  have hε0 : 0 ≤ ε := by linarith
  have hexp : Real.exp (-ε) ≤ 1 / (1000 * X) := (Real.exp_le_exp.2 (neg_le_neg hcm)).trans e2
  have g2 : 1 / (1000 * X) = X⁻¹ / 1000 := by field_simp
  have g3 := hB.a₀_ge
  have g4 : 0 < X⁻¹ := inv_pos.2 hX0
  rw [g2] at hexp
  refine St.alt ⟨ho, hQ, hm, hnear, hvis, hspan, hM, hN, hW.pos_of_mem ht, hf.smooth.continuous⟩ hC₁
    (cmp_of (rg := RegPt φ (gA S ω) (chg χ t) X⁻¹ X X) (fun x hx => hx.1.mono (inv_anti₀ (by linarith [ho.R_ge]) hB.R_le) hB.R_le hB.R_le) hε0 (by linarith [ho.a₀_le]) (by linarith [ho.a₀_pos]) fun P u v hP hm' hV hu hv hL => ?_)
  exact h P u v (inspC 0 1) (fun _ => 1) X⁻¹ X X hP hm' hV g4 (inv_le_one_of_one_le₀ hX) hX0.le hX0.le (by linarith) hu hv
    (fun x _ => ⟨one_pos, by simpa using hε0⟩) (fun x _ y _ _ => by simpa using mul_nonneg (Real.exp_pos ε).le (norm_nonneg (x - y))) hL

/-- **`StQ9`** -/
theorem main (hd : 2 ≤ d) (K : NoiseKernel d) : StQ9 K :=
  have hB5 : StB5 d K := B5.main (B3.main K)
  main_of hd K (P2.main hd K (B7.main hB5 (B6.main hB5)) (B9.main K) (D1.closed hd))

end ChargeContinuity.Q9
