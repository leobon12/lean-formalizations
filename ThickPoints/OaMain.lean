import ThickPoints.SkelRT3
import NonposCharge.Proofs.S08Clo
import NonposCharge.Proofs.S06InsLevel
import NonposCharge.Proofs.S05CorA

/-! # Steps E1 and E2: a path pays for a shell, and a cheap edge stays low at all later depths

`shell_le` is E1 for piecewise `C¹` paths, `edge_bound` is E2 with an explicit error. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Oa

variable {d : ℕ}

/-- E1 for piecewise `C¹` paths. -/
theorem shell_le {ξ : ℝ} (hξ : 0 < ξ) {f g : Space d → ℝ} (hg : Continuous g) {m : ℕ} {w p p' : Space d} {Q : ℝ → Space d} {b : ℝ}
    (hQ : HigherDimLFPP.IsPcwC1Path Q p p') (hin : ∃ s ∈ Icc (0 : ℝ) 1, Q s ∈ cbox w ((2 : ℝ) ^ (-(m : ℝ))))
    (hout : ∃ s ∈ Icc (0 : ℝ) 1, Q s ∉ obox w ((2 : ℝ) ^ (1 - (m : ℝ)))) (hb : ∀ y ∈ cbox w ((2 : ℝ) ^ (1 - (m : ℝ))), b + g y ≤ f y) :
    ENNReal.ofReal (Real.exp (ξ * b)) * shellCross ξ g m w ≤ weightedLength ξ f Q := by
  obtain ⟨u, hu, v, hv, harm⟩ := NonposCharge.Proofs.exists_arm hQ.continuousOn w (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(m : ℝ) < 1 - m)) hin hout
  calc ENNReal.ofReal (Real.exp (ξ * b)) * shellCross ξ g m w
      ≤ ENNReal.ofReal (Real.exp (ξ * b)) * ∫⁻ s in Icc u v, NonposCharge.Proofs.lenDensity ξ g Q s := by
        gcongr; exact NonposCharge.Proofs.setDistance_le_arm ξ hg hQ hu.1 hv.2 harm
    _ = ∫⁻ s in Icc u v, ENNReal.ofReal (Real.exp (ξ * b)) * NonposCharge.Proofs.lenDensity ξ g Q s :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in Icc u v, NonposCharge.Proofs.lenDensity ξ f Q s := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        rw [NonposCharge.Proofs.lenDensity, NonposCharge.Proofs.lenDensity, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, ← mul_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb _ (harm.2.1 s hs).1) hξ.le)) (norm_nonneg _))
    _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, NonposCharge.Proofs.lenDensity ξ f Q s := lintegral_mono_set (Icc_subset_Icc hu.1 hv.2)
    _ = weightedLength ξ f Q := (NonposCharge.Proofs.weightedLength_eq_lenDensity ξ f Q).symm

/-- **E1.** -/
theorem main_E1 : RT3.StE1 := fun _ _ hξ _ _ _ hg _ _ _ _ _ _ hQ hin hout hb =>
  shell_le hξ hg (NonposCharge.Proofs.IsPolygonal.isPcw hQ) hin hout hb

/-- The arithmetic of E2: `u = 2^{-(1+1/200)j} a_{N-j}` against `C₁ 2^{-k} a_{N-k}`. -/
theorem numeric {ξ q b C C₁ A A' j k : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁) (hA : 0 < A) (hA' : 0 < A')
    (hratio : A' / A ≤ C * (2 : ℝ) ^ (-((1 - ξ * q) - 1 / 100) * (j - k)))
    (h : Real.exp (ξ * b) * ((2 : ℝ) ^ (-(1 + 1 / 200) * j) * A) ≤ C₁ * (2 : ℝ) ^ (-k) * A') :
    ξ * b ≤ Real.log (C₁ * C) + Real.log 2 * (j / 200 + (ξ * q + 1 / 100) * (j - k)) := by
  have h2 (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x
  have h1 := Real.log_le_log (by have := h2 (-(1 + 1 / 200) * j); positivity) h
  have h3 := Real.log_le_log (div_pos hA' hA) hratio
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (h2 _) hA).ne', Real.log_exp, Real.log_mul (h2 _).ne' hA.ne', Real.log_rpow two_pos,
    Real.log_mul (mul_pos hC₁ (h2 _)).ne' hA'.ne', Real.log_mul hC₁.ne' (h2 _).ne', Real.log_rpow two_pos] at h1
  rw [Real.log_div hA'.ne' hA.ne', Real.log_mul hC.ne' (h2 _).ne', Real.log_rpow two_pos] at h3
  rw [Real.log_mul hC₁.ne' hC.ne']
  linarith

/-- E2 with an explicit error, for piecewise `C¹` paths: `C` is the constant of the third part of `normalizers_comparable` for `δ = 1/100`. -/
theorem edge_bound [NeZero d] {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {C C₁ : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (hratio : ∀ t u : ℝ≥0, S.a ξ (t + u) / S.a ξ t ≤ C * (2 : ℝ) ^ (-(chi K ξ - 1 / 100) * u))
    (D : DepthParam d) (hP₀ : IsRoutePoly d D.P₀) {ω : Ω} {N k j : ℕ} (hkj : k < j) (hjN : j ≤ N)
    (hsk : ∀ y, S.H 0 N y ω = S.H 0 k y ω + S.H k N y ω) (hsj : ∀ y, S.H 0 N y ω = S.H 0 j y ω + S.H j N y ω)
    (hOk : S.eventO ξ D (N : ℝ≥0) k ω) (hSj : S.eventS ξ D (N : ℝ≥0) j ω) (hOj : S.eventO ξ D (N : ℝ≥0) j ω)
    {x : Space d} (hxD : cbox x (D.P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) ⊆ D.geo.dom) {Q : ℝ → Space d} {p p' : Space d}
    (hQ : HigherDimLFPP.IsPcwC1Path Q p p') (hQx : MapsTo Q (Icc 0 1) (cbox x (D.P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)))))
    (hfar : ∃ i, 3 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |p i - p' i|)
    (hlen : weightedLength ξ (fun y => S.H k N y ω) Q ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(k : ℝ)) * S.a ξ ((N : ℝ≥0) - k)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    S.H 0 j (Q s) ω ≤ S.H 0 k x ω + charge K ξ * ((j - k : ℝ) * Real.log 2) + (Real.log (C₁ * C) + Real.log 2 * N / 40) / ξ := by
  have hkN : k ≤ N := hkj.le.trans hjN
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hkj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set r : ℝ := (2 : ℝ) ^ (-(j : ℝ)) with hrdef
  set R : ℝ := (2 : ℝ) ^ (-(k : ℝ)) with hRdef
  have hr : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 k.cast_nonneg)
  have h2r : (2 : ℝ) ^ (1 - (j : ℝ)) = 2 * r := by rw [hrdef, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  have hrR : 2 * r ≤ R := by rw [← h2r]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hR : 0 < R := by linarith
  have hP (i : ℕ) : 128 ≤ D.P₀.eval (i : ℝ) := by
    have h1 := hP₀.le_eval i i.cast_nonneg
    have h2 : 0 ≤ rOne d := by unfold rOne rZero; positivity
    linarith
  set z := Q s with hz
  have hzx := hQx hs
  have hzD : z ∈ D.geo.dom := hxD hzx
  have hxx : x ∈ D.geo.domPlus := ⟨x, hxD fun i => by simpa using mul_nonneg (by linarith [hP k]) hR.le, fun i => by simp⟩
  obtain ⟨n, hn⟩ := NonposCharge.Proofs.exists_mem_cbox_half hr z
  set w := latPt r n with hw
  have hwD : w ∈ D.geo.domPlus := ⟨z, hzD, fun i => by rw [abs_sub_comm]; linarith [hn i]⟩
  -- the two coarse fields near `w`
  set δ : ℝ := Real.log 2 / (200 * ξ) * N with hδ
  have hδle (i : ℕ) (hi : i ≤ N) : Real.log 2 / (200 * ξ) * i ≤ δ := by
    have : (i : ℝ) ≤ N := by exact_mod_cast hi
    rw [hδ]; gcongr
  set b : ℝ := S.H 0 j z ω - S.H 0 k x ω - 2 * δ with hb
  have hbd : ∀ y ∈ cbox w ((2 : ℝ) ^ (1 - (j : ℝ))), b + S.H j N y ω ≤ S.H k N y ω := by
    intro y hy
    rw [h2r] at hy
    have hyz : ∀ i, |z i - y i| ≤ 5 / 2 * r := fun i => by
      have h1 := abs_le.1 (hy i)
      have h2 := abs_le.1 (hn i)
      exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have hyx : ∀ i, |y i - x i| ≤ D.P₀.eval (k : ℝ) * R + 5 / 2 * r := fun i => by
      have h1 := abs_le.1 (hyz i)
      have h2 := abs_le.1 (hzx i)
      exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have hyD : y ∈ D.geo.domPlus := ⟨z, hzD, fun i => by rw [abs_sub_comm]; linarith [hyz i]⟩
    have h1 := (abs_le.1 (hOj.1 z ⟨z, hzD, fun i => by simp⟩ y hyD fun i => (hyz i).trans (by nlinarith [hP j]))).2
    have h2 := (abs_le.1 (hOk.1 y hyD x hxx fun i => (hyx i).trans (by nlinarith [hP k]))).2
    linarith [hsk y, hsj y, hδle j hjN, hδle k hkN]
  -- one end of the path is outside
  have hout : ∃ s ∈ Icc (0 : ℝ) 1, Q s ∉ obox w ((2 : ℝ) ^ (1 - (j : ℝ))) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hfar
    have h0 := hcon 0 (left_mem_Icc.2 zero_le_one) i
    have h1 := hcon 1 (right_mem_Icc.2 zero_le_one) i
    rw [hQ.source, h2r] at h0
    rw [hQ.target, h2r] at h1
    have h0 := abs_lt.1 h0
    have h1 := abs_lt.1 h1
    have : |p i - p' i| < 4 * r := abs_lt.2 ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩
    linarith
  have hE := shell_le hξ (S.continuous_H (by exact_mod_cast hjN : (j : ℝ) ≤ N) ω) hQ
    ⟨s, hs, fun i => (hn i).trans (by linarith)⟩ hout hbd
  have hSn := hSj n hwD
  rw [NNReal.coe_natCast] at hSn
  have ha (t : ℝ≥0) := S.a_pos hξ t
  have hmain : Real.exp (ξ * b) * ((2 : ℝ) ^ (-(1 + 1 / 200) * (j : ℝ)) * S.a ξ ((N : ℝ≥0) - j)) ≤ C₁ * R * S.a ξ ((N : ℝ≥0) - k) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by have := ha ((N : ℝ≥0) - k); positivity)).1 ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (mul_le_mul' le_rfl hSn).trans (hE.trans hlen)
  have hrat := hratio ((N : ℝ≥0) - j) ((j : ℝ≥0) - k)
  have hsum : (N : ℝ≥0) - j + (j - k) = N - k := tsub_add_tsub_cancel (by exact_mod_cast hjN) (by exact_mod_cast hkj.le)
  rw [hsum, NNReal.coe_sub (by exact_mod_cast hkj.le), NNReal.coe_natCast, NNReal.coe_natCast, chi] at hrat
  have hnum := numeric hC hC₁ (ha _) (ha _) hrat hmain
  have hfin : ξ * b + ξ * (2 * δ) ≤ ξ * (charge K ξ * ((j - k : ℝ) * Real.log 2)) + (Real.log (C₁ * C) + Real.log 2 * N / 40) := by
    have h1 : ξ * (2 * δ) = Real.log 2 * N / 100 := by rw [hδ]; field_simp; ring
    rw [h1]
    have h2 : Real.log 2 * (j / 200 + 1 / 100 * (j - k)) ≤ Real.log 2 * (3 * N / 200) :=
      mul_le_mul_of_nonneg_left (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) hlog.le
    linarith
  have h3 : b + 2 * δ ≤ charge K ξ * ((j - k : ℝ) * Real.log 2) + (Real.log (C₁ * C) + Real.log 2 * N / 40) / ξ := by
    rw [← mul_le_mul_iff_right₀ hξ, mul_add, mul_add, mul_div_cancel₀ _ hξ.ne']
    exact hfin
  linarith

/-- E2 for piecewise `C¹` paths, with the error `ε N / ξ` for any `ε ≥ 1/50`; `main_E2` is the case `ε = 1` and polygonal paths. -/
theorem edge_tube [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {C₁ : ℝ} (hC₁ : 0 < C₁) {ε : ℝ} (hε : 1 / 50 ≤ ε) :
    ∃ N₁ : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (D : DepthParam d) (ω : Ω) (N k : ℕ), IsRoutePoly d D.P₀ → N₁ ≤ N → k ≤ N →
      (∀ j : ℕ, j ≤ N → ∀ y, S.H 0 N y ω = S.H 0 j y ω + S.H j N y ω) →
      (∀ j : ℕ, k ≤ j → j ≤ N → S.eventS ξ D (N : ℝ≥0) j ω ∧ S.eventO ξ D (N : ℝ≥0) j ω) →
      ∀ x : Space d, cbox x (D.P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) ⊆ D.geo.dom →
        ∀ (Q : ℝ → Space d) (p p' : Space d), HigherDimLFPP.IsPcwC1Path Q p p' → MapsTo Q (Icc 0 1) (cbox x (D.P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)))) →
          (∃ i, 3 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |p i - p' i|) →
          weightedLength ξ (fun y => S.H k N y ω) Q ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(k : ℝ)) * S.a ξ ((N : ℝ≥0) - k)) →
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : ℕ, k ≤ j → j ≤ N →
            S.H 0 j (Q s) ω ≤ S.H 0 k x ω + charge K ξ * ((j - k : ℝ) * Real.log 2) + ε * N / ξ := by
  obtain ⟨C, hC, hratio⟩ := (NonposCharge.Proofs.normalizers_comparable.{0, 0, _, 0} hd K hξ hq).2.2.1 (1 / 100) (by norm_num)
  have hlog1 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hlog0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨⌈400 * Real.log (C₁ * C)⌉₊, fun {Ω _ P} S D ω N k hP₀ hN hkN hsplit hev x hxD Q p p' hQ hQx hfar hlen s hs j hkj hjN => ?_⟩
  have hN' : 400 * Real.log (C₁ * C) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hεN : 1 / 50 * (N : ℝ) ≤ ε * N := mul_le_mul_of_nonneg_right hε hN0
  rcases hkj.eq_or_lt with rfl | hlt
  · have hPk : 0 ≤ D.P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
      have h1 := hP₀.le_eval k k.cast_nonneg
      have h2 : 0 ≤ rOne d := by unfold rOne rZero; positivity
      exact mul_nonneg (by linarith) (Real.rpow_nonneg two_pos.le _)
    have h := (abs_le.1 ((hev k le_rfl hkN).2.1 (Q s) ⟨Q s, hxD (hQx hs), fun i => by simp⟩ x
      ⟨x, hxD fun i => by simpa using hPk, fun i => by simp⟩ fun i => (hQx hs i).trans (by linarith))).2
    have hle : Real.log 2 / (200 * ξ) * k ≤ ε * N / ξ := by
      have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
      rw [show Real.log 2 / (200 * ξ) * k = Real.log 2 / 200 * k / ξ by field_simp]
      refine div_le_div_of_nonneg_right (le_trans ?_ hεN) hξ.le
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [sub_self, zero_mul, mul_zero, add_zero]
    linarith
  · refine (edge_bound hξ hC hC₁ S (fun t u => (hratio S t u).2) D hP₀ hlt hjN (hsplit k hkN) (hsplit j hjN) (hev k le_rfl hkN).2
      (hev j hkj hjN).1 (hev j hkj hjN).2 hxD hQ hQx hfar hlen hs).trans ?_
    have : (Real.log (C₁ * C) + Real.log 2 * N / 40) / ξ ≤ ε * N / ξ := by
      refine div_le_div_of_nonneg_right (le_trans ?_ hεN) hξ.le
      nlinarith
    linarith

/-- **E2.** -/
theorem main_E2 : RT3.StE2 := by
  intro d _ hd K ξ hξ hq P₀ hP₀ C₁ hC₁
  obtain ⟨N₁, h⟩ := edge_tube.{0} hd K hξ hq hC₁ (ε := 1) (by norm_num)
  refine ⟨N₁, fun {Ω _ P} S D ω N k hD hN hkN hsplit hev x hxD Q p p' hQ hQx hfar hlen s hs j hkj hjN => ?_⟩
  subst hD
  have := h S D ω N k hP₀ hN hkN hsplit hev x hxD Q p p' (NonposCharge.Proofs.IsPolygonal.isPcw hQ) hQx hfar hlen s hs j hkj hjN
  rwa [one_mul] at this

end ThickPoints.Oa
