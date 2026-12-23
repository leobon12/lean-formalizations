import NonposCharge.Proofs.S09StaA

/-!
# Lemma 9.6 (`lem:certstable`), stability of certificates

`certificate_stable` is the statement of the text; the constant is `C = 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-! Elementary facts, in a namespace of their own because other modules use the same names. -/

namespace Sta

theorem two_rpow_pos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

theorem self_mem_cbox (x : Space d) {r : ℝ} (hr : 0 ≤ r) : x ∈ cbox x r := fun i => by simpa using hr

theorem cbox_sub_cbox {x : Space d} {r s : ℝ} (h : r ≤ s) : cbox x r ⊆ cbox x s := fun _ hz i => (hz i).trans h

theorem mem_cbox_trans {x y z : Space d} {r s : ℝ} (hz : z ∈ cbox y r) (hy : y ∈ cbox x s) : z ∈ cbox x (s + r) := fun i => by
  have h1 := hz i; have h2 := hy i
  calc |z i - x i| = |(y i - x i) + (z i - y i)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 h1)

theorem annA_sub {r : ℝ} (hr : 16 ≤ r) : (annA : Set (Space d)) ⊆ cbox 0 r := fun _ hx => cbox_sub_cbox hr hx.1

theorem sub_supNhd {T : Set (Space d)} {r : ℝ} (hr : 0 ≤ r) : T ⊆ supNhd T r := fun x hx => ⟨x, hx, self_mem_cbox x hr⟩

theorem supNhd_sub {T : Set (Space d)} {r s : ℝ} (hT : T ⊆ cbox 0 s) : supNhd T r ⊆ cbox 0 (s + r) :=
  fun _ ⟨_, hy, hx⟩ => mem_cbox_trans hx (hT hy)

/-- If `C_r(v) ⊂ C_s`, then `C_{r+t}(v) ⊂ C_{s+t}`. -/
theorem cbox_add_sub {v : Space d} {r s t : ℝ} (hr : 0 ≤ r) (h : cbox v r ⊆ cbox (0 : Space d) s) :
    cbox v (r + t) ⊆ cbox (0 : Space d) (s + t) := fun z hz i => by
  have h1 := h (show (WithLp.toLp 2 fun i => v i + r : Space d) ∈ cbox v r from fun i => by simp [abs_of_nonneg hr]) i
  have h2 := h (show (WithLp.toLp 2 fun i => v i - r : Space d) ∈ cbox v r from fun i => by simp [abs_of_nonneg hr]) i
  have h3 := hz i
  simp only [PiLp.zero_apply, sub_zero] at h1 h2 ⊢
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.2, h2.1, h3.1, h3.2]

theorem rpow_half_le (l : ℕ) : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) l; linarith)

theorem rpow_neg_le (l : ℕ) : (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) l; linarith)

theorem rpow_neg_le_half {l : ℕ} (hl : 1 ≤ l) : (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 2 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  calc (2 : ℝ) ^ (-(l : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_neg_one]; norm_num

end Sta

open Sta

variable {ξ q M a c c' : ℝ} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)} {g : Space d → ℝ} {L L' : ℕ} {n : ℕ∞}

theorem bound_shift {b B : ℝ} (hK : StabConst L L' M b B) (hM : 0 ≤ M) {i : ℕ} (hi : 1 ≤ i) {s t : ℝ} (hs : |s| ≤ L * i)
    (ht : |t| ≤ M) : |s + t| ≤ L' * i := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h := hK.bound
  calc |s + t| ≤ L * i + M := (abs_add_le _ _).trans (add_le_add hs ht)
    _ ≤ (L + M) * i := by nlinarith
    _ ≤ L' * i := mul_le_mul_of_nonneg_right h (by linarith)

/-- The first part of Lemma 9.6. -/
theorem certified_shift (hξ : 0 < ξ) (ha : 1 ≤ a) (hM : 0 ≤ M)
    (hL' : 1 * a ^ 2 * Real.exp (2 * ξ * M) * (L + M + 1) ≤ L') (hD : IsLocallyRegular D) (hE : IsLocallyRegular E)
    (hg : Continuous g) (hc : c ∈ Icc a⁻¹ a) (hc' : c' ∈ Icc a⁻¹ a) (hgM : ∀ x ∈ annA, |g x| ≤ M)
    (h : Certified ξ q L n η D E) :
    Certified ξ q L' n (fun l x => η l x + g x) (weylMet D fun x => c * Real.exp (ξ * g x))
      (weylMet E fun x => c' * Real.exp (ξ * g x)) := by
  have hK := stabConst hξ ha hM h.one_le hL'
  have ha0 : 0 < a := by linarith
  have hcont : ∀ k : ℝ, Continuous fun x => k * Real.exp (ξ * g x) := fun k =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hg))
  have hpos : ∀ k ∈ Icc a⁻¹ a, ∀ x, 0 < k * Real.exp (ξ * g x) := fun k hk x =>
    mul_pos ((inv_pos.2 ha0).trans_le hk.1) (Real.exp_pos _)
  have hup : ∀ U : Set (Space d), U ⊆ annA → ∀ z ∈ U, c' * Real.exp (ξ * g z) ≤ a * Real.exp (ξ * M) := fun U hU z hz =>
    (weight_mem hξ ha hc' (hgM z (hU hz))).2
  have hgs : ∀ l : ℕ, ∀ x ∈ annA, gFun ξ q η n l x ≤
      ENNReal.ofReal (Real.exp (ξ * M)) * gFun ξ q (fun l x => η l x + g x) n l x := fun l x hx => gFun_le_shift hξ (hgM x hx)
  refine ⟨hK.one_le.trans hK.le, fun i hi x hx => ?_, fun l hl hln X hX x hx y hy hxy => ?_, fun l hl hln T hT hTc hTA x hx y hy => ?_,
    fun l j hl hlj hjn r v hr hv x hx y hy => ?_, fun l hl hln T hT hTc hTA x hx y hy => ?_⟩
  · exact bound_shift hK hM (hK.one_le.trans (hK.le.trans hi)) (h.bound i (hK.le.trans hi) x hx) (hgM x hx)
  · have h1 := hK.low (uFun_pos_all ξ q η l x) (uFun_shift_le (q := q) (η := η) (l := l) hξ (hgM x hx))
    refine h1.trans ?_
    rcases hX with rfl | rfl
    · exact (mul_le_mul' le_rfl (h.lower l (hK.le.trans hl) hln D (Or.inl rfl) x hx y hy hxy)).trans
        (mul_le_intDist_weylMet hD (hcont c) (hpos c hc) (fun z hz => (weight_mem hξ ha hc (hgM z hz)).1) x y)
    · exact (mul_le_mul' le_rfl (h.lower l (hK.le.trans hl) hln E (Or.inr rfl) x hx y hy hxy)).trans
        (mul_le_intDist_weylMet hE (hcont c') (hpos c' hc') (fun z hz => (weight_mem hξ ha hc' (hgM z hz)).1) x y)
  · have hTA' := (sub_supNhd (T := T) (two_rpow_pos (-(l : ℝ) / 2)).le).trans hTA
    exact (intDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos (hup _ hTA) x y).trans
      (hK.up (hK.one_le.trans (hK.le.trans hl)) (hgs l x (hTA' hx)) (hgs l y (hTA' hy))
        (h.connect l (hK.le.trans hl) hln T hT hTc hTA x hx y hy))
  · have hrA : cbox v r ⊆ annA := (cbox_sub_cbox (by linarith [two_rpow_pos (-(l : ℝ) / 2)])).trans hv
    have hjl : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ (2 : ℝ) ^ (-(l : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have : (l : ℝ) ≤ j := by exact_mod_cast hlj
                                                         linarith)
    have hsm : ∀ z ∈ cbox v r, cbox z ((2 : ℝ) ^ (-(j : ℝ) / 2)) ⊆ annA := fun z hz p hp =>
      hv (cbox_sub_cbox (by linarith) (mem_cbox_trans hp hz))
    obtain ⟨x', hx', y', hy', h1, h2, h3⟩ := h.cubes l j (hK.le.trans hl) hlj hjn r v hr hv x hx y hy
    refine ⟨x', hx', y', hy', ?_, ?_, ?_⟩
    · exact (intDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos (hup _ (hsm x hx)) x x').trans
        ((mul_le_mul' le_rfl h1).trans (hK.g_le (hgs j x (hrA hx))))
    · exact (intDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos (hup _ (hsm y hy)) y y').trans
        ((mul_le_mul' le_rfl h2).trans (hK.g_le (hgs j y (hrA hy))))
    · exact (intDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos (hup _ ((cbox_sub_cbox
        (by linarith [two_rpow_pos (5 - (j : ℝ))])).trans hrA)) x' y').trans
        (hK.up (hK.one_le.trans (hK.le.trans hl)) (hgs l x (hrA hx)) (hgs l y (hrA hy)) h3)
  · exact (intSetDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos (hup _ hTA)).trans
      ((mul_le_mul' le_rfl (h.coarse l (hK.le.trans hl) hln T hT hTc hTA x hx y hy)).trans
        (hK.pow_le (hK.one_le.trans (hK.le.trans hl))))

/-- The second part of Lemma 9.6, certificates with margins. -/
theorem certifiedM_shift (hξ : 0 < ξ) (ha : 1 ≤ a) (hM : 0 ≤ M)
    (hL' : 1 * a ^ 2 * Real.exp (2 * ξ * M) * (L + M + 1) ≤ L') (hD : IsLocallyRegular D) (hE : IsLocallyRegular E)
    (hg : Continuous g) (hc : c ∈ Icc a⁻¹ a) (hc' : c' ∈ Icc a⁻¹ a) (hgM : ∀ x ∈ cbox (0 : Space d) 20, |g x| ≤ M)
    (h : CertifiedM ξ q L n η D E) :
    CertifiedM ξ q L' n (fun l x => η l x + g x) (weylMet D fun x => c * Real.exp (ξ * g x))
      (weylMet E fun x => c' * Real.exp (ξ * g x)) := by
  have hK := stabConst hξ ha hM h.one_le hL'
  have ha0 : 0 < a := by linarith
  have hcont : ∀ k : ℝ, Continuous fun x => k * Real.exp (ξ * g x) := fun k =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hg))
  have hpos : ∀ k ∈ Icc a⁻¹ a, ∀ x, 0 < k * Real.exp (ξ * g x) := fun k hk x =>
    mul_pos ((inv_pos.2 ha0).trans_le hk.1) (Real.exp_pos _)
  have hup : ∀ U : Set (Space d), U ⊆ cbox 0 20 → ∀ z ∈ U, c' * Real.exp (ξ * g z) ≤ a * Real.exp (ξ * M) := fun U hU z hz =>
    (weight_mem hξ ha hc' (hgM z (hU hz))).2
  have hgs : ∀ l : ℕ, ∀ x ∈ cbox (0 : Space d) 20, gFun ξ q η n l x ≤
      ENNReal.ofReal (Real.exp (ξ * M)) * gFun ξ q (fun l x => η l x + g x) n l x := fun l x hx => gFun_le_shift hξ (hgM x hx)
  have h17 : cbox (0 : Space d) 17 ⊆ cbox 0 20 := cbox_sub_cbox (by norm_num)
  have hTs : ∀ (l : ℕ) (T : Set (Space d)), supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA → ∀ s ≤ (1 : ℝ), supNhd T s ⊆ cbox 0 20 :=
    fun l T hTA s hs => (supNhd_sub (((sub_supNhd (two_rpow_pos (-(l : ℝ) / 2)).le).trans hTA).trans (annA_sub le_rfl))).trans
      (cbox_sub_cbox (by linarith))
  refine ⟨hK.one_le.trans hK.le, fun i hi x hx => ?_, fun l hl hln X hX x hx y hxy => ?_, fun l hl hln T hT hTc hTA x hx y hy => ?_,
    fun l j hl hlj hjn r v hr hv x hx y hy => ?_, fun l hl hln T hT hTc hTA x hx y hy => ?_⟩
  · exact bound_shift hK hM (hK.one_le.trans (hK.le.trans hi)) (h.bound i (hK.le.trans hi) x hx) (hgM x (h17 hx))
  · have hl1 : 1 ≤ l := hK.one_le.trans (hK.le.trans hl)
    have h2 := rpow_neg_le_half hl1
    have hϱ : 0 < 3 * (2 : ℝ) ^ (-(l : ℝ)) := by linarith [two_rpow_pos (-(l : ℝ))]
    have hsm : ∀ z ∈ cbox x (3 * (2 : ℝ) ^ (-(l : ℝ))), |g z| ≤ M := fun z hz =>
      hgM z (cbox_sub_cbox (by linarith) (mem_cbox_trans hz hx))
    refine (hK.low (uFun_pos_all ξ q η l x) (uFun_shift_le (q := q) (η := η) (l := l) hξ (hgM x (h17 hx)))).trans ?_
    rcases hX with rfl | rfl
    · exact weylMet_exit hD (hcont c) (hpos c hc) hϱ (fun z hz => (weight_mem hξ ha hc (hsm z hz)).1)
        (fun y hy => h.lower l (hK.le.trans hl) hln D (Or.inl rfl) x hx y hy) hxy
    · exact weylMet_exit hE (hcont c') (hpos c' hc') hϱ (fun z hz => (weight_mem hξ ha hc' (hsm z hz)).1)
        (fun y hy => h.lower l (hK.le.trans hl) hln E (Or.inr rfl) x hx y hy) hxy
  · have hs := hTs l T hTA
    have h1 := hs _ (rpow_neg_le l)
    exact (intDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos
      (hup _ (hs _ (by linarith [rpow_half_le l]))) x y).trans
      (hK.up (hK.one_le.trans (hK.le.trans hl)) (hgs l x (h1 hx)) (hgs l y (h1 hy))
        (h.connect l (hK.le.trans hl) hln T hT hTc hTA x hx y hy))
  · have hr0 : 0 ≤ r := (two_rpow_pos _).le.trans hr
    have hrA : cbox v r ⊆ cbox (0 : Space d) 16 :=
      ((cbox_sub_cbox (by linarith [two_rpow_pos (-(l : ℝ) / 2)])).trans hv).trans (annA_sub le_rfl)
    have hbig : ∀ s ≤ (4 : ℝ), cbox v (r + s) ⊆ cbox (0 : Space d) 20 := fun s hs =>
      (cbox_add_sub hr0 hrA).trans (cbox_sub_cbox (by linarith))
    have h1 := rpow_neg_le j
    have h2 := rpow_half_le j
    have hsm : ∀ z ∈ cbox v (r + (2 : ℝ) ^ (-(j : ℝ))), cbox z (1 / 2 * (2 : ℝ) ^ (-(j : ℝ) / 2)) ⊆ cbox (0 : Space d) 20 :=
      fun z hz p hp => hbig ((2 : ℝ) ^ (-(j : ℝ)) + 1 / 2 * (2 : ℝ) ^ (-(j : ℝ) / 2)) (by linarith)
        (by rw [← add_assoc]; exact mem_cbox_trans hp hz)
    have hz20 := hbig ((2 : ℝ) ^ (-(j : ℝ))) (by linarith)
    obtain ⟨x', hx', y', hy', h3, h4, h5⟩ := h.cubes l j (hK.le.trans hl) hlj hjn r v hr hv x hx y hy
    refine ⟨x', hx', y', hy', ?_, ?_, ?_⟩
    · exact (intDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos (hup _ (hsm x hx)) x x').trans
        ((mul_le_mul' le_rfl h3).trans (hK.g_le (hgs j x (hz20 hx))))
    · exact (intDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos (hup _ (hsm y hy)) y y').trans
        ((mul_le_mul' le_rfl h4).trans (hK.g_le (hgs j y (hz20 hy))))
    · exact (intDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos (hup _ ((cbox_sub_cbox
        (by linarith [two_rpow_pos (6 - (j : ℝ))])).trans (hrA.trans (cbox_sub_cbox (by norm_num))))) x' y').trans
        (hK.up (hK.one_le.trans (hK.le.trans hl)) (hgs l x (hz20 hx)) (hgs l y (hz20 hy)) h5)
  · exact (intSetDist_weylMet_le_mul hE (hcont c') (hpos c' hc') hK.B_pos
      (hup _ (hTs l T hTA _ (by linarith [rpow_half_le l])))).trans
      ((mul_le_mul' le_rfl (h.coarse l (hK.le.trans hl) hln T hT hTc hTA x hx y hy)).trans
        (hK.pow_le (hK.one_le.trans (hK.le.trans hl))))

set_option linter.unusedVariables false in
/-- **Lemma 9.6** (`lem:certstable`), stability of certificates, with `C = 1`. Not used: `3 ≤ d` and the continuity of `η_ℓ`. -/
theorem certificate_stable (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (a M : ℝ), 1 ≤ a → 0 ≤ M → ∀ L' : ℕ,
      C * a ^ 2 * Real.exp (2 * ξ * M) * (L + M + 1) ≤ L' →
      ∀ (n : ℕ∞) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D →
        IsLocallyRegular E → ∀ g : Space d → ℝ, Continuous g → ∀ c ∈ Icc a⁻¹ a, ∀ c' ∈ Icc a⁻¹ a,
        ((∀ x ∈ annA, |g x| ≤ M) → Certified ξ q L n η D E →
          Certified ξ q L' n (fun l x => η l x + g x) (weylMet D fun x => c * Real.exp (ξ * g x))
            (weylMet E fun x => c' * Real.exp (ξ * g x))) ∧
        ((∀ x ∈ cbox (0 : Space d) 20, |g x| ≤ M) → CertifiedM ξ q L n η D E →
          CertifiedM ξ q L' n (fun l x => η l x + g x) (weylMet D fun x => c * Real.exp (ξ * g x))
            (weylMet E fun x => c' * Real.exp (ξ * g x))) :=
  ⟨1, one_pos, fun _ _ _ ha hM _ hL' _ _ _ _ _ hD hE _ hg _ hc _ hc' =>
    ⟨fun hgM h => certified_shift hξ ha hM hL' hD hE hg hc hc' hgM h,
      fun hgM h => certifiedM_shift hξ ha hM hL' hD hE hg hc hc' hgM h⟩⟩

end NonposCharge.Proofs
