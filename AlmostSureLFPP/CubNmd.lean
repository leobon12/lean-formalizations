import AlmostSureLFPP.CubCnt
import AlmostSureLFPP.CubMdl

/-!
# Step CUb, part 11: the noise model is a multi-level model

`φ t = (h_v - nD t) ∗ κ_ε`, `U t` the difference of the two cutoffs of `h_v - nD t`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ}

/-- the change of the truncation, seen through a cutoff -/
theorem cutF_trunc (o : Option (Mollifier d)) (ε : Scale) (H A B : C(Space d, ℝ)) (x : Space d) : cutF o ε (H - B) x - cutF o ε (H - A) x = cutF o ε (A - B) x := by
  rw [← ContinuousMap.sub_apply, ← cutF_sub, sub_sub_sub_cancel_left]

theorem cutF_trunc₀ (o : Option (Mollifier d)) (ε : Scale) (H A : C(Space d, ℝ)) (x : Space d) : cutF o ε H x - cutF o ε (H - A) x = cutF o ε A x := by
  have := cutF_trunc o ε H A 0 x
  rwa [sub_zero, sub_zero] at this

/-- two cutoffs of a Lipschitz function differ little -/
theorem two_cut {o o' : Option (Mollifier d)} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ho : OAdm o ρ₀) (ho' : OAdm o' ρ₀) (ε : Scale) {F : C(Space d, ℝ)} {Q : Set (Space d)} {L : ℝ} (hL : 0 ≤ L) (hF : F ∈ Lp Q L) {x : Space d} (hx : cbox x (ρ₀ * ε.1) ⊆ Q) :
    |cutF o' ε F x - cutF o ε F x| ≤ 2 * (L * (ρ₀ * ε.1)) := by
  have h1 := cutF_close hρ ho ε hL hF hx
  have h2 := cutF_close hρ ho' ε hL hF hx
  have h3 := abs_sub (cutF o' ε F x - F x) (cutF o ε F x - F x)
  rw [sub_sub_sub_cancel_right] at h3
  linarith

variable [NeZero d] {K : NoiseKernel d}

theorem noi_mdl {R : ℝ} (hR : IsKernelRadius K R) {l : ℕ} (hRl : R * rad l ≤ 1 / 200) {A₀ p₀ C₁ B : ℝ} (hB : 0 ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {n : ℕ}
    (half : ∀ (z : Space d) (s : ℕ) (E : Set Ω), MeasurableSet[noiseBlockSigma P S.W (Sm d ((n - s + l : ℕ) : ℝ))] E → P E ≤ 2 * P (E ∩ nE S l n B z s))
    (hcount : ∀ (y : Space d) (t a w : ℕ) (J : Finset ℕ) (F : ℕ → Set Ω), a + w < t → t ≤ n + 1 → 1 ≤ w → (∀ s ∈ J, a ≤ s ∧ s ≤ a + w) → w ≤ 8 * J.card →
      (∀ s ∈ J, MeasurableSet[noiseBlockSigma P S.W (nReg l y (n - s))] (F s) ∧ P (F s)ᶜ ≤ ENNReal.ofReal p₀) →
      P {ω | J.card < 4 * {s | s ∈ J ∧ ¬ (ω ∈ F s ∧ ω ∈ nG S l n B t y s)}.ncard} ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(A₀ * w))))
    {o o' : Option (Mollifier d)} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ho : OAdm o ρ₀) (ho' : OAdm o' ρ₀) {ψ : ℝ} (hψ : 0 < ψ) {v : ℝ≥0} (hnv : (n : ℝ≥0) ≤ v) {ε : Scale} (hε : ε.1 ≤ rad n)
    {i₀ : ℕ} (hi : 10 ≤ i₀) (hil : l ≤ i₀) (hiρ : 100 * ρ₀ ≤ 2 ^ i₀) (hθ : 4 * B * ρ₀ ≤ 2 ^ i₀ / 8) {Λ π₀ : ℝ} (hΛ : 0 ≤ Λ)
    (hC : ∀ y s, i₀ ≤ s → s ≤ n → P {ω | ¬ Contact (pathMet ψ (cutF o ε (S.ht v ω))) y (rs (rad n) s) Λ} ≤ ENNReal.ofReal (p₀ / 4))
    (hU : ∀ z, P {ω | ∃ x ∈ cbox z ((rad n : ℝ) / 2), 1 / 2 < |cutF o' ε (S.ht v ω) x - cutF o ε (S.ht v ω) x|} ≤ ENNReal.ofReal (π₀ / 2)) :
    Mdl P ψ (rad n) i₀ (n + 1) (fun t ω => cutF o ε (S.ht v ω - nD S l n t ω)) (fun t ω => cutF o' ε (S.ht v ω - nD S l n t ω) - cutF o ε (S.ht v ω - nD S l n t ω)) (nG S l n B) (fun y s => noiseBlockSigma P S.W (nReg l y (n - s)))
      (Λ * Real.exp (2 * ψ * (3 * B * √(d : ℝ)))) (5 * B * √(d : ℝ)) (4 * B * ρ₀) p₀ A₀ C₁ π₀ := by
  have he : (0 : ℝ) < rad n := (rad n).2
  have hε0 : 0 < ε.1 := ε.2
  have hroom : ∀ s, i₀ ≤ s → ρ₀ * ε.1 ≤ rs (rad n) s / 100 := fun s hs => by
    have h1 : (2 : ℝ) ^ i₀ ≤ 2 ^ s := pow_le_pow_right₀ one_le_two hs
    have h2 : ρ₀ * ε.1 ≤ ρ₀ * rad n := mul_le_mul_of_nonneg_left hε hρ
    unfold rs; nlinarith
  have hsd : (0 : ℝ) ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hBρ : 0 ≤ B * ρ₀ := mul_nonneg hB hρ
  have hquot : ∀ s, i₀ ≤ s → 2 * (B / rs (rad n) s * (ρ₀ * ε.1)) ≤ 2 * B * ρ₀ / 2 ^ s := fun s hs => by
    have h1 : B / rs (rad n) s * (ρ₀ * ε.1) ≤ B / rs (rad n) s * (ρ₀ * rad n) := by gcongr; exact div_nonneg hB (rs_pos he s).le
    have h2 : 2 * (B / rs (rad n) s * (ρ₀ * rad n)) = 2 * B * ρ₀ / 2 ^ s := by rw [rs]; field_simp
    linarith
  have hsmall : ∀ s, i₀ ≤ s → 2 * B * ρ₀ / 2 ^ s ≤ 1 / 16 := fun s hs => by
    have h1 : (2 : ℝ) ^ i₀ ≤ 2 ^ s := pow_le_pow_right₀ one_le_two hs
    rw [div_le_iff₀ (by positivity)]; linarith
  -- the measurability
  have hle : ∀ s, i₀ ≤ s → s ≤ n → ((n - s + l : ℕ) : ℝ≥0) ≤ v := fun s hs hsn => le_trans (by exact_mod_cast (by omega : n - s + l ≤ n)) hnv
  have hval : ∀ s, s ≤ n → ∀ w, (fun ω => (S.ht v ω - nD S l n s ω) w) = fun ω => S.ht v ω w - S.ht (n - s + l : ℕ) ω w := fun s hs w => by ext ω; simp only [nD, ite_eq_left hs, ContinuousMap.sub_apply]
  have hcast : ∀ m : ℕ, ((m : ℝ≥0) : ℝ) = (m : ℝ) := fun m => NNReal.coe_natCast m
  have hmS : ∀ s, i₀ ≤ s → s ≤ n → ∀ o'' : Option (Mollifier d), OAdm o'' ρ₀ → ∀ x, Measurable[noiseBlockSigma P S.W (Sm d ((n - s + l : ℕ) : ℝ))] fun ω => cutF o'' ε (S.ht v ω - nD S l n s ω) x := fun s hs hsn o'' ho'' x =>
    meas_cutF hρ ho'' ε fun w _ => by
      rw [hval s hsn]
      have := meas_small hR S (hle s hs hsn) w
      rw [hcast] at this; exact this
  have hmL : ∀ y s, i₀ ≤ s → s ≤ n → ∀ o'' : Option (Mollifier d), OAdm o'' ρ₀ → ∀ x ∈ ring (rad n) y s, Measurable[noiseBlockSigma P S.W (nReg l y (n - s))] fun ω => cutF o'' ε (S.ht v ω - nD S l n s ω) x := fun y s hs hsn o'' ho'' x hx =>
    meas_cutF hρ ho'' ε fun w hw => by
      rw [hval s hsn]
      refine meas_fine hR S (hle s hs hsn) fun u y' hu hu' hy' => ?_
      rw [hcast] at hu' hy'
      have h1 := hroom s hs
      rw [rs_rad hsn] at h1
      have hx1 := hx.1
      have hx2 := hx.2
      rw [rs_rad hsn] at hx1 hx2
      have hr : (0 : ℝ) < rad (n - s) := (rad (n - s)).2
      have h2 : R * (2 : ℝ) ^ (-((n - s + l : ℕ) : ℝ)) ≤ rad (n - s) / 200 := by
        rw [← Mnw.rad_coe, rad_add]; nlinarith
      refine ⟨hu, hu', fun i => ?_, fun hn => hx2 fun i => ?_⟩
      · have h3 := abs_add_le (y' i - w i) (w i - y i)
        have h4 := abs_add_le (w i - x i) (x i - y i)
        rw [sub_add_sub_cancel] at h3 h4
        linarith [hy' i, hw i, hx1 i]
      · have h3 := abs_add_le (x i - w i) (w i - y i)
        have h4 := abs_add_le (w i - y' i) (y' i - y i)
        rw [sub_add_sub_cancel, abs_sub_comm (x i) (w i)] at h3
        rw [sub_add_sub_cancel, abs_sub_comm (w i) (y' i)] at h4
        linarith [hy' i, hw i, hn i]
  exact
  { he := he
    i₀_ge := hi
    hM := by positivity
    hθ := by positivity
    hθi := hθ
    hlB := by positivity
    oscφ := fun {s t y ω} hs hst ht hG z hz k hk => by
      have hr := rs_pos he s
      have hrk : rs (rad n : ℝ) k ≤ rs (rad n) s := rs_mono he hk
      have hrk0 := rs_pos he k
      have h1 := hroom s hs
      have hF : nD S l n s ω - nD S l n t ω ∈ Lp (cbox y (20 * rs (rad n) s)) (2 * B / rs (rad n) s) := hG
      have hin : ∀ x ∈ cbox z (9 / 4 * rs (rad n) k), cbox x (ρ₀ * ε.1) ⊆ cbox y (20 * rs (rad n) s) := fun x hx w hw i => by
        have h3 := abs_add_le (w i - x i) (x i - y i)
        have h4 := abs_add_le (x i - z i) (z i - y i)
        rw [sub_add_sub_cancel] at h3 h4
        linarith [hw i, hx i, hz i]
      refine ⟨cutF o ε (nD S l n s ω - nD S l n t ω) z, fun x hx => ?_⟩
      rw [cutF_trunc]
      refine (cutF_lip hρ ho ε hF (hin x hx) (hin z fun i => by simp; positivity)).trans ?_
      have h5 := norm_le_cbox (by positivity) hx
      have h6 : 2 * B / rs (rad n) s * ‖x - z‖ ≤ 2 * B / rs (rad n) s * (√(d : ℝ) * (9 / 4 * rs (rad n) k)) := by gcongr
      refine h6.trans ?_
      have h7 : 2 * B / rs (rad n) s * (√(d : ℝ) * (9 / 4 * rs (rad n) k)) = 9 / 2 * B * √(d : ℝ) * (2 ^ k / 2 ^ s) := by unfold rs; field_simp; ring
      rw [h7]; gcongr; norm_num
    oscU := fun {s t y ω} hs hst ht hG x hx => by
      have hr := rs_pos he s
      have h1 := hroom s hs
      have hF : nD S l n s ω - nD S l n t ω ∈ Lp (cbox y (20 * rs (rad n) s)) (2 * B / rs (rad n) s) := hG
      have h2 := two_cut hρ ho ho' ε (by positivity) hF (x := x) fun w hw i => by
        have h3 := abs_add_le (w i - x i) (x i - y i)
        rw [sub_add_sub_cancel] at h3
        linarith [hw i, hx i]
      simp only [ContinuousMap.sub_apply]
      rw [sub_sub_sub_comm, cutF_trunc, cutF_trunc]
      refine h2.trans ?_
      have h4 := hquot s hs
      rw [mul_div_assoc] at h4 ⊢
      calc _ = 2 * (2 * (B / rs (rad n) s * (ρ₀ * ε.1))) := by ring
        _ ≤ _ := by rw [show 4 * B * ρ₀ / 2 ^ s = 2 * (2 * B * (ρ₀ / 2 ^ s)) by ring]; linarith
    locφ := fun y s hs hsT x hx x₀ hx₀ => (hmL y s hs (by omega) o ho x hx).sub (hmL y s hs (by omega) o ho x₀ hx₀)
    locU := fun y s hs hsT x hx => (hmL y s hs (by omega) o' ho' x hx).sub (hmL y s hs (by omega) o ho x hx)
    count := fun y t a w J F _ h2 h3 h4 h5 h6 h7 => hcount y t a w J F h2 h3 h4 h5 h6 h7
    probC := fun y s hs hsT => by
      have hsn : s ≤ n := by omega
      have hr := rs_pos he s
      have h1 := hroom s hs
      have hm := (meas_contact (m := noiseBlockSigma P S.W (Sm d ((n - s + l : ℕ) : ℝ))) hψ (z := y) (r := rs (rad n) s) (Λ * Real.exp (2 * ψ * (3 * B * √(d : ℝ)))) hr y (φ := fun ω => cutF o ε (S.ht v ω - nD S l n s ω)) fun x _ => (hmS s hs hsn o ho x).sub (hmS s hs hsn o ho y)).compl
      refine (half y s _ hm).trans ((mul_le_mul_right ((measure_mono ?_).trans (hC y s hs hsn)) 2).trans (le_of_eq ?_))
      · rintro ω ⟨hω, hE⟩ hc
        refine hω (contact_change (c := -cutF o ε (nD S l n s ω) y) hψ hr (fun x hx => ?_) hc)
        have hF := nD_lp S hsn hE
        have hx' := (buf_sub_kbuf y _ hx).1
        have hin : ∀ x ∈ cbox y (9 / 4 * rs (rad n) s), cbox x (ρ₀ * ε.1) ⊆ cbox y (80 * rs (rad n) s) := fun x hx w hw i => by
          have h3 := abs_add_le (w i - x i) (x i - y i)
          rw [sub_add_sub_cancel] at h3
          linarith [hw i, hx i]
        have h2 := cutF_lip hρ ho ε hF (hin x hx') (hin y fun i => by simp; positivity)
        have h3 := cutF_trunc₀ o ε (S.ht v ω) (nD S l n s ω) x
        have h5 := norm_le_cbox (by positivity) hx'
        have h6 : B / rs (rad n) s * ‖x - y‖ ≤ B / rs (rad n) s * (√(d : ℝ) * (9 / 4 * rs (rad n) s)) := by gcongr
        have h7 : B / rs (rad n) s * (√(d : ℝ) * (9 / 4 * rs (rad n) s)) = 9 / 4 * B * √(d : ℝ) := by field_simp
        rw [show cutF o ε (S.ht v ω - nD S l n s ω) x - cutF o ε (S.ht v ω) x - -cutF o ε (nD S l n s ω) y = -(cutF o ε (nD S l n s ω) x - cutF o ε (nD S l n s ω) y) by rw [← h3]; ring, abs_neg]
        nlinarith [mul_nonneg hB hsd]
      · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    probU := fun t z ht htT => by
      by_cases htn : t ≤ n
      · have h1 := hroom t ht
        have hr := rs_pos he t
        have h0 : (rad n : ℝ) ≤ rs (rad n) t := by
          have h2 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ one_le_two
          unfold rs; nlinarith
        have hm := meas_exceed (m := noiseBlockSigma P S.W (Sm d ((n - t + l : ℕ) : ℝ))) (z := z) (ρ := (rad n : ℝ) / 2) (3 / 4) (U := fun ω => cutF o' ε (S.ht v ω - nD S l n t ω) - cutF o ε (S.ht v ω - nD S l n t ω)) fun x _ => (hmS t ht htn o' ho' x).sub (hmS t ht htn o ho x)
        refine (half z t _ hm).trans ((mul_le_mul_right ((measure_mono ?_).trans (hU z)) 2).trans (le_of_eq ?_))
        · rintro ω ⟨⟨x, hx, hu⟩, hE⟩
          refine ⟨x, hx, ?_⟩
          have h2 := two_cut hρ ho ho' ε (by positivity) (nD_lp S htn hE) (x := x) fun w hw i => by
            have h3 := abs_add_le (w i - x i) (x i - z i)
            rw [sub_add_sub_cancel] at h3
            linarith [hw i, hx i]
          have h3 := (h2.trans (hquot t ht)).trans (hsmall t ht)
          rw [← cutF_trunc₀ o ε (S.ht v ω) (nD S l n t ω) x, ← cutF_trunc₀ o' ε (S.ht v ω) (nD S l n t ω) x, sub_sub_sub_comm] at h3
          rw [ContinuousMap.sub_apply] at hu
          have h4 := abs_sub_abs_le_abs_sub (cutF o' ε (S.ht v ω - nD S l n t ω) x - cutF o ε (S.ht v ω - nD S l n t ω) x) (cutF o' ε (S.ht v ω) x - cutF o ε (S.ht v ω) x)
          rw [abs_sub_comm (cutF o' ε (S.ht v ω - nD S l n t ω) x - cutF o ε (S.ht v ω - nD S l n t ω) x)] at h4
          linarith
        · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      · have e : ∀ ω, nD S l n t ω = 0 := fun ω => ite_eq_right htn
        have hπ : 0 ≤ π₀ ∨ π₀ < 0 := le_or_gt 0 π₀
        refine (measure_mono fun ω hω => ?_).trans ((hU z).trans ?_)
        · obtain ⟨x, hx, hu⟩ := hω
          rw [e, sub_zero, ContinuousMap.sub_apply] at hu
          exact ⟨x, hx, by linarith⟩
        · rcases hπ with h | h
          · exact ENNReal.ofReal_le_ofReal (by linarith)
          · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le }

end AlmostSureLFPP.Cub
