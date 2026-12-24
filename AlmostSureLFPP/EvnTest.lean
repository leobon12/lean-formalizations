import AlmostSureLFPP.EvnCmp

/-!
# Step B1 (noise model), part 2: from the scale one to the level

* `LMW`: `LocalMatch` with a distance of sets instead of a curve; it is a little weaker (`lmw_of`), and it implies `LocalMatch` with a larger `ζ` (`lm_of_lmw`).
* `HypW t B v Dg Tg`: the test, for the pairs `(Dg g, Tg g)`: for `lm` for all weights `g ∈ Wgt d B`, for the other tests at `g = 0`.
* `transfer`: if `(D₁,T₁)` is compared with `(Dg 0, Tg 0)` up to `e^{b/2}`, and with `(Dg g, Tg g)` up to `μ` for one `g ∈ Wgt d B`, then the test holds for `(D₁,T₁)` with the constants `t.loose b`. Only `lm` needs that `μ` is close to `1` (`Slk`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Evn
open Skel Evf
variable {d : ℕ}

/-! ### Tests in terms of distances of sets -/

/-- every `F`-arm of length `≤ cap` has a `G`-partner, up to an arbitrarily small loss in the length -/
def LMW (F G : ExtMetric (Space d)) (cap η ζ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), IsArm F 0 1 P a b → F.len P a b ≤ ENNReal.ofReal cap →
    intSetDist G (buf 0 1) (cbox (P a) η) (cbox (P b) η) ≤ ENNReal.ofReal (1 + ζ) * F.len P a b + ENNReal.ofReal ζ

theorem lmw_of {F G : ExtMetric (Space d)} {cap η ζ : ℝ} (h : LocalMatch F G 1 1 0 1 cap η ζ) : LMW F G cap η ζ := fun P a b hP hl => by
  obtain ⟨P', a', b', h1, h2, h3, h4⟩ := h P a b hP (by rwa [mul_one])
  rw [mul_one] at h2 h3
  rw [div_one, mul_one, mul_one] at h4
  exact (iInf₂_le_of_le _ h2 (iInf₂_le_of_le _ h3 (Proofs.intDist_le_len h1.1 h1.3))).trans h4

/-- the hypothesis of a test for pairs of metrics which depend on the weight -/
def HypW : Tst → ℝ → ℝ → (C(Space d, ℝ) → ExtMetric (Space d)) → (C(Space d, ℝ) → ExtMetric (Space d)) → Prop
  | .lm cap η ζ, B, v, Dg, Tg => ∀ g ∈ Wgt d B, (Tst.lm cap η ζ).On v (Dg g) (Tg g)
  | .and t t', B, v, Dg, Tg => HypW t B v Dg Tg ∧ HypW t' B v Dg Tg
  | t, _, v, Dg, Tg => t.On v (Dg 0) (Tg 0)

theorem hypW_of : ∀ {t : Tst} {ψ B v : ℝ} {D : ExtMetric (Space d)} {φ : C(Space d, ℝ)}, IsLocallyRegular D → t.Hyp ψ B v D φ → HypW t B v (fun g => Lcz.W ψ D g) fun g => pathMet ψ (φ + g)
  | .pkg _, _, _, _, _, _, hD, h => by simpa only [HypW, Lcz.W_zero hD, add_zero] using (show (Tst.pkg _).On _ _ _ from h)
  | .tau _ _, _, _, _, _, _, hD, h => by simpa only [HypW, Lcz.W_zero hD, add_zero] using (show (Tst.tau _ _).On _ _ _ from h)
  | .root _ _, _, _, _, _, _, hD, h => by simpa only [HypW, Lcz.W_zero hD, add_zero] using (show (Tst.root _ _).On _ _ _ from h)
  | .junc _ _ _, _, _, _, _, _, hD, h => by simpa only [HypW, Lcz.W_zero hD, add_zero] using (show (Tst.junc _ _ _).On _ _ _ from h)
  | .lm _ _ _, _, _, _, _, _, _, h => h
  | .and _ _, _, _, _, _, _, hD, h => ⟨hypW_of hD h.1, hypW_of hD h.2⟩

/-- what `lm` needs of the error factor `μ`; nothing for the other tests -/
def Slk : Tst → ℝ → Prop
  | .lm _ _ ζ, μ => μ < 2 ∧ μ ^ 2 * (1 + ζ) ≤ 1 + 2 * ζ
  | .and t t', μ => Slk t μ ∧ Slk t' μ
  | _, _ => True

/-! ### Numbers -/

section
variable {b : ℝ}

theorem exp_half (b : ℝ) : ENNReal.ofReal (Real.exp b) = ENNReal.ofReal (Real.exp (b / 2)) * ENNReal.ofReal (Real.exp (b / 2)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_halves]

theorem one_le_eh (hb : 0 ≤ b) : 1 ≤ ENNReal.ofReal (Real.exp (b / 2)) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by linarith))

theorem le_eb (hb : 0 ≤ b) : ENNReal.ofReal (Real.exp (b / 2)) ≤ ENNReal.ofReal (Real.exp b) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

/-- lower bounds -/
theorem num_low (hb : 0 ≤ b) {c : ℝ} {x y : ℝ≥0∞} (h : ENNReal.ofReal c⁻¹ ≤ x) (hx : x ≤ ENNReal.ofReal (Real.exp (b / 2)) * y) : ENNReal.ofReal (c * Real.exp b)⁻¹ ≤ y := by
  have h0 : ENNReal.ofReal (Real.exp b) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [mul_inv, ENNReal.ofReal_mul' (inv_pos.2 (Real.exp_pos b)).le, ENNReal.ofReal_inv_of_pos (Real.exp_pos b)]
  calc _ ≤ ENNReal.ofReal (Real.exp b) * y * (ENNReal.ofReal (Real.exp b))⁻¹ := mul_le_mul_left (h.trans (hx.trans (mul_le_mul_left (le_eb hb) _))) _
    _ = y := by rw [mul_right_comm, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-- upper bounds of numbers -/
theorem num_up (hb : 0 ≤ b) {c : ℝ} {x y : ℝ≥0∞} (h : x ≤ ENNReal.ofReal c) (hx : y ≤ ENNReal.ofReal (Real.exp (b / 2)) * x) : y ≤ ENNReal.ofReal (c * Real.exp b) := by
  rw [ENNReal.ofReal_mul' (Real.exp_pos b).le, mul_comm]
  exact hx.trans (mul_le_mul' (le_eb hb) h)

/-- joining costs -/
theorem num_join (hb : 0 ≤ b) {H τ σ : ℝ} {x y l m l' m' : ℝ≥0∞} (h : x ≤ ENNReal.ofReal H + ENNReal.ofReal τ * l + ENNReal.ofReal σ * m) (hx : y ≤ ENNReal.ofReal (Real.exp (b / 2)) * x)
    (hl : l ≤ ENNReal.ofReal (Real.exp (b / 2)) * l') (hm : m ≤ ENNReal.ofReal (Real.exp (b / 2)) * m') :
    y ≤ ENNReal.ofReal (H * Real.exp b) + ENNReal.ofReal (τ * Real.exp b) * l' + ENNReal.ofReal (σ * Real.exp b) * m' := by
  have hE := Real.exp_pos b
  rw [ENNReal.ofReal_mul' hE.le, ENNReal.ofReal_mul' hE.le, ENNReal.ofReal_mul' hE.le]
  set L := ENNReal.ofReal (Real.exp (b / 2)) with hL
  have e1 : ENNReal.ofReal (Real.exp b) = L * L := exp_half b
  have e2 : L ≤ L * L := by simpa only [mul_one] using mul_le_mul_right (one_le_eh hb) L
  calc y ≤ L * (ENNReal.ofReal H + ENNReal.ofReal τ * (L * l') + ENNReal.ofReal σ * (L * m')) := hx.trans (mul_le_mul_right (h.trans (by gcongr)) _)
    _ = ENNReal.ofReal H * L + ENNReal.ofReal τ * (L * L) * l' + ENNReal.ofReal σ * (L * L) * m' := by ring
    _ ≤ _ := by rw [e1]; gcongr

theorem num_contact (hb : 0 ≤ b) {C : ℝ} {x y l m l' m' : ℝ≥0∞} (h : x ≤ ENNReal.ofReal C * (l + m)) (hx : y ≤ ENNReal.ofReal (Real.exp (b / 2)) * x)
    (hl : l ≤ ENNReal.ofReal (Real.exp (b / 2)) * l') (hm : m ≤ ENNReal.ofReal (Real.exp (b / 2)) * m') : y ≤ ENNReal.ofReal (C * Real.exp b) * (l' + m') := by
  have h1 := num_join hb (H := 0) (τ := C) (σ := C) (by rwa [ENNReal.ofReal_zero, zero_add, ← mul_add]) hx hl hm
  rwa [zero_mul, ENNReal.ofReal_zero, zero_add, ← mul_add] at h1

end

/-! ### The parts of the tests -/

section
variable {b C Λ H τ σ ρ η : ℝ} {F G F' G' : ExtMetric (Space d)}

/-- comparison in both directions on the shell of the tests -/
def Cm2 (L : ℝ) (F G : ExtMetric (Space d)) : Prop := Cmp (Evf.shell d) L F G ∧ Cmp (Evf.shell d) L G F

local notation "λ₀" => Real.exp (b / 2)

theorem contact_tr {z : Space d} {r : ℝ} (hb : 0 ≤ b) (h : Cm2 λ₀ F F') (hr : 0 < r) (hV : buf z r ⊆ Evf.shell d) (K : Contact F z r C) : Contact F' z r (C * Real.exp b) := fun P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂ => by
  have hs := (shl_subset_buf z hr).trans hV
  exact num_contact hb (K _ _ _ _ _ _ (h.2.isArm hs h₁) (h.2.isArm hs h₂)) (h.1.set (Real.exp_pos _) hV _ _) (h.2.sub hs h₁.1).2 (h.2.sub hs h₂.1).2

theorem half_tr (hb : 0 ≤ b) (h : Cm2 λ₀ F F') (K : Half F Λ) : Half F' (Λ * Real.exp b) :=
  ⟨num_low hb K.1 (h.2.set (Real.exp_pos _) shl_one _ _), num_up hb K.2 (h.1.set (Real.exp_pos _) shl_one _ _),
    fun w hw w' hw' => num_up hb (K.3 w hw w' hw') (h.1.set (Real.exp_pos _) buf_one _ _), contact_tr hb h one_pos buf_one K.4⟩

theorem mixed_tr (hb : 0 ≤ b) (h : Cm2 λ₀ F F') (h' : Cm2 λ₀ G G') (K : MixedContact F G 1 0 1 C ρ) : MixedContact F' G' 1 0 1 (C * Real.exp b) ρ := fun P a₁ b₁ A a' b' h₁ h₂ => by
  have h3 := K _ _ _ _ _ _ (h.2.isArm shl_one h₁) (h'.2.isArm shl_one h₂)
  rw [ENNReal.ofReal_one, one_mul] at h3 ⊢
  exact num_contact hb h3 (h'.1.set (Real.exp_pos _) buf_one _ _) (h'.2.sub shl_one h₂.1).2 (h.2.sub shl_one h₁.1).2

theorem tau_tr (hb : 0 ≤ b) (h : Cm2 λ₀ F F') (h' : Cm2 λ₀ G G') (K : Tau F G H τ σ ρ) : Tau F' G' (H * Real.exp b) (τ * Real.exp b) (σ * Real.exp b) ρ := fun _ _ _ _ _ _ h₁ h₂ =>
  num_join hb (K _ _ _ _ _ _ (h.2.isArm shl_one h₁) (h'.2.isArm shl_one h₂)) (h'.1.set (Real.exp_pos _) buf_one _ _) (h'.2.sub shl_one h₂.1).2 (h.2.sub shl_one h₁.1).2

theorem start_tr (hb : 0 ≤ b) (h : Cm2 λ₀ F F') (h' : Cm2 λ₀ G G') (K : Start F G H ρ) : Start F' G' (H * Real.exp b) ρ := fun P a₁ b₁ h₁ => by
  have h0 := K _ _ _ (h.2.isArm shl_one h₁)
  have h1 := num_join hb (H := H) (τ := 0) (σ := H) (l := 0) (l' := 0) (by rwa [mul_zero, add_zero]) (h'.1.set (Real.exp_pos _) bufS_sub _ _) (by simp) (h.2.sub shl_one h₁.1).2
  rwa [mul_zero, add_zero] at h1

theorem root_tr (hb : 0 ≤ b) (h : Cm2 λ₀ F F') (K : RootOK F H τ) : RootOK F' (H * Real.exp b) (τ * Real.exp b) := by
  refine ⟨fun P a₁ b₁ h₁ => num_low hb (K.1 _ _ _ (h.2.isArm shl_one h₁)) (h.2.sub shl_one h₁.1).2, fun P a₁ b₁ A a' b' h₁ h₂ => ?_⟩
  have h3 := K.2 _ _ _ _ _ _ (h.2.isArm shl_32 h₁) (h.2.isArm shl_32 h₂)
  rw [mul_add, ← add_assoc] at h3 ⊢
  exact num_join hb h3 (h.1.set (Real.exp_pos _) buf_32 _ _) (h.2.sub shl_32 h₂.1).2 (h.2.sub shl_32 h₁.1).2

theorem junc_tr {N : ℕ} (hb : 0 ≤ b) (hη : 0 < η) (h : Cm2 λ₀ F F') (K : JuncOK F η C N) : JuncOK F' η (C * Real.exp b) N := fun x hx => by
  obtain ⟨w, r, h1, h2⟩ := K x hx
  exact ⟨w, r, fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2.1, contact_tr hb h (by linarith [(h1 i).1]) ((h1 i).2.2.1.trans (near_sub hx)) (h1 i).2.2.2⟩, h2⟩

/-- **From `LMW` to `LocalMatch`**, with a change of both metrics by at most `μ`. -/
theorem lm_tr {μ cap ζ : ℝ} (hμ : 1 ≤ μ) (hc : 0 < cap) (hζ : 0 < ζ) (h2 : μ < 2) (h3 : μ ^ 2 * (1 + ζ) ≤ 1 + 2 * ζ) (h : Cm2 μ F F') (h' : Cm2 μ G G') (K : LMW F G cap η ζ) :
    LocalMatch F' G' 1 1 0 1 (cap / 2) η (2 * ζ) := fun P a b hP hl => by
  have hμ0 : 0 < μ := by linarith
  rw [mul_one] at hl
  obtain ⟨ℓ, hℓ0, hℓ⟩ : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ F'.len P a b = ENNReal.ofReal ℓ := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hP.finite).symm⟩
  have h4 : F.len P a b ≤ ENNReal.ofReal (μ * ℓ) := by rw [ENNReal.ofReal_mul hμ0.le, ← hℓ]; exact (h.2.sub shl_one hP.1).2
  have h5 : ℓ ≤ cap / 2 := by rwa [hℓ, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hl
  have h6 := K P a b (h.2.isArm shl_one hP) (h4.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
  have h7 : intSetDist G' (buf 0 1) (cbox (P a) η) (cbox (P b) η) < ENNReal.ofReal ((1 + 2 * ζ) * ℓ + 2 * ζ) := by
    refine (h'.1.set hμ0 buf_one _ _).trans_lt (((mul_le_mul_right (h6.trans (add_le_add_left (mul_le_mul_right h4 _) _)) _)).trans_lt ?_)
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) hζ.le, ← ENNReal.ofReal_mul hμ0.le]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have h8 := mul_le_mul_of_nonneg_right h3 hℓ0
    nlinarith
  obtain ⟨x, hx⟩ := iInf_lt_iff.1 h7
  obtain ⟨hxa, hx⟩ := iInf_lt_iff.1 hx
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hx
  obtain ⟨hyb, hy⟩ := iInf_lt_iff.1 hy
  obtain ⟨Q, l, hQ, rfl, rfl, hlen⟩ := exists_finCurve hy
  refine ⟨Q, 0, l, hQ, by rwa [mul_one], by rwa [mul_one], hlen.le.trans ?_⟩
  rw [hℓ, div_one, mul_one, mul_one, ENNReal.ofReal_add (by positivity) (by linarith), ENNReal.ofReal_mul (by linarith)]

end

/-- **The transfer of a test from the scale one to the level.** -/
theorem transfer {b μ B : ℝ} (hb : 0 ≤ b) (hμ : 1 ≤ μ) {Dg Tg : C(Space d, ℝ) → ExtMetric (Space d)} {D₁ T₁ : ExtMetric (Space d)} (hD : Cm2 (Real.exp (b / 2)) (Dg 0) D₁) (hT : Cm2 (Real.exp (b / 2)) (Tg 0) T₁)
    {g : C(Space d, ℝ)} (hg : g ∈ Wgt d B) (hDg : Cm2 μ (Dg g) D₁) (hTg : Cm2 μ (Tg g) T₁) : ∀ {t : Tst} {v : ℝ}, t.Ok → Slk t μ → HypW t B v Dg Tg → (t.loose b).On v D₁ T₁
  | .pkg _, _, _, _, K => ⟨half_tr hb hD K.1, half_tr hb hT K.2, mixed_tr hb hD hT K.3, mixed_tr hb hT hD K.4⟩
  | .tau _ _, _, _, _, K => ⟨tau_tr hb hD hD K.1, tau_tr hb hT hT K.2, tau_tr hb hD hT K.3, tau_tr hb hT hD K.4, start_tr hb hD hT K.5, start_tr hb hT hD K.6⟩
  | .root _ _, _, _, _, K => ⟨root_tr hb hD K.1, root_tr hb hT K.2⟩
  | .junc _ _ _, _, ho, _, K => ⟨junc_tr hb ho.1 hD K.1, junc_tr hb ho.1 hT K.2⟩
  | .lm _ _ _, _, ho, hs, K => ⟨lm_tr hμ ho.1 ho.2.2 hs.1 hs.2 hDg hTg (lmw_of (K g hg).1), lm_tr hμ ho.1 ho.2.2 hs.1 hs.2 hTg hDg (lmw_of (K g hg).2)⟩
  | .and _ _, _, ho, hs, K => ⟨transfer hb hμ hD hT hg hDg hTg ho.1 hs.1 K.1, transfer hb hμ hD hT hg hDg hTg ho.2 hs.2 K.2⟩

end AlmostSureLFPP.Evn
