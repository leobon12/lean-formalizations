import AlmostSureLFPP.BorWgt
import AlmostSureLFPP.LimMain
import AlmostSureLFPP.SlfLevel
import AlmostSureLFPP.BctMain
import AlmostSureLFPP.FstMain

/-!
# Step C11: comparable metrics and shifts by constants (one realization)

* `Cfg.consts`: `T_n → L` gives `e^{ψ c_n} T_n → e^{ψ c} L` with all properties of `Cfg`.
* `W_le`, `le_W`: bounded weights change a metric by at most a factor.
* `comp_final`: the comparison of `L` with `D` from the comparison for one bounded weight.
* `sInf_of_comp`: contact in infinitely many shells passes to comparable metrics.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Lcz (W)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor
variable {d : ℕ} {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {L : LSC d} {D : LSCMetric (Space d)}

theorem ofReal_exp_mul (a b : ℝ) : ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) = ENNReal.ofReal (Real.exp (a + b)) := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]

/-- **shifts by convergent constants** -/
theorem Cfg.consts (h : Cfg ψ φ L D) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) : ∃ L' : LSC d, Cfg ψ (fun n => φ n + ContinuousMap.const _ (c n)) L' D ∧ ∀ p, L' p = ENNReal.ofReal (Real.exp (ψ * c₀)) * L p := by
  have hψ := h.pos
  obtain ⟨K, hK, H⟩ := h.comp
  obtain ⟨C, hC, hS⟩ := h.sh
  refine ⟨Lim.scl (ENNReal.ofReal (Real.exp (ψ * c₀))) ENNReal.ofReal_ne_top L, ⟨hψ, ?_, ⟨K * Real.exp (ψ * |c₀|), by positivity, fun p => ⟨?_, ?_⟩⟩, h.cont, h.far, ?_⟩, fun p => rfl⟩
  · refine (lsc_tendsto_iff _ _).2 (Dir.epi_perturb ENNReal.ofReal_ne_top (T' := fun n p => pLSC ψ (φ n) p) (fun η hη => ?_) ((lsc_tendsto_iff _ _).1 h.conv))
    have h1 : ∀ᶠ n in atTop, |c n - c₀| < η / ψ := by
      have := (tendsto_iff_dist_tendsto_zero.1 hc).eventually (gt_mem_nhds (div_pos hη hψ))
      simpa only [Real.dist_eq] using this
    filter_upwards [h1] with n hn p
    have hn' := abs_lt.1 hn
    have hn : ψ * (c n - c₀) < η ∧ -η < ψ * (c n - c₀) := by
      have k1 := mul_lt_mul_of_pos_left hn'.2 hψ
      have k2 := mul_lt_mul_of_pos_left hn'.1 hψ
      rw [mul_neg, mul_div_cancel₀ _ hψ.ne'] at k2
      rw [mul_div_cancel₀ _ hψ.ne'] at k1
      exact ⟨k1, k2⟩
    have e : pLSC ψ (φ n + ContinuousMap.const _ (c n)) p = ENNReal.ofReal (Real.exp (ψ * c n)) * pLSC ψ (φ n) p := Slf.pathMet_add_const ψ (c n) (φ n) p
    rw [e, ← mul_assoc, ← mul_assoc, ofReal_exp_mul, ofReal_exp_mul]
    exact ⟨mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hn.1]))) _, mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hn.2]))) _⟩
  · change D p ≤ _ * (ENNReal.ofReal (Real.exp (ψ * c₀)) * L p)
    rw [ENNReal.ofReal_mul hK.le, mul_assoc, ← mul_assoc (ENNReal.ofReal (Real.exp _)), ofReal_exp_mul]
    refine (H p).1.trans (mul_le_mul_right (le_mul_of_one_le_left bot_le ?_) _)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith [neg_abs_le c₀]))
  · change ENNReal.ofReal (Real.exp (ψ * c₀)) * L p ≤ _
    rw [mul_comm K, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) hψ.le))) (H p).2
  · refine ⟨Real.exp (ψ * (|c₀| + 1)) * (C * Real.exp (ψ * (|c₀| + 1))), by positivity, fun R => (hS R).mono fun m hm => ?_⟩
    have h1 : ∀ᶠ n in atTop, |c n| < |c₀| + 1 := hc.abs.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hm, h1] with n hn h2 z hz
    obtain ⟨S, h3, h4⟩ := hn z hz
    refine ⟨S, h3, fun j hj => ⟨(h4 j hj).1, (h4 j hj).2.1, (h4 j hj).2.2.1, ?_⟩⟩
    change Contact (pathMet ψ (φ n + ContinuousMap.const _ (c n))) z _ _
    rw [Lcz.pathMet_W]
    exact Lcz.contact_W hψ (NonposCharge.Proofs.pathMet_isLocallyRegular ψ (φ n)) (fun _ => h2.le) hC (h4 j hj).2.2.2

/-- bounded weights -/
theorem W_le (hψ : 0 < ψ) {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {g : C(Space d, ℝ)} {B : ℝ} (hg : ∀ x, g x ≤ B) (p : Space d × Space d) : W ψ E g p ≤ ENNReal.ofReal (Real.exp (ψ * B)) * E p := by
  have h0 : 0 < ENNReal.ofReal (Real.exp (ψ * B)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  refine le_of_forall_gt_imp_ge_of_dense fun A hA => ?_
  have h2 : E p < A / ENNReal.ofReal (Real.exp (ψ * B)) := (ENNReal.lt_div_iff_mul_lt (.inl h0.ne') (.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
  obtain ⟨P, a, b, hP, ha, hb, hl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt (x := p.1) (y := p.2) hE.isLength h2
  have h3 := (ExtMetric.le_len _ P hP.1).trans (Lcz.W_len_le hψ hE g hP fun t _ => hg _)
  rw [ha, hb] at h3
  exact h3.trans ((mul_le_mul_right hl.le _).trans ENNReal.mul_div_le)

theorem le_W (hψ : 0 < ψ) {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {g : C(Space d, ℝ)} {B : ℝ} (hg : ∀ x, -g x ≤ B) (p : Space d × Space d) : E p ≤ ENNReal.ofReal (Real.exp (ψ * B)) * W ψ E g p := by
  have h := W_le hψ (Lcz.W_reg (ψ := ψ) hE g) (g := -g) hg p
  rwa [Lcz.W_W hE, add_neg_cancel, Lcz.W_zero hE] at h

/-- **the comparison from one bounded weight** -/
theorem comp_final (hψ : 0 < ψ) (hD : IsLocallyRegular D.toExtMetric) {g : C(Space d, ℝ)} {B C : ℝ} (hC : 1 ≤ C) (hg : ∀ x, |g x| ≤ B) {L₀ : LSC d} (h0 : Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 L)) (h1 : Tendsto (fun n => pLSC ψ (φ n + g)) atTop (𝓝 L₀))
    (h : ∀ p, ENNReal.ofReal C⁻¹ * expWeight ψ g D p ≤ L₀ p ∧ L₀ p ≤ ENNReal.ofReal C * expWeight ψ g D p) (p : Space d × Space d) :
    D p ≤ ENNReal.ofReal (Real.exp (ψ * B) * C * Real.exp (ψ * B)) * L p ∧ L p ≤ ENNReal.ofReal (Real.exp (ψ * B) * C * Real.exp (ψ * B)) * D p := by
  have hC0 : 0 < C := by linarith
  have hE := Real.exp_pos (ψ * B)
  have e : ∀ n, φ n = φ n + g + -g := fun n => by rw [add_neg_cancel_right]
  have a1 := lim_le h1 h0 (k := ENNReal.ofReal (Real.exp (ψ * B))) ENNReal.ofReal_ne_top (fun n => pathMet_add_le hψ (φ n) g fun x => (abs_le.1 (hg x)).2) p
  have a2 := lim_le h0 h1 (k := ENNReal.ofReal (Real.exp (ψ * B))) ENNReal.ofReal_ne_top (fun n p => by
    conv_lhs => rw [e n]
    exact pathMet_add_le hψ _ (-g) (fun x => by rw [ContinuousMap.neg_apply]; linarith [(abs_le.1 (hg x)).1]) p) p
  have b1 := W_le hψ hD (g := g) (fun x => (abs_le.1 (hg x)).2) p
  have b2 := le_W hψ hD (g := g) (B := B) (fun x => by linarith [(abs_le.1 (hg x)).1]) p
  rw [Lcz.W_apply D hD] at b1 b2
  have c1 : expWeight ψ g D p ≤ ENNReal.ofReal C * L₀ p := by
    have := mul_le_mul_right (h p).1 (ENNReal.ofReal C)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hC0.le, mul_inv_cancel₀ hC0.ne', ENNReal.ofReal_one, one_mul] at this
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hE.le, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  exact ⟨b2.trans (mul_le_mul_right (c1.trans (mul_le_mul_right a1 _)) _), a2.trans (mul_le_mul_right ((h p).2.trans (mul_le_mul_right b1 _)) _)⟩

theorem intSetDist_comp {E F : ExtMetric (Space d)} {K : ℝ} (hK : 0 < K) (h1 : ∀ p, F p ≤ ENNReal.ofReal K * E p) (U A B : Set (Space d)) : intSetDist F U A B ≤ ENNReal.ofReal K * intSetDist E U A B := by
  have h0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  rw [mul_comm, ← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨x, hx, y, hy, h2⟩ := Fst.exists_of_intSetDist_lt hc
  obtain ⟨l, P, hl, hPU, e0, e1, hlc, hlip⟩ := NonposCharge.Proofs.exists_unit_path h2
  have hPl := NonposCharge.Proofs.lip_iff.2 hlip
  have hP : E.IsCurve P 0 l := ⟨hl, hPl.continuousOn⟩
  have hlen : E.len P 0 l ≤ ENNReal.ofReal l := by simpa using NonposCharge.Proofs.len_le_of_lip hPl
  obtain ⟨h3, h4, h5⟩ := curve_of_le (E := E) (F := F) hK h1 hP (hlen.trans_lt ENNReal.ofReal_lt_top).ne
  rw [ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top, mul_comm]
  refine ((iInf₂_le x hx).trans (iInf₂_le y hy)).trans ?_
  have h6 := NonposCharge.Proofs.intDist_le_len h3 hPU
  rw [e0, e1] at h6
  exact h6.trans (h5.trans (mul_le_mul_right (hlen.trans hlc.le) _))

theorem contact_comp {E F : ExtMetric (Space d)} {K : ℝ} (hK : 0 < K) (h1 : ∀ p, F p ≤ ENNReal.ofReal K * E p) (h2 : ∀ p, E p ≤ ENNReal.ofReal K * F p) {z : Space d} {r C : ℝ} (hC : 0 ≤ C) (h : Contact E z r C) : Contact F z r (K * (C * K)) := by
  intro P₁ a₁ b₁ P₂ a₂ b₂ hP₁ hP₂
  have harm : ∀ {P : ℝ → Space d} {a b : ℝ}, IsArm F z r P a b → IsArm E z r P a b ∧ E.len P a b ≤ ENNReal.ofReal K * F.len P a b := fun hP => by
    obtain ⟨h3, h4, h5⟩ := curve_of_le (E := F) (F := E) hK h2 hP.curve hP.finite
    exact ⟨⟨⟨h3, h4, hP.mapsTo⟩, hP.left, hP.right⟩, h5⟩
  obtain ⟨k1, l1⟩ := harm hP₁
  obtain ⟨k2, l2⟩ := harm hP₂
  have h3 := h _ _ _ _ _ _ k1 k2
  have h4 : intSetDist F (buf z r) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂) ≤ ENNReal.ofReal K * intSetDist E (buf z r) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂) := intSetDist_comp hK h1 _ _ _
  refine h4.trans ?_
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul hC, mul_assoc, mul_assoc]
  refine mul_le_mul_right (h3.trans (mul_le_mul_right ?_ _)) _
  rw [mul_add]
  exact add_le_add l1 l2

/-- **contact in infinitely many shells for comparable metrics** -/
theorem sInf_of_comp {E F : ExtMetric (Space d)} {K : ℝ} (hK : 0 < K) (h1 : ∀ p, F p ≤ ENNReal.ofReal K * E p) (h2 : ∀ p, E p ≤ ENNReal.ofReal K * F p) (h : SInf E) : SInf F := by
  obtain ⟨C, h⟩ := h
  exact ⟨K * (max C 0 * K), h.mono fun j hj => contact_comp hK h1 h2 (le_max_right _ _) (hj.mono (le_max_left _ _))⟩

end AlmostSureLFPP.Bor
