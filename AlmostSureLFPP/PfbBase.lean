import AlmostSureLFPP.PfbWorld

/-!
# C3 (`d = 2`), part 7: change of the kernel; the package at bounded depths for all `k`

`pkg_close`, `near_close`: the packages pass from one kernel to another one whose field is close on `Q_3`. `close2`: two members of the family are close to each other.
`base`: for every `V` one `Λ` serves all `k` and all depths in `[0,V]`: for `k ≥ K` the field of `κ_k` is close to that of `κ_K`, and B3b is used for `κ_K` (with the normalizer `1`) and for the finitely many `k < K`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pfb

/-- the fields of `κ` and `κ'` differ by at most `η` on `Q_3` at depth `v` -/
def Clo (κ κ' : Mollifier 2) (η v : ℝ) (ω : Distribution 2) : Prop := ∀ x ∈ cbox (0 : Space 2) 3, |W₀.cut (some κ') (dep v) ω x - W₀.cut (some κ) (dep v) ω x| ≤ η

theorem Clo.bi {κ κ' : Mollifier 2} {ψ η v : ℝ} (hψ : 0 < ψ) {ω : Distribution 2} (h : Clo κ κ' η v ω) (a : Scale → ℝ) : Bi (Real.exp (ψ * η)) (buf 0 1) (W₀.T (some κ) ψ a v ω) (W₀.T (some κ') ψ a v ω) :=
  bi_path hψ fun x hx => by
    have e : (W₀.φ (some κ') ψ a v ω) x - (W₀.φ (some κ) ψ a v ω) x = W₀.cut (some κ') (dep v) ω x - W₀.cut (some κ) (dep v) ω x := sub_sub_sub_cancel_right _ _ _
    rw [e]; exact h x (buf_sub hx)

theorem out_two {p q r : Distribution 2 → Prop} {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hp : normLGFLaw 2 {ω | ¬ p ω} ≤ ENNReal.ofReal c) (hq : normLGFLaw 2 {ω | ¬ q ω} ≤ ENNReal.ofReal c') (h : ∀ ω, p ω → q ω → r ω) :
    normLGFLaw 2 {ω | ¬ r ω} ≤ ENNReal.ofReal (c + c') := by
  rw [ENNReal.ofReal_add hc hc']
  refine (measure_mono fun ω (hω : ¬ r ω) => ?_).trans ((measure_union_le _ _).trans (add_le_add hp hq))
  by_cases h1 : p ω
  · exact Or.inr fun h2 => hω (h ω h1 h2)
  · exact Or.inl h1

variable {κ κ' : Mollifier 2} {ψ η v : ℝ} {a : Scale → ℝ} {D : Distribution 2 → LSCMetric (Space 2)}

theorem pkg_close (hψ : 0 < ψ) (hη : 0 ≤ η) {Λ p e : ℝ} (hΛ : 0 < Λ) (hp : 0 ≤ p) (he : 0 ≤ e) (h : W₀.Pkg (some κ) ψ a D Λ p v) (hc : normLGFLaw 2 {ω | ¬ Clo κ κ' η v ω} ≤ ENNReal.ofReal e) :
    W₀.Pkg (some κ') ψ a D (Real.exp (ψ * η) ^ 2 * Λ) (p + e) v :=
  out_two hp he h hc fun _ h1 h2 => pkg_change (Real.one_le_exp (by positivity)) (h2.bi hψ a) hΛ h1

theorem near_close (hψ : 0 < ψ) (hη : 0 ≤ η) {C δ p e : ℝ} (hC : 0 < C) (hp : 0 ≤ p) (he : 0 ≤ e) (h : normLGFLaw 2 {ω | ¬ NearPkg (W₀.M D ω) (W₀.T (some κ) ψ a v ω) C δ} ≤ ENNReal.ofReal p) (hc : normLGFLaw 2 {ω | ¬ Clo κ κ' η v ω} ≤ ENNReal.ofReal e) :
    normLGFLaw 2 {ω | ¬ NearPkg (W₀.M D ω) (W₀.T (some κ') ψ a v ω) (Real.exp (ψ * η) ^ 2 * C) δ} ≤ ENNReal.ofReal (p + e) :=
  out_two hp he h hc fun _ h1 h2 => near_change (Real.one_le_exp (by positivity)) (h2.bi hψ a) hC h1

/-- two members of the family are close where both are close to the heat kernel -/
theorem close2 {κ : ℕ → Mollifier 2} (hκ : NearHeat κ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (k k' : ℕ) (η v e : ℝ), 0 < η → 0 ≤ v → 0 ≤ e → bnd c C (η / 2) v k ≤ e / 2 → bnd c C (η / 2) v k' ≤ e / 2 →
    normLGFLaw 2 {ω | ¬ Clo (κ k) (κ k') η v ω} ≤ ENNReal.ofReal e := by
  obtain ⟨X, hX⟩ := Nzr.exists_isHeatConvolution (normLGFLaw 2) id Exq.isNormalizedLGF_id
  obtain ⟨c, C, hc, hC, H⟩ := close_heat hκ
  refine ⟨c, 3 ^ 2 * C, hc, by positivity, fun k k' η v e hη hv he h1 h2 => ?_⟩
  have h3 := fun m => H (normLGFLaw 2) id X Exq.isNormalizedLGF_id hX m 3 (η / 2) v (by norm_num) (by positivity) hv
  rw [← add_halves e]
  refine out_two (by positivity) (by positivity) ((h3 k).trans (ENNReal.ofReal_le_ofReal h1)) ((h3 k').trans (ENNReal.ofReal_le_ofReal h2)) fun ω h4 h5 x hx => ?_
  have h6 := abs_le.1 (h4 x hx)
  have h7 := abs_le.1 (h5 x hx)
  change |mollifiedField (κ k') (dep v) (id ω) x - mollifiedField (κ k) (dep v) (id ω) x| ≤ η
  exact abs_le.2 ⟨by linarith [h6.1, h6.2, h7.1, h7.2], by linarith [h6.1, h6.2, h7.1, h7.2]⟩

/-- the medians at the depths `v ∈ [0,V]` are bounded by one constant for all kernels close to `κ` -/
theorem med_bdd {s : ℝ} (hs : 0 < s) (hs1 : 2 * s ≤ 3) (κ : Mollifier 2) (ψ V : ℝ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (κ' : Mollifier 2), ∀ v ∈ Icc 0 V, normLGFLaw 2 {ω | ¬ Clo κ κ' 1 v ω} ≤ ENNReal.ofReal (1 / 8) → M⁻¹ ≤ md ψ s κ' (dep v) ∧ md ψ s κ' (dep v) ≤ M := by
  obtain ⟨r, hr⟩ := κ.1.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space 2)
  obtain ⟨B, hB⟩ := Mdn.exists_bound W₀ (o := some κ) (ρ₀ := r) hr 0 V (2 * s)
  obtain ⟨C, hC, H⟩ := Mdn.cross_bounds (d := 2) ψ (B + 1) hs
  refine ⟨max C 1, le_max_right _ _, fun κ' v hv hc => ?_⟩
  have h4 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [h4] at hB
  have h1 := out_two (by norm_num) (by norm_num) hB hc (r := fun ω => ENNReal.ofReal C⁻¹ ≤ crossT (lfppDist ψ (W₀.cut (some κ') (dep v) ω)) s (2 * s) ∧ crossT (lfppDist ψ (W₀.cut (some κ') (dep v) ω)) s (2 * s) ≤ ENNReal.ofReal C) fun ω h2 h3 => H _ fun x hx => by
    have h5 := abs_le.1 (h2 v hv x hx)
    have h6 := abs_le.1 (h3 x fun i => (hx i).trans hs1)
    exact abs_le.2 ⟨by linarith [h5.1, h6.1], by linarith [h5.2, h6.2]⟩
  have h2 : ENNReal.ofReal (1 / 4 + 1 / 8) < 2⁻¹ := by
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have h3 : ENNReal.ofReal C⁻¹ ≤ lowerMed (normLGFLaw 2) fun ω => crossT (lfppDist ψ (W₀.cut (some κ') (dep v) ω)) s (2 * s) := Exp.le_lowerMed (lt_of_le_of_lt (by simpa only [not_le] using Mdn.out_le h1 fun _ h => h.1) h2)
  have h5 : (lowerMed (normLGFLaw 2) fun ω => crossT (lfppDist ψ (W₀.cut (some κ') (dep v) ω)) s (2 * s)) ≤ ENNReal.ofReal C := Exp.lowerMed_le (lt_of_le_of_lt (by simpa only [not_le] using Mdn.out_le h1 fun _ h => h.2) h2)
  exact ⟨(inv_anti₀ hC (le_max_left _ _)).trans ((ENNReal.ofReal_le_iff_le_toReal (h5.trans_lt ENNReal.ofReal_lt_top).ne).1 h3), (ENNReal.toReal_le_of_le_ofReal hC.le h5).trans (le_max_left _ _)⟩

/-- **bounded depths, all `k`** -/
theorem base (hb : StB3b 2) {κ : ℕ → Mollifier 2} (hκ : NearHeat κ) {q s : ℝ} (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs1 : 2 * s ≤ 3) (V : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (k : ℕ), ∀ v ∈ Icc 0 V, W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D Λ p v := by
  have hψ := Dir.pos_of_isLQGMetric hD
  obtain ⟨C₀, -, hsupp⟩ := hκ.supp
  obtain ⟨c, C, hc, hC, hcl⟩ := close2 hκ
  set e : ℝ := min (1 / 8) (p / 2) with he
  have he0 : 0 < e := lt_min (by norm_num) (by positivity)
  obtain ⟨K, hK⟩ := small_bdd (c := c) (C := C) (η := 1 / 2) (q := e / 2) hc hC (by norm_num) (by positivity) V
  have hc' : ∀ k, K ≤ k → ∀ v ∈ Icc 0 V, normLGFLaw 2 {ω | ¬ Clo (κ K) (κ k) 1 v ω} ≤ ENNReal.ofReal e := fun k hk v hv => hcl K k 1 v e one_pos hv.1 he0.le (hK K le_rfl v hv.2) (hK k hk v hv.2)
  obtain ⟨M, hM, hmed⟩ := med_bdd hs hs1 (κ K) ψ V
  -- one kernel, normalizer `1`
  obtain ⟨Λ₁, hΛ₁, h1⟩ := hb le_rfl ψ q D hD (normLGFLaw 2) W₀ (some (κ K)) _ (hsupp K) (fun _ => 1) (fun _ => one_pos) 0 V (p / 2) le_rfl (fun _ => ⟨1, one_pos, fun _ _ => by norm_num⟩) (by positivity)
  -- the finitely many others
  choose Λ₂ hΛ₂ h2 using fun k : ℕ => hb le_rfl ψ q D hD (normLGFLaw 2) W₀ (some (κ k)) _ (hsupp k) (md ψ s (κ k)) (md_pos hs _) 0 V p le_rfl (Mdn.main_a 2 le_rfl ψ s hs _ W₀ (some (κ k)) _ (hsupp k)).2 hp
  have hE : 1 ≤ Real.exp (ψ * 1) := Real.one_le_exp (by positivity)
  have hΛ₃ : 1 ≤ M ^ 2 * (Real.exp (ψ * 1) ^ 2 * Λ₁) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) hΛ₁)
  have hsum : 0 ≤ ∑ k ∈ Finset.range K, Λ₂ k := Finset.sum_nonneg fun k _ => by linarith [hΛ₂ k]
  refine ⟨M ^ 2 * (Real.exp (ψ * 1) ^ 2 * Λ₁) + ∑ k ∈ Finset.range K, Λ₂ k, by linarith, fun k v hv => ?_⟩
  rcases lt_or_ge k K with hk | hk
  · refine (h2 k v hv).mono (by linarith [hΛ₂ k]) ?_ le_rfl
    have := Finset.single_le_sum (f := Λ₂) (fun i _ => by linarith [hΛ₂ i]) (Finset.mem_range.2 hk)
    linarith
  · have h3 := pkg_close (κ' := κ k) hψ zero_le_one (by linarith) (by positivity) he0.le (h1 v hv) (hc' k hk v hv)
    obtain ⟨h4, h5⟩ := hmed (κ k) v hv ((hc' k hk v hv).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    have h6 : W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D (M ^ 2 * (Real.exp (ψ * 1) ^ 2 * Λ₁)) (p / 2 + e) v :=
      Mdn.out_le h3 fun ω h7 => pkg_change hM (bi_unit hψ hM one_pos (by rwa [one_mul]) (by rwa [one_mul]) _ _) (by positivity) h7
    exact h6.mono (by linarith) (by linarith) (by linarith [min_le_right (1 / 8 : ℝ) (p / 2)])

end AlmostSureLFPP.Pfb
