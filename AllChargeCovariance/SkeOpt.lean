import AllChargeCovariance.SkeCert
import NonposCharge.Proofs.S10OneD
import NonposCharge.Proofs.S12All

/-!
# `D̄ ≤ M` for the metric `M` of every chart

`exists_le`: `D̄ ≤ c·M` with one constant. `improve`: a constant `c₀ > 1` can be made smaller. `le_one`: `D̄ ≤ M`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Ske

variable {d : ℕ}

/-- The good labels are many if the bad ones are few. -/
theorem count_good {J : ℕ} {C : ℕ → Prop} {a : ℝ} (h : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ C j} : ℝ) ≤ a * J) : (1 - a) * J ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ C j} := by
  have h1 : Icc J (2 * J) ⊆ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ C j} ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ C j} := fun j hj => by
    by_cases h4 : C j
    · exact Or.inl ⟨hj.1, hj.2, h4⟩
    · exact Or.inr ⟨hj.1, hj.2, h4⟩
  have h2 := (Set.ncard_le_ncard h1 ((All12.finite_depths J _).union (All12.finite_depths J _))).trans (Set.ncard_union_le _ _)
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at h2
  have h3 : ((2 * J + 1 - J : ℕ) : ℝ) ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ C j} + Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ C j} := by exact_mod_cast h2
  rw [show 2 * J + 1 - J = J + 1 by omega] at h3
  push_cast at h3
  linarith

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- `D̄ ≤ c·M` almost surely, for every setup and every chart with `|p| ≥ R`. -/
def LeAll (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (R c : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R ≤ ‖p‖ → 64 * (d : ℝ) ≤ ‖p‖ →
    ∀ M : Ω → ExtMetric (Space d), IsChartMet X (charge K ξ) hp P S.Hfine M → ∀ᵐ ω ∂P, ∀ x y : Space d, S.barMet X ω (x, y) ≤ ENNReal.ofReal c * M ω (x, y)

theorem LeAll.mono {R c c' : ℝ} (h : LeAll K ξ X R c) (hc : c ≤ c') : LeAll K ξ X R c' := fun S _ hp h1 h2 M hM =>
  (h S hp h1 h2 M hM).mono fun _ h x y => (h x y).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)

omit [NeZero d] in
theorem kapX_eq (j : ℕ) : Cer.kapX K ξ j = twoPow ((1 - ξ * charge K ξ) * j) := rfl

/-- **Comparison with one constant.** -/
theorem exists_le (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hL : LowerWindows K ξ X R₀)
    (T : Pul.PullTheory ξ (charge K ξ) X) : ∃ c : ℝ, 0 < c ∧ LeAll K ξ X R₀ c := by
  obtain ⟨L, hL1, hcert⟩ := ae_cert hd hE hL T
  obtain ⟨Cs, hCs, hfield⟩ := ae_fieldLow K
  obtain ⟨C₀, hC₀, hle⟩ := One.le_of_goodPair hd hξ (charge K ξ) L (lowC_pos (q := charge K ξ) hξ hCs)
  refine ⟨C₀ * 1, by positivity, fun {Ω _ P} S {p} hp h1 h2 M hM => ?_⟩
  have := S.isProbabilityMeasure
  filter_upwards [hcert S hp h1 h2 M hM, hfield S, ae_regular hd T (isAdmissible_Hfine hd S) hp h2 hM, ae_isLocallyRegular_barMet hd hξ hX.strong S] with ω e₁ e₂ e₃ e₄
  refine hle one_pos (κ := Cer.kapX K ξ) (κ' := Cer.kapX K ξ) (f := S.levels ω) ⟨Proofs.continuous_levels S ω, e₃, e₄, fun V hV => ?_, ?_, ?_⟩
  · obtain ⟨l₁, k₁⟩ := low_of_cert (by omega) hξ hL1 hCs kapX_eq (Or.inl rfl) e₃ e₂ (by norm_num) e₁ V hV
    obtain ⟨l₂, k₂⟩ := low_of_cert (by omega) hξ hL1 hCs kapX_eq (Or.inr rfl) e₄ e₂ (by norm_num) e₁ V hV
    exact ⟨max l₁ l₂, fun l hl x hx y hy => ⟨k₁ l ((le_max_left _ _).trans hl) x hx y hy, k₂ l ((le_max_right _ _).trans hl) x hx y hy⟩⟩
  · filter_upwards [e₁] with J hJ x hx
    exact (hJ x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg J))
  · refine Eventually.frequently (Eventually.of_forall fun J => ?_)
    refine le_trans ?_ (count_good (a := 0) (C := fun j => ((Cer.kapX K ξ j : ℝ) / Cer.kapX K ξ j) ≤ 1) ?_)
    · have := Nat.cast_nonneg (α := ℝ) J; linarith
    · have h0 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ ((Cer.kapX K ξ j : ℝ) / Cer.kapX K ξ j) ≤ 1} = ∅ := eq_empty_of_forall_notMem fun j hj => hj.2.2 (div_self (Cer.kapX K ξ j).2.ne').le
      rw [h0]; simp

/-- **A constant larger than one can be improved.** -/
theorem improve (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hL : LowerWindows K ξ X R₀) (hT : FewFar K ξ X R₀)
    (T : Pul.PullTheory ξ (charge K ξ) X) {c₀ : ℝ} (h1 : 1 < c₀) (hle : LeAll K ξ X R₀ c₀) : ∃ m : ℝ, 0 < m ∧ m < c₀ ∧ LeAll K ξ X R₀ m := by
  obtain ⟨L, hL1, hcert⟩ := ae_cert hd hE hL T
  obtain ⟨Cs, hCs, hfield⟩ := ae_fieldLow K
  obtain ⟨C, hC, hshort⟩ := Sav.shortcut hd hξ (charge K ξ)
  obtain ⟨b₃, hb₃, hlen⟩ := All12.exists_length (d := d) hξ (charge K ξ) (L := L)
  have hc₀ : 0 < c₀ := by linarith
  have hc₂ := lowC_pos (q := charge K ξ) hξ hCs
  set c₂ := lowC ξ (charge K ξ) Cs with hc₂d
  set θ : ℝ := (2 : ℝ) ^ (-(1000 * (c₂ + 1))) with hθ
  have hθ0 : 0 < θ := tpos _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  obtain ⟨m, hLm, hm⟩ := Sav.exists_level (C * L ^ 2) (show 0 < θ / 16 by positivity) L
  set e : ℝ := C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (m + 20 : ℕ)) with he
  have he0 : 0 ≤ e := mul_nonneg (by positivity) (tpos _).le
  set H : ℝ := (2 : ℝ) ^ ((L : ℝ) * (m + 20 : ℕ)) with hH
  have hH1 : 1 ≤ H := Real.one_le_rpow one_le_two (by positivity)
  have hA : 1 ≤ 4 * θ⁻¹ * H := one_le_mul_of_one_le_of_one_le (by linarith [(one_le_inv₀ hθ0).2 hθ1]) hH1
  set δ : ℝ := (c₀ - 1) * b₃ / 2 with hδd
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) hb₃) two_pos
  set k : ℝ := max (c₀ / 2) (c₀ - δ / (4 * θ⁻¹ * H)) with hk
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨k, hk0, max_lt (by linarith) (by linarith [div_pos hδ (one_pos.trans_le hA)]), fun {Ω _ P} S {p} hp g1 g2 M hM => ?_⟩
  have := S.isProbabilityMeasure
  filter_upwards [hle S hp g1 g2 M hM, hcert S hp g1 g2 M hM, hfield S, ae_regular hd T (isAdmissible_Hfine hd S) hp g2 hM, ae_isLocallyRegular_barMet hd hξ hX.strong S,
    hT δ (4 * θ⁻¹ * H) hδ hA S hp g1 M hM, ae_off hd T (isAdmissible_Hfine hd S) hp g2 hM] with ω e₀ e₁ e₂ e₃ e₄ e₅ e₆
  have hO : Sav.Outcome ξ (charge K ξ) c₀ δ c₂ H e L (Cer.kapX K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) (S.barMet X ω) :=
    { regD := e₃
      le := e₀
      cont := Proofs.continuous_levels S ω
      short := fun η sD sE r z hη hc Γ l hΓ => hshort L m hLm η _ _ sD sE r z hη e₃ e₄ hc Γ l hΓ
      cert := e₁
      low := fun V hV => low_of_cert (by omega) hξ hL1 hCs kapX_eq (Or.inl rfl) e₃ e₂ (by norm_num) e₁ V hV
      freq := fun R => Eventually.frequently (by
        filter_upwards [e₁, e₅, eventually_ge_atTop R, eventually_ge_atTop 8] with J f₁ f₂ hJR hJ8 x hx
        have hx' : x ∈ cbox (0 : Space d) J := cbox_mono 0 (by exact_mod_cast hJR) hx
        have f₃ : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ ¬ IsFar δ (4 * θ⁻¹ * H) (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (M ω) (centerAt j x) j)
            (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (S.barMet X ω) (centerAt j x) j)} : ℝ) ≤ 1 / 2 * J := by
          simp only [not_not]
          by_cases hx2 : x ∈ cbox 0 2
          · exact f₂ x hx2
          · have h0 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ IsFar δ (4 * θ⁻¹ * H) (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (M ω) (centerAt j x) j)
                (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (S.barMet X ω) (centerAt j x) j)} = ∅ := eq_empty_of_forall_notMem fun j hj => not_isFar_off e₆ hx2 (hJ8.trans hj.1) _ _ hj.2.2
            rw [h0, ncard_empty, Nat.cast_zero]; positivity
        refine le_trans ?_ (count_good (count_and (f₁ x hx') f₃ fun j _ hc hf => ?_))
        · have := Nat.cast_nonneg (α := ℝ) J; linarith
        · have hr : (Cer.kapX K ξ j : ℝ) / Cer.kapX K ξ j = 1 := div_self (Cer.kapX K ξ j).2.ne'
          refine ⟨hr.trans_le h1.le, ?_⟩
          exact All12.not_noSaving one_pos h1 hr.le hb₃ hδ.le (one_mul δ).le (hlen _ _ _ hc) hf) }
  exact Sav.le_of_geodesics e₃ hk0 fun Γ l R hΓ hR => Sav.geodesic_saving e₀ hc₀ hk0 hΓ fun t ht ε hε =>
    Sav.geodesic_interval (by omega) hO hc₀ hδ hc₂ (one_pos.trans_le hH1) he0 (by linarith) (le_max_left _ _) (le_max_right _ _) hΓ hR ht hε

/-- **The optimal constant is at most `1`.** -/
theorem le_one (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hL : LowerWindows K ξ X R₀) (hT : FewFar K ξ X R₀)
    (T : Pul.PullTheory ξ (charge K ξ) X) : LeAll K ξ X R₀ 1 := by
  by_contra hno
  set s : Set ℝ := {c | 0 < c ∧ LeAll K ξ X R₀ c} with hs
  obtain ⟨c, hc, hc'⟩ := exists_le hd hξ hX hE hL T
  have hne : s.Nonempty := ⟨c, hc, hc'⟩
  have h1 : ∀ c ∈ s, 1 ≤ c := fun c hc => le_of_not_ge fun h => hno (LeAll.mono hc.2 h)
  have h2 : 1 ≤ sInf s := le_csInf hne h1
  have h3 : LeAll K ξ X R₀ (sInf s) := fun {Ω _ P} S {p} hp g1 g2 M hM => by
    have h4 : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ x y : Space d, S.barMet X ω (x, y) ≤ ENNReal.ofReal (sInf s + 1 / ((n : ℝ) + 1)) * M ω (x, y) := fun n => by
      obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf s < sInf s + 1 / ((n : ℝ) + 1) by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
      exact LeAll.mono hc.2 hlt.le S hp g1 g2 M hM
    filter_upwards [ae_all_iff.2 h4] with ω hω x y
    have t1 : Tendsto (fun n : ℕ => ENNReal.ofReal (sInf s + 1 / ((n : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal (sInf s + 0))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [add_zero] at t1
    exact ge_of_tendsto' (ENNReal.Tendsto.mul_const t1 (Or.inl (ENNReal.ofReal_pos.2 (by linarith)).ne')) fun n => hω n x y
  rcases h2.eq_or_lt with h | h
  · exact hno (h ▸ h3)
  · obtain ⟨m, hm, hlt, hm'⟩ := improve hd hξ hX hE hL hT T h h3
    exact absurd (csInf_le ⟨1, h1⟩ ⟨hm, hm'⟩) (not_le.2 hlt)

end AllChargeCovariance.Ske
