import AllChargeCovariance.SkeLow
import AllChargeCovariance.ChaFinal
import NonposCharge.Proofs.S14TaiLab

/-!
# The certificates of the pair `(M, D̄)`

`ae_off`: `M ω (x, y) = ∞` unless `x = y` or `x, y ∈ 𝖶`; so labels at points outside `cbox 0 2` are trivial.
`ae_cert`: at most `J/100` of the labels in `[J, 2J]` at points of `cbox 0 J` are not certified for `(M, D̄)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Ske

variable {d : ℕ}

/-- `D = ∞` for pairs of different points which are not both in `W`. -/
def Off (W : Set (Space d)) (D : ExtMetric (Space d)) : Prop := ∀ x y : Space d, x ≠ y → ¬ (x ∈ W ∧ y ∈ W) → D (x, y) = ∞

theorem off_pull (φ : Space d → Space d) (W : Set (Space d)) (X : ExtMetric (Space d)) : Off W (Pul.pull φ W X) := fun x y h h' => by
  rw [Pul.pull_apply, Pul.pullFun, ite_eq_right h, ite_eq_right fun h2 => h' h2.2]

theorem isCompact_win : IsCompact (win d) := HigherDimLFPP.Osc.isCompact_box _ _

theorem win_sub_away (hd : 0 < d) {p : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) : win d ⊆ Cha.away p :=
  (cbox_mono 0 (by norm_num)).trans (Cha.cbox_subset_away hd hp)

/-- Points of a label far from the window. -/
theorem label_out {x : Space d} (hx : x ∉ cbox 0 2) {j : ℕ} (hj : 8 ≤ j) {w : Space d} (hw : w ∈ cbox 0 16) : centerAt (j : ℤ) x + (2 : ℝ) ^ (-(j : ℝ)) • w ∉ win d := fun h => hx fun i => by
  have h1 := h i; have h2 := centerAt_near' j x i; have h3 := hw i
  have hs : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 256 := by
    have h8 : (8 : ℝ) ≤ j := by exact_mod_cast hj
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h8)).trans (by norm_num)
  have h0 := tpos (-(j : ℝ))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero] at h1 h3 ⊢
  have h4 : |(2 : ℝ) ^ (-(j : ℝ)) * w i| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos h0]
    exact (mul_le_mul hs h3 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have e : x i = (x i - centerAt (j : ℤ) x i) + ((centerAt (j : ℤ) x i + (2 : ℝ) ^ (-(j : ℝ)) * w i) - (2 : ℝ) ^ (-(j : ℝ)) * w i) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h2 ((abs_sub _ _).trans (add_le_add h1 h4))).trans ?_)
  linarith

theorem labelMet_top {ξ : ℝ} {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D : ExtMetric (Space d)} (hD : Off (win d) D) {x : Space d} (hx : x ∉ cbox 0 2) {j : ℕ} (hj : 8 ≤ j) {u v : Space d}
    (hu : u ∈ cbox 0 16) (huv : u ≠ v) : labelMet ξ κ f D (centerAt j x) j (u, v) = ∞ := by
  rw [labelMet_apply, hD _ _ (fun h => huv ?_) fun h => label_out hx hj hu h.1]
  · exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 (mul_pos (mul_pos (tpos _) (κ j).2) (Real.exp_pos _)))).ne'
  · exact smul_right_injective _ (tpos _).ne' (add_left_cancel h)

theorem labelLower_off {ξ q : ℝ} {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D : ExtMetric (Space d)} (hD : Off (win d) D) {x : Space d} (hx : x ∉ cbox 0 2) {j : ℕ} (hj : 8 ≤ j) (L : ℕ) :
    LabelLower ξ q κ f D L (centerAt j x) j := fun l _ u hu v hv huv => by
  have hne : u ≠ v := by rintro rfl; exact huv fun i => by simpa using tpos _
  refine le_trans ?_ (Plane.le_intDist_self _ annA u v)
  exact (le_top.trans_eq (labelMet_top hD hx hj hu.1 hne).symm)

theorem not_isFar_off {ξ : ℝ} {κ κ' : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)} (hD : Off (win d) D) {x : Space d} (hx : x ∉ cbox 0 2) {j : ℕ} (hj : 8 ≤ j) (ε A : ℝ) :
    ¬ IsFar ε A (labelMet ξ κ f D (centerAt j x) j) (labelMet ξ κ' f E (centerAt j x) j) := by
  rintro ⟨Q, a, b, hQ, hR, h4, h8, hA, -⟩
  have hne : Q a ≠ Q b := fun h => h4.1 |> fun h1 => h8.2 fun i => by rw [← h]; exact (h1 i).trans_lt (by norm_num)
  have h1 := (Plane.le_intDist_self _ univ (Q a) (Q b)).trans (Plane.intDist_le_len _ hQ (mapsTo_univ _ _))
  have h2 := labelMet_top (ξ := ξ) (κ := κ) (f := f) hD hx hj (cbox_mono 0 (by norm_num) h4.1) hne
  exact absurd ((h2.symm.trans_le h1).trans hA) (not_le.2 ENNReal.ofReal_lt_top)

/-- The certificate for the pair from the one for `(E, E)` and (C2) for `D`. -/
theorem cert_pair {ξ q : ℝ} {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)} {L L' : ℕ} {z : Space d} {j : ℕ} (h : LabelCertified ξ q κ κ f E E L ⊤ z j)
    (h' : LabelLower ξ q κ f D L' z j) (hL' : 1 ≤ L') : LabelCertified ξ q κ κ f D E (max L L') ⊤ z j := by
  have h1 := Certified.mono h (le_max_left L L')
  refine ⟨h1.one_le, h1.bound, fun l hl hn X hX x hx y hy hxy => ?_, h1.connect, h1.cubes, h1.coarse⟩
  rcases hX with rfl | rfl
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h' l ((le_max_right _ _).trans hl) x hx y hy hxy)
    have h2 : (0 : ℝ) < L' := by exact_mod_cast hL'
    have h3 : (L' : ℝ) ≤ (max L L' : ℕ) := by exact_mod_cast le_max_right _ _
    have h4 : 0 ≤ uFun ξ q (labelEta f z j) l x := by unfold uFun; positivity
    gcongr
  · exact h1.lower l hl hn _ (Or.inr rfl) x hx y hy hxy

/-- The number of labels with `¬ C`, if `A ∧ B → C`. -/
theorem count_and {J : ℕ} {A B C : ℕ → Prop} {a b : ℝ} (hA : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ A j} : ℝ) ≤ a * J) (hB : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ B j} : ℝ) ≤ b * J)
    (h : ∀ j, J ≤ j → A j → B j → C j) : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ C j} : ℝ) ≤ (a + b) * J := by
  have h1 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ C j} ⊆ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ A j} ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ B j} := by
    rintro j ⟨e1, e2, e3⟩
    by_cases h4 : A j
    · exact Or.inr ⟨e1, e2, fun h5 => e3 (h j e1 h4 h5)⟩
    · exact Or.inl ⟨e1, e2, h4⟩
  have h2 := (Set.ncard_le_ncard h1 ((All12.finite_depths J _).union (All12.finite_depths J _))).trans (Set.ncard_union_le _ _)
  have h3 : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ C j} : ℝ) ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ A j} + Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ B j} := by exact_mod_cast h2
  linarith

/-! ### The random metric -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem isAdmissible_Hfine (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : IsAdmissible (E := Space d) S.Hfine P :=
  (ST.isAdmissible_iff_LGF _ P).2 (isLGFPlusCont_Hfine hd S)

omit [NeZero d] in
theorem ae_off (hd : 3 ≤ d) {ψ q : ℝ} (T : Pul.PullTheory ψ q X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → Distribution d} (hη : IsAdmissible (E := Space d) η P)
    {p : Space d} (hp : p ≠ 0) (hp' : 64 * (d : ℝ) ≤ ‖p‖) {M : Ω → ExtMetric (Space d)} (hM : IsChartMet X q hp P η M) : ∀ᵐ ω ∂P, Off (win d) (M ω) := by
  obtain ⟨N, hN, hNU, Q, f, -, hdes, -, -, hrep⟩ := T.exists_rep (Cha.chart hp) (Cha.isPreconnected_away (by omega) p) isCompact_win (win_sub_away (by omega) hp') P η hη
  refine hdes.2 (fun ω => Off (win d) (M ω)) ?_
  filter_upwards [hM N hN hNU Q Prod.fst _ hrep] with ω h
  rw [h]; exact off_pull _ _ _

omit [NeZero d] in
theorem ae_regular (hd : 3 ≤ d) {ψ q : ℝ} (T : Pul.PullTheory ψ q X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → Distribution d} (hη : IsAdmissible (E := Space d) η P)
    {p : Space d} (hp : p ≠ 0) (hp' : 64 * (d : ℝ) ≤ ‖p‖) {M : Ω → ExtMetric (Space d)} (hM : IsChartMet X q hp P η M) : ∀ᵐ ω ∂P, IsLocallyRegular (M ω) :=
  T.regular (Cha.chart hp) (Cha.isPreconnected_away (by omega) p) isCompact_win (win_sub_away (by omega) hp') P η hη M hM

/-- The bad labels of the pair `(M, D̄)`: at most `J/100`. -/
theorem ae_cert (hd : 3 ≤ d) (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hL : LowerWindows K ξ X R₀) (T : Pul.PullTheory ξ (charge K ξ) X) : ∃ L : ℕ, 1 ≤ L ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ → 64 * (d : ℝ) ≤ ‖p‖ → ∀ M : Ω → ExtMetric (Space d), IsChartMet X (charge K ξ) hp P S.Hfine M →
      ∀ᵐ ω ∂P, ∀ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) J, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧
        ¬ LabelCertified ξ (charge K ξ) (Cer.kapX K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) (S.barMet X ω) L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 100 * J := by
  obtain ⟨L₁, J₁, C₁, h₁⟩ := hE (1 / 200) (by norm_num) 1
  obtain ⟨L₂, J₂, C₂, hL₂, h₂⟩ := hL (1 / 200) (by norm_num) 1
  refine ⟨max L₁ L₂, hL₂.trans (le_max_right _ _), fun {Ω _ P} S {p} hp hpR hp' M hM => ?_⟩
  have := S.isProbabilityMeasure
  have k₁ := Sav.ae_eventually_of_bound (d := d) (P := P) fun J h1 h2 => h₁ S 0 0 J J h1 h2
  have k₂ := Sav.ae_eventually_of_bound (d := d) (P := P) fun J h1 h2 => h₂ S hp hpR M hM 0 0 J J h1 h2
  filter_upwards [k₁, k₂, ae_off hd T (isAdmissible_Hfine hd S) hp hp' hM] with ω e₁ e₂ e₃
  filter_upwards [e₁, e₂, eventually_ge_atTop 8] with J g₁ g₂ hJ x hx
  have hx' : x ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-((0 : ℕ) : ℝ)) * J) := by simpa using hx
  have a₁ := not_not.1 g₁ x hx'
  have a₂ : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) L₂ (centerAt j x) j} : ℝ) ≤ 1 / 200 * J := by
    by_cases hx2 : x ∈ cbox 0 2
    · simpa only [zero_add] using not_not.1 g₂ x hx' hx2
    · have h0 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) L₂ (centerAt j x) j} = ∅ :=
        eq_empty_of_forall_notMem fun j hj => hj.2.2 (labelLower_off e₃ hx2 (hJ.trans hj.1) L₂)
      rw [h0, ncard_empty, Nat.cast_zero]; positivity
  simp only [zero_add] at a₁
  refine (count_and a₁ a₂ fun j _ h h' => cert_pair h h' hL₂).trans (le_of_eq ?_)
  ring

end AllChargeCovariance.Ske
