import NonposCharge.Proofs.S11CntY

/-!
# Proposition 11.17 (`prop:count`), Step 3: from the good event to a type
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Ext

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} {ω : O}

/-- The event `𝓕' \ 𝓕` of Step 3 for one window. -/
structure GoodEv (V : A.Field K ω) (ξ : ℝ) (v : ℕ → TestNoise d) (Bd : Set O) (γ AQ Ac θ b₂ ℓ₀ ε₀ K₁ κ₀ : ℝ) (LE M m : ℕ) (p : C(Space d, ℝ) × Triple d) : Prop where
  reg : RegW V ξ p
  ext : V.ExtremalPaths ξ γ AQ LE Ac θ b₂ m p
  con : ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ A.shift^[j] ω ∈ Bd ∧
      ¬ IsContracted K ξ v Ac ℓ₀ ε₀ M (V.subTriple ξ p (centerAt j x) j).2.1 (V.subTriple ξ p (centerAt j x) j).2.2} : ℝ) ≤ 1 / 10 * m
  noi : ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ p.2 ∈ bigN v M K₁ (centerAt j x) j} : ℝ) ≤ 1 / 10 * m
  far : ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x 1 → ENNReal.ofReal ((2 : ℝ) ^ (-(κ₀ * m))) ≤ V.winD ξ p (x, y)

omit [NeZero d] in
theorem notMem_obox_of {x y : Space d} {a b c : ℝ} (hx : x ∉ obox 0 a) (hy : y ∈ cbox 0 b) (h : c ≤ a - b) : y ∉ obox x c ∧ x ∉ obox y c := by
  have h1 : ∃ i, a ≤ |x i - (0 : Space d) i| := by
    by_contra h'; push Not at h'; exact hx h'
  obtain ⟨i, hi⟩ := h1
  have h2 := hy i
  rw [PiLp.zero_apply, sub_zero] at hi h2
  have h3 := abs_sub_abs_le_abs_sub (x i) (y i)
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · have := h' i; rw [abs_sub_comm] at this; linarith
  · have := h' i; linarith

theorem center_ok (hξ : 0 < ξ) (V : A.Field K ω) {v : ℕ → TestNoise d} (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) {Bd : Set O} {γ AQ Ac θ b₂ ℓ₀ ε₀ K₁ κ₀ As b₁ : ℝ} {LE L M m : ℕ} {p : C(Space d, ℝ) × Triple d}
    (hg : GoodEv V ξ v Bd γ AQ Ac θ b₂ ℓ₀ ε₀ K₁ κ₀ LE M m p) (hL : LE ≤ L) (hres : ResL d ξ (charge K ξ) L As b₁) (hγ : 0 ≤ γ) (hAc : 1 ≤ Ac) (hb₂ : b₂ ∈ Ioo (0 : ℝ) 1) (hm : 6 ≤ m)
    (hsm : b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)) ≤ 1) (henv : (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ A.shift^[j] ω ∈ Bd} : ℝ) ≤ 1 / 20 * (2 * m + 1))
    {B₁ B₂ : Set (Space d)} (hB₁ : B₁ ⊆ cbox 0 4.6 \ obox 0 4.4) (hB₂ : B₂ ⊆ cbox 0 7.6 \ obox 0 7.4) {P : ℝ → Space d} {l : ℝ} (hP : IsGeo (V.winD ξ p) ringU B₁ B₂ P l) (hl : l ≤ AQ)
    (hext : ENNReal.ofReal (l - (2 : ℝ) ^ (-(6 * γ * m))) ≤ intSetDist (V.winE ξ p) ringU B₁ B₂) {t : ℝ} (ht : t ∈ Icc 0 l) (h1 : P t ∈ cbox 0 6.5) (h2 : P t ∉ obox 0 5.5) :
    ∃ j ∈ Finset.Icc m (2 * m), ∃ q ∈ 𝒬s γ θ b₂ Ac m, ∃ i ∈ Finset.range (M + 1), CenterOK V ξ v P l As b₁ ε₀ ℓ₀ K₁ Ac M p j q i (centerAt j (P t)) := by
  have hx12 : P t ∈ cbox (0 : Space d) 12 := fun i => (h1 i).trans (by norm_num)
  have e4 : (2 : ℝ) ^ (4 - (m : ℝ)) ≤ 1 / 4 := by
    have : (6 : ℝ) ≤ m := by exact_mod_cast hm
    calc (2 : ℝ) ^ (4 - (m : ℝ)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 4 := by rw [Real.rpow_neg two_pos.le]; norm_num
  have f0 : P 0 ∉ obox (P t) ((2 : ℝ) ^ (4 - (m : ℝ))) := (notMem_obox_of h2 (hB₁ hP.start).1 (by linarith)).1
  have fl : P l ∉ obox (P t) ((2 : ℝ) ^ (4 - (m : ℝ))) := (notMem_obox_of (hB₂ hP.stop).2 h1 (by linarith)).2
  have hself : P t ∈ obox (P t) ((2 : ℝ) ^ (4 - (m : ℝ))) := fun i => by rw [sub_self, abs_zero]; exact Real.rpow_pos_of_pos two_pos _
  have htI : t ∈ Ioo 0 l := ⟨lt_of_le_of_ne ht.1 fun e => f0 (e ▸ hself), lt_of_le_of_ne ht.2 fun e => fl (e ▸ hself)⟩
  obtain ⟨g1, g2, g3⟩ := hg.ext P l hP.param hP.maps hl (hext.trans (Bind.intSetDist_le hP.start hP.stop)) t htI (fun i => (h1 i).trans (by norm_num)) (fun h => h2 fun i => (h i).trans (by norm_num)) f0 fl
  obtain ⟨j, hj1, hj2, hj3, n1, n2, n3, n4⟩ := exists_depth (by omega) g1 (hg.con _ hx12) (hg.noi _ hx12) henv
  obtain ⟨c1, c2, c3⟩ := not_not.1 n1
  have c4 : IsContracted K ξ v Ac ℓ₀ ε₀ M (V.subTriple ξ p (centerAt j (P t)) j).2.1 (V.subTriple ξ p (centerAt j (P t)) j).2.2 := by
    by_contra h; exact n2 ⟨n4, h⟩
  have hfar := far_notMem hj1 fl
  obtain ⟨i, hi, hbind, hgain⟩ := gain_of_contract hξ hv hg.reg.regD hP.param (r := twoPow (-(j : ℝ))) (s := V.subUnit ξ p (centerAt j (P t)) j) c4 ht (cube_mono (by norm_num) (mem_center j (P t)))
    (fun h => hfar fun i => (h i).le.trans (mul_le_mul_of_nonneg_right (by norm_num) (twoPow (-(j : ℝ))).2.le)) c3
  obtain ⟨q, hq, q1, q2⟩ := exists_q hγ hAc hb₂ (V.subUnit ξ p (centerAt j (P t)) j).2 (by omega) hsm c2 c3 (g2 j hj3 hj2) (g3 j hj1 (by omega))
  refine ⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, q, hq, i, Finset.mem_range.2 (Nat.lt_succ_iff.2 hi), V.subUnit ξ p (centerAt j (P t)) j, ⟨q1, q2, ?_, ?_, hbind⟩, hgain, ?_, c3⟩
  · exact center_ringU (by omega) (fun i => (h1 i).trans (by norm_num)) fun h => h2 fun i => (h i).trans (by norm_num)
  · exact fun X hX => hres _ _ _ (fun l => ((Win.continuous_winEta V p (j + l)).comp (continuous_const.add (continuous_const_smul _))).sub continuous_const)
      (affMet_isLocallyRegular hg.reg.regD _ _ _) (affMet_isLocallyRegular hg.reg.regE _ _ _) (Certified.mono c1 hL) _ (hX.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl)
  · by_contra h
    exact n3 ⟨i, hi, not_le.1 h⟩

/-- The time which the geodesic spends in `{5.5 ≤ |x| ≤ 6.5}`. -/
theorem vol_shell {V : A.Field K ω} {p : C(Space d, ℝ) × Triple d} (hreg : RegW V ξ p) {τ₀ : ℝ} (hfar : ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x 1 → ENNReal.ofReal τ₀ ≤ V.winD ξ p (x, y))
    {B₁ B₂ : Set (Space d)} (hB₁ : B₁ ⊆ cbox 0 4.6 \ obox 0 4.4) (hB₂ : B₂ ⊆ cbox 0 7.6 \ obox 0 7.4) {P : ℝ → Space d} {l : ℝ} (hP : IsGeo (V.winD ξ p) ringU B₁ B₂ P l) :
    ENNReal.ofReal τ₀ ≤ volume {t | t ∈ Icc 0 l ∧ P t ∈ cbox 0 6.5 ∧ P t ∉ obox 0 5.5} := by
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := exists_out_arm (isCurve_continuousOn hreg.regD hP.curve) hP.curve.1 (z := 0) (r₁ := 5.5) (r₂ := 6.5) (by norm_num) (by norm_num)
    (fun i => ((hB₁ hP.start).1 i).trans (by norm_num)) fun h => (hB₂ hP.stop).2 fun i => (h i).trans (by norm_num)
  have h7 := hfar (P a) (fun i => (h5.1 i).trans (by norm_num)) (P b) (notMem_obox_of h6.2 h5.1 (by norm_num)).2
  have h8 : V.winD ξ p (P a, P b) ≤ (V.winD ξ p).len P a b := by
    have := eVariationOn.edist_le ((V.winD ξ p).pt ∘ P) (left_mem_Icc.2 h2.le) (right_mem_Icc.2 h2.le)
    exact this
  have h9 : Icc a b ⊆ {t | t ∈ Icc 0 l ∧ P t ∈ cbox 0 6.5 ∧ P t ∉ obox 0 5.5} := fun t ht => ⟨⟨h1.trans ht.1, ht.2.trans h3⟩, (h4 t ht).1, (h4 t ht).2⟩
  refine (h7.trans (h8.trans (hP.le a b h1 h2.le h3))).trans ?_
  rw [← Real.volume_Icc]
  exact measure_mono h9

end NonposCharge.Proofs.Cnt
