import NonposCharge.Proofs.S11ExtC

/-!
# Lemma 11.16 (`lem:discrete`), first part: the one-sided estimate

`Q` is a near-extremal `D`-path with `x = Q(t)`, `P : [0,e] → 𝖴` is an `E`-path parametrized by `E`-length, which starts near `x` and ends far from `x`. `half`: on the event `WinGood` there is a time `s` with
`E(x, P(s); 𝖴) ≤ C 2^{-θ₁ m} + s`. As in the text a scale `j ∈ [3m/2, 2m]` is chosen which is good for `Q` and balanced for `P`. The last visits of `P` in the cubes around `z_j(x)` replace the first exits.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt isClosed_cbox isOpen_obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Dsc

open Ext

variable {d : ℕ}

theorem visitSpan_nonneg (Q : ℝ → Space d) (l : ℝ) (z : Space d) (r : ℝ) : 0 ≤ visitSpan Q l z r := by
  rcases (visits Q l z r).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · change 0 ≤ sSup (visits Q l z r) - sInf (visits Q l z r)
    rw [h]; simp
  · have h1 : BddAbove (visits Q l z r) := ⟨l, fun u hu => hu.1.2⟩
    have h2 : BddBelow (visits Q l z r) := ⟨0, fun u hu => hu.1.1⟩
    exact sub_nonneg.2 ((csInf_le h2 hs).trans (le_csSup h1 hs))

theorem visitSpan_mono (Q : ℝ → Space d) (l : ℝ) {z z' : Space d} {r r' : ℝ} (h : cbox z' r' ⊆ cbox z r) :
    visitSpan Q l z' r' ≤ visitSpan Q l z r := by
  have hsub : visits Q l z' r' ⊆ visits Q l z r := fun s hs => ⟨hs.1, h hs.2⟩
  rcases (visits Q l z' r').eq_empty_or_nonempty with h0 | h0
  · refine le_trans (le_of_eq ?_) (visitSpan_nonneg Q l z r)
    change sSup (visits Q l z' r') - sInf (visits Q l z' r') = 0
    rw [h0]; simp
  · have h1 : BddAbove (visits Q l z r) := ⟨l, fun u hu => hu.1.2⟩
    have h2 : BddBelow (visits Q l z r) := ⟨0, fun u hu => hu.1.1⟩
    exact sub_le_sub (csSup_le_csSup h1 h0 hsub) (csInf_le_csInf h2 h0 hsub)

theorem time_le {E : ExtMetric (Space d)} {P : ℝ → Space d} {e : ℝ} (hP : IsLengthParam E P e) {U : Set (Space d)} (hU : MapsTo P (Icc 0 e) U)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ e) : intDist E U (P u) (P v) ≤ ENNReal.ofReal (v - u) :=
  intDist_le_time (fun _ _ => le_rfl) hP hU hu huv hv

/-- The two paths are joined at one scale. -/
theorem join_scale {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (hle : ∀ x y, E (x, y) ≤ D (x, y)) {c r : PosReal}
    {z : Space d} {H b ε : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε) (hA : ArmConsts H b ε (affMet c r z D) (affMet c r z E)) (hzU : cbox z (8 * r) ⊆ ringU)
    {Q : ℝ → Space d} {l : ℝ} (hQ : IsLengthParam D Q l) (hQU : MapsTo Q (Icc 0 l) ringU) (hl : Q l ∉ cbox z (8 * r)) {t α β : ℝ} (ht : t ∈ Icc 0 l)
    (htz : Q t ∈ cbox z (2 * r)) (hs : IsSpan Q l z (8 * r) α β) {P : ℝ → Space d} {e : ℝ} (hP : IsLengthParam E P e) (he : P e ∉ cbox z (8 * r))
    {α₁ β₁ α₂ β₂ : ℝ} (hs₁ : IsSpan P e z (8 * r) α₁ β₁) (hs₂ : IsSpan P e z (2 * r) α₂ β₂) :
    ∃ s ∈ Icc β₂ β₁, intDist E ringU (Q t) (P s) ≤ ENNReal.ofReal ((β - α) + (H * (c : ℝ)⁻¹ + ε * ((β - α) + (β₁ - β₂)))) := by
  have hc : (0 : ℝ) < c := c.2
  have hr : (0 : ℝ) < r := r.2
  have htv : t ∈ visits Q l z (8 * r) := ⟨ht, cbox_mono z (by linarith) htz⟩
  have hαt := hs.first.2 htv
  have htβ := hs.last.2 htv
  have hββ := (hs₁.nested hs₂ (cbox_mono z (by linarith))).2
  obtain ⟨a₁, b₁, g1, g2, g3, harm₁, hlen₁⟩ := arm_piece hD hQ c r z ht.1 htβ hs.last.1.1.2 ⟨t, left_mem_Icc.2 htβ, htz⟩
    ⟨β, right_mem_Icc.2 htβ, hs.last_notMem (continuousOn_of_isCurve hD hQ.1) hl⟩
  obtain ⟨a₂, b₂, g4, g5, g6, harm₂, hlen₂⟩ := arm_piece hE hP c r z hs₂.last.1.1.1 hββ hs₁.last.1.1.2 ⟨β₂, left_mem_Icc.2 hββ, hs₂.last.1.2⟩
    ⟨β₁, right_mem_Icc.2 hββ, hs₁.last_notMem (continuousOn_of_isCurve hE hP.1) he⟩
  obtain ⟨s, hs1, s', hs1', h1⟩ := hA.join _ _ (Or.inl rfl) (Or.inr rfl) _ _ _ _ _ _ harm₁ harm₂
  set T := β - α with hT
  set F := β₁ - β₂ with hF
  have hT0 : 0 ≤ T := by linarith
  have hF0 : 0 ≤ F := by linarith
  set X := H * (c : ℝ)⁻¹ + ε * (T + F) with hX
  have hX0 : 0 ≤ X := by positivity
  have h2 : ENNReal.ofReal c * intDist E ringU (Q s) (P s') ≤ ENNReal.ofReal (H + ε * (c * (T + F))) := by
    have e : affE r z '' shell d 2 8 ⊆ ringU := by
      rintro _ ⟨x, hx, rfl⟩
      exact hzU (affE_mem_cbox.2 hx.1)
    rw [affMet_intDist] at h1
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
    refine (mul_le_mul' le_rfl (internalEDist_anti (image_mono e) _ _)).trans (h1.trans ?_)
    rw [ENNReal.ofReal_add hH (by positivity), ENNReal.ofReal_mul hε]
    refine add_le_add le_rfl (mul_le_mul' le_rfl ((add_le_add hlen₁ hlen₂).trans ?_))
    rw [← ENNReal.ofReal_add (mul_nonneg hc.le (by linarith)) (mul_nonneg hc.le hF0)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h3 : intDist E ringU (Q s) (P s') ≤ ENNReal.ofReal X := by
    have e : H + ε * (c * (T + F)) = c * X := by rw [hX]; field_simp
    rw [e, ENNReal.ofReal_mul hc.le] at h2
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 h2
  refine ⟨s', ⟨g4.trans hs1'.1, hs1'.2.trans g5⟩, ?_⟩
  rw [ENNReal.ofReal_add hT0 hX0]
  refine (internalEDist_triangle _ _ (E.pt (Q s)) _).trans (add_le_add ?_ h3)
  refine (intDist_le_time hle hQ hQU ht.1 (g1.trans hs1.1) ((hs1.2.trans g2).trans hs.last.1.1.2)).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [hs1.2]

variable [NeZero d] {ξ : ℝ} {O : Type*}

/-- The one-sided estimate. -/
theorem half (hd : 3 ≤ d) (hξ : 0 < ξ) (K : NoiseKernel d) (A : ScaleData d O) (L : ℕ) {γ AQ b₂ : ℝ} (hγ : 1 ≤ γ) (hAQ : 1 ≤ AQ) (hb₂ : 0 < b₂) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ (ω : O) (V : A.Field K ω) (p : C(Space d, ℝ) × Triple d) (m : ℕ) (Ac θ₁ : ℝ), m₀ ≤ m → WinGood V ξ γ L m p →
      V.ExtremalPaths ξ γ AQ L Ac θ₁ b₂ m p → ∀ (Q : ℝ → Space d) (l : ℝ), IsLengthParam (V.winD ξ p) Q l → MapsTo Q (Icc 0 l) ringU → l ≤ AQ →
      ENNReal.ofReal (l - (2 : ℝ) ^ (-(6 * γ * m))) ≤ intDist (V.winE ξ p) ringU (Q 0) (Q l) →
      ∀ t ∈ Ioo 0 l, Q t ∈ cbox 0 7.6 → Q t ∉ obox 0 4.4 → Q 0 ∉ obox (Q t) ((2 : ℝ) ^ (4 - (m : ℝ))) →
      Q l ∉ obox (Q t) ((2 : ℝ) ^ (4 - (m : ℝ))) → ∀ (P : ℝ → Space d) (e : ℝ), IsLengthParam (V.winE ξ p) P e → MapsTo P (Icc 0 e) ringU → e ≤ AQ →
      P 0 ∈ cbox (Q t) ((2 : ℝ) ^ (-(5 * (m : ℝ)))) → P e ∉ obox (Q t) ((2 : ℝ) ^ (4 - (m : ℝ))) →
      ∃ s ∈ Icc 0 e, intDist (V.winE ξ p) ringU (Q t) (P s) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(θ₁ * m)) + s) := by
  have hγ0 : 0 < γ := by linarith
  set θ₀ := (2 : ℝ) ^ (-(1000 * γ)) with hθ₀
  have hθ0 : 0 < θ₀ := tpos _
  have hθ1 : θ₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  obtain ⟨H, b, hH, -, hAC⟩ := arm_consts hd hξ (charge K ξ) L (ε := θ₀ / 4) (by positivity)
  set a := Real.logb 2 AQ with ha
  have haA : (2 : ℝ) ^ a = AQ := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge ((9 * γ + 3 * a) / (4 * γ))
  refine ⟨H / b₂ + 2, max 25 m₁, by positivity, fun ω V p m Ac θ₁ hm hp hext Q l hQ hQU hlA hnear t ht hx1 hx2 h0 hl P e hP hPU heA hP0 hPe => ?_⟩
  have hm25 : 25 ≤ m := (le_max_left _ _).trans hm
  have hm25' : (25 : ℝ) ≤ m := by exact_mod_cast hm25
  have hM1 : 9 * γ + 3 * a ≤ 4 * γ * m := by
    have := hm₁.trans (Nat.cast_le.2 ((le_max_right _ _).trans hm))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hex := hext Q l hQ hQU hlA hnear t ht hx1 hx2 h0 hl
  dsimp only at hex
  obtain ⟨hcnt, hdec, -⟩ := hex
  have ht' : t ∈ Icc 0 l := Ioo_subset_Icc_self ht
  have hQc := continuousOn_of_isCurve hp.regular_D hQ.1
  have hPc := continuousOn_of_isCurve hp.regular_E hP.1
  have he0 : 0 ≤ e := hP.1.1
  set x := Q t with hx
  set F : ℕ → ℝ := fun j => if j ≤ 2 * m + 3 then visitSpan P e (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) else 0 with hF
  set F' : ℕ → ℝ := fun j => visitSpan P e (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) with hF'
  have hFe : ∀ j, j ≤ 2 * m + 3 → F j = visitSpan P e (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) := fun j hj => ite_eq_left hj
  have hF0 : ∀ j, 0 ≤ F j := fun j => by
    simp only [hF]; split_ifs
    exacts [visitSpan_nonneg _ _ _ _, le_rfl]
  -- the start of `P` is in the small cubes
  have hsmall : ∀ j : ℕ, j ≤ 2 * m + 3 → (2 : ℝ) ^ (-(5 * (m : ℝ))) ≤ (2 : ℝ) ^ (-(j : ℝ)) := fun j hj => by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    have : (j : ℝ) ≤ 2 * m + 3 := by exact_mod_cast hj
    linarith
  have hstart : ∀ j : ℕ, j ≤ 2 * m + 3 → P 0 ∈ cbox (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) := fun j hj i => by
    have e1 := abs_le.1 (hP0 i)
    have e2 := abs_le.1 (centerAt_near' j x i)
    have e3 := hsmall j hj
    have e4 := tpos (-(j : ℝ))
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have h0e : (0 : ℝ) ∈ Icc 0 e := left_mem_Icc.2 he0
  have hsp : ∀ j : ℕ, j ≤ 2 * m + 3 → ∃ α β, IsSpan P e (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) α β := fun j hj =>
    exists_span hPc h0e (cbox_mono _ (by linarith [tpos (-(j : ℝ))]) (hstart j hj))
  have hsp' : ∀ j : ℕ, j ≤ 2 * m + 3 → ∃ α β, IsSpan P e (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) α β := fun j hj => exists_span hPc h0e (hstart j hj)
  have hzero : ∀ (z : Space d) (r α β : ℝ), P 0 ∈ cbox z r → IsSpan P e z r α β → α = 0 := fun z r α β h h' =>
    le_antisymm (h'.first.2 ⟨h0e, h⟩) h'.first.1.1.1
  have hmono : ∀ j, m ≤ j → F (j + 1) ≤ F j := fun j _ => by
    by_cases h : j + 1 ≤ 2 * m + 3
    · rw [hFe _ h, hFe j (by omega)]
      exact visitSpan_mono P e (center_step j x)
    · exact (ite_eq_right h).trans_le (hF0 j)
  have hthree : ∀ j, m ≤ j → F (j + 3) ≤ F' j := fun j _ => by
    by_cases h : j + 3 ≤ 2 * m + 3
    · rw [hFe _ h]
      exact visitSpan_mono P e (center_step_three j x)
    · exact (ite_eq_right h).trans_le (visitSpan_nonneg _ _ _ _)
  have hlast : (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ F (2 * m + 3) := by
    obtain ⟨α, β, h⟩ := hsp (2 * m + 3) le_rfl
    rw [hFe _ le_rfl, h.span, hzero _ _ _ _ (cbox_mono _ (by linarith [tpos (-((2 * m + 3 : ℕ) : ℝ))]) (hstart _ le_rfl)) h, sub_zero]
    have hy12 : P 0 ∈ cbox (0 : Space d) 12 := cbox_mono 0 (by norm_num) (hPU h0e).1
    have hβ := h.last_notMem hPc (far_notMem (by omega) hPe)
    have hfar : P β ∉ obox (P 0) ((2 : ℝ) ^ (2 - ((2 * m + 3 : ℕ) : ℝ))) := fun hmem => hβ fun i => by
      have e0 : (2 : ℝ) ^ (2 - ((2 * m + 3 : ℕ) : ℝ)) = 4 * (2 : ℝ) ^ (-((2 * m + 3 : ℕ) : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]; norm_num
      have e1 := hmem i
      rw [e0] at e1
      have e1 := abs_lt.1 e1
      have e2 := abs_le.1 (hstart (2 * m + 3) le_rfl i)
      have e4 := tpos (-((2 * m + 3 : ℕ) : ℝ))
      rw [abs_lt]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    have h1 := (hp.low (2 * m + 3) (by omega) (P 0) hy12 (P β) hfar).2
    have h2 := ExtMetric.le_len (V.winE ξ p) P h.last.1.1.1
    rw [hP.2 0 β le_rfl h.last.1.1.1 h.last.1.1.2, sub_zero] at h2
    have h3 := h1.trans h2
    rw [ENNReal.ofReal_le_ofReal_iff h.last.1.1.1] at h3
    push_cast at h3
    exact h3
  have hlow : ∀ j, m ≤ j → j ≤ 2 * m + 3 → (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ F j := fun j h1 h2 => hlast.trans (anti_from hmono h1 h2)
  have hFm : F m ≤ (2 : ℝ) ^ a := by
    obtain ⟨α, β, h⟩ := hsp m (by omega)
    rw [hFe _ (by omega), h.span, haA]
    linarith [h.first.1.1.1, h.last.1.1.2]
  have hbal := balance hγ0 hmono hthree hlow hFm hM1
  -- a scale which is good for both paths
  obtain ⟨j, hj1, hj2, hgood, hF2⟩ : ∃ j : ℕ, 3 * m ≤ 2 * j ∧ j ≤ 2 * m ∧ (V.SubCertified ξ L p (centerAt j x) j ∧
      b₂ * (V.subUnit ξ p (centerAt j x) j : ℝ) ≤ visitSpan Q l (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) ∧
      visitSpan Q l (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) ≤ Ac * (V.subUnit ξ p (centerAt j x) j : ℝ)) ∧ θ₀ * F j ≤ F' j := by
    by_contra hcon
    push Not at hcon
    have hfin : ∀ R : ℕ → Prop, {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ R j}.Finite := fun R => (Set.finite_Icc m (2 * m)).subset fun j hj => ⟨hj.1, hj.2.1⟩
    have h1 : (Set.Icc (2 * m - m / 2) (2 * m)).ncard ≤ {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ (V.SubCertified ξ L p (centerAt j x) j ∧
        b₂ * (V.subUnit ξ p (centerAt j x) j : ℝ) ≤ visitSpan Q l (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) ∧
        visitSpan Q l (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) ≤ Ac * (V.subUnit ξ p (centerAt j x) j : ℝ))}.ncard +
        {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ F' j < θ₀ * F j}.ncard := by
      refine (Set.ncard_le_ncard ?_ ((hfin _).union (hfin _))).trans (Set.ncard_union_le _ _)
      rintro j ⟨h4, h5⟩
      by_cases h7 : V.SubCertified ξ L p (centerAt j x) j ∧
        b₂ * (V.subUnit ξ p (centerAt j x) j : ℝ) ≤ visitSpan Q l (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) ∧
        visitSpan Q l (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) ≤ Ac * (V.subUnit ξ p (centerAt j x) j : ℝ)
      · exact Or.inr ⟨by omega, h5, hcon j (by omega) h5 h7⟩
      · exact Or.inl ⟨by omega, h5, h7⟩
    have h2 : (Set.Icc (2 * m - m / 2) (2 * m)).ncard = m / 2 + 1 := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    have h3 : {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ F' j < θ₀ * F j}.ncard ≤ m / 100 := by
      refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
      have h4 : (({j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ F' j < θ₀ * F j}.ncard * 100 : ℕ) : ℝ) ≤ m := by push_cast; linarith
      exact_mod_cast h4
    have h5 := h1.trans (add_le_add hcnt h3)
    omega
  have hmj : m ≤ j := by omega
  obtain ⟨α, β, hs⟩ := exists_span hQc ht' (cbox_mono (centerAt j x) (by linarith [tpos (-(j : ℝ))] : 2 * (2 : ℝ) ^ (-(j : ℝ)) ≤ 8 * (2 : ℝ) ^ (-(j : ℝ)))
    (mem_center j x))
  obtain ⟨α₁, β₁, hs₁⟩ := hsp j (by omega)
  obtain ⟨α₂, β₂, hs₂⟩ := hsp' j (by omega)
  have hTd := hdec j hj1 hj2
  rw [hs.span] at hgood hTd
  have e1 : F j = β₁ := by
    rw [hFe _ (by omega), hs₁.span, hzero _ _ _ _ (cbox_mono _ (by linarith [tpos (-(j : ℝ))]) (hstart j (by omega))) hs₁, sub_zero]
  have e2 : F' j = β₂ := by
    change visitSpan _ _ _ _ = _
    rw [hs₂.span, hzero _ _ _ _ (hstart j (by omega)) hs₂, sub_zero]
  rw [e1, e2] at hF2
  obtain ⟨s, hs3, h1⟩ := join_scale hp.regular_D hp.regular_E hp.le (by linarith : (0 : ℝ) ≤ H) (by positivity : 0 ≤ θ₀ / 4)
    (subCertified_consts hp hAC hgood.1) (center_ringU (by omega) hx1 hx2) hQ hQU (far_notMem hmj hl) ht' (mem_center j x) hs hP
    (far_notMem hmj hPe) hs₁ hs₂
  have hβ₂ : 0 ≤ β₂ := hs₂.last.1.1.1
  refine ⟨s, ⟨hβ₂.trans hs3.1, hs3.2.trans hs₁.last.1.1.2⟩, h1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [Positive.coe_inv, inv_inv]
  set T := β - α with hT
  set u : ℝ := (V.subUnit ξ p (centerAt j x) j : ℝ) with hu
  set w := (2 : ℝ) ^ (-(θ₁ * m)) with hw
  have hT0 : 0 ≤ T := sub_nonneg.2 (hs.first.2 hs.last.1)
  have h2 : H * u ≤ H / b₂ * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb₂]
    have := mul_le_mul_of_nonneg_left hgood.2.1 (by linarith : (0 : ℝ) ≤ H)
    linarith
  have h3 : θ₀ / 4 * (T + (β₁ - β₂)) ≤ T + s := by
    have h4 : θ₀ * T ≤ 1 * T := mul_le_mul_of_nonneg_right hθ1 hT0
    have h5 : 0 ≤ θ₀ * β₂ := by positivity
    linarith [hs3.1]
  have h4 : (H / b₂ + 2) * T ≤ (H / b₂ + 2) * w := mul_le_mul_of_nonneg_left hTd (by positivity)
  linarith

end NonposCharge.Proofs.Dsc
