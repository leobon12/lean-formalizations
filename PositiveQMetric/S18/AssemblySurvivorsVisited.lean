import PositiveQMetric.S18.AssemblySurvivorsAllowed

/-!
# Survivors with restoration only on visiting subsets

SV-18.17's pruning ends with a survivor `Z` whose selected path visits every positive support
`{f_i > 0}`, `i ∈ Z` ("all remaining positive supports are visited"); SV-18.18's restoration is applied
to that survivor only. `survivor_of_allowed_input_openV` and `survivor_structure_on_path_allowedV`
are the run-e/c4 statements with the restoration bound asked only for such visiting subsets
(`survivor_of_allowed_input_open`'s visit clause supplies it). This is the first step of the
survivor-side refinement recorded in the report: with visits guaranteed, the survivor windows can be
constructed as first and last visits, as on the ledger side.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- **Restoration only for survivors that visit every positive support** (SV-18.17's pruning
output).  SV-18.17/.18, `survivor_of_allowed_input` with the weight bound on
nondegenerate gaps only. -/
theorem survivor_of_allowed_input_openV {X α : Type*} [DecidableEq α]
    (D E : ExtMetric X) (K : Set X) (f : α → X → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L) (hP : D.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    (I : Finset α) (hk : 1 ≤ I.card)
    (V : α → Set ℝ) (hVc : ∀ i ∈ I, IsClosed (V i)) (hVsub : ∀ i ∈ I, V i ⊆ Icc 0 L)
    (hVdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j))
    (hweight : ∀ x y, 0 ≤ x → x < y → y ≤ L → (∀ i ∈ I, ∀ τ ∈ V i, τ ∉ Ioo x y) →
      ∀ τ ∈ Icc x y, discountWeight f ξ I (P τ) ≤ 1)
    (ins : α → ℝ) (hins0 : ∀ i ∈ I, 0 ≤ ins i)
    (hins : ∀ i ∈ I, ∀ τ ∈ V i, ∀ τ' ∈ V i, τ ≤ τ' →
      D.weightedDistOn (discountWeight f ξ I) K (P τ, P τ') ≤ ENNReal.ofReal (ins i))
    (c d : α → ℝ) (hcd : ∀ i ∈ I, c i < d i) (hcross : ∀ i ∈ I, Icc (c i) (d i) ⊆ V i)
    (hcharge : ∀ i ∈ I, 2 * ins i ≤ d i - c i)
    {a q S : ℝ} (hq : 0 < q) (hS : 0 < S) (hchargeLB : ∀ i ∈ I, a * q * S ≤ d i - c i)
    (sel : Finset α → (ℝ → X) × ℝ × ℝ)
    (hsel : ∀ Z ⊆ I, D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
      MapsTo (sel Z).1 (Icc (sel Z).2.1 (sel Z).2.2) K ∧
      (sel Z).1 (sel Z).2.1 = P 0 ∧ (sel Z).1 (sel Z).2.2 = P L ∧
      D.weightedLen (discountWeight f ξ Z) (sel Z).1 (sel Z).2.1 (sel Z).2.2 =
        D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (act : Finset α → ℕ) (hact : ∀ Z, act Z ≤ Z.card)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z ⊆ I, (∀ i ∈ Z, ∃ t ∈ Icc (sel Z).2.1 (sel Z).2.2, 0 < f i ((sel Z).1 t)) →
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * act Z * q * S +
            2 * inactive * ((Z.card : ℝ) - act Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩)) :
    ∃ Z ⊆ I,
      min (1 / 2) (C * (a / 2) / (8 * H)) * I.card ≤ Z.card ∧
      min (1 / 2) (C * (a / 2) / (8 * H)) * Z.card ≤ act Z ∧
      D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) ≤
        ENNReal.ofReal (L - (a / 2) * I.card * q * S) ∧
      ∀ i ∈ Z, ∃ t ∈ Icc (sel Z).2.1 (sel Z).2.2, 0 < f i ((sel Z).1 t) := by
  -- the charges fit into [0, L]
  have hsumL : ∑ i ∈ I, (d i - c i) ≤ L - 0 :=
    sum_length_disjoint_Icc_le I c d (fun i hi => (hcd i hi).le)
      (fun i hi => ⟨(hVsub i hi (hcross i hi ⟨le_rfl, (hcd i hi).le⟩)).1,
        (hVsub i hi (hcross i hi ⟨(hcd i hi).le, le_rfl⟩)).2⟩)
      (fun i hi j hj hij => (hVdisj i hi j hj hij).mono (hcross i hi) (hcross j hj)) hL
  have hsumLB : (I.card : ℝ) * (a * q * S) ≤ ∑ i ∈ I, (d i - c i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hchargeLB
  -- step 1: chronological replacement
  have hdrop := signed_insertion_drop_open D K (discountWeight f ξ I) P hL hP hPK hunit I V hVc
    hVsub hVdisj hweight ins hins0 hins c d hcd hcross hcharge
  -- step 2: pruning
  obtain ⟨Z, hZI, hZcost, hZvisit⟩ := exists_positive_support_survivor D K f hξ (P 0, P L) I
    sel hsel
  set x : ℝ := L - (∑ i ∈ I, (d i - c i)) / 2 with hx
  have hx0 : 0 ≤ x := by linarith
  have hDZ : D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) ≤ ENNReal.ofReal x :=
    hZcost.trans hdrop
  -- step 3: restoration against near-maximality
  set RZ : ℝ := 2 * Arest * act Z * q * S + 2 * inactive * ((Z.card : ℝ) - act Z) * q * S
    with hRZ
  have hactZ : (act Z : ℝ) ≤ Z.card := by exact_mod_cast hact Z
  have hRZ0 : 0 ≤ RZ := by
    have h1 : 0 ≤ 2 * Arest * act Z * q * S := by positivity
    have h2 : 0 ≤ 2 * inactive * ((Z.card : ℝ) - act Z) * q * S := by
      have : 0 ≤ (Z.card : ℝ) - act Z := by linarith
      positivity
    linarith
  have hE := (hnear.trans (hrestore Z hZI hZvisit)).trans
    (add_le_add (mul_le_mul' le_rfl hDZ) le_rfl)
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_add (by positivity) hRZ0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hE
  -- step 4: the ledger divided by qS
  have hqS : 0 < q * S := mul_pos hq hS
  have hledger : C * (a / 2) * (I.card : ℝ) - δ / q ≤
      2 * Arest * act Z + 2 * inactive * ((Z.card : ℝ) - act Z) := by
    have h1 : C * (a / 2) * (I.card : ℝ) * (q * S) - δ * S ≤ RZ := by nlinarith
    have h2 : (C * (a / 2) * (I.card : ℝ) - δ / q) * (q * S) =
        C * (a / 2) * (I.card : ℝ) * (q * S) - δ * S := by field_simp
    have h3 : RZ = (2 * Arest * act Z + 2 * inactive * ((Z.card : ℝ) - act Z)) * (q * S) := by
      rw [hRZ]; ring
    rw [← h2, h3] at h1
    exact le_of_mul_le_mul_right h1 hqS
  have hfrac := survivor_active_fractions (C := C) (g := a / 2) (H := H) (Arest := Arest)
    (inactive := inactive) (δ := δ) (q := q) (k := I.card) (m := Z.card) (active := act Z)
    hC (by positivity) hH hrest hinactH hinactive hk (Finset.card_le_card hZI) (hact Z)
    herror hledger
  obtain ⟨-, hκk, hκm⟩ := hfrac
  refine ⟨Z, hZI, hκk, hκm, hDZ.trans (ENNReal.ofReal_le_ofReal ?_), hZvisit⟩
  nlinarith

/-- **Restoration only for allowed subsets that visit every positive support.** SV-18.15–.18
on the menu path as `survivor_structure_on_path_allowed`. -/
theorem survivor_structure_on_path_allowedV {X α : Type*} [DecidableEq α]
    (D E : ExtMetric X) (K : Set X) (f : α → X → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L) (hP : D.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    -- SV-18.15 output and SV-18.16 separation
    (S0 : Finset α) {k : ℕ} (hk : 1 ≤ k) (Xf : ℕ) (Fpair : α → Finset α)
    (hF : ∀ i ∈ S0, (Fpair i).card ≤ Xf)
    (hNk : 2 * k ≤ S0.card) (hN : 2 * Xf * (k * (k - 1)) + 1 ≤ S0.card)
    -- per label: window, region, profile sign, separation
    (V : α → Set ℝ) (hVc : ∀ i ∈ S0, IsClosed (V i)) (hVsub : ∀ i ∈ S0, V i ⊆ Icc 0 L)
    (hVdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (V i) (V j))
    (hvanish : ∀ i ∈ S0, ∀ τ ∈ Icc 0 L, τ ∉ interior (V i) → f i (P τ) = 0)
    (W : α → Set X) (hWK : ∀ i ∈ S0, W i ⊆ K)
    (hsep : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → ∀ z ∈ W i, f j z = 0)
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- Proposition 13.19, insertion clause (S16's conclusion shape) at the window visits
    (hroute : ∀ i ∈ S0, ∀ g : X → ℝ, (∀ z ∈ W i, g z = 0) → ∀ τ ∈ V i, ∀ τ' ∈ V i,
      ∃ Q : Path (D.pt (P τ)) (D.pt (P τ')), (∀ t, D.val (Q t) ∈ W i) ∧
        D.weightedLen (fun z => Real.exp (-ξ * (f i z + g z))) (D.val ∘ Q.extend) 0 1 <
          ENNReal.ofReal (aI i / 2))
    -- charges
    (c d : α → ℝ) (hcd : ∀ i ∈ S0, c i < d i) (hcross : ∀ i ∈ S0, Icc (c i) (d i) ⊆ V i)
    (hcharge : ∀ i ∈ S0, aI i ≤ d i - c i)
    {a q S : ℝ} (hq : 0 < q) (hS : 0 < S) (hchargeLB : ∀ i ∈ S0, a * q * S ≤ d i - c i)
    -- selector, restoration (Prop. 13.19's ledgers along the selected paths), near-maximality
    (sel : Finset α → (ℝ → X) × ℝ × ℝ)
    (hsel : ∀ Z, S18AllowedSubset S0 Fpair Z → D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
      MapsTo (sel Z).1 (Icc (sel Z).2.1 (sel Z).2.2) K ∧
      (sel Z).1 (sel Z).2.1 = P 0 ∧ (sel Z).1 (sel Z).2.2 = P L ∧
      D.weightedLen (discountWeight f ξ Z) (sel Z).1 (sel Z).2.1 (sel Z).2.2 =
        D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (act : Finset α → ℕ) (hact : ∀ Z, act Z ≤ Z.card)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 Fpair Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (sel Z).2.1 (sel Z).2.2, 0 < f i ((sel Z).1 t)) →
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * act Z * q * S +
            2 * inactive * ((Z.card : ℝ) - act Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    {r : ℕ} (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k) :
    0 < S0.card ∧ ∃ (I : Finset (Finset α)) (out : Finset α → Finset α),
      I ⊆ S0.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧ (∀ t ∈ I, r ≤ (out t).card) ∧
      (∀ t ∈ I, S18AllowedSubset S0 Fpair (out t) ∧
        S18SurvivorCert D K f ξ P L sel act C a H q S k (out t)) ∧
      ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * (S0.card : ℝ) ^ k ≤ I.card := by
  classical
  -- one survivor for every allowed input
  have hsurv : ∀ t ∈ allowedInputs S0 k Fpair, ∃ Z ⊆ t,
      S18SurvivorCert D K f ξ P L sel act C a H q S k Z := by
    intro t ht
    obtain ⟨htk, hallow⟩ := Finset.mem_filter.mp ht
    obtain ⟨htS, htcard⟩ := Finset.mem_powersetCard.mp htk
    have hIk : 1 ≤ t.card := htcard ▸ hk
    have hallowZ : ∀ Z ⊆ t, S18AllowedSubset S0 Fpair Z := fun Z hZ =>
      ⟨hZ.trans htS, fun i hi j hj hij => hallow i (hZ hi) j (hZ hj) hij⟩
    have hins := insertion_bound_of_s16 D (discountWeight f ξ t) K P t V W
      (fun i hi => hWK i (htS hi)) aI (by
        intro i hi τ hτ τ' hτ'
        have hg : ∀ z ∈ W i, (∑ j ∈ t.erase i, f j z) = 0 := by
          intro z hz
          refine Finset.sum_eq_zero fun j hj => ?_
          obtain ⟨hji, hjt⟩ := Finset.mem_erase.mp hj
          exact hsep i (htS hi) j (htS hjt) (Ne.symm hji) (hallow i hi j hjt (Ne.symm hji)) z hz
        obtain ⟨Q, hQW, hQlen⟩ := hroute i (htS hi) (fun z => ∑ j ∈ t.erase i, f j z) hg τ hτ τ' hτ'
        refine ⟨Q, hQW, ?_⟩
        rw [discountWeight_eq_erase f ξ hi]
        exact hQlen)
    obtain ⟨Z, hZt, hZcard, hZact, hZdist, hZvis⟩ := survivor_of_allowed_input_openV D E K f hξ
      P hL hP hPK hunit t hIk V (fun i hi => hVc i (htS hi)) (fun i hi => hVsub i (htS hi))
      (fun i hi j hj hij => hVdisj i (htS hi) j (htS hj) hij (hallow i hi j hj hij))
      (fun x y hx hxy hyL hgap τ hτ => discountWeight_le_one f hξ t (P τ) (fun i hi => by
        have hnot : τ ∉ interior (V i) := by
          intro hint
          have hcl : τ ∈ closure (Ioo x y) := by rw [closure_Ioo hxy.ne]; exact hτ
          obtain ⟨τ', hτ'int, hτ'xy⟩ :=
            mem_closure_iff_nhds.mp hcl _ (isOpen_interior.mem_nhds hint)
          exact hgap i hi τ' (interior_subset hτ'int) hτ'xy
        rw [hvanish i (htS hi) τ ⟨hx.trans hτ.1, hτ.2.trans hyL⟩ hnot]))
      (fun i => aI i / 2) (fun i hi => by have := haI i (htS hi); positivity) hins c d
      (fun i hi => hcd i (htS hi)) (fun i hi => hcross i (htS hi))
      (fun i hi => by have := hcharge i (htS hi); linarith) hq hS
      (fun i hi => hchargeLB i (htS hi)) sel (fun Z hZ => hsel Z (hallowZ Z hZ)) act hact hC ha
      hH hArest0 hrest hinact0 hinactH hinactive herror
      (fun Z hZ hv => hrestore Z (hallowZ Z hZ) hv) hnear
    refine ⟨Z, hZt, ?_, hZact, ?_, hZvis⟩
    · rw [← htcard]; exact hZcard
    · rw [← htcard]; exact hZdist
  choose! out hout hcert using hsurv
  have hallowOut : ∀ t ∈ allowedInputs S0 k Fpair, S18AllowedSubset S0 Fpair (out t) := by
    intro t ht
    obtain ⟨htk, hallow⟩ := Finset.mem_filter.mp ht
    obtain ⟨htS, -⟩ := Finset.mem_powersetCard.mp htk
    exact ⟨(hout t ht).trans htS,
      fun i hi j hj hij => hallow i (hout t ht hi) j (hout t ht hj) hij⟩
  obtain ⟨hpos, I, hI, hIout, hIr, hIgood, hIcard⟩ := survivor_structure_of_allowed S0 k r Xf
    Fpair hF hNk hN (fun _ Z => S18AllowedSubset S0 Fpair Z ∧
      S18SurvivorCert D K f ξ P L sel act C a H q S k Z) out
    (fun t ht => ⟨hout t ht, by
      have h1 := (hcert t ht).1
      have h2 : (r : ℝ) ≤ (out t).card := hr.trans h1
      exact_mod_cast h2, hallowOut t ht, hcert t ht⟩)
  exact ⟨hpos, I, out, hI, hIout, hIr, hIgood, hIcard⟩

end PositiveQMetric

#print axioms PositiveQMetric.survivor_of_allowed_input_openV
#print axioms PositiveQMetric.survivor_structure_on_path_allowedV
