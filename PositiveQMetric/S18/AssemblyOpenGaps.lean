import PositiveQMetric.S18.SurvivorAssembly

/-!
# SV-18.17/.18 with the weight bound only on nondegenerate gaps

`signed_insertion_drop` and `survivor_of_allowed_input` (first run; signatures
unchanged) ask for the discount weight `≤ 1` on every gap `[x,y]`, `x ≤ y`, that
no collector window meets in its interior — including the degenerate gaps
`x = y` inside a window, which forces the weight `≤ 1` at every path point. The
blueprint (SV-18.17) only says that **outside the collectors all signed profiles
vanish**; inside a collector a signed profile may be negative. A degenerate gap
costs nothing (`weylDistOn_self`), so the `_open` versions below ask for the weight
bound only when `x < y`, with the same conclusions and the same proofs otherwise.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.17, `signed_insertion_drop` with the weight bound on nondegenerate gaps
only. -/
theorem signed_insertion_drop_open {X α : Type*} [DecidableEq α] (D : ExtMetric X) (K : Set X)
    (w : X → ℝ) (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L) (hP : D.IsCurve P 0 L)
    (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    (I : Finset α) (V : α → Set ℝ) (hVc : ∀ i ∈ I, IsClosed (V i))
    (hVsub : ∀ i ∈ I, V i ⊆ Icc 0 L)
    (hVdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j))
    (hweight : ∀ x y, 0 ≤ x → x < y → y ≤ L → (∀ i ∈ I, ∀ τ ∈ V i, τ ∉ Ioo x y) →
      ∀ τ ∈ Icc x y, w (P τ) ≤ 1)
    (ins : α → ℝ) (hins0 : ∀ i ∈ I, 0 ≤ ins i)
    (hins : ∀ i ∈ I, ∀ τ ∈ V i, ∀ τ' ∈ V i, τ ≤ τ' →
      D.weightedDistOn w K (P τ, P τ') ≤ ENNReal.ofReal (ins i))
    (c d : α → ℝ) (hcd : ∀ i ∈ I, c i < d i) (hcross : ∀ i ∈ I, Icc (c i) (d i) ⊆ V i)
    (hcharge : ∀ i ∈ I, 2 * ins i ≤ d i - c i) :
    D.weightedDistOn w K (P 0, P L) ≤ ENNReal.ofReal (L - (∑ i ∈ I, (d i - c i)) / 2) := by
  refine chronological_replacement I (fun x y => D.weightedDistOn w K (P x, P y)) hL ?_ V hVc
    hVsub hVdisj ?_ ins hins0 hins c d hcd hcross hcharge
  · intro x y z _ _ _ _
    exact HigherDimLQGMetric.weylDistOn_triangle (D.pt (P x)) (D.pt (P y)) (D.pt (P z))
  · intro x y hx hxy hyL hgapxy
    rcases hxy.eq_or_lt with hxy' | hxy'
    · -- degenerate gap: the distance of a point to itself is zero
      subst hxy'
      have hmem : D.pt (P x) ∈ D.pt '' K := ⟨P x, hPK ⟨hx, hyL⟩, rfl⟩
      have h0 : D.weightedDistOn w K (P x, P x) = 0 :=
        HigherDimLQGMetric.weylDistOn_self hmem
      rw [h0]
      exact bot_le
    have hcurve : D.IsCurve P x y := ⟨hxy, hP.2.mono (Icc_subset_Icc hx hyL)⟩
    have hmaps : MapsTo P (Icc x y) K := hPK.mono_left (Icc_subset_Icc hx hyL)
    calc D.weightedDistOn w K (P x, P y) ≤ D.weightedLen w P x y :=
          D.weightedDistOn_le_weightedLen w K hcurve hmaps
      _ ≤ ENNReal.ofReal 1 * curveLength (D.pt ∘ P) x y :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
            (fun τ hτ => hweight x y hx hxy' hyL hgapxy τ hτ)
      _ = ENNReal.ofReal (y - x) := by
          rw [ENNReal.ofReal_one, one_mul,
            curveLength_of_hasUnitSpeedOn hunit ⟨hx, hxy.trans hyL⟩ ⟨hx.trans hxy, hyL⟩]


/-- SV-18.17/.18, `survivor_of_allowed_input` with the weight bound on
nondegenerate gaps only. -/
theorem survivor_of_allowed_input_open {X α : Type*} [DecidableEq α]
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
    (hrestore : ∀ Z ⊆ I,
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
  have hE := (hnear.trans (hrestore Z hZI)).trans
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


end PositiveQMetric

#print axioms PositiveQMetric.signed_insertion_drop_open
#print axioms PositiveQMetric.survivor_of_allowed_input_open
