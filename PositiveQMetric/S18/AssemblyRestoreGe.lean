import PositiveQMetric.S18.AssemblyRestore

/-!
# SV-18.18 restoration with weight `≥ 1` off the windows

S17's strict restorations (`StrictRestoration`, Lemma 13.25/13.26) cover all
*positive* visits of the profile by the deleted intervals: off them the profile
is `≤ 0`, so the discount weight `exp(-ξ f)` is `≥ 1` (not `= 1`). The comparison
`E ≤ C D ≤ C D_w` on the gaps needs only `w ≥ 1`. These are
`restoration_on_selected_path` / `hrestore_of_windows` (AssemblyRestore) with that
weaker gap hypothesis; the proofs are unchanged otherwise.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-18.18, restoration along the selected path**, weight `≥ 1` off the windows
(signed profiles `≤ 0` there, as in S17's restoration coverage). Along a `D`-curve `γ` in
`K` on `[t₀,t₁]`, with `E ≤ C D`, weight `w = 1` at the times outside the open
windows, and window costs `E[K](γ a_i, γ b_i) ≤ cost_i`:
`E[K](γ t₀, γ t₁) ≤ C · D_w-len(γ) + Σ cost_i`. -/
theorem restoration_on_selected_path_ge {X α : Type*} [DecidableEq α] (D E : ExtMetric X)
    (K : Set X) (w : X → ℝ) (γ : ℝ → X) {t₀ t₁ C : ℝ}
    (hγ : D.IsCurve γ t₀ t₁) (hγK : MapsTo γ (Icc t₀ t₁) K)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (T : Finset α) (a b : α → ℝ) (cost : α → ℝ≥0∞) (hab : ∀ i ∈ T, a i ≤ b i)
    (hsub : ∀ i ∈ T, t₀ ≤ a i ∧ b i ≤ t₁)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hw1 : ∀ τ ∈ Icc t₀ t₁, (∀ i ∈ T, τ ∉ Ioo (a i) (b i)) → 1 ≤ w (γ τ))
    (hcost : ∀ i ∈ T, E.weightedDistOn (fun _ => 1) K (γ (a i), γ (b i)) ≤ cost i) :
    E.weightedDistOn (fun _ => 1) K (γ t₀, γ t₁) ≤
      ENNReal.ofReal C * D.weightedLen w γ t₀ t₁ + ∑ i ∈ T, cost i := by
  have hEcurve : ∀ x y, t₀ ≤ x → x ≤ y → y ≤ t₁ → E.IsCurve γ x y := by
    intro x y hx hxy hyL
    refine ⟨hxy, ?_⟩
    have hDc : ContinuousOn (D.pt ∘ γ) (Icc x y) := hγ.2.mono (Icc_subset_Icc hx hyL)
    have hlip := ExtMetric.lipschitz_identity_of_dist_le (k := Real.toNNReal C) hcomp
    exact hlip.continuous.comp_continuousOn hDc
  refine replacement_ennreal (fun x y => E.weightedDistOn (fun _ => 1) K (γ x, γ y))
    (fun x y => D.weightedLen w γ x y) (ENNReal.ofReal C) ?_ ?_ T a b cost hab hsub hdisj ?_
    hcost hγ.1
  · intro x y z _ _ _ _
    exact HigherDimLQGMetric.weylDistOn_triangle (E.pt (γ x)) (E.pt (γ y)) (E.pt (γ z))
  · intro x y z _ hxy hyz _
    exact D.weightedLen_add w γ hxy hyz
  · intro x y hx hxy hyL hgapxy
    rcases hxy.eq_or_lt with hxy' | hxy'
    · -- degenerate gap: a point has distance zero to itself
      subst hxy'
      have hmem : E.pt (γ x) ∈ E.pt '' K := ⟨γ x, hγK ⟨hx, hyL⟩, rfl⟩
      have h0 : E.weightedDistOn (fun _ => 1) K (γ x, γ x) = 0 :=
        HigherDimLQGMetric.weylDistOn_self hmem
      show E.weightedDistOn (fun _ => 1) K (γ x, γ x) ≤ _
      rw [h0]
      exact bot_le
    have hmaps : MapsTo γ (Icc x y) K := hγK.mono_left (Icc_subset_Icc hx hyL)
    have hw : ∀ τ ∈ Icc x y, 1 ≤ w (γ τ) := by
      intro τ hτ
      refine hw1 τ ⟨hx.trans hτ.1, hτ.2.trans hyL⟩ fun i hi hτi => ?_
      -- an interior window time near `τ` would meet the gap `(x,y)`
      have hcl : τ ∈ closure (Ioo x y) := by rw [closure_Ioo hxy'.ne]; exact hτ
      obtain ⟨τ', hτ'i, hτ'xy⟩ := mem_closure_iff_nhds.mp hcl _ (isOpen_Ioo.mem_nhds hτi)
      exact Set.disjoint_left.mp (hgapxy i hi) hτ'xy hτ'i
    calc E.weightedDistOn (fun _ => 1) K (γ x, γ y) ≤ E.weightedLen (fun _ => 1) γ x y :=
          E.weightedDistOn_le_weightedLen _ K (hEcurve x y hx hxy hyL) hmaps
      _ ≤ ENNReal.ofReal 1 * curveLength (E.pt ∘ γ) x y :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength (fun _ _ => le_rfl)
      _ = E.len γ x y := by rw [ENNReal.ofReal_one, one_mul]; rfl
      _ ≤ ENNReal.ofReal C * D.len γ x y := ExtMetric.len_le_mul_of_dist_le hcomp γ x y
      _ ≤ ENNReal.ofReal C * D.weightedLen w γ x y := by
          refine mul_le_mul' le_rfl ?_
          have := HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength (m := 1)
            (w := w ∘ D.val) (P := D.pt ∘ γ) hxy (fun s hs => by
              show (1 : ℝ) ≤ w (D.val (D.pt (γ s)))
              exact hw s hs)
          rw [ENNReal.ofReal_one, one_mul] at this
          exact this

open Classical in
/-- **The `hrestore` field of a survivor scene** for one output set `Z`, from the
selected minimizer `γ` of `D_{f_Z}[K](P 0, P L)` and Proposition 13.19's
restoration costs on the windows of the labels of `Z` along `γ` (active labels
`≤ 2 A_rest q S`, inactive ones `≤ 2 inactive · q S`), with
`act Z = #{active labels of Z}`. -/
theorem hrestore_of_windows_ge {X α : Type*} [DecidableEq α] (D E : ExtMetric X) (K : Set X)
    (f : α → X → ℝ) (ξ : ℝ) (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L) (hPK : MapsTo P (Icc 0 L) K)
    (Z : Finset α) (γ : ℝ → X) {t₀ t₁ C Arest inactive q S : ℝ}
    (hArest : 0 ≤ Arest) (hinact : 0 ≤ inactive) (hq : 0 ≤ q) (hS : 0 ≤ S)
    (hγ : D.IsCurve γ t₀ t₁) (hγK : MapsTo γ (Icc t₀ t₁) K) (hγ0 : γ t₀ = P 0)
    (hγ1 : γ t₁ = P L)
    (hγlen : D.weightedLen (discountWeight f ξ Z) γ t₀ t₁ =
      D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (a b : α → ℝ) (hab : ∀ i ∈ Z, a i ≤ b i) (hsub : ∀ i ∈ Z, t₀ ≤ a i ∧ b i ≤ t₁)
    (hdisj : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hw1 : ∀ τ ∈ Icc t₀ t₁, (∀ i ∈ Z, τ ∉ Ioo (a i) (b i)) →
      1 ≤ discountWeight f ξ Z (γ τ))
    (active : α → Prop)
    (hcostA : ∀ i ∈ Z, active i → E.weightedDistOn (fun _ => 1) K (γ (a i), γ (b i)) ≤
      ENNReal.ofReal (2 * Arest * q * S))
    (hcostI : ∀ i ∈ Z, ¬ active i → E.weightedDistOn (fun _ => 1) K (γ (a i), γ (b i)) ≤
      ENNReal.ofReal (2 * inactive * q * S)) :
    E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
      ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
        ENNReal.ofReal (2 * Arest * (Z.filter active).card * q * S +
          2 * inactive * ((Z.card : ℝ) - (Z.filter active).card) * q * S) := by
  set c : α → ℝ := fun i => if active i then 2 * Arest * q * S else 2 * inactive * q * S
    with hc
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i; simp only [hc]; split_ifs <;> positivity
  have hmain := restoration_on_selected_path_ge D E K (discountWeight f ξ Z) γ hγ hγK hcomp Z a b
    (fun i => ENNReal.ofReal (c i)) hab hsub hdisj hw1 (fun i hi => by
      by_cases ha : active i
      · simpa [hc, ha] using hcostA i hi ha
      · simpa [hc, ha] using hcostI i hi ha)
  rw [hγ0, hγ1, hγlen, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc0 i)] at hmain
  have hint : E.weightedDistOn (fun _ => 1) K (P 0, P L) =
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) := by
    rw [show E.weightedDistOn (fun _ => (1 : ℝ)) K (P 0, P L) =
        E.weightedDistOn (fun _ => (1 : ℝ)) K
          ((⟨P 0, hPK (left_mem_Icc.mpr hL)⟩ : K), (⟨P L, hPK (right_mem_Icc.mpr hL)⟩ : K)) from rfl,
      E.weightedDistOn_const K one_pos, ENNReal.ofReal_one, one_mul]
  have hsum : ∑ i ∈ Z, c i = 2 * Arest * (Z.filter active).card * q * S +
      2 * inactive * ((Z.card : ℝ) - (Z.filter active).card) * q * S := by
    simp only [hc]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard := Finset.card_filter_add_card_filter_not (s := Z) active
    have hcardR : ((Z.filter fun i => ¬ active i).card : ℝ) =
        (Z.card : ℝ) - (Z.filter active).card := by
      rw [← hcard]; push_cast; ring
    rw [hcardR]; ring
  rw [hint, hsum] at hmain
  exact hmain


end PositiveQMetric

#print axioms PositiveQMetric.restoration_on_selected_path_ge
#print axioms PositiveQMetric.hrestore_of_windows_ge
