import PositiveQMetric.S18.AssemblyScenes
import PositiveQMetric.S17.Comparison

/-!
# SV-18.18: restoration along the selected path from per-window ledger costs

The restoration hypothesis `hrestore` of `S18SurvivorScene` (Lemma 13.30, paper
text lines 4455–4470; blueprint SV-18.18, "restoration against near-maximality")
bounds `E[K]` between the menu points by `C` times the discounted distance
`D_{f_Z}[K]` plus the restoration costs of the labels of `Z`. Along the selected
`D_{f_Z}`-minimizer `γ = sel Z` (its weighted length is `D_{f_Z}[K]`), every
label of `Z` has a window `[a_i, b_i]` where Proposition 13.19 restores the
original `E` cost (active labels: hybrid restoration `≤ 2 A_rest q S`; inactive
labels: `≤ 2 inactive · q S`); off the windows all profiles vanish (weight `1`)
and `E ≤ C D`.

* `replacement_ennreal`: the replacement ledger along a parameter interval for
  any `ℝ≥0∞`-valued triangle-inequality cost `δ` and additive length `μ`;
* `restoration_on_selected_path`: `E[K](γ t₀, γ t₁) ≤ C·D_w-len(γ) + Σ cost_i`;
* `hrestore_of_windows`: the literal `hrestore` field of a survivor scene, with
  `act Z` the number of active labels.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- The replacement ledger with an additive `ℝ≥0∞` length: gaps cost at most `c`
times their length, windows cost at most their own cost. -/
theorem replacement_ennreal {ι : Type*} [DecidableEq ι] (δ μ : ℝ → ℝ → ℝ≥0∞) (c : ℝ≥0∞)
    {t₀ t₁ : ℝ}
    (htri : ∀ x y z, t₀ ≤ x → x ≤ y → y ≤ z → z ≤ t₁ → δ x z ≤ δ x y + δ y z)
    (hadd : ∀ x y z, t₀ ≤ x → x ≤ y → y ≤ z → z ≤ t₁ → μ x y + μ y z = μ x z)
    (T : Finset ι) (a b : ι → ℝ) (cost : ι → ℝ≥0∞) (hab : ∀ i ∈ T, a i ≤ b i)
    (hsub : ∀ i ∈ T, t₀ ≤ a i ∧ b i ≤ t₁)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hgap : ∀ x y, t₀ ≤ x → x ≤ y → y ≤ t₁ →
      (∀ i ∈ T, Disjoint (Ioo x y) (Ioo (a i) (b i))) → δ x y ≤ c * μ x y)
    (hcost : ∀ i ∈ T, δ (a i) (b i) ≤ cost i) (ht : t₀ ≤ t₁) :
    δ t₀ t₁ ≤ c * μ t₀ t₁ + ∑ i ∈ T, cost i := by
  have key : ∀ t ⊆ T, ∀ x y, t₀ ≤ x → x ≤ y → y ≤ t₁ →
      (∀ i ∈ t, x ≤ a i ∧ b i ≤ y) → (∀ i ∈ T, i ∉ t → b i ≤ x ∨ y ≤ a i) →
      δ x y ≤ c * μ x y + ∑ i ∈ t, cost i := by
    intro t
    induction t using Finset.strongInduction with
    | H t ih =>
      intro htT x y hx hxy hyL hin hout
      rcases t.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.sum_empty, add_zero]
        refine hgap x y hx hxy hyL ?_
        intro i hi
        rcases hout i hi (Finset.notMem_empty i) with h | h
        · exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.1, hτ'.2]
        · exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.2, hτ'.1]
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image t a hne
      have hi₀T := htT hi₀
      obtain ⟨hxa, hby⟩ := hin i₀ hi₀
      have hab₀ := hab i₀ hi₀T
      have hafter : ∀ j ∈ t.erase i₀, b i₀ ≤ a j := by
        intro j hj
        have hjt := Finset.mem_of_mem_erase hj
        have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
        by_contra hlt
        push Not at hlt
        exact Set.disjoint_left.mp (hdisj i₀ hi₀T j (htT hjt) (Ne.symm hji))
          ⟨hmin j hjt, hlt.le⟩ ⟨le_rfl, hab j (htT hjt)⟩
      have hrest := ih (t.erase i₀) (Finset.erase_ssubset hi₀)
        ((Finset.erase_subset _ _).trans htT) (b i₀) y (by linarith) hby hyL
        (fun j hj => ⟨hafter j hj, (hin j (Finset.mem_of_mem_erase hj)).2⟩)
        (fun j hj hjn => by
          by_cases hji : j = i₀
          · left; rw [hji]
          · rcases hout j hj (fun hjt => hjn (Finset.mem_erase.mpr ⟨hji, hjt⟩)) with h | h
            · left; linarith
            · right; exact h)
      have hgap₀ : δ x (a i₀) ≤ c * μ x (a i₀) := by
        apply hgap x (a i₀) hx hxa (hab₀.trans (hby.trans hyL))
        intro j hj
        by_cases hjt : j ∈ t
        · exact Set.disjoint_left.mpr fun τ hτ hτ' => by
            have := hmin j hjt; linarith [hτ.2, hτ'.1]
        · rcases hout j hj hjt with h | h
          · exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.1, hτ'.2]
          · exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.2, hτ'.1, hby]
      have hcsplit : ∑ i ∈ t, cost i = cost i₀ + ∑ i ∈ t.erase i₀, cost i :=
        (Finset.add_sum_erase t cost hi₀).symm
      have hμ : μ x (a i₀) + μ (b i₀) y ≤ μ x y := by
        rw [← hadd x (a i₀) y hx hxa (hab₀.trans hby) hyL,
          ← hadd (a i₀) (b i₀) y (hx.trans hxa) hab₀ hby hyL]
        exact add_le_add le_rfl le_add_self
      calc δ x y ≤ δ x (a i₀) + δ (a i₀) y :=
            htri x (a i₀) y hx hxa (hab₀.trans hby) hyL
        _ ≤ δ x (a i₀) + (δ (a i₀) (b i₀) + δ (b i₀) y) :=
            add_le_add le_rfl (htri _ _ _ (hx.trans hxa) hab₀ hby hyL)
        _ ≤ c * μ x (a i₀) + (cost i₀ + (c * μ (b i₀) y + ∑ i ∈ t.erase i₀, cost i)) :=
            add_le_add hgap₀ (add_le_add (hcost i₀ hi₀T) hrest)
        _ = c * (μ x (a i₀) + μ (b i₀) y) + (cost i₀ + ∑ i ∈ t.erase i₀, cost i) := by ring
        _ ≤ c * μ x y + ∑ i ∈ t, cost i := by
            rw [hcsplit]; exact add_le_add (mul_le_mul' le_rfl hμ) le_rfl
  exact key T subset_rfl t₀ t₁ le_rfl ht le_rfl (fun i hi => hsub i hi)
    (fun i hi hni => absurd hi hni)

/-- **SV-18.18, restoration along the selected path.** Along a `D`-curve `γ` in
`K` on `[t₀,t₁]`, with `E ≤ C D`, weight `w = 1` at the times outside the open
windows, and window costs `E[K](γ a_i, γ b_i) ≤ cost_i`:
`E[K](γ t₀, γ t₁) ≤ C · D_w-len(γ) + Σ cost_i`. -/
theorem restoration_on_selected_path {X α : Type*} [DecidableEq α] (D E : ExtMetric X)
    (K : Set X) (w : X → ℝ) (γ : ℝ → X) {t₀ t₁ C : ℝ}
    (hγ : D.IsCurve γ t₀ t₁) (hγK : MapsTo γ (Icc t₀ t₁) K)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (T : Finset α) (a b : α → ℝ) (cost : α → ℝ≥0∞) (hab : ∀ i ∈ T, a i ≤ b i)
    (hsub : ∀ i ∈ T, t₀ ≤ a i ∧ b i ≤ t₁)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hw1 : ∀ τ ∈ Icc t₀ t₁, (∀ i ∈ T, τ ∉ Ioo (a i) (b i)) → w (γ τ) = 1)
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
    have hw : ∀ τ ∈ Icc x y, w (γ τ) = 1 := by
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
              rw [show D.val (D.pt (γ s)) = γ s from rfl, hw s hs])
          rw [ENNReal.ofReal_one, one_mul] at this
          exact this

open Classical in
/-- **The `hrestore` field of a survivor scene** for one output set `Z`, from the
selected minimizer `γ` of `D_{f_Z}[K](P 0, P L)` and Proposition 13.19's
restoration costs on the windows of the labels of `Z` along `γ` (active labels
`≤ 2 A_rest q S`, inactive ones `≤ 2 inactive · q S`), with
`act Z = #{active labels of Z}`. -/
theorem hrestore_of_windows {X α : Type*} [DecidableEq α] (D E : ExtMetric X) (K : Set X)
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
      discountWeight f ξ Z (γ τ) = 1)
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
  have hmain := restoration_on_selected_path D E K (discountWeight f ξ Z) γ hγ hγK hcomp Z a b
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

#print axioms PositiveQMetric.replacement_ennreal
#print axioms PositiveQMetric.restoration_on_selected_path
#print axioms PositiveQMetric.hrestore_of_windows
