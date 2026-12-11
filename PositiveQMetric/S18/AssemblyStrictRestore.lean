import PositiveQMetric.S18.AssemblyRestoreGe
import PositiveQMetric.S17.B_21
import PositiveQMetric.S18.CappedToBuffered

/-!
# SV-18.18 restoration from S17's strict restorations (Lemma 13.25/13.26)

The working event of a label (S17's `localWorkingEvent`, Lemma 13.26) contains, for
every locally admissible code `Q` through the label's data buffer, a **strict
restoration** `StrictRestoration E f buffers r Q`: finitely many ordered original
intervals `(s_k, t_k) ⊆ (0,1)` covering all positive visits of the profile
(`f(Q u) ≤ 0` off them), with safe endpoints and total actual intrinsic endpoint cost
`Σ_k E[buffer](Q s_k, Q t_k) < r`.

`hrestore_of_strictRestorations` applies these along the selected
`D_{f_Z}`-minimizer `γ` of SV-18.18: label `i ∈ Z` is visited during
`(u_i, v_i)` (pairwise disjoint), its code is `γ` reparametrized on `[u_i, v_i]`,
and its profile is `≤ 0` along `γ` outside the visit. All deleted intervals of all
labels become windows on `γ`; off them every profile is `≤ 0`, so the discount
weight is `≥ 1`, and `E ≤ C D` gives
`E[K](P 0, P L) ≤ C·D_{f_Z}[K](P 0, P L) + Σ_{i∈Z} r_i` — the `hrestore` field of a
survivor scene once `r_i` is the active (`2A_rest qS`) or inactive
(`2·inactive·qS`) budget.

* `replacement_ennreal_open`, `restoration_on_selected_path_open`: the replacement
  ledger with windows of positive length whose **open** interiors are disjoint
  (S17's deleted intervals may touch, `t_k ≤ s_{k+1}`).
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- The replacement ledger with windows of positive length and pairwise disjoint
open interiors. -/
theorem replacement_ennreal_open {ι : Type*} [DecidableEq ι] (δ μ : ℝ → ℝ → ℝ≥0∞)
    (c : ℝ≥0∞) {t₀ t₁ : ℝ}
    (htri : ∀ x y z, t₀ ≤ x → x ≤ y → y ≤ z → z ≤ t₁ → δ x z ≤ δ x y + δ y z)
    (hadd : ∀ x y z, t₀ ≤ x → x ≤ y → y ≤ z → z ≤ t₁ → μ x y + μ y z = μ x z)
    (T : Finset ι) (a b : ι → ℝ) (cost : ι → ℝ≥0∞) (hab : ∀ i ∈ T, a i < b i)
    (hsub : ∀ i ∈ T, t₀ ≤ a i ∧ b i ≤ t₁)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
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
      have hab₀ := (hab i₀ hi₀T).le
      have hafter : ∀ j ∈ t.erase i₀, b i₀ ≤ a j := by
        intro j hj
        have hjt := Finset.mem_of_mem_erase hj
        have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
        by_contra hlt
        push Not at hlt
        have hj0 := hmin j hjt
        have hjb := hab j (htT hjt)
        set m := min (b i₀) (b j) with hm
        have hm1 : a j < m := lt_min hlt hjb
        have hτ1 : a i₀ < (a j + m) / 2 := by linarith
        have hτ2 : (a j + m) / 2 < b i₀ := by linarith [min_le_left (b i₀) (b j)]
        have hτ3 : a j < (a j + m) / 2 := by linarith
        have hτ4 : (a j + m) / 2 < b j := by linarith [min_le_right (b i₀) (b j)]
        exact Set.disjoint_left.mp (hdisj i₀ hi₀T j (htT hjt) (Ne.symm hji))
          ⟨hτ1, hτ2⟩ ⟨hτ3, hτ4⟩
      have hrest := ih (t.erase i₀) (Finset.erase_ssubset hi₀)
        ((Finset.erase_subset _ _).trans htT) (b i₀) y (by linarith) hby hyL
        (fun j hj => ⟨hafter j hj, (hin j (Finset.mem_of_mem_erase hj)).2⟩)
        (fun j hj hjn => by
          by_cases hji : j = i₀
          · left; rw [hji]
          · rcases hout j hj (fun hjt => hjn (Finset.mem_erase.mpr ⟨hji, hjt⟩)) with h | h
            · left; linarith [(hab j hj).le]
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
  exact key T subset_rfl t₀ t₁ le_rfl ht le_rfl (fun i hi => ⟨(hsub i hi).1, (hsub i hi).2⟩)
    (fun i hi hni => absurd hi hni)

/-- **SV-18.18 along the selected path, open windows**: as
`restoration_on_selected_path_ge` with windows of positive length and disjoint open
interiors. -/
theorem restoration_on_selected_path_open {X α : Type*} [DecidableEq α] (D E : ExtMetric X)
    (K : Set X) (w : X → ℝ) (γ : ℝ → X) {t₀ t₁ C : ℝ}
    (hγ : D.IsCurve γ t₀ t₁) (hγK : MapsTo γ (Icc t₀ t₁) K)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (T : Finset α) (a b : α → ℝ) (cost : α → ℝ≥0∞) (hab : ∀ i ∈ T, a i < b i)
    (hsub : ∀ i ∈ T, t₀ ≤ a i ∧ b i ≤ t₁)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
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
  refine replacement_ennreal_open (fun x y => E.weightedDistOn (fun _ => 1) K (γ x, γ y))
    (fun x y => D.weightedLen w γ x y) (ENNReal.ofReal C) ?_ ?_ T a b cost hab hsub hdisj ?_
    hcost hγ.1
  · intro x y z _ _ _ _
    exact HigherDimLQGMetric.weylDistOn_triangle (E.pt (γ x)) (E.pt (γ y)) (E.pt (γ z))
  · intro x y z _ hxy hyz _
    exact D.weightedLen_add w γ hxy hyz
  · intro x y hx hxy hyL hgapxy
    rcases hxy.eq_or_lt with hxy' | hxy'
    · subst hxy'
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
            (w := w ∘ D.val) (P := D.pt ∘ γ) hxy (fun s hs => hw s hs)
          rw [ENNReal.ofReal_one, one_mul] at this
          exact this

/-- `E.weightedDistOn 1` between points of `K` is bounded by the actual intrinsic
cost in any buffer contained in `K` (S17's `restorationEndpointCost`). -/
theorem weightedDistOn_one_le_endpointCost {X : Type*} (E : ExtMetric X) {K U : Set X}
    (hUK : U ⊆ K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    E.weightedDistOn (fun _ => 1) K (x, y) ≤ S17.restorationEndpointCost E U x y := by
  have h1 : E.weightedDistOn (fun _ => (1 : ℝ)) K (x, y) =
      E.weightedDistOn (fun _ => (1 : ℝ)) K (((⟨x, hx⟩ : K) : X), ((⟨y, hy⟩ : K) : X)) := rfl
  rw [h1, E.weightedDistOn_const K one_pos, ENNReal.ofReal_one, one_mul]
  unfold ExtMetric.internal S17.restorationEndpointCost
  exact internalEDist_anti (image_mono hUK) _ _

open Classical in
/-- **SV-18.18 `hrestore` from S17's strict restorations along the selected path.** -/
theorem hrestore_of_strictRestorations {X α : Type*} [MetricSpace X] [DecidableEq α]
    (D E : ExtMetric X) (K : Set X) (f : α → X → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L) (hPK : MapsTo P (Icc 0 L) K) (Z : Finset α)
    (γ : ℝ → X) {t₀ t₁ C : ℝ} (hγ : D.IsCurve γ t₀ t₁) (hγK : MapsTo γ (Icc t₀ t₁) K)
    (hγ0 : γ t₀ = P 0) (hγ1 : γ t₁ = P L)
    (hγlen : D.weightedLen (discountWeight f ξ Z) γ t₀ t₁ =
      D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (u v : α → ℝ) (huv : ∀ i ∈ Z, u i < v i) (hsubV : ∀ i ∈ Z, t₀ ≤ u i ∧ v i ≤ t₁)
    (hdisjV : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)))
    (code : α → C(unitInterval, X))
    (hcode : ∀ i ∈ Z, ∀ σ : unitInterval, code i σ = γ (u i + (σ : ℝ) * (v i - u i)))
    (hoff : ∀ i ∈ Z, ∀ τ ∈ Icc t₀ t₁, τ ∉ Ioo (u i) (v i) → f i (γ τ) ≤ 0)
    (buffers : α → ℕ → Set X) (hbufK : ∀ i ∈ Z, ∀ k, buffers i k ⊆ K)
    (r : α → ℝ≥0∞)
    (hrest : ∀ i ∈ Z, S17.StrictRestoration E (f i) (buffers i) (r i) (code i)) :
    E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
      ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
        ∑ i ∈ Z, r i := by
  -- the ledgers of the labels
  have hex : ∀ i, ∃ n : ℕ, ∃ s t : Fin n → ℝ, ∃ lab : Fin n → ℕ,
      i ∈ Z → S17.RestorationTest E (f i) (buffers i) (r i) (code i) s t lab := by
    intro i
    by_cases hi : i ∈ Z
    · obtain ⟨n, s, t, lab, h⟩ := hrest i hi
      exact ⟨n, s, t, lab, fun _ => h⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun h => absurd h hi⟩
  choose n s t lab hRT using hex
  -- windows indexed by (label, deleted interval)
  let T : Finset (Σ i, Fin (n i)) := Z.sigma fun i => Finset.univ
  let a : (Σ i, Fin (n i)) → ℝ := fun p => u p.1 + s p.1 p.2 * (v p.1 - u p.1)
  let b : (Σ i, Fin (n i)) → ℝ := fun p => u p.1 + t p.1 p.2 * (v p.1 - u p.1)
  let cost : (Σ i, Fin (n i)) → ℝ≥0∞ := fun p =>
    S17.restorationEndpointCost E (buffers p.1 (lab p.1 p.2))
      (Set.IccExtend zero_le_one (code p.1) (s p.1 p.2))
      (Set.IccExtend zero_le_one (code p.1) (t p.1 p.2))
  have hmemT : ∀ p ∈ T, p.1 ∈ Z := fun p hp => (Finset.mem_sigma.mp hp).1
  have htimes : ∀ i ∈ Z, ∀ k, 0 < s i k ∧ s i k < t i k ∧ t i k < 1 :=
    fun i hi k => (hRT i hi).1.1 k
  have hpos : ∀ i ∈ Z, 0 < v i - u i := fun i hi => sub_pos.mpr (huv i hi)
  have hab : ∀ p ∈ T, a p < b p := by
    intro p hp
    have hi := hmemT p hp
    have := htimes p.1 hi p.2
    have := hpos p.1 hi
    show u p.1 + s p.1 p.2 * (v p.1 - u p.1) < u p.1 + t p.1 p.2 * (v p.1 - u p.1)
    nlinarith
  have hinV : ∀ p ∈ T, u p.1 < a p ∧ b p < v p.1 := by
    intro p hp
    have hi := hmemT p hp
    obtain ⟨h1, -, h3⟩ := htimes p.1 hi p.2
    have := hpos p.1 hi
    constructor
    · show u p.1 < u p.1 + s p.1 p.2 * (v p.1 - u p.1); nlinarith
    · show u p.1 + t p.1 p.2 * (v p.1 - u p.1) < v p.1; nlinarith
  have hsub : ∀ p ∈ T, t₀ ≤ a p ∧ b p ≤ t₁ := by
    intro p hp
    have hi := hmemT p hp
    obtain ⟨h1, h2⟩ := hinV p hp
    exact ⟨(hsubV p.1 hi).1.trans h1.le, h2.le.trans (hsubV p.1 hi).2⟩
  have hdisj : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint (Ioo (a p) (b p)) (Ioo (a q) (b q)) := by
    intro p hp q hq hpq
    obtain ⟨i, k⟩ := p
    obtain ⟨j, k'⟩ := q
    have hi := hmemT _ hp
    have hj := hmemT _ hq
    by_cases hij : i = j
    · subst hij
      have hkk : k ≠ k' := fun h => hpq (by rw [h])
      have hv := hpos i hi
      rcases lt_or_gt_of_ne hkk with hlt | hlt
      · have hts := (hRT i hi).1.2 k k' hlt
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        have : t i k * (v i - u i) ≤ s i k' * (v i - u i) := mul_le_mul_of_nonneg_right hts hv.le
        simp only [a, b, mem_Ioo] at hτ hτ'
        linarith [hτ.2, hτ'.1]
      · have hts := (hRT i hi).1.2 k' k hlt
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        have : t i k' * (v i - u i) ≤ s i k * (v i - u i) := mul_le_mul_of_nonneg_right hts hv.le
        simp only [a, b, mem_Ioo] at hτ hτ'
        linarith [hτ.1, hτ'.2]
    · have hVij := hdisjV i hi j hj hij
      obtain ⟨hai, hbi⟩ := hinV ⟨i, k⟩ hp
      obtain ⟨haj, hbj⟩ := hinV ⟨j, k'⟩ hq
      exact hVij.mono (Ioo_subset_Ioo hai.le hbi.le) (Ioo_subset_Ioo haj.le hbj.le)
  -- off the windows every profile is `≤ 0`
  have hw1 : ∀ τ ∈ Icc t₀ t₁, (∀ p ∈ T, τ ∉ Ioo (a p) (b p)) →
      1 ≤ discountWeight f ξ Z (γ τ) := by
    intro τ hτ hout
    have hle : ∀ i ∈ Z, f i (γ τ) ≤ 0 := by
      intro i hi
      by_cases hτi : τ ∈ Ioo (u i) (v i)
      · have hv := hpos i hi
        set σ : ℝ := (τ - u i) / (v i - u i) with hσ
        have hσ0 : 0 < σ := div_pos (by linarith [hτi.1]) hv
        have hσ1 : σ < 1 := by rw [div_lt_one hv]; linarith [hτi.2]
        have hστ : u i + σ * (v i - u i) = τ := by rw [hσ]; field_simp; ring
        have hcov := (hRT i hi).2.1 ⟨σ, hσ0.le, hσ1.le⟩ (by
          intro k hk
          apply hout ⟨i, k⟩ (Finset.mem_sigma.mpr ⟨hi, Finset.mem_univ _⟩)
          simp only [a, b, mem_Ioo]
          constructor
          · have := mul_lt_mul_of_pos_right hk.1 hv; linarith
          · have := mul_lt_mul_of_pos_right hk.2 hv; linarith)
        rw [hcode i hi] at hcov
        simpa [hστ] using hcov
      · exact hoff i hi τ hτ hτi
    unfold discountWeight
    apply Real.one_le_exp
    have := Finset.sum_nonpos hle
    nlinarith
  -- window costs
  have hcost : ∀ p ∈ T, E.weightedDistOn (fun _ => 1) K (γ (a p), γ (b p)) ≤ cost p := by
    intro p hp
    have hi := hmemT p hp
    obtain ⟨h1, h2, h3⟩ := htimes p.1 hi p.2
    have hsI : s p.1 p.2 ∈ Icc (0 : ℝ) 1 := ⟨h1.le, (h2.trans h3).le⟩
    have htI : t p.1 p.2 ∈ Icc (0 : ℝ) 1 := ⟨(h1.trans h2).le, h3.le⟩
    have hga : Set.IccExtend zero_le_one (code p.1) (s p.1 p.2) = γ (a p) := by
      rw [Set.IccExtend_of_mem _ _ hsI, hcode p.1 hi]
    have hgb : Set.IccExtend zero_le_one (code p.1) (t p.1 p.2) = γ (b p) := by
      rw [Set.IccExtend_of_mem _ _ htI, hcode p.1 hi]
    show _ ≤ S17.restorationEndpointCost E (buffers p.1 (lab p.1 p.2))
      (Set.IccExtend zero_le_one (code p.1) (s p.1 p.2))
      (Set.IccExtend zero_le_one (code p.1) (t p.1 p.2))
    rw [hga, hgb]
    exact weightedDistOn_one_le_endpointCost E (hbufK p.1 hi _)
      (hγK ⟨(hsub p hp).1, (hab p hp).le.trans (hsub p hp).2⟩)
      (hγK ⟨(hsub p hp).1.trans (hab p hp).le, (hsub p hp).2⟩)
  have hmain := restoration_on_selected_path_open D E K (discountWeight f ξ Z) γ hγ hγK hcomp
    T a b cost hab hsub hdisj hw1 hcost
  -- the total ledger cost
  have hsum : ∑ p ∈ T, cost p ≤ ∑ i ∈ Z, r i := by
    rw [Finset.sum_sigma]
    exact Finset.sum_le_sum fun i hi => (hRT i hi).2.2.2.le
  have hLHS : E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) =
      E.weightedDistOn (fun _ => 1) K (γ t₀, γ t₁) := by
    rw [hγ0, hγ1]
    have h1 : E.weightedDistOn (fun _ => (1 : ℝ)) K (P 0, P L) =
        E.weightedDistOn (fun _ => (1 : ℝ)) K
          (((⟨P 0, hPK (left_mem_Icc.mpr hL)⟩ : K) : X), ((⟨P L, hPK (right_mem_Icc.mpr hL)⟩ : K) : X)) :=
      rfl
    rw [h1, E.weightedDistOn_const K one_pos, ENNReal.ofReal_one, one_mul]
  rw [hLHS]
  calc E.weightedDistOn (fun _ => 1) K (γ t₀, γ t₁)
      ≤ ENNReal.ofReal C * D.weightedLen (discountWeight f ξ Z) γ t₀ t₁ + ∑ p ∈ T, cost p :=
        hmain
    _ ≤ ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
        ∑ i ∈ Z, r i := by rw [hγlen]; exact add_le_add le_rfl hsum

open Classical in
/-- **The `hrestore` field of a survivor scene from S17's path obligation**
(`localPathObligation`: active, or a strict restoration within the inactive budget;
and always one within the general budget), applied to each label's visit of the
selected path: active labels pay `2A_rest qS`, inactive ones `2·inactive·qS`,
`act Z = #active labels`. -/
theorem hrestore_of_pathObligations {X α : Type*} [MetricSpace X] [DecidableEq α]
    (D E : ExtMetric X) (K : Set X) (f : α → X → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L) (hPK : MapsTo P (Icc 0 L) K) (Z : Finset α)
    (γ : ℝ → X) {t₀ t₁ C Arest inactive q S : ℝ} (hArest : 0 ≤ Arest) (hinact : 0 ≤ inactive)
    (hq : 0 ≤ q) (hS : 0 ≤ S)
    (hγ : D.IsCurve γ t₀ t₁) (hγK : MapsTo γ (Icc t₀ t₁) K)
    (hγ0 : γ t₀ = P 0) (hγ1 : γ t₁ = P L)
    (hγlen : D.weightedLen (discountWeight f ξ Z) γ t₀ t₁ =
      D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (u v : α → ℝ) (huv : ∀ i ∈ Z, u i < v i) (hsubV : ∀ i ∈ Z, t₀ ≤ u i ∧ v i ≤ t₁)
    (hdisjV : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)))
    (code : α → C(unitInterval, X))
    (hcode : ∀ i ∈ Z, ∀ σ : unitInterval, code i σ = γ (u i + (σ : ℝ) * (v i - u i)))
    (hoff : ∀ i ∈ Z, ∀ τ ∈ Icc t₀ t₁, τ ∉ Ioo (u i) (v i) → f i (γ τ) ≤ 0)
    (buffers : α → ℕ → Set X) (hbufK : ∀ i ∈ Z, ∀ k, buffers i k ⊆ K)
    (active : α → Prop)
    (hpath : ∀ i ∈ Z, (active i ∨ S17.StrictRestoration E (f i) (buffers i)
        (ENNReal.ofReal (2 * inactive * q * S)) (code i)) ∧
      S17.StrictRestoration E (f i) (buffers i) (ENNReal.ofReal (2 * Arest * q * S)) (code i)) :
    E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
      ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
        ENNReal.ofReal (2 * Arest * (Z.filter active).card * q * S +
          2 * inactive * ((Z.card : ℝ) - (Z.filter active).card) * q * S) := by
  set c : α → ℝ := fun i => if active i then 2 * Arest * q * S else 2 * inactive * q * S
    with hc
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i; simp only [hc]; split_ifs <;> positivity
  have hmain := hrestore_of_strictRestorations D E K f hξ P hL hPK Z γ hγ hγK hγ0 hγ1 hγlen
    hcomp u v huv hsubV hdisjV code hcode hoff buffers hbufK (fun i => ENNReal.ofReal (c i))
    (fun i hi => by
      by_cases ha : active i
      · simpa [hc, ha] using (hpath i hi).2
      · have h := (hpath i hi).1
        simp only [ha, false_or] at h
        simpa [hc, ha] using h)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc0 i)] at hmain
  have hsum : ∑ i ∈ Z, c i = 2 * Arest * (Z.filter active).card * q * S +
      2 * inactive * ((Z.card : ℝ) - (Z.filter active).card) * q * S := by
    simp only [hc]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard := Finset.card_filter_add_card_filter_not (s := Z) active
    have hcardR : ((Z.filter fun i => ¬ active i).card : ℝ) =
        (Z.card : ℝ) - (Z.filter active).card := by
      rw [← hcard]; push_cast; ring
    rw [hcardR]; ring
  rw [hsum] at hmain
  exact hmain

/-- **The ledger scene's restoration cost of one label without swallowed shortcuts**
(SV-18.21, `hhybrid` with `Sw = ∅`), from S17's strict restoration of the label's code
on its window `[u, v]` of the common unit-speed path, in the **target** metric: the
deleted intervals are restored at their buffer costs (measured with the target weight,
`hcostT`); off them the profile is `≤ 0`, so the target weight is `≤ 1` (`hwT`) and
`E ≤ C D` gives `C·length`. Result: target cost of the window `≤ C (v − u) + r`. -/
theorem windowRestoration_of_strictRestoration {X : Type*} [MetricSpace X] (D E : ExtMetric X)
    (K : Set X) (wT f : X → ℝ) (P : ℝ → X) {u v C : ℝ} (huv : u < v) (hC : 0 ≤ C)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve P u v) (hPK : MapsTo P (Icc u v) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc u v))
    (hwT : ∀ τ ∈ Icc u v, f (P τ) ≤ 0 → wT (P τ) ≤ 1)
    (code : C(unitInterval, X))
    (hcode : ∀ σ : unitInterval, code σ = P (u + (σ : ℝ) * (v - u)))
    (buffers : ℕ → Set X) (r : ℝ≥0∞)
    (hcostT : ∀ k x y, x ∈ K → y ∈ K →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost E (buffers k) x y)
    (hrest : S17.StrictRestoration E f buffers r code) :
    E.weightedDistOn wT K (P u, P v) ≤ ENNReal.ofReal (C * (v - u)) + r := by
  obtain ⟨n, s, t, lab, hRT⟩ := hrest
  have hvu : 0 < v - u := sub_pos.mpr huv
  let a : Fin n → ℝ := fun k => u + s k * (v - u)
  let b : Fin n → ℝ := fun k => u + t k * (v - u)
  have htimes : ∀ k, 0 < s k ∧ s k < t k ∧ t k < 1 := hRT.1.1
  have hab : ∀ k ∈ (Finset.univ : Finset (Fin n)), a k < b k := by
    intro k _
    have := htimes k
    show u + s k * (v - u) < u + t k * (v - u); nlinarith
  have hinV : ∀ k, u < a k ∧ b k < v := by
    intro k
    obtain ⟨h1, -, h3⟩ := htimes k
    constructor
    · show u < u + s k * (v - u); nlinarith
    · show u + t k * (v - u) < v; nlinarith
  have hEcurve : ∀ x y, u ≤ x → x ≤ y → y ≤ v → E.IsCurve P x y := by
    intro x y hx hxy hyL
    refine ⟨hxy, ?_⟩
    have hDc : ContinuousOn (D.pt ∘ P) (Icc x y) := hP.2.mono (Icc_subset_Icc hx hyL)
    have hlip := ExtMetric.lipschitz_identity_of_dist_le (k := Real.toNNReal C) hcomp
    exact hlip.continuous.comp_continuousOn hDc
  have hmain := replacement_ennreal_open (fun x y => E.weightedDistOn wT K (P x, P y))
    (fun x y => ENNReal.ofReal (y - x)) (ENNReal.ofReal C) (t₀ := u) (t₁ := v)
    (fun x y z _ _ _ _ =>
      HigherDimLQGMetric.weylDistOn_triangle (E.pt (P x)) (E.pt (P y)) (E.pt (P z)))
    (fun x y z _ hxy hyz _ => by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)]; congr 1; ring)
    Finset.univ a b
    (fun k => S17.restorationEndpointCost E (buffers (lab k))
      (Set.IccExtend zero_le_one code (s k)) (Set.IccExtend zero_le_one code (t k)))
    hab (fun k _ => ⟨(hinV k).1.le, (hinV k).2.le⟩)
    (fun k _ k' _ hkk' => by
      rcases lt_or_gt_of_ne hkk' with hlt | hlt
      · have hts := hRT.1.2 k k' hlt
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        have : t k * (v - u) ≤ s k' * (v - u) := mul_le_mul_of_nonneg_right hts hvu.le
        simp only [a, b, mem_Ioo] at hτ hτ'
        linarith [hτ.2, hτ'.1]
      · have hts := hRT.1.2 k' k hlt
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        have : t k' * (v - u) ≤ s k * (v - u) := mul_le_mul_of_nonneg_right hts hvu.le
        simp only [a, b, mem_Ioo] at hτ hτ'
        linarith [hτ.1, hτ'.2])
    (fun x y hx hxy hyL hgap => by
      rcases hxy.eq_or_lt with hxy' | hxy'
      · subst hxy'
        have hmem : E.pt (P x) ∈ E.pt '' K := ⟨P x, hPK ⟨hx, hyL⟩, rfl⟩
        have h0 : E.weightedDistOn wT K (P x, P x) = 0 := HigherDimLQGMetric.weylDistOn_self hmem
        show E.weightedDistOn wT K (P x, P x) ≤ _
        rw [h0]; exact bot_le
      have hmaps : MapsTo P (Icc x y) K := hPK.mono_left (Icc_subset_Icc hx hyL)
      have hw : ∀ τ ∈ Icc x y, wT (P τ) ≤ 1 := by
        intro τ hτ
        have hτI : τ ∈ Icc u v := ⟨hx.trans hτ.1, hτ.2.trans hyL⟩
        apply hwT τ hτI
        set σ : ℝ := (τ - u) / (v - u) with hσ
        have hσ0 : 0 ≤ σ := div_nonneg (by linarith [hτI.1]) hvu.le
        have hσ1 : σ ≤ 1 := by rw [div_le_one hvu]; linarith [hτI.2]
        have hστ : u + σ * (v - u) = τ := by rw [hσ]; field_simp; ring
        have hcov := hRT.2.1 ⟨σ, hσ0, hσ1⟩ (by
          intro k hk
          have hτk : τ ∈ Ioo (a k) (b k) := by
            simp only [a, b, mem_Ioo]
            constructor
            · have := mul_lt_mul_of_pos_right hk.1 hvu; linarith
            · have := mul_lt_mul_of_pos_right hk.2 hvu; linarith
          have hcl : τ ∈ closure (Ioo x y) := by rw [closure_Ioo hxy'.ne]; exact hτ
          obtain ⟨τ', hτ'k, hτ'xy⟩ := mem_closure_iff_nhds.mp hcl _ (isOpen_Ioo.mem_nhds hτk)
          exact Set.disjoint_left.mp (hgap k (Finset.mem_univ _)) hτ'xy hτ'k)
        rw [hcode] at hcov
        simpa [hστ] using hcov
      calc E.weightedDistOn wT K (P x, P y) ≤ E.weightedLen wT P x y :=
            E.weightedDistOn_le_weightedLen _ K (hEcurve x y hx hxy hyL) hmaps
        _ ≤ ENNReal.ofReal 1 * curveLength (E.pt ∘ P) x y :=
            HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength (fun s hs => hw s hs)
        _ = E.len P x y := by rw [ENNReal.ofReal_one, one_mul]; rfl
        _ ≤ ENNReal.ofReal C * D.len P x y := ExtMetric.len_le_mul_of_dist_le hcomp P x y
        _ = ENNReal.ofReal C * ENNReal.ofReal (y - x) := by
            unfold ExtMetric.len
            rw [curveLength_of_hasUnitSpeedOn_Icc hunit ⟨hx, hxy.trans hyL⟩
              ⟨hx.trans hxy, hyL⟩ hxy])
    (fun k _ => by
      obtain ⟨h1, h2, h3⟩ := htimes k
      have hsI : s k ∈ Icc (0 : ℝ) 1 := ⟨h1.le, (h2.trans h3).le⟩
      have htI : t k ∈ Icc (0 : ℝ) 1 := ⟨(h1.trans h2).le, h3.le⟩
      have hga : Set.IccExtend zero_le_one code (s k) = P (a k) := by
        rw [Set.IccExtend_of_mem _ _ hsI, hcode]
      have hgb : Set.IccExtend zero_le_one code (t k) = P (b k) := by
        rw [Set.IccExtend_of_mem _ _ htI, hcode]
      show _ ≤ S17.restorationEndpointCost E (buffers (lab k))
        (Set.IccExtend zero_le_one code (s k)) (Set.IccExtend zero_le_one code (t k))
      rw [hga, hgb]
      exact hcostT _ _ _ (hPK ⟨(hinV k).1.le, (hab k (Finset.mem_univ _)).le.trans (hinV k).2.le⟩)
        (hPK ⟨((hinV k).1.trans (hab k (Finset.mem_univ _))).le, (hinV k).2.le⟩))
    huv.le
  calc E.weightedDistOn wT K (P u, P v)
      ≤ ENNReal.ofReal C * ENNReal.ofReal (v - u) + ∑ k, S17.restorationEndpointCost E
          (buffers (lab k)) (Set.IccExtend zero_le_one code (s k))
          (Set.IccExtend zero_le_one code (t k)) := hmain
    _ ≤ ENNReal.ofReal (C * (v - u)) + r := by
        rw [← ENNReal.ofReal_mul hC]
        exact add_le_add le_rfl hRT.2.2.2.le

end PositiveQMetric

#print axioms PositiveQMetric.replacement_ennreal_open
#print axioms PositiveQMetric.restoration_on_selected_path_open
#print axioms PositiveQMetric.weightedDistOn_one_le_endpointCost
#print axioms PositiveQMetric.hrestore_of_strictRestorations
#print axioms PositiveQMetric.hrestore_of_pathObligations
#print axioms PositiveQMetric.windowRestoration_of_strictRestoration
