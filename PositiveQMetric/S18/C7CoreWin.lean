import PositiveQMetric.S18.PathInsertCoresD

/-!
# C7-Core (1/5): far-gap insertion feeds the existing survivor scene (window enlargement)

The C7 survivor core (QAUDIT-9 §J2/§K/§K′) asks the insertion `heligD` only at **far gaps**: entrance
contacts of the common path into the contact ball whose gap `[σ, τ)` starts at `ρ(P σ − z) ≥ 2·gm·rad`.
§J2 planned to thread a far predicate through the chronological replacement and every consumer. This
file shows that no consumer has to change: the existing scene `S18SurvivorSceneAVisE` (whose insertion
clause `hroute` covers **every** gap of its windows) is built from far-gap insertion by **enlarging the
windows** (`c7c_window_enlarge`):

`V' := closure {τ ∈ [0, L] | ∃ s₁ ∈ V, s₁ ≤ τ ≤ s₂ ∈ V, ρ(P s − z) ≤ fr on [s₁, τ]}`

(`V` = the contact times, `fr = 2·gm·rad`). Every entrance of `V'` with a gap before it is an entrance of
`V` with a far gap before it, `sSup V' = sSup V` (same last contact), `V'` stays in `{ρ ≤ fr}` (so the
enlarged windows of distinct labels stay disjoint under `2·gm ≤ wm`), and `0 ∉ V'` (`P 0` is far).

* `c7c_window_enlarge` — the enlargement;
* `survivorSceneAVisE_of_labelsPdF` — `survivorSceneAVisE_of_labelsPd` with far-gap insertion;
* `i11_survivorSceneAVisE_full_of_labelsPdF`, `i11_survivorSceneAVisE_full_on_commonPathPdF`,
  `i11_survivorSceneAVisE2_of_labelsPdF` — the same three canonical scene lemmas with far-gap insertion
  (copies of `PathInsertCoresD.lean`'s, only `hinsΓ` and the far geometry changed).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set
open scoped _root_.ENNReal

section
open LQGMetric.MetricGeometry

/-- `ρ(· − z)` is continuous. -/
theorem c7c_continuous_rad {d : ℕ} (z : Space d) :
    Continuous fun w : Space d => cubicalRadius (w - z) := by
  unfold cubicalRadius
  fun_prop

/-- **Window enlargement.** For a path `P` continuous on `[0, L]`, a closed contact set `Γ` inside
`{ρ(· − z) < fr}` and a far start `fr < ρ(P 0 − z)`, the contact times `V` have a closed enlargement
`V' ⊆ [0, L] ∩ {ρ(P · − z) ≤ fr}` with the same supremum, such that every point of `V'` with a gap of
`V'` just before it is a contact time with a **far** gap of `V` just before it. -/
theorem c7c_window_enlarge {d : ℕ} (P : ℝ → Space d) {L : ℝ} (hcont : ContinuousOn P (Icc 0 L))
    (Γ : Set (Space d)) (hΓ : IsClosed Γ) (z : Space d) (fr : ℝ)
    (hΓfr : ∀ w ∈ Γ, cubicalRadius (w - z) < fr) (h0 : fr < cubicalRadius (P 0 - z)) :
    ∃ V' : Set ℝ, IsClosed V' ∧ {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ} ⊆ V' ∧ V' ⊆ Icc 0 L ∧
      (∀ τ ∈ V', cubicalRadius (P τ - z) ≤ fr) ∧
      sSup V' = sSup {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ} ∧
      ∀ τ ∈ V', ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, s ∉ V') →
        P τ ∈ Γ ∧ ∃ σ', 0 ≤ σ' ∧ σ' < τ ∧ fr ≤ cubicalRadius (P σ' - z) ∧
          ∀ s ∈ Ico σ' τ, P s ∉ Γ := by
  set V : Set ℝ := {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ} with hVdef
  have hρc : Continuous fun w : Space d => cubicalRadius (w - z) := c7c_continuous_rad z
  have hVc : IsClosed V := hcont.preimage_isClosed_of_isClosed isClosed_Icc hΓ
  set N : Set ℝ := {τ | τ ∈ Icc 0 L ∧ ∃ s₁ ∈ V, s₁ ≤ τ ∧ (∃ s₂ ∈ V, τ ≤ s₂) ∧
    ∀ s ∈ Icc s₁ τ, cubicalRadius (P s - z) ≤ fr} with hNdef
  have hVN : V ⊆ N := fun τ hτ => ⟨hτ.1, τ, hτ, le_rfl, ⟨τ, hτ, le_rfl⟩, fun s hs => by
    rw [le_antisymm hs.2 hs.1]; exact (hΓfr _ hτ.2).le⟩
  set C : Set ℝ := {τ | τ ∈ Icc 0 L ∧ cubicalRadius (P τ - z) ≤ fr} with hCdef
  have hCc : IsClosed C :=
    (hρc.comp_continuousOn hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hNC : N ⊆ C := fun τ hτ => by
    obtain ⟨hτI, s₁, -, hs₁, -, hnear⟩ := hτ
    exact ⟨hτI, hnear τ ⟨hs₁, le_rfl⟩⟩
  refine ⟨closure N, isClosed_closure, hVN.trans subset_closure,
    closure_minimal (fun τ hτ => hτ.1) isClosed_Icc,
    fun τ hτ => (closure_minimal hNC hCc hτ).2, ?_, ?_⟩
  · -- the supremum
    rcases V.eq_empty_or_nonempty with hV0 | hVne
    · have hN0 : N = ∅ := by
        ext τ
        simp only [hNdef, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, s₁, hs₁, -⟩
        rw [hV0] at hs₁
        exact hs₁
      rw [hN0, closure_empty, hV0]
    · have hbddV : BddAbove V := ⟨L, fun τ hτ => hτ.1.2⟩
      have hNle : N ⊆ Iic (sSup V) := fun τ hτ => by
        obtain ⟨-, -, -, -, ⟨s₂, hs₂, hτs₂⟩, -⟩ := hτ
        exact hτs₂.trans (le_csSup hbddV hs₂)
      have hcl : closure N ⊆ Iic (sSup V) := closure_minimal hNle isClosed_Iic
      have hne : (closure N).Nonempty := hVne.mono (hVN.trans subset_closure)
      have hbdd : BddAbove (closure N) := ⟨sSup V, hcl⟩
      refine le_antisymm (csSup_le hne fun τ hτ => hcl hτ) ?_
      exact csSup_le_csSup hbdd hVne (hVN.trans subset_closure)
  · intro τ hτ σ hσ0 hστ hgap
    have hτI : τ ∈ Icc 0 L := closure_minimal (fun τ hτ => hτ.1) isClosed_Icc hτ
    -- step 1: `τ ∈ N`
    have hτN : τ ∈ N := by
      by_contra hτN
      have hτV : τ ∈ closure V := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨t, htN, htd⟩ := Metric.mem_closure_iff.mp hτ (min ε (τ - σ))
          (lt_min hε (by linarith))
        rw [Real.dist_eq] at htd
        have htd1 : |τ - t| < ε := htd.trans_le (min_le_left _ _)
        have htd2 : |τ - t| < τ - σ := htd.trans_le (min_le_right _ _)
        have htσ : σ < t := by
          have := le_abs_self (τ - t)
          linarith
        have htτ : τ ≤ t := by
          by_contra hlt
          push Not at hlt
          exact hgap t ⟨htσ.le, hlt⟩ (subset_closure htN)
        have htτ' : τ < t := lt_of_le_of_ne htτ fun h => hτN (h ▸ htN)
        obtain ⟨-, s₁, hs₁V, hs₁t, ⟨s₂, hs₂V, hts₂⟩, hnear⟩ := htN
        by_cases hs₁τ : s₁ ≤ τ
        · exact absurd ⟨hτI, s₁, hs₁V, hs₁τ, ⟨s₂, hs₂V, htτ.trans hts₂⟩,
            fun s hs => hnear s ⟨hs.1, hs.2.trans htτ⟩⟩ hτN
        · push Not at hs₁τ
          refine ⟨s₁, hs₁V, ?_⟩
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [abs_lt.mp htd1]
      rw [hVc.closure_eq] at hτV
      exact hτN (hVN hτV)
    -- step 2: `τ ∈ V`
    obtain ⟨-, s₁, hs₁V, hs₁τ, ⟨s₂, hs₂V, hτs₂⟩, hnear⟩ := hτN
    have hτV : τ ∈ V := by
      rcases hs₁τ.eq_or_lt with h | hlt
      · exact h ▸ hs₁V
      · exfalso
        have hs₁σ : s₁ < σ := by
          by_contra hle
          push Not at hle
          exact hgap s₁ ⟨hle, hlt⟩ (subset_closure (hVN hs₁V))
        have hσN : σ ∈ N := ⟨⟨hσ0, (hστ.trans_le hτI.2).le⟩, s₁, hs₁V, hs₁σ.le,
          ⟨s₂, hs₂V, hστ.le.trans hτs₂⟩, fun s hs => hnear s ⟨hs.1, hs.2.trans hστ.le⟩⟩
        exact hgap σ ⟨le_rfl, hστ⟩ (subset_closure hσN)
    refine ⟨hτV.2, ?_⟩
    -- step 3: the last far time before `τ`
    set Fs : Set ℝ := {s | s ∈ Icc 0 τ ∧ fr ≤ cubicalRadius (P s - z)} with hFsdef
    have hFsc : IsClosed Fs :=
      ((hρc.comp_continuousOn hcont).mono (Icc_subset_Icc le_rfl hτI.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have h0Fs : (0 : ℝ) ∈ Fs := ⟨⟨le_rfl, hτI.1⟩, h0.le⟩
    have hbddF : BddAbove Fs := ⟨τ, fun s hs => hs.1.2⟩
    set σ' := sSup Fs with hσ'def
    have hσ'F : σ' ∈ Fs := hFsc.csSup_mem ⟨0, h0Fs⟩ hbddF
    have hσ'τ : σ' < τ := by
      refine lt_of_le_of_ne hσ'F.1.2 fun h => ?_
      have h1 := hσ'F.2
      rw [h] at h1
      exact absurd (hΓfr _ hτV.2) (not_lt.mpr h1)
    refine ⟨σ', hσ'F.1.1, hσ'τ, hσ'F.2, fun s hs hsΓ => ?_⟩
    have hsI : s ∈ Icc 0 L := ⟨hσ'F.1.1.trans hs.1, (hs.2.trans_le hτI.2).le⟩
    have hsV : s ∈ V := ⟨hsI, hsΓ⟩
    by_cases hσs : σ ≤ s
    · exact hgap s ⟨hσs, hs.2⟩ (subset_closure (hVN hsV))
    · push Not at hσs
      have hσN : σ ∈ N := by
        refine ⟨⟨hσ0, (hστ.trans_le hτI.2).le⟩, s, hsV, hσs.le, ⟨τ, hτV, hστ.le⟩, ?_⟩
        intro t ht
        by_contra hfar
        push Not at hfar
        have htF : t ∈ Fs := ⟨⟨hσ'F.1.1.trans (hs.1.trans ht.1), ht.2.trans hστ.le⟩, hfar.le⟩
        have htσ' : t ≤ σ' := le_csSup hbddF htF
        have hts : t = s := le_antisymm (htσ'.trans hs.1) ht.1
        rw [hts] at hfar
        exact absurd (hΓfr _ hsΓ) (not_lt.mpr hfar.le)
      exact hgap σ ⟨le_rfl, hστ⟩ (subset_closure hσN)

end

section
open Set LQGMetric.MetricGeometry
open scoped _root_.ENNReal

open Classical in
/-- **A survivor scene from the labels' working data** (insertion only from entrance contacts to the last visit). The window fields
(`V`, `c`, `d`, closedness, disjointness, charges), the insertion routes, the
profile vanishing and separation of `S18SurvivorScene` are **constructed** from:
the labels' sites, radii and closed contact regions `Γ i` (containing the middle
shells), the cover's visit and far points, the labels' middle-shell lower crossings
`m i` (`≥ a q S` and `≥ a_i`), S17's strict insertion obligation on each `Γ i` in the
label's region `W i`, profiles supported in `interior (Γ i)`, contact regions of
non-forbidden labels disjoint and their profiles vanishing on each other's `W`, and
menu endpoints outside the contact regions. The selector, activity count,
restoration (`hrestore_of_pathObligations`), near-maximality (`hnear_of_nearMax`),
constants and the output event are passed through. -/
theorem survivorSceneAVisE_of_labelsPdF {d : ℕ} {α : Type*} [DecidableEq α]
    (D E : ExtMetric (Space d)) (K : Set (Space d)) (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (Out : Finset α → Prop) (f : α → Space d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → Space d) {L : ℝ} (hL : 0 ≤ L) (hP : D.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) (hcont : ContinuousOn P (Icc 0 L))
    (hk : 1 ≤ k) (Xf : ℕ) (Fpair : α → Finset α) (hF : ∀ i ∈ S0, (Fpair i).card ≤ Xf)
    (hNk : 2 * k ≤ S0.card) (hN : 2 * Xf * (k * (k - 1)) + 1 ≤ S0.card)
    -- the labels' geometry
    (z : α → Space d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i)
    (Γ W : α → Set (Space d)) (hΓ : ∀ i ∈ S0, IsClosed (Γ i))
    (hshell : ∀ i ∈ S0, {x | rad i ≤ cubicalRadius (x - z i) ∧
      cubicalRadius (x - z i) ≤ 2 * rad i} ⊆ Γ i)
    (τ₀ : α → ℝ) (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 L)
    (hvisit : ∀ i ∈ S0, cubicalRadius (P (τ₀ i) - z i) < rad i / 2)
    (hfar : ∀ i ∈ S0, ∃ t ∈ Icc (τ₀ i) L, 3 * rad i ≤ cubicalRadius (P t - z i))
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing D (z i) (rad i) (m i))
    (hΓdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (Γ i) (Γ j))
    (hend0 : ∀ i ∈ S0, P 0 ∉ Γ i) (hendL : ∀ i ∈ S0, P L ∉ Γ i)
    (hsupp : ∀ i ∈ S0, tsupport (f i) ⊆ interior (Γ i))
    (hWK : ∀ i ∈ S0, W i ⊆ K)
    (hsepW : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (tsupport (f j)) (W i))
    -- C7-Core: the far radius of each label (far gaps start at `ρ ≥ fr`)
    (fr : α → ℝ) (hΓfr : ∀ i ∈ S0, ∀ w ∈ Γ i, cubicalRadius (w - z i) < fr i)
    (hfr0 : ∀ i ∈ S0, fr i < cubicalRadius (P 0 - z i))
    (hfrdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → ∀ w,
      cubicalRadius (w - z i) ≤ fr i → fr j < cubicalRadius (w - z j))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 L, P τ ∈ Γ i → ∀ σ, 0 ≤ σ → σ < τ → fr i ≤ cubicalRadius (P σ - z i) →
      (∀ s ∈ Ico σ τ, P s ∉ Γ i) →
      D.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i)
        (P τ, P (s18pdLastVisit P L (Γ i))) < ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- passed through
    (sel : Finset α → (ℝ → Space d) × ℝ × ℝ)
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
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    (hout : ∀ Z, S18AllowedSubset S0 Fpair Z → S18SurvivorCert D K f ξ P L sel act C a H q S k Z → Out Z) :
    Nonempty (S18SurvivorSceneAVisE D E K S0 k r q Out) := by
  let V : α → Set ℝ := fun i => {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ i}
  have hwin : ∀ i ∈ S0, IsClosed (V i) ∧ ∃ c e : ℝ, c < e ∧ Icc c e ⊆ V i ∧ m i ≤ e - c :=
    fun i hi => label_window D P hcont hunit (z i) (hrad i hi) (Γ i) (hΓ i hi) (hshell i hi)
      (hτ₀ i hi) (hvisit i hi) (hfar i hi) (hlow i hi)
  have hcross : ∀ i ∈ S0, ∃ c e : ℝ, c < e ∧ Icc c e ⊆ V i ∧ m i ≤ e - c :=
    fun i hi => (hwin i hi).2
  choose! c e hce hceV hcem using hcross
  -- C7-Core: the enlarged windows (`c7c_window_enlarge`)
  have hen : ∀ i, ∃ V' : Set ℝ, i ∈ S0 → (IsClosed V' ∧ V i ⊆ V' ∧ V' ⊆ Icc 0 L ∧
      (∀ τ ∈ V', cubicalRadius (P τ - z i) ≤ fr i) ∧ sSup V' = sSup (V i) ∧
      ∀ τ ∈ V', ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, s ∉ V') →
        P τ ∈ Γ i ∧ ∃ σ', 0 ≤ σ' ∧ σ' < τ ∧ fr i ≤ cubicalRadius (P σ' - z i) ∧
          ∀ s ∈ Ico σ' τ, P s ∉ Γ i) := by
    intro i
    by_cases hi : i ∈ S0
    · obtain ⟨V', h1⟩ := c7c_window_enlarge P hcont (Γ i) (hΓ i hi) (z i) (fr i) (hΓfr i hi)
        (hfr0 i hi)
      exact ⟨V', fun _ => h1⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose V' hV' using hen
  refine ⟨{
      f := f
      ξ := ξ
      hξ := hξ
      P := P
      L := L
      hL := hL
      hP := hP
      hPK := hPK
      hunit := hunit
      hk := hk
      Xf := Xf
      Fpair := Fpair
      hF := hF
      hNk := hNk
      hN := hN
      V := V'
      hVc := fun i hi => (hV' i hi).1
      hVsub := fun i hi => (hV' i hi).2.2.1
      hVdisj := ?_
      hvanish := ?_
      W := W
      hWK := hWK
      hsep := ?_
      aI := aI
      haI := haI
      hroute := ?_
      h0V := ?_
      c := c
      d := e
      hcd := hce
      hcross := fun i hi => (hceV i hi).trans (hV' i hi).2.1
      hcharge := ?_
      a := a
      S := S
      hq := hq
      hS := hS
      hchargeLB := ?_
      sel := sel
      hsel := hsel
      act := act
      hact := hact
      C := C
      Arest := Arest
      inactive := inactive
      δ := δ
      H := H
      hC := hC
      ha := ha
      hH := hH
      hArest0 := hArest0
      hrest := hrest
      hinact0 := hinact0
      hinactH := hinactH
      hinactive := hinactive
      herror := herror
      hrestore := hrestore
      hnear := hnear
      hr := hr
      hout := hout }⟩
  · intro i hi j hj hij hjF
    refine Set.disjoint_left.mpr fun τ hτi hτj => ?_
    have h1 := (hV' i hi).2.2.2.1 τ hτi
    have h2 := (hV' j hj).2.2.2.1 τ hτj
    exact absurd h2 (not_le.mpr (hfrdisj i hi j hj hij hjF (P τ) h1))
  · intro i hi τ hτ hint
    exact hvanish_of_contactRegion (f i) (Γ i) (hsupp i hi) P hcont (hend0 i hi) (hendL i hi) τ hτ
      (fun h => hint (interior_mono (hV' i hi).2.1 h))
  · intro i hi j hj hij hjF x hx
    by_contra hne
    exact Set.disjoint_left.mp (hsepW i hi j hj hij hjF)
      (subset_tsupport _ (Function.mem_support.mpr hne)) hx
  · intro i hi g hg τ hτ σ hσ0 hστ hgapσ
    obtain ⟨hPτ, σ', hσ'0, hσ'τ, hfarσ', hgap'⟩ := (hV' i hi).2.2.2.2.2 τ hτ σ hσ0 hστ hgapσ
    have hτI : τ ∈ Icc 0 L := (hV' i hi).2.2.1 hτ
    have hτL : τ ∈ Ioo 0 L := s18pc_mem_Ioo_of_contact (hend0 i hi) (hendL i hi) hτI hPτ
    rw [(hV' i hi).2.2.2.2.1]
    exact hroute_of_weightedDistOn_lt D (f i) ξ (aI i) (W i) (P τ) (P (s18pdLastVisit P L (Γ i)))
      (hinsΓ i hi τ hτL hPτ σ' hσ'0 hσ'τ hfarσ' hgap') g hg
  · intro i hi h0
    have := (hV' i hi).2.2.2.1 0 h0
    exact absurd this (not_le.mpr (hfr0 i hi))
  · intro i hi
    exact (hmcharge i hi).trans (hcem i hi)
  · intro i hi
    exact (hmLB i hi).trans (hcem i hi)


open Assembly Interfaces HigherDimLQGMetric in
open Classical in
/-- **The canonical survivor scene with the full output event** (visit ∩ drop ∩ activity):
the scene's activity count is the event's count `s18EvActCount`. -/
theorem i11_survivorSceneAVisE_full_of_labelsPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {K : Set (Space p.d)} (hKc : IsCompact K) (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (f : α → Space p.d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → Space p.d) {L : ℝ} (hL : 0 ≤ L) (hP : (Dr h).toExtMetric.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn ((Dr h).toExtMetric.pt ∘ P) (Icc 0 L)) (hcont : ContinuousOn P (Icc 0 L))
    (hk : 1 ≤ k) (Xf : ℕ) (Fpair : α → Finset α) (hF : ∀ i ∈ S0, (Fpair i).card ≤ Xf)
    (hNk : 2 * k ≤ S0.card) (hN : 2 * Xf * (k * (k - 1)) + 1 ≤ S0.card)
    -- the labels' geometry
    (z : α → Space p.d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i)
    (Γ W : α → Set (Space p.d)) (hΓ : ∀ i ∈ S0, IsClosed (Γ i))
    (hshell : ∀ i ∈ S0, {x | rad i ≤ cubicalRadius (x - z i) ∧
      cubicalRadius (x - z i) ≤ 2 * rad i} ⊆ Γ i)
    (τ₀ : α → ℝ) (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 L)
    (hvisit : ∀ i ∈ S0, cubicalRadius (P (τ₀ i) - z i) < rad i / 2)
    (hfar : ∀ i ∈ S0, ∃ t ∈ Icc (τ₀ i) L, 3 * rad i ≤ cubicalRadius (P t - z i))
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i))
    (hΓdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (Γ i) (Γ j))
    (hend0 : ∀ i ∈ S0, P 0 ∉ Γ i) (hendL : ∀ i ∈ S0, P L ∉ Γ i)
    (hsupp : ∀ i ∈ S0, tsupport (f i) ⊆ interior (Γ i))
    (hWK : ∀ i ∈ S0, W i ⊆ K)
    (hsepW : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (tsupport (f j)) (W i))
    -- C7-Core: the far radius of each label (far gaps start at `ρ ≥ fr`)
    (fr : α → ℝ) (hΓfr : ∀ i ∈ S0, ∀ w ∈ Γ i, cubicalRadius (w - z i) < fr i)
    (hfr0 : ∀ i ∈ S0, fr i < cubicalRadius (P 0 - z i))
    (hfrdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → ∀ w,
      cubicalRadius (w - z i) ≤ fr i → fr j < cubicalRadius (w - z j))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 L, P τ ∈ Γ i → ∀ σ, 0 ≤ σ → σ < τ → fr i ≤ cubicalRadius (P σ - z i) →
      (∀ s ∈ Ico σ τ, P s ∉ Γ i) →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i)
        (P τ, P (s18pdLastVisit P L (Γ i))) < ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- passed through
    -- the base-path selector (A.8) and the metric at the pinned base fields
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K
        (s18ConstrainedSpeed Dr K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K (s18ConstrainedSpeed Dr K x y))
    (hP0 : P 0 = x) (hPL : P L = y)
    (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z)
    (hlenD : (Dr h).toExtMetric.IsLength)
    (hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val))
    (mw : Finset α → ℝ) (hmw : ∀ Z, 0 < mw Z) (hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z)
    (lam : Finset α → ℝ) (hlam : ∀ Z, 0 < lam Z)
    (hM : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z)
        (fun _ => Real.exp_pos _)).scale (lam Z) (hlam Z))
    (hfin : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal K (x, y) < ⊤)
    -- the activity of the full output event
    (c : ℝ → ℝ) (R θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ : ℝ)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 Fpair Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z * q * S +
            2 * inactive * ((Z.card : ℝ) -
              s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    -- the output event: Weyl identity at the base fields, the length and the unit
    (hWeyl : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (addFun h (-Fof Z))).toExtMetric.internal K (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z')) K (x, y))
    (hLint : (Dr h).toExtMetric.internal K (x, y) = ENNReal.ofReal L)
    (hθL : θ * i11RawUnit p c R 0 h ≤ L) (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))) :
    Nonempty (S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊)) := by
  have hdisc : ∀ Z, discountWeight f ξ Z = fun z' => Real.exp (-ξ * Fof Z z') := by
    intro Z; funext z'; unfold discountWeight; rw [hFof Z z']
  refine survivorSceneAVisE_of_labelsPdF (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q _ f hξ P hL hP
    hPK hunit hcont hk Xf Fpair hF hNk hN z rad m hrad Γ W hΓ hshell τ₀ hτ₀ hvisit hfar hlow
    hΓdisj hend0 hendL hsupp hWK hsepW fr hΓfr hfr0 hfrdisj aI haI hinsΓ hq hS hmcharge hmLB
    (fun Z => (⇑(ContinuousMap.IccExtendCM (s18BasePath Sel (Fof Z) h)), 0, 1))
    (fun Z hZ => i11_hsel_of_basePath p Dr Sel hKc x y hxy hSelRel f Z (Fof Z) h hlenD (hw Z)
      (fun _ => Real.exp_pos _) (hmw Z) (hwm Z) (hlam Z) (hM Z hZ) (hfin Z hZ) P hP0 hPL)
    (s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h)
    (fun Z => Finset.card_filter_le _ _) hC ha hH hArest0 hrest hinact0 hinactH hinactive herror hrestore hnear hr ?_
  intro Z hZ hcert
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcert
  refine ⟨i11_hout_of_basePath p Dr Sel f Z (Fof Z) (hFof Z) K x y c h P hP0 hPL (hWeyl Z hZ)
    hLint hθL hθu0 _ hθ hSu ⟨hc1, hc2, hc3, hc4⟩, ?_⟩
  show ⌈κ * (Z.card : ℝ)⌉₊ ≤ s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z
  rw [Nat.ceil_le]
  have hZ0 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
  calc κ * (Z.card : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * Z.card :=
        mul_le_mul_of_nonneg_right hκ hZ0
    _ ≤ _ := hc2


open Assembly Interfaces HigherDimLQGMetric in
open Classical in
/-- **The canonical survivor scene on the common path.** -/
theorem i11_survivorSceneAVisE_full_on_commonPathPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {K : Set (Space p.d)} (hKc : IsCompact K) (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (f : α → Space p.d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    -- the A.8 selector, its common path at `h` and the metric at the pinned field
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K
        (s18ConstrainedSpeed Dr K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K (s18ConstrainedSpeed Dr K x y))
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hM0 : (Dr (s18Pin h)).toExtMetric = (Dr h).toExtMetric.scale lam0 hlam0)
    (hfin0 : (Dr h).toExtMetric.internal K (x, y) < ⊤)
    (hk : 1 ≤ k) (Xf : ℕ) (Fpair : α → Finset α) (hF : ∀ i ∈ S0, (Fpair i).card ≤ Xf)
    (hNk : 2 * k ≤ S0.card) (hN : 2 * Xf * (k * (k - 1)) + 1 ≤ S0.card)
    -- the labels' geometry
    (z : α → Space p.d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i)
    (Γ W : α → Set (Space p.d)) (hΓ : ∀ i ∈ S0, IsClosed (Γ i))
    (hshell : ∀ i ∈ S0, {x | rad i ≤ cubicalRadius (x - z i) ∧
      cubicalRadius (x - z i) ≤ 2 * rad i} ⊆ Γ i)
    (τ₀ : α → ℝ) (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr K x y h))
    (hvisit : ∀ i ∈ S0, cubicalRadius ((s18CommonUnitPath Dr Sel K x y h) (τ₀ i) - z i) < rad i / 2)
    (hfar : ∀ i ∈ S0, 3 * rad i ≤ cubicalRadius ((y : Space p.d) - z i))
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i))
    (hΓdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (Γ i) (Γ j))
    (hend0 : ∀ i ∈ S0, (x : Space p.d) ∉ Γ i) (hendL : ∀ i ∈ S0, (y : Space p.d) ∉ Γ i)
    (hsupp : ∀ i ∈ S0, tsupport (f i) ⊆ interior (Γ i))
    (hWK : ∀ i ∈ S0, W i ⊆ K)
    (hsepW : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (tsupport (f j)) (W i))
    -- C7-Core: the far radius of each label (far gaps start at `ρ ≥ fr`)
    (fr : α → ℝ) (hΓfr : ∀ i ∈ S0, ∀ w ∈ Γ i, cubicalRadius (w - z i) < fr i)
    (hfr0 : ∀ i ∈ S0, fr i < cubicalRadius ((x : Space p.d) - z i))
    (hfrdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → ∀ w,
      cubicalRadius (w - z i) ≤ fr i → fr j < cubicalRadius (w - z j))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr K x y h),
      s18CommonUnitPath Dr Sel K x y h τ ∈ Γ i → ∀ σ, 0 ≤ σ → σ < τ → fr i ≤ cubicalRadius (s18CommonUnitPath Dr Sel K x y h σ - z i) →
      (∀ s ∈ Ico σ τ, s18CommonUnitPath Dr Sel K x y h s ∉ Γ i) →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i)
        (s18CommonUnitPath Dr Sel K x y h τ, s18CommonUnitPath Dr Sel K x y h
          (s18pdLastVisit (s18CommonUnitPath Dr Sel K x y h) (s18CommonLength Dr K x y h) (Γ i))) <
        ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- passed through
    -- the base-path selector (A.8) and the metric at the pinned base fields
    (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z)
    (hlenD : (Dr h).toExtMetric.IsLength)
    (hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val))
    (mw : Finset α → ℝ) (hmw : ∀ Z, 0 < mw Z) (hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z)
    (lam : Finset α → ℝ) (hlam : ∀ Z, 0 < lam Z)
    (hM : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z)
        (fun _ => Real.exp_pos _)).scale (lam Z) (hlam Z))
    (hfin : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal K (x, y) < ⊤)
    -- the activity of the full output event
    (c : ℝ → ℝ) (R θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ : ℝ)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 Fpair Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal K (x, y) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (x, y) +
          ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z * q * S +
            2 * inactive * ((Z.card : ℝ) -
              s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S))
    (hnear : ENNReal.ofReal (C * (s18CommonLength Dr K x y h) - δ * S) ≤ (Er h).toExtMetric.internal K (x, y))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    -- the output event: Weyl identity at the base fields, the length and the unit
    (hWeyl : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (addFun h (-Fof Z))).toExtMetric.internal K (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z')) K (x, y))
    (hθL : θ * i11RawUnit p c R 0 h ≤ (s18CommonLength Dr K x y h)) (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))) :
    Nonempty (S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊)) := by
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p Dr Sel hKc x y hxy hSelRel h hlam0 hM0 hfin0
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγ
  set L : ℝ := s18CommonLength Dr K x y h with hLdef
  have hLL' : (L' : ℝ) = L := by
    rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < L := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath Dr Sel K x y h with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / L) := fun _ => rfl
  obtain ⟨hP, hPK, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (Dr h).toExtMetric x y γ hγc hγK hγ0 hγ1 hLL' hL hspeed hIL P hPγ
  have hγcont : Continuous γ := (ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous
  have hPcont : ContinuousOn P (Icc 0 L) :=
    (hγcont.comp (continuous_id.div_const L)).continuousOn
  have hLint : (Dr h).toExtMetric.internal K (x, y) = ENNReal.ofReal L := by
    rw [hIL, ← hLL', ENNReal.ofReal_coe_nnreal]
  have e0 : (⟨P 0, hPK (left_mem_Icc.mpr hL.le)⟩ : K) = x := Subtype.ext hP0
  have e1 : (⟨P L, hPK (right_mem_Icc.mpr hL.le)⟩ : K) = y := Subtype.ext hPL
  refine i11_survivorSceneAVisE_full_of_labelsPdF p Dr Er h hKc S0 k r q f hξ P hL.le hP hPK hunit hPcont
    hk Xf Fpair hF hNk hN z rad m hrad Γ W hΓ hshell τ₀ hτ₀ hvisit
    (fun i hi => ⟨L, ⟨(hτ₀ i hi).2, le_rfl⟩, by rw [hPL]; exact hfar i hi⟩) hlow hΓdisj
    (fun i hi => by rw [hP0]; exact hend0 i hi) (fun i hi => by rw [hPL]; exact hendL i hi)
    hsupp hWK hsepW fr hΓfr (fun i hi => by rw [hP0]; exact hfr0 i hi) hfrdisj aI haI hinsΓ hq hS
    hmcharge hmLB Sel x y hxy hSelRel hP0 hPL Fof hFof hlenD hw
    mw hmw hwm lam hlam hM hfin c R θ U b c1 κ hC ha hH hArest0 hrest hinact0 hinactH hinactive
    herror (fun Z hZ hv => ?_) ?_ hr hWeyl hLint hθL hθu0 hθ hSu hκ
  · rw [e0, e1, hP0, hPL]
    exact hrestore Z hZ hv
  · rw [e0, e1]
    exact hnear

end

section
open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor scene from label-level data** (C7-Core: far-gap insertion). -/
theorem i11_survivorSceneAVisE2_of_labelsPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {R : ℝ} (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (f : α → Space p.d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hM0 : (Dr (s18Pin h)).toExtMetric = (Dr h).toExtMetric.scale lam0 hlam0)
    (hfin0 : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hk : 1 ≤ k) (hNk : 2 * k ≤ S0.card)
    -- the labels: sites, radii, cubical regions, color separation of the bin
    (z : α → Space p.d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i) {gm wm : ℝ}
    (hgm : 2 ≤ gm) (hgw : gm ≤ wm) (hgw2 : 2 * gm ≤ wm)
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i})
    (hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j))
    (hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i))
    (hxfar2 : ∀ i ∈ S0, 2 * gm * rad i < cubicalRadius ((x : Space p.d) - z i))
    (hyfar : ∀ i ∈ S0, max (gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i))
    (hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0))
    (hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R)
    -- the cover's visits, Lemma 2.9's lower crossings, S17's insertion obligation
    (τ₀ : α → ℝ)
    (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h))
    (hvisit : ∀ i ∈ S0, cubicalRadius
      ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (τ₀ i) - z i) < rad i / 2)
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
      s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) → ∀ σ, 0 ≤ σ → σ < τ → 2 * gm * rad i ≤ cubicalRadius (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h σ - z i) →
      (∀ s ∈ Ico σ τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h s ∉ s18CBall (z i) (gm * rad i)) →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
        (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h
          (s18pdLastVisit (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) (s18CBall (z i) (gm * rad i)))) <
        ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S) (ha : 0 < a)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- the forbidden partners: mesoscopic spans (Lemma 13.14) and the count condition
    {Hsep Λ radM : ℝ} (hradM : ∀ i ∈ S0, rad i ≤ radM)
    (hspanF : ∀ i ∈ S0, ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ Λ ∧
      ∀ τ ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
        cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) τ - z i)
          ≤ Hsep + gm * radM → τ ∈ Icc t₁ t₂)
    (hN : 2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card)
    -- the selector, metric and output inputs on allowed subsets
    (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z)
    (hlenD : (Dr h).toExtMetric.IsLength)
    (hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val))
    (mw : Finset α → ℝ) (hmw : ∀ Z, 0 < mw Z) (hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z)
    (lam : Finset α → ℝ) (hlam : ∀ Z, 0 < lam Z)
    (hM : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
        ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z)
          (fun _ => Real.exp_pos _)).scale (lam Z) (hlam Z))
    (hfin : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal
        (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (c : ℝ → ℝ) (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ : ℝ)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z)
          (cappedConstraint (0 : Space p.d) R) (x, y) +
          ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b
              c1 Fof h Z * q * S +
            2 * inactive * ((Z.card : ℝ) -
              s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S))
    (hnear : ENNReal.ofReal (C * (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) -
      δ * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    (hWeyl : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (addFun h (-Fof Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
        (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z'))
          (cappedConstraint (0 : Space p.d) R) (x, y))
    (hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
    (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))) (C' δ' : ℝ) (hC' : 0 ≤ C')
    (hnear' : ENNReal.ofReal (C' * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h -
      δ' * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y)) :
    Nonempty (S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric
      (cappedConstraint (0 : Space p.d) R) S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z)
        (cappedConstraint (0 : Space p.d) R) x y c R θ b c1 ⌈κ * (Z.card : ℝ)⌉₊ C' δ')) := by
  have hKc : IsCompact (cappedConstraint (0 : Space p.d) R) := isCompact_cappedConstraint _ _
  -- the labels' geometry
  obtain ⟨hΓ, hshell, hΓdisj, hend0, hendL, hfar, hsupp, hWK, hsepW⟩ :=
    labelGeometry_of_cubical S0 (s18Forbidden S0 z Hsep) z rad hgm hgw hrad f hsuppf
      (fun i hi j hj hij _ => hcolor i hi j hj hij) x y hxfar hyfar hlo hhi
  -- the common path at unit speed
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p Dr Sel hKc x y hxy hSelRel h hlam0 hM0 hfin0
  set γp : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγp
  set L : ℝ := s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h with hLdef
  have hLL' : (L' : ℝ) = L := by rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < L := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h with hPdef
  have hPγ : ∀ τ, P τ = γp (τ / L) := fun _ => rfl
  obtain ⟨-, -, hunit, -, hPL⟩ :=
    s18_unitPath_of_geodesic (Dr h).toExtMetric x y γp hγc hγK hγ0 hγ1 hLL' hL hspeed hIL P hPγ
  have hPcont : ContinuousOn P (Icc 0 L) :=
    (((ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous).comp
      (continuous_id.div_const L)).continuousOn
  -- the charge intervals of the labels (`label_window`)
  have hwin : ∀ j ∈ S0, ∃ cj ej : ℝ, cj < ej ∧
      Icc cj ej ⊆ {τ | τ ∈ Icc 0 L ∧ P τ ∈ s18CBall (z j) (gm * rad j)} ∧ m j ≤ ej - cj := by
    intro j hj
    have hfar' : ∃ t ∈ Icc (τ₀ j) L, 3 * rad j ≤ cubicalRadius (P t - z j) :=
      ⟨L, ⟨(hτ₀ j hj).2, le_rfl⟩, by rw [hPL]; exact hfar j hj⟩
    exact (label_window (Dr h).toExtMetric P hPcont hunit (z j) (hrad j hj) _ (hΓ j hj)
      (hshell j hj) (hτ₀ j hj) (hvisit j hj) hfar' (hlow j hj)).2
  choose! cw ew hcew hsubw hmw' using hwin
  -- the separation count
  have hF : ∀ i ∈ S0, (s18Forbidden S0 z Hsep i).card ≤ ⌊Λ / (a * q * S)⌋₊ := by
    intro i hi
    obtain ⟨t₁, t₂, ht, htΛ, hspan⟩ := hspanF i hi
    have hℓ : 0 < a * q * S := by positivity
    have hcount := forbidden_card_le (Hsep := Hsep) (Λ := Λ) S0 (z i) z cw ew hℓ
      (fun j hj => (hcew j hj).le)
      (fun j hj => (hmLB j hj).trans (hmw' j hj))
      (fun j hj j' hj' hjj' => by
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        have h1 := (hsubw j hj hτ).2
        have h2 := (hsubw j' hj' hτ').2
        have hd : Disjoint (s18CBall (z j) (gm * rad j)) (s18CBall (z j') (gm * rad j')) := by
          refine s18CBall_disjoint ?_
          have := hcolor j hj j' hj' hjj'
          have hr1 := hrad j hj
          have hr2 := hrad j' hj'
          nlinarith
        exact Set.disjoint_left.mp hd h1 h2)
      (fun j hj hji => by
        have hsub := hsubw j hj
        have hin : ∀ τ ∈ Icc (cw j) (ew j), τ ∈ Icc t₁ t₂ := by
          intro τ hτ
          obtain ⟨hτL, hτΓ⟩ := hsub hτ
          refine hspan τ hτL ?_
          have h1 := cubicalRadius_sub_le (P τ) (z j) (z i)
          have h2 : cubicalRadius (P τ - z j) ≤ gm * rad j := hτΓ
          have h3 : gm * rad j ≤ gm * radM :=
            mul_le_mul_of_nonneg_left (hradM j hj) (by linarith)
          linarith
        exact ⟨(hin _ (left_mem_Icc.mpr (hcew j hj).le)).1,
          (hin _ (right_mem_Icc.mpr (hcew j hj).le)).2⟩) ht htΛ
    exact Nat.le_floor hcount
  -- the scene for the full event, then the near-maximal clause
  -- C7-Core: the far geometry at `fr = 2·gm·rad`
  have hΓfr : ∀ i ∈ S0, ∀ w ∈ s18CBall (z i) (gm * rad i),
      cubicalRadius (w - z i) < 2 * gm * rad i := by
    intro i hi w hw
    have hr := hrad i hi
    have hw' : cubicalRadius (w - z i) ≤ gm * rad i := hw
    nlinarith
  have hfrdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ s18Forbidden S0 z Hsep i → ∀ w,
      cubicalRadius (w - z i) ≤ 2 * gm * rad i → 2 * gm * rad j < cubicalRadius (w - z j) := by
    intro i hi j hj hij _ w hw
    have h1 := hcolor i hi j hj hij
    have h2 := cubicalRadius_sub_le (z i) w (z j)
    have h3 : cubicalRadius (z i - w) = cubicalRadius (w - z i) := cubicalRadius_sub_comm _ _
    have h4 : 2 * gm * rad i ≤ wm * rad i := mul_le_mul_of_nonneg_right hgw2 (hrad i hi).le
    have h5 : 2 * gm * rad j ≤ wm * rad j := mul_le_mul_of_nonneg_right hgw2 (hrad j hj).le
    have h6 : wm * (rad i + rad j) = wm * rad i + wm * rad j := by ring
    linarith
  have hsc := i11_survivorSceneAVisE_full_on_commonPathPdF p Dr Er h hKc S0 k r q f hξ Sel x y hxy hSelRel
    hlam0 hM0 hfin0 hk ⌊Λ / (a * q * S)⌋₊ (s18Forbidden S0 z Hsep) hF hNk hN z rad m hrad
    (fun i => s18CBall (z i) (gm * rad i)) (fun i => s18CBall (z i) (wm * rad i)) hΓ hshell τ₀ hτ₀
    hvisit hfar hlow hΓdisj hend0 hendL hsupp hWK hsepW (fun i => 2 * gm * rad i) hΓfr hxfar2 hfrdisj
    aI haI hinsΓ hq hS hmcharge hmLB Fof hFof
    hlenD hw mw hmw hwm lam hlam hM hfin c R θ U b c1 κ hC ha hH hArest0 hrest hinact0 hinactH
    hinactive herror hrestore hnear hr hWeyl hθL hθu0 hθ hSu hκ
  exact i11_survivorSceneAVisE2_of_full p Dr Er h S0 k r q Sel f U Fof x y c R θ b c1 κ C' δ' S hC' hsc
    hfin0 hSu hnear'


end

end PositiveQMetric

#print axioms PositiveQMetric.c7c_window_enlarge
#print axioms PositiveQMetric.i11_survivorSceneAVisE2_of_labelsPdF
