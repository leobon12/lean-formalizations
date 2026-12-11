import PositiveQMetric.S18.AssemblyScenes

/-!
# The survivor structure with selector and restoration only for allowed subsets

`survivor_structure_on_path` uses its selector (`hsel`) and restoration (`hrestore`) only for
subsets of **allowed** inputs (SV-18.16: no two labels of the input are forbidden partners), but
asks for them for every `Z ⊆ S0`. The paper has the restoration bound (Proposition 13.19 along the
discounted selected path, with Lemma 13.14's span control) only for separated inputs (SV-18.16).
`survivor_structure_on_path_allowed` asks for both only on allowed subsets
(`S18AllowedSubset`), with the same conclusion. `S18SurvivorSceneA` is the scene with these
weakened fields, and `S18SurvivorSceneA.survivors` gives the same survivor structure as
`S18SurvivorScene.survivors`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- `Z` is a subset of `S0` with no two forbidden partners. -/
def S18AllowedSubset {α : Type*} (S0 : Finset α) (Fpair : α → Finset α) (Z : Finset α) : Prop :=
  Z ⊆ S0 ∧ ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → j ∉ Fpair i

theorem survivor_structure_on_path_allowed {X α : Type*} [DecidableEq α]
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
    obtain ⟨Z, hZt, hZcard, hZact, hZdist, hZvis⟩ := survivor_of_allowed_input_open D E K f hξ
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
      (fun Z hZ => hrestore Z (hallowZ Z hZ)) hnear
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

/-- SV-18.15–.18 data of one realization on its menu path, with the selector, restoration and
output clauses only for allowed subsets. `Out Z` is the
output event of `Z` (at the realization), which must contain every certified
survivor. -/
structure S18SurvivorSceneA {X α : Type*} [DecidableEq α] (D E : ExtMetric X) (K : Set X)
    (S0 : Finset α) (k r : ℕ) (q : ℝ) (Out : Finset α → Prop) where
  f : α → X → ℝ
  ξ : ℝ
  hξ : 0 ≤ ξ
  P : ℝ → X
  L : ℝ
  hL : 0 ≤ L
  hP : D.IsCurve P 0 L
  hPK : MapsTo P (Icc 0 L) K
  hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)
  hk : 1 ≤ k
  Xf : ℕ
  Fpair : α → Finset α
  hF : ∀ i ∈ S0, (Fpair i).card ≤ Xf
  hNk : 2 * k ≤ S0.card
  hN : 2 * Xf * (k * (k - 1)) + 1 ≤ S0.card
  V : α → Set ℝ
  hVc : ∀ i ∈ S0, IsClosed (V i)
  hVsub : ∀ i ∈ S0, V i ⊆ Icc 0 L
  hVdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (V i) (V j)
  /-- Outside the collectors all signed profiles vanish (SV-18.17). -/
  hvanish : ∀ i ∈ S0, ∀ τ ∈ Icc 0 L, τ ∉ interior (V i) → f i (P τ) = 0
  W : α → Set X
  hWK : ∀ i ∈ S0, W i ⊆ K
  hsep : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → ∀ z ∈ W i, f j z = 0
  aI : α → ℝ
  haI : ∀ i ∈ S0, 0 ≤ aI i
  /-- Proposition 13.19, insertion clause (S16's conclusion shape). -/
  hroute : ∀ i ∈ S0, ∀ g : X → ℝ, (∀ z ∈ W i, g z = 0) → ∀ τ ∈ V i, ∀ τ' ∈ V i,
    ∃ Q : Path (D.pt (P τ)) (D.pt (P τ')), (∀ t, D.val (Q t) ∈ W i) ∧
      D.weightedLen (fun z => Real.exp (-ξ * (f i z + g z))) (D.val ∘ Q.extend) 0 1 <
        ENNReal.ofReal (aI i / 2)
  c : α → ℝ
  d : α → ℝ
  hcd : ∀ i ∈ S0, c i < d i
  hcross : ∀ i ∈ S0, Icc (c i) (d i) ⊆ V i
  hcharge : ∀ i ∈ S0, aI i ≤ d i - c i
  a : ℝ
  S : ℝ
  hq : 0 < q
  hS : 0 < S
  hchargeLB : ∀ i ∈ S0, a * q * S ≤ d i - c i
  sel : Finset α → (ℝ → X) × ℝ × ℝ
  hsel : ∀ Z, S18AllowedSubset S0 Fpair Z → D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
    MapsTo (sel Z).1 (Icc (sel Z).2.1 (sel Z).2.2) K ∧
    (sel Z).1 (sel Z).2.1 = P 0 ∧ (sel Z).1 (sel Z).2.2 = P L ∧
    D.weightedLen (discountWeight f ξ Z) (sel Z).1 (sel Z).2.1 (sel Z).2.2 =
      D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L)
  act : Finset α → ℕ
  hact : ∀ Z, act Z ≤ Z.card
  C : ℝ
  Arest : ℝ
  inactive : ℝ
  δ : ℝ
  H : ℝ
  hC : 0 < C
  ha : 0 < a
  hH : 1 ≤ H
  hArest0 : 0 ≤ Arest
  hrest : Arest ≤ H
  hinact0 : 0 ≤ inactive
  hinactH : inactive ≤ H
  hinactive : inactive < C * (a / 2) / 16
  herror : δ / q ≤ C * (a / 2) / 4
  /-- Proposition 13.19, restoration along the selected paths. -/
  hrestore : ∀ Z, S18AllowedSubset S0 Fpair Z →
    E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
      ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
        ENNReal.ofReal (2 * Arest * act Z * q * S +
          2 * inactive * ((Z.card : ℝ) - act Z) * q * S)
  /-- Near-maximality on the menu path. -/
  hnear : ENNReal.ofReal (C * L - δ * S) ≤
    E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩)
  hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k
  /-- The output event contains every certified survivor. -/
  hout : ∀ Z, S18AllowedSubset S0 Fpair Z → S18SurvivorCert D K f ξ P L sel act C a H q S k Z → Out Z

/-- A survivor scene gives the survivor structure of `S18AssemblyData.hsurv`
(SV-18.16–.18, `survivor_structure_on_path`), with
`cCount = (2^{k+1} k!)⁻¹`. -/
theorem S18SurvivorSceneA.survivors {X α : Type*} [DecidableEq α] {D E : ExtMetric X}
    {K : Set X} {S0 : Finset α} {k r : ℕ} {q : ℝ} {Out : Finset α → Prop}
    (sc : S18SurvivorSceneA D E K S0 k r q Out) :
    ∃ (I : Finset (Finset α)) (out : Finset α → Finset α),
      I ⊆ S0.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧ (∀ t ∈ I, r ≤ (out t).card) ∧
      (∀ t ∈ I, Out (out t)) ∧ 0 < S0.card ∧
      ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * (S0.card : ℝ) ^ k ≤ I.card := by
  obtain ⟨hpos, I, out, hI, hIout, hIr, hIcert, hIcard⟩ := survivor_structure_on_path_allowed D E K
    sc.f sc.hξ sc.P sc.hL sc.hP sc.hPK sc.hunit S0 sc.hk sc.Xf sc.Fpair sc.hF sc.hNk sc.hN
    sc.V sc.hVc sc.hVsub sc.hVdisj sc.hvanish sc.W sc.hWK sc.hsep sc.aI sc.haI sc.hroute sc.c sc.d
    sc.hcd sc.hcross sc.hcharge sc.hq sc.hS sc.hchargeLB sc.sel sc.hsel sc.act sc.hact sc.hC
    sc.ha sc.hH sc.hArest0 sc.hrest sc.hinact0 sc.hinactH sc.hinactive sc.herror sc.hrestore
    sc.hnear sc.hr
  exact ⟨I, out, hI, hIout, hIr, fun t ht => sc.hout (out t) (hIcert t ht).1 (hIcert t ht).2,
    hpos, hIcard⟩


end PositiveQMetric

#print axioms PositiveQMetric.survivor_structure_on_path_allowed
#print axioms PositiveQMetric.S18SurvivorSceneA.survivors
