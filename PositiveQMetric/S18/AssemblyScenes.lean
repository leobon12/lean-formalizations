import PositiveQMetric.S18.AssemblySurvivors
import PositiveQMetric.S18.AssemblyLedger

/-!
# Per-realization scenes of Lemma 13.30 (SV-18.15–.21)

The per-realization data of the suppression argument, packaged as structures
whose fields are exactly the hypotheses of the deterministic compositions
`survivor_structure_on_path` (SV-18.16–.18) and `shifted_ledger_on_common_path`
/ `visited_card_on_common_path` (SV-18.20–.21):

* `S18SurvivorScene`: on the menu path of the near-maximal event, the heavy-bin
  labels `S0` (SV-18.15), their separation, windows, regions, charges,
  Proposition 13.19's insertion routes in S16's conclusion shape, the selector,
  Proposition 13.19's restoration along the selected paths, near-maximality, and
  the output event `Out` containing every certified survivor;
* `S18LedgerScene`: at the shifted fields of one output family, the common
  `D_h`-geodesic, the visited labels on disjoint windows, the active sets, and
  for every output Proposition 13.19's active shortcuts / hybrid restorations on
  the label windows with the inherited near-maximality.

`S18SurvivorScene.survivors` and `S18LedgerScene.ledger` give literally the
survivor structure (`hsurv`) and the ledger (`hgeom`) of `S18AssemblyData`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.15–.18 data of one realization on its menu path. `Out Z` is the
output event of `Z` (at the realization), which must contain every certified
survivor. -/
structure S18SurvivorScene {X α : Type*} [DecidableEq α] (D E : ExtMetric X) (K : Set X)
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
  hsel : ∀ Z ⊆ S0, D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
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
  hrestore : ∀ Z ⊆ S0,
    E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
      ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
        ENNReal.ofReal (2 * Arest * act Z * q * S +
          2 * inactive * ((Z.card : ℝ) - act Z) * q * S)
  /-- Near-maximality on the menu path. -/
  hnear : ENNReal.ofReal (C * L - δ * S) ≤
    E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩)
  hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k
  /-- The output event contains every certified survivor. -/
  hout : ∀ Z ⊆ S0, S18SurvivorCert D K f ξ P L sel act C a H q S k Z → Out Z

/-- A survivor scene gives the survivor structure of `S18AssemblyData.hsurv`
(SV-18.16–.18, `survivor_structure_on_path`), with
`cCount = (2^{k+1} k!)⁻¹`. -/
theorem S18SurvivorScene.survivors {X α : Type*} [DecidableEq α] {D E : ExtMetric X}
    {K : Set X} {S0 : Finset α} {k r : ℕ} {q : ℝ} {Out : Finset α → Prop}
    (sc : S18SurvivorScene D E K S0 k r q Out) :
    ∃ (I : Finset (Finset α)) (out : Finset α → Finset α),
      I ⊆ S0.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧ (∀ t ∈ I, r ≤ (out t).card) ∧
      (∀ t ∈ I, Out (out t)) ∧ 0 < S0.card ∧
      ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * (S0.card : ℝ) ^ k ≤ I.card := by
  obtain ⟨hpos, I, out, hI, hIout, hIr, hIcert, hIcard⟩ := survivor_structure_on_path D E K
    sc.f sc.hξ sc.P sc.hL sc.hP sc.hPK sc.hunit S0 sc.hk sc.Xf sc.Fpair sc.hF sc.hNk sc.hN
    sc.V sc.hVc sc.hVsub sc.hVdisj sc.hvanish sc.W sc.hWK sc.hsep sc.aI sc.haI sc.hroute sc.c sc.d
    sc.hcd sc.hcross sc.hcharge sc.hq sc.hS sc.hchargeLB sc.sel sc.hsel sc.act sc.hact sc.hC
    sc.ha sc.hH sc.hArest0 sc.hrest sc.hinact0 sc.hinactH sc.hinactive sc.herror sc.hrestore
    sc.hnear sc.hr
  refine ⟨I, out, hI, hIout, hIr, fun t ht => sc.hout (out t) ?_ (hIcert t ht), hpos, hIcard⟩
  exact (hIout t ht).trans (Finset.mem_powersetCard.mp (hI ht)).1

/-- SV-18.20–.21 data of one realization for one output family `fam` (the
outputs whose shifted fields lie in their output events), on the common
`D_h`-geodesic. `w Z` is the target weight of `Z` (`e^{ξ f_Z}` along `E_h`). -/
structure S18LedgerScene {X α : Type*} [DecidableEq α] (D E : ExtMetric X) (K : Set X)
    (fam : Finset (Finset α)) (q δ : ℝ) (k m : ℕ) (κ Cl c₁ bl Arest H₀ : ℝ) where
  P : ℝ → X
  L : ℝ
  S : ℝ
  hL : 0 ≤ L
  hS : 0 < S
  hq : 0 < q
  hCl : 0 < Cl
  hc₁ : 0 ≤ c₁
  hCc : c₁ < Cl
  hArest : 0 ≤ Arest
  hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal Cl * D (x, y)
  hP : D.IsCurve P 0 L
  hPK : MapsTo P (Icc 0 L) K
  hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)
  /-- Label windows on the common path and the visited labels (SV-18.20). -/
  ia : α → ℝ
  ib : α → ℝ
  visited : Finset α
  hab : ∀ i ∈ visited, ia i ≤ ib i
  hsub : ∀ i ∈ visited, 0 ≤ ia i ∧ ib i ≤ L
  hdisj : ∀ i ∈ visited, ∀ j ∈ visited, i ≠ j →
    Disjoint (Icc (ia i) (ib i)) (Icc (ia j) (ib j))
  charge : ℝ
  M : ℝ
  hcharge : 0 < charge
  hlen : ∀ i ∈ visited, charge * q * S ≤ ib i - ia i
  hcap : L ≤ M * S
  hH₀ : M / charge ≤ H₀
  /-- Outputs are visited (the shifted selector is the common path) and carry
  their active sets. -/
  activeOf : Finset α → Finset α
  hvis : ∀ Z ∈ fam, Z ⊆ visited
  hactsub : ∀ Z ∈ fam, activeOf Z ⊆ Z
  hactcard : ∀ Z ∈ fam, ⌈κ * (m : ℝ)⌉₊ ≤ (activeOf Z).card
  hZk : ∀ Z ∈ fam, Z.card ≤ k
  /-- Proposition 13.19 at the shifted field of every output: active shortcuts
  on the other active labels, hybrid restorations on its own labels, weight
  `≤ 1` elsewhere, and the inherited near-maximality. -/
  w : Finset α → X → ℝ
  hweight : ∀ Z ∈ fam, ∀ x y, 0 ≤ x → x ≤ y → y ≤ L →
    (∀ i ∈ (fam.biUnion activeOf \ Z) ∪ Z, Disjoint (Ioo x y) (Ioo (ia i) (ib i))) →
      ∀ τ ∈ Icc x y, w Z (P τ) ≤ 1
  hshortlen : ∀ i ∈ fam.biUnion activeOf, bl * q * S ≤ ib i - ia i
  hshort : ∀ Z ∈ fam, ∀ i ∈ fam.biUnion activeOf \ Z,
    E.weightedDistOn (w Z) K (P (ia i), P (ib i)) ≤ ENNReal.ofReal (c₁ * (ib i - ia i))
  hrestc : ∀ Z ∈ fam, ∀ i ∈ Z, E.weightedDistOn (w Z) K (P (ia i), P (ib i)) ≤
    ENNReal.ofReal (Cl * (ib i - ia i) + 2 * Arest * q * S)
  hlower : ∀ Z ∈ fam,
    ENNReal.ofReal (Cl * L - δ * S) ≤ E.weightedDistOn (w Z) K (P 0, P L)

/-- A ledger scene gives the per-realization ledger of `S18AssemblyData.hgeom`
(SV-18.20 visited bound, SV-18.21 ledger for every output). -/
theorem S18LedgerScene.ledger {X α : Type*} [DecidableEq α] {D E : ExtMetric X} {K : Set X}
    {fam : Finset (Finset α)} {q δ : ℝ} {k m : ℕ} {κ Cl c₁ bl Arest H₀ : ℝ}
    (sc : S18LedgerScene D E K fam q δ k m κ Cl c₁ bl Arest H₀) :
    ∃ (visited : Finset α) (activeOf : Finset α → Finset α) (S : ℝ), 0 < S ∧
      (visited.card : ℝ) ≤ H₀ / q ∧
      ∀ Z ∈ fam, Z ⊆ visited ∧ activeOf Z ⊆ Z ∧ ⌈κ * (m : ℝ)⌉₊ ≤ (activeOf Z).card ∧
        (Cl - c₁) * bl * (((fam.biUnion activeOf) \ Z).card : ℝ) * q * S ≤
          2 * Arest * k * q * S + δ * S := by
  classical
  refine ⟨sc.visited, sc.activeOf, sc.S, sc.hS, ?_, fun Z hZ => ⟨sc.hvis Z hZ, sc.hactsub Z hZ,
    sc.hactcard Z hZ, ?_⟩⟩
  · have hv := visited_card_on_common_path sc.visited sc.ia sc.ib sc.hq sc.hS sc.hcharge
      sc.hsub sc.hlen (fun i hi j hj hij => (sc.hdisj i hi j hj hij).mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self) sc.hL sc.hcap
    exact hv.trans (div_le_div_of_nonneg_right sc.hH₀ sc.hq.le)
  · -- the active union lies in the visited labels
    have hUvis : ∀ i ∈ (fam.biUnion sc.activeOf \ Z) ∪ Z, i ∈ sc.visited := by
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · obtain ⟨Z', hZ', hiZ'⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1
        exact sc.hvis Z' hZ' (sc.hactsub Z' hZ' hiZ')
      · exact sc.hvis Z hZ h
    exact shifted_ledger_on_common_path D E K (sc.w Z) sc.P sc.hL sc.hCl sc.hc₁ sc.hCc
      sc.hArest sc.hq sc.hS sc.hcomp sc.hP sc.hPK sc.hunit (fam.biUnion sc.activeOf \ Z) Z
      Finset.sdiff_disjoint (sc.hZk Z hZ) sc.ia sc.ib (fun i hi => sc.hab i (hUvis i hi))
      (fun i hi => sc.hsub i (hUvis i hi))
      (fun i hi j hj hij => sc.hdisj i (hUvis i hi) j (hUvis j hj) hij) (sc.hweight Z hZ)
      (fun i hi => sc.hshortlen i (Finset.mem_sdiff.mp hi).1) (sc.hshort Z hZ)
      (sc.hrestc Z hZ) (sc.hlower Z hZ)

end PositiveQMetric

#print axioms PositiveQMetric.S18SurvivorScene.survivors
#print axioms PositiveQMetric.S18LedgerScene.ledger
