import PositiveQMetric.S18.AssemblyOpenGaps
import PositiveQMetric.S18.InsertionBridge
import PositiveQMetric.S18.AssemblyData

/-!
# SV-18.16–.18 on the menu path: the survivor structure from Proposition 13.19

Lemma 13.30's survivor argument (paper text lines 4440–4475; blueprint
SV-18.16–SV-18.18), for one realization, on the unit-speed `D[K]`-geodesic `P`
between the two menu points of the near-maximal event:

* the working labels `S0` of the heavy bin (SV-18.15's output) with at most `X`
  forbidden partners each (SV-18.16 separation);
* for every label, its insertion window `V i` (times along `P`), its region
  `W i ⊆ K`, its charge interval `[c i, d i] ⊆ V i`, and **Proposition 13.19's
  insertion clause in the conclusion form of S16's
  `s16_signed_local_contract_canonical`**: for every perturbation `g` vanishing on
  `W i`, any two visits of `P` to the window are joined inside `W i` by a path of
  `exp(-ξ(f_i+g))`-weighted `D`-length `< a_i/2` (`hroute`);
* profiles of non-forbidden labels vanish on each other's regions (`hsep`), and
  every profile vanishes at the path times outside the interior of its window
  (`hvanish`: outside the collectors all signed profiles vanish, SV-18.17), so the
  discount weight is `1` on every nondegenerate gap;
* the weighted-geodesic selector (`hsel`) and Proposition 13.19's restoration
  along the selected paths (`hrestore`), and near-maximality (`hnear`).

`survivor_structure_on_path` applies the SV-18.17/.18 theorem
`survivor_of_allowed_input_open` (AssemblyOpenGaps) to **every** allowed input
(SV-18.16), with the insertion bound produced from `hroute` by
`insertion_bound_of_s16` and the gap weight bound from `hvanish`; the allowed inputs number at least
`(2^{k+1}k!)⁻¹|S0|^k` (`survivor_structure_of_allowed`). The survivors satisfy the
literal certificate `S18SurvivorCert` (size, active fraction, distance drop,
positive supports visited by the selected path), which is the SV-18.19 output
event.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.18/.19: the survivor certificate of an output set `Z` on the menu path
`P` (length `L`): `κ' k ≤ |Z|`, `κ' |Z| ≤ act Z` with
`κ' = min(1/2, C(a/2)/(8H))`, the weighted distance drop
`D_{f_Z}[K](P 0, P L) ≤ L - (a/2) k q S`, and every positive support of `Z`
visited by the selected weighted geodesic. -/
def S18SurvivorCert {X α : Type*} (D : ExtMetric X) (K : Set X) (f : α → X → ℝ) (ξ : ℝ)
    (P : ℝ → X) (L : ℝ) (sel : Finset α → (ℝ → X) × ℝ × ℝ) (act : Finset α → ℕ)
    (C a H q S : ℝ) (k : ℕ) (Z : Finset α) : Prop :=
  min (1 / 2) (C * (a / 2) / (8 * H)) * k ≤ Z.card ∧
    min (1 / 2) (C * (a / 2) / (8 * H)) * Z.card ≤ act Z ∧
    D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) ≤
      ENNReal.ofReal (L - (a / 2) * k * q * S) ∧
    ∀ i ∈ Z, ∃ t ∈ Icc (sel Z).2.1 (sel Z).2.2, 0 < f i ((sel Z).1 t)

theorem discountWeight_le_one {X α : Type*} (f : α → X → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (Z : Finset α) (x : X) (hnn : ∀ i ∈ Z, 0 ≤ f i x) : discountWeight f ξ Z x ≤ 1 := by
  unfold discountWeight
  rw [Real.exp_le_one_iff]
  have : 0 ≤ ∑ i ∈ Z, f i x := Finset.sum_nonneg hnn
  nlinarith

theorem discountWeight_eq_erase {X α : Type*} [DecidableEq α] (f : α → X → ℝ) (ξ : ℝ)
    {Z : Finset α} {i : α} (hi : i ∈ Z) :
    discountWeight f ξ Z = fun z => Real.exp (-ξ * (f i z + ∑ j ∈ Z.erase i, f j z)) := by
  funext z
  unfold discountWeight
  rw [Finset.add_sum_erase Z (fun j => f j z) hi]

/-- **SV-18.16–.18 on the menu path.** Every allowed input of the heavy-bin
labels has a survivor carrying the certificate `S18SurvivorCert`, from
Proposition 13.19's insertion routes (S16 conclusion shape), restoration along
the selected paths and near-maximality; the allowed inputs number at least
`(2^{k+1}k!)⁻¹ |S0|^k`. -/
theorem survivor_structure_on_path {X α : Type*} [DecidableEq α]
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
    (hsel : ∀ Z ⊆ S0, D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
      MapsTo (sel Z).1 (Icc (sel Z).2.1 (sel Z).2.2) K ∧
      (sel Z).1 (sel Z).2.1 = P 0 ∧ (sel Z).1 (sel Z).2.2 = P L ∧
      D.weightedLen (discountWeight f ξ Z) (sel Z).1 (sel Z).2.1 (sel Z).2.2 =
        D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (act : Finset α → ℕ) (hact : ∀ Z, act Z ≤ Z.card)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z ⊆ S0,
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * act Z * q * S +
            2 * inactive * ((Z.card : ℝ) - act Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    {r : ℕ} (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k) :
    0 < S0.card ∧ ∃ (I : Finset (Finset α)) (out : Finset α → Finset α),
      I ⊆ S0.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧ (∀ t ∈ I, r ≤ (out t).card) ∧
      (∀ t ∈ I, S18SurvivorCert D K f ξ P L sel act C a H q S k (out t)) ∧
      ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * (S0.card : ℝ) ^ k ≤ I.card := by
  classical
  -- one survivor for every allowed input
  have hsurv : ∀ t ∈ allowedInputs S0 k Fpair, ∃ Z ⊆ t,
      S18SurvivorCert D K f ξ P L sel act C a H q S k Z := by
    intro t ht
    obtain ⟨htk, hallow⟩ := Finset.mem_filter.mp ht
    obtain ⟨htS, htcard⟩ := Finset.mem_powersetCard.mp htk
    have hIk : 1 ≤ t.card := htcard ▸ hk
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
      (fun i hi => hchargeLB i (htS hi)) sel (fun Z hZ => hsel Z (hZ.trans htS)) act hact hC ha
      hH hArest0 hrest hinact0 hinactH hinactive herror
      (fun Z hZ => hrestore Z (hZ.trans htS)) hnear
    refine ⟨Z, hZt, ?_, hZact, ?_, hZvis⟩
    · rw [← htcard]; exact hZcard
    · rw [← htcard]; exact hZdist
  choose! out hout hcert using hsurv
  obtain ⟨hpos, I, hI, hIout, hIr, hIgood, hIcard⟩ := survivor_structure_of_allowed S0 k r Xf
    Fpair hF hNk hN (fun _ Z => S18SurvivorCert D K f ξ P L sel act C a H q S k Z) out
    (fun t ht => ⟨hout t ht, by
      have h1 := (hcert t ht).1
      have h2 : (r : ℝ) ≤ (out t).card := hr.trans h1
      exact_mod_cast h2, hcert t ht⟩)
  exact ⟨hpos, I, out, hI, hIout, hIr, hIgood, hIcard⟩

end PositiveQMetric

#print axioms PositiveQMetric.discountWeight_le_one
#print axioms PositiveQMetric.discountWeight_eq_erase
#print axioms PositiveQMetric.survivor_structure_on_path
