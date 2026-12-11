import PositiveQMetric.S16.CutFrame
import PositiveQMetric.S16.Restoration
import PositiveQMetric.S16.SignedProfile
import PositiveQMetric.S16.GermCharts
import PositiveQMetric.S16.Reserves

/-!
# SV-16.17: Proposition 13.19, the signed local contract

Paper pp. 67–69, text lines 3600–3685. Under the source hypotheses — `d ≥ 3`, the
canonical construction-event inputs for `E` (named `…Input` hypotheses from other
blueprints), the comparable pair `c_* D ≤ E ≤ C D`, the collector/working/data
regions, the marks with protected middles satisfying (13.13), the pendant
accesses of Lemma 13.16 with the eligible contact menu, and `A, a, ε₀, η₀` with
`2η₀ < c_* a / 4` — there is ONE smooth `f` supported in `V ∩ U` and constants
`b > 0`, `A_rest < ∞`, fixed before any tested path, with insertion, active /
inactive restoration, general restoration and disjoint-profile hybrid stability.

The proof composes the proved steps: SV-16.5–8 (`s16_exists_signed_frame`, which
rebuilds the star with stub budget `ε₀/4`), SV-16.9 (`s16_exists_numerical_reserves`),
SV-16.10/12/14 (`s16_signed_frame_local_contacts`), SV-16.10 thin tube, SV-16.11
(`s16_exists_signed_profile`), SV-16.13 (`s16_insertion_of_access_tree_paths`),
SV-16.15/16 (`Restoration`). No step is taken as a hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLFPP

/-- SV-16.17 (Proposition 13.19). See the module docstring. The eligible contact
menu is the standing data of §13.6: each contact `x` has an actual access of
original `E` cost at most `η₀` to the port of its leaf, lying outside `V` or on
the access arcs, inside `W`. -/
theorem s16_signed_local_contract_nonempty {d : ℕ} (hd : 3 ≤ d)
    (D : LSCMetric (Rd d)) (E : ExtMetric (Rd d)) (hforget : S16ForgetContinuityInput E)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    (hgerm : S16BoundedPathGermAccessInput E) (hls : S16InternalLowerSemicontinuityInput E)
    {cstar C : ℝ} (hcstar : 0 < cstar) (hcC : cstar < C)
    (hDE : ∀ x y, ENNReal.ofReal cstar * D (x, y) ≤ E (x, y))
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    {V U W : Set (Rd d)} (hO : IsOpen (V ∩ U)) (hOc : IsConnected (V ∩ U)) (hVW : V ⊆ W)
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S Fa : I → S16JoiningArc E) (α β : I → ℝ)
    (hαβ : ∀ i, 0 < α i ∧ α i < β i ∧ β i < 1)
    (p r : I → Fin d → ℚ) (hp : ∀ i, (Fa i).curve 1 = ratPt (p i))
    (hr : ∀ i, (S i).curve 1 = ratPt (r i))
    (hSO : ∀ i, (S i).carrier ⊆ V ∩ U) (hpO : ∀ i, ratPt (p i) ∈ V ∩ U)
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    (aR : I → ℝ) {c₀ c₁ : ℝ} (hc₀₁ : c₀ < c₁) (haR : ∀ i, 0 < aR i)
    (hshort : ∀ i, E.len (S i).curve (α i) (β i) < ENNReal.ofReal (c₀ * aR i))
    (hend : ∀ i, ENNReal.ofReal (aR i) < D ((S i).curve (α i), (S i).curve (β i)))
    {ξ A a ε₀ η₀ : ℝ} (hξ : 0 < ξ) (hA : 0 < A) (ha : 0 < a) (hε₀ : 0 < ε₀)
    (hη₀ : 0 ≤ η₀) (hreserve : 2 * η₀ < cstar * a / 4)
    {Contact : Type*} (leaf : Contact → I) (contact : Contact → Rd d)
    (access : ∀ x, Path (E.pt (contact x)) (E.pt (ratPt (p (leaf x)))))
    (haccess : ∀ x, pathLength (access x) ≤ ENNReal.ofReal η₀)
    (haccessRange : ∀ x t, E.val (access x t) ∈ Vᶜ ∪ ⋃ i, (Fa i).carrier)
    (haccessW : ∀ x t, E.val (access x t) ∈ W) :
    ∃ f : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ V ∩ U ∧
      ∃ (b Arest δ L_T : ℝ), 0 < b ∧ 0 ≤ Arest ∧ Arest = 2 * δ + L_T + 1 ∧
        (∀ x y : Contact, ∀ g : Rd d → ℝ, (∀ z ∈ W, g z = 0) →
          ∃ Q : Path (D.toExtMetric.pt (contact x)) (D.toExtMetric.pt (contact y)),
            (∀ t, D.toExtMetric.val (Q t) ∈ W) ∧
            D.toExtMetric.len (D.toExtMetric.val ∘ Q.extend) 0 1 ≠ ∞ ∧
            D.toExtMetric.weightedLen (fun z => Real.exp (-ξ * (f z + g z)))
              (D.toExtMetric.val ∘ Q.extend) 0 1 < ENNReal.ofReal (a / 2)) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ), p₀ ≤ p₁ → MapsTo P (Icc p₀ p₁) Vᶜ →
          D.toExtMetric.weightedLen (fun x => Real.exp (-ξ * f x)) P p₀ p₁ =
            D.toExtMetric.len P p₀ p₁) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ),
          S16BAdmissibleOriginalPath D.toExtMetric (fun x => Real.exp (-ξ * f x)) W A P p₀ p₁ →
          S16BActiveWitness D.toExtMetric E (fun x => Real.exp (-ξ * f x)) U b c₁ P p₀ p₁ ∨
            ∃ L : S16BOriginalLedger E P p₀ p₁, L.count ≤ Fintype.card I ∧
              L.Covers {x | 0 < f x} ∧ L.InRegion W ∧ L.insertedCost < ε₀) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ),
          S16BAdmissibleOriginalPath D.toExtMetric (fun x => Real.exp (-ξ * f x)) W A P p₀ p₁ →
          ∃ L : S16BOriginalLedger E P p₀ p₁, L.count ≤ 1 ∧
            L.Covers {x | 0 < f x} ∧ L.InRegion W ∧ L.insertedCost ≤ Arest) ∧
        S16BDisjointHybridStability D.toExtMetric E f W U {x | 0 < f x} ξ A b c₁ ε₀ δ L_T := by
  classical
  have hEuclidean : Continuous E.val := hforget
  -- SV-16.5–8: the frame, rebuilt with stub budget ε₀ / 4
  obtain ⟨cprime, aWall, a', Fr, -, hc'c₁, hc'0, haWall, ha', hstubsum, hTO, hTc, hLc, hLO,
    hLF, hports⟩ := s16_exists_signed_frame hd D E hEuclidean hbox hdense hO hOc hVW S Fa α β
      hαβ p r hp hr hSO hpO hSS hFF hSF aR hc₀₁ haR hshort hend (κ := ε₀ / 4) (by positivity)
  -- SV-16.9: numerical reserves, in order
  have hgap (i : I) : 0 < cprime * a' i - Fr.cutLen i := sub_pos.mpr (ha' i).2.2
  set gmin : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i => cprime * a' i - Fr.cutLen i) with hgmindef
  have hgmin : 0 < gmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hgap i
  have hcut (i : I) : Fr.cutLen i + 2 * (gmin / 4) < cprime * a' i := by
    have := Finset.inf'_le (fun i => cprime * a' i - Fr.cutLen i) (Finset.mem_univ i)
    rw [← hgmindef] at this
    linarith
  have hC : 0 < C := hcstar.trans hcC
  obtain ⟨B, hB, lam, hlam, hlam1, hnum, δ, hδ, hslack, hsumδ, b, -, -, hb, hblt, -, -, -,
    hbar⟩ := s16_exists_numerical_reserves cstar C A a ε₀ η₀ Fr.LT aWall cprime (gmin / 4)
      a' Fr.cutLen Fr.stubLen hcstar hC hA ha hε₀ hη₀ Fr.LT_nonneg haWall hreserve
      (fun i => (ha' i).1) (by positivity) Fr.cutLen_nonneg Fr.stubLen_nonneg hcut hstubsum
  have hB2 : 2 < B := (le_max_left _ _).trans_lt hB
  have hB1 : 1 ≤ B := by linarith
  have hslack' (i : I) : 2 * B * δ + lam * Fr.cutLen i < cprime * lam * a' i := by
    have h := hslack i
    have : 0 < lam * (2 * (gmin / 4)) := by positivity
    nlinarith
  -- SV-16.10, SV-16.12 and SV-16.14 on the frame
  obtain ⟨Hout, Hfresh, Hu, Hv, hHout, hHfresh, hHu, hHv, hcovOut, hcovU, hcovV, hTfresh,
    -, hcontacts⟩ := s16_signed_frame_local_contacts Fr hEuclidean hgerm hls hC hlam hA.le
      hδ (by linarith) haWall hbar hb hc'0 hc'c₁ hED hblt hslack'
  -- SV-16.10: the fixed walls and their holes, then the thin tube
  set L : Set (Rd d) := {y | Fr.q y ≤ Fr.r₃} with hLdef
  let walls : Option (I ⊕ I) → Set (Rd d) := fun k => Option.elim k
    {y | Fr.q y ∈ Icc Fr.r₁ Fr.r₂}
    (Sum.elim (fun i => L ∩ {y | Fr.cut.u i y ∈ Icc (-(1 / 2)) (1 / 2)})
      (fun i => L ∩ {y | Fr.cut.v i y ∈ Icc (-(1 / 2)) (1 / 2)}))
  let holes : Option (I ⊕ I) → Set (Rd d) := fun k => Option.elim k Hout (Sum.elim Hu Hv)
  have hwallL : ∀ k, walls k ⊆ L := by
    rintro (_ | (i | i)) y hy
    · exact hy.2.trans Fr.h₂₃.le
    · exact hy.1
    · exact hy.1
  have hwallClosed : ∀ k, IsClosed (walls k) := by
    rintro (_ | (i | i))
    · exact isClosed_Icc.preimage Fr.continuous_q
    · exact (isClosed_le Fr.continuous_q continuous_const).inter
        (isClosed_Icc.preimage (Fr.cut.continuous_u i))
    · exact (isClosed_le Fr.continuous_q continuous_const).inter
        (isClosed_Icc.preimage (Fr.cut.continuous_v i))
  have hholesOpen : ∀ k, IsOpen (holes k) := by
    rintro (_ | (i | i))
    · exact hHout
    · exact hHu i
    · exact hHv i
  have hcovered : ∀ k, Fr.T ∩ walls k ⊆ holes k := by
    rintro (_ | (i | i)) y ⟨hyT, hy⟩
    · exact hcovOut y hyT hy
    · exact hcovU i y hyT hy.2
    · exact hcovV i y hyT hy.2
  set O' : Set (Rd d) := (V ∩ U) ∩ ({y | Fr.q y < Fr.r₀} ∪ Hfresh) with hO'def
  have hO'o : IsOpen O' :=
    hO.inter ((isOpen_lt Fr.continuous_q continuous_const).union hHfresh)
  have hTO' : Fr.T ⊆ O' := fun x hx => ⟨hTO hx, hTfresh hx⟩
  obtain ⟨N, hNo, hTN, hNcl, -, hNwall⟩ := s16_exists_thin_tube_for_finite_walls Fr.T O' walls
    holes hTc hO'o hTO' hwallClosed hholesOpen hcovered
  -- SV-16.11: the smooth signed profile
  set Fset : Set (Rd d) := ⋃ i, (Fa i).carrier with hFsetdef
  have hFclosed : IsClosed Fset :=
    (isCompact_iUnion fun i => (Fa i).isCompact hEuclidean).isClosed
  set Swall : Set (Rd d) := ⋃ k, walls k with hSwalldef
  have hScompact : IsCompact Swall :=
    isCompact_iUnion fun k => hLc.of_isClosed_subset (hwallClosed k) (hwallL k)
  have hSO : Swall ⊆ V ∩ U := iUnion_subset fun k => (hwallL k).trans hLO
  have hSF : Disjoint Swall Fset := by
    rw [Set.disjoint_left]
    intro x hx hxF
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp hLF (hwallL k hk) hxF
  have hNO' : N ⊆ O' := subset_closure.trans hNcl
  obtain ⟨-, -, f, G, -, K, -, -, hfd, -, -, -, hfc, hfs, -, hTG, -, -, -, -, -, hKC, -, -, -,
    -, -, -, -, -, hwbounds, hwG, hwF, hwoutside, hwwall, hpositive⟩ :=
    s16_exists_signed_profile (O := V ∩ U) (F := Fset) (S := Swall) (T := Fr.T) (N := N)
      (H := N) (C := {y | Fr.q y < Fr.r₀} ∪ Hfresh) hO hFclosed hScompact hSO hSF hTc hNo hTN
      (fun x hx => (hNO' hx).1) (fun x hx => (hNO' hx).2) (fun x hx => hx.1) hξ hlam hlam1 hB1
  -- the hypotheses of SV-16.12 hold for every profile combined off `W`
  have hgateW (i : I) : Fr.cut.gate i ⊆ W :=
    fun x hx => (Fr.cut.gate_buffer i (subset_closure hx)).2
  have hLW : L ⊆ W := Fr.cut.body_W
  have hwallB : ∀ k, ∀ y ∈ walls k, y ∉ holes k → Real.exp (-ξ * f y) = B := by
    intro k y hy hyH
    have hyN : y ∉ N := fun hyN => hyH (hNwall k ⟨subset_closure hyN, hy⟩)
    exact hwwall y ⟨mem_iUnion.mpr ⟨k, hy⟩, hyN⟩
  have hdata : ∀ g : Rd d → ℝ, (∀ x ∈ W, g x = 0) →
      S16BLocalContactDataInput D.toExtMetric E (fun x => Real.exp (-ξ * (f x + g x))) W U
        {x | 0 < f x} Fr.cut.gate A b c₁ δ Fr.LT Fr.stubLen := by
    intro g hg
    have hwg : ∀ x ∈ W, Real.exp (-ξ * (f x + g x)) = Real.exp (-ξ * f x) := fun x hx => by
      rw [hg x hx, add_zero]
    apply hcontacts
    · intro x hx
      rw [hwg x hx]
      exact hwbounds x
    · intro x hx
      rw [hwg x (Fr.T_sub hx).2]
      exact hwG x (hTG hx)
    · intro y hy hyH
      rw [hwg y (hLW (hwallL none hy))]
      exact (hwallB none y hy hyH).ge
    · intro i y hyL hyu hyH
      rw [hwg y (hLW hyL)]
      exact (hwallB (some (Sum.inl i)) y ⟨hyL, hyu⟩ hyH).ge
    · intro i y hyL hyv hyH
      rw [hwg y (hLW hyL)]
      exact (hwallB (some (Sum.inr i)) y ⟨hyL, hyv⟩ hyH).ge
    · intro x hx
      rcases hKC (hpositive hx) with h | h
      · exact Or.inl (show Fr.q x ≤ Fr.r₀ from le_of_lt h)
      · exact Or.inr h
  -- SV-16.15 and SV-16.16
  have hsum' : (∑ i, (2 * δ + Fr.stubLen i)) < ε₀ := hsumδ.trans (by linarith)
  obtain ⟨hgen, hhyb⟩ := s16_general_and_hybrid_restoration D.toExtMetric E f ξ W U
    {x | 0 < f x} Fr.cut.gate A b c₁ ε₀ δ Fr.LT Fr.stubLen hδ Fr.LT_nonneg Fr.stubLen_nonneg
    hsum' hgateW hdata
  have hdata0 : S16BLocalContactDataInput D.toExtMetric E (fun x => Real.exp (-ξ * f x)) W U
      {x | 0 < f x} Fr.cut.gate A b c₁ δ Fr.LT Fr.stubLen := by
    have h := hdata (fun _ => 0) (fun _ _ => rfl)
    simpa only [add_zero] using h
  have hinact := s16_inactive_restoration D.toExtMetric E (fun x => Real.exp (-ξ * f x)) W U
    {x | 0 < f x} Fr.cut.gate A b c₁ δ Fr.LT Fr.stubLen hδ Fr.stubLen_nonneg hgateW hsum'
    hdata0
  refine ⟨f, hfd, hfc, hfs, b, 2 * δ + Fr.LT + 1, δ, Fr.LT, hb,
    by linarith [Fr.LT_nonneg], rfl, ?_, ?_, ?_, ?_, hhyb⟩
  · -- SV-16.13: insertion through the two accesses and the tree route
    intro x y g hg
    obtain ⟨R, hRT, hRl⟩ := Fr.treeRoutes _ (hports (leaf x)) _ (hports (leaf y))
    have hweightAccess (z : Contact) (t : unitInterval) :
        Real.exp (-ξ * (f (E.val (access z t)) + g (E.val (access z t)))) ≤ 1 := by
      rw [hg _ (haccessW z t), add_zero]
      rcases haccessRange z t with hext | hF'
      · rw [hwoutside _ (fun h => hext h.1)]
      · exact hwF _ hF'
    have hweightTree (t : unitInterval) :
        Real.exp (-ξ * (f (E.val (R t)) + g (E.val (R t)))) = lam := by
      rw [hg _ (Fr.T_sub (hRT t)).2, add_zero]
      exact hwG _ (hTG (hRT t))
    exact s16_insertion_of_access_tree_paths D.toExtMetric E _ W (contact x) (contact y) _ _
      cstar lam η₀ Fr.LT a hcstar hlam hlam1 hη₀ Fr.LT_nonneg ha hDE hnum (access x)
      (access y) R (haccess x) (haccess y) hRl (hweightAccess x) (hweightAccess y)
      hweightTree (haccessW x) (haccessW y) (fun t => (Fr.T_sub (hRT t)).2)
  · -- retained original pieces outside the collector keep their cost
    intro P p₀ p₁ horder houtside
    have hwone : ∀ t ∈ Icc p₀ p₁, Real.exp (-ξ * f (P t)) = 1 :=
      fun t ht => hwoutside _ (fun h => houtside ht h.1)
    apply le_antisymm
    · have hu := HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
        (P := D.toExtMetric.pt ∘ P)
        (w := (fun x => Real.exp (-ξ * f x)) ∘ D.toExtMetric.val)
        (M := 1) (fun t ht => (hwone t ht).le)
      simpa only [ExtMetric.weightedLen, ExtMetric.len, ENNReal.ofReal_one, one_mul] using hu
    · have hl := HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength
        (P := D.toExtMetric.pt ∘ P)
        (w := (fun x => Real.exp (-ξ * f x)) ∘ D.toExtMetric.val)
        horder (fun t ht => (hwone t ht).ge)
      simpa only [ExtMetric.weightedLen, ExtMetric.len, ENNReal.ofReal_one, one_mul] using hl
  · -- SV-16.14 or SV-16.15, by classical case distinction on the active witness
    intro P p₀ p₁ hP
    by_cases hact : S16BActiveWitness D.toExtMetric E (fun x => Real.exp (-ξ * f x)) U b c₁
      P p₀ p₁
    · exact Or.inl hact
    · obtain ⟨L, hcount, hcov, -, hreg, hcost⟩ := hinact P p₀ p₁ hP hact
      exact Or.inr ⟨L, hcount, hcov, hreg, hcost⟩
  · -- SV-16.16, general restoration
    exact hgen


/-- SV-16.17 (Proposition 13.19), for every finite leaf type. With at least one leaf this is
`s16_signed_local_contract_nonempty`; with no leaf (an empty eligible class, as the blueprint
notes) the profile `f = 0` with `b = 1`, `A_rest = 1` works, every ledger being empty. -/
theorem s16_signed_local_contract {d : ℕ} (hd : 3 ≤ d)
    (D : LSCMetric (Rd d)) (E : ExtMetric (Rd d)) (hforget : S16ForgetContinuityInput E)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    (hgerm : S16BoundedPathGermAccessInput E) (hls : S16InternalLowerSemicontinuityInput E)
    {cstar C : ℝ} (hcstar : 0 < cstar) (hcC : cstar < C)
    (hDE : ∀ x y, ENNReal.ofReal cstar * D (x, y) ≤ E (x, y))
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    {V U W : Set (Rd d)} (hO : IsOpen (V ∩ U)) (hOc : IsConnected (V ∩ U)) (hVW : V ⊆ W)
    {I : Type*} [Fintype I] [DecidableEq I]
    (S Fa : I → S16JoiningArc E) (α β : I → ℝ)
    (hαβ : ∀ i, 0 < α i ∧ α i < β i ∧ β i < 1)
    (p r : I → Fin d → ℚ) (hp : ∀ i, (Fa i).curve 1 = ratPt (p i))
    (hr : ∀ i, (S i).curve 1 = ratPt (r i))
    (hSO : ∀ i, (S i).carrier ⊆ V ∩ U) (hpO : ∀ i, ratPt (p i) ∈ V ∩ U)
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    (aR : I → ℝ) {c₀ c₁ : ℝ} (hc₀₁ : c₀ < c₁) (haR : ∀ i, 0 < aR i)
    (hshort : ∀ i, E.len (S i).curve (α i) (β i) < ENNReal.ofReal (c₀ * aR i))
    (hend : ∀ i, ENNReal.ofReal (aR i) < D ((S i).curve (α i), (S i).curve (β i)))
    {ξ A a ε₀ η₀ : ℝ} (hξ : 0 < ξ) (hA : 0 < A) (ha : 0 < a) (hε₀ : 0 < ε₀)
    (hη₀ : 0 ≤ η₀) (hreserve : 2 * η₀ < cstar * a / 4)
    {Contact : Type*} (leaf : Contact → I) (contact : Contact → Rd d)
    (access : ∀ x, Path (E.pt (contact x)) (E.pt (ratPt (p (leaf x)))))
    (haccess : ∀ x, pathLength (access x) ≤ ENNReal.ofReal η₀)
    (haccessRange : ∀ x t, E.val (access x t) ∈ Vᶜ ∪ ⋃ i, (Fa i).carrier)
    (haccessW : ∀ x t, E.val (access x t) ∈ W) :
    ∃ f : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ V ∩ U ∧
      ∃ (b Arest δ L_T : ℝ), 0 < b ∧ 0 ≤ Arest ∧ Arest = 2 * δ + L_T + 1 ∧
        (∀ x y : Contact, ∀ g : Rd d → ℝ, (∀ z ∈ W, g z = 0) →
          ∃ Q : Path (D.toExtMetric.pt (contact x)) (D.toExtMetric.pt (contact y)),
            (∀ t, D.toExtMetric.val (Q t) ∈ W) ∧
            D.toExtMetric.len (D.toExtMetric.val ∘ Q.extend) 0 1 ≠ ∞ ∧
            D.toExtMetric.weightedLen (fun z => Real.exp (-ξ * (f z + g z)))
              (D.toExtMetric.val ∘ Q.extend) 0 1 < ENNReal.ofReal (a / 2)) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ), p₀ ≤ p₁ → MapsTo P (Icc p₀ p₁) Vᶜ →
          D.toExtMetric.weightedLen (fun x => Real.exp (-ξ * f x)) P p₀ p₁ =
            D.toExtMetric.len P p₀ p₁) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ),
          S16BAdmissibleOriginalPath D.toExtMetric (fun x => Real.exp (-ξ * f x)) W A P p₀ p₁ →
          S16BActiveWitness D.toExtMetric E (fun x => Real.exp (-ξ * f x)) U b c₁ P p₀ p₁ ∨
            ∃ L : S16BOriginalLedger E P p₀ p₁, L.count ≤ Fintype.card I ∧
              L.Covers {x | 0 < f x} ∧ L.InRegion W ∧ L.insertedCost < ε₀) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ),
          S16BAdmissibleOriginalPath D.toExtMetric (fun x => Real.exp (-ξ * f x)) W A P p₀ p₁ →
          ∃ L : S16BOriginalLedger E P p₀ p₁, L.count ≤ 1 ∧
            L.Covers {x | 0 < f x} ∧ L.InRegion W ∧ L.insertedCost ≤ Arest) ∧
        S16BDisjointHybridStability D.toExtMetric E f W U {x | 0 < f x} ξ A b c₁ ε₀ δ L_T := by
  classical
  by_cases hI : Nonempty I
  · exact s16_signed_local_contract_nonempty hd D E hforget hbox hdense hgerm hls hcstar hcC hDE hED
      hO hOc hVW S Fa α β hαβ p r hp hr hSO hpO hSS hFF hSF aR hc₀₁ haR hshort hend hξ hA ha hε₀
      hη₀ hreserve leaf contact access haccess haccessRange haccessW
  have : IsEmpty I := not_nonempty_iff.mp hI
  have : IsEmpty Contact := ⟨fun x => isEmptyElim (leaf x)⟩
  have hw0 : ∀ x : Rd d, Real.exp (-ξ * (fun _ : Rd d => (0 : ℝ)) x) = 1 := fun x => by simp
  refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp, 1, 1, 0, 0, one_pos,
    zero_le_one, by ring, fun x => isEmptyElim x, ?_, ?_, ?_, ?_⟩
  · intro P p₀ p₁ horder _
    have hwone : ∀ t ∈ Icc p₀ p₁, Real.exp (-ξ * (fun _ : Rd d => (0 : ℝ)) (P t)) = 1 :=
      fun t _ => hw0 (P t)
    apply le_antisymm
    · have hu := HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
        (P := D.toExtMetric.pt ∘ P)
        (w := (fun x => Real.exp (-ξ * (fun _ : Rd d => (0 : ℝ)) x)) ∘ D.toExtMetric.val)
        (M := 1) (fun t ht => (hwone t ht).le)
      simpa only [ExtMetric.weightedLen, ExtMetric.len, ENNReal.ofReal_one, one_mul] using hu
    · have hl := HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength
        (P := D.toExtMetric.pt ∘ P)
        (w := (fun x => Real.exp (-ξ * (fun _ : Rd d => (0 : ℝ)) x)) ∘ D.toExtMetric.val)
        horder (fun t ht => (hwone t ht).ge)
      simpa only [ExtMetric.weightedLen, ExtMetric.len, ENNReal.ofReal_one, one_mul] using hl
  · intro P p₀ p₁ _
    refine Or.inr ⟨S16BOriginalLedger.empty E P p₀ p₁, by simp [S16BOriginalLedger.empty],
      fun t _ ht => absurd (show (0 : ℝ) < 0 from ht) (lt_irrefl 0), fun i => Fin.elim0 i, by simpa using hε₀⟩
  · intro P p₀ p₁ _
    exact ⟨S16BOriginalLedger.empty E P p₀ p₁, by simp [S16BOriginalLedger.empty],
      fun t _ ht => absurd (show (0 : ℝ) < 0 from ht) (lt_irrefl 0), fun i => Fin.elim0 i, by simp⟩
  · intro g _ P p₀ p₁ _ old _
    have hends : (S16BOriginalLedger.empty E P p₀ p₁).OriginalEndpoints old :=
      fun i => Fin.elim0 i
    refine ⟨Or.inr ⟨S16BOriginalLedger.empty E P p₀ p₁, fun t _ ht => absurd (show (0 : ℝ) < 0 from ht) (lt_irrefl 0),
      fun i => Fin.elim0 i, hends, S16BOriginalLedger.keepsOrSwallows_of_originalEndpoints _ _
      hends, by simpa using hε₀⟩, S16BOriginalLedger.empty E P p₀ p₁,
      fun t _ ht => absurd (show (0 : ℝ) < 0 from ht) (lt_irrefl 0), fun i => Fin.elim0 i, hends,
      S16BOriginalLedger.keepsOrSwallows_of_originalEndpoints _ _ hends, by simp⟩

#print axioms s16_signed_local_contract_nonempty
#print axioms s16_signed_local_contract

end PositiveQMetric
