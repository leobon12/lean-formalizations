import PositiveQMetric.S09.BridgedNetCurve
import PositiveQMetric.S09.BridgedNetAffine

/-!
# Net form of Proposition 8.2 with arms restricted to a region (clipped orthants; bridged)

§8's clipped-orthant statement (`proposition_8_2_orthant_borel_actual`) attaches only arms that lie in the
orthant. `NetAttachesIn O` is `NetAttaches` with the arms restricted to `O`. This file re-proves, for this
form, the surgery (`surgeryOut_of_netAttachesIn`, arms of the old graph in `O`), the §8 curve adapter
(`netAttachesIn_of_s08`) and the transport along translations and homotheties (`netAttachesIn_translate`,
`netAttachesIn_of_unit`, `netAttachesIn_of_unit_affine`); the proofs are those of the unrestricted
versions with the arm region carried along.
-/

noncomputable section

open Set MeasureTheory Topology
open HigherDimLFPP.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- **Net form of Proposition 8.2 for arms in a region `O`.** -/
def NetAttachesIn {d : ℕ} (O : Set (Space d)) (w : Space d → ℝ≥0∞) (v : Space d) (r₀ r₁ : ℝ)
    (A : Set (Space d)) (K : PolygonalTrace (Space d)) (coef Kmass : ℝ≥0∞) : Prop :=
  IsConnected K.trace ∧ K.trace ⊆ A ∧
    ∀ (k : ℕ) (P : Fin k → PolygonalTrace (Space d)), (∀ j, IsBandCrossing v r₀ r₁ (P j)) →
      (∀ j, (P j).trace ⊆ O) →
      ∃ N : PolygonalTrace (Space d), IsConnected N.trace ∧ K.trace ⊆ N.trace ∧ N.trace ⊆ A ∧
        (∀ j, (N.trace ∩ (P j).trace).Nonempty) ∧
        N.mass w ≤ coef * ∑ j, (P j).mass w + Kmass

theorem netAttachesIn_of_netAttaches {d : ℕ} {O : Set (Space d)} {w : Space d → ℝ≥0∞}
    {v : Space d} {r₀ r₁ : ℝ} {A : Set (Space d)} {K : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (h : NetAttaches w v r₀ r₁ A K coef Kmass) : NetAttachesIn O w v r₀ r₁ A K coef Kmass :=
  ⟨h.1, h.2.1, fun k P hP _ => h.2.2 k P hP⟩

/-- **SV-09.7 in net form, arms in `O`** (the old graph meets the test band only inside `O`). From the net content of Proposition 8.2 (`NetAttaches`), a connected
finite polygonal graph has an exterior-preserving replacement whose new material is one net, of mass at
most `coef` times the old mass in the test band plus the core budget `Kmass`. -/
theorem surgeryOut_of_netAttachesIn {d : ℕ} (G : PolygonalTrace (Space d))
    (hG : IsConnected G.trace) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (w : Space d → ℝ≥0∞) {A : Set (Space d)} {K : PolygonalTrace (Space d)}
    {coef Kmass : ℝ≥0∞} {O : Set (Space d)} (hnet : NetAttachesIn O w v r₀ r₁ A K coef Kmass)
    (hGO : G.trace ∩ (cbox v r₁ \ obox v r₀) ⊆ O) :
    SurgeryOut G v r₀ r₁ A K.trace w (coef *
      ∫⁻ x in G.trace ∩ (cbox v r₁ \ obox v r₀), w x ∂(Measure.hausdorffMeasure 1) + Kmass) := by
  classical
  by_cases hmeet : (G.trace ∩ obox v r₀).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hmeet
    have hGdiff : G.trace \ obox v r₀ = G.trace := by
      ext y
      refine ⟨fun h => h.1, fun hy => ⟨hy, fun h => ?_⟩⟩
      have : y ∈ G.trace ∩ obox v r₀ := ⟨hy, h⟩
      rw [hmeet] at this
      exact this
    refine ⟨G, PolygonalTrace.empty, hG, fun S _ hS _ => hS.trans (fun _ h => h.1), ?_,
      Or.inl ⟨hmeet, rfl⟩, ?_, ?_⟩
    · rw [hGdiff]; exact subset_union_left
    · rw [PolygonalTrace.trace_empty]; exact empty_subset _
    · simp [PolygonalTrace.mass, PolygonalTrace.trace_empty]
  set Y' := G.trace \ obox v r₀ with hY'
  let 𝒞 : Set (Set (Space d)) := {C | ∃ x ∈ Y', C = connectedComponentIn Y' x ∧ ¬ C ⊆ obox v r₁}
  let piece : Fin G.edgeCount × Fin d × Bool → Set (Space d) := exteriorEdgePiece G v r₀
  have hunion : Y' = ⋃ u, piece u := (union_exteriorEdgePiece G v r₀).symm
  have hfin : 𝒞.Finite := by
    apply (finite_range (fun u => if h : (piece u).Nonempty then
      connectedComponentIn Y' h.some else ∅)).subset
    rintro C ⟨x, hx, rfl, _⟩
    have hx' : x ∈ ⋃ u, piece u := hunion ▸ hx
    obtain ⟨u, hu⟩ := mem_iUnion.mp hx'
    refine ⟨u, ?_⟩
    have hne : (piece u).Nonempty := ⟨x, hu⟩
    simp only [hne, ↓reduceDIte]
    have hsub : piece u ⊆ connectedComponentIn Y' x :=
      (convex_exteriorEdgePiece G v r₀ u).isPreconnected.subset_connectedComponentIn hu
        (hunion ▸ subset_iUnion piece u)
    exact (connectedComponentIn_eq (hsub hne.some_mem)).symm
  have : Finite 𝒞 := hfin.to_subtype
  have hdata : ∀ c : 𝒞, ∃ Ctr P : PolygonalTrace (Space d),
      Ctr.trace = c.1 ∧ P.trace ⊆ c.1 ∧ IsBandCrossing v r₀ r₁ P := by
    rintro ⟨C, x, hx, rfl, hout⟩
    exact exists_component_trace_and_arm G hG v hr hmeet hx hout
  choose Ctr P hCtr hP hcross using hdata
  have hcsub : ∀ c : 𝒞, c.1 ⊆ Y' := by
    rintro ⟨C, x, hx, rfl, _⟩
    exact connectedComponentIn_subset _ _
  have hcpre : ∀ c : 𝒞, IsPreconnected c.1 := by
    rintro ⟨C, x, hx, rfl, _⟩
    exact isPreconnected_connectedComponentIn
  have hdisj : Pairwise (Function.onFun Disjoint fun c : 𝒞 => c.1) := by
    rintro ⟨C₁, x₁, hx₁, rfl, _⟩ ⟨C₂, x₂, hx₂, rfl, _⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    apply Subtype.ext
    exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm
  -- enumerate the arms and take the net
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒞
  obtain ⟨N, hNc, hKN, hNA, hNP, hNm⟩ :=
    hnet.2.2 k (fun j => P (e.symm j)) (fun j => hcross _)
      (fun j => fun y hy => hGO ⟨(hcsub _ (hP _ hy)).1, (hcross _).2.1 hy⟩)
  have hNP' : ∀ c, (N.trace ∩ (P c).trace).Nonempty := by
    intro c
    have h := hNP (e c)
    simpa only [Equiv.symm_apply_apply] using h
  let G' : PolygonalTrace (Space d) := (PolygonalTrace.iUnionFamily Ctr).append N
  have hG'tr : G'.trace = (⋃ c : 𝒞, c.1) ∪ N.trace := by
    simp only [G', PolygonalTrace.trace_append, PolygonalTrace.trace_iUnionFamily, hCtr]
  obtain ⟨k₀, hk₀⟩ := hnet.1.nonempty
  refine ⟨G', N, ?_, ?_, ?_, Or.inr ?_, hNA, ?_⟩
  · -- connectedness: every retained component meets the net
    let s : Option 𝒞 → Set (Space d) := fun o => match o with
      | none => N.trace
      | some c => c.1 ∪ N.trace
    have hs : G'.trace = ⋃ o, s o := by
      rw [hG'tr]
      ext y
      simp only [mem_union, mem_iUnion, Option.exists, s]
      constructor
      · rintro (⟨c, hc⟩ | hN)
        · exact Or.inr ⟨c, Or.inl hc⟩
        · exact Or.inl hN
      · rintro (hN | ⟨c, hc | hN⟩)
        · exact Or.inr hN
        · exact Or.inl ⟨c, hc⟩
        · exact Or.inr hN
    have hspre : ∀ o, IsPreconnected (s o) := by
      rintro (_ | c)
      · exact hNc.isPreconnected
      · obtain ⟨y, hyN, hyP⟩ := hNP' c
        exact (hcpre c).union' ⟨y, hP c hyP, hyN⟩ hNc.isPreconnected
    have hinter : (⋂ o, s o).Nonempty := by
      refine ⟨k₀, mem_iInter.mpr ?_⟩
      rintro (_ | c)
      · exact hKN hk₀
      · exact Or.inr (hKN hk₀)
    rw [hs]
    exact ⟨hinter.mono (iInter_subset _ none) |>.mono (subset_iUnion s none),
      isPreconnected_iUnion hinter hspre⟩
  · intro S hSpre hSsub hSout
    obtain ⟨x, hxS, hxout⟩ := not_subset.mp hSout
    have hxY : x ∈ Y' := hSsub hxS
    have hmem : connectedComponentIn Y' x ∈ 𝒞 :=
      ⟨x, hxY, rfl, fun h => hxout (h (mem_connectedComponentIn hxY))⟩
    have hSC : S ⊆ connectedComponentIn Y' x :=
      hSpre.subset_connectedComponentIn hxS hSsub
    rw [hG'tr]
    exact hSC.trans ((subset_iUnion (fun c : 𝒞 => c.1) ⟨_, hmem⟩).trans subset_union_left)
  · rw [hG'tr]
    rintro y (hy | hy)
    · obtain ⟨c, hc⟩ := mem_iUnion.mp hy
      exact Or.inl (hcsub c hc)
    · exact Or.inr hy
  · rw [hG'tr]; exact hKN.trans subset_union_right
  · -- the mass of the net
    have hPmeas : ∀ c, MeasurableSet (P c).trace := fun c => (P c).measurableSet_trace
    have hPdisj : Pairwise (Function.onFun Disjoint fun c => (P c).trace) := by
      intro c₁ c₂ hne
      exact (hdisj hne).mono (hP c₁) (hP c₂)
    have hPband : (⋃ c, (P c).trace) ⊆ G.trace ∩ (cbox v r₁ \ obox v r₀) := by
      refine iUnion_subset fun c => subset_inter ?_ (hcross c).2.1
      exact (hP c).trans ((hcsub c).trans (fun _ h => h.1))
    have : Fintype 𝒞 := Fintype.ofFinite 𝒞
    have hsum : ∑ j, (P (e.symm j)).mass w =
        ∫⁻ x in ⋃ c, (P c).trace, w x ∂(Measure.hausdorffMeasure 1) := by
      rw [lintegral_iUnion hPmeas hPdisj, tsum_fintype]
      exact Equiv.sum_comp e.symm (fun c => (P c).mass w)
    refine hNm.trans (add_le_add ?_ le_rfl)
    rw [hsum]
    exact mul_le_mul_right (lintegral_mono_set hPband) _

variable {d : ℕ}

/-- **§8's orthant net clause gives `NetAttachesIn`.** If a connected core in `A` has, for every finite family of
§8 curves, a connected net in `A` containing it, meeting every curve, of mass `≤ coef · Σ D-lengths +
Kmass`, then it has the net form consumed by §9's surgery (`NetAttaches`) for polygonal arms. -/
theorem netAttachesIn_of_s08 (D : ExtMetric (Space d)) {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    (hD : ∀ a b, D (a, b) ≤ ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ φ univ a b))
    {r₀ r₁ : ℝ} {O A : Set (Space d)} {core : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (hcore : IsConnected core.trace) (hcoreA : core.trace ⊆ A)
    (hnet : ∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, D.IsCurve (Parms j) 0 1 ∧
        D.len (Parms j) 0 1 ≠ ⊤ ∧ ContinuousOn (Parms j) (Icc 0 1) ∧
        MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁ ∩ O) ∧ (∀ i, |Parms j 0 i| ≤ r₀) ∧
        (∃ i, r₁ ≤ |Parms j 1 i|)) →
      ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ core.trace ⊆ net.trace ∧
        net.trace ⊆ A ∧ (∀ j, ∃ s ∈ Icc (0 : ℝ) 1, Parms j s ∈ net.trace) ∧
        net.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
          coef * ∑ j, D.len (Parms j) 0 1 + Kmass) :
    NetAttachesIn O (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) (0 : Space d) r₀ r₁ A core coef
      Kmass := by
  refine ⟨hcore, hcoreA, fun k P hP hPO => ?_⟩
  have hcurve := fun j => s08_curve_of_bandCrossing D hφ hD (hP j)
  choose Parm hPc hPl hPcont hPband hP0 hP1 hPP hPm using hcurve
  obtain ⟨net, hnc, hcn, hnA, hnP, hnm⟩ :=
    hnet k Parm fun j => ⟨hPc j, hPl j, hPcont j, fun s hs => ⟨hPband j hs, hPO j (hPP j hs)⟩, hP0 j,
      hP1 j⟩
  refine ⟨net, hnc, hcn, hnA, fun j => ?_, hnm.trans ?_⟩
  · obtain ⟨s, hs, hsn⟩ := hnP j
    exact ⟨Parm j s, hsn, hPP j hs⟩
  · gcongr with j
    exact hPm j

/-- **Translation of net data.** -/
theorem netAttachesIn_translate {wu : Space d → ℝ≥0∞} {ρ₀ ρ₁ : ℝ} {Ou Au : Set (Space d)}
    {Ku : PolygonalTrace (Space d)} {cu Kmu : ℝ≥0∞}
    (h : NetAttachesIn Ou wu (0 : Space d) ρ₀ ρ₁ Au Ku cu Kmu) (v : Space d) :
    NetAttachesIn ((fun x => v + x) '' Ou) (fun x => wu (-v + x)) v ρ₀ ρ₁ ((fun x => v + x) '' Au)
      (Ku.s09translate v) cu
      Kmu := by
  have hc : Continuous fun x : Space d => v + x := continuous_const.add continuous_id
  have hback : ∀ x : Space d, v + (-v + x) = x := fun x => by abel
  have hmass : ∀ A : PolygonalTrace (Space d), (A.s09translate v).mass (fun x => wu (-v + x)) =
      A.mass wu := by
    intro A
    rw [PolygonalTrace.mass_s09translate, PolygonalTrace.mass]
    congr 1
    funext y
    congr 1
    abel
  refine ⟨?_, ?_, fun k P hP hPO => ?_⟩
  · rw [PolygonalTrace.trace_s09translate]
    exact h.1.image _ hc.continuousOn
  · rw [PolygonalTrace.trace_s09translate]
    exact image_mono h.2.1
  · set Pu : Fin k → PolygonalTrace (Space d) := fun j => (P j).s09translate (-v) with hPudef
    have hPutr : ∀ j, (Pu j).trace = (fun x => -v + x) '' (P j).trace := fun j =>
      PolygonalTrace.trace_s09translate _ _
    have himg : ∀ j, (fun x => v + x) '' (Pu j).trace = (P j).trace := by
      intro j
      rw [hPutr, image_image]
      simp only [hback, image_id']
    have hmemPu : ∀ j, ∀ y ∈ (Pu j).trace, v + y ∈ (P j).trace := fun j y hy =>
      himg j ▸ mem_image_of_mem _ hy
    have hcross : ∀ j, IsBandCrossing (0 : Space d) ρ₀ ρ₁ (Pu j) := by
      intro j
      obtain ⟨hPc, hPband, ⟨a, haP, ha⟩, ⟨b, hbP, hb⟩⟩ := hP j
      have hmem : ∀ x ∈ (P j).trace, -v + x ∈ (Pu j).trace := fun x hx => by
        rw [hPutr]; exact mem_image_of_mem _ hx
      refine ⟨?_, fun y hy => ?_, ⟨-v + a, hmem a haP, ?_, ?_⟩, ⟨-v + b, hmem b hbP, ?_, ?_⟩⟩
      · rw [hPutr]
        exact hPc.image _ (continuous_const.add continuous_id).continuousOn
      · have hb' := hPband (hmemPu j y hy)
        exact ⟨(add_mem_cbox_iff v y ρ₁).1 hb'.1, fun h' => hb'.2 ((add_mem_obox_iff v y ρ₀).2 h')⟩
      · rw [← add_mem_cbox_iff v, hback]; exact ha.1
      · rw [← add_mem_obox_iff v, hback]; exact ha.2
      · rw [← add_mem_cbox_iff v, hback]; exact hb.1
      · rw [← add_mem_obox_iff v, hback]; exact hb.2
    have hPuO : ∀ j, (Pu j).trace ⊆ Ou := by
      intro j y hy
      obtain ⟨u, hu, hvu⟩ := hPO j (hmemPu j y hy)
      have huy : u = y := add_left_cancel hvu
      exact huy ▸ hu
    obtain ⟨Nu, hNc, hKN, hNA, hNP, hNm⟩ := h.2.2 k Pu hcross hPuO
    refine ⟨Nu.s09translate v, ?_, ?_, ?_, fun j => ?_, ?_⟩
    · rw [PolygonalTrace.trace_s09translate]
      exact hNc.image _ hc.continuousOn
    · rw [PolygonalTrace.trace_s09translate, PolygonalTrace.trace_s09translate]
      exact image_mono hKN
    · rw [PolygonalTrace.trace_s09translate]
      exact image_mono hNA
    · obtain ⟨y, hyN, hyP⟩ := hNP j
      refine ⟨v + y, ?_, hmemPu j y hyP⟩
      rw [PolygonalTrace.trace_s09translate]
      exact mem_image_of_mem _ hyN
    · rw [hmass Nu]
      refine hNm.trans (le_of_eq ?_)
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : (P j).mass (fun x => wu (-v + x)) = ((Pu j).s09translate v).mass
          (fun x => wu (-v + x)) := by
        apply PolygonalTrace.mass_congr_trace
        rw [PolygonalTrace.trace_s09translate, himg]
      rw [heq, hmass]

/-- **SV-09.7, restoration of the Proposition 8.2 net.** -/
theorem netAttachesIn_of_unit (v : Space d) {r : ℝ} (hr : 0 < r) {ρ₀ ρ₁ : ℝ}
    {w wu : Space d → ℝ≥0∞} {Ou Au Wu : Set (Space d)} {Ku : PolygonalTrace (Space d)}
    {cu Kmu lo hi : ℝ≥0∞} (hunit : NetAttachesIn Ou wu v ρ₀ ρ₁ Au Ku cu Kmu)
    (hAW : Au ⊆ Wu) (hbandW : cbox v ρ₁ \ obox v ρ₀ ⊆ Wu)
    (hlo : ∀ y ∈ Wu, lo * wu y ≤ w (blockHomothety v r y))
    (hhi : ∀ y ∈ Wu, w (blockHomothety v r y) ≤ hi * wu y)
    (hlo0 : lo ≠ 0) (hlot : lo ≠ ⊤) (hhit : hi ≠ ⊤) :
    NetAttachesIn (blockHomothety v r '' Ou) w v (r * ρ₀) (r * ρ₁) (blockHomothety v r '' Au)
        (Ku.homothety v hr.ne')
        (cu * hi * lo⁻¹) (ENNReal.ofReal r * (hi * Kmu)) ∧
      (Ku.homothety v hr.ne').mass w ≤ ENNReal.ofReal r * (hi * Ku.mass wu) := by
  set φ := blockHomothety v r with hφ
  have hφc : Continuous φ := AffineMap.homothety_continuous v r
  have hupper : ∀ A : PolygonalTrace (Space d), A.trace ⊆ Wu →
      (A.homothety v hr.ne').mass w ≤ ENNReal.ofReal r * (hi * A.mass wu) := by
    intro A hA
    rw [PolygonalTrace.mass_homothety A v hr w]
    apply mul_le_mul_of_nonneg_left _ (zero_le)
    calc (∫⁻ y in A.trace, w (φ y) ∂(Measure.hausdorffMeasure 1))
        ≤ ∫⁻ y in A.trace, hi * wu y ∂(Measure.hausdorffMeasure 1) :=
          setLIntegral_mono' A.measurableSet_trace fun y hy => hhi y (hA hy)
      _ = hi * A.mass wu := lintegral_const_mul' hi _ hhit
  refine ⟨⟨?_, ?_, ?_⟩, hupper Ku ((hunit.2.1).trans hAW)⟩
  · rw [PolygonalTrace.trace_homothety]
    exact hunit.1.image _ hφc.continuousOn
  · rw [PolygonalTrace.trace_homothety]
    exact image_mono hunit.2.1
  · intro k P hP hPO
    have hPu := fun j => bandCrossing_homothety_inv v hr (hP j)
    set Pu : Fin k → PolygonalTrace (Space d) := fun j => (P j).homothety v (inv_ne_zero hr.ne')
      with hPudef
    have hψ : ∀ x, blockHomothety v r⁻¹ (blockHomothety v r x) = x := fun x => by
      have := blockHomothety_inv_apply v x (inv_ne_zero hr.ne')
      rwa [inv_inv] at this
    have hPuO : ∀ j, (Pu j).trace ⊆ Ou := by
      intro j y hy
      have hφy : blockHomothety v r y ∈ (P j).trace := (hPu j).2 ▸ mem_image_of_mem _ hy
      obtain ⟨u, hu, hφu⟩ := hPO j hφy
      have huy : u = y := by
        have h1 := congrArg (blockHomothety v r⁻¹) hφu
        rwa [hψ, hψ] at h1
      exact huy ▸ hu
    obtain ⟨Nu, hNc, hKN, hNA, hNP, hNm⟩ := hunit.2.2 k Pu (fun j => (hPu j).1) hPuO
    have hPlow : ∀ j, ENNReal.ofReal r * (lo * (Pu j).mass wu) ≤ (P j).mass w := by
      intro j
      have heq : (P j).mass w = ((Pu j).homothety v hr.ne').mass w := by
        apply PolygonalTrace.mass_congr_trace
        rw [PolygonalTrace.trace_homothety, (hPu j).2]
      rw [heq, PolygonalTrace.mass_homothety (Pu j) v hr w]
      apply mul_le_mul_of_nonneg_left _ zero_le
      calc lo * (Pu j).mass wu = ∫⁻ y in (Pu j).trace, lo * wu y ∂(Measure.hausdorffMeasure 1) :=
            (lintegral_const_mul' lo _ hlot).symm
        _ ≤ _ := setLIntegral_mono' (Pu j).measurableSet_trace fun y hy =>
            hlo y (hbandW ((hPu j).1.2.1 hy))
    refine ⟨Nu.homothety v hr.ne', ?_, ?_, ?_, ?_, ?_⟩
    · rw [PolygonalTrace.trace_homothety]
      exact hNc.image _ hφc.continuousOn
    · rw [PolygonalTrace.trace_homothety, PolygonalTrace.trace_homothety]
      exact image_mono hKN
    · rw [PolygonalTrace.trace_homothety]
      exact image_mono hNA
    · intro j
      obtain ⟨y, hyN, hyP⟩ := hNP j
      refine ⟨φ y, ?_, (hPu j).2 ▸ mem_image_of_mem φ hyP⟩
      rw [PolygonalTrace.trace_homothety]
      exact mem_image_of_mem φ hyN
    · have hr' : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
      calc (Nu.homothety v hr.ne').mass w
          ≤ ENNReal.ofReal r * (hi * Nu.mass wu) := hupper Nu (hNA.trans hAW)
        _ ≤ ENNReal.ofReal r * (hi * (cu * ∑ j, (Pu j).mass wu + Kmu)) := by
            gcongr
        _ = cu * hi * lo⁻¹ * ∑ j, ENNReal.ofReal r * (lo * (Pu j).mass wu) +
              ENNReal.ofReal r * (hi * Kmu) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            calc ENNReal.ofReal r * (hi * (cu * ∑ j, (Pu j).mass wu + Kmu))
                = ENNReal.ofReal r * (hi * (cu * ∑ j, (Pu j).mass wu)) * (lo⁻¹ * lo) +
                    ENNReal.ofReal r * (hi * Kmu) := by
                  rw [ENNReal.inv_mul_cancel hlo0 hlot, mul_one, mul_add, mul_add]
              _ = _ := by ring
        _ ≤ cu * hi * lo⁻¹ * ∑ j, (P j).mass w + ENNReal.ofReal r * (hi * Kmu) := by
            gcongr with j
            exact hPlow j

/-- **Affine restoration of net data** along `y ↦ v + r • y`. -/
theorem netAttachesIn_of_unit_affine (v : Space d) {r : ℝ} (hr : 0 < r) {ρ₀ ρ₁ : ℝ}
    {w wu : Space d → ℝ≥0∞} {Ou Au Wu : Set (Space d)} {Ku : PolygonalTrace (Space d)}
    {cu Kmu lo hi : ℝ≥0∞} (hunit : NetAttachesIn Ou wu (0 : Space d) ρ₀ ρ₁ Au Ku cu Kmu)
    (hAW : Au ⊆ Wu) (hbandW : cbox (0 : Space d) ρ₁ \ obox (0 : Space d) ρ₀ ⊆ Wu)
    (hlo : ∀ y ∈ Wu, lo * wu y ≤ w (v + r • y))
    (hhi : ∀ y ∈ Wu, w (v + r • y) ≤ hi * wu y)
    (hlo0 : lo ≠ 0) (hlot : lo ≠ ⊤) (hhit : hi ≠ ⊤) :
    NetAttachesIn (blockHomothety v r '' ((fun x => v + x) '' Ou)) w v (r * ρ₀) (r * ρ₁)
        (blockHomothety v r '' ((fun x => v + x) '' Au)) ((Ku.s09translate v).homothety v hr.ne')
        (cu * hi * lo⁻¹) (ENNReal.ofReal r * (hi * Kmu)) ∧
      ((Ku.s09translate v).homothety v hr.ne').mass w ≤ ENNReal.ofReal r * (hi * Ku.mass wu) := by
  have ht := netAttachesIn_translate hunit v
  have hhom : ∀ y : Space d, blockHomothety v r (v + y) = v + r • y := by
    intro y
    simp only [blockHomothety, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      add_sub_cancel_left]
    abel
  have hback : ∀ x : Space d, v + (-v + x) = x := fun x => by abel
  have hcond : ∀ x ∈ (fun x => v + x) '' Wu, -v + x ∈ Wu ∧ blockHomothety v r x = v + r • (-v + x) := by
    rintro x ⟨y, hy, rfl⟩
    have hy' : -v + (v + y) = y := by abel
    refine ⟨by rw [hy']; exact hy, ?_⟩
    rw [hhom, hy']
  have hres := netAttachesIn_of_unit v hr ht (image_mono hAW) (Wu := (fun x => v + x) '' Wu)
    (by
      intro x hx
      refine ⟨-v + x, hbandW ⟨?_, ?_⟩, hback x⟩
      · rw [← add_mem_cbox_iff v, hback]; exact hx.1
      · rw [← add_mem_obox_iff v, hback]; exact hx.2)
    (fun x hx => by rw [(hcond x hx).2]; exact hlo _ (hcond x hx).1)
    (fun x hx => by rw [(hcond x hx).2]; exact hhi _ (hcond x hx).1) hlo0 hlot hhit
  refine ⟨hres.1, hres.2.trans (le_of_eq ?_)⟩
  congr 2
  rw [PolygonalTrace.mass_s09translate, PolygonalTrace.mass]
  congr 1
  funext y
  congr 1
  abel

end PositiveQMetric

#print axioms PositiveQMetric.surgeryOut_of_netAttachesIn
#print axioms PositiveQMetric.netAttachesIn_of_s08
#print axioms PositiveQMetric.netAttachesIn_of_unit_affine
