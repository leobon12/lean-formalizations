import PositiveQMetric.S18.O1Asm3XDefs

/-!
# O1-CoreI, step A: step 2 with the insertion constants and the template's arm data exposed

The construction worker's `o1cfgPers_dataX` (`S18/O1CfgPersData.lean`, a verbatim re-run of `o1asm3T_dataX`) returns
`O1Asm3XOut` inside an existential, which hides the insertion tolerance `η₀ = 2·tol + κ`, the template's arm sets
(`K`, `A0`, `A1`, the insertion region `Ui`) and the class constants of its record. Lemma 13.23's insertion datum
(`o1insPLim`, O1-InsP) needs all of them. This file re-runs the SAME proof verbatim (landed files are never edited) and
only extends the conclusion: **`o1coreI_dataX`**.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-- **`o1asm3T_dataX` with the insertion constants and the template exposed**: the same construction (verbatim
proof); the data's comparison constants are `c*, C`, its insertion tolerance is `η₀ = 2·(c*·a'/16·c(r)) + κ`, the
template's record agrees with `K₀` on the class constants, its arm constraint is the shell `2 ≤ |·| ≤ 4` with end
sets `|·| = 2`, `|·| = 4`, and its insertion region is the shell `1/2 < |·| < 5`. -/
theorem o1coreI_dataX {p : Parameters} (K₀ : T18C7Consts) {c₁ cstar C : ℝ}
    (D E : Rule p) (c : ℝ → ℝ) (w : Space p.d) (r : ℝ) (h : Distribution p.d) (hr : 0 < r)
    (hcr : 0 < c r)
    (hreg : O1Asm3Reg (D (t18wlRec r w h)).toExtMetric (E (t18wlRec r w h)).toExtMetric cstar C)
    (M : O1PortMenu (E (t18wlRec r w h)).toExtMetric w r (cstar * K₀.a' / 16 * c r)
      (o1pContacts p D c c₁ K₀ w r h))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ K₀.rI * c r / 2) (hκ2 : κ ≤ cstar * K₀.a' * c r / 32)
    (B : O1FrameBundleT (D' := (D (t18wlRec r w h)).toExtMetric) M c₁ κ)
    (chs : ∀ δ₀ Tch : ℝ, 0 < δ₀ → 0 ≤ Tch → O1GeoCharts B.Fr δ₀ Tch) :
    ∃ Out : O1Asm3XOut K₀ D E c c₁ w r h B chs, Out.Dat.cstar = cstar ∧ Out.Dat.C = C ∧
      Out.Dat.η₀ = 2 * (cstar * K₀.a' / 16 * c r) + κ ∧
      Out.τ.1.ρc = K₀.ρc ∧ Out.τ.1.Hm = K₀.Hm ∧ Out.τ.1.αm = K₀.αm ∧ Out.τ.1.βm = K₀.βm ∧
      Out.τ.1.ℓm = K₀.ℓm ∧ Out.τ.1.ℓp = K₀.ℓp ∧
      Out.τ.2.1.K = {u | 2 ≤ cubicalRadius u ∧ cubicalRadius u ≤ 4} ∧
      Out.τ.2.1.A0 = {u | cubicalRadius u = 2} ∧ Out.τ.2.1.A1 = {u | cubicalRadius u = 4} ∧
      Out.τ.2.1.Ui = o1pShell (1 / 2) 5 := by
  classical
  have hd : 0 < p.d := o1asm3_dim_pos M
  have hr0 : r ≠ 0 := hr.ne'
  have hcs : 0 < cstar := hreg.comp.lower_pos
  have hCpos : 0 < C := lt_of_lt_of_le hcs hreg.comp.constants_le
  have ha'0 : 0 < K₀.a' := K₀.h_thr.1
  have hA'0 : 0 < K₀.A' := K₀.h_thr.2.2.1
  have hrI0 : 0 < K₀.rI := K₀.h_thr.2.2.2.1
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hEval : Continuous (E (t18wlRec r w h)).toExtMetric.val := hreg.Bval
  obtain ⟨hs0, hs1⟩ := M.hs
  -- the bundle's fields
  have hWo' : IsOpen B.Wr := B.hWo
  have hWsub' : B.Wr ⊆ t18o1Pt w r '' o1pShell 1 (2 - M.s) := B.hWsub
  have hWsub12 : B.Wr ⊆ t18o1Pt w r '' o1pShell 1 2 := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hWsub' hx
    exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
  have hTW : B.Fr.T ⊆ B.Wr := B.hT
  have hTeq := B.T_eq
  have hTcoreStub := B.Tcore_stub
  have hcutCore := B.cutCore
  have hattRoute := B.attRoute
  have hNetW := B.Net_Wr
  have hnetRoutes := B.netRoutes
  have hTcore_c := B.Tcore_compact
  have hTcoreTc := B.Tcore_Tc
  have hcoreRoutes := B.coreRoutes
  have hatt := B.att_core
  have hattLen0 := B.attLen_nonneg
  have hattSum := B.attLen_sum
  have hNetc := B.Net_compact
  have hNetCore := B.Net_core
  have hcp := B.hcp
  have haWall := B.haWall
  have ha' := B.ha'
  have hstub := B.hstub
  have hTc := B.hTc
  have hLc := B.hLc
  have hLF := B.hLF
  -- the numbers
  have htol0 : 0 ≤ cstar * K₀.a' / 16 * c r := by positivity
  set A : ℝ := K₀.A' * c r with hAdef
  have hA0 : 0 < A := mul_pos hA'0 hcr
  set LT : ℝ := max (max B.LTc B.LTn) 0 with hLTdef
  have hLT0 : 0 ≤ LT := le_max_right _ _
  have hLTc : B.LTc ≤ LT := (le_max_left _ _).trans (le_max_left _ _)
  have hLTn : B.LTn ≤ LT := (le_max_right _ _).trans (le_max_left _ _)
  have hP0 : 0 < cstar * K₀.a' * c r := by positivity
  set lam : ℝ := min (1 / 2) (cstar * K₀.a' * c r / (16 * (LT + 1))) with hlamdef
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlamLT : lam * LT ≤ cstar * K₀.a' * c r / 16 :=
    o1asm3_num_lamLT hlam0 hLT0 (min_le_right _ _)
  set Bw : ℝ := 1 + 2 * A / B.aWall with hBwdef
  have hB1 : 1 ≤ Bw := by
    have : 0 ≤ 2 * A / B.aWall := by positivity
    linarith
  have hwall : 2 * A < Bw * B.aWall := by
    rw [hBwdef, add_mul, div_mul_cancel₀ _ haWall.ne']
    linarith
  have hne : (Finset.univ : Finset (Fin M.n)).Nonempty := ⟨⟨0, M.hn⟩, Finset.mem_univ _⟩
  set g : ℝ := Finset.univ.inf' hne (fun R => B.cprime * B.a' R - B.Fr.cutLen R) with hgdef
  have hg0 : 0 < g := (Finset.lt_inf'_iff hne).mpr fun R _ => by linarith [(ha' R).2]
  have hgR : ∀ R, g ≤ B.cprime * B.a' R - B.Fr.cutLen R := fun R => Finset.inf'_le _ (Finset.mem_univ R)
  set m : ℝ := Finset.univ.inf' hne B.a' with hmdef
  have hm0 : 0 < m := (Finset.lt_inf'_iff hne).mpr fun R _ => (ha' R).1
  have hmR : ∀ R, m ≤ B.a' R := fun R => Finset.inf'_le _ (Finset.mem_univ R)
  set δ : ℝ := min (K₀.rI * c r / (8 * ((M.n : ℝ) + 1))) (lam * g / (4 * Bw)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ K₀.rI * c r / (8 * ((M.n : ℝ) + 1)) := min_le_left _ _
  have hδ2 : δ ≤ lam * g / (4 * Bw) := min_le_right _ _
  set Tch : ℝ := C * A / lam + 1 with hTchdef
  have hTch0 : 0 ≤ Tch := by positivity
  have hδh : 0 < δ / 2 := by positivity
  set Ch := chs (δ / 2) Tch hδh hTch0 with hChdef
  -- the regions of the profile
  have hqc : Continuous B.Fr.q := B.Fr.continuous_q
  have hLqW : {y | B.Fr.q y ≤ B.Fr.r₃} ⊆ B.Wr := B.hLW
  have hρ0 : B.Fr.r₀ < o1geoρ B.Fr := by simp only [o1geoρ]; linarith [B.Fr.h₀₁]
  have hslabc : ∀ R s, IsClosed (o1geoSlab B.Fr R s) := fun R s =>
    isClosed_Icc.preimage (continuous_cutCoordOf B.Fr.cut R s)
  have hTcT : B.Tc ⊆ B.Fr.T := by rw [hTeq]; exact subset_union_left
  have hTcoreT : B.Tcore ⊆ B.Fr.T := hTcoreTc.trans hTcT
  have hcore_q : ∀ y ∈ B.Tcore, B.Fr.q y < B.Fr.r₀ := by
    intro y hy
    rcases B.Fr.T_cover (hTcoreT hy) with h' | h'
    · exact h'
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h'
      exact absurd hi (disjoint_left.mp (hTcoreStub i) hy)
  -- the closed neighbourhood `V` of the stubs and the network, off the core
  set S0 : Set (Space p.d) := (⋃ i, B.Fr.stub i) ∪ B.Net with hS0def
  have hS0c : IsCompact S0 := (isCompact_iUnion fun i => B.Fr.stub_compact i).union hNetc
  have hS0sub : S0 ⊆ B.Wr ∩ B.Tcoreᶜ := by
    rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hTW (B.Fr.stub_T i hi), fun hc => disjoint_left.mp (hTcoreStub i) hc hi⟩
    · exact ⟨hNetW hx, fun hc => disjoint_left.mp hNetCore hx hc⟩
  obtain ⟨εV, hεV, hVsub⟩ := hS0c.exists_cthickening_subset_open
    (hWo'.inter hTcore_c.isClosed.isOpen_compl) hS0sub
  set V : Set (Space p.d) := cthickening εV S0 with hVdef
  have hVc : IsCompact V := hS0c.cthickening
  have hVcl : IsClosed V := isClosed_cthickening
  have hVW : V ⊆ B.Wr := fun x hx => (hVsub hx).1
  have hVcore : Disjoint V B.Tcore := Set.disjoint_left.mpr fun x hx hc => (hVsub hx).2 hc
  have hS0V : S0 ⊆ V := self_subset_cthickening S0
  have hVint : S0 ⊆ interior V :=
    (self_subset_thickening hεV S0).trans (thickening_subset_interior_cthickening εV S0)
  -- the discount region, off `V`
  set N : Set (Space p.d) := B.Wr ∩ {y | B.Fr.q y < B.Fr.r₀} ∩ Vᶜ ∩
    ⋂ R, ⋂ s, (Ch.holeC R s ∪ (o1geoSlab B.Fr R s)ᶜ) with hNdef
  have hN : IsOpen N := ((hWo'.inter (isOpen_lt hqc continuous_const)).inter
    hVcl.isOpen_compl).inter (isOpen_iInter_of_finite fun R =>
      isOpen_iInter_of_finite fun s => (Ch.holeC_open R s).union (hslabc R s).isOpen_compl)
  have hTN : B.Tcore ⊆ N := by
    intro y hy
    refine ⟨⟨⟨hTW (hTcoreT hy), hcore_q y hy⟩, fun hyV => disjoint_left.mp hVcore hyV hy⟩,
      mem_iInter.mpr fun R => mem_iInter.mpr fun s => ?_⟩
    by_cases hs : y ∈ o1geoSlab B.Fr R s
    · exact Or.inl (Ch.T_holeC R s ⟨hTcoreT hy, hs⟩)
    · exact Or.inr hs
  set Sset : Set (Space p.d) :=
    (({y | B.Fr.q y ≤ B.Fr.r₃} ∩ {y | B.Fr.q y ∈ Icc B.Fr.r₁ B.Fr.r₂}) \ (⋃ i, Ch.holeL i)) ∪
      ⋃ R, ⋃ s, (({y | B.Fr.q y ≤ B.Fr.r₃} ∩ o1geoSlab B.Fr R s) \ Ch.holeC R s) with hSsetdef
  have hSset : IsCompact Sset :=
    ((hLc.inter_right (isClosed_Icc.preimage hqc)).diff (isOpen_iUnion Ch.holeL_open)).union
      (isCompact_iUnion fun R => isCompact_iUnion fun s =>
        (hLc.inter_right (hslabc R s)).diff (Ch.holeC_open R s))
  have hSL : Sset ⊆ {y | B.Fr.q y ≤ B.Fr.r₃} := by
    rintro x (hx | hx)
    · exact hx.1.1
    · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hR
      exact hs.1.1
  set Fset : Set (Space p.d) := B.Fr.T ∪ ⋃ i, (M.Fa i).carrier with hFsetdef
  have hFset : IsClosed Fset :=
    hTc.isClosed.union (isClosed_iUnion_of_finite fun i => ((M.Fa i).isCompact hEval).isClosed)
  have hSF : Disjoint Sset Fset := by
    rw [Set.disjoint_left]
    intro x hxS hxF
    rcases hxF with hxT | hxA
    · rcases hxS with hx | hx
      · rcases B.Fr.T_cover hxT with h' | h'
        · have h1 : B.Fr.r₁ ≤ B.Fr.q x := hx.1.2.1
          have h0 : B.Fr.q x < B.Fr.r₀ := h'
          linarith [B.Fr.h₀₁]
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h'
          have h1 : B.Fr.r₁ ≤ B.Fr.q x := hx.1.2.1
          exact hx.2 (mem_iUnion.mpr ⟨i, Ch.stub_holeL i ⟨hi, show o1geoρ B.Fr ≤ B.Fr.q x by
            simp only [o1geoρ]; linarith [B.Fr.h₀₁]⟩⟩)
      · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
        obtain ⟨s, hs⟩ := mem_iUnion.mp hR
        exact hs.2 (Ch.T_holeC R s ⟨hxT, hs.1.2⟩)
    · exact disjoint_left.mp hLF (hSL hxS) hxA
  have hNS : N ∩ Sset ⊆ (∅ : Set (Space p.d)) := by
    rintro x ⟨hxN, hx | hx⟩
    · have h1 : B.Fr.r₁ ≤ B.Fr.q x := hx.1.2.1
      have h2 : B.Fr.q x < B.Fr.r₀ := hxN.1.1.2
      linarith [B.Fr.h₀₁]
    · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hR
      rcases mem_iInter.mp (mem_iInter.mp hxN.2 R) s with h' | h'
      · exact hs.2 h'
      · exact h' hs.1.2
  -- Proposition 13.19's profile
  obtain ⟨w₀, χ, f, G, J', K, -, -, hfs, -, -, -, hfc, hfO, hGo, hTG, -, -, -, hKc, hKN, hKC, hKO,
      -, -, -, -, -, -, -, hwb, hwG, hwF, hwout, hwS, hfK⟩ :=
    s16_exists_signed_profile (O := B.Wr) (F := Fset) (S := Sset) (T := B.Tcore) (N := N) (H := ∅)
      (C := {y | B.Fr.q y < B.Fr.r₀}) hWo' hFset hSset (fun x hx => hLqW (hSL hx)) hSF hTcore_c hN hTN
      (fun y hy => hy.1.1.1) (fun y hy => hy.1.1.2) hNS hξ hlam0 hlam1 hB1
  -- the buffer sets: the enlarged leaf constraints and `V`
  have hleafKc : ∀ i, IsCompact (o1asm3XLeafK B.Fr V i) := fun i =>
    o1asm3X_leafK_compact B.Fr V hVcl i
  have hleafKW : ∀ i, o1asm3XLeafK B.Fr V i ⊆ B.Wr := fun i x hx => (B.Fr.cut.gate_buffer i hx.1).1
  have hleafKN : ∀ i, Disjoint (o1asm3XLeafK B.Fr V i) N := by
    intro i
    rw [Set.disjoint_left]
    rintro x ⟨-, hx | hx⟩ hxN
    · have h2 : B.Fr.q x < B.Fr.r₀ := hxN.1.1.2
      have h1 : B.Fr.r₀ ≤ B.Fr.q x := hx
      linarith
    · exact hxN.1.2 hx
  have hgeoK : ∀ i, o1geoLeafK B.Fr i ⊆ o1asm3XLeafK B.Fr V i :=
    o1asm3X_geoLeafK_sub B.Fr V fun i _ hx => hS0V (Or.inl (mem_iUnion.mpr ⟨i, hx⟩))
  set Lb : ℕ → Set (Space p.d) := fun k =>
    if hk : k < M.n then o1asm3XLeafK B.Fr V ⟨k, hk⟩
    else if k = M.n then (⋃ i, o1asm3XLeafK B.Fr V i) ∪ V else ∅ with hLbdef
  have hLbi : ∀ i : Fin M.n, Lb i.val = o1asm3XLeafK B.Fr V i := fun i => by
    simp only [hLbdef, i.isLt, ↓reduceDIte, Fin.eta]
  have hLbn : Lb M.n = (⋃ i, o1asm3XLeafK B.Fr V i) ∪ V := by
    simp only [hLbdef, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  have hLbe : ∀ k, M.n + 1 ≤ k → Lb k = ∅ := fun k hk => by
    have h1 : ¬ k < M.n := by omega
    have h2 : k ≠ M.n := by omega
    simp only [hLbdef, h1, h2, ↓reduceDIte, ↓reduceIte]
  have hLbc : ∀ k, IsCompact (Lb k) := by
    intro k
    simp only [hLbdef]
    split_ifs
    · exact hleafKc _
    · exact (isCompact_iUnion hleafKc).union hVc
    · exact isCompact_empty
  have hLbW : ∀ k, Lb k ⊆ B.Wr := by
    intro k
    simp only [hLbdef]
    split_ifs
    · exact hleafKW _
    · exact union_subset (iUnion_subset hleafKW) hVW
    · exact empty_subset _
  have hLbK : ∀ k, Disjoint (Lb k) K := by
    intro k
    simp only [hLbdef]
    split_ifs
    · exact (hleafKN _).mono_right hKN
    · refine Disjoint.mono_right hKN ?_
      rw [Set.disjoint_union_left]
      exact ⟨disjoint_iUnion_left.mpr hleafKN,
        Set.disjoint_left.mpr fun x hx hxN => hxN.1.2 hx⟩
    · exact empty_disjoint _
  -- the template
  set b' : ℝ := lam * m / (2 * c r) with hb'def
  have hb' : 0 < b' := by positivity
  set rG : ℝ := (2 * δ + LT + 1) / c r with hrGdef
  have hrG : 0 < rG := by positivity
  let Fc : C(Space p.d, ℝ) := ⟨f, hfs.continuous⟩
  obtain ⟨ε, hε, Λ, hbnd⟩ := o1asm3_tpl_bnd K₀ hb' hrG w Fc B.Wr K Lb hd hr hfs hfc hWo' hs0 hWsub'
    hfO hKc hKO (fun x hx => hfK hx) (M.n + 1) hLbc hLbe hLbK
  set τ := o1asm3Tpl K₀ b' rG hb' hrG w r Fc B.Wr K ε Lb with hτ
  have hfF : ∀ x, (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.f x = f x := fun x =>
    o1asm3_tpl_f K₀ hb' hrG w Fc B.Wr K ε Lb hr0 x
  have hBpl : B.Wr ⊆ t18o1Pt w r '' τ.2.1.B := o1asm3_tpl_B K₀ hb' hrG w Fc B.Wr K ε Lb hr0 hWsub12
  have hbufpl : ∀ k, Lb k ⊆ t18o1Pt w r '' τ.2.1.buffers k :=
    o1asm3_tpl_buffers K₀ hb' hrG w Fc B.Wr K ε Lb hr0 hε hWsub12 hLbW
  -- the weight
  let wt : Space p.d → ℝ := fun z => Real.exp (-p.ξ.1 * (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.f z)
  have hwAcc : ∀ z ∈ t18o1Pt w r '' o1pShell (2 - M.s) 5, wt z ≤ 1 := by
    intro z hz
    have hzW : z ∉ B.Wr := by
      obtain ⟨u, hu, rfl⟩ := hz
      intro hzW
      have := o1asm3_mem_preimage_image hr0 (hWsub' hzW)
      linarith [hu.1, this.2]
    show Real.exp _ ≤ 1
    rw [hfF, hwout z hzW]
  have hwtF : ∀ z ∈ Fset, wt z ≤ 1 := fun z hz => by
    show Real.exp _ ≤ 1
    rw [hfF]
    exact hwF z hz
  have hUi : ∀ {lo : ℝ}, 1 / 2 ≤ lo → ∀ {hi : ℝ}, hi ≤ 5 →
      t18o1Pt w r '' o1pShell lo hi ⊆ t18o1Pt w r '' o1pShell (1 / 2) 5 := fun {lo} hlo {hi} hhi =>
    image_mono fun u (hu : lo < cubicalRadius u ∧ cubicalRadius u < hi) =>
      (⟨by linarith [hu.1], by linarith [hu.2]⟩ : (1 / 2 : ℝ) < cubicalRadius u ∧ cubicalRadius u < 5)
  have hAccUi := hUi (lo := 2 - M.s) (by linarith) (hi := 5) le_rfl
  have hArcUi : ∀ i, (M.Fa i).carrier ⊆ t18o1Pt w r '' o1pShell (1 / 2) 5 := fun i =>
    (M.hcollar i).trans (hUi (by norm_num) le_rfl)
  have hTUi : B.Fr.T ⊆ t18o1Pt w r '' o1pShell (1 / 2) 5 :=
    hTW.trans (hWsub'.trans (hUi (by norm_num) (by linarith)))
  -- the insertion's side routes
  set η₀ : ℝ := 2 * (cstar * K₀.a' / 16 * c r) + κ with hη₀def
  have hside : ∀ (i : Fin M.n) (x : Space p.d),
      internalEDist ((E (t18wlRec r w h)).toExtMetric.pt '' (t18o1Pt w r '' o1pShell (2 - M.s) 5))
        ((E (t18wlRec r w h)).toExtMetric.pt x)
        ((E (t18wlRec r w h)).toExtMetric.pt ((M.Fa i).curve 0)) <
        ENNReal.ofReal (cstar * K₀.a' / 16 * c r) →
      ∃ γ : Path ((E (t18wlRec r w h)).toExtMetric.pt x) ((E (t18wlRec r w h)).toExtMetric.pt (B.att i)),
        pathLength γ ≠ ∞ ∧
        HigherDimLQGMetric.pathWeightedLength (wt ∘ (E (t18wlRec r w h)).toExtMetric.val) γ ≤
          ENNReal.ofReal η₀ ∧
        ∀ t, (E (t18wlRec r w h)).toExtMetric.val (γ t) ∈ t18o1Pt w r '' o1pShell (1 / 2) 5 := by
    intro i x hx
    obtain ⟨P, hPT, hPlen⟩ := hattRoute i
    obtain ⟨γ, h1, h2, h3⟩ := o1asm3_side htol0 (hattLen0 i) hwAcc
      (fun z hz => hwtF z (Or.inr (mem_iUnion.mpr ⟨i, hz⟩))) (fun z hz => hwtF z (Or.inl hz))
      hAccUi (hArcUi i) hTUi hx (M.Fa i).isCurve rfl (M.hp i) (fun t ht => ⟨t, ht, rfl⟩) (M.hlen i)
      P hPT hPlen
    refine ⟨γ, h1, h2.trans (ENNReal.ofReal_le_ofReal ?_), h3⟩
    have := Finset.single_le_sum (fun j _ => hattLen0 j) (Finset.mem_univ i)
    linarith
  -- the reserves
  have hinsres : (2 * η₀ + lam * LT) / cstar < K₀.a' * c r / 2 :=
    o1asm3_num_insres hcs hη₀def hκ2 hlamLT hP0
  have hshort : ∀ R, 2 * Bw * δ + lam * (B.Fr.cutLen R + 2 * 0) < B.cprime * lam * B.a' R := fun R =>
    o1asm3_num_short (by linarith) hlam0 hg0 hδ2 (hgR R)
  have hthr : ∀ R, b' * c r < lam * B.a' R := fun R => o1asm3_num_thr hlam0 hm0 (hmR R) hcr
  have hinact : (∑ i, (2 * δ + B.Fr.stubLen i)) < K₀.rI * c r :=
    o1asm3_num_inact B.Fr.stubLen hδ0 hδ1 hstub hκ1
  have hgen : 2 * δ + LT < rG * c r := by
    rw [hrGdef, div_mul_cancel₀ _ hcr.ne']
    linarith
  have hother : ∀ (m' : ℕ) (i : Fin m'),
      Disjoint (t18o1Pt w r '' {u : Space p.d | K₀.wm < cubicalRadius u})
        (t18o1Pt w r '' (t18o1Pt w r ⁻¹' B.Wr)) := by
    intro m' i
    rw [Set.disjoint_left]
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have hv' : t18o1Pt w r v ∈ B.Wr := hv
    rw [hvu] at hv'
    have h1 := o1asm3_mem_preimage_image hr0 (hWsub' hv')
    have h8 := K₀.wm_ge
    have hu' : K₀.wm < cubicalRadius u := hu
    linarith [h1.2]
  have hBsub : ∀ {S : Set (Space p.d)}, S ⊆ B.Wr →
      S ⊆ (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.B := fun hS => hS.trans hBpl
  -- the construction data
  let Dat : O1Asm3XGeo D E r w (o1certPlaceC7S p.ξ.1 c c₁ τ w r) h B.Fr Ch :=
    { cstar := cstar
      C := C
      ξ := p.ξ.1
      G := G
      Net := B.Net
      Col := B.Wr
      Z := K
      LT := LT
      leafIndex := fun i => i.val
      genIndex := M.n
      lamM := lam
      lamP := lam
      BM := Bw
      BP := Bw
      aW := B.aWall
      ε₀ := K₀.rI * c r
      cprime := B.cprime
      rRest := rG * c r
      δ := δ
      ηcut := 0
      η₀ := η₀
      eligible := o1pContacts p D c c₁ K₀ w r h
      hcomp := hreg.comp
      hcstar := hcs
      hDval := hreg.Aval
      hLc := hLc
      hLUW := fun x hx => ⟨B.hLW hx, B.hLW hx⟩
      hLB := hBsub hLqW
      hgateB := fun i => hBsub fun x hx => (B.Fr.cut.gate_buffer i hx).1
      hotherW := fun m' i => hother m' i
      hotherU := fun m' i => hother m' i
      hb0 := by show 0 ≤ b' * c r; positivity
      hcut := fun R j k => by
        obtain ⟨Q, hQ, hQl⟩ := hcutCore R j k
        exact ⟨Q, fun t => ⟨hTG (hQ t), hTW (hTcoreT (hQ t))⟩, hQl⟩
      hLT := hLT0
      hNetRoutes := fun i j x hx y hy => by
        obtain ⟨γ, h1, h2⟩ := hnetRoutes i j x hx y hy
        exact ⟨γ, h1, h2.trans (ENNReal.ofReal_le_ofReal hLTn)⟩
      hbufL := fun i => by
        have := hbufpl i.val
        rw [hLbi i] at this
        exact (hgeoK i).trans this
      hbufG := fun i => by
        have := hbufpl M.n
        rw [hLbn] at this
        exact fun x hx => this (Or.inl (mem_iUnion.mpr ⟨i, hgeoK i hx⟩))
      hNetG := by
        have := hbufpl M.n
        rw [hLbn] at this
        exact fun x hx => this (Or.inr (hS0V (Or.inr hx)))
      hw := rfl
      hfc := (t18o1PlaceF τ.2.1 w r).continuous
      hcol := fun x hx => by
        rw [hfF]
        by_contra hne
        exact hx (hfO (subset_tsupport f hne))
      hZc := hKc
      hZpos := fun x hx => by
        rw [hfF] at hx
        exact hfK hx
      hZsub := fun x hx => Or.inl (le_of_lt (lt_trans (hKC hx) hρ0))
      hwlow := fun x => by rw [hfF]; exact (hwb x).1
      hwup := fun x => by rw [hfF]; exact (hwb x).2
      hwG := fun x hx => by rw [hfF, hwG x hx]
      hwOut := fun x hq3 hhole hq1 hq2 => by
        rw [hfF, hwS x ⟨Or.inl ⟨⟨hq3, hq1, hq2⟩, hhole⟩, notMem_empty x⟩]
      hwCut := fun R s x hq3 hhole hslab => by
        rw [hfF, hwS x ⟨Or.inr (mem_iUnion.mpr ⟨R, mem_iUnion.mpr ⟨s, ⟨⟨hq3, hslab⟩, hhole⟩⟩⟩),
          notMem_empty x⟩]
      hlamM := hlam0
      hlamP := hlam0
      hBM := by linarith
      hBP := by linarith
      haW := haWall
      haWle := le_rfl
      hA := by show 0 ≤ K₀.A' * c r; positivity
      ha := by show 0 < K₀.a' * c r; positivity
      hδ₀ := by positivity
      hδ₀δ := by linarith
      hηcut := le_rfl
      hη₀ := by positivity
      hcprime := hcp.1
      hcprime1 := hcp.2
      hwall := hwall
      hinsres := hinsres
      hshort := hshort
      hthr := hthr
      hinact := hinact
      hgen := hgen
      hcutoff := by show C * A / lam ≤ C * A / lam + 1; linarith
      hε₀ := rfl
      hrRest := rfl
      hins := fun x y hxy => by
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := M.hcover (x, y) hxy
        obtain ⟨γx, hx1, hx2, hx3⟩ := hside i x hi
        obtain ⟨γy, hy1, hy2, hy3⟩ := hside j y hj
        obtain ⟨Q, hQ, hQl⟩ := hcoreRoutes (B.att i) (hatt i) (B.att j) (hatt j)
        exact ⟨B.att i, B.att j, γx, γy, Q, hx1, hy1, hQl.trans (ENNReal.ofReal_le_ofReal hLTc), hx2,
          hy2, fun t => hTG (hQ t), hx3, hy3, fun t => hTUi (hTcoreT (hQ t))⟩
      helig := fun PQ hPQ => ⟨PQ, hPQ, rfl⟩ }
  have hfbuf : ∀ k, ∀ x ∈ (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.buffers k,
      (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.f x ≤ 0 := by
    obtain ⟨⟨-, ⟨-, hconv, -⟩⟩, -⟩ := hbnd
    rintro k x ⟨u, hu, rfl⟩
    have h1 := hconv.nonpos k u hu
    have h2 : (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.f (t18o1Pt w r u) = τ.2.1.f u := by
      show τ.2.1.f (r⁻¹ • (t18o1Pt w r u - w)) = τ.2.1.f u
      rw [o1asm3_pt_inv' hr0]
    rw [h2]
    exact h1
  exact ⟨{
      τ := τ
      Λ := Λ
      hbnd := hbnd
      δ₀ := δ / 2
      Tch := Tch
      hδ₀ := hδh
      hTch := hTch0
      Dat := Dat
      hU := o1asm3_image_preimage hr0 B.Wr
      hW := o1asm3_image_preimage hr0 B.Wr
      hξ := rfl
      hstrict := by
        show C * A / lam < C * A / lam + 1
        linarith
      hZρ := fun x hx => lt_trans (hKC hx) hρ0
      hNet := rfl
      hLT := ⟨hLTc, hLTn⟩
      hleafIndex := fun _ => rfl
      hgenIndex := rfl
      hGo := hGo
      hTcoreG := hTG
      hGlam := fun x hx => by rw [hfF, hwG x hx]
      hwT := fun x hx => by rw [hfF]; exact hwF x (Or.inl hx)
      hwArc := fun i x hx => by rw [hfF]; exact hwF x (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))
      hfOff := fun x hx => by
        rw [hfF]
        by_contra hne
        exact hx (hfO (subset_tsupport f hne))
      V := V
      εV := εV
      hεV := hεV
      hVdef := rfl
      hVc := hVc
      hVW := hVW
      hVcore := hVcore
      hVint := hVint
      N := N
      hNdef := rfl
      hZN := hKN
      hfpos := fun x hx => by
        rw [hfF] at hx
        exact hKN (hfK hx)
      hfbuf := hfbuf
      hbufLX := fun i => by
        have := hbufpl i.val
        rw [hLbi i] at this
        exact this
      hbufGX := by
        have := hbufpl M.n
        rw [hLbn] at this
        exact this }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1coreI_dataX
