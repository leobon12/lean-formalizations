import PositiveQMetric.S18.O1Asm3Core
import PositiveQMetric.S18.O1Asm3Tpl
import PositiveQMetric.S18.O1FrameT
import PositiveQMetric.S17.B2_17

/-!
# O1-Asm3, part 4: piece (iii)T's deterministic construction

From a port menu at tolerance `t·c(r)` (`t = c*·a'/16`) and an enriched frame bundle (`O1FrameBundleT`) at stub
budget `κ = min(r_I c(r)/2, c* a' c(r)/32)`, for an arbitrary metric pair with two-sided comparability `(c*, C)` and
continuous coordinate maps, this file builds O1-Geo's construction data at the placement (`o1asm3DataAt`):

* the numbers in the paper's order (3600–3685, 4150–4158): `L_T`, then `λ` with `λ L_T` inside the insertion reserve,
  `B` above the wall reserve, `δ` inside the shortcut and inactive reserves, `δ₀ = δ/2`, the cutoff
  `T = C·A/λ + 1` (strict), `b'` below `λ·min a'_R`, `r_G` above `2δ + L_T`;
* Lemma 13.12's charts from the bundle at `(δ₀, T)`;
* Proposition 13.19's profile (`s16_exists_signed_profile`) on `O = Wr`, with fixed set the tree and the menu's
  arcs (weight `≤ 1`), heavy set the walls minus their holes (weight `B`), discounted core `Tcore` (weight `λ` on
  the tube `G`) and tube region below `r₀`, off the stubs and the network, inside the cut holes;
* the unit template carrying the profile (`o1asm3Tpl`, `o1asm3_tpl_bnd`), buffers the leaf constraints and the
  network;
* the insertion routes: access in the access layer (weight `1`), the menu's arc (weight `≤ 1`), the bundle's
  attachment route along the tree (weight `≤ 1`), and the core route between attachment points (in the tube).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. A side route of the insertion -/

/-- **A side route**: access path (inside `Acc`, length `< tol`), the menu's arc (inside `Arc`, length `≤ tol`) and
an attachment path (inside `T`, length `≤ La`), for a weight `≤ 1` on all three sets. -/
theorem o1asm3_side {d : ℕ} {E : ExtMetric (Space d)} {wt : Space d → ℝ}
    {Acc Arc T Ui : Set (Space d)} {x q p a : Space d} {tol La : ℝ} (htol : 0 ≤ tol) (hLa : 0 ≤ La)
    (hwAcc : ∀ z ∈ Acc, wt z ≤ 1) (hwArc : ∀ z ∈ Arc, wt z ≤ 1) (hwT : ∀ z ∈ T, wt z ≤ 1)
    (hAcc : Acc ⊆ Ui) (hArc : Arc ⊆ Ui) (hT : T ⊆ Ui)
    (hacc : internalEDist (E.pt '' Acc) (E.pt x) (E.pt q) < ENNReal.ofReal tol)
    {F : ℝ → Space d} (hF : E.IsCurve F 0 1) (hF0 : F 0 = q) (hF1 : F 1 = p)
    (hFN : MapsTo F (Icc 0 1) Arc) (hFlen : E.len F 0 1 ≤ ENNReal.ofReal tol)
    (P : Path (E.pt p) (E.pt a)) (hPT : ∀ t, E.val (P t) ∈ T)
    (hPlen : pathLength P ≤ ENNReal.ofReal La) :
    ∃ γ : Path (E.pt x) (E.pt a), pathLength γ ≠ ∞ ∧
      HigherDimLQGMetric.pathWeightedLength (wt ∘ E.val) γ ≤ ENNReal.ofReal (2 * tol + La) ∧
      ∀ t, E.val (γ t) ∈ Ui := by
  obtain ⟨α, hαA, hαlen⟩ := exists_path_of_internalEDist_lt hacc
  obtain ⟨β, hβN, hβlen⟩ := exists_path_of_isCurve hF hF0 hF1 hFN
  have hβle : pathLength β ≤ ENNReal.ofReal tol := hβlen ▸ hFlen
  refine ⟨(α.trans β).trans P, ?_, ?_, ?_⟩
  · rw [pathLength_trans, pathLength_trans]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨(hαlen.trans ENNReal.ofReal_lt_top).ne,
      (hβle.trans_lt ENNReal.ofReal_lt_top).ne⟩, (hPlen.trans_lt ENNReal.ofReal_lt_top).ne⟩
  · rw [HigherDimLQGMetric.pathWeightedLength_trans, HigherDimLQGMetric.pathWeightedLength_trans]
    have h1 : ∀ {u v : Space d} (γ : Path (E.pt u) (E.pt v)) (S : Set (Space d)),
        (∀ z ∈ S, wt z ≤ 1) → (∀ t, E.val (γ t) ∈ S) →
        HigherDimLQGMetric.pathWeightedLength (wt ∘ E.val) γ ≤ pathLength γ := by
      intro u v γ S hS hγ
      refine (pathWeightedLength_le_mul γ (M := 1) fun t => hS _ (hγ t)).trans ?_
      rw [ENNReal.ofReal_one, one_mul]
    calc _ ≤ pathLength α + pathLength β + pathLength P :=
          add_le_add (add_le_add (h1 α Acc hwAcc hαA) (h1 β Arc hwArc hβN)) (h1 P T hwT hPT)
      _ ≤ ENNReal.ofReal tol + ENNReal.ofReal tol + ENNReal.ofReal La :=
          add_le_add (add_le_add hαlen.le hβle) hPlen
      _ = ENNReal.ofReal (2 * tol + La) := by
          rw [← ENNReal.ofReal_add htol htol, ← ENNReal.ofReal_add (by linarith) hLa, two_mul]
  · intro t
    have hz : ((α.trans β).trans P) t ∈ range ((α.trans β).trans P) := mem_range_self _
    rw [Path.trans_range, Path.trans_range] at hz
    rcases hz with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
    · rw [← hu]; exact hAcc (hαA u)
    · rw [← hu]; exact hArc (hβN u)
    · rw [← hu]; exact hT (hPT u)

/-! ## §2. The reserves, numerically -/

theorem o1asm3_num_short {Bw δ lam g cprime a cl : ℝ} (hBw0 : 0 < Bw) (hlam0 : 0 < lam) (hg0 : 0 < g)
    (hδ2 : δ ≤ lam * g / (4 * Bw)) (hgR : g ≤ cprime * a - cl) :
    2 * Bw * δ + lam * (cl + 2 * 0) < cprime * lam * a := by
  have h1 : 2 * Bw * δ ≤ lam * g / 2 := by
    have h := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 2 * Bw)
    have e : 2 * Bw * (lam * g / (4 * Bw)) = lam * g / 2 := by
      field_simp
      try ring
    linarith
  have h2 : lam * g ≤ lam * (cprime * a - cl) := mul_le_mul_of_nonneg_left hgR hlam0.le
  have e3 : lam * (cl + 2 * 0) = lam * cl := by ring
  have e4 : lam * (cprime * a - cl) = cprime * lam * a - lam * cl := by ring
  rw [e3]
  rw [e4] at h2
  have h3 : 0 < lam * g := mul_pos hlam0 hg0
  linarith

theorem o1asm3_num_thr {lam m a cr : ℝ} (hlam0 : 0 < lam) (hm0 : 0 < m) (hmR : m ≤ a) (hcr : 0 < cr) :
    lam * m / (2 * cr) * cr < lam * a := by
  have e : lam * m / (2 * cr) * cr = lam * m / 2 := by
    field_simp
    try ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hmR hlam0.le
  have h2 := mul_pos hlam0 hm0
  linarith

theorem o1asm3_num_inact {n : ℕ} {δ κ X : ℝ} (s : Fin n → ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ X / (8 * ((n : ℝ) + 1))) (hs : (∑ i, s i) < κ) (hκ : κ ≤ X / 2) :
    (∑ i, (2 * δ + s i)) < X := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h8 : δ * (8 * ((n : ℝ) + 1)) ≤ X := (le_div_iff₀ (by positivity)).mp hδ1
  have e : δ * (8 * ((n : ℝ) + 1)) = 8 * ((n : ℝ) * δ) + 8 * δ := by ring
  have e2 : (n : ℝ) * (2 * δ) = 2 * ((n : ℝ) * δ) := by ring
  rw [e] at h8
  rw [e2]
  have hn : 0 ≤ (n : ℝ) * δ := by positivity
  linarith

theorem o1asm3_num_insres {cstar a' cr κ lam LT η₀ : ℝ} (hcs : 0 < cstar)
    (hη : η₀ = 2 * (cstar * a' / 16 * cr) + κ) (hκ : κ ≤ cstar * a' * cr / 32)
    (hlam : lam * LT ≤ cstar * a' * cr / 16) (hP : 0 < cstar * a' * cr) :
    (2 * η₀ + lam * LT) / cstar < a' * cr / 2 := by
  rw [div_lt_iff₀ hcs]
  have e1 : 2 * η₀ = cstar * a' * cr / 4 + 2 * κ := by rw [hη]; ring
  have e2 : a' * cr / 2 * cstar = cstar * a' * cr / 2 := by ring
  rw [e2, e1]
  linarith

theorem o1asm3_num_lamLT {lam P LT : ℝ} (hlam0 : 0 < lam) (hLT : 0 ≤ LT)
    (h1 : lam ≤ P / (16 * (LT + 1))) : lam * LT ≤ P / 16 := by
  have h2 : lam * (16 * (LT + 1)) ≤ P := (le_div_iff₀ (by positivity)).mp h1
  have e : lam * (16 * (LT + 1)) = 16 * (lam * LT) + 16 * lam := by ring
  rw [e] at h2
  linarith

/-! ## §3. The construction -/

/-- A dimension-free fact: a port menu forces `d > 0` (its ports have cubical radius `> 7/4`). -/
theorem o1asm3_dim_pos {d : ℕ} {E' : ExtMetric (Space d)} {w : Space d} {r tol : ℝ}
    {eX : Set (Space d × Space d)} (M : O1PortMenu E' w r tol eX) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · exfalso
    obtain ⟨u, hu, -⟩ := M.hport ⟨0, M.hn⟩
    have hz : (fun i : Fin d => u i) = 0 := funext fun i => absurd i.2 (by omega)
    have : cubicalRadius u = 0 := by
      show ‖fun i : Fin d => u i‖ = 0
      rw [hz, norm_zero]
    have := hu.1
    linarith
  · exact h0

/-- **The deterministic construction of piece (iii)T** at a placement `(w, r)`, for an arbitrary metric pair with
two-sided comparability `(c*, C)` and continuous coordinate maps: a menu at tolerance `(c*·a'/16)·c(r)` and an
enriched frame bundle at a stub budget `κ ≤ min(r_I c(r)/2, c* a' c(r)/32)` give O1-Geo's construction data. -/
theorem o1asm3T_data {p : Parameters} (K₀ : T18C7Consts) {c₁ cstar C : ℝ}
    (D E : Rule p) (c : ℝ → ℝ) (w : Space p.d) (r : ℝ) (h : Distribution p.d) (hr : 0 < r)
    (hcr : 0 < c r)
    (hreg : O1Asm3Reg (D (t18wlRec r w h)).toExtMetric (E (t18wlRec r w h)).toExtMetric cstar C)
    (M : O1PortMenu (E (t18wlRec r w h)).toExtMetric w r (cstar * K₀.a' / 16 * c r)
      (o1pContacts p D c c₁ K₀ w r h))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ K₀.rI * c r / 2) (hκ2 : κ ≤ cstar * K₀.a' * c r / 32)
    (B : O1FrameBundleT (D' := (D (t18wlRec r w h)).toExtMetric) M c₁ κ) :
    o1asm3DataAt p D E c c₁ K₀ w r h := by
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
  -- open the bundle; its region becomes the placed preimage of a copy `Wr'`
  obtain ⟨B0, Tc, -, hTeq, -, Tcore, hTcore_c, hTcoreTc, hTcoreStub, LTc, hcoreRoutes,
    hcutCore, -, att, hatt, attLen, hattLen0, hattRoute, hattSum, Net, hNetc, hNetW, hNetCore, LTn,
    hnetRoutes⟩ := B
  cases B0 with
  | mk Wr hWo hWsub aWall cprime a' Fr hcp haWall ha' hstub hT hTc hLc hLW hLF hpT charts =>
  dsimp only at hTeq hTcoreStub hcutCore hattRoute hNetW hnetRoutes
  obtain ⟨Wr', hWr'⟩ : ∃ W', W' = Wr := ⟨Wr, rfl⟩
  have hU : Wr = t18o1Pt w r '' (t18o1Pt w r ⁻¹' Wr') := by rw [hWr', o1asm3_image_preimage hr0]
  subst hU
  have hRW : t18o1Pt w r '' (t18o1Pt w r ⁻¹' Wr') = Wr' := o1asm3_image_preimage hr0 Wr'
  clear hWr'
  have hWo' : IsOpen Wr' := hRW ▸ hWo
  have hWsub' : Wr' ⊆ t18o1Pt w r '' o1pShell 1 (2 - M.s) := hRW ▸ hWsub
  have hWsub12 : Wr' ⊆ t18o1Pt w r '' o1pShell 1 2 := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hWsub' hx
    exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
  have hTW : Fr.T ⊆ Wr' := hT.trans hRW.subset
  -- the numbers
  have htol0 : 0 ≤ cstar * K₀.a' / 16 * c r := by positivity
  set A : ℝ := K₀.A' * c r with hAdef
  have hA0 : 0 < A := mul_pos hA'0 hcr
  set LT : ℝ := max (max LTc LTn) 0 with hLTdef
  have hLT0 : 0 ≤ LT := le_max_right _ _
  have hLTc : LTc ≤ LT := (le_max_left _ _).trans (le_max_left _ _)
  have hLTn : LTn ≤ LT := (le_max_right _ _).trans (le_max_left _ _)
  have hP0 : 0 < cstar * K₀.a' * c r := by positivity
  set lam : ℝ := min (1 / 2) (cstar * K₀.a' * c r / (16 * (LT + 1))) with hlamdef
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlamLT : lam * LT ≤ cstar * K₀.a' * c r / 16 :=
    o1asm3_num_lamLT hlam0 hLT0 (min_le_right _ _)
  set Bw : ℝ := 1 + 2 * A / aWall with hBwdef
  have hB1 : 1 ≤ Bw := by
    have : 0 ≤ 2 * A / aWall := by positivity
    linarith
  have hwall : 2 * A < Bw * aWall := by
    rw [hBwdef, add_mul, div_mul_cancel₀ _ haWall.ne']
    linarith
  have hne : (Finset.univ : Finset (Fin M.n)).Nonempty := ⟨⟨0, M.hn⟩, Finset.mem_univ _⟩
  set g : ℝ := Finset.univ.inf' hne (fun R => cprime * a' R - Fr.cutLen R) with hgdef
  have hg0 : 0 < g := (Finset.lt_inf'_iff hne).mpr fun R _ => by linarith [(ha' R).2]
  have hgR : ∀ R, g ≤ cprime * a' R - Fr.cutLen R := fun R => Finset.inf'_le _ (Finset.mem_univ R)
  set m : ℝ := Finset.univ.inf' hne a' with hmdef
  have hm0 : 0 < m := (Finset.lt_inf'_iff hne).mpr fun R _ => (ha' R).1
  have hmR : ∀ R, m ≤ a' R := fun R => Finset.inf'_le _ (Finset.mem_univ R)
  set δ : ℝ := min (K₀.rI * c r / (8 * ((M.n : ℝ) + 1))) (lam * g / (4 * Bw)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ K₀.rI * c r / (8 * ((M.n : ℝ) + 1)) := min_le_left _ _
  have hδ2 : δ ≤ lam * g / (4 * Bw) := min_le_right _ _
  set Tch : ℝ := C * A / lam + 1 with hTchdef
  have hTch0 : 0 ≤ Tch := by positivity
  obtain ⟨Ch⟩ := charts (δ / 2) Tch (by positivity) hTch0
  -- the regions of the profile
  have hqc : Continuous Fr.q := Fr.continuous_q
  have hLqW : {y | Fr.q y ≤ Fr.r₃} ⊆ Wr' := hLW.trans hRW.subset
  have hρ0 : Fr.r₀ < o1geoρ Fr := by simp only [o1geoρ]; linarith [Fr.h₀₁]
  have hslabc : ∀ R s, IsClosed (o1geoSlab Fr R s) := fun R s =>
    isClosed_Icc.preimage (continuous_cutCoordOf Fr.cut R s)
  have hTcT : Tc ⊆ Fr.T := by rw [hTeq]; exact subset_union_left
  have hTcoreT : Tcore ⊆ Fr.T := hTcoreTc.trans hTcT
  have hcore_q : ∀ y ∈ Tcore, Fr.q y < Fr.r₀ := by
    intro y hy
    rcases Fr.T_cover (hTcoreT hy) with h' | h'
    · exact h'
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h'
      exact absurd hi (disjoint_left.mp (hTcoreStub i) hy)
  set Avoid : Set (Space p.d) := (⋃ i, Fr.stub i) ∪ Net with hAvoiddef
  have hAvoid : IsClosed Avoid :=
    ((isCompact_iUnion fun i => Fr.stub_compact i).union hNetc).isClosed
  set N : Set (Space p.d) := Wr' ∩ {y | Fr.q y < Fr.r₀} ∩ Avoidᶜ ∩
    ⋂ R, ⋂ s, (Ch.holeC R s ∪ (o1geoSlab Fr R s)ᶜ) with hNdef
  have hN : IsOpen N := ((hWo'.inter (isOpen_lt hqc continuous_const)).inter
    hAvoid.isOpen_compl).inter (isOpen_iInter_of_finite fun R =>
      isOpen_iInter_of_finite fun s => (Ch.holeC_open R s).union (hslabc R s).isOpen_compl)
  have hTN : Tcore ⊆ N := by
    intro y hy
    refine ⟨⟨⟨hTW (hTcoreT hy), hcore_q y hy⟩, ?_⟩,
      mem_iInter.mpr fun R => mem_iInter.mpr fun s => ?_⟩
    · rintro (h' | h')
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h'
        exact disjoint_left.mp (hTcoreStub i) hy hi
      · exact disjoint_left.mp hNetCore h' hy
    · by_cases hs : y ∈ o1geoSlab Fr R s
      · exact Or.inl (Ch.T_holeC R s ⟨hTcoreT hy, hs⟩)
      · exact Or.inr hs
  set Sset : Set (Space p.d) :=
    (({y | Fr.q y ≤ Fr.r₃} ∩ {y | Fr.q y ∈ Icc Fr.r₁ Fr.r₂}) \ (⋃ i, Ch.holeL i)) ∪
      ⋃ R, ⋃ s, (({y | Fr.q y ≤ Fr.r₃} ∩ o1geoSlab Fr R s) \ Ch.holeC R s) with hSsetdef
  have hSset : IsCompact Sset :=
    ((hLc.inter_right (isClosed_Icc.preimage hqc)).diff (isOpen_iUnion Ch.holeL_open)).union
      (isCompact_iUnion fun R => isCompact_iUnion fun s =>
        (hLc.inter_right (hslabc R s)).diff (Ch.holeC_open R s))
  have hSL : Sset ⊆ {y | Fr.q y ≤ Fr.r₃} := by
    rintro x (hx | hx)
    · exact hx.1.1
    · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hR
      exact hs.1.1
  set Fset : Set (Space p.d) := Fr.T ∪ ⋃ i, (M.Fa i).carrier with hFsetdef
  have hFset : IsClosed Fset :=
    hTc.isClosed.union (isClosed_iUnion_of_finite fun i => ((M.Fa i).isCompact hEval).isClosed)
  have hSF : Disjoint Sset Fset := by
    rw [Set.disjoint_left]
    intro x hxS hxF
    rcases hxF with hxT | hxA
    · rcases hxS with hx | hx
      · rcases Fr.T_cover hxT with h' | h'
        · have h1 : Fr.r₁ ≤ Fr.q x := hx.1.2.1
          have h0 : Fr.q x < Fr.r₀ := h'
          linarith [Fr.h₀₁]
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h'
          have h1 : Fr.r₁ ≤ Fr.q x := hx.1.2.1
          exact hx.2 (mem_iUnion.mpr ⟨i, Ch.stub_holeL i ⟨hi, show o1geoρ Fr ≤ Fr.q x by
            simp only [o1geoρ]; linarith [Fr.h₀₁]⟩⟩)
      · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
        obtain ⟨s, hs⟩ := mem_iUnion.mp hR
        exact hs.2 (Ch.T_holeC R s ⟨hxT, hs.1.2⟩)
    · exact disjoint_left.mp hLF (hSL hxS) hxA
  have hNS : N ∩ Sset ⊆ (∅ : Set (Space p.d)) := by
    rintro x ⟨hxN, hx | hx⟩
    · have h1 : Fr.r₁ ≤ Fr.q x := hx.1.2.1
      have h2 : Fr.q x < Fr.r₀ := hxN.1.1.2
      linarith [Fr.h₀₁]
    · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hR
      rcases mem_iInter.mp (mem_iInter.mp hxN.2 R) s with h' | h'
      · exact hs.2 h'
      · exact h' hs.1.2
  -- Proposition 13.19's profile
  obtain ⟨w₀, χ, f, G, J', K, -, -, hfs, -, -, -, hfc, hfO, -, hTG, -, -, -, hKc, hKN, hKC, hKO,
      -, -, -, -, -, -, -, hwb, hwG, hwF, hwout, hwS, hfK⟩ :=
    s16_exists_signed_profile (O := Wr') (F := Fset) (S := Sset) (T := Tcore) (N := N) (H := ∅)
      (C := {y | Fr.q y < Fr.r₀}) hWo' hFset hSset (fun x hx => hLqW (hSL hx)) hSF hTcore_c hN hTN
      (fun y hy => hy.1.1.1) (fun y hy => hy.1.1.2) hNS hξ hlam0 hlam1 hB1
  -- the buffer sets: the leaf constraints and the network
  have hleafKc : ∀ i, IsCompact (o1geoLeafK Fr i) := fun i =>
    (Fr.cut.compact_gate i).inter_right
      ((isClosed_le continuous_const hqc).union (Fr.stub_compact i).isClosed)
  have hleafKW : ∀ i, o1geoLeafK Fr i ⊆ Wr' := fun i x hx =>
    hRW.subset (Fr.cut.gate_buffer i hx.1).1
  have hleafKN : ∀ i, Disjoint (o1geoLeafK Fr i) N := by
    intro i
    rw [Set.disjoint_left]
    rintro x ⟨-, hx | hx⟩ hxN
    · have h2 : Fr.q x < Fr.r₀ := hxN.1.1.2
      have h1 : Fr.r₀ ≤ Fr.q x := hx
      linarith
    · exact hxN.1.2 (Or.inl (mem_iUnion.mpr ⟨i, hx⟩))
  set Lb : ℕ → Set (Space p.d) := fun k =>
    if hk : k < M.n then o1geoLeafK Fr ⟨k, hk⟩
    else if k = M.n then (⋃ i, o1geoLeafK Fr i) ∪ Net else ∅ with hLbdef
  have hLbi : ∀ i : Fin M.n, Lb i.val = o1geoLeafK Fr i := fun i => by
    simp only [hLbdef, i.isLt, ↓reduceDIte, Fin.eta]
  have hLbn : Lb M.n = (⋃ i, o1geoLeafK Fr i) ∪ Net := by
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
    · exact (isCompact_iUnion hleafKc).union hNetc
    · exact isCompact_empty
  have hLbW : ∀ k, Lb k ⊆ Wr' := by
    intro k
    simp only [hLbdef]
    split_ifs
    · exact hleafKW _
    · exact union_subset (iUnion_subset hleafKW) (hNetW.trans hRW.subset)
    · exact empty_subset _
  have hLbK : ∀ k, Disjoint (Lb k) K := by
    intro k
    simp only [hLbdef]
    split_ifs
    · exact (hleafKN _).mono_right hKN
    · refine Disjoint.mono_right hKN ?_
      rw [Set.disjoint_union_left]
      exact ⟨disjoint_iUnion_left.mpr hleafKN,
        Set.disjoint_left.mpr fun x hx hxN => hxN.1.2 (Or.inr hx)⟩
    · exact empty_disjoint _
  -- the template
  set b' : ℝ := lam * m / (2 * c r) with hb'def
  have hb' : 0 < b' := by positivity
  set rG : ℝ := (2 * δ + LT + 1) / c r with hrGdef
  have hrG : 0 < rG := by positivity
  let Fc : C(Space p.d, ℝ) := ⟨f, hfs.continuous⟩
  obtain ⟨ε, hε, Λ, hbnd⟩ := o1asm3_tpl_bnd K₀ hb' hrG w Fc Wr' K Lb hd hr hfs hfc hWo' hs0 hWsub'
    hfO hKc hKO (fun x hx => hfK hx) (M.n + 1) hLbc hLbe hLbK
  set τ := o1asm3Tpl K₀ b' rG hb' hrG w r Fc Wr' K ε Lb with hτ
  have hfF : ∀ x, (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.f x = f x := fun x =>
    o1asm3_tpl_f K₀ hb' hrG w Fc Wr' K ε Lb hr0 x
  have hBpl : Wr' ⊆ t18o1Pt w r '' τ.2.1.B := o1asm3_tpl_B K₀ hb' hrG w Fc Wr' K ε Lb hr0 hWsub12
  have hbufpl : ∀ k, Lb k ⊆ t18o1Pt w r '' τ.2.1.buffers k :=
    o1asm3_tpl_buffers K₀ hb' hrG w Fc Wr' K ε Lb hr0 hε hWsub12 hLbW
  -- the weight
  let wt : Space p.d → ℝ := fun z => Real.exp (-p.ξ.1 * (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.f z)
  have hwAcc : ∀ z ∈ t18o1Pt w r '' o1pShell (2 - M.s) 5, wt z ≤ 1 := by
    intro z hz
    have hzW : z ∉ Wr' := by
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
  have hTUi : Fr.T ⊆ t18o1Pt w r '' o1pShell (1 / 2) 5 :=
    hTW.trans (hWsub'.trans (hUi (by norm_num) (by linarith)))
  -- the insertion's side routes
  set η₀ : ℝ := 2 * (cstar * K₀.a' / 16 * c r) + κ with hη₀def
  have hside : ∀ (i : Fin M.n) (x : Space p.d),
      internalEDist ((E (t18wlRec r w h)).toExtMetric.pt '' (t18o1Pt w r '' o1pShell (2 - M.s) 5))
        ((E (t18wlRec r w h)).toExtMetric.pt x)
        ((E (t18wlRec r w h)).toExtMetric.pt ((M.Fa i).curve 0)) <
        ENNReal.ofReal (cstar * K₀.a' / 16 * c r) →
      ∃ γ : Path ((E (t18wlRec r w h)).toExtMetric.pt x) ((E (t18wlRec r w h)).toExtMetric.pt (att i)),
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
  have hshort : ∀ R, 2 * Bw * δ + lam * (Fr.cutLen R + 2 * 0) < cprime * lam * a' R := fun R =>
    o1asm3_num_short (by linarith) hlam0 hg0 hδ2 (hgR R)
  have hthr : ∀ R, b' * c r < lam * a' R := fun R => o1asm3_num_thr hlam0 hm0 (hmR R) hcr
  have hinact : (∑ i, (2 * δ + Fr.stubLen i)) < K₀.rI * c r :=
    o1asm3_num_inact Fr.stubLen hδ0 hδ1 hstub hκ1
  have hgen : 2 * δ + LT < rG * c r := by
    rw [hrGdef, div_mul_cancel₀ _ hcr.ne']
    linarith
  have hother : ∀ (m' : ℕ) (i : Fin m'),
      Disjoint (t18o1Pt w r '' {u : Space p.d | K₀.wm < cubicalRadius u})
        (t18o1Pt w r '' (t18o1Pt w r ⁻¹' Wr')) := by
    intro m' i
    rw [Set.disjoint_left]
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have hv' : t18o1Pt w r v ∈ Wr' := hv
    rw [hvu] at hv'
    have h1 := o1asm3_mem_preimage_image hr0 (hWsub' hv')
    have h8 := K₀.wm_ge
    have hu' : K₀.wm < cubicalRadius u := hu
    linarith [h1.2]
  have hBsub : ∀ {S : Set (Space p.d)}, S ⊆ Wr' →
      S ⊆ (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.B := fun hS => hS.trans hBpl
  -- the construction data
  let Dat : O1GeoData D E r w (o1certPlaceC7S p.ξ.1 c c₁ τ w r) h :=
    { n := M.n
      cstar := cstar
      C := C
      ξ := p.ξ.1
      aWall := aWall
      a' := a'
      Fr := Fr
      δ₀ := δ / 2
      Tch := Tch
      Ch := Ch
      G := G
      Net := Net
      Col := Wr'
      Z := K
      LT := LT
      leafIndex := fun i => i.val
      genIndex := M.n
      lamM := lam
      lamP := lam
      BM := Bw
      BP := Bw
      aW := aWall
      ε₀ := K₀.rI * c r
      cprime := cprime
      rRest := rG * c r
      δ := δ
      ηcut := 0
      η₀ := η₀
      eligible := o1pContacts p D c c₁ K₀ w r h
      hcomp := hreg.comp
      hcstar := hcs
      hDval := hreg.Aval
      hLc := hLc
      hLUW := fun x hx => ⟨hLW hx, hLW hx⟩
      hLB := hBsub hLqW
      hgateB := fun i => hBsub fun x hx => hRW.subset (Fr.cut.gate_buffer i hx).1
      hotherW := fun m' i => hother m' i
      hotherU := fun m' i => hother m' i
      hb0 := by show 0 ≤ b' * c r; positivity
      hcut := fun R j k => by
        obtain ⟨Q, hQ, hQl⟩ := hcutCore R j k
        exact ⟨Q, fun t => ⟨hTG (hQ t), hT (hTcoreT (hQ t))⟩, hQl⟩
      hLT := hLT0
      hNetRoutes := fun i j x hx y hy => by
        obtain ⟨γ, h1, h2⟩ := hnetRoutes i j x hx y hy
        exact ⟨γ, h1, h2.trans (ENNReal.ofReal_le_ofReal hLTn)⟩
      hbufL := fun i => by
        have := hbufpl i.val
        rw [hLbi i] at this
        exact this
      hbufG := fun i => by
        have := hbufpl M.n
        rw [hLbn] at this
        exact fun x hx => this (Or.inl (mem_iUnion.mpr ⟨i, hx⟩))
      hNetG := by
        have := hbufpl M.n
        rw [hLbn] at this
        exact fun x hx => this (Or.inr hx)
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
        obtain ⟨Q, hQ, hQl⟩ := hcoreRoutes (att i) (hatt i) (att j) (hatt j)
        exact ⟨att i, att j, γx, γy, Q, hx1, hy1, hQl.trans (ENNReal.ofReal_le_ofReal hLTc), hx2,
          hy2, fun t => hTG (hQ t), hx3, hy3, fun t => hTUi (hTcoreT (hQ t))⟩
      helig := fun PQ hPQ => ⟨PQ, hPQ, rfl⟩ }
  refine ⟨τ, Λ, Dat, hbnd, ?_, ?_⟩
  · show C * A / lam < C * A / lam + 1
    linarith
  · exact fun x hx => Or.inl (lt_trans (hKC hx) hρ0)

/-! ## §4. The configuration-form core and piece (iii)T -/

/-- **Piece (iii)T's deterministic core, configuration form** (QAUDIT-9 §N, ruling Q72): for every record `K₀`,
ratio `c₁` and comparability constants `c* > 0`, `C`, there is a tolerance `t > 0` such that, for **arbitrary** rules
`D, E`, profile `c`, placement `(w, r)` with `r > 0`, `c r > 0`, and field `h` whose recentred pair is regular
(`O1Asm3Reg … c* C`), every port menu at tolerance `t·c(r)` covering the canonical eligible contacts has a stub
budget `κ > 0` with which every enriched frame bundle (`O1FrameBundleT`) gives the construction data at `(w, r)`. -/
def O1Asm3CoreTInput (p : Parameters) : Prop :=
  ∀ (K₀ : T18C7Consts) (c₁ cstar C : ℝ), 0 < cstar → ∃ t : ℝ, 0 < t ∧
    ∀ (D E : Rule p) (c : ℝ → ℝ) (w : Space p.d) (r : ℝ) (h : Distribution p.d), 0 < r → 0 < c r →
      O1Asm3Reg (D (t18wlRec r w h)).toExtMetric (E (t18wlRec r w h)).toExtMetric cstar C →
      ∀ M : O1PortMenu (E (t18wlRec r w h)).toExtMetric w r (t * c r)
          (o1pContacts p D c c₁ K₀ w r h),
        ∃ κ : ℝ, 0 < κ ∧
          ∀ _B : O1FrameBundleT (D' := (D (t18wlRec r w h)).toExtMetric) M c₁ κ,
            o1asm3DataAt p D E c c₁ K₀ w r h

/-- **The configuration-form core holds** (`t = c*·a'/16`, `κ = min(r_I c(r)/2, c* a' c(r)/32)`). -/
theorem o1asm3T_core (p : Parameters) : O1Asm3CoreTInput p := by
  intro K₀ c₁ cstar C hcs
  have ha := K₀.h_thr.1
  have hrI := K₀.h_thr.2.2.2.1
  refine ⟨cstar * K₀.a' / 16, by positivity, ?_⟩
  intro D E c w r h hr hcr hreg M
  have hκ : 0 < min (K₀.rI * c r / 2) (cstar * K₀.a' * c r / 32) :=
    lt_min (by positivity) (by positivity)
  exact ⟨_, hκ, fun B => o1asm3T_data K₀ D E c w r h hr hcr hreg M hκ (min_le_left _ _)
    (min_le_right _ _) B⟩

/-- **The core for an arbitrary metric pair** `(A, B)` (constant rules; the field is irrelevant): the form in which
O1-Geo applies it to limit pairs (§N's N4.2). -/
theorem o1asm3T_core_pair (p : Parameters) (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (hcs : 0 < cstar) :
    ∃ t : ℝ, 0 < t ∧
      ∀ (A B : LSCMetric (Space p.d)) (c : ℝ → ℝ) (w : Space p.d) (r : ℝ), 0 < r → 0 < c r →
        O1Asm3Reg A.toExtMetric B.toExtMetric cstar C →
        ∀ M : O1PortMenu B.toExtMetric w r (t * c r)
            (o1pContacts p (fun _ => A) c c₁ K₀ w r 0),
          ∃ κ : ℝ, 0 < κ ∧
            ∀ _B : O1FrameBundleT (D' := A.toExtMetric) M c₁ κ,
              o1asm3DataAt p (fun _ => A) (fun _ => B) c c₁ K₀ w r 0 := by
  obtain ⟨t, ht, Ht⟩ := o1asm3T_core p K₀ c₁ cstar C hcs
  exact ⟨t, ht, fun A B c w r hr hcr hreg M =>
    Ht (fun _ => A) (fun _ => B) c w r 0 hr hcr hreg M⟩

/-- **Piece (iii)T from its configuration-form core** (Corollary 13.9's constants almost surely, through
`o1asm3_reg_ae`). -/
theorem o1asm3T_holds_of_core (p : Parameters) (H : O1Asm3CoreTInput p) : O1AssemblyInputTAll p := by
  intro hQ D E hD hDpre hE hEpre c hc _ARev pRev _hp0 _hp1 b₂ _hb₂ c₁ _hc₁ K₀
  obtain ⟨c₀, C₀, hc₀, hreg⟩ := o1asm3_reg_ae p hQ hD hDpre hE hEpre
  obtain ⟨t, ht, Ht⟩ := H K₀ c₁ c₀ (max C₀ c₀) hc₀
  refine ⟨t, ht, fun v σ j z => ?_⟩
  filter_upwards [hreg] with h hh
  intro M
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  exact Ht D E c (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)) h hr (hc _ hr).1
    (hh ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))) M

/-- **Piece (iii)T, `O1AssemblyInputTAll`: PROVED.** -/
theorem o1asm3T_holds (p : Parameters) : O1AssemblyInputTAll p :=
  o1asm3T_holds_of_core p (o1asm3T_core p)

/-- With (iii)T proved, (ii) and (i)T give `O1RealDataProbInputAll`. -/
theorem o1asm3T_realData (p : Parameters) (Hii : O1PortsInputAll p) (Hi : O1FrameInputTAll p) :
    O1RealDataProbInputAll p :=
  o1frameT_reduce p Hii Hi (o1asm3T_holds p)

end PositiveQMetric

#print axioms PositiveQMetric.o1asm3_side
#print axioms PositiveQMetric.o1asm3T_data
#print axioms PositiveQMetric.o1asm3T_core
#print axioms PositiveQMetric.o1asm3T_core_pair
#print axioms PositiveQMetric.o1asm3T_holds_of_core
#print axioms PositiveQMetric.o1asm3T_holds
#print axioms PositiveQMetric.o1asm3T_realData
