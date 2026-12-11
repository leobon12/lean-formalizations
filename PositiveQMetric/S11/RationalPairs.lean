import PositiveQMetric.S11.TriangleLimit

/-!
# SV-11.10: identification of all rational point limits, (12.4)

Proposition 12.3, display (12.4), paper §12.2 p. 42, text lines 2286–2300 ("Finally, we
identify the rational point limits"). The retained scalar limits `R p q` of `D_n(p,q)` at
rational points are identified with the limiting distance `D(p,q)` simultaneously for all
rational pairs on the fixed realization.

Inputs on the realization (all deterministic consequences of the probability-one event):
* the epigraph clauses (1.1)–(1.2) for `D` (SV-11.7);
* convergence of every rational point coordinate (SV-11.2);
* the exact-rational-center supplement of SV-11.3 together with the vanishing finite-menu errors
  of SV-11.9, in the combined form: for every rational `p`, every `N`, radius `r` and accuracy
  `δ`, there are `N` successful annuli centred exactly at `p`, inside `obox p r`, with pairwise
  disjoint working sets and every retained menu distance `R p v < δ`;
* the eventual prelimit all-arm attachment events of Proposition 11.2 (SV-11.1–2).

The argument charges the recovery near-minimizer once: one cheap crossing near each endpoint
is attached to its deterministic finite menu, and the triangle inequality of `D_n` closes
the estimate `R(p,q) ≤ D(p,q) + 4δ + 2 C0 D(p,q)/N`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- Two parameters of a curve are joined at cost at most its total length. -/
theorem dist_le_len_of_mem {α : Type*} (E : ExtMetric α) (P : ℝ → α) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : E (P s, P t) ≤ E.len P a b := by
  rcases le_total s t with hst | hts
  · exact (E.le_len P hst).trans (curveLength_mono (E.pt ∘ P) hs.1 ht.2)
  · rw [E.comm]
    exact (E.le_len P hts).trans (curveLength_mono (E.pt ∘ P) ht.1 hs.2)

/-- Among `N` successful nested-annulus crossings of one finite curve, with pairwise disjoint
working sets, one crossing costs at most the total length divided by `N`. -/
theorem exists_cheap_arm {d N : ℕ} {A : Type*} (hN : 0 < N)
    (E : ExtMetric (Space d)) (hval : Continuous E.val)
    {P : ℝ → Space d} (hP : E.IsCurve P 0 1) (hPfin : E.len P 0 1 < ∞)
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (ann : Fin N → A)
    (hIO : ∀ i, closure (inner (ann i)).openSet ⊆ (outer (ann i)).openSet)
    (hband : ∀ i, B_band (inner (ann i)) (outer (ann i)) ⊆ work (ann i))
    (hdisj : Pairwise fun i j => Disjoint (work (ann i)) (work (ann j)))
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hin : ∀ i, P u ∈ (inner (ann i)).openSet) (hout : ∀ i, P v ∉ (outer (ann i)).openSet) :
    ∃ i : Fin N, ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧
      B_IsArm E (inner (ann i)) (outer (ann i)) P s t ∧
      E.len P s t ≤ E.len P 0 1 / N := by
  classical
  have hPe := hval.comp_continuousOn hP.2
  have harm (i : Fin N) := B_extract_arm E hP hPe hPfin (inner (ann i)) (outer (ann i))
    (hIO i) hu hv (hin i) (hout i)
  choose s t hs hst ht hArm using harm
  have hd : Pairwise fun i j => Disjoint (Icc (s i) (t i)) (Icc (s j) (t j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun τ hi hj => ?_
    exact Set.disjoint_left.mp (hdisj hij)
      (hband i ((hArm i).2.2.1 hi)) (hband j ((hArm j).2.2.1 hj))
  have hsum := B_sum_disjoint_lengths_le (E.pt ∘ P) Finset.univ s t
    (fun i _ => ⟨hs i, hst i, ht i⟩) (fun i _ j _ hij => hd hij)
  obtain ⟨i, hi⟩ := ennreal_cheap_entry hN (fun i => E.len P (s i) (t i)) hPfin.ne hsum
  exact ⟨i, s i, t i, hs i, hst i, ht i, hArm i, hi⟩

/-- SV-11.10, (12.4): every retained rational point limit equals the limiting distance.
The statement is deterministic on the fixed realization and simultaneous in all rational
pairs. -/
theorem rational_limit_eq {d : ℕ} {A : Type*} (hd : 0 < d)
    (Dn : ℕ → ExtMetric (Space d)) (hLen : ∀ n, (Dn n).IsLength)
    (hfinite : ∀ n x y, Dn n (x, y) < ∞) (hval : ∀ n, Continuous (Dn n).val)
    (D : Space d × Space d → ℝ≥0∞)
    (hD : SupercriticalLQGUniqueness.LSCTendsto (fun n p => (Dn n p : EReal))
      (fun p => (D p : EReal)))
    (R : (Fin d → ℚ) → (Fin d → ℚ) → ℝ≥0∞)
    (hR : ∀ p q, Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))
      atTop (𝓝 (R p q)))
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hExact : ∀ (p : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ ann : Fin N → A, (∀ i, success (ann i)) ∧
        (∀ i, HigherDimLFPP.ratPt p ∈ (inner (ann i)).openSet) ∧
        (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt p) r) ∧
        Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) ∧
        (∀ i, ∀ v ∈ menu (ann i), R p v < δ))
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0)
    (p q : Fin d → ℚ) : R p q = D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) := by
  classical
  set x := HigherDimLFPP.ratPt p with hxdef
  set y := HigherDimLFPP.ratPt q with hydef
  -- Lower inequality at constant endpoints.
  have hlow : D (x, y) ≤ R p q := by
    have h := lscTendsto_lower hD (tendsto_const_nhds (x := ((x, y) : Space d × Space d)))
    rwa [(hR p q).liminf_eq] at h
  refine le_antisymm ?_ hlow
  by_cases hxy : x = y
  · have h0 : R p q = 0 := by
      refine tendsto_nhds_unique (hR p q) ?_
      simp only [← hxdef, ← hydef, hxy, ExtMetric.self, tendsto_const_nhds]
    rw [h0]; exact zero_le'
  by_cases hLtop : D (x, y) = ∞
  · rw [hLtop]; exact le_top
  set L := D (x, y) with hLdef
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
  -- Accuracy parameters.
  set δr : ℝ := (ε : ℝ) / 8 with hδr
  have hδr0 : 0 < δr := by positivity
  set δ : ℝ≥0∞ := ENNReal.ofReal δr with hδdef
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.mpr hδr0
  have h4δ : 4 * δ = (ε : ℝ≥0∞) / 2 := by
    rw [hδdef, hδr, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
      ← ENNReal.ofReal_mul (by norm_num), show (4 : ℝ) * ((ε : ℝ) / 8) = (ε : ℝ) / 2 by ring,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_coe_nnreal]
    simp
  have hCL : 2 * (C0 : ℝ≥0∞) * L ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hLtop
  obtain ⟨N, hN, hNsmall⟩ := exists_nat_mul_div_lt hCL (ENNReal.half_pos hε'.ne')
  -- Annuli exactly centred at both endpoints, each family avoiding the other endpoint.
  obtain ⟨r1, hr1, hy1⟩ := exists_obox_avoiding (Ne.symm hxy)
  obtain ⟨r2, hr2, hx2⟩ := exists_obox_avoiding hxy
  obtain ⟨aP, hsP, hiP, hwP, hdP, heP⟩ := hExact p N r1 hr1 δ hδ0
  obtain ⟨aQ, hsQ, hiQ, hwQ, hdQ, heQ⟩ := hExact q N r2 hr2 δ hδ0
  have hyout (i : Fin N) : y ∉ (outer (aP i)).closedSet := fun h =>
    hy1 r1 le_rfl (outer_closedSet_subset_obox hd _ _ (hIO (aP i)) (hband (aP i)) (hwP i) h)
  have hxout (i : Fin N) : x ∉ (outer (aQ i)).closedSet := fun h =>
    hx2 r2 le_rfl (outer_closedSet_subset_obox hd _ _ (hIO (aQ i)) (hband (aQ i)) (hwQ i) h)
  -- Recovery endpoints and near-minimizers.
  obtain ⟨z, hz, hzD⟩ := lscTendsto_recovery hD (x, y)
  have hz1 : Tendsto (fun n => (z n).1) atTop (𝓝 x) := hz.fst_nhds
  have hz2 : Tendsto (fun n => (z n).2) atTop (𝓝 y) := hz.snd_nhds
  have hη (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose γ hγ using fun n => exists_near_minimizer (Dn n) (hLen n) (z n).1 (z n).2
    (hfinite n _ _) (hη n)
  let S : ℕ → ℝ≥0∞ := fun n => Dn n (z n) + ENNReal.ofReal (1 / ((n : ℝ) + 1))
  -- Eventual menu-vertex bounds at the prelimit level.
  have hmenuP : ∀ᶠ n in atTop, ∀ i : Fin N, ∀ v ∈ menu (aP i),
      Dn n (x, HigherDimLFPP.ratPt v) < δ := by
    refine eventually_all.mpr fun i => ?_
    exact (menu (aP i)).eventually_all.mpr fun v hv =>
      (hR p v).eventually (gt_mem_nhds (heP i v hv))
  have hmenuQ : ∀ᶠ n in atTop, ∀ i : Fin N, ∀ v ∈ menu (aQ i),
      Dn n (HigherDimLFPP.ratPt v, y) < δ := by
    refine eventually_all.mpr fun i => ?_
    refine (menu (aQ i)).eventually_all.mpr fun v hv => ?_
    filter_upwards [(hR q v).eventually (gt_mem_nhds (heQ i v hv))] with n hn
    rwa [ExtMetric.comm]
  have hev : ∀ᶠ n in atTop, Dn n (x, y) ≤ S n + 2 * (C0 : ℝ≥0∞) * (S n / N) + 4 * δ := by
    have hall : ∀ᶠ n in atTop, ∀ i : Fin N,
        (z n).1 ∈ (inner (aP i)).openSet ∧ (z n).2 ∉ (outer (aP i)).closedSet ∧
        (z n).2 ∈ (inner (aQ i)).openSet ∧ (z n).1 ∉ (outer (aQ i)).closedSet ∧
        S11PrelimitAttachmentEvent (Dn n) (inner (aP i)) (outer (aP i)) (work (aP i))
          (menu (aP i)) C0 ∧
        S11PrelimitAttachmentEvent (Dn n) (inner (aQ i)) (outer (aQ i)) (work (aQ i))
          (menu (aQ i)) C0 := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [hz1.eventually ((inner (aP i)).isOpen.mem_nhds (hiP i)),
        hz2.eventually ((outer (aP i)).isCompact_closedSet.isClosed.isOpen_compl.mem_nhds
          (hyout i)),
        hz2.eventually ((inner (aQ i)).isOpen.mem_nhds (hiQ i)),
        hz1.eventually ((outer (aQ i)).isCompact_closedSet.isClosed.isOpen_compl.mem_nhds
          (hxout i)),
        hAttach (aP i) (hsP i), hAttach (aQ i) (hsQ i)] with n h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    filter_upwards [hall, hmenuP, hmenuQ] with n hn hmP hmQ
    let E := Dn n
    let P := pathCurve E (γ n)
    have hP : E.IsCurve P 0 1 := pathCurve_isCurve E (γ n)
    have hPlen : E.len P 0 1 ≤ S n := (hγ n).le
    have hPfin : E.len P 0 1 < ∞ :=
      (hγ n).trans (ENNReal.add_lt_top.mpr ⟨hfinite n _ _, ENNReal.ofReal_lt_top⟩)
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    -- Cheap crossing near x.
    obtain ⟨i, s, t, hs, hst, ht, hArm, hcheap⟩ := exists_cheap_arm hN E (hval n) hP hPfin
      inner outer work aP (fun i => hIO (aP i)) (fun i => hband (aP i)) hdP h0 h1
      (fun i => by simpa only [P, pathCurve_zero] using (hn i).1)
      (fun i h => by
        simp only [P, pathCurve_one] at h
        exact (hn i).2.1 ((outer (aP i)).closure_subset_closedSet (subset_closure h)))
    -- Cheap crossing near y.
    obtain ⟨j, s', t', hs', hst', ht', hArm', hcheap'⟩ := exists_cheap_arm hN E (hval n) hP
      hPfin inner outer work aQ (fun i => hIO (aQ i)) (fun i => hband (aQ i)) hdQ h1 h0
      (fun i => by simpa only [P, pathCurve_one] using (hn i).2.2.1)
      (fun i h => by
        simp only [P, pathCurve_zero] at h
        exact (hn i).2.2.2.1 ((outer (aQ i)).closure_subset_closedSet (subset_closure h)))
    -- Attach both crossings to their menus.
    obtain ⟨τ, hτ, v, hv, β, -, hβ⟩ := (hn i).2.2.2.2.1 P s t hArm δr hδr0
    obtain ⟨τ', hτ', v', hv', β', -, hβ'⟩ := (hn j).2.2.2.2.2 P s' t' hArm' δr hδr0
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hτ.1, hτ.2.trans ht⟩
    have hτ'I : τ' ∈ Icc (0 : ℝ) 1 := ⟨hs'.trans hτ'.1, hτ'.2.trans ht'⟩
    have hA : E (P τ, HigherDimLFPP.ratPt v) ≤ (C0 : ℝ≥0∞) * (E.len P 0 1 / N) + δ :=
      (edist_le_pathLength β).trans (hβ.trans (by gcongr))
    have hB : E (P τ', HigherDimLFPP.ratPt v') ≤ (C0 : ℝ≥0∞) * (E.len P 0 1 / N) + δ :=
      (edist_le_pathLength β').trans (hβ'.trans (by gcongr))
    have hmid : E (P τ, P τ') ≤ E.len P 0 1 := dist_le_len_of_mem E P hτI hτ'I
    have hxv : E (x, HigherDimLFPP.ratPt v) ≤ δ := (hmP i v hv).le
    have hvy : E (HigherDimLFPP.ratPt v', y) ≤ δ := (hmQ j v' hv').le
    have hchain : E (x, y) ≤ E (x, HigherDimLFPP.ratPt v) + E (HigherDimLFPP.ratPt v, P τ) +
        E (P τ, P τ') + E (P τ', HigherDimLFPP.ratPt v') + E (HigherDimLFPP.ratPt v', y) := by
      calc E (x, y) ≤ E (x, P τ') + E (P τ', y) := E.triangle _ _ _
        _ ≤ (E (x, P τ) + E (P τ, P τ')) +
            (E (P τ', HigherDimLFPP.ratPt v') + E (HigherDimLFPP.ratPt v', y)) :=
          add_le_add (E.triangle _ _ _) (E.triangle _ _ _)
        _ ≤ ((E (x, HigherDimLFPP.ratPt v) + E (HigherDimLFPP.ratPt v, P τ)) + E (P τ, P τ')) +
            (E (P τ', HigherDimLFPP.ratPt v') + E (HigherDimLFPP.ratPt v', y)) := by
          gcongr; exact E.triangle _ _ _
        _ = _ := by ac_rfl
    rw [E.comm (HigherDimLFPP.ratPt v)] at hchain
    calc E (x, y) ≤ δ + ((C0 : ℝ≥0∞) * (E.len P 0 1 / N) + δ) + E.len P 0 1 +
          ((C0 : ℝ≥0∞) * (E.len P 0 1 / N) + δ) + δ := by
          refine hchain.trans ?_
          gcongr
      _ = E.len P 0 1 + 2 * (C0 : ℝ≥0∞) * (E.len P 0 1 / N) + 4 * δ := by ring
      _ ≤ S n + 2 * (C0 : ℝ≥0∞) * (S n / N) + 4 * δ := by gcongr
  -- Pass to the limit.
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : Tendsto S atTop (𝓝 L) := by
    simpa only [add_zero] using hzD.add hzero
  have hbound : Tendsto (fun n => S n + 2 * (C0 : ℝ≥0∞) * (S n / N) + 4 * δ) atTop
      (𝓝 (L + 2 * (C0 : ℝ≥0∞) * (L / N) + 4 * δ)) := by
    refine (hS.add ?_).add tendsto_const_nhds
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.div_const hS
      (Or.inr (by exact_mod_cast hN.ne')))
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top))
  have hRle : R p q ≤ L + 2 * (C0 : ℝ≥0∞) * (L / N) + 4 * δ :=
    le_of_tendsto_of_tendsto (hR p q) hbound hev
  calc R p q ≤ L + 2 * (C0 : ℝ≥0∞) * (L / N) + 4 * δ := hRle
    _ ≤ L + (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := by
      rw [h4δ, ← mul_div_assoc]
      gcongr
    _ = L + ε := by rw [add_assoc, ENNReal.add_halves]

/-- SV-11.10 in the source form (12.4): convergence and finiteness at all rational pairs,
given finiteness of the retained rational point coordinates (SV-11.2). -/
theorem tendsto_rational_pair {d : ℕ} {A : Type*} (hd : 0 < d)
    (Dn : ℕ → ExtMetric (Space d)) (hLen : ∀ n, (Dn n).IsLength)
    (hfinite : ∀ n x y, Dn n (x, y) < ∞) (hval : ∀ n, Continuous (Dn n).val)
    (D : Space d × Space d → ℝ≥0∞)
    (hD : SupercriticalLQGUniqueness.LSCTendsto (fun n p => (Dn n p : EReal))
      (fun p => (D p : EReal)))
    (R : (Fin d → ℚ) → (Fin d → ℚ) → ℝ≥0∞)
    (hR : ∀ p q, Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))
      atTop (𝓝 (R p q)))
    (hRfin : ∀ p q, R p q < ∞)
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hExact : ∀ (p : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ ann : Fin N → A, (∀ i, success (ann i)) ∧
        (∀ i, HigherDimLFPP.ratPt p ∈ (inner (ann i)).openSet) ∧
        (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt p) r) ∧
        Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) ∧
        (∀ i, ∀ v ∈ menu (ann i), R p v < δ))
    (hAttach : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0)
    (p q : Fin d → ℚ) :
    Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))) ∧
      D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞ := by
  have h := rational_limit_eq hd Dn hLen hfinite hval D hD R hR inner outer work success menu
    C0 hIO hband hExact hAttach p q
  exact ⟨h ▸ hR p q, h ▸ hRfin p q⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.rational_limit_eq
#print axioms PositiveQMetric.S11.tendsto_rational_pair
