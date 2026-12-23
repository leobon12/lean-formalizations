import NonposCharge.Proofs.S11BindBasic
import NonposCharge.Proofs.S04LawCube
import NonposCharge.Checks.S10

/-!
# Theorem 10.1 (`thm:local`), first part: limits of internal metrics for one outcome

`Good D`: the sequence `D_n` of locally regular metrics has uniform escape distances (Step 1, 2 of the text) and the splicing property (the result of the certified labels in Step 4).
`Apr D G x y c`: there are `x_n → x`, `y_n → y` with `limsup D_n(x_n,y_n;G) ≤ c`, for any set `G`. If `D_n(·,·;F) → M^F` in `LSC(F)` for a polycube `F`, then `Apr D F x y c ↔ M^F(x,y) ≤ c`.
Steps 2, 3, 4, 5 are `Good.ev_pos`, `Good.exists_curve`, `Good.splice`, `Good.short`; the limit path in Step 3 is an ultrafilter limit, so equicontinuity is not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Loc
open NonposCharge.Proofs.Bind

variable {d : ℕ}

/-- The deterministic properties of the approximations. -/
structure Good (D : ℕ → ExtMetric (Space d)) : Prop where
  reg : ∀ n, IsLocallyRegular (D n)
  esc : ∀ V : Set (Space d), IsCompact V → ∀ ϱ : ℝ, 0 < ϱ → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ n, ∀ x ∈ V, ∀ y, y ∉ obox x ϱ → δ ≤ D n (x, y)
  spl : ∀ V : Set (Space d), IsCompact V → ∀ (y : Space d) (r ε : ℝ), 0 < r → 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), (D n).IsCurve P a b → MapsTo P (Icc a b) V → (D n).len P a b ≠ ∞ →
      (D n).IsCurve P' a' b' → MapsTo P' (Icc a' b') V → (D n).len P' a' b' ≠ ∞ →
      (∃ t ∈ Icc a b, P t ∈ cbox y η) → (∃ t ∈ Icc a b, P t ∉ obox y r) →
      (∃ t ∈ Icc a' b', P' t ∈ cbox y η) → (∃ t ∈ Icc a' b', P' t ∉ obox y r) →
      ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', intDist (D n) (cbox y r) (P t) (P' t') ≤ ENNReal.ofReal ε * ((D n).len P a b + (D n).len P' a' b')

/-- `limsup D_n(x_n,y_n;G) ≤ c` for suitable `x_n → x`, `y_n → y`. -/
def Apr (D : ℕ → ExtMetric (Space d)) (G : Set (Space d)) (x y : Space d) (c : ℝ≥0∞) : Prop :=
  ∃ u v : ℕ → Space d, Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 y) ∧ ∀ c', c < c' → ∀ᶠ n in atTop, intDist (D n) G (u n) (v n) < c'

/-- `M^F(x,y)`, with the value `∞` if `x` or `y` is not in `F`. -/
def ev (M : FamLSC d) (F : Polycube d) (x y : Space d) : ℝ≥0∞ := ⨅ (h₁ : x ∈ F.1) (h₂ : y ∈ F.1), M F (⟨x, h₁⟩, ⟨y, h₂⟩)

theorem famInf_eq (M : FamLSC d) (x y : Space d) : famInf M (x, y) = ⨅ F, ev M F x y := rfl

theorem ev_eq (M : FamLSC d) {F : Polycube d} (p : F.1 × F.1) : ev M F p.1 p.2 = M F p := by
  rw [ev, iInf_pos p.1.2, iInf_pos p.2.2]

theorem ev_mem {M : FamLSC d} {F : Polycube d} {x y : Space d} (h : ev M F x y < ∞) : x ∈ F.1 ∧ y ∈ F.1 := by
  obtain ⟨h1, h2⟩ := iInf_lt_iff.1 h
  obtain ⟨h3, -⟩ := iInf_lt_iff.1 h2
  exact ⟨h1, h3⟩

theorem intDist_mem {D : ExtMetric (Space d)} {G : Set (Space d)} {x y : Space d} (h : intDist D G x y < ∞) : x ∈ G ∧ y ∈ G := by
  obtain ⟨l, P, hl, hP, h0, h1, -, -⟩ := exists_unit_path h
  exact ⟨h0 ▸ hP (left_mem_Icc.2 hl), h1 ▸ hP (right_mem_Icc.2 hl)⟩

variable {D : ℕ → ExtMetric (Space d)} {M : FamLSC d}

theorem Apr.mono {G G' : Set (Space d)} {x y : Space d} {c c' : ℝ≥0∞} (h : Apr D G x y c) (hG : G ⊆ G') (hc : c ≤ c') :
    Apr D G' x y c' := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  exact ⟨u, v, hu, hv, fun e he => (h e (hc.trans_lt he)).mono fun n hn => (Bind.intDist_anti _ hG _ _).trans_lt hn⟩

theorem Apr.symm {G : Set (Space d)} {x y : Space d} {c : ℝ≥0∞} (h : Apr D G x y c) : Apr D G y x c := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  exact ⟨v, u, hv, hu, fun e he => (h e he).mono fun n hn => by rwa [Bind.intDist_comm]⟩

theorem Apr.refl {G : Set (Space d)} {x : Space d} (h : x ∈ G) : Apr D G x x 0 :=
  ⟨fun _ => x, fun _ => x, tendsto_const_nhds, tendsto_const_nhds, fun e he => Eventually.of_forall fun n => by
    rwa [Bind.intDist_self _ h]⟩

/-- Joint lower semicontinuity: limits along a filter. -/
theorem lim_le {F : Polycube d} {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → LSCOn F.1} {g : LSCOn F.1} (hf : Tendsto f l (𝓝 g))
    {p : ι → F.1 × F.1} {q : F.1 × F.1} (hp : Tendsto p l (𝓝 q)) {c : ℝ≥0∞} (h : ∀ c', c < c' → ∃ᶠ i in l, f i (p i) ≤ c') : g q ≤ c := by
  by_contra hlt
  obtain ⟨c', hc, hc'⟩ := exists_between (not_le.1 hlt)
  have h1 := (Appendix.epigraph_topology (F.1 × F.1)).2.2.1 (g, q) c' hc'
  have h2 := (hf.prodMk_nhds hp).eventually h1
  obtain ⟨i, hi, hi'⟩ := ((h c' hc).and_eventually h2).exists
  exact absurd hi (not_le.2 hi')

theorem tendsto_pair {F : Polycube d} {ι : Type*} {l : Filter ι} {p : ι → F.1 × F.1} {q : F.1 × F.1}
    (h1 : Tendsto (fun i => ((p i).1 : Space d)) l (𝓝 q.1)) (h2 : Tendsto (fun i => ((p i).2 : Space d)) l (𝓝 q.2)) : Tendsto p l (𝓝 q) := by
  rw [show q = (q.1, q.2) from rfl]
  exact (tendsto_subtype_rng.2 h1).prodMk_nhds (tendsto_subtype_rng.2 h2)

theorem ev_le_of_filter (hreg : ∀ n, IsLocallyRegular (D n)) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {F : Polycube d}
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {u v : ℕ → Space d} {x y : Space d} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    {c : ℝ≥0∞} (hc : c < ∞) (h : ∀ c', c < c' → ∀ᶠ n in l, intDist (D n) F (u n) (v n) ≤ c') : ev M F x y ≤ c := by
  classical
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hc
  have hmem : ∀ᶠ n in l, u n ∈ F.1 ∧ v n ∈ F.1 := (h c₁ hc₁).mono fun n hn => intDist_mem (hn.trans_lt hc₁')
  have hx : x ∈ F.1 := F.1.isClosed.mem_of_tendsto hu (hmem.mono fun n hn => hn.1)
  have hy : y ∈ F.1 := F.1.isClosed.mem_of_tendsto hv (hmem.mono fun n hn => hn.2)
  let q : F.1 × F.1 := (⟨x, hx⟩, ⟨y, hy⟩)
  let p : ℕ → F.1 × F.1 := fun n => if h : u n ∈ F.1 ∧ v n ∈ F.1 then (⟨u n, h.1⟩, ⟨v n, h.2⟩) else q
  have hp : ∀ n, u n ∈ F.1 ∧ v n ∈ F.1 → ((p n).1 : Space d) = u n ∧ ((p n).2 : Space d) = v n := fun n hn => by
    simp only [p, dite_eq_left hn, and_self]
  change ev M F q.1 q.2 ≤ c
  rw [ev_eq]
  refine lim_le ((hM F).mono_left hl) (p := p) (tendsto_pair (hu.congr' (hmem.mono fun n hn => (hp n hn).1.symm))
    (hv.congr' (hmem.mono fun n hn => (hp n hn).2.symm))) fun c' hc' => Eventually.frequently ?_
  filter_upwards [h c' hc', hmem] with n h1 h2
  rwa [(hreg n).fam_apply, (hp n h2).1, (hp n h2).2]

theorem ev_le (hreg : ∀ n, IsLocallyRegular (D n)) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {F : Polycube d}
    {x y : Space d} {c : ℝ≥0∞} (h : Apr D F x y c) : ev M F x y ≤ c := by
  rcases eq_top_or_lt_top c with rfl | hc
  · exact le_top
  obtain ⟨u, v, hu, hv, h⟩ := h
  exact ev_le_of_filter hreg hM le_rfl hu hv hc fun c' hc' => (h c' hc').mono fun n hn => hn.le

/-- Recovery sequences. -/
theorem apr_ev (hreg : ∀ n, IsLocallyRegular (D n)) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {F : Polycube d}
    {x y : Space d} (h : ev M F x y < ∞) : Apr D F x y (ev M F x y) := by
  obtain ⟨hx, hy⟩ := ev_mem h
  obtain ⟨p, hp, hp'⟩ := ((lscOn_tendsto_iff _ _ _).1 (hM F)).2 (⟨x, hx⟩, ⟨y, hy⟩)
  refine ⟨fun n => (p n).1, fun n => (p n).2, (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hp),
    (continuous_subtype_val.tendsto _).comp ((continuous_snd.tendsto _).comp hp), fun c' hc' => ?_⟩
  have e : ev M F x y = M F (⟨x, hx⟩, ⟨y, hy⟩) := ev_eq M (F := F) (⟨x, hx⟩, ⟨y, hy⟩)
  rw [e] at hc'
  exact (hp'.eventually (gt_mem_nhds hc')).mono fun n hn => by rwa [(hreg n).fam_apply] at hn

/-- Points outside of an open cube, for sequences. -/
theorem eventually_notMem_obox {l : Filter ℕ} {u v : ℕ → Space d} {x y : Space d} {ϱ ϱ' : ℝ} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (h : y ∉ obox x ϱ) (hϱ : ϱ' < ϱ) : ∀ᶠ n in l, v n ∉ obox (u n) ϱ' := by
  obtain ⟨i, hi⟩ : ∃ i, ϱ ≤ |y i - x i| := by
    by_contra h'
    exact h fun i => not_le.1 fun h'' => h' ⟨i, h''⟩
  have h1 : Tendsto (fun n => |v n i - u n i|) l (𝓝 |y i - x i|) :=
    ((((PiLp.continuous_apply 2 _ i).tendsto y).comp hv).sub (((PiLp.continuous_apply 2 _ i).tendsto x).comp hu)).abs
  exact (h1.eventually (lt_mem_nhds (hϱ.trans_le hi))).mono fun n hn h' => absurd (h' i) (not_lt.2 hn.le)

theorem eventually_mem_cbox {l : Filter ℕ} {u : ℕ → Space d} {x : Space d} {r : ℝ} (hu : Tendsto u l (𝓝 x)) (hr : 0 < r) :
    ∀ᶠ n in l, u n ∈ cbox x r :=
  hu.eventually (mem_of_superset ((HigherDimLFPP.DGZ.isOpen_obox x r).mem_nhds fun i => by simpa using hr) fun _ hz i => (hz i).le)

theorem exists_notMem_obox {x y : Space d} (h : y ≠ x) : ∃ r : ℝ, 0 < r ∧ y ∉ obox x r := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
    by_contra h'
    push Not at h'
    exact h (PiLp.ext h')
  exact ⟨|y i - x i|, abs_pos.2 (sub_ne_zero.2 hi), fun h' => absurd (h' i) (lt_irrefl _)⟩

/-- Step 2: the escape distances of the limit. -/
theorem Good.ev_pos (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {V : Set (Space d)} (hV : IsCompact V) {ϱ : ℝ}
    (hϱ : 0 < ϱ) : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (F : Polycube d), ∀ x ∈ V, ∀ y, y ∉ obox x ϱ → δ ≤ ev M F x y := by
  obtain ⟨δ, hδ, h⟩ := hD.esc _ (Bind.isCompact_supNhd hV 1) (ϱ / 2) (by positivity)
  refine ⟨δ, hδ, fun F x hx y hy => not_lt.1 fun hlt => ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := apr_ev hD.reg hM (hlt.trans_le le_top)
  obtain ⟨n, h1, h2, h3⟩ := ((huv δ hlt).and ((eventually_notMem_obox hu hv hy (by linarith : ϱ / 2 < ϱ)).and
    (eventually_mem_cbox hu one_pos))).exists
  exact absurd ((h n (u n) ⟨x, hx, h3⟩ (v n) h2).trans (le_intDist _ _ _ _)) (not_le.2 h1)

/-- Step 5: short distances are attained near `V`. -/
theorem Good.short (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {V : Set (Space d)} (hV : IsCompact V) {ϱ : ℝ}
    (hϱ : 0 < ϱ) : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (F : Polycube d), ∀ x ∈ V, ∀ y, ev M F x y < δ → Apr D (supNhd V ϱ) x y (ev M F x y) := by
  obtain ⟨δ, hδ, h⟩ := hD.esc _ (Bind.isCompact_supNhd hV 1) (ϱ / 2) (by positivity)
  refine ⟨δ, hδ, fun F x hx y hlt => ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := apr_ev hD.reg hM (hlt.trans_le le_top)
  refine ⟨u, v, hu, hv, fun c' hc' => ?_⟩
  filter_upwards [huv _ (lt_min hc' hlt), eventually_mem_cbox hu one_pos, eventually_mem_cbox hu (half_pos hϱ)] with n h1 h2 h3
  obtain ⟨l, P, hl, hP, h0, h1', hlen, hlip⟩ := exists_unit_path h1
  have h0m : (0 : ℝ) ∈ Icc 0 l := left_mem_Icc.2 hl
  have hin : MapsTo P (Icc 0 l) (supNhd V ϱ) := fun t ht => by
    have h4 : P t ∈ obox (P 0) (ϱ / 2) := by
      by_contra hcon
      refine absurd ((h n (P 0) (h0 ▸ ⟨x, hx, h2⟩) (P t) hcon).trans (hlip 0 h0m t ht)) (not_le.2 ?_)
      refine (ENNReal.ofReal_le_ofReal ?_).trans_lt (hlen.trans_le (min_le_right _ _))
      rw [zero_sub, abs_neg, abs_of_nonneg ht.1]; exact ht.2
    refine ⟨x, hx, fun i => ?_⟩
    have h5 := h4 i; have h6 := h3 i
    rw [h0] at h5
    calc |P t i - x i| ≤ |P t i - u n i| + |u n i - x i| := abs_sub_le _ _ _
      _ ≤ ϱ := by linarith
  have hc : LipschitzOnWith 1 ((D n).pt ∘ P) (Icc 0 l) := lip_iff.2 hlip
  have h7 := intDist_le_len (D := D n) (U := supNhd V ϱ) ⟨hl, hc.continuousOn⟩ hin
  rw [h0, h1'] at h7
  refine (h7.trans (len_le_of_lip hc)).trans_lt ?_
  rw [sub_zero]
  exact hlen.trans_le (min_le_left _ _)

/-- Step 4: splicing, for arbitrary compact sets. -/
theorem Good.splice (hD : Good D) {G G' : Set (Space d)} (hG : IsCompact G) {x y z : Space d} {a b : ℝ≥0∞} (h₁ : Apr D G x y a)
    (h₂ : Apr D G y z b) {r : ℝ} (hr : 0 < r) (hGG : G ⊆ G') (hyG : cbox y r ⊆ G') : Apr D G' x z (a + b) := by
  rcases eq_or_ne x y with rfl | hxy
  · exact h₂.mono hGG le_add_self
  rcases eq_or_ne z y with rfl | hzy
  · exact h₁.mono hGG le_self_add
  rcases eq_top_or_lt_top (a + b) with htop | htop
  · obtain ⟨u, v, hu, hv, -⟩ := h₁
    obtain ⟨u', v', hu', hv', -⟩ := h₂
    exact ⟨u, v', hu, hv', fun c' hc' => absurd hc' (by rw [htop]; exact not_top_lt)⟩
  obtain ⟨u, v, hu, hv, h₁⟩ := h₁
  obtain ⟨v', w, hv', hw, h₂⟩ := h₂
  obtain ⟨r₁, hr₁, hx⟩ := exists_notMem_obox hxy
  obtain ⟨r₂, hr₂, hz⟩ := exists_notMem_obox hzy
  set s := min r (min (r₁ / 2) (r₂ / 2)) with hs
  have hs0 : 0 < s := lt_min hr (lt_min (half_pos hr₁) (half_pos hr₂))
  have hs1 : s < r₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hs2 : s < r₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨u, w, hu, hw, fun c' hc' => ?_⟩
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hc'
  have hc₁top : c₁ ≠ ∞ := (hc₁'.trans_le le_top).ne
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ≥0∞, 0 < σ ∧ (a + σ) + (b + σ) ≤ c₁ := by
    refine ⟨(c₁ - (a + b)) / 2, ENNReal.half_pos (tsub_pos_iff_lt.2 hc₁).ne', ?_⟩
    rw [add_add_add_comm, ENNReal.add_halves]
    exact (add_tsub_cancel_of_le hc₁.le).le
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ c₁ + ENNReal.ofReal ε * c₁ < c' := by
    have h1 : Tendsto (fun ε : ℝ => c₁ + ENNReal.ofReal ε * c₁) (𝓝[>] 0) (𝓝 (c₁ + 0 * c₁)) := by
      have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
        have h3 := ENNReal.continuous_ofReal.tendsto 0
        rw [ENNReal.ofReal_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.add (ENNReal.Tendsto.mul_const h2 (Or.inr hc₁top))
    rw [zero_mul, add_zero] at h1
    obtain ⟨ε, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hc₁')).and self_mem_nhdsWithin).exists
    exact ⟨ε, h4, h3⟩
  obtain ⟨η, hη, hspl⟩ := hD.spl G hG y s ε hs0 hε
  have ha : a < a + σ := ENNReal.lt_add_right (ne_top_of_le_ne_top htop.ne le_self_add) hσ.ne'
  have hb : b < b + σ := ENNReal.lt_add_right (ne_top_of_le_ne_top htop.ne le_add_self) hσ.ne'
  have hconst : ∀ q : Space d, Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := fun q => tendsto_const_nhds
  filter_upwards [hspl, h₁ _ ha, h₂ _ hb, eventually_mem_cbox hv hη, eventually_mem_cbox hv' hη,
    eventually_notMem_obox (hconst y) hu hx hs1, eventually_notMem_obox (hconst y) hw hz hs2] with n hn g1 g2 g3 g4 g5 g6
  obtain ⟨P, p, q, hP, hPG, hPp, hPq, hPl⟩ := exists_geodesic_compact (hD.reg n) hG (g1.trans_le le_top)
  obtain ⟨P', p', q', hP', hPG', hPp', hPq', hPl'⟩ := exists_geodesic_compact (hD.reg n) hG (g2.trans_le le_top)
  have m1 := left_mem_Icc.2 hP.1; have m2 := right_mem_Icc.2 hP.1
  have m1' := left_mem_Icc.2 hP'.1; have m2' := right_mem_Icc.2 hP'.1
  obtain ⟨t, ht, t', ht', hj⟩ := hn P P' p q p' q' hP hPG (hPl ▸ (g1.trans_le le_top).ne) hP' hPG' (hPl' ▸ (g2.trans_le le_top).ne)
    ⟨q, m2, hPq ▸ g3⟩ ⟨p, m1, hPp ▸ g5⟩ ⟨p', m1', hPp' ▸ g4⟩ ⟨q', m2', hPq' ▸ g6⟩
  have k1 := Bind.intDist_le_len_sub hP (hPG.mono_right hGG) m1 ht
  have k2 := Bind.intDist_le_len_sub hP' (hPG'.mono_right hGG) ht' m2'
  have hsr : s ≤ r := min_le_left _ _
  have k3 := Bind.intDist_anti (D n) ((cbox_mono y hsr).trans hyG) (P t) (P' t')
  rw [hPp, hPl] at k1
  rw [hPq', hPl'] at k2
  rw [hPl, hPl'] at hj
  have hsum : intDist (D n) G (u n) (v n) + intDist (D n) G (v' n) (w n) ≤ c₁ := (add_le_add g1.le g2.le).trans hσ'
  calc intDist (D n) G' (u n) (w n)
      ≤ intDist (D n) G' (u n) (P t) + (intDist (D n) G' (P t) (P' t') + intDist (D n) G' (P' t') (w n)) :=
        (Bind.intDist_triangle _ _ _ (P t) _).trans (add_le_add le_rfl (Bind.intDist_triangle _ _ _ _ _))
    _ ≤ intDist (D n) G (u n) (v n) + (ENNReal.ofReal ε * c₁ + intDist (D n) G (v' n) (w n)) :=
        add_le_add k1 (add_le_add (k3.trans (hj.trans (mul_le_mul' le_rfl hsum))) k2)
    _ = (intDist (D n) G (u n) (v n) + intDist (D n) G (v' n) (w n)) + ENNReal.ofReal ε * c₁ := by ring
    _ ≤ c₁ + ENNReal.ofReal ε * c₁ := add_le_add hsum le_rfl
    _ < c' := hε'

/-- Step 3: a path for `M^F` as an ultrafilter limit. -/
theorem Good.exists_curve (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {F : Polycube d} {x y : Space d}
    (h : ev M F x y < ∞) : ∃ R : ℝ → Space d, MapsTo R (Icc 0 1) F ∧ R 0 = x ∧ R 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ev M F (R s) (R s') ≤ ev M F x y * ENNReal.ofReal |s - s'| := by
  classical
  set c := ev M F x y with hc
  obtain ⟨u, v, hu, hv, huv⟩ := apr_ev hD.reg hM h
  rw [← hc] at huv
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h1 : ∀ n, ∃ (l : ℝ) (P : ℝ → Space d), intDist (D n) F (u n) (v n) < ∞ → 0 ≤ l ∧ MapsTo P (Icc 0 l) F ∧ P 0 = u n ∧ P l = v n ∧
      (∀ c', c' ≠ ∞ → intDist (D n) F (u n) (v n) < c' → ENNReal.ofReal l < c' + ((n : ℝ≥0∞) + 1)⁻¹) ∧
      ∀ s ∈ Icc 0 l, ∀ s' ∈ Icc 0 l, D n (P s, P s') ≤ ENNReal.ofReal |s - s'| := fun n => by
    by_cases hn : intDist (D n) F (u n) (v n) < ∞
    · have hlt : intDist (D n) F (u n) (v n) < intDist (D n) F (u n) (v n) + ((n : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.lt_add_right hn.ne (ENNReal.inv_ne_zero.2 (by finiteness))
      obtain ⟨l, P, hl, hP, e0, e1, hlen, hlip⟩ := exists_unit_path hlt
      exact ⟨l, P, fun _ => ⟨hl, hP, e0, e1, fun c' _ hc' => hlen.trans_le (add_le_add hc'.le le_rfl), hlip⟩⟩
    · exact ⟨0, fun _ => 0, fun h' => absurd h' hn⟩
  choose l P hP using h1
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_between h
  have hfin : ∀ᶠ n in (𝒰 : Filter ℕ), intDist (D n) F (u n) (v n) < ∞ := h𝒰 ((huv c₀ hc₀).mono fun n hn => hn.trans hc₀')
  have hl : ∀ c', c < c' → ∀ᶠ n in (𝒰 : Filter ℕ), ENNReal.ofReal (l n) ≤ c' := fun c' hc' => by
    obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hc'
    have h2 : Tendsto (fun n : ℕ => c₁ + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (c₁ + 0)) := by
      refine tendsto_const_nhds.add ((ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [add_zero] at h2
    filter_upwards [hfin, h𝒰 (huv c₁ hc₁), h𝒰 (h2.eventually (gt_mem_nhds hc₁'))] with n g1 g2 g3
    exact (((hP n g1).2.2.2.2.1 c₁ (hc₁'.trans_le le_top).ne g2).trans g3).le
  have hmem : ∀ n, intDist (D n) F (u n) (v n) < ∞ → ∀ s ∈ Icc (0 : ℝ) 1, s * l n ∈ Icc 0 (l n) := fun n hn s hs =>
    ⟨mul_nonneg hs.1 (hP n hn).1, mul_le_of_le_one_left (hP n hn).1 hs.2⟩
  have h3 : ∀ s : ℝ, ∃ z : Space d, s ∈ Icc (0 : ℝ) 1 → z ∈ (F : Set (Space d)) ∧ Tendsto (fun n => P n (s * l n)) 𝒰 (𝓝 z) := fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨z, hz, hz'⟩ := F.isCompact.ultrafilter_le_nhds (𝒰.map fun n => P n (s * l n))
        (le_principal_iff.2 (hfin.mono fun n hn => (hP n hn).2.1 (hmem n hn s hs)))
      exact ⟨z, fun _ => ⟨hz, hz'⟩⟩
    · exact ⟨0, fun h' => absurd h' hs⟩
  choose R hR using h3
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨R, fun s hs => (hR s hs).1, tendsto_nhds_unique (hR 0 h01).2 ((hu.mono_left h𝒰).congr' (hfin.mono fun n hn => ?_)),
    tendsto_nhds_unique (hR 1 h11).2 ((hv.mono_left h𝒰).congr' (hfin.mono fun n hn => ?_)), fun s hs s' hs' => ?_⟩
  · beta_reduce; rw [zero_mul]; exact (hP n hn).2.2.1.symm
  · beta_reduce; rw [one_mul]; exact (hP n hn).2.2.2.1.symm
  have key : ∀ c₁, c < c₁ → c₁ < ∞ → ev M F (R s) (R s') ≤ c₁ * ENNReal.ofReal |s - s'| := fun c₁ hc₁ hc₁' => by
    refine ev_le_of_filter hD.reg hM h𝒰 (hR s hs).2 (hR s' hs').2 (ENNReal.mul_lt_top hc₁' ENNReal.ofReal_lt_top) fun c' hc' => ?_
    filter_upwards [hfin, hl c₁ hc₁] with n g1 g2
    refine le_trans ?_ hc'.le
    obtain ⟨hl0, hPF, -, -, -, hlip⟩ := hP n g1
    have hc2 : LipschitzOnWith 1 ((D n).pt ∘ P n) (Icc 0 (l n)) := lip_iff.2 hlip
    have key2 : ∀ a b : ℝ, a ∈ Icc 0 (l n) → b ∈ Icc 0 (l n) → a ≤ b → intDist (D n) F (P n a) (P n b) ≤ ENNReal.ofReal (b - a) :=
      fun a b ha hb hab => by
        have hsub : Icc a b ⊆ Icc 0 (l n) := Icc_subset_Icc ha.1 hb.2
        exact (intDist_le_len ⟨hab, (hc2.mono hsub).continuousOn⟩ (hPF.mono_left hsub)).trans (len_le_of_lip (hc2.mono hsub))
    have e : |s * l n - s' * l n| = l n * |s - s'| := by rw [← sub_mul, abs_mul, abs_of_nonneg hl0, mul_comm]
    have h5 : intDist (D n) F (P n (s * l n)) (P n (s' * l n)) ≤ ENNReal.ofReal (l n * |s - s'|) := by
      rw [← e]
      rcases le_total (s * l n) (s' * l n) with h6 | h6
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h6)]; exact key2 _ _ (hmem n g1 s hs) (hmem n g1 s' hs') h6
      · rw [abs_of_nonneg (sub_nonneg.2 h6), Bind.intDist_comm]; exact key2 _ _ (hmem n g1 s' hs') (hmem n g1 s hs) h6
    rw [ENNReal.ofReal_mul hl0] at h5
    exact h5.trans (mul_le_mul' g2 le_rfl)
  have : (𝓝[>] c).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, h⟩
  have h6 : Tendsto (fun c₁ => c₁ * ENNReal.ofReal |s - s'|) (𝓝[>] c) (𝓝 (c * ENNReal.ofReal |s - s'|)) :=
    ENNReal.Tendsto.mul_const (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto h6 (by filter_upwards [Ioo_mem_nhdsGT h] with c₁ hc₁ using key c₁ hc₁.1 hc₁.2)

end NonposCharge.Proofs.S10Loc
