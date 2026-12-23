import NonposCharge.Proofs.S09LocA

/-!
# Lemma 9.2 (`lem:locreg`), part (c)

Geodesics in compact sets, lower semicontinuity and convergence of internal distances for `F_n ↓ F`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem intDist_le_len {D : ExtMetric (Space d)} {U : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b)
    (hU : MapsTo P (Icc a b) U) : intDist D U (P a) (P b) ≤ D.len P a b :=
  internalEDist_le_curveLength hP.1 hP.2 fun t ht => ⟨P t, hU ht, rfl⟩

/-- Below any bound larger than the internal distance there is a path in `U` parametrized with speed at most `1`. -/
theorem exists_unit_path {D : ExtMetric (Space d)} {U : Set (Space d)} {x y : Space d} {c : ℝ≥0∞}
    (h : intDist D U x y < c) : ∃ (l : ℝ) (P : ℝ → Space d), 0 ≤ l ∧ MapsTo P (Icc 0 l) U ∧ P 0 = x ∧ P l = y ∧
      ENNReal.ofReal l < c ∧ ∀ s ∈ Icc 0 l, ∀ s' ∈ Icc 0 l, D (P s, P s') ≤ ENNReal.ofReal |s - s'| := by
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  have hc : ContinuousOn γ.1.extend (Icc 0 1) := γ.1.continuous_extend.continuousOn
  have hL : curveLength γ.1.extend 0 1 ≠ ∞ := (hγ.trans_le le_top).ne
  obtain ⟨-, -, h0, h1, hS⟩ := lengthParam_props zero_le_one hc hL (S := D.pt '' U) fun t ht => by
    rw [γ.1.extend_apply ht]; exact γ.2 ⟨t, ht⟩
  refine ⟨(curveLength γ.1.extend 0 1).toReal, D.val ∘ lengthParam γ.1.extend 0 1, ENNReal.toReal_nonneg, ?_, ?_, ?_, ?_,
    lip_iff.1 (lipschitzOnWith_lengthParam zero_le_one hc hL)⟩
  · intro t ht
    obtain ⟨z, hz, he⟩ := hS ht
    change D.val (lengthParam γ.1.extend 0 1 t) ∈ U
    rw [← he]; exact hz
  · exact congrArg D.val (h0.trans γ.1.extend_zero)
  · exact congrArg D.val (h1.trans γ.1.extend_one)
  · rw [ENNReal.ofReal_toReal hL]; exact hγ

/-- Limits of paths of bounded length in decreasing compact sets. -/
theorem limit_paths_decreasing {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)}
    {G : ℕ → Set (Space d)} (hG : ∀ n, IsCompact (G n)) (hanti : Antitone G) (hF : ⋂ n, G n = F) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (P : ℕ → ℝ → Space d) (l : ℕ → ℝ) (hl : ∀ n, 0 ≤ l n)
    (hPG : ∀ n, MapsTo (P n) (Icc 0 (l n)) (G (k n)))
    (hP : ∀ n, ∀ s ∈ Icc 0 (l n), ∀ s' ∈ Icc 0 (l n), D (P n s, P n s') ≤ ENNReal.ofReal |s - s'|) {x₀ y₀ : Space d}
    (hx : Tendsto (fun n => P n 0) atTop (𝓝 x₀)) (hy : Tendsto (fun n => P n (l n)) atTop (𝓝 y₀)) {c : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞}
    (hlc : ∀ n, ENNReal.ofReal (l n) ≤ c n) (hc : Tendsto c atTop (𝓝 c₀)) (hc₀ : c₀ < ∞) :
    ∃ (Q : ℝ → Space d) (l₀ : ℝ), D.IsCurve Q 0 l₀ ∧ MapsTo Q (Icc 0 l₀) F ∧ Q 0 = x₀ ∧ Q l₀ = y₀ ∧ D.len Q 0 l₀ ≤ c₀ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds (ENNReal.lt_add_right hc₀.ne one_ne_zero)))
  have hC : c₀ + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hc₀.ne, ENNReal.one_ne_top⟩
  have hbd : ∀ n, l (n + N) ∈ Icc 0 (c₀ + 1).toReal := fun n =>
    ⟨hl _, (ENNReal.ofReal_le_iff_le_toReal hC).1 ((hlc _).trans (hN _ (Nat.le_add_left _ _)).le)⟩
  obtain ⟨l₀, hl₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hbd
  have hψ' : Tendsto (fun n => ψ n + N) atTop atTop := 
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hψ.tendsto_atTop
  obtain ⟨φ, Q, hφ, hunif, hlip, hend, hlen⟩ := limit_paths hD (hG 0) (fun n => P (ψ n + N)) (fun n => l (ψ n + N)) l₀
    (fun n => hl _) (fun n => (hPG _).mono_right (hanti (Nat.zero_le _))) (fun n => hP _) hlim
  have hsub : Tendsto (fun n => ψ (φ n) + N) atTop atTop := hψ'.comp hφ.tendsto_atTop
  refine ⟨Q, l₀, ⟨hl₀.1, (lip_iff.2 hlip).continuousOn⟩, fun s hs => ?_, ?_, tendsto_nhds_unique hend (hy.comp hsub),
    hlen.trans ?_⟩
  · rw [← hF]
    refine mem_iInter.2 fun m => (hG m).isClosed.mem_of_tendsto (hunif.tendsto_at hs) ?_
    filter_upwards [(hk.comp hsub).eventually_ge_atTop m] with n hn
    exact hanti hn (hPG _ ⟨le_min hs.1 (hl _), min_le_right _ _⟩)
  · refine tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.2 hl₀.1)) ((hx.comp hsub).congr fun n => ?_)
    change P _ 0 = P _ (min 0 (l _))
    rw [min_eq_left (hl _)]
  · exact le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal (hlim.comp hφ.tendsto_atTop)) (hc.comp hsub) fun n => hlc _

/-- Distances below `c` for infinitely many `n` give a distance at most `c` in the limit. -/
theorem intDist_le_of_frequently {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)}
    {G : ℕ → Set (Space d)} (hG : ∀ n, IsCompact (G n)) (hanti : Antitone G) (hF : ⋂ n, G n = F)
    {x y : ℕ → Space d} {x₀ y₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) {c : ℝ≥0∞}
    (hc : ∃ᶠ n in atTop, intDist D (G n) (x n) (y n) < c) : intDist D F x₀ y₀ ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hc
  choose l P hl hPG h0 h1 hlc hlip using fun n => exists_unit_path (h n)
  obtain ⟨Q, l₀, hQ, hQF, hQ0, hQ1, hlen⟩ := limit_paths_decreasing hD hG hanti hF φ hφ.tendsto_atTop P l hl hPG hlip
    ((hx.comp hφ.tendsto_atTop).congr fun n => (h0 n).symm) ((hy.comp hφ.tendsto_atTop).congr fun n => (h1 n).symm)
    (c := fun _ => c) (fun n => (hlc n).le) tendsto_const_nhds (lt_top_iff_ne_top.2 hc')
  rw [← hQ0, ← hQ1]
  exact (intDist_le_len hQ hQF).trans hlen

theorem exists_geodesic_compact {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)} (hF : IsCompact F)
    {x y : Space d} (h : intDist D F x y < ∞) : ∃ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b ∧ MapsTo P (Icc a b) F ∧
        P a = x ∧ P b = y ∧ D.len P a b = intDist D F x y := by
  have hc : Tendsto (fun n : ℕ => intDist D F x y + ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 (intDist D F x y)) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using tendsto_const_nhds.add h1
  choose l P hl hPG h0 h1 hlc hlip using fun n : ℕ => exists_unit_path (D := D) (U := F) (x := x) (y := y)
    (ENNReal.lt_add_right h.ne (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne')
  obtain ⟨Q, l₀, hQ, hQF, hQ0, hQ1, hlen⟩ := limit_paths_decreasing hD (G := fun _ => F) (fun _ => hF) antitone_const
    (iInter_const F) id tendsto_id P l hl hPG hlip (tendsto_const_nhds.congr fun n => (h0 n).symm)
    (tendsto_const_nhds.congr fun n => (h1 n).symm) (fun n => (hlc n).le) hc h
  refine ⟨Q, 0, l₀, hQ, hQF, hQ0, hQ1, hlen.antisymm ?_⟩
  rw [← hQ0, ← hQ1]
  exact intDist_le_len hQ hQF

theorem intDist_le_liminf {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)}
    {G : ℕ → Set (Space d)} (hG : ∀ n, IsCompact (G n)) (hanti : Antitone G) (hF : ⋂ n, G n = F)
    {x y : ℕ → Space d} {x₀ y₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    intDist D F x₀ y₀ ≤ liminf (fun n => intDist D (G n) (x n) (y n)) atTop :=
  le_of_forall_gt_imp_ge_of_dense fun _ hc =>
    intDist_le_of_frequently hD hG hanti hF hx hy (frequently_lt_of_liminf_lt (by isBoundedDefault) hc)

theorem tendsto_intSetDist {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)}
    {G : ℕ → Set (Space d)} (hG : ∀ n, IsCompact (G n)) (hanti : Antitone G) (hF : ⋂ n, G n = F)
    {A B : ℕ → Set (Space d)} (hA : ∀ n, IsCompact (A n)) (hB : ∀ n, IsCompact (B n)) (hA' : Antitone A) (hB' : Antitone B) :
    Tendsto (fun n => intSetDist D (G n) (A n) (B n)) atTop (𝓝 (intSetDist D F (⋂ n, A n) (⋂ n, B n))) := by
  have hmono : Monotone fun n => intSetDist D (G n) (A n) (B n) := fun n m hnm =>
    le_iInf₂ fun x hx => le_iInf₂ fun y hy => (iInf₂_le x (hA' hnm hx)).trans ((iInf₂_le y (hB' hnm hy)).trans
      (internalEDist_anti (image_mono (hanti hnm)) _ _))
  have hle : ∀ n, intSetDist D (G n) (A n) (B n) ≤ intSetDist D F (⋂ n, A n) (⋂ n, B n) := fun n =>
    le_iInf₂ fun x hx => le_iInf₂ fun y hy => (iInf₂_le x (mem_iInter.1 hx n)).trans ((iInf₂_le y (mem_iInter.1 hy n)).trans
      (internalEDist_anti (image_mono (hF ▸ iInter_subset G n)) _ _))
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun n => (hle n).trans_lt hc⟩
  by_contra hcon
  have hcon' : ∀ n, intSetDist D (G n) (A n) (B n) ≤ c := fun n => by
    by_contra h
    exact hcon (eventually_atTop.2 ⟨n, fun m hm => (not_le.1 h).trans_le (hmono hm)⟩)
  obtain ⟨c', hc1, hc2⟩ := exists_between hc
  have h1 : ∀ n, ∃ x ∈ A n, ∃ y ∈ B n, intDist D (G n) x y < c' := fun n => by
    simpa only [intSetDist, iInf_lt_iff, exists_prop] using (hcon' n).trans_lt hc1
  choose x hx y hy hxy using h1
  obtain ⟨p, -, φ, hφ, hp⟩ := ((hA 0).prod (hB 0)).tendsto_subseq fun n =>
    (⟨hA' (Nat.zero_le n) (hx n), hB' (Nat.zero_le n) (hy n)⟩ : (x n, y n) ∈ A 0 ×ˢ B 0)
  have hpx : Tendsto (x ∘ φ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hpy : Tendsto (y ∘ φ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  have hF' : ⋂ n, G (φ n) = F := hF ▸ hanti.iInter_comp_tendsto_atTop hφ.tendsto_atTop
  have hpA : p.1 ∈ ⋂ n, A n := mem_iInter.2 fun m => (hA m).isClosed.mem_of_tendsto hpx <| by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with n hn using hA' hn (hx _)
  have hpB : p.2 ∈ ⋂ n, B n := mem_iInter.2 fun m => (hB m).isClosed.mem_of_tendsto hpy <| by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with n hn using hB' hn (hy _)
  have h2 := intDist_le_of_frequently hD (G := fun n => G (φ n)) (fun n => hG _) (hanti.comp_monotone hφ.monotone) hF'
    hpx hpy (Frequently.of_forall fun n => hxy (φ n))
  exact absurd (((iInf₂_le _ hpA).trans (iInf₂_le _ hpB)).trans h2) (not_le.2 hc2)

end NonposCharge.Proofs
