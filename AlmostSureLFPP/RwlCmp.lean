import AlmostSureLFPP.RwlCnt
import NonposCharge.Proofs.S10LocB
import NonposCharge.Proofs.S10LimD

/-!
# Step C6, deterministic part 2: escape, comparison of the limits

* `esc_of`: the escape bound passes from `G n` to `F n` if short `F n`-curves have `G n`-partners.
* `cmp_of`: the comparison of limits from partners.
* `det`: for `D n`, `T n` with weights `e^{g n}`, `e^{g' n}` that have the same limit: contact at many levels and partners for the weighted metrics, and the escape bound for `D n`, give `S10Loc.Good` for `D n` and `T n`, and `C₀⁻¹ A ≤ B ≤ C₀ A` for all limits `A`, `B`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.S10Loc AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (isCurve_sub len_mono intDist_le_len_sub cbox_symm cbox_trans cbox_le)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Rwl
variable {d : ℕ}

/-! ### Elementary facts -/

theorem dist_le_intDist (F : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : F (x, y) ≤ intDist F U x y :=
  LQGMetric.MetricGeometry.edist_le_internalEDist _ (F.pt x) (F.pt y)

theorem intDist_univ {F : ExtMetric (Space d)} (hF : IsLocallyRegular F) (x y : Space d) : intDist F univ x y = F (x, y) := by
  rw [← hF.isLength x y, intDist, show F.pt '' univ = univ from image_univ_of_surjective fun z => ⟨F.val z, rfl⟩]

/-- a bound for all large `n` and one for each `n` give a bound for all `n` -/
theorem unif {p : ℕ → ℝ≥0∞ → Prop} (hp : ∀ n δ δ', δ' ≤ δ → p n δ → p n δ') (h1 : ∀ n, ∃ δ, 0 < δ ∧ p n δ) (h2 : ∃ δ, 0 < δ ∧ ∀ᶠ n in atTop, p n δ) : ∃ δ, 0 < δ ∧ ∀ n, p n δ := by
  obtain ⟨δ, hδ, h2⟩ := h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  have key : ∀ N : ℕ, ∃ δ, 0 < δ ∧ ∀ n < N, p n δ := fun N => by
    induction N with
    | zero => exact ⟨1, one_pos, by simp⟩
    | succ N ih =>
      obtain ⟨δ₁, h3, h4⟩ := ih
      obtain ⟨δ₂, h5, h6⟩ := h1 N
      refine ⟨min δ₁ δ₂, lt_min h3 h5, fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
      · exact hp _ _ _ (min_le_left _ _) (h4 n h)
      · exact hp _ _ _ (min_le_right _ _) h6
  obtain ⟨δ₁, h3, h4⟩ := key N
  refine ⟨min δ δ₁, lt_min hδ h3, fun n => ?_⟩
  rcases lt_or_ge n N with h | h
  · exact hp _ _ _ (min_le_right _ _) (h4 n h)
  · exact hp _ _ _ (min_le_left _ _) (hN n h)

theorem tendsto_near {u p : ℕ → Space d} {δ : ℕ → ℝ} {x : Space d} (hu : Tendsto u atTop (𝓝 x)) (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ᶠ n in atTop, p n ∈ cbox (u n) (δ n)) : Tendsto p atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ϱ, hϱ, h1⟩ := exists_obox_sub (d := d) (half_pos hε)
  filter_upwards [h, hδ.eventually (gt_mem_nhds hϱ), Metric.tendsto_nhds.1 hu _ (half_pos hε)] with n h2 h3 h4
  have h5 := h1 (u n) (p n) fun i => (h2 i).trans_lt h3
  linarith [dist_triangle (p n) (u n) x]

/-! ### Escape -/

/-- the clause `esc` of `S10Loc.Good` -/
def Esc (D : ℕ → ExtMetric (Space d)) : Prop :=
  ∀ V : Set (Space d), IsCompact V → ∀ ϱ : ℝ, 0 < ϱ → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ n, ∀ x ∈ V, ∀ y, y ∉ obox x ϱ → δ ≤ D n (x, y)

theorem esc_one {F : ExtMetric (Space d)} (hF : IsLocallyRegular F) {V : Set (Space d)} (hV : IsCompact V) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ x ∈ V, ∀ y, y ∉ obox x ϱ → δ ≤ F (x, y) :=
  ⟨_, hF.escape_pos V hV ϱ hϱ, fun x hx y hy => (iInf₂_le x hx).trans (iInf₂_le y hy)⟩

theorem esc_of {F G : ℕ → ExtMetric (Space d)} (hF : ∀ n, IsLocallyRegular (F n)) (hE : Esc G) {C₀ : ℝ} (hC : 0 < C₀) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hP : ∀ R : ℕ, ∀ᶠ n in atTop, AllPart (F n) (G n) R (1 : ℕ) C₀ (δ n)) : Esc F := by
  intro V hV ϱ hϱ
  refine unif (p := fun n c => ∀ x ∈ V, ∀ y, y ∉ obox x ϱ → c ≤ F n (x, y)) (fun n c c' hc h x hx y hy => hc.trans (h x hx y hy)) (fun n => esc_one (hF n) hV hϱ) ?_
  obtain ⟨m, hm⟩ := exists_bigPoly (Bind.isCompact_supNhd hV ϱ)
  obtain ⟨δ', hδ', hG⟩ := hE _ (Bind.isCompact_supNhd hV 1) (ϱ / 2) (by positivity)
  have hC0 : ENNReal.ofReal C₀ ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  refine ⟨min 1 (δ' / ENNReal.ofReal C₀), lt_min one_pos (ENNReal.div_pos hδ'.ne' ENNReal.ofReal_ne_top), ?_⟩
  filter_upwards [hP (2 ^ m), hδ.eventually (gt_mem_nhds (show (0 : ℝ) < min 1 (ϱ / 4) by positivity))] with n h1 h2 x hx y hy
  by_contra hlt
  rw [not_le, ← intDist_univ (hF n)] at hlt
  obtain ⟨Q, s, t, hQ, hs, ht, -, hl⟩ := Jon.exists_curve hlt
  have hx0 : Q s ∈ cbox x ϱ := by rw [hs]; exact Bind.self_mem_cbox x hϱ.le
  obtain ⟨u, hu, hmap, hsph⟩ := Bind.exists_exit hQ.1 (isCurve_continuousOn (hF n) hQ) hx0 (by rw [ht]; exact hy)
  have hl2 : (F n).len Q s u < min 1 (δ' / ENNReal.ofReal C₀) := (len_mono (F n) Q le_rfl hu.2).trans_lt hl
  have hfin : FinCurve (F n) (cbox 0 ((2 ^ m : ℕ) : ℝ)) Q s u := ⟨isCurve_sub hQ le_rfl hu.1 hu.2, (hl2.trans_le le_top).ne, fun v hv => by
    have h3 : Q v ∈ (bigPoly d m : Set (Space d)) := hm ⟨x, hx, hmap hv⟩
    rw [coe_bigPoly] at h3
    push_cast; exact h3⟩
  obtain ⟨P', a', b', hP', ha, hb, -, hlen⟩ := h1 Q s u hfin (by simpa using hl2.le.trans (min_le_left _ _))
  rw [hs] at ha
  have hd1 := h2.trans_le (min_le_left _ _)
  have hd2 := h2.trans_le (min_le_right _ _)
  have h4 : δ' ≤ G n (P' a', P' b') := hG n _ ⟨x, hx, cbox_le ha hd1.le⟩ _ fun h5 => hsph.2 fun i => by
    have h6 := abs_lt.1 (h5 i); have h7 := abs_le.1 (ha i); have h8 := abs_le.1 (hb i)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have h5 : G n (P' a', P' b') ≤ ENNReal.ofReal C₀ * (F n).len Q s u :=
    ((dist_le_intDist _ univ _ _).trans (NonposCharge.intDist_le_len hP' (mapsTo_univ _ _))).trans hlen
  have h6 : ENNReal.ofReal C₀ * (F n).len Q s u < δ' := by
    have h7 := hl2.trans_le (min_le_right _ _)
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top)] at h7
    rwa [mul_comm]
  exact absurd (h4.trans h5) (not_le.2 h6)

/-! ### Comparison of limits -/

theorem cmp_of {F G : ℕ → ExtMetric (Space d)} (hF : Good F) (hG : Good G) {A B : FamLSC d} (hA : ∀ E, Tendsto (fun n => (F n).fam E) atTop (𝓝 (A E))) (hB : ∀ E, Tendsto (fun n => (G n).fam E) atTop (𝓝 (B E)))
    {C₀ : ℝ} (hC : 0 < C₀) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hP : ∀ R M : ℕ, ∀ᶠ n in atTop, AllPart (F n) (G n) R M C₀ (δ n)) (x y : Space d) :
    famMet B (x, y) ≤ ENNReal.ofReal C₀ * famMet A (x, y) := by
  have hC0 : ENNReal.ofReal C₀ ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  rw [hF.famMet_eq hA, ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
  refine le_iInf fun E => ?_
  rcases eq_top_or_lt_top (ev A E x y) with h | h
  · rw [h, ENNReal.mul_top hC0]; exact le_top
  obtain ⟨u, v, hu, hv, huv⟩ := apr_ev hF.reg hA h
  obtain ⟨m, hm⟩ := exists_bigPoly E.isCompact
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ev A E x y < M := ENNReal.exists_nat_gt h.ne
  refine (hG.famMet_le hB (bigPoly d (m + 1)) x y).trans (ev_le hG.reg hB ?_)
  have key : ∀ n, ∃ p q : Space d, AllPart (F n) (G n) (2 ^ m : ℕ) M C₀ (δ n) → δ n < 1 → intDist (F n) E (u n) (v n) < M →
      p ∈ cbox (u n) (δ n) ∧ q ∈ cbox (v n) (δ n) ∧ intDist (G n) (bigPoly d (m + 1)) p q ≤ ENNReal.ofReal C₀ * intDist (F n) E (u n) (v n) := fun n => by
    by_cases hc : AllPart (F n) (G n) (2 ^ m : ℕ) M C₀ (δ n) ∧ δ n < 1 ∧ intDist (F n) E (u n) (v n) < M
    swap
    · exact ⟨0, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨P, a, b, hPc, hPE, ha, hb, hl⟩ := exists_geodesic_compact (hF.reg n) E.isCompact (h3.trans_le le_top)
    have hbox : MapsTo P (Icc a b) (cbox 0 ((2 : ℝ) ^ m)) := fun t ht => by have := hm (hPE ht); rwa [coe_bigPoly] at this
    obtain ⟨P', a', b', hP', ha', hb', htr, hlen⟩ := h1 P a b ⟨hPc, by rw [hl]; exact (h3.trans_le le_top).ne, fun t ht => by push_cast; exact hbox ht⟩ (by rw [hl, ENNReal.ofReal_natCast]; exact h3.le)
    refine ⟨P' a', P' b', fun _ _ _ => ⟨ha ▸ ha', hb ▸ hb', (NonposCharge.intDist_le_len hP' fun t ht => ?_).trans (hl ▸ hlen)⟩⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, h5⟩ := htr (mem_image_of_mem P' ht)
    refine bigPoly_near (y := P s) (hm (hPE hs)) (cbox_le h5 h2.le)
  choose p q hpq using key
  have hev : ∀ᶠ n in atTop, p n ∈ cbox (u n) (δ n) ∧ q n ∈ cbox (v n) (δ n) ∧ intDist (G n) (bigPoly d (m + 1)) (p n) (q n) ≤ ENNReal.ofReal C₀ * intDist (F n) E (u n) (v n) := by
    filter_upwards [hP (2 ^ m) M, hδ.eventually (gt_mem_nhds one_pos), huv _ hM] with n h1 h2 h3 using hpq n h1 h2 h3
  refine ⟨p, q, tendsto_near hu hδ (hev.mono fun n h => h.1), tendsto_near hv hδ (hev.mono fun n h => h.2.1), fun c' hc' => ?_⟩
  have h2 : ev A E x y < c' / ENNReal.ofReal C₀ := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact hc'
  filter_upwards [huv _ h2, hev] with n g1 g2
  refine g2.2.2.trans_lt ?_
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top)).1 g1

/-! ### The deterministic theorem -/

theorem good_sub {D : ℕ → ExtMetric (Space d)} (h : Good D) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Good fun n => D (φ n) where
  reg n := h.reg _
  esc V hV ϱ hϱ := by obtain ⟨δ, h1, h2⟩ := h.esc V hV ϱ hϱ; exact ⟨δ, h1, fun n => h2 _⟩
  spl V hV y r ε hr hε := by obtain ⟨η, h1, h2⟩ := h.spl V hV y r ε hr hε; exact ⟨η, h1, hφ.tendsto_atTop.eventually h2⟩

theorem good_of {D : ℕ → ExtMetric (Space d)} (h1 : ∀ n, IsLocallyRegular (D n)) (h2 : Esc D) (h3 : Cnt D) : Good D where
  reg := h1
  esc := h2
  spl V _ y r ε hr hε := by
    obtain ⟨η, hη, h⟩ := h3.spl h1 y r ε hr hε
    exact ⟨η, hη, h.mono fun n hn P P' a b a' b' hP _ hPl hP' _ hPl' => hn P P' a b a' b' hP hPl hP' hPl'⟩

theorem smul_le {A B : ExtMetric (Space d)} (hA : IsLocallyRegular A) (hB : IsLocallyRegular B) (g : C(Space d, ℝ)) {C : ℝ} (hC : 0 < C)
    (h : ∀ x y, weylMet B (ew g) (x, y) ≤ ENNReal.ofReal C * weylMet A (ew g) (x, y)) (x y : Space d) : B (x, y) ≤ ENNReal.ofReal C * A (x, y) := by
  let c : PosReal := ⟨C, hC⟩
  have h1 := (Nor.weylMet_le_iff (Nor.isLocallyRegular_smulMet hA c) hB (ew_cont g) (ew_pos g)).1 fun x y => by
    rw [Nor.weylMet_smulMet, smulMet_apply]; exact h x y
  simpa only [smulMet_apply] using h1 x y

theorem det {D T : ℕ → ExtMetric (Space d)} (hD : ∀ n, IsLocallyRegular (D n)) (hT : ∀ n, IsLocallyRegular (T n)) (hE : Esc D) {g g' : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)}
    (hg : Tendsto g atTop (𝓝 g₀)) (hg' : Tendsto g' atTop (𝓝 g₀)) (cD : Cnt fun n => weylMet (D n) (ew (g n))) (cT : Cnt fun n => weylMet (T n) (ew (g' n))) {C₀ : ℝ} (hC : 0 < C₀) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h1 : ∀ R M : ℕ, ∀ᶠ n in atTop, AllPart (weylMet (D n) (ew (g n))) (weylMet (T n) (ew (g' n))) R M C₀ (δ n)) (h2 : ∀ R M : ℕ, ∀ᶠ n in atTop, AllPart (weylMet (T n) (ew (g' n))) (weylMet (D n) (ew (g n))) R M C₀ (δ n)) :
    Good D ∧ Good T ∧ ∀ A B : FamLSC d, (∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (A F))) → (∀ F, Tendsto (fun n => (T n).fam F) atTop (𝓝 (B F))) →
      ∀ x y, famMet B (x, y) ≤ ENNReal.ofReal C₀ * famMet A (x, y) ∧ famMet A (x, y) ≤ ENNReal.ofReal C₀ * famMet B (x, y) := by
  have hD' : ∀ n, IsLocallyRegular (weylMet (D n) (ew (g n))) := fun n => weylMet_isLocallyRegular (hD n) (ew_cont _) (ew_pos _)
  have hT' : ∀ n, IsLocallyRegular (weylMet (T n) (ew (g' n))) := fun n => weylMet_isLocallyRegular (hT n) (ew_cont _) (ew_pos _)
  have gD : Good D := good_of hD hE (by simpa only [weyl_ew_neg (hD _)] using cD.weyl hD' hg.neg)
  have gD' := gD.weyl hg
  have gT' : Good fun n => weylMet (T n) (ew (g' n)) := good_of hT' (esc_of hT' gD'.esc hC hδ fun R => h2 R 1) cT
  have gT : Good T := by simpa only [weyl_ew_neg (hT _)] using gT'.weyl hg'.neg
  refine ⟨gD, gT, fun A B hA hB => ?_⟩
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  let _ := TopologicalSpace.metrizableSpaceMetric (FamLSC d)
  obtain ⟨⟨A', B'⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq fun n => ((weylMet (D n) (ew (g n))).fam, (weylMet (T n) (ew (g' n))).fam)
  have hA' := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hlim)
  have hB' := tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hlim)
  have sA : ∀ F, Tendsto (fun n => (D (φ n)).fam F) atTop (𝓝 (A F)) := fun F => (hA F).comp hφ.tendsto_atTop
  have sB : ∀ F, Tendsto (fun n => (T (φ n)).fam F) atTop (𝓝 (B F)) := fun F => (hB F).comp hφ.tendsto_atTop
  have eA := (good_sub gD hφ).famMet_weyl sA (hg.comp hφ.tendsto_atTop) hA'
  have eB := (good_sub gT hφ).famMet_weyl sB (hg'.comp hφ.tendsto_atTop) hB'
  have rA := gD.isLocallyRegular hA
  have rB := gT.isLocallyRegular hB
  have hδ' := hδ.comp hφ.tendsto_atTop
  have k1 := cmp_of (good_sub gD' hφ) (good_sub gT' hφ) hA' hB' hC hδ' fun R M => hφ.tendsto_atTop.eventually (h1 R M)
  have k2 := cmp_of (good_sub gT' hφ) (good_sub gD' hφ) hB' hA' hC hδ' fun R M => hφ.tendsto_atTop.eventually (h2 R M)
  rw [eA, eB] at k1 k2
  exact fun x y => ⟨smul_le rA rB g₀ hC k1 x y, smul_le rB rA g₀ hC k2 x y⟩

end AlmostSureLFPP.Rwl
