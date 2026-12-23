import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindGeom

/-!
# `prop:binding`, assembly, part 2: the skeleton, the slab hypothesis, and elementary choices of constants
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

/-! ### Limits in the scale -/

theorem tendsto_two_pow (c : ℝ) {m : ℝ} (hm : 0 < m) : Tendsto (fun J : ℕ => (2 : ℝ) ^ (c - m * (J : ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun J : ℕ => c - m * (J : ℝ)) atTop atBot :=
    tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hm))
  exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp h

theorem eventually_two_pow (c : ℝ) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) : ∀ᶠ J : ℕ in atTop, (2 : ℝ) ^ (c - m * (J : ℝ)) ≤ δ :=
  ((tendsto_two_pow c hm).eventually (gt_mem_nhds hδ)).mono fun _ h => h.le

theorem eventually_two_pow' (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ J : ℕ in atTop, (2 : ℝ) ^ (c - (J : ℝ)) ≤ δ := by
  simpa using eventually_two_pow c one_pos hδ

theorem eventually_div (C : ℝ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : ∀ᶠ J : ℕ in atTop, C / J * a ≤ δ := by
  have h : Tendsto (fun J : ℕ => C / (J : ℝ) * a) atTop (𝓝 (0 * a)) := (tendsto_const_div_atTop_nhds_zero_nat C).mul_const a
  rw [zero_mul] at h
  exact (h.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le

theorem exists_notMem_obox {x y : Space d} (h : x ≠ y) : ∃ δ : ℝ, 0 < δ ∧ y ∉ obox x δ := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h'; push Not at h'; exact h (PiLp.ext h')
  exact ⟨|y i - x i|, abs_pos.2 (sub_ne_zero.2 hi.symm), fun h' => (h' i).false⟩

theorem eventually_notMem_obox {x y : Space d} (h : x ≠ y) (c : ℝ) : ∀ᶠ J : ℕ in atTop, y ∉ obox x ((2 : ℝ) ^ (c - (J : ℝ))) := by
  obtain ⟨δ, hδ, h'⟩ := exists_notMem_obox h
  exact (eventually_two_pow' c hδ).mono fun J hJ h1 => h' (obox_mono hJ h1)

/-- The modulus of injectivity of a path. -/
theorem exists_modulus {N : ℝ → Space d} {l η : ℝ} (hN : ContinuousOn N (Icc 0 l)) (hi : InjOn N (Icc 0 l)) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Icc 0 l, ∀ r' ∈ Icc 0 l, N r' ∈ cbox (N r) δ → |r - r'| ≤ η := by
  obtain ⟨K, hKdef⟩ : ∃ K : Set (ℝ × ℝ), K = (Icc 0 l ×ˢ Icc 0 l) ∩ {p | η ≤ |p.1 - p.2|} := ⟨_, rfl⟩
  have hK : IsCompact K := hKdef ▸ (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (by fun_prop))
  have hm : ∀ p : ℝ × ℝ, p ∈ K ↔ (p.1 ∈ Icc 0 l ∧ p.2 ∈ Icc 0 l) ∧ η ≤ |p.1 - p.2| := fun p => by rw [hKdef]; rfl
  have g1 : ContinuousOn (fun p : ℝ × ℝ => N p.1) K := hN.comp continuous_fst.continuousOn fun p hp => ((hm p).1 hp).1.1
  have g2 : ContinuousOn (fun p : ℝ × ℝ => N p.2) K := hN.comp continuous_snd.continuousOn fun p hp => ((hm p).1 hp).1.2
  have hg : ContinuousOn (fun p : ℝ × ℝ => ‖N p.2 - N p.1‖) K := (g2.sub g1).norm
  rcases K.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun r hr r' hr' _ => not_lt.1 fun h => ?_⟩
    have : ((r, r') : ℝ × ℝ) ∈ K := (hm _).2 ⟨⟨hr, hr'⟩, h.le⟩
    rw [h0] at this; exact this
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hg
    have hp' := (hm p).1 hp
    have hpos : 0 < ‖N p.2 - N p.1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => by
      have h1 := hi hp'.1.2 hp'.1.1 h
      have h2 := hp'.2
      rw [h1, sub_self, abs_zero] at h2; linarith)
    refine ⟨‖N p.2 - N p.1‖ / (2 * (√d + 1)), by positivity, fun r hr r' hr' h => not_lt.1 fun h' => ?_⟩
    have h1 : ‖N p.2 - N p.1‖ ≤ ‖N r' - N r‖ := hmin (a := (r, r')) ((hm _).2 ⟨⟨hr, hr'⟩, h'.le⟩)
    have h2 := norm_sub_le_of_forall_abs_le h
    have h3 : √d * (‖N p.2 - N p.1‖ / (2 * (√d + 1))) ≤ ‖N p.2 - N p.1‖ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.sqrt_nonneg d]
    linarith

theorem gFun_le_zero (ξ q : ℝ) (η : ℕ → Space d → ℝ) (l : ℕ) (y : Space d) : gFun ξ q η ⊤ l y ≤ gFun ξ q η ⊤ 0 y := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs with h1 h2 h2
  exacts [le_rfl, absurd ⟨Nat.zero_le _, h1.2⟩ h2, zero_le, le_rfl]

theorem exists_bound_of_finite {Θ : Set (Space d)} (hΘ : Θ.Finite) {g : Space d → ℝ≥0∞} (hg : ∀ y ∈ Θ, g y < ∞) :
    ∃ G : ℝ, 0 < G ∧ ∀ y ∈ Θ, g y ≤ ENNReal.ofReal G := by
  refine ⟨∑ y ∈ hΘ.toFinset, (g y).toReal + 1, by positivity, fun y hy => ?_⟩
  rw [← ENNReal.ofReal_toReal (hg y hy).ne]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Finset.single_le_sum (f := fun y => (g y).toReal) (fun _ _ => ENNReal.toReal_nonneg) (hΘ.mem_toFinset.2 hy)
  linarith

theorem Conn.zeta_pt (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) (t : ℝ) : c.zeta (c.pt t) = t := by
  have : c.pt t c.i₀ - c.v c.i₀ = c.sg * t := by simp [Conn.pt]
  rw [Conn.zeta, this]
  rcases hs with h | h <;> rw [h] <;> ring

theorem Conn.pt_mem_seg (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) {t α β : ℝ} (h : t ∈ Icc α β) : c.pt t ∈ c.seg α β :=
  ⟨fun i hi => by simp [Conn.pt, hi], by rw [c.zeta_pt hs]; exact h⟩

theorem shell_sub_int : (cbox (0 : Space d) 6.5 \ obox 0 4.5) ⊆ interior annA := by
  have h : IsOpen (obox (0 : Space d) 16 \ cbox 0 (1 / 16)) := (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (HigherDimLFPP.DGZ.isClosed_cbox _ _)
  refine fun x hx => interior_maximal (s := annA) ?_ h ⟨cbox_subset_obox (by norm_num) hx.1, fun h' => hx.2 (cbox_subset_obox (by norm_num) h')⟩
  exact fun y hy => ⟨HigherDimLFPP.DGZ.obox_subset_cbox _ _ hy.1, fun h' => hy.2 (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h')⟩

/-! ### The skeleton -/

theorem exists_skel (hM : InMark) (s2 : Step02) (s3 : Step03) (hd : 3 ≤ d) {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E)
    (hmarks : ∀ U : Set (Space d), IsOpen U → U.Nonempty → U ⊆ cbox 0 12 → HasMark D E U) {N : ℝ → Space d} {lN : ℝ} (hlN : 0 < lN)
    (hN : ContinuousOn N (Icc 0 lN)) (hi : InjOn N (Icc 0 lN)) (hm : MapsTo N (Icc 0 lN) (cbox 0 6 \ obox 0 5)) {n : ℕ} (hn : 2 ≤ n) {ϱ₀ : ℝ} (hϱ₀ : 0 < ϱ₀) :
    ∃ S : Skel d, IsSkel D E S ∧ S.N = N ∧ S.lN = lN ∧ S.n = n ∧ S.ϱ ≤ ϱ₀ := by
  obtain ⟨ϱ, rm, rp, hϱ, hcells⟩ := s2 hd N lN hlN hN hi hm n hn ϱ₀ hϱ₀
  have hcenter : ∀ i ∈ Finset.Ioo 0 n, (i * (lN / n) : ℝ) ∈ Icc 0 lN := fun i hi => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioo.1 hi).2.le
    have h2 := mul_le_mul_of_nonneg_right h1 (div_pos hlN hn0).le
    have h3 : (n : ℝ) * (lN / n) = lN := by field_simp
    exact ⟨by positivity, by linarith⟩
  -- the skeleton with marks and connectors which do not matter
  have key : ∀ i ∈ Finset.Ioo 0 n, ∃ (J : ℝ → Space d) (a b : ℝ) (F : Polycube d) (κ cm : ℝ) (c₁ c₂ : Conn d),
      ∀ S : Skel d, S.N = N → S.lN = lN → S.n = n → S.ϱ = ϱ → S.rm = rm → S.rp = rp → S.J i = J → S.a i = a → S.b i = b → S.F i = F → S.κ i = κ →
        S.cm i = cm → S.c₁ i = c₁ → S.c₂ i = c₂ → IsCellFill D E S i := by
    intro i hi'
    set z := N (i * (lN / n)) with hz
    have hc : ∀ S : Skel d, S.N = N → S.lN = lN → S.n = n → S.ϱ = ϱ → S.rm = rm → S.rp = rp → IsCells S := hcells
    -- facts on the cell which do not depend on the marks
    have hfacts : 0 < ϱ ∧ ϱ ≤ 1 / 16 ∧ N (rm i) ∈ lsph z ϱ ∧ N (rp i) ∈ lsph z ϱ ∧ N (rm i) ≠ N (rp i) := by
      obtain ⟨J, a, b, F, r, cm, -⟩ := hM hd D E hD hE (obox 0 1) (HigherDimLFPP.DGZ.isOpen_obox _ _)
        (hmarks _ (HigherDimLFPP.DGZ.isOpen_obox _ _) (obox_nonempty 0 one_pos)
          fun x hx => cbox_le (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hx) (by norm_num))
      let c₀ : Conn d := ⟨0, ⟨0, by omega⟩, 1, 1, ∅⟩
      have h := hc ⟨N, lN, n, rm, rp, ϱ, fun _ => J, fun _ => a, fun _ => b, fun _ => F, fun _ => r, fun _ => cm, fun _ => c₀, fun _ => c₀⟩ rfl rfl rfl rfl rfl rfl
      refine ⟨h.rho_pos, h.rho_le, h.rm_bd i hi', h.rp_bd i hi', fun he => ?_⟩
      obtain ⟨h0, h1⟩ := Finset.mem_Ioo.1 hi'
      have h2 := h.inj ⟨(h.rm_pos h0 h1.le).le, h.rm_le h0 h1.le⟩ ⟨h.rp_nonneg h1, (h.rp_lt h1).le⟩ he
      have h3 := h.rm_lt i hi'; have h4 := h.lt_rp i hi'
      change rm i = rp i at h2; change rm i < _ at h3; change _ < rp i at h4
      linarith
    obtain ⟨hϱ0, hϱ16, hb₁, hb₂, hne⟩ := hfacts
    have hcell : obox z ϱ ⊆ cbox 0 12 := fun x hx =>
      cbox_le (cbox_trans (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hx) (hm (hcenter i hi')).1) (by linarith)
    obtain ⟨J, a, b, F, r, cm, hJ, hJi, hJm, hJne, hFU, hJF, hr, hcm, hdis, hB₁, hB₂, hl0, hl1, hgap⟩ :=
      hM hd D E hD hE (obox z ϱ) (HigherDimLFPP.DGZ.isOpen_obox _ _) (hmarks _ (HigherDimLFPP.DGZ.isOpen_obox _ _) (obox_nonempty z hϱ0) hcell)
    have hJc := isCurve_continuousOn hE hJ
    have hFU' : interior (F : Set (Space d)) ⊆ obox z ϱ := interior_subset.trans hFU
    obtain ⟨c₁, c₂, g1, g2, g3, g4, g5, g6, g7⟩ := s3 hd z ϱ hϱ0 _ hb₁ _ hb₂ hne J a b r hJ.1 hJc hJi hJm hr hdis (hB₁.trans hFU') (hB₂.trans hFU')
    refine ⟨J, a, b, F, r, cm, c₁, c₂, ?_⟩
    intro S e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    have er : S.N (S.r i) = z := by rw [Skel.r, e1, e2, e3]
    have em : S.mark i = J '' Icc a b := by rw [Skel.mark, e7, e8, e9]
    have ec : S.cell i = cbox z ϱ := by rw [Skel.cell, er, e4]
    constructor
    · rw [e7, e8, e9]; exact hJ
    · rw [e7, e8, e9]; exact hJc
    · rw [e7, e8, e9]; exact hJne
    · rw [em, er, e4]; exact image_subset_iff.2 hJm
    · rw [e7, e8, e9]; exact hl0
    · rw [e7, e8, e9]; exact hl1
    · rw [e11]; exact hr
    · rw [e12]; exact hcm
    · rw [em, e10]; exact image_subset_iff.2 hJF
    · rw [e7, e8, e9, e10, e11, e12]; exact hgap
    · rw [e13, ec, e1, e5, e7, e8, e11]; exact g1
    · rw [e14, ec, e1, e6, e7, e9, e11]; exact g2
    · rw [e13, em, e7, e8, e11]; exact g3
    · rw [e14, em, e7, e9, e11]; exact g4
    · rw [e13, em]; exact g5
    · rw [e14, em]; exact g6
    · rw [e13, e14]; exact g7
  have h1 : 1 ∈ Finset.Ioo 0 n := Finset.mem_Ioo.2 ⟨one_pos, by omega⟩
  have key' : ∀ i, ∃ (J : ℝ → Space d) (a b : ℝ) (F : Polycube d) (κ cm : ℝ) (c₁ c₂ : Conn d), i ∈ Finset.Ioo 0 n →
      ∀ S : Skel d, S.N = N → S.lN = lN → S.n = n → S.ϱ = ϱ → S.rm = rm → S.rp = rp → S.J i = J → S.a i = a → S.b i = b → S.F i = F → S.κ i = κ →
        S.cm i = cm → S.c₁ i = c₁ → S.c₂ i = c₂ → IsCellFill D E S i := by
    intro i
    by_cases hi' : i ∈ Finset.Ioo 0 n
    · obtain ⟨J, a, b, F, κ, cm, c₁, c₂, h⟩ := key i hi'
      exact ⟨J, a, b, F, κ, cm, c₁, c₂, fun _ => h⟩
    · obtain ⟨J, a, b, F, κ, cm, c₁, c₂, -⟩ := key 1 h1
      exact ⟨J, a, b, F, κ, cm, c₁, c₂, fun h => absurd h hi'⟩
  choose J a b F κ cm c₁ c₂ hall using key'
  exact ⟨⟨N, lN, n, rm, rp, ϱ, J, a, b, F, κ, cm, c₁, c₂⟩, ⟨hcells _ rfl rfl rfl rfl rfl rfl,
    fun i hi' => hall i hi' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, hϱ⟩

/-! ### The slab hypothesis and the weight -/

theorem slabContact_of (hSl : InSlab) (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D →
      IsLocallyRegular E → Certified ξ q L ⊤ η D E → (∀ p, E p ≤ D p) → ∀ (h : ℝ), 0 < h → h < 1 / 8 → ∀ (l j : ℕ), L ≤ l → l < j →
      (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32 → ∀ (lam M : ℝ) (f : Space d → ℝ), 0 < lam → lam < 1 → IsBump f → (∀ x, lam ≤ Real.exp (-ξ * f x)) →
      lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j) ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) → 0 ≤ M → ∀ Θ : Set (Space d),
      (∀ y ∈ Θ, ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + 2 * L * gFun ξ q η ⊤ l y ≤ ENNReal.ofReal M) →
      SlabContact ξ f D E lam h ((2 : ℝ) ^ (5 - (l : ℝ))) ((2 : ℝ) ^ (-(j : ℝ))) (lam * M) (2 * C * L ^ 2 / h * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) Θ := by
  obtain ⟨C, hC, H⟩ := hSl hd hξ q
  refine ⟨C, hC, fun L η D E hη hD hE hcert hle h hh hh8 l j hLl hlj hlh lam M f hlam hlam1 hf hlow hj hM Θ hΘ => ?_⟩
  intro v hv i₀ hon hoff P s s' hU hPs hends y hy hyv
  obtain ⟨σ, hσ, hle'⟩ := H L η D E hη hD hE hcert hle v h ⟨hh, hh8⟩ hv i₀ l j hLl hlj hlh lam f ⟨hlam, hlam1⟩ hf hlow hon (fun x hx hx' => hoff x hx.1 hx.2 hx') P s s'
    hU.curve (fun t ht => hPs t ht) hU.unit hends y hyv
  refine ⟨σ, hσ, hle'.trans ?_⟩
  have hs : 0 ≤ s' - s := sub_nonneg.2 hU.curve.1
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hlam.le]
  refine add_le_add (mul_le_mul' le_rfl (hΘ y hy)) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hs))
  have h1 : 0 ≤ C * (L : ℝ) ^ 2 / h := by positivity
  have h2 := mul_le_mul_of_nonneg_left hj h1
  have h3 : 2 * C * (L : ℝ) ^ 2 / h * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) = 2 * (C * (L : ℝ) ^ 2 / h * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) := by ring
  rw [h3, mul_add]; linarith

theorem isWeight_of_profile [NeZero d] {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {b₀ : ℕ} {A Ap V Vp K₀ J₀ : Set (Space d)} {lam mu ρ : ℝ} {v : TestNoise d}
    (hp : IsProfile K ξ b₀ A Ap V Vp lam mu v) (hA : K₀ ⊆ A) (hV : J₀ ⊆ V) (hAp : Ap ⊆ supNhd K₀ ρ) (hVp : Vp ⊆ supNhd J₀ ρ)
    (hK : IsCompact K₀) (hJ : IsCompact J₀) : IsWeight ξ (v.T K) lam mu ρ K₀ J₀ where
  bump := hp.bump
  lower := hp.lower
  on_core x hx := hp.on_core x (hA hx)
  on_mark x hx := hp.on_mark x (hV hx)
  off_core x hx := hp.off_core x fun h => hx (hAp h)
  supp := by
    refine closure_minimal (fun x hx => ?_) (isCompact_supNhd (hK.union hJ) ρ).isClosed
    rw [supNhd_union]
    by_contra h
    have h1 := hp.off x fun h' => h (h'.elim (fun h' => Or.inl (hAp h')) fun h' => Or.inr (hVp h'))
    rw [Real.exp_eq_one_iff] at h1
    exact hx (by simpa [hξ.ne'] using h1)

end NonposCharge.Proofs.Bind
