import PositiveQMetric.S11.LFPPCoupling
import PositiveQMetric.S11.LargeBarriers

/-!
# The almost-sure facts of SV-11.2–SV-11.4 and SV-11.9 on the actual coupling

Paper §12.1–12.2, text lines 2154–2231 and 2286–2300. On the enhanced coupling of the actual LFPP
arrays (`S11LFPPCoupling`), almost surely:

* every retained doubled-cube crossing is positive (`ae_annPos`, from Theorem 11.1(2));
* the retained crossings of `B_(2^(j+1)) \ B_(2^j)` tend to infinity (`ae_large`, SV-11.4, from
  Theorem 11.1(1)–(2) and F-0's Lemma 2.1);
* every retained rational point limit and every retained core mass is finite (`ae_ratFin`,
  `ae_coreFin`, from (12.1) and Proposition 8.2's moments);
* the retained success bits have dyadic annular density at every point and exact rational
  centres (`ae_density`, SV-11.3, Lemma 2.9 through E-24);
* the retained menu errors vanish at every rational centre (`ae_menu`, SV-11.9, from (12.1)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

namespace S11LFPPCoupling

variable (C : S11LFPPCoupling p ε I2 I8)

/-- Index of the boundary coordinate. -/
abbrev bIdx (V W : RationalCube p.d) : S11ScalarIndex p.d I8.Core := .inl (V, W)
/-- Index of the rational point coordinate. -/
abbrev pIdx (x y : Fin p.d → ℚ) : S11ScalarIndex p.d I8.Core := .inr (.inr (.inl (x, y)))
/-- Index of the core mass coordinate. -/
abbrev cIdx (c : I8.Core) : S11ScalarIndex p.d I8.Core := .inr (.inr (.inr (.inr (.inr c))))
/-- Index of the success bit for parameter `j`, centre `z`, level `m`. -/
abbrev aIdx (j : ℕ) (z : Fin p.d → ℚ) (m : ℕ) : S11AnnularIndex p.d := (z, ⟨1, one_pos⟩, Nat.pair j m)

theorem conv_scal : ∀ᵐ ω ∂C.P, ∀ s,
    Tendsto (fun k => C.scal k s ω) atTop (𝓝 (C.scalLim s ω)) :=
  C.conv.mono fun _ h s => h (.inr (.inl s))

theorem conv_bit : ∀ᵐ ω ∂C.P, ∀ A,
    Tendsto (fun k => C.bitk k A ω) atTop (𝓝 (C.bitLim A ω)) :=
  C.conv.mono fun _ h A => h (.inr (.inr (.inl A)))

/-- Theorem 11.1(2): every retained doubled-cube crossing is positive. -/
theorem ae_annPos (I2c : S11InverseCrossingLFPP p) (hε : Tendsto ε atTop smallScales) :
    ∀ᵐ ω ∂C.P, ∀ U : RationalCube p.d, 0 < C.scalLim (bIdx U (boundaryDoubleCube U)) ω := by
  refine ae_all_iff.mpr fun U => ?_
  obtain ⟨K, hK, hev⟩ := I2c U (boundaryDoubleCube U) (boundaryDoubleCube_buffer U) 1 one_pos
  apply s11_retained_scalar_positive C.P (fun k => C.scal k (bIdx U (boundaryDoubleCube U)))
    (C.scalLim _) (fun k => C.measurable_scal k _) (C.measurable_scalLim _)
    (C.conv_scal.mono fun _ h => h _) (p := -1) (by norm_num) hK
  filter_upwards [(C.tendsto_cutoff hε).eventually hev] with k hk
  rw [C.lintegral_scal k _ (ENNReal.continuous_rpow_const.measurable)]
  exact hk

/-- SV-11.4 (Lemma 12.2) on the actual coupling: the retained crossings of
`B_(2^(j+1)) \ B_(2^j)` tend to infinity. -/
theorem ae_large (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) :
    ∀ᵐ ω ∂C.P, Tendsto (fun j : ℕ =>
      C.scalLim (bIdx (bigCube p.d j) (bigCube p.d (j + 1))) ω) atTop (𝓝 ∞) := by
  let X : ℕ → ℕ → C.Ω → ℝ≥0∞ := fun k j => C.scal k (bIdx (bigCube p.d j) (bigCube p.d (j + 1)))
  let Y : ℕ → ℕ → C.Ω → ℝ≥0∞ := fun k j ω => unitCrossing (ε (C.φ k)) j (C.hk k ω)
  let Zl : ℕ → C.Ω → ℝ≥0∞ := fun j => C.scalLim (bIdx (bigCube p.d j) (bigCube p.d (j + 1)))
  let A : ℕ → ℕ → ℝ := fun k j => barrierRatio p (ε (C.φ k)) j
  let G : ℕ → ℕ → C.Ω → ℝ := fun k j ω => sphereG j (C.hk k ω)
  have hscale : S11ScaleLawInput C.P X Y A G p.ξ.1 := by
    intro k j
    apply IdentDistrib.of_ae_eq (C.measurable_scal k _).aemeasurable
    filter_upwards [C.ae_graph] with ω hω
    change C.scal k _ ω = _
    rw [C.scal_eq_of_graph hω]
    exact boundaryVal_bigCube_scaling _ j _
  obtain ⟨V₀, hV₀, hG⟩ := sphereG_gaussian (p := p)
  have hgauss : S11SphericalAverageInput C.P G := by
    refine ⟨V₀, hV₀, fun k j => ⟨?_, ?_, ?_⟩⟩
    · exact hasGaussianLaw_comp_of_map (C.measurable_hk k) (C.hk_law k) (measurable_sphereG j)
        (hG j).1
    · change ∫ ω, sphereG j (C.hk k ω) ∂C.P = 0
      rw [← integral_map (C.measurable_hk k).aemeasurable
        (measurable_sphereG j).aestronglyMeasurable, C.hk_law k]
      exact (hG j).2.1
    · change variance (sphereG j ∘ C.hk k) C.P ≤ _
      rw [← variance_map ((measurable_sphereG j).aemeasurable)
        (C.measurable_hk k).aemeasurable, C.hk_law k]
      exact (hG j).2.2
  have hnorm : S11NormalizerRatioInput A p.ξ.1 (Q p) := by
    intro η hη
    obtain ⟨c, hc, hb⟩ := I1 η hη
    exact ⟨c, hc, fun j => (C.tendsto_cutoff hε).eventually (hb j)⟩
  have hinv : S11InverseCrossingInput C.P Y := by
    intro q hq
    obtain ⟨K, hK, hev⟩ := I2c (bigCube p.d 0) (bigCube p.d 1) (closure_bigCube_subset 0)
      q hq
    refine ⟨K, hK, fun j => ?_⟩
    filter_upwards [(C.tendsto_divScale hε (twoPowScale j)).eventually hev] with k hk
    change ∫⁻ ω, unitCrossing (ε (C.φ k)) j (C.hk k ω) ^ (-q) ∂C.P ≤ K
    rw [lintegral_comp_of_map (C.measurable_hk k) (C.hk_law k)
      ((measurable_unitCrossing _ j).pow_const _), lintegral_unitCrossing]
    exact hk
  have h := s11_large_crossings_tendsto_top C.P X Y Zl A G p.ξ.1 (Q p) p.ξ.2 hQ
    (fun k j => C.measurable_scal k _)
    (fun k j => (measurable_unitCrossing _ j).comp (C.measurable_hk k))
    (fun j => C.measurable_scalLim _) (fun j => C.conv_scal.mono fun _ h => h _)
    hscale hgauss hnorm hinv
  exact h.mono fun _ hω => hω.2

/-- (12.1): every retained rational point limit is finite. -/
theorem ae_ratFin (I3 : S11PointMomentLFPP p) (hε : Tendsto ε atTop smallScales) :
    ∀ᵐ ω ∂C.P, ∀ x y : Fin p.d → ℚ, C.scalLim (pIdx x y) ω < ∞ := by
  have hxy : ∀ xy : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂C.P,
      C.scalLim (pIdx xy.1 xy.2) ω < ∞ := by
    rintro ⟨x, y⟩
    obtain ⟨q, hq, K, hK, hev⟩ := point_moment_rational I3 x y
    apply s11_retained_scalar_finite C.P (fun k => C.scal k (pIdx x y)) (C.scalLim _)
      (fun k => C.measurable_scal k _) (C.measurable_scalLim _)
      (C.conv_scal.mono fun _ h => h _) hq hK
    filter_upwards [(C.tendsto_cutoff hε).eventually hev] with k hk
    rw [C.lintegral_scal k _ (ENNReal.continuous_rpow_const.measurable)]
    exact hk
  filter_upwards [ae_all_iff.mpr hxy] with ω hω x y
  exact hω (x, y)

/-- Proposition 8.2's moments: every retained core mass is finite. -/
theorem ae_coreFin : ∀ᵐ ω ∂C.P, ∀ c : I8.Core, C.scalLim (cIdx c) ω < ∞ := by
  refine ae_all_iff.mpr fun c => ?_
  obtain ⟨q, hq, Km, hKm, hb⟩ := I8.mass_moment c
  apply s11_retained_scalar_finite C.P (fun k => C.scal k (cIdx c)) (C.scalLim _)
    (fun k => C.measurable_scal k _) (C.measurable_scalLim _)
    (C.conv_scal.mono fun _ h => h _) hq hKm
  refine Eventually.of_forall fun k => ?_
  rw [C.lintegral_scal k _ (ENNReal.continuous_rpow_const.measurable)]
  exact hb (C.φ k)

/-- A rational mesh constant for the density grid. -/
theorem exists_mesh (a : {r : ℚ // 0 < r}) : ∃ Cg : ℕ, 0 < Cg ∧ 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4 := by
  have ha : (0 : ℝ) < a.1 := by exact_mod_cast a.2
  refine ⟨⌈4 / (a.1 : ℝ)⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have h1 : 4 / (a.1 : ℝ) ≤ (⌈4 / (a.1 : ℝ)⌉₊ + 1 : ℕ) := by
    push_cast; linarith [Nat.le_ceil (4 / (a.1 : ℝ))]
  have hpos : (0 : ℝ) < ((⌈4 / (a.1 : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num), one_mul]
  rw [div_le_iff₀ ha] at h1
  linarith

open Classical in
/-- SV-11.3 on the actual coupling (Lemma 2.9 through E-24): one success parameter `k₀` with
dyadic annular density at every point and the exact-centre counts. -/
theorem ae_density :
    ∃ k₀ : ℕ, ∀ᵐ ω ∂C.P,
      (∀ (x : Space p.d) (N : ℕ) (r : ℝ), 0 < r →
        ∃ ann : Fin N → S11AnnularIndex p.d,
          (∀ i, ann i = s11DyadicAnnulus (ann i).1 (ann i).2.2) ∧
          (∀ i, C.bitLim (aIdx k₀ (ann i).1 (ann i).2.2) ω = true) ∧
          (∀ i, x ∈ (s11AnnularInner I2.a1 (ann i)).openSet) ∧
          (∀ i, B_band (s11AnnularInner I2.a1 (ann i)) (s11AnnularOuter I2.b1 (ann i)) ⊆
            HigherDimLFPP.DGZ.obox x r) ∧
          Pairwise (fun i j => Disjoint
            (B_band (s11AnnularInner I2.a1 (ann i)) (s11AnnularOuter I2.b1 (ann i)))
            (B_band (s11AnnularInner I2.a1 (ann j)) (s11AnnularOuter I2.b1 (ann j))))) ∧
      (∀ z : Fin p.d → ℚ, ∀ᶠ k in atTop,
        ((k / C.L + 1 : ℕ) : ℝ) / 2 ≤
          (((Finset.univ : Finset (Fin (k / C.L + 1))).filter
            (fun i => C.bitLim (aIdx k₀ z (k + C.L * i.val)) ω = true)).card : ℝ)) := by
  obtain ⟨Cg, hCg, hmesh⟩ := exists_mesh I2.a1
  have hL : 0 < C.L := C.hL
  have hb : (0 : ℝ) < I2.b1.1 := by exact_mod_cast I2.b1.2
  let success : ℕ → ℕ → (Fin p.d → ℚ) → ℕ → C.Ω → Bool := fun j k z m ω =>
    C.bitk k (aIdx j z m) ω
  let retained : ℕ → (Fin p.d → ℚ) → ℕ → C.Ω → Bool := fun j z m ω => C.bitLim (aIdx j z m) ω
  have hblock : S11AnnularBlockInput C.P C.L success := by
    intro B hB
    obtain ⟨C0, hC0⟩ := C.block B hB
    refine ⟨C0, fun z N m hm => ?_⟩
    filter_upwards [C.mono.tendsto_atTop.eventually (hC0 z N m hm)] with k hk
    let g : Distribution p.d → (Fin N → Bool) := fun h i =>
      I2.bit (C.θ C0) (C.M C0) (C.φ k) z (m i) h
    have hg : Measurable g := measurable_pi_iff.mpr fun i => I2.measurable_bit _ _ _ _ _
    let T : Set (Fin N → Bool) :=
      {b | (((Finset.univ.filter (fun i => b i = true)).card : ℕ) : ℝ) < (N : ℝ) / 2}
    have hS : MeasurableSet (g ⁻¹' T) := hg (Set.to_countable T).measurableSet
    have hae : {ω | (((Finset.univ.filter (fun i => success C0 k z (m i) ω = true)).card : ℕ) :
        ℝ) < (N : ℝ) / 2} =ᵐ[C.P] C.hk k ⁻¹' (g ⁻¹' T) := by
      filter_upwards [C.ae_graph] with ω hω
      simp only [success, T, g, mem_preimage, eq_iff_iff, mem_setOf_eq]
      simp only [C.bitk_eq_of_graph hω]
    rw [measure_congr hae, measure_preimage_of_map (C.measurable_hk k) (C.hk_law k) hS]
    exact hk
  obtain ⟨k₀, hk₀⟩ := s11_dyadic_density_on_coupling C.P hL hCg I2.a1 hb hmesh success
    retained (fun j k z m => C.measurable_bitk k _) (fun j z m => C.measurable_bitLim _)
    (fun j z m => C.conv_bit.mono fun _ h => h _) hblock
    (fun A => B_band (s11AnnularInner I2.a1 A) (s11AnnularOuter I2.b1 A))
    (fun A y hy => B_band_shell I2.a1 I2.b1 A y hy)
  exact ⟨k₀, hk₀.mono fun ω h => ⟨h.2.1, h.2.2⟩⟩

open Classical in
/-- SV-11.9 on the actual coupling: the retained finite-menu errors vanish at every rational
centre. -/
theorem ae_menu (I3 : S11PointMomentLFPP p) (hε : Tendsto ε atTop smallScales) :
    ∀ᵐ ω ∂C.P, ∀ x₀ : Fin p.d → ℚ,
      Tendsto (fun j => (I2.menu x₀ j).sup (fun v => C.scalLim (pIdx x₀ v) ω)) atTop (𝓝 0) := by
  refine ae_all_iff.mpr fun x₀ => ?_
  obtain ⟨q, hq, Cm, hCm, θ, hθ, j₀, hmom⟩ := menu_moment I3 I2 x₀
  let F : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ) := fun x j =>
    if x = x₀ then I2.menu x₀ (j + j₀) else ∅
  have hcard : ∀ x j, (F x j).card ≤ I2.menuSize := by
    intro x j
    by_cases hx : x = x₀
    · simp only [F, hx, if_true]; exact I2.menu_card _ _
    · simp only [F, hx, if_false, Finset.card_empty, zero_le]
  have h := s11_rational_menu_errors C.P F I2.menuSize hcard
    (fun k x v => C.scal k (pIdx x v)) (fun x v => C.scalLim (pIdx x v))
    (fun k x v => C.measurable_scal k _) (fun x v => C.measurable_scalLim _)
    (C.conv_scal.mono fun _ h x v => h _) hq (fun _ => Cm) (fun _ => hCm) hθ (by
      intro x j v hv
      by_cases hx : x = x₀
      · subst hx
        simp only [F, if_true] at hv
        filter_upwards [(C.tendsto_cutoff hε).eventually (hmom j v hv)] with k hk
        rw [C.lintegral_scal k _ (ENNReal.continuous_rpow_const.measurable)]
        exact hk
      · simp only [F, hx, if_false, Finset.notMem_empty] at hv)
  filter_upwards [h.2.2] with ω hω
  have ht := (hω x₀).2
  have heq : (fun j => s11MenuError F (fun x v => C.scalLim (pIdx x v)) x₀ j ω) =
      fun j => (I2.menu x₀ (j + j₀)).sup (fun v => C.scalLim (pIdx x₀ v) ω) := by
    funext j
    simp only [s11MenuError, F, if_true]
  rw [heq] at ht
  exact (tendsto_add_atTop_iff_nat j₀).mp ht

end S11LFPPCoupling

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.S11LFPPCoupling.ae_annPos
#print axioms PositiveQMetric.S11.S11LFPPCoupling.ae_large
#print axioms PositiveQMetric.S11.S11LFPPCoupling.ae_ratFin
#print axioms PositiveQMetric.S11.S11LFPPCoupling.ae_coreFin
#print axioms PositiveQMetric.S11.S11LFPPCoupling.ae_density
#print axioms PositiveQMetric.S11.S11LFPPCoupling.ae_menu
