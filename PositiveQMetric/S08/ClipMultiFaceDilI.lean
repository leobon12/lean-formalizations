import PositiveQMetric.S08.ClipMultiFaceDilCore
import PositiveQMetric.S08.ClipOffFaceDil

/-!
# P2c-MultiFace, helper: the clips near the INNER cube (type (I)), from the cube-exterior template

For a near-face clip of type (I) (`s08InnerNearClip`: the inner cube `obox z (R/4)` of the capped
constraint passes within `11/4` of the origin, `R > 118`), the cubically buffered working set dilated by
`λ⁻¹ ∈ [1, 2]` coincides, on the band `{5/2 ≤ |x|_∞ ≤ 9/2}`, with the closed exterior of the cube
`obox (λ⁻¹ z) (λ⁻¹ (R/4 − δ))`: the outer cube of the clip and the outer box `64` are far away. So ONE
cube-exterior template `s08BandK 3 4 (1/2) ∩ s08Orthant ∅ _ ∩ s08CubeExterior z' ρ'` serves every such
clip, every buffer level `j ≥ 7` and every `λ`, with the cube `(z', ρ') = (λ⁻¹ z, λ⁻¹ (R/4 − δ))`
(half side `> 29`, so in configuration). No translation in law and no grid of scales is needed: the
cube's position is a parameter of the template input. This covers the reflex edges and corners
(two or more near inner faces) and also the one-face clips of type (I).

Main result: `s08_innerNear_srcDilatedCorePC`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- The type-(I) disjunct of `s08NearFaceClip`: the inner cube passes within `11/4` of the origin. -/
def s08InnerNearClip (z : Space d) (R : ℝ) : Prop :=
  R / 4 - 1 ≤ cubicalRadius z ∧ cubicalRadius z < R / 4 + 11 / 4 ∧
    247 / 4 < cubicalRadius z + R / 4

/-- The type-(O) disjunct of `s08NearFaceClip`: the outer cube passes within `11/4` of the origin. -/
def s08OuterNearClip (z : Space d) (R : ℝ) : Prop :=
  4 * R - 11 / 4 < cubicalRadius z ∧ cubicalRadius z ≤ 4 * R + 1

theorem s08NearFaceClip_iff {z : Space d} {R : ℝ} :
    s08NearFaceClip z R ↔ s08OuterNearClip z R ∨ s08InnerNearClip z R := Iff.rfl

/-! ### Elementary facts -/

theorem s08mf_mem_bandK {r₀ r₁ η : ℝ} {y : Space d} (hy : y ∈ s08BandK r₀ r₁ η) :
    (∀ k, |y k| ≤ r₁ + η) ∧ ∃ k, r₀ - η ≤ |y k| := by
  obtain ⟨hyc, hyo⟩ := hy
  refine ⟨fun k => ?_, ?_⟩
  · have := hyc k
    simpa only [PiLp.zero_apply, sub_zero] using this
  · by_contra h
    push Not at h
    exact hyo fun k => by
      simp only [PiLp.zero_apply, sub_zero]
      exact h k

theorem s08mf_mem_cubThick_iff {δ : ℝ} (hδ : 0 ≤ δ) {K : Set (Space d)} {x : Space d} :
    x ∈ cubThick δ K ↔ ∃ w ∈ K, ∀ k, |x k - w k| ≤ δ := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, fun k => ?_⟩
    have := (t131mbq_cubicalRadius_le_iff hδ (x - w)).mp h k
    simpa only [PiLp.sub_apply] using this
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, (t131mbq_cubicalRadius_le_iff hδ (x - w)).mpr fun k => by
      simpa only [PiLp.sub_apply] using h k⟩

theorem s08mf_lam_bounds {lam : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) :
    0 < lam ∧ 1 ≤ lam⁻¹ ∧ lam⁻¹ ≤ 2 := by
  obtain ⟨h1, h2⟩ := hlam
  have h0 : 0 < lam := by linarith
  refine ⟨h0, one_le_inv₀ h0 |>.mpr h2, ?_⟩
  rw [inv_le_comm₀ h0 two_pos]
  linarith

theorem s08mf_exists_abs_ge {z : Space d} {a : ℝ} (ha : 0 < a) (h : a ≤ cubicalRadius z) :
    ∃ i, a ≤ |z i| := by
  by_contra hc
  push Not at hc
  exact absurd (s08_cubicalRadius_lt_of ha hc) (not_lt.mpr h)

/-! ### Type (I): the four template conditions -/

/-- A point of the band near (within `δ`) the closed exterior of the inner cube lies in the cubically
buffered clip. -/
theorem s08mf_I_point {u z : Space d} {R δ : ℝ} (hR : 118 ≤ R) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hz : ∀ k, |z k| ≤ R / 4 + 11 / 4) (hu : ∀ k, |u k| ≤ 9 / 2) (hu1 : ∃ m, 5 / 4 ≤ |u m|)
    {i : Fin d} (hi : R / 4 - δ ≤ |u i - z i|) :
    u ∈ cubThick δ (t21r4UnitRegion z R) := by
  have hRpos : 0 < R := by linarith
  -- the new value of coordinate `i`
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ℝ, |a - u i| ≤ δ ∧ R / 4 ≤ |a - z i| := by
    rcases le_total 0 (u i - z i) with h | h
    · rw [abs_of_nonneg h] at hi
      refine ⟨max (u i) (z i + R / 4), ?_, ?_⟩
      · rw [abs_le]; constructor
        · linarith [le_max_left (u i) (z i + R / 4)]
        · rcases le_total (u i) (z i + R / 4) with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
      · rw [le_abs]; left; linarith [le_max_right (u i) (z i + R / 4)]
    · rw [abs_of_nonpos h] at hi
      refine ⟨min (u i) (z i - R / 4), ?_, ?_⟩
      · rw [abs_le]; constructor
        · rcases le_total (u i) (z i - R / 4) with h' | h'
          · rw [min_eq_left h']; linarith
          · rw [min_eq_right h']; linarith
        · linarith [min_le_left (u i) (z i - R / 4)]
      · rw [le_abs]; right; linarith [min_le_right (u i) (z i - R / 4)]
  set w : Space d := u + PiLp.single 2 i (a - u i) with hwdef
  have hwi : w i = a := by
    rw [hwdef, PiLp.add_apply, PiLp.single_apply, if_pos rfl]; ring
  have hwk : ∀ k, k ≠ i → w k = u k := fun k hk => by
    rw [hwdef, PiLp.add_apply, PiLp.single_apply, if_neg hk, add_zero]
  have hclose : ∀ k, |u k - w k| ≤ δ := fun k => by
    by_cases hk : k = i
    · subst hk; rw [hwi, abs_sub_comm]; exact ha1
    · rw [hwk k hk, sub_self, abs_zero]; exact hδ0
  have hwabs : ∀ k, |w k| ≤ 9 / 2 + δ := fun k => by
    have h1 := abs_sub_abs_le_abs_sub (w k) (u k)
    rw [abs_sub_comm] at h1
    linarith [hclose k, hu k]
  rw [s08mf_mem_cubThick_iff hδ0]
  refine ⟨w, s08_mem_unitRegion_of hRpos (fun k => by linarith [hwabs k]) ?_ ⟨i, ?_⟩
    (fun k => ?_), hclose⟩
  · obtain ⟨m, hm⟩ := hu1
    refine ⟨m, ?_⟩
    have h1 := abs_sub_abs_le_abs_sub (u m) (w m)
    linarith [hclose m]
  · rw [hwi]; exact ha2
  · have h1 := abs_sub (w k) (z k)
    linarith [hwabs k, hz k]

/-- **(I), the template lies in the dilated buffered clip.** -/
theorem s08mf_I_T {z : Space d} {R δ lam : ℝ} (hR : 118 ≤ R) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hz : ∀ k, |z k| ≤ R / 4 + 11 / 4) (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) (sg : Fin d → ℤ) :
    s08BandK (3 : ℝ) 4 (1 / 2) ∩ s08Orthant ∅ sg ∩
        s08CubeExterior (lam⁻¹ • z) (lam⁻¹ * (R / 4 - δ)) ⊆
      lam⁻¹ • cubThick δ (t21r4UnitRegion z R) := by
  obtain ⟨hl0, hl1, hl2⟩ := s08mf_lam_bounds hlam
  rintro x ⟨⟨hxB, -⟩, hxE⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hl0.ne'), inv_inv]
  obtain ⟨hb1, m, hb2⟩ := s08mf_mem_bandK hxB
  obtain ⟨i, hi⟩ := mem_s08CubeExterior.mp hxE
  have hsm : ∀ k, (lam • x) k = lam * x k := fun k => rfl
  have hzk : ∀ k, (lam⁻¹ • z) k = lam⁻¹ * z k := fun k => rfl
  refine s08mf_I_point hR hδ0 hδ hz (fun k => ?_) ⟨m, ?_⟩ (i := i) ?_
  · rw [hsm, abs_mul, abs_of_pos hl0]
    have := hb1 k
    have hlx : lam * |x k| ≤ 1 * |x k| := mul_le_mul_of_nonneg_right hlam.2 (abs_nonneg _)
    linarith
  · rw [hsm, abs_mul, abs_of_pos hl0]
    have h := mul_le_mul_of_nonneg_left hb2 hl0.le
    nlinarith [hlam.1]
  · rw [hsm]
    rw [hzk] at hi
    have he : lam * x i - z i = lam * (x i - lam⁻¹ * z i) := by
      field_simp
    rw [he, abs_mul, abs_of_pos hl0]
    have h := mul_le_mul_of_nonneg_left hi hl0.le
    have he2 : lam * (lam⁻¹ * (R / 4 - δ)) = R / 4 - δ := by field_simp
    linarith

/-- **(I), every point of the dilated buffered clip lies in the exterior of the dilated buffered
inner cube.** -/
theorem s08mf_I_band {z : Space d} {R δ lam : ℝ} (hR : 0 < R) (hδ0 : 0 ≤ δ)
    (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) (sg : Fin d → ℤ) {x : Space d}
    (hx : x ∈ lam⁻¹ • cubThick δ (t21r4UnitRegion z R)) :
    x ∈ s08Orthant ∅ sg ∧ x ∈ s08CubeExterior (lam⁻¹ • z) (lam⁻¹ * (R / 4 - δ)) := by
  obtain ⟨hl0, hl1, -⟩ := s08mf_lam_bounds hlam
  refine ⟨fun k hk => absurd hk (Finset.notMem_empty k), ?_⟩
  obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨w, hwK, hcw⟩ := (s08mf_mem_cubThick_iff hδ0).mp hu
  obtain ⟨-, k, hk⟩ := s08_of_mem_unitRegion hR hwK
  refine mem_s08CubeExterior.mpr ⟨k, ?_⟩
  have hsm : (lam⁻¹ • u) k - (lam⁻¹ • z) k = lam⁻¹ * (u k - z k) := by
    show lam⁻¹ * u k - lam⁻¹ * z k = _; ring
  rw [hsm, abs_mul, abs_of_pos (inv_pos.mpr hl0)]
  have h1 := abs_sub_abs_le_abs_sub (w k - z k) (u k - z k)
  have h2 : w k - z k - (u k - z k) = -(u k - w k) := by ring
  rw [h2, abs_neg] at h1
  have h3 := hcw k
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hl0).le

/-- **(I), the configuration** (`QAUDIT-9 §F1.2(3)`): the dilated buffered inner cube has half side at
least `R/4 − δ ≥ T`, so in each direction one of its faces is outside `obox 0 T`. -/
theorem s08mf_I_config {z : Space d} {R δ lam T : ℝ} (hρ : T ≤ R / 4 - δ)
    (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) (hT : 0 ≤ T) :
    S08CubeFaceConfig T (lam⁻¹ • z) (lam⁻¹ * (R / 4 - δ)) := by
  obtain ⟨hl0, hl1, -⟩ := s08mf_lam_bounds hlam
  intro i
  have hzk : (lam⁻¹ • z) i = lam⁻¹ * z i := rfl
  rw [hzk]
  have hρ' : T ≤ lam⁻¹ * (R / 4 - δ) := by nlinarith
  rcases le_total 0 (z i) with h | h
  · right
    have := mul_nonneg (inv_pos.mpr hl0).le h
    linarith
  · left
    have := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hl0).le h
    linarith

/-- **(I), the test region is nonempty.** -/
theorem s08mf_I_nonempty {z : Space d} {R δ lam : ℝ} (hδ0 : 0 ≤ δ)
    (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) (sg : Fin d → ℤ) {i : Fin d} (hi : R / 4 - 1 ≤ |z i|) :
    (s08TestBand (3 : ℝ) 4 ∩ s08Orthant ∅ sg ∩
      s08CubeExterior (lam⁻¹ • z) (lam⁻¹ * (R / 4 - δ))).Nonempty := by
  obtain ⟨hl0, hl1, hl2⟩ := s08mf_lam_bounds hlam
  set x : Space d := WithLp.toLp 2 (fun k => if 0 ≤ z k then (-4 : ℝ) else 4) with hxdef
  have hxk : ∀ k, x k = if 0 ≤ z k then (-4 : ℝ) else 4 := fun k => rfl
  have hxabs : ∀ k, |x k| = 4 := fun k => by
    rw [hxk]; split_ifs <;> norm_num
  refine ⟨x, ⟨⟨fun k => by rw [hxabs], i, by rw [hxabs]; norm_num⟩,
    fun k hk => absurd hk (Finset.notMem_empty k)⟩, mem_s08CubeExterior.mpr ⟨i, ?_⟩⟩
  have hzk : (lam⁻¹ • z) i = lam⁻¹ * z i := rfl
  rw [hzk]
  have hli : 0 < lam⁻¹ := inv_pos.mpr hl0
  have key : |x i - lam⁻¹ * z i| = 4 + lam⁻¹ * |z i| := by
    rw [hxk]
    split_ifs with h
    · rw [abs_of_nonneg h, show (-4 : ℝ) - lam⁻¹ * z i = -(4 + lam⁻¹ * z i) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    · push Not at h
      rw [abs_of_neg h, abs_of_nonneg (by nlinarith)]
      ring
  rw [key]
  have h1 := mul_le_mul_of_nonneg_left hi hli.le
  nlinarith

/-- **(I), the hole.** -/
theorem s08mf_I_hole {δ lam : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) {x : Space d}
    (hx : x ∈ lam⁻¹ • cubThick δ (cbox (0 : Space d) 1)) : x ∈ cbox (0 : Space d) 3 := by
  obtain ⟨hl0, hl1, hl2⟩ := s08mf_lam_bounds hlam
  refine s08od_hole_subset_dil hlam hδ0 ?_ hx
  nlinarith

/-- **(I), the outer set.** -/
theorem s08mf_I_outer {δ lam : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) {x : Space d}
    (hx : x ∉ lam⁻¹ • (cubThick δ (obox (0 : Space d) 64)ᶜ)ᶜ) : x ∉ obox (0 : Space d) 4 := by
  intro h
  refine hx (s08od_outer_subset_dil hlam hδ0 ?_ h)
  nlinarith [hlam.2]

/-! ### Type (I): the per-clip bound -/

/-- **The type-(I) near-face clips (inner cube near the hole: one face, reflex edges and corners), in
the form field 2's bridge consumes, from the cube-exterior template input.** One template
`s08BandK 3 4 (1/2) ∩ s08CubeExterior z' ρ'`; the dominating variable at `λ` is the template's variable
for the cube `(λ⁻¹ z, λ⁻¹ (R/4 − δ))`. -/
theorem s08_innerNear_srcDilatedCorePC (p : Parameters) (hcube : S08CubeExtTemplateInput p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08InnerNearClip z R := by
  classical
  obtain ⟨L₀, C, c, -, hC, hc, Cq, hT⟩ := hcube 3 4 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ∅ (fun _ => 1) (fun k hk => absurd hk (Finset.notMem_empty k))
  refine ⟨L₀, C, c, hC, hc, Cq, fun z R hR hI => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hI
  have hR118 : 118 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hz : ∀ k, |z k| ≤ R / 4 + 11 / 4 := fun k => (s08_abs_le_cubicalRadius z k).trans h2.le
  obtain ⟨i, hi⟩ := s08mf_exists_abs_ge (by linarith) h1
  filter_upwards [eventually_ge_atTop 7] with j hj
  set δ := t131mBuf j with hδdef
  have hδ0 : 0 < δ := t131mBuf_pos j
  have hδ : δ ≤ 1 / 8 := by
    refine (t131mBuf_anti hj).trans (le_of_eq ?_)
    unfold t131mBuf; norm_num
  have key : ∀ lam : ℝ, lam ∈ Icc (1 / 2 : ℝ) 1 → ∃ Y : ℕ → ℕ → SrcΩ → ℝ≥0∞,
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
      ∀ (N L : ℕ) (ε : ℝ) (ω : SrcΩ), L₀ ≤ L → C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (s08BandK (3 : ℝ) 4 (1 / 2) ∩ s08Orthant ∅ (fun _ => (1 : ℤ)) ∩
                s08CubeExterior (lam⁻¹ • z) (lam⁻¹ * (R / 4 - δ))))
            (s08BandK (3 : ℝ) 4 (1 / 2) ∩ s08Orthant ∅ (fun _ => (1 : ℤ)) ∩
                s08CubeExterior (lam⁻¹ • z) (lam⁻¹ * (R / 4 - δ)))
            (cbox (0 : Space p.d) 3) (obox (0 : Space p.d) 4) ε 1 ≤
          ENNReal.ofReal (i07cNormalizer p N) * Y N L ω := fun lam hlam =>
    hT _ _ (s08mf_I_config (by linarith) hlam (by norm_num))
      (s08mf_I_nonempty hδ0.le hlam _ hi)
  choose Yf hYm hYmom hYb using key
  refine ⟨fun N L lam ω => if h : lam ∈ Icc (1 / 2 : ℝ) 1 then Yf lam h N L ω else 0,
    fun N L lam => ?_, fun q hq N L lam hlam hL => ?_, ?_⟩
  · by_cases h : lam ∈ Icc (1 / 2 : ℝ) 1
    · simp only [dif_pos h]; exact hYm lam h N L
    · simp only [dif_neg h]; exact measurable_const
  · simp only [dif_pos hlam]
    exact hYmom lam hlam q hq N L hL
  · refine Eventually.of_forall fun N L lam ε ω hlam hL hε => ?_
    simp only [dif_pos hlam]
    refine le_trans ?_ (hYb lam hlam N L ε ω hL hε)
    unfold t131mSrcDilCoreQ
    exact s08mf_core_le_cubeExt _ (by norm_num) (by norm_num) ε
      (s08mf_I_T hR118 hδ0.le hδ hz hlam _)
      (fun x hx _ => s08mf_I_band hRpos hδ0.le hlam _ hx)
      (fun x _ hx => s08mf_I_hole hδ0.le hδ hlam hx)
      (fun x _ hx => s08mf_I_outer hδ0.le hδ hlam hx)

end PositiveQMetric

#print axioms PositiveQMetric.s08mf_I_point
#print axioms PositiveQMetric.s08mf_I_T
#print axioms PositiveQMetric.s08mf_I_band
#print axioms PositiveQMetric.s08mf_I_config
#print axioms PositiveQMetric.s08mf_I_nonempty
#print axioms PositiveQMetric.s08_innerNear_srcDilatedCorePC
