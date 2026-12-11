import PositiveQMetric.S08.ClipOffFaceDilCore
import PositiveQMetric.S21.T131MBridgeQ

/-!
# §8's dilated per-clip bound on the clips away from the hole's faces (P1-OffFace)

Target: **`s08_offFace_srcDilatedCorePC p hQ : T131MSrcDilatedCoreOnPC p fun z R => ¬ s08NearFaceClip z R`**
(definitions `S21/T131MBridgeQDefs.lean`: fine-model core with cubical buffers, templates scaled by
`λ⁻¹ ∈ [1, 2]`, depth `L` explicit, one dominating variable per clip with uniform constants), from
`0 < Q p` alone. This is field 2's off-face part `hoff` of R4b-CubBridge's split form
`t131m_prelimitCoreMomentsQ_of_srcPartsPC`.

Route (round 5's off-face covering, redone with `λ` as a parameter):

* **armless clips** (`4R + 1 < |z|_∞` or `|z|_∞ + 1 < R/4`): eventually in `j` the cubically buffered
  clip misses the cubically buffered hole, so does its `λ⁻¹`-dilate, and the core is `0`
  (`s08od_cubThick_region_disjoint_hole`, `s08od_dil_disjoint`,
  `s08od_localCoreExcess_eq_zero_of_disjoint`);
* **the other off-face clips** contain a full sup-norm annulus `{α ≤ |y|_∞ ≤ α + 3/8}` with
  `9/8 ≤ α ≤ 247/4` (`s08od_offFace_alpha`, `s08od_mem_region`); its `λ⁻¹`-dilate has width
  `≥ 3/8`, so it contains the enlarged band of one of the **finitely many** grid templates
  `T_k = s08BandK (k/8 + 1/16) (k/8 + 3/16) (1/16)`, `k = ⌈8α/λ⌉ < 1000`
  (`s08od_band_subset_dil`), whose hole and outer box fit the dilated buffered hole and outer set
  (`s08od_hole_subset_dil`, `s08od_outer_subset_dil`);
* **uniformity in `λ`**: Proposition 8.2 for each grid template on the source model in pinned units
  with explicit depth and the coefficient quantified last (`S11.s08od_regionCore_srcPinned`,
  `S08/ClipOffFaceDilCore.lean`); constants are the maximum (minimum for `c`) over the 1000 templates,
  and the dominating variable at `λ` is the template variable of `k(λ)`.

No new §8 theorem is needed: a finite family of fixed templates replaces the continuum of dilated ones.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

section Geometry

variable {d : ℕ}

/-- **No arm, no core** (any sets): the intrinsic core excess vanishes when the working set misses
the hole. -/
theorem s08od_localCoreExcess_eq_zero_of_disjoint (ρ : Space d → Space d → ℝ≥0∞)
    {K hole outer : Set (Space d)} (ε s : ℝ) (h : Disjoint K hole) :
    localCoreExcess ρ K hole outer ε s = 0 := by
  unfold localCoreExcess
  refine le_antisymm (iSup₂_le fun x hx => ?_) bot_le
  exact (Set.disjoint_left.mp h (hx.1.1 code0) hx.1.2.1).elim

/-- Coordinates of a point of the cubical neighbourhood of a centred cube. -/
theorem s08od_abs_le_of_cubThick_cbox {δ r : ℝ} (hδ : 0 ≤ δ) {x : Space d}
    (hx : x ∈ cubThick δ (HigherDimLFPP.DGZ.cbox (0 : Space d) r)) (i : Fin d) :
    |x i| ≤ r + δ := by
  have h : |x i - (0 : Space d) i| ≤ r + δ := t131mbq_cubThick_cbox_subset hδ hx i
  rwa [PiLp.zero_apply, sub_zero] at h

/-- **Armless clips, cubical buffers.** The cubically buffered clip misses the cubically buffered
hole when the clip's outer cube stays away from it or its inner cube swallows it. -/
theorem s08od_cubThick_region_disjoint_hole {z : Space d} {R δ : ℝ} (hδ : 0 ≤ δ)
    (h : 4 * R + 1 + 2 * δ < cubicalRadius z ∨ cubicalRadius z + 1 + 2 * δ < R / 4) :
    Disjoint (cubThick δ (t21r4UnitRegion z R))
      (cubThick δ (HigherDimLFPP.DGZ.cbox (0 : Space d) 1)) := by
  rw [Set.disjoint_left]
  rintro u ⟨y, hy, huy⟩ hu
  have hu1 := s08od_abs_le_of_cubThick_cbox hδ hu
  rw [t131mbq_cubicalRadius_le_iff hδ] at huy
  have hy1 : cubicalRadius y ≤ 1 + 2 * δ := by
    rw [t131mbq_cubicalRadius_le_iff (by linarith)]
    intro i
    have h1 := hu1 i
    have h2 := huy i
    rw [PiLp.sub_apply] at h2
    have h3 := abs_sub_abs_le_abs_sub (y i) (u i)
    rw [abs_sub_comm (y i) (u i)] at h3
    linarith
  have hlo : R / 4 ≤ cubicalRadius (y - z) := hy.2.1
  have hhi : cubicalRadius (y - z) ≤ 4 * R := hy.2.2
  rcases h with h | h
  · have := s08_cubicalRadius_sub_ge y z
    linarith
  · have := s08_cubicalRadius_sub_le_add y z
    linarith

/-- Dilation keeps disjointness. -/
theorem s08od_dil_disjoint {A B : Set (Space d)} {lam : ℝ} (hlam : lam ≠ 0) (h : Disjoint A B) :
    Disjoint (lam⁻¹ • A) (lam⁻¹ • B) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hlam)] at hxA hxB
  exact Set.disjoint_left.mp h hxA hxB

/-- **A full sup-norm annulus inside a clip.** If `1 ≤ α`, `β ≤ 64`, the clip's outer cube contains
the cube of radius `β`, and its inner cube lies inside radius `α` or outside radius `β`, then every
point with `α ≤ |y|_∞ ≤ β` lies in the clip. -/
theorem s08od_mem_region {z : Space d} {R α β : ℝ} (h1 : 1 ≤ α) (h64 : β ≤ 64)
    (hout : β + cubicalRadius z ≤ 4 * R)
    (hcap : cubicalRadius z + R / 4 ≤ α ∨ β + R / 4 ≤ cubicalRadius z)
    {y : Space d} (hyβ : ∀ i, |y i| ≤ β) (hyα : ∃ i, α ≤ |y i|) :
    y ∈ t21r4UnitRegion z R := by
  obtain ⟨i₀, hi₀⟩ := hyα
  have hβ0 : 0 ≤ β := le_trans (by linarith) (hi₀.trans (hyβ i₀))
  have hyr : cubicalRadius y ≤ β := (t131mbq_cubicalRadius_le_iff hβ0 y).mpr hyβ
  have hyr' : α ≤ cubicalRadius y := hi₀.trans (s08_abs_le_cubicalRadius y i₀)
  refine ⟨⟨fun i => ?_, fun h => ?_⟩, ?_, ?_⟩
  · show |y i - (0 : Space d) i| ≤ 64
    rw [PiLp.zero_apply, sub_zero]
    exact (hyβ i).trans h64
  · have h' : |y i₀ - (0 : Space d) i₀| < 1 := h i₀
    rw [PiLp.zero_apply, sub_zero] at h'
    linarith
  · show R / 4 ≤ cubicalRadius (y - z)
    rcases hcap with hc | hc
    · have h2 := s08_abs_le_cubicalRadius z i₀
      have h3 := s08_abs_le_cubicalRadius (y - z) i₀
      rw [PiLp.sub_apply] at h3
      have h4 := abs_sub_abs_le_abs_sub (y i₀) (z i₀)
      linarith
    · have := s08_cubicalRadius_sub_ge y z
      linarith
  · show cubicalRadius (y - z) ≤ 4 * R
    have := s08_cubicalRadius_sub_le_add y z
    linarith

/-- **The grid template's band lies in the dilated buffered clip.** With `k/8 ∈ [α/λ, α/λ + 1/8)`,
the enlarged band `{k/8 ≤ |x|_∞ ≤ k/8 + 1/4}` of `T_k` is inside `λ⁻¹ • cubThick δ K_{z,R}` whenever
the undilated annulus `{α ≤ |y|_∞ ≤ α + 3/8}` lies in the clip. -/
theorem s08od_band_subset_dil {z : Space d} {R α δ lam : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1)
    (hδ : 0 ≤ δ) (h1 : 1 ≤ α) (h64 : α + 3 / 8 ≤ 64)
    (hout : α + 3 / 8 + cubicalRadius z ≤ 4 * R)
    (hcap : cubicalRadius z + R / 4 ≤ α ∨ α + 3 / 8 + R / 4 ≤ cubicalRadius z) {k : ℕ}
    (hk1 : lam⁻¹ * α ≤ (k : ℝ) / 8) (hk2 : (k : ℝ) / 8 < lam⁻¹ * α + 1 / 8) :
    s08BandK ((k : ℝ) / 8 + 1 / 16) ((k : ℝ) / 8 + 3 / 16) (1 / 16) ⊆
      lam⁻¹ • cubThick δ (t21r4UnitRegion z R) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
  have h3 : lam * (lam⁻¹ * α) = α := by field_simp
  rintro x ⟨hx1, hx2⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hlam0.ne'), inv_inv]
  have hsm : ∀ i, (lam • x) i = lam * x i := fun i => rfl
  refine ⟨lam • x, ?_, (t131mbq_cubicalRadius_le_iff hδ _).mpr fun i => by simp [hδ]⟩
  refine s08od_mem_region (β := α + 3 / 8) h1 h64 hout hcap (fun i => ?_) ?_
  · have hxi : |x i - (0 : Space d) i| ≤ (k : ℝ) / 8 + 3 / 16 + 1 / 16 := hx1 i
    rw [PiLp.zero_apply, sub_zero] at hxi
    rw [hsm, abs_mul, abs_of_pos hlam0]
    have h4 : lam * |x i| ≤ lam * ((k : ℝ) / 8 + 3 / 16 + 1 / 16) :=
      mul_le_mul_of_nonneg_left hxi hlam0.le
    nlinarith [hlam.2]
  · have hx2' : ¬ ∀ i, |x i - (0 : Space d) i| < (k : ℝ) / 8 + 1 / 16 - 1 / 16 := hx2
    push Not at hx2'
    obtain ⟨i, hi⟩ := hx2'
    rw [PiLp.zero_apply, sub_zero] at hi
    refine ⟨i, ?_⟩
    rw [hsm, abs_mul, abs_of_pos hlam0]
    have h4 : lam * ((k : ℝ) / 8 + 1 / 16 - 1 / 16) ≤ lam * |x i| :=
      mul_le_mul_of_nonneg_left hi hlam0.le
    nlinarith

/-- **The dilated buffered hole fits the template's hole box.** -/
theorem s08od_hole_subset_dil {δ lam r₀ : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) (hδ : 0 ≤ δ)
    (h : lam⁻¹ * (1 + δ) ≤ r₀) :
    lam⁻¹ • cubThick δ (HigherDimLFPP.DGZ.cbox (0 : Space d) 1) ⊆
      HigherDimLFPP.DGZ.cbox (0 : Space d) r₀ := by
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
  intro x hx i
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
  have h1 := s08od_abs_le_of_cubThick_cbox hδ hy i
  show |(lam⁻¹ • y) i - (0 : Space d) i| ≤ r₀
  rw [PiLp.zero_apply, sub_zero]
  have hsm : (lam⁻¹ • y) i = lam⁻¹ * y i := rfl
  rw [hsm, abs_mul, abs_inv, abs_of_pos hlam0]
  calc lam⁻¹ * |y i| ≤ lam⁻¹ * (1 + δ) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam0.le)
    _ ≤ r₀ := h

/-- **The template's outer box fits inside the dilated buffered outer set.** -/
theorem s08od_outer_subset_dil {δ lam r₁ : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) (hδ : 0 ≤ δ)
    (h : lam * r₁ + δ ≤ 64) :
    HigherDimLFPP.DGZ.obox (0 : Space d) r₁ ⊆
      lam⁻¹ • (cubThick δ (HigherDimLFPP.DGZ.obox (0 : Space d) 64)ᶜ)ᶜ := by
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
  intro x hx
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hlam0.ne'), inv_inv]
  rintro ⟨y, hy, hxy⟩
  have hy' : ¬ ∀ i, |y i - (0 : Space d) i| < 64 := hy
  push Not at hy'
  obtain ⟨i, hi⟩ := hy'
  rw [PiLp.zero_apply, sub_zero] at hi
  rw [t131mbq_cubicalRadius_le_iff hδ] at hxy
  have h1 := hxy i
  rw [PiLp.sub_apply] at h1
  have hsm : (lam • x) i = lam * x i := rfl
  rw [hsm] at h1
  have hxi : |x i - (0 : Space d) i| < r₁ := hx i
  rw [PiLp.zero_apply, sub_zero] at hxi
  have h2 := abs_sub_abs_le_abs_sub (y i) (lam * x i)
  rw [abs_sub_comm (y i) (lam * x i)] at h2
  have h3 : |lam * x i| = lam * |x i| := by rw [abs_mul, abs_of_pos hlam0]
  have h4 : lam * |x i| < lam * r₁ := mul_lt_mul_of_pos_left hxi hlam0
  linarith

/-- **Off the near-face clips (and not armless), a full annulus of width `3/8` fits** (real
arithmetic): `9/8 ≤ α ≤ 247/4`, the outer cube contains radius `α + 3/8`, and the inner cube lies
inside radius `α` or outside radius `α + 3/8`. -/
theorem s08od_offFace_alpha {r R : ℝ} (hR : 63 ≤ 8 * R) (hout : r + 11 / 4 ≤ 4 * R)
    (hin : r < R / 4 + 11 / 4 → r + R / 4 ≤ 247 / 4) :
    ∃ α : ℝ, 9 / 8 ≤ α ∧ α ≤ 247 / 4 ∧ α + 3 / 8 + r ≤ 4 * R ∧
      (r + R / 4 ≤ α ∨ α + 3 / 8 + R / 4 ≤ r) := by
  by_cases hfar : R / 4 + 11 / 4 ≤ r
  · exact ⟨9 / 8, le_rfl, by norm_num, by linarith, Or.inr (by linarith)⟩
  · push Not at hfar
    have hs := hin hfar
    refine ⟨max (9 / 8) (r + R / 4), le_max_left _ _, max_le (by norm_num) hs, ?_,
      Or.inl (le_max_right _ _)⟩
    have : max (9 / 8) (r + R / 4) ≤ 4 * R - 3 / 8 - r :=
      max_le (by linarith) (by linarith)
    linarith

end Geometry

/-- **§8's dilated per-clip bound on the off-face clips** (P1-OffFace), from `0 < Q p` alone. -/
theorem s08_offFace_srcDilatedCorePC (p : Parameters) (hQ : 0 < Q p) :
    T131MSrcDilatedCoreOnPC p fun z R => ¬ s08NearFaceClip z R := by
  classical
  have htmpl := fun k : ℕ =>
    S11.s08od_regionCore_srcPinned (p := p) hQ (r₀ := (k : ℝ) / 8 + 1 / 16)
      (r₁ := (k : ℝ) / 8 + 3 / 16) (η := 1 / 16) (by positivity) (by linarith) (by norm_num)
      (by have : (0 : ℝ) ≤ (k : ℝ) / 8 := by positivity
          linarith)
  choose L₀ C c hL₀ hC hc Cq Y hYm hmom hY using htmpl
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ℕ, T = Finset.range 1000 := ⟨_, rfl⟩
  have h0T : (0 : ℕ) ∈ T := by rw [hTdef]; exact Finset.mem_range.mpr (by norm_num)
  have hT : T.Nonempty := ⟨0, h0T⟩
  have hCpos : 0 < T.sup' hT C := lt_of_lt_of_le (hC 0) (Finset.le_sup'_of_le C h0T le_rfl)
  have hcpos : 0 < T.inf' hT c := (Finset.lt_inf'_iff hT).mpr fun k _ => hc k
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨T.sup L₀, T.sup' hT C, T.inf' hT c, hCpos, hcpos, fun q => T.sup' hT fun k => Cq k q,
    fun z R h8 hoff => ?_⟩
  have hoff' : ¬ s08NearFaceClip z R := hoff
  unfold s08NearFaceClip at hoff'
  set r := cubicalRadius z with hrdef
  -- armless clips: the core is eventually `0`
  by_cases harm : 4 * R + 1 < r ∨ r + 1 < R / 4
  · have hgap : ∀ᶠ j in atTop, 4 * R + 1 + 2 * t131mBuf j < r ∨ r + 1 + 2 * t131mBuf j < R / 4 := by
      rcases harm with h | h
      · filter_upwards [s08_eventually_buf_lt (g := (r - (4 * R + 1)) / 2) (by linarith)] with j hj
        exact Or.inl (by linarith)
      · filter_upwards [s08_eventually_buf_lt (g := (R / 4 - (r + 1)) / 2) (by linarith)] with j hj
        exact Or.inr (by linarith)
    filter_upwards [hgap] with j hj
    refine ⟨fun _ _ _ _ => 0, fun _ _ _ => measurable_const, fun q hq N L lam _ _ => ?_,
      Eventually.of_forall fun N L lam ε ω hlam _ _ => ?_⟩
    · simp [ENNReal.zero_rpow_of_pos hq]
    · have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
      have hz : t131mSrcDilCoreQ p z R ε j N lam ω = 0 := by
        unfold t131mSrcDilCoreQ
        exact s08od_localCoreExcess_eq_zero_of_disjoint _ _ _
          (s08od_dil_disjoint hlam0.ne' (s08od_cubThick_region_disjoint_hole (t131mBuf_pos j).le hj))
      rw [hz]
      exact bot_le
  -- off the near-face sets: one annulus, one grid template per dilation
  push Not at harm
  obtain ⟨hfar, hinner⟩ := harm
  have hout : r + 11 / 4 ≤ 4 * R := by
    by_contra hcon
    exact hoff' (Or.inl ⟨by linarith, hfar⟩)
  have hin : r < R / 4 + 11 / 4 → r + R / 4 ≤ 247 / 4 := fun h1 => by
    by_contra hcon
    exact hoff' (Or.inr ⟨by linarith, h1, by linarith⟩)
  obtain ⟨α, hα1, hα2, hαout, hαcap⟩ := s08od_offFace_alpha h8 hout hin
  have hα0 : 0 ≤ α := by linarith
  filter_upwards [eventually_ge_atTop 7] with j hj7
  have hδ0 : 0 ≤ t131mBuf j := (t131mBuf_pos j).le
  have hδ8 : t131mBuf j ≤ 1 / 8 := by
    unfold t131mBuf
    rw [div_le_iff₀ (by positivity)]
    have : (7 : ℝ) ≤ j := by exact_mod_cast hj7
    linarith
  -- the grid index at the dilation `lam`
  obtain ⟨kf, hkfdef⟩ : ∃ kf : ℝ → ℕ, kf = fun lam => ⌈8 * (lam⁻¹ * α)⌉₊ := ⟨_, rfl⟩
  have hkf : ∀ lam ∈ Icc (1 / 2 : ℝ) 1, kf lam ∈ T ∧ lam⁻¹ * α ≤ (kf lam : ℝ) / 8 ∧
      (kf lam : ℝ) / 8 < lam⁻¹ * α + 1 / 8 := by
    intro lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
    have hinv1 : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam0).mpr hlam.2
    have hinv2 : lam⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hlam0 two_pos]; linarith [hlam.1]
    have hx0 : 0 ≤ 8 * (lam⁻¹ * α) :=
      mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr hlam0.le) hα0)
    have hkv : kf lam = ⌈8 * (lam⁻¹ * α)⌉₊ := by rw [hkfdef]
    have hc1 : 8 * (lam⁻¹ * α) ≤ (kf lam : ℝ) := by rw [hkv]; exact Nat.le_ceil _
    have hc2 : (kf lam : ℝ) < 8 * (lam⁻¹ * α) + 1 := by rw [hkv]; exact Nat.ceil_lt_add_one hx0
    have hla : lam⁻¹ * α ≤ 2 * (247 / 4) := mul_le_mul hinv2 hα2 hα0 (by norm_num)
    refine ⟨?_, by linarith, by linarith⟩
    rw [hTdef]
    refine Finset.mem_range.mpr ?_
    have : (kf lam : ℝ) < 1000 := by linarith
    exact_mod_cast this
  refine ⟨fun N L lam ω => Y (kf lam) N L ω, fun N L lam => hYm _ N L, ?_,
    Eventually.of_forall ?_⟩
  · intro q hq N L lam hlam hL
    obtain ⟨hk, -, -⟩ := hkf lam hlam
    refine (hmom (kf lam) q hq N L ((Finset.le_sup (f := L₀) hk).trans hL)).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (Finset.le_sup'_of_le (fun k => Cq k q) hk le_rfl)
      (Nat.cast_nonneg L)
  · intro N L lam ε ω hlam hL hcoef
    obtain ⟨hk, hk1, hk2⟩ := hkf lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
    have hinv1 : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam0).mpr hlam.2
    set k := kf lam with hkdef
    have hband := s08od_band_subset_dil (δ := t131mBuf j) hlam hδ0 (by linarith) (by linarith)
      hαout hαcap hk1 hk2
    have hhole : lam⁻¹ • cubThick (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) ⊆
        HigherDimLFPP.DGZ.cbox (0 : Space p.d) ((k : ℝ) / 8 + 1 / 16) := by
      refine s08od_hole_subset_dil hlam hδ0 ?_
      have : lam⁻¹ * (1 + t131mBuf j) ≤ lam⁻¹ * α :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hlam0.le)
      linarith
    have houter : HigherDimLFPP.DGZ.obox (0 : Space p.d) ((k : ℝ) / 8 + 3 / 16) ⊆
        lam⁻¹ • (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ := by
      refine s08od_outer_subset_dil hlam hδ0 ?_
      have h3 : lam * (lam⁻¹ * α) = α := by field_simp
      have h4 : lam * ((k : ℝ) / 8) < lam * (lam⁻¹ * α + 1 / 8) :=
        mul_lt_mul_of_pos_left hk2 hlam0
      have h5 : lam * ((k : ℝ) / 8 + 3 / 16) = lam * ((k : ℝ) / 8) + 3 / 16 * lam := by ring
      have h6 : lam * (lam⁻¹ * α + 1 / 8) = α + lam / 8 := by rw [mul_add, h3]; ring
      linarith [hlam.2]
    have hLk : L₀ k ≤ L := (Finset.le_sup (f := L₀) hk).trans hL
    have hcoefk : C k * Real.exp (-(c k * Real.log 2) * L) ≤ ε := by
      have hC1 : C k ≤ T.sup' hT C := Finset.le_sup'_of_le C hk le_rfl
      have hc1 : T.inf' hT c ≤ c k := Finset.inf'_le_of_le c hk le_rfl
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have he : Real.exp (-(c k * Real.log 2) * L) ≤
          Real.exp (-(T.inf' hT c * Real.log 2) * L) := by
        refine Real.exp_le_exp.mpr ?_
        have : T.inf' hT c * Real.log 2 * L ≤ c k * Real.log 2 * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hlog2.le) hL0
        linarith
      calc C k * Real.exp (-(c k * Real.log 2) * L)
          ≤ T.sup' hT C * Real.exp (-(T.inf' hT c * Real.log 2) * L) :=
            mul_le_mul hC1 he (Real.exp_pos _).le hCpos.le
        _ ≤ ε := hcoef
    unfold t131mSrcDilCoreQ
    exact hY k _ _ _ hband hhole houter N L ε ω hLk hcoefk

/-- Consumer fit: the target is exactly R4b-CubBridge's `hoff`, so field 2 (cubical form) now needs
only the near-face per-clip input. -/
example (p : Parameters) (hQ : 0 < Q p)
    (hnear : T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R) :
    T131MPrelimitCoreMomentsQ p :=
  t131m_prelimitCoreMomentsQ_of_srcPartsPC p hQ (s08_offFace_srcDilatedCorePC p hQ) hnear

end PositiveQMetric

#print axioms PositiveQMetric.s08od_localCoreExcess_eq_zero_of_disjoint
#print axioms PositiveQMetric.s08od_cubThick_region_disjoint_hole
#print axioms PositiveQMetric.s08od_mem_region
#print axioms PositiveQMetric.s08od_band_subset_dil
#print axioms PositiveQMetric.s08od_hole_subset_dil
#print axioms PositiveQMetric.s08od_outer_subset_dil
#print axioms PositiveQMetric.s08od_offFace_alpha
#print axioms PositiveQMetric.s08_offFace_srcDilatedCorePC
