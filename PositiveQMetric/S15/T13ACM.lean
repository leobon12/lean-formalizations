import PositiveQMetric.S21.T131M
import PositiveQMetric.Interfaces.I12CloseTransport
import PositiveQMetric.S15.BridgedCentreMoments
import PositiveQMetric.S01.T15Conv
import PositiveQMetric.A112.Interfaces.I11Close2
import PositiveQMetric.S18.AssemblyPairPredecessorFieldD
import PositiveQMetric.A112.Interfaces.I11Close3
import PositiveQMetric.A112.Interfaces.I11Close4
import PositiveQMetric.Prelim.E24I11Density
import PositiveQMetric.Interfaces.I11CanonicalRigidity
import PositiveQMetric.S01.OpenInputs7

/-!
# T13-ACM: (13.1)'s moments for the metric's own annulus-box cores

`S01.T15ConvCoreMomentsField` (what `t15conv_cappedSpanFieldC` consumes): for canonical `PreStrong`
`D, E` and a rescaling profile `c` of `E`, `S15.AnnulusCoreMomentsInput p.ξ c 1 (i11Law p) id
(i11Metric D)`, proved from the A-form transfer bundle, Theorem 11.1(1) and one named input,
`T13ACMPrelimitAnnulusMoments` (Proposition 8.2's moment clause for the prelimit LFPP metric on the
full unit annulus box `annulusBox 0 1 64`, an instance of T13-1M's `T131MPrelimitCoreMoments`).

Route. At scale `r` fix a subsequence along which the normalizer ratios `r a_{ε_n/r}/a_{ε_n}`
converge to `b_r > 0`; for every centre `z` the affine rule `b_r⁻¹ D(z + r·)` is then canonical
(Proposition 13.11 with a centre-free normalizer, `t13acm_canonical_affine_lim`). The core of the
annulus box at `(z, r)` is `b_r/c(r)` times the unit-annulus core of that rule at the recentred
field (`t13acm_core_ae_eq`); the unit annulus equals T21-R4's clipped template at the clip
`K_{80 e₁, 64}` (`t13acm_annulus_eq_unitRegion`), whose core moments are bounded uniformly over
canonical rules by T13-1M's limit passage (`t13acm_unitCoreMoments_unif`). Finally
`b_r ≤ K c(r)` from crossing quantiles and `D ≤ c₀⁻¹ E` (Corollary 13.9 from the A-form bundle,
`t13acm_pairCor139A`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly Interfaces HigherDimLQGMetric S11

attribute [local instance] epigraphBorel

/-- The prelimit normalizer ratio `r a_{ε/r}/a_ε` (the unit of the affine LFPP identity). -/
def t13acmRatio (p : Parameters) (r ε : Scale) : ℝ :=
  r.1 * a p (S11.divScale ε r) / a p ε

theorem t13acmRatio_pos (p : Parameters) (r ε : Scale) : 0 < t13acmRatio p r ε := by
  unfold t13acmRatio
  have h1 := (i01_holds p).1 (S11.divScale ε r)
  have h2 := (i01_holds p).1 ε
  exact div_pos (mul_pos r.2 h1) h2

/-- **The coupling half of Proposition 13.11 with a prescribed limit of the normalizer ratios.**
`i12c_canonical_affine_of_ratio` chooses the limit `b` of the ratios `r a_{ε_n/r}/a_{ε_n}` after
the spherical-average subsequence, so `b` may depend on the centre `z`. Here a subsequence `φ₀`
along which the ratios converge to `b` is fixed first; the spherical-average subsequence is taken
inside it, so the same `b` serves every centre. -/
theorem t13acm_canonical_affine_lim (p : Parameters) (D : Rule p) (hBorel : BorelRule D)
    (hPre : PreStrong p D) {ε : ℕ → Scale} {C : Coupling p} (hC : IsCoupledLimit p ε C)
    (hae : ∀ᵐ ω ∂C.P, D (C.field ω) = C.metric ω) (r : Scale) {φ₀ : ℕ → ℕ}
    (hφ₀ : StrictMono φ₀) (b : Scale)
    (hlim : Tendsto (fun n => t13acmRatio p r (ε (φ₀ n))) atTop (𝓝 b.1)) (z : Space p.d) :
    Canonical p (i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩) := by
  have hd : 2 ≤ p.d := s19_two_le_dim p
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  have := hP
  -- spherical averages along a subsequence of `φ₀`
  obtain ⟨φ₁, hφ₁, hX⟩ := i12c_sphereAvg_subseq hd C.P (fun n => C.fields (φ₀ n)) C.field
    (fun n => hfields (φ₀ n)) ⟨hfield, hlaw⟩
    (hconv.mono fun ω h ψ' => (h.1 ψ').comp hφ₀.tendsto_atTop) r.1 r.2 z
  set ψ : ℕ → ℕ := fun n => φ₀ (φ₁ n)
  have hψ : StrictMono ψ := hφ₀.comp hφ₁
  set x : ℕ → ℝ := fun n => t13acmRatio p r (ε (ψ n))
  have hxlim : Tendsto x atTop (𝓝 b.1) := hlim.comp hφ₁.tendsto_atTop
  have hb0 : 0 < b.1 := b.2
  set c : Scale := ⟨b.1⁻¹, inv_pos.mpr b.2⟩
  set E := i12cAffineRule p D r z c
  set T := i12cNormAffine (d := p.d) r z
  let C' : Coupling p := ⟨C.Ω, C.measurableSpace, C.P, fun n ω => T (C.fields (ψ n) ω),
    fun ω => T (C.field ω), fun ω => E (T (C.field ω))⟩
  have hBE : BorelRule E := i12c_borelRule_affine p hBorel r z c
  refine ⟨hBE, fun n => S11.divScale (ε (ψ n)) r, C', ⟨?_, hP, fun n => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ae_of_all _ fun ω => rfl⟩
  · -- cutoffs
    apply tendsto_comap_iff.mpr
    have h1 : Tendsto (fun n => (ε (ψ n)).1) atTop (𝓝 0) :=
      (tendsto_comap_iff.mp hε).comp hψ.tendsto_atTop
    have h2 := h1.div_const r.1
    rw [zero_div] at h2
    exact h2
  · exact (i12c_measurable_normAffine r z).comp (hfields (ψ n)).1
  · change C.P.map (T ∘ C.fields (ψ n)) = _
    rw [← Measure.map_map (i12c_measurable_normAffine r z) (hfields (ψ n)).1, (hfields (ψ n)).2,
      i12c_map_normAffine]
  · exact (i12c_measurable_normAffine r z).comp hfield
  · change C.P.map (T ∘ C.field) = _
    rw [← Measure.map_map (i12c_measurable_normAffine r z) hfield, hlaw, i12c_map_normAffine]
  · exact hBE.comp ((i12c_measurable_normAffine r z).comp hfield)
  -- the almost sure clause
  have hfieldLGF : HigherDimLQGMetric.IsLGFPlusCont C.field C.P :=
    (HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq hfield (s19_isNormalizedLGF_id p)
      (by rw [hlaw, Measure.map_id])).1.isLGFPlusCont
  have hW := i12_constant_weyl p D hPre C.P C.field hfieldLGF
  filter_upwards [hconv, hX, hae, hW] with ω hcv hXω hDω hWω
  refine ⟨fun ψ' => ?_, ?_⟩
  · -- test functions
    change Tendsto (fun n => T (C.fields (ψ n) ω) ψ') atTop (𝓝 (T (C.field ω) ψ'))
    simp only [T, i12cNormAffine, HigherDimLQGMetric.addConst_apply,
      HigherDimLQGMetric.affineComp_apply]
    exact ((((hcv.1 _).comp hψ.tendsto_atTop).const_mul _).add
      ((hXω.neg).mul_const _))
  · -- metrics
    set X := HigherDimLQGMetric.sphereAvg (C.field ω) r.1 z
    set k : ℕ → ℝ := fun n => x n *
      Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.fields (ψ n) ω) r.1 z)
    have hk : Tendsto k atTop (𝓝 (b.1 * Real.exp (p.ξ.1 * X))) :=
      hxlim.mul ((Real.continuous_exp.tendsto _).comp (hXω.const_mul _))
    have hk0 : 0 < b.1 * Real.exp (p.ξ.1 * X) := mul_pos hb0 (Real.exp_pos _)
    set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (k n)⁻¹
    set s₀ : ℝ≥0∞ := ENNReal.ofReal (b.1 * Real.exp (p.ξ.1 * X))⁻¹
    have hs : Tendsto s atTop (𝓝 s₀) :=
      ENNReal.tendsto_ofReal (hk.inv₀ hk0.ne')
    have hs0 : s₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hk0)).ne'
    have hsub := i12c_epiConverges_subseq (fun n => i12c_lsc_normalizedLFPP p (ε n) (C.fields n ω))
      (C.metric ω).2.2 hcv.2 hψ
    have key := i12c_epiConverges_smul_comp hsub (i12cPairHomeo r z) hs hs0 ENNReal.ofReal_ne_top
    convert key using 1
    · funext n q
      have hkpos : 0 < k n := mul_pos (t13acmRatio_pos p r _) (Real.exp_pos _)
      change normalizedLFPP p (S11.divScale (ε (ψ n)) r) (T (C.fields (ψ n) ω)) q =
        s n * normalizedLFPP p (ε (ψ n)) (C.fields (ψ n) ω) (i12cPairHomeo r z q)
      rw [i12c_normalizedLFPP_affine p (ε (ψ n)) r z (C.fields (ψ n) ω) q, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hkpos.le)]
      change _ = ENNReal.ofReal ((k n)⁻¹ * k n) * _
      rw [inv_mul_cancel₀ hkpos.ne', ENNReal.ofReal_one, one_mul]
    · funext q
      change E (T (C.field ω)) q = s₀ * C.metric ω (i12cPairHomeo r z q)
      change ENNReal.ofReal c.1 *
          D (HigherDimLQGMetric.affineComp r.1⁻¹ (-(r.1⁻¹ • z)) (T (C.field ω)))
            (i12cPairHomeo r z q) = _
      rw [i12c_affineComp_inv_normAffine]
      have hw := hWω (-X) (i12cPairHomeo r z q).1 (i12cPairHomeo r z q).2
      rw [Prod.mk.eta] at hw
      rw [hw, hDω, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb0.le)]
      congr 2
      rw [mul_inv, mul_neg, Real.exp_neg]

/-- **The affine identity on the pinned field.** For a `PreStrong` rule `D`, almost surely
`D_h(z + r u, z + r v) = c⁻¹ e^{ξ h_r(z)} E_{T h}(u, v)` with `E = i12cAffineRule p D r z c` and
`T h = h(z + r·) − h_r(z)`. -/
theorem t13acm_affineRule_ae (p : Parameters) (D : Rule p) (hPre : PreStrong p D) (r : Scale)
    (z : Space p.d) (c : Scale) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ u v : Space p.d,
      D h (t21r4Dil r z u, t21r4Dil r z v) =
        ENNReal.ofReal (c.1⁻¹ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 z)) *
          i12cAffineRule p D r z c (i12cNormAffine r z h) (u, v) := by
  have hd2 : 2 ≤ p.d := s19_two_le_dim p
  obtain ⟨hprob, -, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  filter_upwards [i12_constant_weyl p D hPre _ id hplus] with h hW u v
  set X := HigherDimLQGMetric.sphereAvg h r.1 z
  change _ = _ * (ENNReal.ofReal c.1 *
    D (HigherDimLQGMetric.affineComp r.1⁻¹ (-(r.1⁻¹ • z)) (i12cNormAffine r z h))
      (i12cPairHomeo r z (u, v)))
  rw [i12c_affineComp_inv_normAffine]
  have hw := hW (-X) (i12cPairHomeo r z (u, v)).1 (i12cPairHomeo r z (u, v)).2
  rw [Prod.mk.eta] at hw
  change D (HigherDimLQGMetric.addConst h (-X)) (i12cPairHomeo r z (u, v)) = _ at hw
  have hc := c.2
  have h1 : 0 ≤ c.1⁻¹ * Real.exp (p.ξ.1 * X) := (mul_pos (inv_pos.mpr hc) (Real.exp_pos _)).le
  have h2 : 0 ≤ c.1⁻¹ * Real.exp (p.ξ.1 * X) * c.1 := mul_nonneg h1 hc.le
  rw [hw, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
  have hpair : i12cPairHomeo r z (u, v) = (t21r4Dil r z u, t21r4Dil r z v) := by
    rw [i12cPairHomeo_apply, t21r4Dil_apply, t21r4Dil_apply, add_comm _ z, add_comm _ z]
  have hscal : c.1⁻¹ * Real.exp (p.ξ.1 * X) * c.1 * Real.exp (p.ξ.1 * -X) = 1 := by
    rw [mul_neg, Real.exp_neg]
    field_simp
  rw [hscal, ENNReal.ofReal_one, one_mul, hpair]
  rfl


/-! ## Transport of the annulus-box core to the unit annulus -/

/-- The unit-annulus core of a rule: S15's intrinsic core excess of `annulusBox 0 1 64` (internal
metric of the box, hole `cbox 0 1`, outer box `obox 0 64`, unit `1`). -/
def t13acmUnitCore (p : Parameters) (F : Rule p) (ε : ℝ) (g : Distribution p.d) : ℝ≥0∞ :=
  localCoreExcess (localRho (F g).toExtMetric (annulusBox (0 : Space p.d) 1 64))
    (annulusBox (0 : Space p.d) 1 64) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1)
    (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε 1

theorem t13acm_dil_image_annulus {d : ℕ} (r : Scale) (z : Space d) :
    t21r4Dil r z '' annulusBox (0 : Space d) 1 64 = annulusBox z r.1 (64 * r.1) := by
  unfold annulusBox
  rw [image_inter (t21r4Dil r z).injective, image_compl_eq (t21r4Dil r z).bijective,
    t21r4_dil_image_cbox, t21r4_dil_image_obox, t21r4Dil_zero, mul_one, mul_comm r.1 64]

/-- **The annulus-box core at `(z, r)` is the unit-annulus core of the affine rule.** With
`κ = 1`, almost surely the core of `annulusBox z r (64r)` normalized by `c_r e^{ξ h_r(z)}` equals
`b / c_r` times the unit-annulus core of `i12cAffineRule p D r z b⁻¹` at `h(z + r·) − h_r(z)`. -/
theorem t13acm_core_ae_eq (p : Parameters) (D : Rule p) (hPre : PreStrong p D) (r : Scale)
    (z : Space p.d) (b : Scale) (cp : ℝ → ℝ) (hcp : 0 < cp r.1) (ε : ℝ) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      annulusCoreExcess p.ξ.1 cp 1 id (i11Metric D) r.1 z ε h =
        ENNReal.ofReal (b.1 / cp r.1) *
          t13acmUnitCore p (i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩) ε
            (i12cNormAffine r z h) := by
  filter_upwards [t13acm_affineRule_ae p D hPre r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩] with h hh
  set φ := t21r4Dil r z with hφ
  set F := i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩ with hF
  set X := HigherDimLQGMetric.sphereAvg h r.1 z with hX
  set σ : ℝ := b.1 * Real.exp (p.ξ.1 * X) with hσdef
  have hσ : 0 < σ := mul_pos b.2 (Real.exp_pos _)
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have he : ∀ x y, D h (φ.toEquiv x, φ.toEquiv y) =
      ENNReal.ofReal σ * F (i12cNormAffine r z h) (x, y) := by
    intro x y
    have := hh x y
    rw [inv_inv] at this
    exact this
  have hrho : (fun a b' => localRho (D h).toExtMetric (φ '' annulusBox (0 : Space p.d) 1 64)
      (φ a) (φ b')) = fun a b' => ENNReal.ofReal σ *
        localRho (F (i12cNormAffine r z h)).toExtMetric (annulusBox (0 : Space p.d) 1 64) a b' := by
    funext a b'
    exact S14.internal_image_of_dist_eq (F (i12cNormAffine r z h)) (D h) φ.toEquiv hσ0
      ENNReal.ofReal_ne_top he _ a b'
  have hhole : HigherDimLFPP.DGZ.cbox z r.1 = φ '' HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1 := by
    rw [t21r4_dil_image_cbox, t21r4Dil_zero, mul_one]
  have houter : HigherDimLFPP.DGZ.obox z (64 * r.1) =
      φ '' HigherDimLFPP.DGZ.obox (0 : Space p.d) 64 := by
    rw [t21r4_dil_image_obox, t21r4Dil_zero, mul_comm]
  have ht : 0 < cp r.1 * Real.exp (p.ξ.1 * X) := mul_pos hcp (Real.exp_pos _)
  change localCoreExcess (localRho (D h).toExtMetric (annulusBox z r.1 (64 * r.1)))
      (annulusBox z r.1 (64 * r.1)) (HigherDimLFPP.DGZ.cbox z r.1)
      (HigherDimLFPP.DGZ.obox z (64 * r.1)) ε (cp (1 * r.1) * Real.exp (p.ξ.1 * X)) = _
  rw [one_mul, ← t13acm_dil_image_annulus, hhole, houter, t21r4_localCoreExcess_equiv, hrho,
    localCoreExcess_const_mul _ hσ0 ENNReal.ofReal_ne_top,
    show cp r.1 * Real.exp (p.ξ.1 * X) = 1 * (cp r.1 * Real.exp (p.ξ.1 * X)) by ring,
    localCoreExcess_unit_mul _ _ _ _ _ one_pos ht, ← mul_assoc, ← ENNReal.ofReal_mul hσ.le]
  congr 2
  rw [hσdef]
  field_simp

/-! ## The unit annulus is a clipped unit template -/

/-- The clip centre `80 e_{i₀}`: the capped constraint `K_{z₀,64}` contains `cbox 0 64`. -/
def t13acmClipCentre {d : ℕ} (i₀ : Fin d) : Space d := EuclideanSpace.single i₀ (80 : ℝ)

theorem t13acmClipCentre_apply {d : ℕ} (i₀ i : Fin d) :
    (t13acmClipCentre i₀) i = if i = i₀ then 80 else 0 := by
  unfold t13acmClipCentre
  exact PiLp.single_apply 2 ℝ i₀ (80 : ℝ) i

theorem t13acm_annulus_eq_unitRegion {d : ℕ} (i₀ : Fin d) :
    annulusBox (0 : Space d) 1 64 = t21r4UnitRegion (t13acmClipCentre i₀) 64 := by
  ext x
  simp only [annulusBox, t21r4UnitRegion, mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
  constructor
  · rintro ⟨hc, ho⟩
    have hbox : ∀ i, |x i| ≤ 64 := fun i => by
      have hx := hc i
      have h0 : (0 : Space d) i = 0 := rfl
      rwa [h0, sub_zero] at hx
    refine ⟨⟨hc, ho⟩, ?_, ?_⟩
    · have h1 := norm_le_pi_norm (fun i : Fin d => (x - t13acmClipCentre i₀) i) i₀
      have e1 : (x - t13acmClipCentre i₀) i₀ = x i₀ - 80 := by
        simp only [PiLp.sub_apply, t13acmClipCentre_apply, ↓reduceIte]
      have hx := hbox i₀
      have h2 : 16 ≤ ‖(x - t13acmClipCentre i₀) i₀‖ := by
        rw [e1, Real.norm_eq_abs, abs_sub_comm]
        rw [abs_le] at hx
        rw [abs_of_pos (by linarith)]
        linarith
      unfold cubicalRadius
      linarith
    · unfold cubicalRadius
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
      have hx := hbox i
      show ‖(x - t13acmClipCentre i₀) i‖ ≤ 4 * 64
      rw [PiLp.sub_apply, t13acmClipCentre_apply, Real.norm_eq_abs]
      split_ifs
      · rw [abs_le] at hx ⊢; constructor <;> linarith
      · rw [sub_zero]; linarith
  · rintro ⟨⟨hc, ho⟩, -⟩
    exact ⟨hc, ho⟩

theorem t13acm_unitCore_eq (p : Parameters) (F : Rule p) (i₀ : Fin p.d) (ε : ℝ)
    (g : Distribution p.d) :
    t13acmUnitCore p F ε g = t21r4UnitCore p F (t13acmClipCentre i₀) 64 ε g := by
  unfold t13acmUnitCore t21r4UnitCore
  rw [t13acm_annulus_eq_unitRegion i₀]


/-! ## The prelimit input: (13.1) for the full annulus box, prelimit LFPP -/

/-- The buffered prelimit core of the unit annulus box `annulusBox 0 1 64`: T13-1M's
`t131mBufCore` for the normalized LFPP metric `prelimitMetric p s h`, with region, hole and outer
complement thickened by `1/(j+1)`, unit `1`. -/
def t13acmPrelimitCore (p : Parameters) (ε : ℝ) (j : ℕ) (s : Scale) (h : Distribution p.d) :
    ℝ≥0∞ :=
  t131mBufCore (contExtMetric (prelimitMetric p s h)) (annulusBox (0 : Space p.d) 1 64)
    (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j

/-- **The named input: (13.1)'s moment clause for the prelimit LFPP metric on the full unit
annulus box** (Proposition 8.2 for one full band, normalized by `a_s`, with buffers). For every
`ε > 0` and order `m` one finite `M` bounds the `m`-th moment of the buffered prelimit core for all
large buffer levels `j` and all small cutoffs `s`. It is the unclipped instance of T13-1M's
`T131MPrelimitCoreMoments` (`t13acm_prelimitAnnulus_of_t131m`). -/
def T13ACMPrelimitAnnulusMoments (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ᶠ j in atTop, ∀ᶠ s in smallScales,
      ∫⁻ h, t13acmPrelimitCore p ε j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M

theorem t13acm_prelimitCore_eq (p : Parameters) (i₀ : Fin p.d) (ε : ℝ) (j : ℕ) (s : Scale)
    (h : Distribution p.d) :
    t13acmPrelimitCore p ε j s h = t131mPrelimitCore p (t13acmClipCentre i₀) 64 ε j s h := by
  unfold t13acmPrelimitCore t131mPrelimitCore
  rw [t13acm_annulus_eq_unitRegion i₀]

/-- T13-1M's clipped prelimit input contains the full-annulus one (the clip `K_{80 e₁, 64}`). -/
theorem t13acm_prelimitAnnulus_of_t131m (p : Parameters) (hin : T131MPrelimitCoreMoments p) :
    T13ACMPrelimitAnnulusMoments p := by
  have hd1 : 0 < p.d := by have := p.dimension; omega
  intro ε hε m
  obtain ⟨M, hM, hall⟩ := hin ε hε m
  refine ⟨M, hM, (hall (t13acmClipCentre ⟨0, hd1⟩) 64 (by norm_num)).mono fun j hj =>
    hj.mono fun s hs => ?_⟩
  simpa only [t13acm_prelimitCore_eq p ⟨0, hd1⟩] using hs

/-- §12's limit passage for the full annulus (T13-1M's phase 2 at the clip `K_{80 e₁, 64}`):
measurable prelimit masses with the input's moments, dominating the unit-annulus core of the
retained limit on every realization with normalized LFPP prelimit metrics. -/
theorem t13acm_limitPassage (p : Parameters) (hpre : T13ACMPrelimitAnnulusMoments p)
    (i₀ : Fin p.d) : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∃ Y : ℕ → Scale → Distribution p.d → ℝ≥0∞,
        (∀ j s, AEMeasurable (Y j s) (normLGFLaw p.d)) ∧
        (∀ j, ∀ᶠ s in smallScales, ∫⁻ h, Y j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M) ∧
        ∀ (ρ : S11Realization p.d) (εs : ℕ → Scale) (hs : ℕ → Distribution p.d),
          Tendsto εs atTop smallScales →
          (∀ n, ρ.Dn n = prelimitMetric p (εs n) (hs n)) →
          t131mCoreOfCode (t13acmClipCentre i₀) 64 ε ρ.E ≤
            liminf (fun j => liminf (fun n => Y j (εs n) (hs n)) atTop) atTop := by
  intro ε hε m
  obtain ⟨M, hM, hall⟩ := hpre ε hε m
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hall
  refine ⟨M, hM, fun j => t131mPrelimitCore p (t13acmClipCentre i₀) 64 ε (j + j₀),
    fun j s => t131m_prelimitCore_aemeasurable p _ 64 ε (j + j₀) s,
    fun j => (hj₀ (j + j₀) (Nat.le_add_left _ _)).mono fun s hs => ?_,
    fun ρ εs hs _ hρ => ?_⟩
  · simpa only [t13acm_prelimitCore_eq p i₀] using hs
  · exact (t131m_coreOfCode_le_liminf p _ 64 ε ρ εs hs hρ).trans_eq
      (liminf_nat_add (fun j => liminf (fun n =>
        t131mPrelimitCore p (t13acmClipCentre i₀) 64 ε j (εs n) (hs n)) atTop) j₀).symm

/-! ## (13.1) at the unit annulus, uniformly over canonical rules -/

/-- **The unit-annulus core moments with one bound for all canonical rules.** T13-1M's step 1
(`t131m_unitClippedCoreMoments`, copied): the bound `1 + M` comes from the prelimit input before
the rule is chosen, so it serves every canonical rule. -/
theorem t13acm_unitCoreMoments_unif (p : Parameters) (H : XferS11InputsA p)
    (hpre : T13ACMPrelimitAnnulusMoments p) (i₀ : Fin p.d) :
    ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 0 < q → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ E : Rule p, Canonical p E →
        ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ q ∂normLGFLaw p.d ≤ M := by
  intro ε hε q hq
  set m : ℕ := ⌈q⌉₊ with hmdef
  have hqm : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm0 : (0 : ℝ) < m := hq.trans_le hqm
  obtain ⟨M, hMtop, Y, hYm, hYmom, hYdet⟩ := t13acm_limitPassage p hpre i₀ ε hε m
  refine ⟨1 + M, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMtop⟩, fun E hE => ?_⟩
  obtain ⟨hDB, εc, C, hC, hDC⟩ := hE
  obtain ⟨I2⟩ := H.I2 εc hC.1
  obtain ⟨I8⟩ := H.I8 εc hC.1
  obtain ⟨S, -⟩ := xfer_exists_lfppCoupling_sbA I2 I8
  obtain ⟨k₀, hSgood⟩ := S.ae_good H.hQ hC.1 H.I1 H.I2c (pointMoment_of_internal H.I3)
  -- in the enhanced coupling, the limit metric is `E` of the limiting field
  have hSD : ∀ᵐ ω ∂S.P, S.epiLim ω = epi (E (S.hlim ω)) := by
    let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
      {x | x.2 = epi (E x.1)}
    have hG : MeasurableSet G :=
      measurableSet_eq_fun measurable_snd ((by exact hDB : Measurable fun h => epi (E h)).comp
        measurable_fst)
    have hCG : ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ G := by
      filter_upwards [hDC] with ω hω
      change epi (C.metric ω) = epi (E (C.field ω))
      rw [hω]
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk (by exact S.measurable_epiLim)
    have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) :=
      hC.2.2.2.1.prodMk (by exact hC.2.2.2.2.2.1)
    have h2 : ∀ᵐ x ∂C.P.map (fun ω => (C.field ω, epi (C.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_lawA S hC] at h2
    exact (ae_map_iff hmS.aemeasurable hG).mp h2
  have hεs : Tendsto (fun n => εc (S.φ n)) atTop smallScales :=
    hC.1.comp S.mono.tendsto_atTop
  -- the retained double liminf on the coupling (measurable modifications of the masses)
  let Ym : ℕ → ℕ → Distribution p.d → ℝ≥0∞ := fun j n => (hYm j (εc (S.φ n))).mk
  have hYmm : ∀ j n, Measurable (Ym j n) := fun j n => (hYm j _).measurable_mk
  let X : ℕ → ℕ → S.Ω → ℝ≥0∞ := fun j n ω => Ym j n (S.hk n ω)
  have hX : ∀ j n, Measurable (X j n) := fun j n => (hYmm j n).comp (S.measurable_hk n)
  have hXeq : ∀ᵐ ω ∂S.P, ∀ j n, Y j (εc (S.φ n)) (S.hk n ω) = X j n ω := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun n => ?_
    have h1 : Y j (εc (S.φ n)) =ᵐ[S.P.map (S.hk n)] Ym j n := by
      rw [S.hk_law n]
      exact (hYm j _).ae_eq_mk
    exact ae_of_ae_map (S.measurable_hk n).aemeasurable h1
  have hdom : ∀ᵐ ω ∂S.P, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε (S.hlim ω) ≤
      liminf (fun j => liminf (fun n => X j n ω) atTop) atTop := by
    filter_upwards [hSgood, hSD, hXeq] with ω hω hωD hωX
    rw [t131m_unitCore_eq_code, ← hωD]
    have h := hYdet (S.realizationAt k₀ ω hω) (fun n => εc (S.φ n)) (fun n => S.hk n ω) hεs
      (fun n => rfl)
    simp only [hωX] at h
    exact h
  have hXmom : ∀ j, ∀ᶠ n in atTop, ∫⁻ ω, X j n ω ^ (m : ℝ) ∂S.P ≤ M := by
    intro j
    filter_upwards [hεs.eventually (hYmom j)] with n hn
    have hmap : ∫⁻ ω, X j n ω ^ (m : ℝ) ∂S.P =
        ∫⁻ h, Ym j n h ^ (m : ℝ) ∂(S.P.map (S.hk n)) :=
      (lintegral_map ((hYmm j n).pow_const _) (S.measurable_hk n)).symm
    rw [hmap, S.hk_law n]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hn
    filter_upwards [(hYm j (εc (S.φ n))).ae_eq_mk] with h hh
    rw [hh]
  have hlim : ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ (m : ℝ) ∂S.P ≤ M :=
    t131m_lintegral_liminf2_rpow_le S.P X hX hm0 hXmom
  -- the core's `m`-th moment under the pinned law
  have hcore :
      ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M := by
    have hlaw : normLGFLaw p.d = S.P.map S.hlim := S.hlim_law.symm
    calc ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ) ∂normLGFLaw p.d
        = ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ) ∂(S.P.map S.hlim) := by
          rw [← hlaw]
      _ ≤ ∫⁻ ω, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε (S.hlim ω) ^ (m : ℝ) ∂S.P :=
          lintegral_map_le _ S.measurable_hlim.aemeasurable
      _ ≤ ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ (m : ℝ) ∂S.P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hdom] with ω hω
          exact ENNReal.rpow_le_rpow hω hm0.le
      _ ≤ M := hlim
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  calc ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ q ∂normLGFLaw p.d
      ≤ ∫⁻ h, (1 + t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ)) ∂normLGFLaw p.d :=
        lintegral_mono fun h => t131m_rpow_le_one_add hq hqm
    _ = 1 + ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ) ∂normLGFLaw p.d := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ ≤ 1 + M := by gcongr

/-- The unit-annulus core is a.e.-measurable for every Borel rule. -/
theorem t13acm_unitCore_aemeasurable (p : Parameters) (F : Rule p) (hF : BorelRule F) (ε : ℝ) :
    AEMeasurable (t13acmUnitCore p F ε) (normLGFLaw p.d) := by
  have hd1 : 0 < p.d := by have := p.dimension; omega
  have := t131m_unitCore_aemeasurable p F hF (t13acmClipCentre (⟨0, hd1⟩ : Fin p.d)) 64 ε
  exact this.congr (ae_of_all _ fun g => (t13acm_unitCore_eq p F ⟨0, hd1⟩ ε g).symm)

/-! ## The normalizer limit is dominated by the common profile -/

/-- **The affine normalizer of `D` is at most a constant times `E`'s rescaling profile**, when
`D ≤ K₁ E` almost surely: at scale `R`, outside probability `1/4`,
`aH b e^{ξ h_R(0)} ≤ D(Re, 2Re) ≤ K₁ E(Re, 2Re) ≤ K₁ M c_R e^{ξ h_R(0)}` (the uniform lower
crossing of the canonical affine rule, then the canonical upper tail of `E`'s rescaled rule).
The constant does not depend on the scale, the limit `b` or the affine rule. -/
theorem t13acm_ratio_le_profile (p : Parameters) (H : XferS11InputsA p) {D E : Rule p}
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hDE : ∀ᵐ h ∂i11Law p, ∀ x y, D h (x, y) ≤ ENNReal.ofReal K₁ * E h (x, y)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r b : Scale) (F : Rule p), Canonical p F →
      (∀ᵐ h ∂normLGFLaw p.d, ∀ u v : Space p.d,
        D h (t21r4Dil r 0 u, t21r4Dil r 0 v) =
          ENNReal.ofReal (b.1 * Real.exp (p.ξ.1 * sphereAvg h r.1 0)) *
            F (i12cNormAffine r 0 h) (u, v)) →
      b.1 ≤ K * c r.1 := by
  have := s19_normLGFLaw_prob p
  obtain ⟨e, he⟩ := exists_cubicalRadius_eq_one p
  obtain ⟨aH, haH, hlow⟩ := i11_canonical_middleCrossing_uniformA H 1 one_pos
  obtain ⟨M, hM, hupM⟩ := canonicalPointUpperTail_of_xferA15 H (2 * Real.sqrt p.d) (1 / 8)
    (by norm_num)
  refine ⟨(K₁ + 1) * M / aH, by positivity, fun r b F hF hid => ?_⟩
  set R : ℝ := r.1 with hRdef
  have hR : 0 < R := r.2
  have hsd : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  set T := i12cNormAffine (d := p.d) r 0 with hT
  set bad1 : Set (Distribution p.d) :=
    T ⁻¹' {g | ¬ MiddleShellLowerCrossing (i11Metric F g) 0 1 aH} with hbad1
  have hP1 : i11Law p bad1 ≤ ENNReal.ofReal (1 / 8) := by
    calc i11Law p bad1
        ≤ (i11Law p).map T {g | ¬ MiddleShellLowerCrossing (i11Metric F g) 0 1 aH} :=
          Measure.le_map_apply (i12c_measurable_normAffine r 0).aemeasurable _
      _ = i11Law p {g | ¬ MiddleShellLowerCrossing (i11Metric F g) 0 1 aH} := by
          rw [i12c_map_normAffine]
      _ ≤ ENNReal.ofReal (1 / 8) := by
          have h := hlow F hF
          rwa [show (1 : ℝ) / 8 = 1 / 8 from rfl] at h
  obtain ⟨hcER, E', hE'c, -, hidE⟩ := hc R hR
  have hnorm : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → ‖t • e‖ ≤ 2 * Real.sqrt p.d := by
    intro t ht0 ht2
    have := norm_le_sqrt_mul_cubicalRadius (t • e)
    rw [i11_cubicalRadius_smul, he, abs_of_nonneg ht0, mul_one] at this
    nlinarith
  set bad2 : Set (Distribution p.d) := s19NormalizedDilation p R ⁻¹'
    {g | ENNReal.ofReal M < E' g (e, (2 : ℝ) • e)} with hbad2
  have hP2 : i11Law p bad2 ≤ ENNReal.ofReal (1 / 8) := by
    calc i11Law p bad2
        ≤ (i11Law p).map (s19NormalizedDilation p R)
            {g | ENNReal.ofReal M < E' g (e, (2 : ℝ) • e)} :=
          Measure.le_map_apply (s19_measurable_normalizedDilation p R).aemeasurable _
      _ = i11Law p {g | ENNReal.ofReal M < E' g (e, (2 : ℝ) • e)} := by
          rw [s19_map_normalizedDilation p hR]
      _ ≤ ENNReal.ofReal (1 / 8) := by
          have h1 := hnorm 1 zero_le_one (by norm_num)
          rw [one_smul] at h1
          exact hupM E' hE'c e ((2 : ℝ) • e) h1 (hnorm 2 (by norm_num) le_rfl)
  set bad3 : Set (Distribution p.d) := {g | ¬ ∀ x y : Space p.d,
    D g (x, y) ≤ ENNReal.ofReal K₁ * E g (x, y)} with hbad3
  have hP3 : i11Law p bad3 = 0 := ae_iff.mp hDE
  set bad4 : Set (Distribution p.d) := {g | ¬ ∀ x y : Space p.d,
    E g (R • x, R • y) = ENNReal.ofReal (c R) *
      (ENNReal.ofReal (Real.exp (p.ξ.1 * sphereAvg g R 0)) *
        E' (s19NormalizedDilation p R g) (x, y))} with hbad4
  have hP4 : i11Law p bad4 = 0 := ae_iff.mp hidE
  set bad5 : Set (Distribution p.d) := {g | ¬ ∀ u v : Space p.d,
    D g (t21r4Dil r 0 u, t21r4Dil r 0 v) =
      ENNReal.ofReal (b.1 * Real.exp (p.ξ.1 * sphereAvg g R 0)) * F (T g) (u, v)} with hbad5
  have hP5 : i11Law p bad5 = 0 := ae_iff.mp hid
  have htot : i11Law p (bad1 ∪ bad2 ∪ bad3 ∪ bad4 ∪ bad5) < 1 := by
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [hP5, add_zero]
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [hP4, add_zero]
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [hP3, add_zero]
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add hP1 hP2) ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  obtain ⟨g, hg⟩ : (bad1 ∪ bad2 ∪ bad3 ∪ bad4 ∪ bad5)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro heq
    rw [heq, measure_univ] at htot
    exact lt_irrefl _ htot
  simp only [mem_compl_iff, mem_union, not_or] at hg
  obtain ⟨⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩, hg5⟩ := hg
  simp only [hbad1, mem_preimage, mem_ofPred_eq, not_not] at hg1
  simp only [hbad2, mem_preimage, mem_ofPred_eq, not_lt] at hg2
  simp only [hbad3, mem_ofPred_eq, not_not] at hg3
  simp only [hbad4, mem_ofPred_eq, not_not] at hg4
  simp only [hbad5, mem_ofPred_eq, not_not] at hg5
  have hx0 : cubicalRadius (e - 0) = 1 := by rw [sub_zero, he]
  have hy0 : cubicalRadius ((2 : ℝ) • e - 0) = 2 * 1 := by
    rw [mul_one, sub_zero, i11_cubicalRadius_smul, he, abs_of_pos (by norm_num), mul_one]
  have hlo := hg1 e ((2 : ℝ) • e) hx0 hy0
  have hDg := hg5 e ((2 : ℝ) • e)
  have hφe : t21r4Dil r 0 e = R • e := by rw [t21r4Dil_apply, zero_add]
  have hφ2e : t21r4Dil r 0 ((2 : ℝ) • e) = R • ((2 : ℝ) • e) := by rw [t21r4Dil_apply, zero_add]
  rw [hφe, hφ2e] at hDg
  have hEq := hg4 e ((2 : ℝ) • e)
  set X := sphereAvg g R 0 with hX
  have hA : 0 < Real.exp (p.ξ.1 * X) := Real.exp_pos _
  have hbA : 0 ≤ b.1 * Real.exp (p.ξ.1 * X) := (mul_pos b.2 hA).le
  have hreal : b.1 * Real.exp (p.ξ.1 * X) * aH ≤ K₁ * (c R * Real.exp (p.ξ.1 * X) * M) := by
    have hchain : ENNReal.ofReal (b.1 * Real.exp (p.ξ.1 * X) * aH) ≤
        ENNReal.ofReal (K₁ * (c R * Real.exp (p.ξ.1 * X) * M)) := by
      calc ENNReal.ofReal (b.1 * Real.exp (p.ξ.1 * X) * aH)
          = ENNReal.ofReal (b.1 * Real.exp (p.ξ.1 * X)) * ENNReal.ofReal aH :=
            ENNReal.ofReal_mul hbA
        _ ≤ ENNReal.ofReal (b.1 * Real.exp (p.ξ.1 * X)) * F (T g) (e, (2 : ℝ) • e) := by
            gcongr
            exact hlo
        _ = D g (R • e, R • ((2 : ℝ) • e)) := hDg.symm
        _ ≤ ENNReal.ofReal K₁ * E g (R • e, R • ((2 : ℝ) • e)) := hg3 _ _
        _ = ENNReal.ofReal K₁ * (ENNReal.ofReal (c R) *
              (ENNReal.ofReal (Real.exp (p.ξ.1 * X)) *
                E' (s19NormalizedDilation p R g) (e, (2 : ℝ) • e))) := by rw [hEq]
        _ ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal (c R) *
              (ENNReal.ofReal (Real.exp (p.ξ.1 * X)) * ENNReal.ofReal M)) := by gcongr
        _ = ENNReal.ofReal (K₁ * (c R * Real.exp (p.ξ.1 * X) * M)) := by
            rw [ENNReal.ofReal_mul hK₁, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c R *
              Real.exp (p.ξ.1 * X)), ENNReal.ofReal_mul hcER.le, mul_assoc (ENNReal.ofReal (c R))]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have h1 : b.1 * aH * Real.exp (p.ξ.1 * X) ≤ K₁ * (c R * M) * Real.exp (p.ξ.1 * X) := by
    calc b.1 * aH * Real.exp (p.ξ.1 * X) = b.1 * Real.exp (p.ξ.1 * X) * aH := by ring
      _ ≤ K₁ * (c R * Real.exp (p.ξ.1 * X) * M) := hreal
      _ = K₁ * (c R * M) * Real.exp (p.ξ.1 * X) := by ring
  have h2 : b.1 * aH ≤ K₁ * (c R * M) := le_of_mul_le_mul_right h1 hA
  rw [div_mul_eq_mul_div, le_div_iff₀ haH]
  nlinarith [hcER.le, hM.le, mul_nonneg hcER.le hM.le]

/-! ## The annulus-box cores of a canonical rule -/

/-- The normalizer ratios along a cutoff sequence have a subsequence converging to a positive
limit (Theorem 11.1(1), `i12c_ratio_bounds`). -/
theorem t13acm_exists_ratio_lim (p : Parameters) (est : UniformEstimates p) (r : Scale)
    {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    ∃ (φ₀ : ℕ → ℕ) (b : Scale), StrictMono φ₀ ∧
      Tendsto (fun n => t13acmRatio p r (ε (φ₀ n))) atTop (𝓝 b.1) := by
  obtain ⟨L, U, hL, hLU⟩ := i12c_ratio_bounds p est r
  have hεv : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hεv.eventually (ge_mem_nhds (lt_min one_pos r.2)))
  have hxb : ∀ n, t13acmRatio p r (ε (N + n)) ∈ Icc L U := fun n =>
    hLU _ ((hN (N + n) (Nat.le_add_right N n)).trans (min_le_left _ _))
      ((hN (N + n) (Nat.le_add_right N n)).trans (min_le_right _ _))
  obtain ⟨b, hb, φ₂, hφ₂, hxlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc L U) hxb
  rw [isClosed_Icc.closure_eq] at hb
  exact ⟨fun n => N + φ₂ n, ⟨b, hL.trans_le hb.1⟩,
    fun m n hmn => Nat.add_lt_add_left (hφ₂ hmn) N, hxlim⟩

/-- **(13.1)'s annulus-box core moments for a canonical rule `D` in the rescaling profile `c` of a
rule `E` with `D ≤ K₁ E`** (`κ = 1`), from the transfer bundle, Theorem 11.1(1) and the
full-annulus prelimit input. At each scale `r` the normalizer ratios of `D`'s cutoffs converge
along a subsequence to some `b_r > 0`; for every centre `z` the affine rule `b_r⁻¹ D(z + r·)` is
canonical (`t13acm_canonical_affine_lim`) and carries the core (`t13acm_core_ae_eq`); its
unit-annulus core has moments bounded uniformly over canonical rules
(`t13acm_unitCoreMoments_unif`), and `b_r ≤ K c_r` (`t13acm_ratio_le_profile`). -/
theorem t13acm_annulusCoreMoments_of_le (p : Parameters) (H : XferS11InputsA p)
    (est : UniformEstimates p) (hpre : T13ACMPrelimitAnnulusMoments p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hDE : ∀ᵐ h ∂i11Law p, ∀ x y, D h (x, y) ≤ ENNReal.ofReal K₁ * E h (x, y)) :
    AnnulusCoreMomentsInput p.ξ.1 c 1 (i11Law p) id (i11Metric D) := by
  have hd1 : 0 < p.d := by have := p.dimension; omega
  set i₀ : Fin p.d := ⟨0, hd1⟩
  obtain ⟨K, hK, hcmp⟩ := t13acm_ratio_le_profile p H hc hK₁ hDE
  obtain ⟨hDB, ε', C, hC, hDC⟩ := hD
  have key : ∀ r : Scale, ∃ b : Scale, b.1 ≤ K * c r.1 ∧ ∀ z : Space p.d,
      Canonical p (i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩) := by
    intro r
    obtain ⟨φ₀, b, hφ₀, hlim⟩ := t13acm_exists_ratio_lim p est r hC.1
    have hcan : ∀ z, Canonical p (i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩) :=
      fun z => t13acm_canonical_affine_lim p D hDB hDpre hC hDC r hφ₀ b hlim z
    refine ⟨b, hcmp r b _ (hcan 0) ?_, hcan⟩
    filter_upwards [t13acm_affineRule_ae p D hDpre r 0 ⟨b.1⁻¹, inv_pos.mpr b.2⟩] with h hh u v
    rw [hh u v, inv_inv]
  intro ε hε
  -- the unit-annulus core composed with the recentring map
  have hcomp : ∀ (r : Scale) (z : Space p.d) (F : Rule p), BorelRule F →
      AEMeasurable (fun h => t13acmUnitCore p F ε (i12cNormAffine r z h)) (normLGFLaw p.d) := by
    intro r z F hF
    have h1 : AEMeasurable (t13acmUnitCore p F ε) ((normLGFLaw p.d).map (i12cNormAffine r z)) := by
      rw [i12c_map_normAffine]
      exact t13acm_unitCore_aemeasurable p F hF ε
    exact h1.comp_measurable (i12c_measurable_normAffine r z)
  refine ⟨fun r hr x => ?_, fun q hq => ?_⟩
  · obtain ⟨b, -, hcan⟩ := key ⟨r, hr⟩
    have hcr : 0 < c r := (hc r hr).1
    have hae : ∀ᵐ h ∂normLGFLaw p.d, annulusCoreExcess p.ξ.1 c 1 id (i11Metric D) r x ε h =
        ENNReal.ofReal (b.1 / c r) *
          t13acmUnitCore p (i12cAffineRule p D ⟨r, hr⟩ x ⟨b.1⁻¹, inv_pos.mpr b.2⟩) ε
            (i12cNormAffine ⟨r, hr⟩ x h) :=
      t13acm_core_ae_eq p D hDpre ⟨r, hr⟩ x b c hcr ε
    exact ((hcomp ⟨r, hr⟩ x _ (hcan x).1).const_mul _).congr (hae.mono fun h hh => hh.symm)
  · obtain ⟨M, hMtop, hM⟩ := t13acm_unitCoreMoments_unif p H hpre i₀ ε hε q hq
    refine ⟨K ^ q * M.toReal, fun r hr x => ?_⟩
    obtain ⟨b, hbK, hcan⟩ := key ⟨r, hr⟩
    have hcr : 0 < c r := (hc r hr).1
    set F := i12cAffineRule p D ⟨r, hr⟩ x ⟨b.1⁻¹, inv_pos.mpr b.2⟩ with hF
    set T := i12cNormAffine (d := p.d) ⟨r, hr⟩ x with hT
    have hae : ∀ᵐ h ∂normLGFLaw p.d, annulusCoreExcess p.ξ.1 c 1 id (i11Metric D) r x ε h =
        ENNReal.ofReal (b.1 / c r) * t13acmUnitCore p F ε (T h) :=
      t13acm_core_ae_eq p D hDpre ⟨r, hr⟩ x b c hcr ε
    have hratio : b.1 / c r ≤ K := by
      rw [div_le_iff₀ hcr]
      exact hbK
    have hFm : AEMeasurable (fun g => t13acmUnitCore p F ε g ^ q) ((i11Law p).map T) := by
      rw [i12c_map_normAffine]
      exact (t13acm_unitCore_aemeasurable p F (hcan x).1 ε).pow_const q
    have hunit : ∫⁻ g, t13acmUnitCore p F ε g ^ q ∂i11Law p ≤ M := by
      have h := hM F (hcan x)
      refine le_of_eq_of_le (lintegral_congr fun g => ?_) h
      rw [t13acm_unitCore_eq p F i₀ ε g]
    calc ∫⁻ h, annulusCoreExcess p.ξ.1 c 1 id (i11Metric D) r x ε h ^ q ∂i11Law p
        = ∫⁻ h, ENNReal.ofReal (b.1 / c r) ^ q * t13acmUnitCore p F ε (T h) ^ q ∂i11Law p := by
          refine lintegral_congr_ae (hae.mono fun h hh => ?_)
          dsimp only
          rw [hh, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      _ = ENNReal.ofReal (b.1 / c r) ^ q * ∫⁻ h, t13acmUnitCore p F ε (T h) ^ q ∂i11Law p :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (b.1 / c r) ^ q * ∫⁻ g, t13acmUnitCore p F ε g ^ q ∂i11Law p := by
          congr 1
          rw [← lintegral_map' hFm (i12c_measurable_normAffine _ _).aemeasurable,
            i12c_map_normAffine]
      _ ≤ ENNReal.ofReal K ^ q * M := by gcongr
      _ = ENNReal.ofReal (K ^ q * M.toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hK,
            ENNReal.ofReal_toReal hMtop.ne]

/-- **The own-profile case** (`D = E`): (13.1)'s annulus-box core moments of a canonical rule in
any of its rescaling profiles, from the transfer bundle, Theorem 11.1(1) and the full-annulus
prelimit input only (no Corollary 13.9). -/
theorem t13acm_annulusCoreMoments_self (p : Parameters) (H : XferS11InputsA p)
    (est : UniformEstimates p) (hpre : T13ACMPrelimitAnnulusMoments p) {E : Rule p}
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) :
    AnnulusCoreMomentsInput p.ξ.1 c 1 (i11Law p) id (i11Metric E) :=
  t13acm_annulusCoreMoments_of_le p H est hpre hE hEpre hc zero_le_one
    (ae_of_all _ fun h x y => by rw [ENNReal.ofReal_one, one_mul])

/-! ## Corollary 13.9 from the A-form bundle -/

/-- **Corollary 13.9 for every canonical `PreStrong` pair from the A-form transfer bundle and
Theorem 11.1(1)**: `s18_pairCor139_of_mixed`'s proof with the committed A-form ingredients (field 4
by `asm5_pairMixedBound_of_srcAG` / `s10l_pairSrcInputsG_bothA6`, field 5 by
`asm5_pairMixedLocality_of_xferA`, the dense split and point finiteness by their `A` versions). -/
theorem t13acm_pairCor139A (p : Parameters) (H : XferS11InputsA p) (est : UniformEstimates p) :
    S18PairCor139Input p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro D E hD hDpre hE hEpre
  obtain ⟨cD, cE, hcD, hcE, hfullDE, hfullED⟩ :=
    S14.asm5_pairMixedBound_of_srcAG p H (S14.s10l_pairSrcInputsG_bothA6 H est) D E hD hDpre hE
      hEpre
  obtain ⟨a, b, ha, hab, hmixDE, hmixED⟩ :=
    Bridges.asm5_pairMixedLocality_of_xferA p H D E hD hDpre hE hEpre
  obtain ⟨hdDE, hdED⟩ := e24_i11DensityInput_both p hfullDE hfullED ha hab hmixDE hmixED
  have hDE := Interfaces.i11_profileDense_of_splitA H hD hDpre hE hEpre
    (Interfaces.i11_denseSplit_of_densityA H est hD hE hdDE)
  have hED := Interfaces.i11_profileDense_of_splitA H hE hEpre hD hDpre
    (Interfaces.i11_denseSplit_of_densityA H est hE hD hdED)
  obtain ⟨C, hC, hlow, hup, hnd⟩ := Interfaces.i11_comparison hcD hcE hDE hED
    (Interfaces.i11_pointFiniteness_of_xferA H hD) (Interfaces.i11_pointFiniteness_of_xferA H hE)
  exact ⟨C⁻¹, C, inv_pos.mpr hC, hlow, hup, hnd⟩

/-! ## The target -/

/-- **T13-ACM: `T15ConvCoreMomentsField`**, the form `t15conv_cappedSpanFieldC` consumes (the
cores of `D` normalized by the rescaling profile `c` of `E`, `κ = 1`), from the A-form transfer
bundle, Theorem 11.1(1) (`UniformEstimates`) and the full-annulus prelimit input. Corollary 13.9
(`t13acm_pairCor139A`) supplies `c₀ D ≤ E`, which compares `D`'s normalizer with `c`. -/
theorem t13acm_coreMomentsField (p : Parameters) (H : XferS11InputsA p)
    (est : UniformEstimates p) (hpre : T13ACMPrelimitAnnulusMoments p) :
    S01.T15ConvCoreMomentsField p := by
  intro D E hD hDpre hE hEpre c _hc0 hc
  obtain ⟨c₀, C₀, hc₀, hlow, -, -⟩ := t13acm_pairCor139A p H est D E hD hDpre hE hEpre
  refine ⟨1, one_pos, t13acm_annulusCoreMoments_of_le p H est hpre hD hDpre hc
    (inv_nonneg.mpr hc₀.le) ?_⟩
  filter_upwards [hlow.2] with h hh x y
  have h1 : ENNReal.ofReal c₀ * D h (x, y) ≤ E h (x, y) := hh x y
  calc D h (x, y) = ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal c₀ * D h (x, y)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le), inv_mul_cancel₀ hc₀.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c₀⁻¹ * E h (x, y) := by gcongr

/-- `T15ConvCoreMomentsField` from the fields of `Theorem12OpenInputs6` that build the transfer
bundle and `UniformEstimates` (`convBernstein`, `stdCapped`) and the full-annulus prelimit input. -/
theorem t13acm_coreMomentsField_of_fields (p : Parameters) (hQ : 0 < Q p)
    (hb : S10yConvBernsteinInputs p) (hs : S11StdCappedInput p)
    (hpre : T13ACMPrelimitAnnulusMoments p) : S01.T15ConvCoreMomentsField p :=
  t13acm_coreMomentsField p (S01.asm6_xferS11InputsA p hQ hb hs) (S01.asm5_uniformEstimates p hQ hb)
    hpre

/-- **The field `annulusCoreMoments` of `Theorem12OpenInputs7` follows from its other fields**
(`convBernstein`, `pinnedCore` for the bundle, `prelimitCoreMoments` for the prelimit input). -/
theorem t13acm_coreMomentsField_of_open7 (p : Parameters) (hQ : 0 < Q p)
    (h : S01.Theorem12OpenInputs7 p) : S01.T15ConvCoreMomentsField p :=
  t13acm_coreMomentsField p (h.xfer hQ) (S01.asm5_uniformEstimates p hQ h.convBernstein)
    (t13acm_prelimitAnnulus_of_t131m p h.prelimitCoreMoments)

/-- **The clearance form of Theorem 1.2's span field** (`T15ConvCappedSpanFieldC`, what Lemma 13.29
uses) with `T15ConvCoreMomentsField` discharged. -/
theorem t13acm_cappedSpanFieldC (p : Parameters) (H : XferS11InputsA p)
    (est : UniformEstimates p) (hpre : T13ACMPrelimitAnnulusMoments p) :
    S01.T15ConvCappedSpanFieldC p :=
  S01.t15conv_cappedSpanFieldC p H (t13acm_coreMomentsField p H est hpre)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.t13acm_canonical_affine_lim
#print axioms PositiveQMetric.S15.t13acm_affineRule_ae
#print axioms PositiveQMetric.S15.t13acm_core_ae_eq
#print axioms PositiveQMetric.S15.t13acm_annulus_eq_unitRegion
#print axioms PositiveQMetric.S15.t13acm_prelimitAnnulus_of_t131m
#print axioms PositiveQMetric.S15.t13acm_limitPassage
#print axioms PositiveQMetric.S15.t13acm_unitCoreMoments_unif
#print axioms PositiveQMetric.S15.t13acm_unitCore_aemeasurable
#print axioms PositiveQMetric.S15.t13acm_ratio_le_profile
#print axioms PositiveQMetric.S15.t13acm_exists_ratio_lim
#print axioms PositiveQMetric.S15.t13acm_annulusCoreMoments_of_le
#print axioms PositiveQMetric.S15.t13acm_annulusCoreMoments_self
#print axioms PositiveQMetric.S15.t13acm_pairCor139A
#print axioms PositiveQMetric.S15.t13acm_coreMomentsField
#print axioms PositiveQMetric.S15.t13acm_coreMomentsField_of_fields
#print axioms PositiveQMetric.S15.t13acm_coreMomentsField_of_open7
#print axioms PositiveQMetric.S15.t13acm_cappedSpanFieldC
