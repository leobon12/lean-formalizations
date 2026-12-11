import PositiveQMetric.S19.RegularVariation
import PositiveQMetric.Interfaces.I12ExactCovariance

/-!
# I14, last clause: regular variation (1.8) from joint convergence

Theorem 13.35, paper p. 87, text lines 4615–4617: "For fixed `r`, any limit of
the bounded positive factors `r a_{ε/r}/a_ε` is identified by the exact LFPP
coordinate change and Proposition 13.33 as `r^{ξQ}`, evaluating at one positive
finite pair. Every subsequential factor limit has that value, so the factors
converge. Put `r = λ⁻¹`."

This file follows the source literally, with the **global** metrics: the exact
coordinate change is an identity of whole distance functions,
`a_ε⁻¹D^ε_h(r·,r·) = b_ε e^{ξh_r(0)} a_{ε/r}⁻¹D^{ε/r}_{T_r h}` with
`b_ε = r a_{ε/r}/a_ε` (`i14_normalizedLFPP_dilate`). Joint convergence (1.7),
applied to the pinned field `h` and to `T_r h` (same law, Lemma 2.1), makes both
sides converge epigraphically along a common subsequence; epigraph limits are
unique, so a dilation by a homeomorphism and a convergent positive scalar pass
to the limit (`i14_epi_dilate_eq`). Exact covariance (1.4) with constant Weyl
scaling gives the same identity for `D` with `r^{ξQ}` (`s19_pinned_dilation_identity`),
and cancelling at a positive finite pair identifies the limit factor.

SIMPLER than PR-SV-19's route (`s19_regular_variation`), which needs convergence
of internal distances in every cube `B_R(0)` at every deterministic endpoint
(`S19CubeConvergence`): only the global joint convergence of (1.7) is used here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace PositiveQMetric.Interfaces

open Assembly

/-! ## Epigraph limits: subsequences and uniqueness under a dilation -/

/-- The literal (1.1)–(1.2) convergence passes to subsequences (A.4). -/
theorem i14_epiConverges_comp {α : Type*} [TopologicalSpace α]
    {F : ℕ → α → ℝ≥0∞} {f : α → ℝ≥0∞} (hF : ∀ n, LowerSemicontinuous (F n))
    (hf : LowerSemicontinuous f) (h : EpiConverges F f) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    EpiConverges (fun n => F (ψ n)) f :=
  Appendix.EpigraphFun.EpiConverges.comp_strictMono
    (F := fun n => (⟨F n, hF n⟩ : Appendix.EpigraphFun α)) (f := ⟨f, hf⟩) h hψ

/-- **Uniqueness of epigraph limits under a homeomorphism and a convergent
positive scalar.** If `m n (T z) = β n * m' n z`, `m → f`, `m' → g`
epigraphically and `β n → β₀ ∈ (0,∞)`, then `f (T z) = β₀ * g z`. -/
theorem i14_epi_dilate_eq {α : Type*} [TopologicalSpace α] (T S : α → α)
    (hT : Continuous T) (hS : Continuous S) (hTS : ∀ z, T (S z) = z)
    (hST : ∀ z, S (T z) = z)
    {m m' : ℕ → α → ℝ≥0∞} {f g : α → ℝ≥0∞} (hm : EpiConverges m f)
    (hm' : EpiConverges m' g) {β : ℕ → ℝ≥0∞} {β₀ : ℝ≥0∞}
    (hβ : Tendsto β atTop (𝓝 β₀)) (hβ0 : β₀ ≠ 0) (hβtop : β₀ ≠ ∞)
    (hβn0 : ∀ n, β n ≠ 0) (hβntop : ∀ n, β n ≠ ∞)
    (hid : ∀ n z, m n (T z) = β n * m' n z) (z : α) :
    f (T z) = β₀ * g z := by
  apply le_antisymm
  · obtain ⟨zs, hzs, hrec⟩ := hm'.2 z
    have hlim : Tendsto (fun n => m n (T (zs n))) atTop (𝓝 (β₀ * g z)) := by
      simp_rw [hid]
      exact ENNReal.Tendsto.mul hβ (Or.inl hβ0) hrec (Or.inr hβtop)
    have hle := hm.1 (fun n => T (zs n)) (T z) ((hT.tendsto z).comp hzs)
    rwa [hlim.liminf_eq] at hle
  · obtain ⟨ws, hws, hrec⟩ := hm.2 (T z)
    have hzs : Tendsto (fun n => S (ws n)) atTop (𝓝 z) := by
      have := (hS.tendsto (T z)).comp hws
      rwa [hST] at this
    have heq : ∀ n, m' n (S (ws n)) = (β n)⁻¹ * m n (ws n) := by
      intro n
      have := hid n (S (ws n))
      rw [hTS] at this
      rw [this, ← mul_assoc, ENNReal.inv_mul_cancel (hβn0 n) (hβntop n), one_mul]
    have hlim : Tendsto (fun n => m' n (S (ws n))) atTop (𝓝 (β₀⁻¹ * f (T z))) := by
      simp_rw [heq]
      exact ENNReal.Tendsto.mul (tendsto_inv_iff.mpr hβ)
        (Or.inl (ENNReal.inv_ne_zero.mpr hβtop)) hrec (Or.inr (ENNReal.inv_ne_top.mpr hβ0))
    have hle := hm'.1 (fun n => S (ws n)) z hzs
    rw [hlim.liminf_eq] at hle
    calc β₀ * g z ≤ β₀ * (β₀⁻¹ * f (T z)) := by gcongr
      _ = f (T z) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hβ0 hβtop, one_mul]

/-! ## Exact covariance gives the S19 transform identity with `k(r)=r^{ξQ}` -/

/-- Exact covariance (1.4) at `z = 0`, composed with constant Weyl scaling,
is the literal transformed-rule identity `D(g(·/r))(rx,ry) = r^{ξQ} D(g)(x,y)`. -/
theorem i14_transformIdentity_of_covariance (p : Parameters) (D : Rule p)
    (hPre : PreStrong p D) (hCov : ExactCovariance p D) (r : ℝ) (hr : 0 < r) :
    S19TransformIdentity p D r (r ^ (p.ξ.1 * Q p)) := by
  intro Ω _ P _ g hg
  have hg' : HigherDimLQGMetric.IsLGFPlusCont
      (fun ω => HigherDimLQGMetric.affineComp r⁻¹ 0 (g ω)) P :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hg (inv_pos.mpr hr) 0
  filter_upwards [hCov P _ hg' ⟨r, hr⟩ 0, i12_constant_weyl p D hPre P g hg] with ω h1 h2 x y
  have e1 := h1 x y
  simp only [add_zero] at e1
  have hinv : HigherDimLQGMetric.affineComp r 0 (HigherDimLQGMetric.affineComp r⁻¹ 0 (g ω)) =
      g ω := by
    rw [HigherDimLQGMetric.affineComp_affineComp, smul_zero, zero_add,
      inv_mul_cancel₀ hr.ne', HigherDimLQGMetric.affineComp_one_zero]
  rw [e1, hinv, h2]
  congr 2
  rw [Real.rpow_def_of_pos hr]
  ring_nf

/-! ## The exact coordinate change of the normalized global LFPP metric -/

/-- `a_ε⁻¹D^ε_h(rx,ry) = (r a_{ε/r}/a_ε) e^{ξh_r(0)} a_{ε/r}⁻¹D^{ε/r}_{T_r h}(x,y)`,
for every field, both endpoints and both scales (no exceptional set). -/
theorem i14_normalizedLFPP_dilate (p : Parameters) (r ε : Scale) (h : Distribution p.d)
    (u v : Space p.d) :
    normalizedLFPP p ε h (r.1 • u, r.1 • v) =
      ENNReal.ofReal (s19RatioFactor p r ε *
          Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)) *
        normalizedLFPP p (s19DivScale ε r) (s19NormalizedDilation p r.1 h) (u, v) := by
  have hapos := (i01_holds p).1
  have ha := hapos ε
  have ha' := hapos (s19DivScale ε r)
  have hr := r.2
  unfold normalizedLFPP lfppDistance
  have huniv : r.1 • (univ : Set (Space p.d)) = univ := Set.smul_set_univ₀ hr.ne'
  have hcc := s19_lfpp_coordinate_change p r ε h univ u v
  rw [huniv] at hcc
  simp only
  rw [hcc]
  change ENNReal.ofReal (a p ε)⁻¹ * (ENNReal.ofReal r.1 *
      lfppDistanceIn p.ξ.1 p.ρ (s19DivScale ε r) (HigherDimLQGMetric.affineComp r.1 0 h) univ u v)
    = _
  rw [s19_affineComp_eq_addConst, s19_lfppDistanceIn_addConst]
  set E := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)
  set L := lfppDistanceIn p.ξ.1 p.ρ (s19DivScale ε r) (s19NormalizedDilation p r.1 h) univ u v
  have hE : 0 < E := Real.exp_pos _
  have hb : 0 ≤ s19RatioFactor p r ε * E :=
    mul_nonneg (div_nonneg (mul_nonneg hr.le ha'.le) ha.le) hE.le
  have key : (a p ε)⁻¹ * (r.1 * E) = s19RatioFactor p r ε * E * (a p (s19DivScale ε r))⁻¹ := by
    unfold s19RatioFactor
    field_simp
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr ha).le,
    ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr ha).le hr.le), mul_assoc ((a p ε)⁻¹), key,
    ENNReal.ofReal_mul hb, mul_assoc]

/-! ## Identification of the limit factor -/

/-- **(1.8), identification.** Every positive subsequential limit `b` of the
factors `r a_{ε/r}/a_ε` equals `r^{ξQ}`, given the joint convergence (1.7) and
exact covariance (1.4) of the canonical rule. -/
theorem i14_ratio_limit_eq (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    (hCov : ExactCovariance p D) (hJ : JointConvergence p D) (r : Scale)
    {x : ℕ → Scale} (hx : Tendsto x atTop smallScales) {b : ℝ} (hb0 : 0 < b)
    (hb : Tendsto (fun n => s19RatioFactor p r (x n)) atTop (𝓝 b)) :
    b = r.1 ^ (p.ξ.1 * Q p) := by
  have hprob := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  have hapos := (i01_holds p).1
  have hr := r.2
  set T := s19NormalizedDilation p r.1
  have hTm : Measurable T := s19_measurable_normalizedDilation p r.1
  have hTmap : μ.map T = μ := s19_map_normalizedDilation p hr
  -- joint convergence for `h` along `x`, then for `T_r h` along `x ∘ φ / r`
  obtain ⟨φ, hφ, hA⟩ := hJ μ id (s19_isNormalizedLGF_id p) x hx
  have hx2 : Tendsto (fun n => s19DivScale (x (φ n)) r) atTop smallScales :=
    s19_tendsto_divScale (hx.comp hφ.tendsto_atTop) r
  obtain ⟨ψ, hψ, hB⟩ := hJ μ id (s19_isNormalizedLGF_id p) _ hx2
  have hB' : ∀ᵐ h ∂μ, EpiConverges
      (fun n => normalizedLFPP p (s19DivScale (x (φ (ψ n))) r) (T h)) (D (T h)) := by
    have := ae_of_ae_map (μ := μ) hTm.aemeasurable (p := fun g =>
      EpiConverges (fun n => normalizedLFPP p (s19DivScale (x (φ (ψ n))) r) g) (D g))
      (by rw [hTmap]; filter_upwards [hB] with g hg; exact hg.1)
    exact this
  have hpair : ∀ᵐ h ∂μ, ∃ u v : Space p.d, 0 < D (T h) (u, v) ∧ D (T h) (u, v) < ∞ := by
    have h0 := s19_ae_pos_finite_pair p D hPre μ id (s19_isLGFPlusCont_id p)
    exact ae_of_ae_map (μ := μ) hTm.aemeasurable
      (p := fun g => ∃ u v : Space p.d, 0 < D g (u, v) ∧ D g (u, v) < ∞)
      (by rw [hTmap]; exact h0)
  have hpin := s19_pinned_dilation_identity p D hPre hr
    (i14_transformIdentity_of_covariance p D hPre hCov r.1 hr)
  obtain ⟨h, ⟨hAh, -⟩, hBh, ⟨u, v, hpos, hfin⟩, hpinh⟩ :=
    (hA.and (hB'.and (hpair.and hpin))).exists
  -- both convergences along the common subsequence `φ ∘ ψ`
  have hlsc : ∀ (ε : Scale) (g : Distribution p.d),
      LowerSemicontinuous (normalizedLFPP p ε g) := fun ε g =>
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (continuous_lfppDistance p.ξ.1 p.ρ ε g)).lowerSemicontinuous
  have hm : EpiConverges (fun n => normalizedLFPP p (x (φ (ψ n))) h) (D h) :=
    i14_epiConverges_comp (F := fun n => normalizedLFPP p (x (φ n)) h)
      (fun n => hlsc _ _) (D h).2.2 hAh hψ
  set c := HigherDimLQGMetric.sphereAvg h r.1 0
  set E := Real.exp (p.ξ.1 * c)
  have hE : 0 < E := Real.exp_pos _
  have hfac : ∀ n, 0 < s19RatioFactor p r (x (φ (ψ n))) := fun n =>
    div_pos (mul_pos hr (hapos _)) (hapos _)
  have hβ : Tendsto (fun n => ENNReal.ofReal (s19RatioFactor p r (x (φ (ψ n))) * E)) atTop
      (𝓝 (ENNReal.ofReal (b * E))) :=
    ENNReal.tendsto_ofReal ((hb.comp (hφ.comp hψ).tendsto_atTop).mul_const E)
  have hT2 : Continuous (fun z : Space p.d × Space p.d => (r.1 • z.1, r.1 • z.2)) := by
    fun_prop
  have hS2 : Continuous (fun z : Space p.d × Space p.d => (r.1⁻¹ • z.1, r.1⁻¹ • z.2)) := by
    fun_prop
  have hlimit := i14_epi_dilate_eq
    (fun z : Space p.d × Space p.d => (r.1 • z.1, r.1 • z.2))
    (fun z : Space p.d × Space p.d => (r.1⁻¹ • z.1, r.1⁻¹ • z.2)) hT2 hS2
    (fun z => by simp [smul_smul, mul_inv_cancel₀ hr.ne'])
    (fun z => by simp [smul_smul, inv_mul_cancel₀ hr.ne'])
    hm hBh hβ (ENNReal.ofReal_pos.mpr (mul_pos hb0 hE)).ne' ENNReal.ofReal_ne_top
    (fun n => (ENNReal.ofReal_pos.mpr (mul_pos (hfac n) hE)).ne') (fun _ => ENNReal.ofReal_ne_top)
    (fun n z => i14_normalizedLFPP_dilate p r (x (φ (ψ n))) h z.1 z.2) (u, v)
  -- compare with exact covariance at the positive finite pair
  have hcov := hpinh u v
  change D h (r.1 • u, r.1 • v) = _ at hlimit
  rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le] at hlimit
  have hcancel := (ENNReal.mul_left_inj hpos.ne' hfin.ne).mp hlimit
  have := (ENNReal.ofReal_eq_ofReal_iff (mul_pos (Real.rpow_pos_of_pos hr _) hE).le
    (mul_pos hb0 hE).le).mp hcancel
  have h2 := mul_right_cancel₀ hE.ne' this
  exact h2.symm

/-- The factors converge: `r a_{ε/r}/a_ε → r^{ξQ}`. -/
theorem i14_ratio_tendsto (p : Parameters) (est : UniformEstimates p) (D : Rule p)
    (hPre : PreStrong p D) (hCov : ExactCovariance p D) (hJ : JointConvergence p D)
    (r : Scale) :
    Tendsto (s19RatioFactor p r) smallScales (𝓝 (r.1 ^ (p.ξ.1 * Q p))) := by
  obtain ⟨m, M, hm, hmM, hbd⟩ := s19_ratio_bounded p est r
  have : smallScales.IsCountablyGenerated := by unfold smallScales; infer_instance
  apply tendsto_of_subseq_tendsto
  intro x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually hbd)
  have hbdd : Bornology.IsBounded (Set.Icc m M) := Metric.isBounded_Icc m M
  obtain ⟨b, hbmem, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded hbdd
    (x := fun n => s19RatioFactor p r (x (n + N)))
    (fun n => Set.mem_Icc.mpr (hN (n + N) (by omega)))
  have hbpos : 0 < b := by
    rw [closure_Icc] at hbmem
    exact lt_of_lt_of_le hm hbmem.1
  have hx' : Tendsto (fun n => x (ψ n + N)) atTop smallScales :=
    hx.comp (StrictMono.tendsto_atTop (fun a b hab => Nat.add_lt_add_right (hψ hab) N))
  have hb : b = r.1 ^ (p.ξ.1 * Q p) :=
    i14_ratio_limit_eq p D hPre hCov hJ r hx' hbpos hlim
  exact ⟨fun n => ψ n + N, by rw [← hb]; exact hlim⟩

/-- **(1.8).** For every fixed `λ>0`, `a_{λε}/a_ε → λ^{1−ξQ}`, from the joint
convergence and exact covariance of one canonical `PreStrong` rule, and I06's
bounded real-cutoff ratios. -/
theorem i14_regular_variation (p : Parameters) (est : UniformEstimates p) (D : Rule p)
    (hPre : PreStrong p D) (hCov : ExactCovariance p D) (hJ : JointConvergence p D) :
    RegularVariation p := by
  intro r
  set s : Scale := ⟨r.1⁻¹, inv_pos.mpr r.2⟩
  have hs := i14_ratio_tendsto p est D hPre hCov hJ s
  have hfun : (fun ε : Scale => a p (mulScale r ε) / a p ε) =
      fun ε => r.1 * s19RatioFactor p s ε := by
    funext ε
    unfold s19RatioFactor
    have hsc : s19DivScale ε s = mulScale r ε := by
      apply Subtype.ext
      simp only [s19DivScale, mulScale, s, div_inv_eq_mul]
      ring
    rw [hsc]
    show _ = r.1 * (r.1⁻¹ * a p (mulScale r ε) / a p ε)
    field_simp
    rw [mul_div_mul_right _ _ r.2.ne']
  rw [hfun]
  have hlimit : r.1 * s.1 ^ (p.ξ.1 * Q p) = r.1 ^ χ p := by
    simp only [s]
    rw [Real.inv_rpow r.2.le, ← Real.rpow_neg r.2.le, show χ p = 1 - p.ξ.1 * Q p from rfl,
      sub_eq_add_neg, Real.rpow_add r.2, Real.rpow_one]
  rw [← hlimit]
  exact hs.const_mul r.1

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i14_epi_dilate_eq
#print axioms PositiveQMetric.Interfaces.i14_transformIdentity_of_covariance
#print axioms PositiveQMetric.Interfaces.i14_normalizedLFPP_dilate
#print axioms PositiveQMetric.Interfaces.i14_ratio_limit_eq
#print axioms PositiveQMetric.Interfaces.i14_regular_variation
