import PositiveQMetric.S19.InternalConvergence
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.Interfaces.I01Normalizer
import PositiveQMetric.S19.ReferenceLaw
import PositiveQMetric.S19.ProfileCharacter
import PositiveQMetric.S19.LFPPCoordinate

/-!
# SV-19.12: identification of every fixed normalizer ratio, (1.8)

Theorem 13.35, paper p. 87, text lines 4615–4617: "For fixed `r`, any limit of
the bounded positive factors `r a_{ε/r}/a_ε` is identified by the exact LFPP
coordinate change and Proposition 13.33 as `r^{ξQ}`, evaluating at one positive
finite pair. Every subsequential factor limit has that value, so the factors
converge. Put `r = λ⁻¹`."

Blueprint `SV-19.12`. Proved here:

* `s19_ratio_bounded`: the deterministic factors `b_ε = r a_{ε/r}/a_ε` are, for
  small `ε`, in a compact subinterval of `(0,∞)`. This is U7's boundedness,
  derived from I06's real-cutoff ratio bounds (`UniformEstimates`, Theorem 11.1
  item 1), with no regular-variation conclusion used;
* `s19_lfppDistanceIn_addConst`: exact constant shift `D^ε_{h+c}=e^{ξc}D^ε_h`;
* `s19_ratio_limit_eq`: every subsequential limit `b` equals `r^{ξQ}`. The
  positive finite pair is the reference pair `(0,e₁)` in `B₂` for `T_r h`, which
  corresponds to `(0,re₁)` in `B_{2r}` for `h`. The two limits are matched by the
  pinned identity `E_h(rx,ry)=r^{ξQ}e^{ξh_r(0)}E_{T_rh}(x,y)` (SV-19.4–.5) and
  the dilation transport of internal distances (`s19_internal_dilate`);
* `s19_regular_variation`: `Assembly.RegularVariation p`, i.e. (1.8).

Inputs: SV-19.4–.5's transform identity with `k(r)=r^{ξQ}`, SV-19.8's regular reference
law, and the output of SV-19.9–.10 in fixed-cube form (`S19CubeConvergence`,
the full-family convergence in probability of normalized internal variables;
SV-19.10's convergence part is BLOCKED on the enhanced-coupling carrier, see the
report).

IMPRECISE (recorded in the report): the source's "evaluating at one positive
finite pair" cannot use rational pairs on both sides when `r` is irrational. With
internal variables in cubes one side is the reference pair `(0,e₁)` and the
other is the deterministic pair `(0,re₁)` in `B_{2r}`. So the required
convergence is at deterministic, not only rational, endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise
open HigherDimLFPP.DGZ (obox cbox)

namespace PositiveQMetric

open Assembly

/-- `ε/r` as a positive scale. -/
def s19DivScale (ε r : Scale) : Scale := ⟨ε.1 / r.1, div_pos ε.2 r.2⟩

/-- The deterministic factor `b_ε(r) = r a_{ε/r}/a_ε`. -/
def s19RatioFactor (p : Parameters) (r ε : Scale) : ℝ :=
  r.1 * a p (s19DivScale ε r) / a p ε

/-- **Output of SV-19.9–SV-19.10 in fixed-cube form** (Theorem 13.35: "the
entire normalized LFPP family and its normalizing internal variable converge in
probability"). For the open cube `B_R(0)` and a deterministic endpoint `y` in it,
along every cutoff sequence there is a subsequence on which, for the pinned
field, the normalized prelimit internal distance from `0` to `y` converges a.s.
to the actual internal distance of `D`. SV-19.9 proves this along an enhanced
coupling from §12's recovery/extraction; the passage to the original field space
for the whole family is SV-19.10's blocked convergence part. -/
def S19CubeConvergence (p : Parameters) (D : Rule p) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ y : Space p.d, y ∈ obox (0 : Space p.d) R →
    ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
        Tendsto (fun n => ENNReal.ofReal (a p (ε (φ n)))⁻¹ *
            lfppDistanceIn p.ξ.1 p.ρ (ε (φ n)) h (obox (0 : Space p.d) R) 0 y) atTop
          (𝓝 (internal (D h) (obox (0 : Space p.d) R) 0 y))

/-! ## Exact constant shift of the prelimit metric -/

theorem s19_mollify_addConst {d : ℕ} (ρ : Mollifier d) (ε : Scale) (h : Distribution d)
    (c : ℝ) (x : Space d) :
    mollify ρ ε (HigherDimLQGMetric.addConst h c) x = mollify ρ ε h x + c := by
  unfold mollify
  rw [HigherDimLQGMetric.addConst_apply]
  have := integral_mollifierTest ρ ε x
  simp only [this, mul_one]

/-- The exact constant Weyl shift of convolution LFPP. -/
theorem s19_lfppDistanceIn_addConst {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (c : ℝ) (U : Set (Space d)) (x y : Space d) :
    lfppDistanceIn ξ ρ ε (HigherDimLQGMetric.addConst h c) U x y =
      ENNReal.ofReal (Real.exp (ξ * c)) * lfppDistanceIn ξ ρ ε h U x y := by
  unfold lfppDistanceIn weightedDistanceIn HigherDimLQGMetric.fieldDistIn
  have hc0 : ENNReal.ofReal (Real.exp (ξ * c)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine iInf_congr fun P => ?_
  unfold HigherDimLQGMetric.lfppLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
  rw [s19_mollify_addConst, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
    ← Real.exp_add]
  congr 3
  ring

/-! ## Boundedness of the factors (U7 from I06) -/

/-- The dyadic depth `-log₂ u ≥ 0` of a scale `u ≤ 1`. -/
def s19Depth (u : Scale) (hu : u.1 ≤ 1) : NNReal :=
  ⟨-Real.logb 2 u.1, neg_nonneg.mpr (Real.logb_nonpos (by norm_num) u.2.le hu)⟩

theorem s19_dyadicScale_depth (u : Scale) (hu : u.1 ≤ 1) : dyadicScale (s19Depth u hu) = u := by
  apply Subtype.ext
  show (2 : ℝ) ^ (-(-Real.logb 2 u.1)) = u.1
  rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) u.2]

/-- I06's real-cutoff ratio bound, read at two arbitrary scales `v ≤ u ≤ 1`. -/
theorem s19_ratio_two_scales {p : Parameters} {c C : ℝ}
    (hbd : ∀ s t : NNReal, s ≤ t →
      c * (2 : ℝ) ^ ((χ p - 1) * (t - s)) ≤ a p (dyadicScale s) / a p (dyadicScale t) ∧
      a p (dyadicScale s) / a p (dyadicScale t) ≤ C * (2 : ℝ) ^ ((χ p + 1) * (t - s)))
    (u v : Scale) (hu : u.1 ≤ 1) (hv : v.1 ≤ 1) (hvu : v.1 ≤ u.1) :
    c * (2 : ℝ) ^ ((χ p - 1) * Real.logb 2 (u.1 / v.1)) ≤ a p u / a p v ∧
      a p u / a p v ≤ C * (2 : ℝ) ^ ((χ p + 1) * Real.logb 2 (u.1 / v.1)) := by
  have hst : s19Depth u hu ≤ s19Depth v hv := by
    show -Real.logb 2 u.1 ≤ -Real.logb 2 v.1
    exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num) v.2 hvu)
  have hb := hbd _ _ hst
  rw [s19_dyadicScale_depth, s19_dyadicScale_depth] at hb
  have hdiff : ((s19Depth v hv : NNReal) : ℝ) - (s19Depth u hu : NNReal) =
      Real.logb 2 (u.1 / v.1) := by
    show -Real.logb 2 v.1 - -Real.logb 2 u.1 = _
    rw [Real.logb_div u.2.ne' v.2.ne']; ring
  rw [hdiff] at hb
  exact hb

/-- **U7 boundedness from I06.** For each fixed `r>0` the factors
`r a_{ε/r}/a_ε` lie, for small `ε`, in a fixed compact subinterval of `(0,∞)`. -/
theorem s19_ratio_bounded (p : Parameters) (est : UniformEstimates p) (r : Scale) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᶠ ε in smallScales,
      m ≤ s19RatioFactor p r ε ∧ s19RatioFactor p r ε ≤ M := by
  obtain ⟨c, C, hc, hC, hbd⟩ := est.1 1 one_pos
  have hapos := (Interfaces.i01_holds p).1
  set L := |Real.logb 2 r.1|
  set lo := c * (2 : ℝ) ^ ((χ p - 1) * L)
  set hi := C * (2 : ℝ) ^ ((χ p + 1) * L)
  have hlo : 0 < lo := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  have hhi : 0 < hi := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  have hsmall : ∀ᶠ ε : Scale in smallScales, ε.1 ≤ 1 ∧ (s19DivScale ε r).1 ≤ 1 := by
    have h1 : ∀ᶠ x : ℝ in 𝓝 0, x < min 1 r.1 := gt_mem_nhds (lt_min one_pos r.2)
    filter_upwards [tendsto_comap.eventually h1] with ε hε
    refine ⟨(lt_of_lt_of_le hε (min_le_left _ _)).le, ?_⟩
    show ε.1 / r.1 ≤ 1
    rw [div_le_one r.2]; exact (lt_of_lt_of_le hε (min_le_right _ _)).le
  have hpair : ∀ ε : Scale, ε.1 ≤ 1 → (s19DivScale ε r).1 ≤ 1 →
      (lo ≤ a p ε / a p (s19DivScale ε r) ∧ a p ε / a p (s19DivScale ε r) ≤ hi) ∨
      (lo ≤ a p (s19DivScale ε r) / a p ε ∧ a p (s19DivScale ε r) / a p ε ≤ hi) := by
    intro ε h1 h2
    have hdiv : (s19DivScale ε r).1 = ε.1 / r.1 := rfl
    rcases le_total 1 r.1 with hr1 | hr1
    · left
      have hvu : (s19DivScale ε r).1 ≤ ε.1 := by
        rw [hdiv]; exact div_le_self ε.2.le hr1
      have hb := s19_ratio_two_scales hbd ε (s19DivScale ε r) h1 h2 hvu
      have hl : Real.logb 2 (ε.1 / (s19DivScale ε r).1) = L := by
        rw [hdiv, div_div_cancel₀ ε.2.ne']
        exact (abs_of_nonneg (Real.logb_nonneg (by norm_num) hr1)).symm
      rw [hl] at hb
      exact hb
    · right
      have hvu : ε.1 ≤ (s19DivScale ε r).1 := by
        rw [hdiv]; exact le_div_self ε.2.le r.2 hr1
      have hb := s19_ratio_two_scales hbd (s19DivScale ε r) ε h2 h1 hvu
      have hl : Real.logb 2 ((s19DivScale ε r).1 / ε.1) = L := by
        have hq : ε.1 / r.1 / ε.1 = r.1⁻¹ := by
          rw [div_right_comm, div_self ε.2.ne', one_div]
        rw [hdiv, hq, Real.logb_inv]
        exact (abs_of_nonpos (Real.logb_nonpos (by norm_num) r.2.le hr1)).symm
      rw [hl] at hb
      exact hb
  refine ⟨r.1 * min lo hi⁻¹, r.1 * max (max hi lo⁻¹) (min lo hi⁻¹),
    mul_pos r.2 (lt_min hlo (inv_pos.mpr hhi)),
    mul_le_mul_of_nonneg_left (le_max_right _ _) r.2.le, ?_⟩
  filter_upwards [hsmall] with ε ⟨h1, h2⟩
  have ha := hapos ε
  have ha' := hapos (s19DivScale ε r)
  unfold s19RatioFactor
  rw [mul_div_assoc]
  rcases hpair ε h1 h2 with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · have hq : a p (s19DivScale ε r) / a p ε = (a p ε / a p (s19DivScale ε r))⁻¹ := by
      rw [inv_div]
    have hq0 : 0 < a p ε / a p (s19DivScale ε r) := div_pos ha ha'
    constructor
    · apply mul_le_mul_of_nonneg_left _ r.2.le
      rw [hq]
      exact (min_le_right _ _).trans ((inv_le_inv₀ hhi hq0).mpr hu)
    · apply mul_le_mul_of_nonneg_left _ r.2.le
      rw [hq]
      exact (((inv_le_inv₀ hq0 hlo).mpr hl).trans (le_max_right _ _)).trans (le_max_left _ _)
  · constructor
    · exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hl) r.2.le
    · exact mul_le_mul_of_nonneg_left ((hu.trans (le_max_left _ _)).trans (le_max_left _ _))
        r.2.le

/-! ## Identification of subsequential limits -/

theorem s19_affineComp_eq_addConst (p : Parameters) (r : ℝ) (h : Distribution p.d) :
    HigherDimLQGMetric.affineComp r 0 h =
      HigherDimLQGMetric.addConst (s19NormalizedDilation p r h)
        (HigherDimLQGMetric.sphereAvg h r 0) := by
  rw [s19NormalizedDilation, HigherDimLQGMetric.addConst_addConst, neg_add_cancel,
    HigherDimLQGMetric.addConst_zero]

theorem s19_tendsto_divScale {x : ℕ → Scale} (hx : Tendsto x atTop smallScales) (r : Scale) :
    Tendsto (fun n => s19DivScale (x n) r) atTop smallScales := by
  unfold smallScales at hx ⊢
  rw [tendsto_comap_iff] at hx ⊢
  have := hx.div_const r.1
  simpa [s19DivScale, Function.comp_def] using this

/-- **SV-19.12, identification.** Every subsequential limit of the factors
`r a_{ε/r}/a_ε` equals `r^{ξQ}`. -/
theorem s19_ratio_limit_eq (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    (hlfpp : S19LFPPCoordinateChangeInput p) (hconv : S19CubeConvergence p D)
    (hreg : ReferenceLawRegular D)
    (r : Scale) (hk : S19TransformIdentity p D r.1 (r.1 ^ (p.ξ.1 * Q p)))
    {x : ℕ → Scale} (hx : Tendsto x atTop smallScales) {b : ℝ}
    (hb : Tendsto (fun n => s19RatioFactor p r (x n)) atTop (𝓝 b)) :
    b = r.1 ^ (p.ξ.1 * Q p) := by
  have := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  set e₁ := HigherDimLFPP.e₁ p.d
  have hapos := (Interfaces.i01_holds p).1
  have hr := r.2
  have hκ : 0 < r.1 ^ (p.ξ.1 * Q p) := Real.rpow_pos_of_pos r.2 _
  -- the two cube configurations
  have he₁ : e₁ ∈ obox (0 : Space p.d) 2 := by
    rw [← s19_cube_eq_obox]; exact HigherDimLFPP.e₁_mem_cube p.d
  have hre₁ : r.1 • e₁ ∈ obox (0 : Space p.d) (r.1 * 2) := by
    rw [← s19_smul_obox r.2]; exact Set.smul_mem_smul_set he₁
  obtain ⟨φ, hφ, hA⟩ := hconv (r.1 * 2) (mul_pos r.2 two_pos) (r.1 • e₁) hre₁ x hx
  obtain ⟨ψ, hψ, hB⟩ := hconv 2 two_pos e₁ he₁ (fun n => s19DivScale (x (φ n)) r)
    (s19_tendsto_divScale (hx.comp hφ.tendsto_atTop) r)
  have hBT := ae_of_ae_map (s19_measurable_normalizedDilation p r.1).aemeasurable
    (by rw [s19_map_normalizedDilation p r.2]; exact hB)
  have hregT := ae_of_ae_map (s19_measurable_normalizedDilation p r.1).aemeasurable
    (by rw [s19_map_normalizedDilation p r.2]; exact hreg.2.1)
  have hpin := s19_pinned_dilation_identity p D hPre r.2 hk
  obtain ⟨h, hAh, hBh, hregh, hpinh⟩ := (hA.and (hBT.and (hregT.and hpin))).exists
  set T := s19NormalizedDilation p r.1 h
  set c := HigherDimLQGMetric.sphereAvg h r.1 0
  set E := ENNReal.ofReal (Real.exp (p.ξ.1 * c))
  set J := internal (D T) (obox (0 : Space p.d) 2) 0 e₁
  have hJ : J = reference D T := by
    unfold reference; rw [s19_cube_eq_obox]
  have hJpos : 0 < J := by rw [hJ]; exact hregh.1
  have hJtop : J < ∞ := by rw [hJ]; exact hregh.2
  -- the exact prelimit identity
  have hident : ∀ n,
      ENNReal.ofReal (a p (x (φ (ψ n))))⁻¹ *
          lfppDistanceIn p.ξ.1 p.ρ (x (φ (ψ n))) h (obox (0 : Space p.d) (r.1 * 2)) 0 (r.1 • e₁) =
        ENNReal.ofReal (s19RatioFactor p r (x (φ (ψ n)))) * E *
          (ENNReal.ofReal (a p (s19DivScale (x (φ (ψ n))) r))⁻¹ *
            lfppDistanceIn p.ξ.1 p.ρ (s19DivScale (x (φ (ψ n))) r) T
              (obox (0 : Space p.d) 2) 0 e₁) := by
    intro n
    set ε := x (φ (ψ n))
    have hε := hapos ε
    have hε' := hapos (s19DivScale ε r)
    have h1 : lfppDistanceIn p.ξ.1 p.ρ ε h (obox (0 : Space p.d) (r.1 * 2)) 0 (r.1 • e₁) =
        ENNReal.ofReal r.1 * (E * lfppDistanceIn p.ξ.1 p.ρ (s19DivScale ε r) T
          (obox (0 : Space p.d) 2) 0 e₁) := by
      have hl := hlfpp r ε h (obox 0 2) 0 e₁
      rw [smul_zero, s19_smul_obox r.2] at hl
      rw [hl, s19_affineComp_eq_addConst p r.1 h, s19_lfppDistanceIn_addConst]
      rfl
    rw [h1]
    have hreal : (a p ε)⁻¹ * r.1 = s19RatioFactor p r ε * (a p (s19DivScale ε r))⁻¹ := by
      unfold s19RatioFactor; field_simp
    calc ENNReal.ofReal (a p ε)⁻¹ * (ENNReal.ofReal r.1 *
          (E * lfppDistanceIn p.ξ.1 p.ρ (s19DivScale ε r) T (obox 0 2) 0 e₁))
        = ENNReal.ofReal ((a p ε)⁻¹ * r.1) *
          (E * lfppDistanceIn p.ξ.1 p.ρ (s19DivScale ε r) T (obox 0 2) 0 e₁) := by
          rw [ENNReal.ofReal_mul (inv_pos.mpr hε).le, mul_assoc]
      _ = ENNReal.ofReal (s19RatioFactor p r ε) * ENNReal.ofReal (a p (s19DivScale ε r))⁻¹ *
          (E * lfppDistanceIn p.ξ.1 p.ρ (s19DivScale ε r) T (obox 0 2) 0 e₁) := by
          rw [hreal, ENNReal.ofReal_mul (by unfold s19RatioFactor; positivity)]
      _ = _ := by ring
  -- limits of both sides
  have hL : Tendsto (fun n => ENNReal.ofReal (a p (x (φ (ψ n))))⁻¹ *
      lfppDistanceIn p.ξ.1 p.ρ (x (φ (ψ n))) h (obox (0 : Space p.d) (r.1 * 2)) 0 (r.1 • e₁))
      atTop (𝓝 (internal (D h) (obox (0 : Space p.d) (r.1 * 2)) 0 (r.1 • e₁))) :=
    hAh.comp hψ.tendsto_atTop
  have hfac : Tendsto (fun n => ENNReal.ofReal (s19RatioFactor p r (x (φ (ψ n)))) * E)
      atTop (𝓝 (ENNReal.ofReal b * E)) :=
    ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal ((hb.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop))
      (Or.inr ENNReal.ofReal_ne_top)
  have hR : Tendsto (fun n => ENNReal.ofReal (s19RatioFactor p r (x (φ (ψ n)))) * E *
      (ENNReal.ofReal (a p (s19DivScale (x (φ (ψ n))) r))⁻¹ *
        lfppDistanceIn p.ξ.1 p.ρ (s19DivScale (x (φ (ψ n))) r) T (obox (0 : Space p.d) 2) 0 e₁))
      atTop (𝓝 (ENNReal.ofReal b * E * J)) :=
    ENNReal.Tendsto.mul hfac (Or.inr hJtop.ne) hBh
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have hlim : internal (D h) (obox (0 : Space p.d) (r.1 * 2)) 0 (r.1 • e₁) =
      ENNReal.ofReal b * E * J :=
    tendsto_nhds_unique hL (by simpa only [hident] using hR)
  -- the pinned identity on internal distances
  have hmul : ∀ u v : Space p.d, (D h).toExtMetric (r.1 • u, r.1 • v) =
      ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * c)) * (D T).toExtMetric (u, v) := by
    intro u v
    show D h (r.1 • u, r.1 • v) = _
    rw [hpinh u v, ← mul_assoc, ← ENNReal.ofReal_mul hκ.le]
    rfl
  have hpinI : internal (D h) (obox (0 : Space p.d) (r.1 * 2)) 0 (r.1 • e₁) =
      ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * c)) * J := by
    have := s19_internal_dilate (D h).toExtMetric (D T).toExtMetric r.2
      (mul_pos hκ (Real.exp_pos _)) hmul (obox 0 2) 0 e₁
    unfold internal
    rw [smul_zero, s19_smul_obox r.2] at this
    exact this
  -- cancel the positive finite factor
  have hb0 : 0 ≤ b := by
    refine ge_of_tendsto hb (Eventually.of_forall fun n => ?_)
    unfold s19RatioFactor
    have := hapos (x n); have := hapos (s19DivScale (x n) r)
    positivity
  have heq : ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * c)) * J =
      ENNReal.ofReal (b * Real.exp (p.ξ.1 * c)) * J := by
    rw [← hpinI, hlim, ENNReal.ofReal_mul hb0]
  have hcancel := (ENNReal.mul_left_inj hJpos.ne' hJtop.ne).mp heq
  have := (ENNReal.ofReal_eq_ofReal_iff (mul_pos hκ (Real.exp_pos _)).le
    (mul_nonneg hb0 (Real.exp_pos _).le)).mp hcancel
  have hexp := Real.exp_pos (p.ξ.1 * c)
  field_simp at this
  linarith [this]

/-- The factors converge: `r a_{ε/r}/a_ε → r^{ξQ}`. -/
theorem s19_ratio_tendsto (p : Parameters) (est : UniformEstimates p) (D : Rule p)
    (hPre : PreStrong p D) (hlfpp : S19LFPPCoordinateChangeInput p)
    (hconv : S19CubeConvergence p D) (hreg : ReferenceLawRegular D)
    (r : Scale) (hk : S19TransformIdentity p D r.1 (r.1 ^ (p.ξ.1 * Q p))) :
    Tendsto (s19RatioFactor p r) smallScales (𝓝 (r.1 ^ (p.ξ.1 * Q p))) := by
  obtain ⟨m, M, hm, hmM, hbd⟩ := s19_ratio_bounded p est r
  haveI : smallScales.IsCountablyGenerated := by unfold smallScales; infer_instance
  apply tendsto_of_subseq_tendsto
  intro x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually hbd)
  have hbdd : Bornology.IsBounded (Set.Icc m M) := Metric.isBounded_Icc m M
  obtain ⟨b, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded hbdd
    (x := fun n => s19RatioFactor p r (x (n + N)))
    (fun n => Set.mem_Icc.mpr (hN (n + N) (by omega)))
  have hx' : Tendsto (fun n => x (ψ n + N)) atTop smallScales :=
    hx.comp (StrictMono.tendsto_atTop (fun a b hab => Nat.add_lt_add_right (hψ hab) N))
  have hb : b = r.1 ^ (p.ξ.1 * Q p) :=
    s19_ratio_limit_eq p D hPre hlfpp hconv hreg r hk hx' hlim
  exact ⟨fun n => ψ n + N, by rw [← hb]; exact hlim⟩

/-- **SV-19.12 / (1.8).** For every fixed `λ>0`, `a_{λε}/a_ε → λ^{1−ξQ}`. -/
theorem s19_regular_variation (p : Parameters) (est : UniformEstimates p) (D : Rule p)
    (hPre : PreStrong p D) (hlfpp : S19LFPPCoordinateChangeInput p)
    (hconv : S19CubeConvergence p D) (hreg : ReferenceLawRegular D)
    (hk : ∀ r : ℝ, 0 < r → S19TransformIdentity p D r (r ^ (p.ξ.1 * Q p))) :
    RegularVariation p := by
  intro r
  set s : Scale := ⟨r.1⁻¹, inv_pos.mpr r.2⟩
  have hs := s19_ratio_tendsto p est D hPre hlfpp hconv hreg s (hk s.1 s.2)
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


/-- SV-19.4–.5: the transform identity holds with the identified character
`k(r) = r^{ξQ}`. -/
theorem s19_transformIdentity_rpow (p : Parameters) (raw : Rule p → ℝ → ℝ)
    (hRaw : Interfaces.I12RawScaleComparisonInput p raw)
    (hClass : S19RescaledWeakClassInput p)
    (hCross : S19UniformCrossingQuantileInput p raw)
    (est : UniformEstimates p) (rig : CanonicalRigidityStatement p)
    (D : Rule p) (hD : Canonical p D) (hPre : PreStrong p D) :
    ∀ r : ℝ, 0 < r → S19TransformIdentity p D r (r ^ (p.ξ.1 * Q p)) := by
  obtain ⟨k, hkpos, hkmul, hcompare, hscale⟩ :=
    s19_rescaling_character p raw hClass hCross est rig D hD hPre
  have hk := s19_character_eq_rpow_of_raw_profile k (raw D) p.ξ.1 (Q p) hkpos hkmul
    (hRaw est D hD hPre) hcompare
  intro r hr Ω _ P _ g hg
  have := hscale P g hg ⟨r, hr⟩
  rw [hk r hr] at this
  exact this

/-- **SV-19.12 from the named inputs.** Regular variation (1.8) for the
normalizer, given a canonical `PreStrong` rule with §12 geometry whose
normalized internal variables converge (SV-19.10's output). U7's exact
coordinate change is proved (`s19_lfpp_coordinate_change`). -/
theorem s19_regular_variation_of_inputs (p : Parameters) (raw : Rule p → ℝ → ℝ)
    (hRaw : Interfaces.I12RawScaleComparisonInput p raw)
    (hClass : S19RescaledWeakClassInput p)
    (hCross : S19UniformCrossingQuantileInput p raw)
    (est : UniformEstimates p) (rig : CanonicalRigidityStatement p)
    (D : Rule p) (hD : Canonical p D) (hPre : PreStrong p D) (hGeo : Geometry p D)
    (hconv : S19CubeConvergence p D) : RegularVariation p :=
  s19_regular_variation p est D hPre (s19_lfpp_coordinate_change p) hconv
    (s19_reference_law_regular_of_geometry p D hPre hGeo)
    (s19_transformIdentity_rpow p raw hRaw hClass hCross est rig D hD hPre)

end PositiveQMetric

#print axioms PositiveQMetric.s19_lfppDistanceIn_addConst
#print axioms PositiveQMetric.s19_ratio_bounded
#print axioms PositiveQMetric.s19_ratio_limit_eq
#print axioms PositiveQMetric.s19_ratio_tendsto
#print axioms PositiveQMetric.s19_regular_variation
#print axioms PositiveQMetric.s19_transformIdentity_rpow
#print axioms PositiveQMetric.s19_regular_variation_of_inputs
