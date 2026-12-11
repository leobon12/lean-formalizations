import MinkowskiContent.Coarse.Lemma31
import MinkowskiContent.Field.MetricScaling

/-!
# The scaling–tilt lemma (blueprint A §A4.8; packet MA-2)

Source: [MC] §4.3 ("exact fine-field scaling and the coarse Gaussian tilt"), §5 and §6 (6.8); blueprint `blueprint/A.md`
§A4.8; part B's I-A2 (the coarse multiplier `𝒜_{z,r}`).

For a strong metric `D` at `(ξ, Q)` (`ξ > 0`), the fine field `X` of a white noise, `r = e^{-t}` (`t ≥ 0`), a nonempty
bounded open template `V` and a functional `Φ : ContMetric d → [0, ∞]` which agrees **on length metrics** with a Borel
function (e.g. `D ↦ D^V(u, v)`, `diam(K; D^V)`, `N_ε(C; D^V)` through `Coarse/Joint.lean`'s Borel versions) and is
(i) **Weyl-monotone on `V`**: `Φ(D₁) ≤ e^b Φ(D₂)` whenever `D₁, D₂` are length metrics with `D₁^V ≤ e^b D₂^V` on `V × V`, and
(ii) **homogeneous on length metrics**: `Φ(λ D) = λ Φ(D)`,

* `scaling_tilt`: `E[Φ(D_X(r · + z, r · + z))^s] ≤ C r^{χ(s)} E[Φ(D_X)^s]` for all `s > 0`, `χ(s) = ξQs − ξ²s²/2`;
* `scaling_tilt_neg`: if moreover `Φ(D₁) ≥ e^a Φ(D₂)` whenever `D₁^V ≥ e^a D₂^V`, then
  `E[Φ(D_X(r · + z, r · + z))^{-s}] ≤ C r^{-ξQs - ξ²s²/2} E[Φ(D_X)^{-s}]`.

Proof (blueprint A4.8): a.s. `D_X^{z+rV}(z + r·, z + r·) ≤ e^{ξ M} r^{ξQ} D_{X'}^V` with `M = sup_{z + r V̄} X_t`
(MA-1's `ae_internal_scale_recursion`, (3.4) + Weyl), so `Φ(D_X(r · + z)) ≤ e^{ξM} r^{ξQ} Φ(D_{X'})`; `M` is a function of
`X_t` (measurable for `𝓕_t`), independent of `X' = X^{<r}(r · + z)`, which has the law of `X` (MA-1's
`indepFun_fineShift_filt`, `map_fineShift`); `E e^{sξM} ≤ C r^{-s²ξ²/2}` is (3.8).

Also: `exists_lintegral_coarseMult_le` (part B's I-A2: `E 𝒜_{z,r}^s ≤ C r^{χ(s)}`, `𝒜 = r^{ξQ} e^{ξ sup_{z+rV₀} X_t}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (fieldX fineShift coarseC filt)

namespace MinkowskiContent.Coarse

variable {d : ℕ}

/-- The exponent `χ(s) = ξ Q s − ξ² s²/2`. -/
def chi (ξ Q s : ℝ) : ℝ := ξ * Q * s - ξ ^ 2 * s ^ 2 / 2

/-! ## Suprema and infima over a window -/

/-- `sup_{v ∈ K} f(z + r v)`. -/
def winSup (K : Set (Rd d)) (z : Rd d) (r : ℝ) (f : C(Rd d, ℝ)) : ℝ := ⨆ v : K, f (z + r • (v : Rd d))

/-- `inf_{v ∈ K} f(z + r v) = −sup_{v ∈ K} (−f)(z + r v)`. -/
def winInf (K : Set (Rd d)) (z : Rd d) (r : ℝ) (f : C(Rd d, ℝ)) : ℝ := -winSup K z r (-f)

theorem bddAbove_win {K : Set (Rd d)} (hK : IsCompact K) (z : Rd d) (r : ℝ) (f : C(Rd d, ℝ)) :
    BddAbove (range fun v : K => f (z + r • (v : Rd d))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact (isCompact_range (by fun_prop : Continuous fun v : K => f (z + r • (v : Rd d)))).bddAbove

theorem le_winSup {K : Set (Rd d)} (hK : IsCompact K) (z : Rd d) (r : ℝ) (f : C(Rd d, ℝ)) {v : Rd d}
    (hv : v ∈ K) : f (z + r • v) ≤ winSup K z r f :=
  le_ciSup (bddAbove_win hK z r f) ⟨v, hv⟩

theorem winInf_le {K : Set (Rd d)} (hK : IsCompact K) (z : Rd d) (r : ℝ) (f : C(Rd d, ℝ)) {v : Rd d}
    (hv : v ∈ K) : winInf K z r f ≤ f (z + r • v) := by
  have h := le_winSup hK z r (-f) hv
  simp only [ContinuousMap.neg_apply] at h
  unfold winInf
  linarith

theorem exists_eq_winSup {K : Set (Rd d)} (hK : IsCompact K) (hne : K.Nonempty) (z : Rd d) (r : ℝ)
    (f : C(Rd d, ℝ)) : ∃ v ∈ K, f (z + r • v) = winSup K z r f := by
  have : Nonempty K := hne.to_subtype
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne (by fun_prop : Continuous fun v => f (z + r • v)).continuousOn
  refine ⟨v, hv, le_antisymm (le_winSup hK z r f hv) (ciSup_le fun w => hmax w.2)⟩

/-- `f ↦ sup_{v ∈ K} f(z + r v)` is Borel on `C(ℝ^d, ℝ)` (`K` compact). -/
theorem measurable_winSup {K : Set (Rd d)} (hK : IsCompact K) (z : Rd d) (r : ℝ) :
    Measurable (winSup K z r) := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · have : IsEmpty K := by rw [hKe]; exact Set.isEmpty_coe_sort.2 rfl
    have e : winSup K z r = fun _ => 0 := funext fun f => Real.iSup_of_isEmpty _
    rw [e]; exact measurable_const
  have : Nonempty K := hKne.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq K
  have e : winSup K z r = fun f => ⨆ k, f (z + r • (u k : Rd d)) := by
    funext f
    exact LQGMetric.SupTail.iSup_eq_iSup_denseSeq (by fun_prop) hu (bddAbove_win hK z r f)
  rw [e]
  exact Measurable.iSup fun k => ContinuousMap.measurable_eval _

theorem measurable_winInf {K : Set (Rd d)} (hK : IsCompact K) (z : Rd d) (r : ℝ) :
    Measurable (winInf K z r) :=
  ((measurable_winSup hK z r).comp (continuous_neg.measurable)).neg

/-! ## Part B's I-A2: the coarse multiplier -/

section Coarse

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The coarse multiplier** (part B's I-A2): `E (r^{ξQ} e^{ξ sup_{z+rV₀} X_t})^s ≤ C r^{χ(s)}`, i.e.
`E sup_{v ∈ V₀} (e^{-ξQt} e^{ξ X_t(z + rv)})^s ≤ C e^{-t χ(s)}` (`t ≥ 0`, `s ≥ 0`, any real `ξ`, `Q`). -/
theorem exists_lintegral_coarseMult_le (hW : IsWhiteNoise P W) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
    (ξ Q s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z : Rd d,
      ∫⁻ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (-(ξ * Q * s * t)) *
        Real.exp (s * ξ * bandField P W t (z + Real.exp (-t) • v) ω)) ∂P ≤
          ENNReal.ofReal (C * Real.exp (-(t * chi ξ Q s))) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_iSup_exp_le hW hV₀ (s * ξ) 1 (by norm_num)
  refine ⟨C, hC, fun t ht z => ?_⟩
  have hpt : ∀ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (-(ξ * Q * s * t)) *
      Real.exp (s * ξ * bandField P W t (z + Real.exp (-t) • v) ω)) =
      ENNReal.ofReal (Real.exp (-(ξ * Q * s * t))) * ⨆ v ∈ V₀,
        ENNReal.ofReal (Real.exp (s * ξ * (1 * bandField P W t (z + Real.exp (-t) • v) ω))) := by
    intro ω
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun v => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ => ?_
    rw [one_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (Real.exp (-(ξ * Q * s * t))) * ∫⁻ ω, ⨆ v ∈ V₀,
        ENNReal.ofReal (Real.exp (s * ξ * (1 * bandField P W t (z + Real.exp (-t) • v) ω))) ∂P
      ≤ ENNReal.ofReal (Real.exp (-(ξ * Q * s * t))) * ENNReal.ofReal (C * Real.exp ((s * ξ) ^ 2 * t / 2)) :=
        mul_le_mul_right (h t ht z) _
    _ = ENNReal.ofReal (C * Real.exp (-(t * chi ξ Q s))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [mul_left_comm, ← Real.exp_add, chi]
        congr 2
        ring

end Coarse

/-! ## The scaling–tilt lemma -/

section ScalingTilt

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The a.s. pathwise comparison behind A4.8: with `M = sup_{z + r K} X_t` and `m = inf_{z + r K} X_t`
(`K ⊇ V`, `K` compact), `e^{ξ m} (r^{ξQ} D_{X'})^V ≤ (D_X(r · + z))^V ≤ e^{ξ M} (r^{ξQ} D_{X'})^V`. -/
theorem ae_internal_affine_fieldX_mem (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) (hW : IsWhiteNoise P W)
    {V K : Set (Rd d)} (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K) (t : ℝ) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ u v : Rd d,
      ENNReal.ofReal (Real.exp (ξ * winInf K z (Real.exp (-t)) (coarseC P W t ω))) *
          ((D (fineShift P W t z ω)).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _)).internal V u v ≤
        ((D (fieldX P W ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z).internal V u v ∧
      ((D (fieldX P W ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z).internal V u v ≤
        ENNReal.ofReal (Real.exp (ξ * winSup K z (Real.exp (-t)) (coarseC P W t ω))) *
          ((D (fineShift P W t z ω)).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _)).internal V u v := by
  filter_upwards [MinkowskiContent.Field.ae_internal_scale_recursion hD hW t z] with ω hω u v
  have hwin : ∀ x ∈ (fun u => Real.exp (-t) • u + z) '' V, ∃ w ∈ K, x = z + Real.exp (-t) • w := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hVK hw, add_comm _ _⟩
  have h := hω 0 V hV (ξ * winInf K z (Real.exp (-t)) (coarseC P W t ω))
    (ξ * winSup K z (Real.exp (-t)) (coarseC P W t ω))
    (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := hwin x hx
      have := winInf_le hK z (Real.exp (-t)) (coarseC P W t ω) hw
      simp only [ContinuousMap.zero_apply, add_zero]
      exact mul_le_mul_of_nonneg_left this hξ.le)
    (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := hwin x hx
      have := le_winSup hK z (Real.exp (-t)) (coarseC P W t ω) hw
      simp only [ContinuousMap.zero_apply, add_zero]
      exact mul_le_mul_of_nonneg_left this hξ.le) u v
  rw [HigherDimLQGMetric.addFun_zero] at h
  rw [HigherDimLQGMetric.ContMetric.internal_affine, HigherDimLQGMetric.ContMetric.internal_smul]
  exact h

omit [NeZero d] in
theorem measurable_comp_D_rpow (hD : IsStrongExpMetric d ξ Q D) {Φ : ContMetric d → ℝ≥0∞} (hΦ : Measurable Φ)
    (s : ℝ) : Measurable fun h : DistRd d => Φ (D h) ^ s :=
  (hΦ.comp hD.measurable).pow_const s

/-- `E[Φ(D_{X'})^s] = E[Φ(D_X)^s]` (the rescaled fine field has the law of `X`). -/
theorem lintegral_fineShift_eq (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    (z : Rd d) {Φ : ContMetric d → ℝ≥0∞} (hΦ : Measurable Φ) (s : ℝ) :
    ∫⁻ ω, Φ (D (fineShift P W t z ω)) ^ s ∂P = ∫⁻ ω, Φ (D (fieldX P W ω)) ^ s ∂P := by
  have h1 := lintegral_map (measurable_comp_D_rpow hD hΦ s) (MinkowskiContent.Field.measurable_fineShift hW t z)
    (μ := P)
  have h2 := lintegral_map (measurable_comp_D_rpow hD hΦ s) (MinkowskiContent.Field.measurable_fieldX hW)
    (μ := P)
  rw [← h1, ← h2, MinkowskiContent.Field.map_fineShift hW ht z]

/-- Independence of a functional of `X_t` and a functional of `X' = X^{<r}(r · + z)`, as a product formula. -/
theorem lintegral_mul_coarse_fine (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    (z : Rd d) {ψ : C(Rd d, ℝ) → ℝ≥0∞} (hψ : Measurable ψ) {Φ : ContMetric d → ℝ≥0∞} (hΦ : Measurable Φ)
    (s : ℝ) :
    ∫⁻ ω, ψ (coarseC P W t ω) * Φ (D (fineShift P W t z ω)) ^ s ∂P =
      (∫⁻ ω, ψ (coarseC P W t ω) ∂P) * ∫⁻ ω, Φ (D (fieldX P W ω)) ^ s ∂P := by
  have hind := MinkowskiContent.Field.indepFun_fineShift_filt hW ht z
    (MinkowskiContent.Field.measurable_coarseC_filt hW (le_refl t))
  have hind' := (hind.comp (measurable_comp_D_rpow hD hΦ s) hψ).symm
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (f := fun ω => ψ (coarseC P W t ω)) (g := fun ω => Φ (D (fineShift P W t z ω)) ^ s)
    (hψ.comp (MinkowskiContent.Field.measurable_coarseC t)).aemeasurable
    ((measurable_comp_D_rpow hD hΦ s).comp (MinkowskiContent.Field.measurable_fineShift hW t z)).aemeasurable
    hind'
  rw [h, lintegral_fineShift_eq hD hW ht z hΦ s]

/-- **The scaling–tilt lemma (A4.8)**. -/
theorem scaling_tilt (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) (hW : IsWhiteNoise P W) {V : Set (Rd d)}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVne : V.Nonempty) {Φ : ContMetric d → ℝ≥0∞}
    (hΦ : ∃ Φ' : ContMetric d → ℝ≥0∞, Measurable Φ' ∧ ∀ D₀ : ContMetric d, D₀.IsLength → Φ D₀ = Φ' D₀)
    (hmono : ∀ D₁ D₂ : ContMetric d, D₁.IsLength → D₂.IsLength → ∀ b : ℝ,
      (∀ u ∈ V, ∀ v ∈ V, D₁.internal V u v ≤ ENNReal.ofReal (Real.exp b) * D₂.internal V u v) →
        Φ D₁ ≤ ENNReal.ofReal (Real.exp b) * Φ D₂)
    (hhom : ∀ D₀ : ContMetric d, D₀.IsLength → ∀ (c : ℝ) (hc : 0 < c),
      Φ (D₀.smul c hc) = ENNReal.ofReal c * Φ D₀)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z : Rd d,
      ∫⁻ ω, Φ ((D (fieldX P W ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z) ^ s ∂P ≤
        ENNReal.ofReal (C * Real.exp (-(t * chi ξ Q s))) * ∫⁻ ω, Φ (D (fieldX P W ω)) ^ s ∂P := by
  have hP := hW.isProbabilityMeasure
  obtain ⟨Φ', hΦ', hΦΦ'⟩ := hΦ
  have hX : ∫⁻ ω, Φ' (D (fieldX P W ω)) ^ s ∂P = ∫⁻ ω, Φ (D (fieldX P W ω)) ^ s ∂P :=
    lintegral_congr_ae ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono fun ω hω => by
      simp only [hΦΦ' _ hω])
  have hXn : ∫⁻ ω, Φ' (D (fieldX P W ω)) ^ (-s) ∂P = ∫⁻ ω, Φ (D (fieldX P W ω)) ^ (-s) ∂P :=
    lintegral_congr_ae ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono fun ω hω => by
      simp only [hΦΦ' _ hω])
  set K := closure V with hKdef
  have hK : IsCompact K := hVb.isCompact_closure
  have hKne : K.Nonempty := hVne.mono subset_closure
  obtain ⟨C, hC, h38⟩ := exists_lintegral_iSup_exp_le hW hVb.closure (s * ξ) 1 (by norm_num)
  refine ⟨C, hC, fun t ht z => ?_⟩
  set r := Real.exp (-t) with hr
  set c := Real.exp (-(ξ * Q * t)) with hc
  -- the pathwise bound
  have hpt : ∀ᵐ ω ∂P, Φ ((D (fieldX P W ω)).affine r (Real.exp_pos (-t)).ne' z) ^ s ≤
      ENNReal.ofReal (c ^ s) *
        (ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (coarseC P W t ω))) *
          Φ' (D (fineShift P W t z ω)) ^ s) := by
    filter_upwards [ae_internal_affine_fieldX_mem hD hξ hW hV hK subset_closure t z,
      MinkowskiContent.Field.ae_isLength_fieldX hD hW,
      hD.length P (fineShift P W t z) (MinkowskiContent.Field.isLGFPlusCont_fineShift hW t z)] with ω hω hL hL'
    have h1 := hmono _ ((D (fineShift P W t z ω)).smul c (Real.exp_pos _))
      (HigherDimLQGMetric.ContMetric.isLength_affine _ z hL)
      (HigherDimLQGMetric.ContMetric.isLength_smul _ hL') (ξ * winSup K z r (coarseC P W t ω))
      (fun u _ v _ => (hω u v).2)
    rw [hhom _ hL', hΦΦ' _ hL'] at h1
    calc Φ ((D (fieldX P W ω)).affine r (Real.exp_pos (-t)).ne' z) ^ s
        ≤ (ENNReal.ofReal (Real.exp (ξ * winSup K z r (coarseC P W t ω))) *
            (ENNReal.ofReal c * Φ' (D (fineShift P W t z ω)))) ^ s := ENNReal.rpow_le_rpow h1 hs.le
      _ = ENNReal.ofReal (c ^ s) * (ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (coarseC P W t ω))) *
            Φ' (D (fineShift P W t z ω)) ^ s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_rpow_of_nonneg _ _ hs.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hs.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hs.le, ← Real.exp_mul]
          rw [show ξ * winSup K z r (coarseC P W t ω) * s = s * ξ * winSup K z r (coarseC P W t ω) by ring]
          ring
  -- integrate: independence and the law of `X'`
  have hψ : Measurable fun f : C(Rd d, ℝ) => ENNReal.ofReal (Real.exp (s * ξ * winSup K z r f)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_winSup hK z r)))
  have hint := lintegral_mul_coarse_fine hD hW ht z hψ hΦ' s
  -- the coarse factor, by (3.8)
  have hcoarse : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (coarseC P W t ω))) ∂P ≤
      ENNReal.ofReal (C * Real.exp ((s * ξ) ^ 2 * t / 2)) := by
    refine le_trans (lintegral_mono fun ω => ?_) (h38 t ht z)
    obtain ⟨v, hv, hveq⟩ := exists_eq_winSup hK hKne z r (coarseC P W t ω)
    rw [← hveq]
    refine le_iSup₂_of_le (f := fun v (_ : v ∈ K) => ENNReal.ofReal (Real.exp (s * ξ * (1 * bandField P W t
      (z + Real.exp (-t) • v) ω)))) v hv (le_of_eq ?_)
    rw [one_mul]
    rfl
  calc ∫⁻ ω, Φ ((D (fieldX P W ω)).affine r (Real.exp_pos (-t)).ne' z) ^ s ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (c ^ s) * (ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (coarseC P W t ω))) *
          Φ' (D (fineShift P W t z ω)) ^ s) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (c ^ s) * ((∫⁻ ω, ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (coarseC P W t ω))) ∂P) *
          ∫⁻ ω, Φ (D (fieldX P W ω)) ^ s ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint, hX]
    _ ≤ ENNReal.ofReal (c ^ s) * (ENNReal.ofReal (C * Real.exp ((s * ξ) ^ 2 * t / 2)) *
          ∫⁻ ω, Φ (D (fieldX P W ω)) ^ s ∂P) := by gcongr
    _ = ENNReal.ofReal (C * Real.exp (-(t * chi ξ Q s))) * ∫⁻ ω, Φ (D (fieldX P W ω)) ^ s ∂P := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _)]
        congr 2
        rw [← Real.exp_mul, mul_left_comm, ← Real.exp_add, chi]
        congr 2
        ring

/-- **The scaling–tilt lemma, negative moments (A4.8)**. -/
theorem scaling_tilt_neg (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) (hW : IsWhiteNoise P W)
    {V : Set (Rd d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVne : V.Nonempty)
    {Φ : ContMetric d → ℝ≥0∞}
    (hΦ : ∃ Φ' : ContMetric d → ℝ≥0∞, Measurable Φ' ∧ ∀ D₀ : ContMetric d, D₀.IsLength → Φ D₀ = Φ' D₀)
    (hmono : ∀ D₁ D₂ : ContMetric d, D₁.IsLength → D₂.IsLength → ∀ a : ℝ,
      (∀ u ∈ V, ∀ v ∈ V, ENNReal.ofReal (Real.exp a) * D₂.internal V u v ≤ D₁.internal V u v) →
        ENNReal.ofReal (Real.exp a) * Φ D₂ ≤ Φ D₁)
    (hhom : ∀ D₀ : ContMetric d, D₀.IsLength → ∀ (c : ℝ) (hc : 0 < c),
      Φ (D₀.smul c hc) = ENNReal.ofReal c * Φ D₀)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z : Rd d,
      ∫⁻ ω, Φ ((D (fieldX P W ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z) ^ (-s) ∂P ≤
        ENNReal.ofReal (C * Real.exp (t * (ξ * Q * s + ξ ^ 2 * s ^ 2 / 2))) *
          ∫⁻ ω, Φ (D (fieldX P W ω)) ^ (-s) ∂P := by
  have hP := hW.isProbabilityMeasure
  obtain ⟨Φ', hΦ', hΦΦ'⟩ := hΦ
  have hX : ∫⁻ ω, Φ' (D (fieldX P W ω)) ^ s ∂P = ∫⁻ ω, Φ (D (fieldX P W ω)) ^ s ∂P :=
    lintegral_congr_ae ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono fun ω hω => by
      simp only [hΦΦ' _ hω])
  have hXn : ∫⁻ ω, Φ' (D (fieldX P W ω)) ^ (-s) ∂P = ∫⁻ ω, Φ (D (fieldX P W ω)) ^ (-s) ∂P :=
    lintegral_congr_ae ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono fun ω hω => by
      simp only [hΦΦ' _ hω])
  set K := closure V with hKdef
  have hK : IsCompact K := hVb.isCompact_closure
  have hKne : K.Nonempty := hVne.mono subset_closure
  obtain ⟨C, hC, h38⟩ := exists_lintegral_iSup_exp_le hW hVb.closure (s * ξ) (-1) (by norm_num)
  refine ⟨C, hC, fun t ht z => ?_⟩
  set r := Real.exp (-t) with hr
  set c := Real.exp (-(ξ * Q * t)) with hc
  have hpt : ∀ᵐ ω ∂P, Φ ((D (fieldX P W ω)).affine r (Real.exp_pos (-t)).ne' z) ^ (-s) ≤
      ENNReal.ofReal (c⁻¹ ^ s) *
        (ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (-coarseC P W t ω))) *
          Φ' (D (fineShift P W t z ω)) ^ (-s)) := by
    filter_upwards [ae_internal_affine_fieldX_mem hD hξ hW hV hK subset_closure t z,
      MinkowskiContent.Field.ae_isLength_fieldX hD hW,
      hD.length P (fineShift P W t z) (MinkowskiContent.Field.isLGFPlusCont_fineShift hW t z)] with ω hω hL hL'
    set m := winInf K z r (coarseC P W t ω) with hm
    have h1 := hmono _ ((D (fineShift P W t z ω)).smul c (Real.exp_pos _))
      (HigherDimLQGMetric.ContMetric.isLength_affine _ z hL)
      (HigherDimLQGMetric.ContMetric.isLength_smul _ hL') (ξ * m)
      (fun u _ v _ => (hω u v).1)
    rw [hhom _ hL', hΦΦ' _ hL', ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
    -- invert and raise to the power `s`
    have hpos : 0 < Real.exp (ξ * m) * c := by positivity
    have h2 : (Φ ((D (fieldX P W ω)).affine r (Real.exp_pos (-t)).ne' z))⁻¹ ≤
        (ENNReal.ofReal (Real.exp (ξ * m) * c))⁻¹ * (Φ' (D (fineShift P W t z ω)))⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hpos).ne') (Or.inl ENNReal.ofReal_ne_top)]
      exact ENNReal.inv_le_inv.2 h1
    have hx : (Real.exp (ξ * m) * c)⁻¹ ^ s =
        c⁻¹ ^ s * Real.exp (s * ξ * winSup K z r (-coarseC P W t ω)) := by
      have e1 : (Real.exp (ξ * m))⁻¹ = Real.exp (ξ * winSup K z r (-coarseC P W t ω)) := by
        rw [← Real.exp_neg, hm, winInf]
        congr 1
        ring
      rw [mul_inv, e1, mul_comm, Real.mul_rpow (inv_pos.2 (Real.exp_pos _)).le (Real.exp_pos _).le,
        ← Real.exp_mul]
      congr 2
      ring
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    calc (Φ ((D (fieldX P W ω)).affine r (Real.exp_pos (-t)).ne' z))⁻¹ ^ s
        ≤ ((ENNReal.ofReal (Real.exp (ξ * m) * c))⁻¹ * (Φ' (D (fineShift P W t z ω)))⁻¹) ^ s :=
          ENNReal.rpow_le_rpow h2 hs.le
      _ = ENNReal.ofReal (c⁻¹ ^ s) * (ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (-coarseC P W t ω))) *
            (Φ' (D (fineShift P W t z ω)))⁻¹ ^ s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.ofReal_inv_of_pos hpos,
            ENNReal.ofReal_rpow_of_nonneg (inv_pos.2 hpos).le hs.le, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_pos.2 (Real.exp_pos _)).le _), hx]
  have hψ : Measurable fun f : C(Rd d, ℝ) => ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (-f))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_winSup hK z r).comp continuous_neg.measurable)))
  have hint := lintegral_mul_coarse_fine hD hW ht z hψ hΦ' (-s)
  have hcoarse : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (-coarseC P W t ω))) ∂P ≤
      ENNReal.ofReal (C * Real.exp ((s * ξ) ^ 2 * t / 2)) := by
    refine le_trans (lintegral_mono fun ω => ?_) (h38 t ht z)
    obtain ⟨v, hv, hveq⟩ := exists_eq_winSup hK hKne z r (-coarseC P W t ω)
    rw [← hveq]
    refine le_iSup₂_of_le (f := fun v (_ : v ∈ K) => ENNReal.ofReal (Real.exp (s * ξ * (-1 * bandField P W t
      (z + Real.exp (-t) • v) ω)))) v hv (le_of_eq ?_)
    rw [neg_one_mul]
    rfl
  calc ∫⁻ ω, Φ ((D (fieldX P W ω)).affine r (Real.exp_pos (-t)).ne' z) ^ (-s) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (c⁻¹ ^ s) * (ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (-coarseC P W t ω))) *
          Φ' (D (fineShift P W t z ω)) ^ (-s)) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (c⁻¹ ^ s) * ((∫⁻ ω, ENNReal.ofReal (Real.exp (s * ξ * winSup K z r (-coarseC P W t ω))) ∂P) *
          ∫⁻ ω, Φ (D (fieldX P W ω)) ^ (-s) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint, hXn]
    _ ≤ ENNReal.ofReal (c⁻¹ ^ s) * (ENNReal.ofReal (C * Real.exp ((s * ξ) ^ 2 * t / 2)) *
          ∫⁻ ω, Φ (D (fieldX P W ω)) ^ (-s) ∂P) := by gcongr
    _ = ENNReal.ofReal (C * Real.exp (t * (ξ * Q * s + ξ ^ 2 * s ^ 2 / 2))) *
          ∫⁻ ω, Φ (D (fieldX P W ω)) ^ (-s) ∂P := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_pos.2 (Real.exp_pos _)).le _)]
        congr 2
        rw [← Real.exp_neg, ← Real.exp_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        ring

end ScalingTilt

end MinkowskiContent.Coarse
