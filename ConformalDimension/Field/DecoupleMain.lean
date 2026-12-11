import ConformalDimension.Field.DecoupleMoments

/-!
# Residual decoupling (blueprint B Propositions B5.3, B5.4, packet PB6)

Scales `t_i` (`i ∈ s`, a finite index set), cutoffs `b_i = r₀ e^{t_i}`, closed annuli `A_i = {ρ₁ e^{t_i} ≤ ‖x‖ ≤ ρ₂ e^{t_i}}`
with `0 < 2 r₀ ≤ ρ₁`; `G = residual P W`, `G^f_i = fineField P W b_i`, `G^c_i = coarseField P W b_i`.

* `lintegral_exp_sum_supAbs_coarseField_le_finset` (**B5.3**, pairwise `1`-separated scales):
  `E exp(β Σ_i sup_{B̄(0, ρ₂ e^{t_i})} |G^c_i|) ≤ C_β^{|s|}`.
* `residual_decoupling_rv` (**B5.4**, random-variable form): if a.s. `X_i ≤ e^{ξ sup_{A_i} |G^c_i|} Y_i` for all `i ∈ s`,
  each `Y_i` is a.s. equal to a functional of `G^f_i|_{A_i}` (a `fieldSigmaOn (G^f_i) A_i`-measurable variable), and the
  scales are pairwise `decSep ρ₁ ρ₂ r₀`-separated, then `E ∏ X_i ≤ C_r^{|s|} ∏ (E Y_i^r)^{1/r}` (`r > 1`).
* `residual_decoupling` (**B5.4**, the main form; almost-sure Weyl hypothesis, as the mark packet supplies it):
  functionals `F_i` of distributions, measurable for the pairings with tests supported in `A_i`, with
  a.s. `F_i(G) ≤ e^{ξ sup_{A_i} |G^c_i|} F_i(G^f_i)`: `E ∏ F_i(G) ≤ C_r^{|s|} ∏ (E F_i(G^f_i)^r)^{1/r}`.
* `residual_decoupling_of_weyl`: the same under the deterministic Weyl bound `F_i(g + φ) ≤ e^{ξ sup_{A_i}|φ|} F_i(g)`.

The separation `decSep ρ₁ ρ₂ r₀ = max 1 (log((ρ₂ + r₀)/(ρ₁ − r₀)))` makes the noise regions
`(0, b_i) × {(ρ₁ − r₀) e^{t_i} < ‖y‖ < (ρ₂ + r₀) e^{t_i}}` pairwise disjoint (`disjoint_noiseRegion`), so the fine fields
on the `A_i` are independent (`iIndep_wnsSigma`, common cutoff `Σ_i b_i`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## B5.3 for pairwise separated finite families of scales -/

/-- **Proposition B5.3 (coarse exponential moments)**: for scales `t_i` (`i ∈ s`) with `|t_i − t_j| ≥ 1` (`i ≠ j`),
`E exp(β Σ_{i∈s} sup_{B̄(0, ρ₂ e^{t_i})} |G^c_{r₀ e^{t_i}}|) ≤ C^{|s|}`, `C = coarseMomentConst d β (ρ₂/r₀)`. -/
theorem lintegral_exp_sum_supAbs_coarseField_le_finset (hW : IsWhiteNoise P W) {ι : Type*} (s : Finset ι)
    {t : ι → ℝ} (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |t i - t j|) {r₀ ρ₂ β : ℝ} (hr₀ : 0 < r₀)
    (hρ₂ : 0 < ρ₂) (hβ : 0 < β) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ i ∈ s,
        supAbs (closedBall (0 : Rd d) (ρ₂ * Real.exp (t i))) (coarseField P W (r₀ * Real.exp (t i)) ω))) ∂P ≤
      ENNReal.ofReal (coarseMomentConst d β (ρ₂ / r₀)) ^ s.card := by
  classical
  have hinj : Set.InjOn t s := fun i hi j hj hij => by
    by_contra h
    have := hsep i hi j hj h
    rw [hij, sub_self, abs_zero] at this
    linarith
  set T : Finset ℝ := s.image t with hT
  have hcard : T.card = s.card := Finset.card_image_of_injOn hinj
  set m : ℕ := T.card with hm
  set e : Fin m ↪o ℝ := T.orderEmbOfFin rfl with he
  set t' : ℕ → ℝ := fun k => if h : k < m then e ⟨k, h⟩ else 0 with ht'
  have ht'e : ∀ k (h : k < m), t' k = e ⟨k, h⟩ := fun k h => by simp only [ht', dite_eq_left h]
  have hinj' : Set.InjOn t' (Finset.range m) := fun k hk k' hk' hkk' => by
    have hk1 := Finset.mem_range.1 hk
    have hk2 := Finset.mem_range.1 hk'
    rw [ht'e k hk1, ht'e k' hk2] at hkk'
    exact congrArg Fin.val (e.injective hkk')
  have himage : (Finset.range m).image t' = T := by
    ext τ
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [ht'e k hk]
      exact Finset.orderEmbOfFin_mem T rfl _
    · intro hτ
      have hτ' : τ ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hτ
      obtain ⟨j, rfl⟩ := hτ'
      exact ⟨j.1, j.2, by rw [ht'e j.1 j.2]⟩
  have hmemT : ∀ k, k < m → t' k ∈ T := fun k hk => by rw [ht'e k hk]; exact Finset.orderEmbOfFin_mem T rfl _
  have hgap : ∀ k, k + 1 < m → t' k + 1 ≤ t' (k + 1) := by
    intro k hk
    have hlt : t' k < t' (k + 1) := by
      rw [ht'e k (by omega), ht'e (k + 1) hk]
      exact e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
    obtain ⟨i, hi, hti⟩ := Finset.mem_image.1 (hmemT k (by omega))
    obtain ⟨j, hj, htj⟩ := Finset.mem_image.1 (hmemT (k + 1) hk)
    have hij : i ≠ j := fun h => by rw [h, htj] at hti; linarith
    have h1 := hsep i hi j hj hij
    rw [hti, htj, abs_sub_comm, abs_of_pos (by linarith)] at h1
    linarith
  set g : ℝ → Ω → ℝ := fun τ ω =>
    supAbs (closedBall (0 : Rd d) (ρ₂ * Real.exp τ)) (coarseField P W (r₀ * Real.exp τ) ω) with hg
  have hsum : ∀ ω, ∑ i ∈ s, g (t i) ω = ∑ k ∈ Finset.range m, g (t' k) ω := fun ω => by
    rw [← Finset.sum_image (f := fun τ => g τ ω) hinj, ← Finset.sum_image (f := fun τ => g τ ω) hinj', himage]
  have h := lintegral_exp_sum_supAbs_coarseField_le (d := d) (P := P) hW hgap hr₀ hρ₂ hβ
  rw [← hcard]
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr fun ω => ?_
  show ENNReal.ofReal (Real.exp (β * ∑ i ∈ s, g (t i) ω)) = ENNReal.ofReal (Real.exp (β * ∑ k ∈ Finset.range m, g (t' k) ω))
  rw [hsum]

/-! ## Independence tools -/

/-- The noise σ-algebras increase with the cutoff. -/
theorem wnsSigma_mono_cutoff (W : WN d → Ω → ℝ) (P : Measure Ω) (S : Set (Rd d)) {b b' : ℝ} (hbb' : b ≤ b') :
    HigherDimLQGMetric.wnsSigma P W S b ≤ HigherDimLQGMetric.wnsSigma P W S b' := by
  have h0 : HigherDimLQGMetric.wnsSigma0 W S b ≤ HigherDimLQGMetric.wnsSigma0 W S b' := by
    rw [HigherDimLQGMetric.wnsSigma0, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun f => ?_
    rw [MeasurableSpace.comap_comp]
    refine Measurable.comap_le (HigherDimLQGMetric.measurable_wnsSigma0 W ?_)
    have hf : ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p ∉ Ioo 0 b ×ˢ S → (f.1 : ℝ × Rd d → ℝ) p = 0 := f.2
    show ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p ∉ Ioo 0 b' ×ˢ S → (f.1 : ℝ × Rd d → ℝ) p = 0
    filter_upwards [hf] with p hp hp'
    exact hp fun h => hp' (mk_mem_prod ⟨h.1.1, lt_of_lt_of_le h.1.2 hbb'⟩ h.2)
  intro A hA
  obtain ⟨hA1, B, hB, hAB⟩ := hA
  exact ⟨hA1, B, h0 B hB, hAB⟩

/-- Functions measurable for mutually independent σ-algebras are mutually independent. -/
theorem iIndepFun_of_iIndep {ι : Type*} {m : ι → MeasurableSpace Ω} (h : iIndep m P) {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i, Measurable[m i] (f i)) : iIndepFun f P := by
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le h fun i => (hf i).comap_le

/-! ## The separation of the noise regions -/

/-- **The separation `H₀`**: `max 1 (log((ρ₂ + r₀)/(ρ₁ − r₀)))`. -/
def decSep (ρ₁ ρ₂ r₀ : ℝ) : ℝ := max 1 (Real.log ((ρ₂ + r₀) / (ρ₁ - r₀)))

theorem one_le_decSep (ρ₁ ρ₂ r₀ : ℝ) : 1 ≤ decSep ρ₁ ρ₂ r₀ := le_max_left _ _

/-- The noise region of the annulus `A_i` at its cutoff. -/
theorem noiseRegion_scale (ρ₁ ρ₂ r₀ τ : ℝ) :
    noiseRegion (d := d) (ρ₁ * Real.exp τ) (ρ₂ * Real.exp τ) (r₀ * Real.exp τ) =
      openAnnulus ((ρ₁ - r₀) * Real.exp τ) ((ρ₂ + r₀) * Real.exp τ) := by
  rw [noiseRegion, sub_mul, add_mul]

/-- **Separated scales have disjoint noise regions.** -/
theorem disjoint_noiseRegion {ρ₁ ρ₂ r₀ : ℝ} (hr₀ : 0 < r₀) (hρ₁ : 2 * r₀ ≤ ρ₁) (hρ₂ : 0 < ρ₂) {τ τ' : ℝ}
    (hττ' : τ + decSep ρ₁ ρ₂ r₀ ≤ τ') :
    Disjoint (noiseRegion (d := d) (ρ₁ * Real.exp τ) (ρ₂ * Real.exp τ) (r₀ * Real.exp τ))
      (noiseRegion (ρ₁ * Real.exp τ') (ρ₂ * Real.exp τ') (r₀ * Real.exp τ')) := by
  rw [noiseRegion_scale, noiseRegion_scale, Set.disjoint_left]
  rintro y ⟨-, hy1⟩ ⟨hy2, -⟩
  have ha : 0 < ρ₁ - r₀ := by linarith
  have hx : 0 < (ρ₂ + r₀) / (ρ₁ - r₀) := div_pos (by linarith) ha
  have h1 : (ρ₂ + r₀) / (ρ₁ - r₀) ≤ Real.exp (decSep ρ₁ ρ₂ r₀) := by
    calc (ρ₂ + r₀) / (ρ₁ - r₀) = Real.exp (Real.log ((ρ₂ + r₀) / (ρ₁ - r₀))) := (Real.exp_log hx).symm
      _ ≤ Real.exp (decSep ρ₁ ρ₂ r₀) := Real.exp_le_exp.2 (le_max_right _ _)
  have h2 : (ρ₂ + r₀) * Real.exp τ ≤ (ρ₁ - r₀) * Real.exp τ' := by
    calc (ρ₂ + r₀) * Real.exp τ = (ρ₁ - r₀) * ((ρ₂ + r₀) / (ρ₁ - r₀)) * Real.exp τ := by field_simp
      _ ≤ (ρ₁ - r₀) * Real.exp (decSep ρ₁ ρ₂ r₀) * Real.exp τ := by gcongr
      _ = (ρ₁ - r₀) * Real.exp (τ + decSep ρ₁ ρ₂ r₀) := by rw [Real.exp_add]; ring
      _ ≤ (ρ₁ - r₀) * Real.exp τ' := by gcongr
  linarith

/-! ## Proposition B5.4 -/

/-- **The constant of B5.4**: `C_{ξ r'}^{1/r'}` with `r' = r/(r − 1)` and `C_β = coarseMomentConst d β (ρ₂/r₀)`. -/
def decConst (d : ℕ) (ξ r ρ₂ r₀ : ℝ) : ℝ :=
  coarseMomentConst d (ξ * (r / (r - 1))) (ρ₂ / r₀) ^ ((r - 1) / r)

theorem decConst_pos (d : ℕ) (ξ r ρ₂ r₀ : ℝ) : 0 < decConst d ξ r ρ₂ r₀ :=
  Real.rpow_pos_of_pos (coarseMomentConst_pos _ _) _

/-- **Proposition B5.4 (residual decoupling), random-variable form.** Scales `t_i` (`i ∈ s`) pairwise
`decSep ρ₁ ρ₂ r₀`-separated, `0 < 2 r₀ ≤ ρ₁`, `ξ > 0`, `r > 1`. If almost surely
`X_i ≤ e^{ξ sup_{A_i} |G^c_i|} Y_i` for every `i ∈ s`, and every `Y_i` is almost surely equal to a variable measurable for
the pairings of `G^f_i` with tests supported in `A_i`, then `E ∏ X_i ≤ C^{|s|} ∏ (E Y_i^r)^{1/r}`,
`C = decConst d ξ r ρ₂ r₀`. -/
theorem residual_decoupling_rv [NeZero d] (hW : IsWhiteNoise P W) {ρ₁ ρ₂ r₀ ξ r : ℝ} (hr₀ : 0 < r₀)
    (hρ₁ : 2 * r₀ ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hξ : 0 < ξ) (hr : 1 < r) {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → decSep ρ₁ ρ₂ r₀ ≤ |t i - t j|) (X Y : ι → Ω → ℝ≥0∞)
    (hY : ∀ i ∈ s, ∃ Y' : Ω → ℝ≥0∞,
      Measurable[HigherDimLQGMetric.fieldSigmaOn (fineField P W (r₀ * Real.exp (t i)))
        (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)))] Y' ∧ Y i =ᵐ[P] Y')
    (hXY : ∀ᵐ ω ∂P, ∀ i ∈ s, X i ω ≤ ENNReal.ofReal (Real.exp (ξ *
      supAbs (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i))) (coarseField P W (r₀ * Real.exp (t i)) ω))) *
        Y i ω) :
    ∫⁻ ω, ∏ i ∈ s, X i ω ∂P ≤
      ENNReal.ofReal (decConst d ξ r ρ₂ r₀) ^ s.card * ∏ i ∈ s, (∫⁻ ω, Y i ω ^ r ∂P) ^ (1 / r) := by
  classical
  have := hW.isProbabilityMeasure
  choose! Y' hY'm hY'e using hY
  set b : ι → ℝ := fun i => r₀ * Real.exp (t i) with hb
  have hb0 : ∀ i, 0 < b i := fun i => by positivity
  set A : ι → Set (Rd d) := fun i => closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)) with hA
  set K : ι → Set (Rd d) := fun i => closedBall (0 : Rd d) (ρ₂ * Real.exp (t i)) with hK
  set N : ι → Set (Rd d) := fun i => noiseRegion (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)) (b i) with hN
  set c : ι → Ω → ℝ := fun i ω => supAbs (K i) (coarseField P W (b i) ω) with hc
  have hcm : ∀ i, Measurable (c i) := fun i =>
    (measurable_supAbs (isCompact_closedBall _ _)).comp (measurable_coarseField hW (hb0 i))
  -- the measurable fine variables
  have hfine : ∀ i ∈ s, Measurable[HigherDimLQGMetric.wnsSigma P W (N i) (b i)] (Y' i) := fun i hi =>
    (hY'm i hi).mono (fieldSigmaOn_fineField_le hW (hb0 i) (by
      show 2 * (r₀ * Real.exp (t i)) ≤ ρ₁ * Real.exp (t i)
      nlinarith [Real.exp_pos (t i)])) le_rfl
  have hY'meas : ∀ i ∈ s, Measurable (Y' i) := fun i hi =>
    (hfine i hi).mono (HigherDimLQGMetric.wnsComplete_le _ _) le_rfl
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * ∑ i ∈ s, c i ω)) with hf
  set g : Ω → ℝ≥0∞ := fun ω => ∏ i ∈ s, Y' i ω with hg
  have hfm : Measurable f :=
    ((Finset.measurable_sum _ fun i _ => hcm i).const_mul ξ).exp.ennreal_ofReal
  have hgm : Measurable g := Finset.measurable_prod _ fun i hi => hY'meas i hi
  -- Step 1: the a.s. bound
  have hstep1 : ∫⁻ ω, ∏ i ∈ s, X i ω ∂P ≤ ∫⁻ ω, (f * g) ω ∂P := by
    refine lintegral_mono_ae ?_
    have hYe : ∀ᵐ ω ∂P, ∀ i ∈ s, Y i ω = Y' i ω := (Filter.eventually_all_finset _).2 fun i hi => hY'e i hi
    filter_upwards [hXY, hYe] with ω h1 h2
    calc ∏ i ∈ s, X i ω ≤ ∏ i ∈ s, (ENNReal.ofReal (Real.exp (ξ * c i ω)) * Y' i ω) := by
          refine Finset.prod_le_prod fun i hi => (h1 i hi).trans ?_
          rw [h2 i hi]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
          exact mul_le_mul_of_nonneg_left (supAbs_mono (isCompact_closedBall _ _)
            (closedAnnulus_subset_closedBall _ _) _) hξ.le
      _ = (f * g) ω := by
          show _ = ENNReal.ofReal (Real.exp (ξ * ∑ i ∈ s, c i ω)) * ∏ i ∈ s, Y' i ω
          rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  -- Step 2: Hölder with `r' = r/(r−1)` and `r`
  have hpq : (r / (r - 1)).HolderConjugate r := (Real.HolderConjugate.conjExponent hr).symm
  have hstep2 := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hfm.aemeasurable hgm.aemeasurable
  have hp0 : 0 < r / (r - 1) := div_pos (by linarith) (by linarith)
  -- Step 3: the coarse factor (B5.3)
  have hstep3 : (∫⁻ ω, f ω ^ (r / (r - 1)) ∂P) ^ (1 / (r / (r - 1))) ≤
      ENNReal.ofReal (decConst d ξ r ρ₂ r₀) ^ s.card := by
    have e1 : ∀ ω, f ω ^ (r / (r - 1)) =
        ENNReal.ofReal (Real.exp (ξ * (r / (r - 1)) * ∑ i ∈ s, c i ω)) := fun ω => by
      rw [hf, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp0.le, ← Real.exp_mul]
      ring_nf
    simp_rw [e1]
    have hsep1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |t i - t j| := fun i hi j hj hij =>
      (one_le_decSep ρ₁ ρ₂ r₀).trans (hsep i hi j hj hij)
    have h3 := lintegral_exp_sum_supAbs_coarseField_le_finset (d := d) (P := P) hW s hsep1 hr₀ hρ₂
      (mul_pos hξ hp0)
    refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans (le_of_eq ?_)
    rw [decConst, ← ENNReal.ofReal_rpow_of_nonneg (coarseMomentConst_pos _ _).le (by
        rw [one_div_div] at *; exact div_nonneg (by linarith) (by linarith)),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_div]
    congr 1
    ring
  -- Step 4: the fine factor (independence)
  have hstep4 : (∫⁻ ω, g ω ^ r ∂P) ^ (1 / r) = ∏ i ∈ s, (∫⁻ ω, Y i ω ^ r ∂P) ^ (1 / r) := by
    have hr0 : 0 ≤ r := by linarith
    have e1 : ∀ ω, g ω ^ r = ∏ i ∈ s, Y' i ω ^ r := fun ω => by
      rw [hg, ENNReal.prod_rpow_of_nonneg hr0]
    simp_rw [e1]
    -- independence over the index type `s`
    set B : ℝ := ∑ i ∈ s, b i with hB
    have hbB : ∀ i ∈ s, b i ≤ B := fun i hi =>
      Finset.single_le_sum (f := b) (fun j _ => (hb0 j).le) hi
    have hdisj : Pairwise fun (j j' : s) => Disjoint (N j) (N j') := by
      intro j j' hjj'
      have hne : (j : ι) ≠ j' := fun h => hjj' (Subtype.ext h)
      have h1 := hsep j j.2 j' j'.2 hne
      rcases le_or_gt (t j) (t j') with h | h
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1
        exact disjoint_noiseRegion hr₀ hρ₁ hρ₂ (by linarith)
      · rw [abs_of_pos (by linarith)] at h1
        exact (disjoint_noiseRegion hr₀ hρ₁ hρ₂ (by linarith)).symm
    have hI := HigherDimLQGMetric.iIndep_wnsSigma hW hdisj B
    have hIF : iIndepFun (fun (j : s) ω => Y' j ω ^ r) P :=
      iIndepFun_of_iIndep hI fun j => ((hfine j j.2).mono
        (wnsSigma_mono_cutoff W P (N j) (hbB j j.2)) le_rfl).pow_const r
    have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun (j : s) ω => Y' j ω ^ r) hIF
      fun j => (hY'meas j j.2).pow_const r
    have e2 : ∫⁻ ω, ∏ i ∈ s, Y' i ω ^ r ∂P = ∏ i ∈ s, ∫⁻ ω, Y i ω ^ r ∂P := by
      rw [← Finset.prod_coe_sort s (fun i => ∫⁻ ω, Y i ω ^ r ∂P)]
      have e3 : ∀ ω, ∏ i ∈ s, Y' i ω ^ r = ∏ j : s, Y' j ω ^ r := fun ω =>
        (Finset.prod_coe_sort s (fun i => Y' i ω ^ r)).symm
      simp_rw [e3]
      rw [hprod]
      refine Finset.prod_congr rfl fun j _ => lintegral_congr_ae ?_
      filter_upwards [hY'e j j.2] with ω hω
      rw [hω]
    rw [e2, ← ENNReal.prod_rpow_of_nonneg (by positivity)]
  calc ∫⁻ ω, ∏ i ∈ s, X i ω ∂P ≤ ∫⁻ ω, (f * g) ω ∂P := hstep1
    _ ≤ (∫⁻ ω, f ω ^ (r / (r - 1)) ∂P) ^ (1 / (r / (r - 1))) * (∫⁻ ω, g ω ^ r ∂P) ^ (1 / r) := hstep2
    _ ≤ ENNReal.ofReal (decConst d ξ r ρ₂ r₀) ^ s.card * ∏ i ∈ s, (∫⁻ ω, Y i ω ^ r ∂P) ^ (1 / r) := by
        rw [hstep4]
        exact mul_le_mul_left hstep3 _

omit [MeasurableSpace Ω] in
/-- `fieldSigmaOn` of a composition: functionals of `g|_V` composed with a random distribution are measurable for
the pairings of the random distribution with tests supported in `V`. -/
theorem measurable_comp_fieldSigmaOn {V : Set (Rd d)} {F : DistRd d → ℝ≥0∞}
    (hF : Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g) V] F) (h : Ω → DistRd d) :
    Measurable[HigherDimLQGMetric.fieldSigmaOn h V] fun ω => F (h ω) := by
  have hh : Measurable[HigherDimLQGMetric.fieldSigmaOn h V,
      HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g) V] h := by
    refine Measurable.of_comap_le (le_of_eq ?_)
    rw [HigherDimLQGMetric.fieldSigmaOn, HigherDimLQGMetric.fieldSigmaOn, MeasurableSpace.comap_comp]
    rfl
  exact hF.comp hh

/-- **Proposition B5.4 (residual decoupling)**, the main form, with the **almost-sure** Weyl-type hypothesis: for
functionals `F_i ≥ 0` of distributions, measurable for the pairings with tests supported in the closed annulus `A_i`,
such that almost surely `F_i(G) ≤ e^{ξ sup_{A_i} |G^c_i|} F_i(G^f_i)` for all `i ∈ s`, and pairwise
`decSep ρ₁ ρ₂ r₀`-separated scales: `E ∏ F_i(G) ≤ C^{|s|} ∏ (E F_i(G^f_i)^r)^{1/r}`, `C = decConst d ξ r ρ₂ r₀`. -/
theorem residual_decoupling [NeZero d] (hW : IsWhiteNoise P W) {ρ₁ ρ₂ r₀ ξ r : ℝ} (hr₀ : 0 < r₀)
    (hρ₁ : 2 * r₀ ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hξ : 0 < ξ) (hr : 1 < r) {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → decSep ρ₁ ρ₂ r₀ ≤ |t i - t j|) (F : ι → DistRd d → ℝ≥0∞)
    (hFm : ∀ i ∈ s, Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g)
      (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)))] (F i))
    (hFae : ∀ᵐ ω ∂P, ∀ i ∈ s, F i (residual P W ω) ≤ ENNReal.ofReal (Real.exp (ξ *
      supAbs (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i))) (coarseField P W (r₀ * Real.exp (t i)) ω))) *
        F i (fineField P W (r₀ * Real.exp (t i)) ω)) :
    ∫⁻ ω, ∏ i ∈ s, F i (residual P W ω) ∂P ≤
      ENNReal.ofReal (decConst d ξ r ρ₂ r₀) ^ s.card *
        ∏ i ∈ s, (∫⁻ ω, F i (fineField P W (r₀ * Real.exp (t i)) ω) ^ r ∂P) ^ (1 / r) :=
  residual_decoupling_rv hW hr₀ hρ₁ hρ₂ hξ hr s hsep (fun i ω => F i (residual P W ω))
    (fun i ω => F i (fineField P W (r₀ * Real.exp (t i)) ω))
    (fun i hi => ⟨_, measurable_comp_fieldSigmaOn (hFm i hi) _, EventuallyEq.rfl⟩) hFae

/-- **Proposition B5.4 under the deterministic Weyl bound** `F_i(g + φ) ≤ e^{ξ c} F_i(g)` whenever `|φ| ≤ c` on `A_i`
(the a.s. hypothesis of `residual_decoupling` then holds for every `ω`, by `G = G^f + G^c`). -/
theorem residual_decoupling_of_weyl [NeZero d] (hW : IsWhiteNoise P W) {ρ₁ ρ₂ r₀ ξ r : ℝ} (hr₀ : 0 < r₀)
    (hρ₁ : 2 * r₀ ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hξ : 0 < ξ) (hr : 1 < r) {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → decSep ρ₁ ρ₂ r₀ ≤ |t i - t j|) (F : ι → DistRd d → ℝ≥0∞)
    (hFm : ∀ i ∈ s, Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g)
      (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)))] (F i))
    (hFw : ∀ i ∈ s, ∀ (g : DistRd d) (φ : C(Rd d, ℝ)) (c : ℝ),
      (∀ x ∈ closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)), |φ x| ≤ c) →
        F i (g + ofCont φ) ≤ ENNReal.ofReal (Real.exp (ξ * c)) * F i g) :
    ∫⁻ ω, ∏ i ∈ s, F i (residual P W ω) ∂P ≤
      ENNReal.ofReal (decConst d ξ r ρ₂ r₀) ^ s.card *
        ∏ i ∈ s, (∫⁻ ω, F i (fineField P W (r₀ * Real.exp (t i)) ω) ^ r ∂P) ^ (1 / r) := by
  refine residual_decoupling hW hr₀ hρ₁ hρ₂ hξ hr s hsep F hFm (Eventually.of_forall fun ω i hi => ?_)
  rw [residual_eq_fineField_add (r₀ * Real.exp (t i)) ω]
  exact hFw i hi _ _ _ fun x hx => abs_le_supAbs (isCompact_closedAnnulus _ _) _ hx

end ConformalDimension.Field
