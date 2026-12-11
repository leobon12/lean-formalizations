import PositiveQMetric.S15.CoreExcessProps
import PositiveQMetric.S15.Density

/-!
# Field-local versions of the intrinsic cores and SV-15.15 without a
# locality hypothesis (XR-F03 closed)

Lemma 13.14, paper text lines 3429–3463; audit XR-1, XR-F03.

* `exists_local_core_version`: if the normalized local metric
  `e^{−ξ h_r(z)} D_U` (on the working set `K`) has a code in a Polish space with
  lower semicontinuous evaluation that is measurable for a local σ-field `𝒢`
  (for the canonical metric: the field restricted to the annular region modulo
  constants, `restrictionSigma h J`, by the §12 local intrinsic reconstruction
  and the sphere recentering of HigherDimLQGMetric, see `CoreAdapters`), then the
  normalized intrinsic core `localCoreExcess (D_U) K … (c_r e^{ξ h_r(z)})` has a
  `𝒢`-measurable version. The proof is the A.8 completion argument
  (`nullMeasurable_localCoreExcess`), homogeneity and locality.
* `capped_envelope_chain_density_intrinsic`: SV-15.15's chain density estimate
  for the envelope built from these intrinsic cores. The former hypothesis
  that the cores are local (`hYlocal`, the old `CanonicalCoreLocalityInput`) is
  now *derived*; their moments are dominated by the retained all-moment cores.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- Changing the unit by a positive factor. -/
theorem localCoreExcess_unit_mul (ρ : Space d → Space d → ℝ≥0∞)
    (K hole outer : Set (Space d)) (ε : ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    localCoreExcess ρ K hole outer ε (c * t) =
      ENNReal.ofReal t⁻¹ * localCoreExcess ρ K hole outer ε c := by
  unfold localCoreExcess
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  unfold coreExcessValue
  rw [ENNReal.ofReal_mul hc.le, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos ht]
  ring

/-- **XR-F03, local version of the normalized intrinsic core.** -/
theorem exists_local_core_version {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (localSigma : ℕ → MeasurableSpace Ω) (k : ℕ)
    (h𝒢 : localSigma k ≤ ‹MeasurableSpace Ω›)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun p : S × (Space d × Space d) => ev p.1 p.2.1 p.2.2))
    (D : Ω → ExtMetric (Space d)) (avg : Ω → ℝ) (ξ : ℝ)
    {K U hole outer : Set (Space d)} (hK : IsCompact K) (hhole : IsClosed hole)
    (houter : IsOpen outer) (ε c : ℝ) (hc : 0 < c)
    (F : Ω → S) (hF : Measurable[localSigma k] F)
    (hloc : ∀ᵐ ω ∂μ, ∀ x ∈ K, ∀ y ∈ K,
      ev (F ω) x y = ENNReal.ofReal (Real.exp (-ξ * avg ω)) * localRho (D ω) U x y) :
    ∃ Y : Ω → ℝ≥0∞, Measurable[localSigma k] Y ∧ ∀ᵐ ω ∂μ,
      Y ω = localCoreExcess (localRho (D ω) U) K hole outer ε (c * Real.exp (ξ * avg ω)) := by
  let Φ : S → ℝ≥0∞ := fun m => localCoreExcess (ev m) K hole outer ε c
  have hFm : Measurable F := hF.mono h𝒢 le_rfl
  have hΦ : NullMeasurable Φ (μ.map F) :=
    nullMeasurable_localCoreExcess ev hev hK hhole houter ε c (μ.map F)
  set Φ' := hΦ.aemeasurable.mk Φ
  have hΦ'm : Measurable Φ' := hΦ.aemeasurable.measurable_mk
  have hΦeq : Φ =ᵐ[μ.map F] Φ' := hΦ.aemeasurable.ae_eq_mk
  refine ⟨Φ' ∘ F, hΦ'm.comp hF, ?_⟩
  filter_upwards [ae_of_ae_map hFm.aemeasurable hΦeq, hloc] with ω hω hl
  change Φ' (F ω) = _
  rw [← hω]
  change localCoreExcess (ev (F ω)) K hole outer ε c = _
  have hexp : 0 < Real.exp (ξ * avg ω) := Real.exp_pos _
  rw [localCoreExcess_congr (ρ' := fun x y =>
      ENNReal.ofReal (Real.exp (-ξ * avg ω)) * localRho (D ω) U x y) hl,
    localCoreExcess_const_mul _ (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top,
    localCoreExcess_unit_mul _ _ _ _ _ hc hexp, ← Real.exp_neg, neg_mul]


/-- **SV-15.15 with intrinsic local cores (XR-F03 closed).** The capped
envelope built from the field-local versions of the normalized intrinsic cores
has the exponential density estimate of `capped_envelope_chain_density`. Core
locality is derived (`exists_local_core_version`); core moments come from the
retained all-moment cores through domination. -/
theorem capped_envelope_chain_density_intrinsic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space d × Space d) => ev q.1 q.2.1 q.2.2))
    (D : Ω → ExtMetric (Space d)) (ξ ε : ℝ) (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (hc : ∀ k, 0 < c k) (K U hole outer : ℕ → Set (Space d))
    (hK : ∀ k, IsCompact (K k)) (hhole : ∀ k, IsClosed (hole k)) (houter : ∀ k, IsOpen (outer k))
    (F : ℕ → Ω → S) (hF : ∀ k, Measurable[localSigma k] (F k))
    (hloc : ∀ k, ∀ᵐ ω ∂μ, ∀ x ∈ K k, ∀ y ∈ K k,
      ev (F k ω) x y = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) * localRho (D ω) (U k) x y)
    (Yret : ℕ → Ω → ℝ≥0∞)
    (hdom : ∀ k, ∀ᵐ ω ∂μ, localCoreExcess (localRho (D ω) (U k)) (K k) (hole k) (outer k) ε
      (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω)
    (hret : ∀ u : ℝ, 1 ≤ u → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k, ∫⁻ ω, Yret k ω ^ u ∂μ ≤ M)
    (R : ℕ → Ω → ℝ) (hR : ∀ k, Measurable (R k)) (hR0 : ∀ k ω, 0 < R k ω)
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    (A₀ : Ω → ℝ) (hA₀ : Measurable A₀) (hA₀0 : ∀ ω, 0 ≤ A₀ ω) {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂μ ≤ Cinit) :
    ∃ Y A : ℕ → Ω → ℝ,
      (∀ k, Measurable[localSigma k] (Y (k + 1))) ∧
      (∀ k, ∀ᵐ ω ∂μ, ENNReal.ofReal (Y (k + 1) ω) =
        localCoreExcess (localRho (D ω) (U k)) (K k) (hole k) (outer k) ε
          (c k * Real.exp (ξ * avg k ω)) ∨ Yret k ω = ∞) ∧
      A 0 = A₀ ∧ (∀ ω k, A (k + 1) ω = Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω) ∧
      ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ,
        μ {ω | δ * n < (((Finset.range n).filter
          (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} ≤
          Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
            ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  choose Yh hYhm hYheq using fun k => exists_local_core_version μ localSigma k (hSigma k)
    ev hev D (avg k) ξ (hK k) (hhole k) (houter k) ε (c k) (hc k) (F k) (hF k) (hloc k)
  let Y : ℕ → Ω → ℝ := fun j ω => if j = 0 then 0 else (Yh (j - 1) ω).toReal
  have hYs : ∀ k, Y (k + 1) = fun ω => (Yh k ω).toReal := fun k => by
    funext ω; simp [Y]
  let A : ℕ → Ω → ℝ := fun k => Nat.rec A₀ (fun k Ak ω => Y (k + 1) ω +
    Real.exp (-a) * R (k + 1) ω * Ak ω) k
  have hA0 : A 0 = A₀ := rfl
  have hAs : ∀ ω k, A (k + 1) ω = Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω :=
    fun ω k => rfl
  have hYloc : ∀ k, Measurable[localSigma k] (Y (k + 1)) := fun k => by
    rw [hYs k]; exact (hYhm k).ennreal_toReal
  have hYm : ∀ k, Measurable (Y k) := by
    intro k
    rcases k with _ | k
    · change Measurable fun ω => if (0 : ℕ) = 0 then (0 : ℝ) else _
      simp
    · exact (hYloc k).mono (hSigma k) le_rfl
  have hY0 : ∀ k ω, 0 ≤ Y k ω := by
    intro k ω; simp only [Y]; split_ifs <;> simp
  have hAm : ∀ k, Measurable (A k) := by
    intro k
    induction k with
    | zero => exact hA₀
    | succ k ih =>
        change Measurable fun ω => Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω
        exact (hYm (k + 1)).add ((measurable_const.mul (hR (k + 1))).mul ih)
  have hAnn : ∀ k ω, 0 ≤ A k ω := by
    intro k ω
    induction k with
    | zero => exact hA₀0 ω
    | succ k ih =>
        rw [hAs]
        exact add_nonneg (hY0 _ _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (hR0 _ _).le) ih)
  have hcore : ∀ (u : ℝ), 1 ≤ u → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k,
      ∫⁻ ω, (ENNReal.ofReal |Y k ω|) ^ u ∂μ ≤ M := by
    intro u hu
    obtain ⟨M, hMfin, hM⟩ := hret u hu
    refine ⟨M, hMfin, fun k => ?_⟩
    rcases k with _ | k
    · have hz : (fun ω => (ENNReal.ofReal |Y 0 ω|) ^ u) = fun _ => 0 := by
        funext ω
        simp only [Y, if_pos rfl, abs_zero, ENNReal.ofReal_zero]
        exact ENNReal.zero_rpow_of_pos (by linarith)
      rw [hz, lintegral_zero]; exact bot_le
    · refine (lintegral_mono_ae ?_).trans (hM k)
      filter_upwards [hYheq k, hdom k] with ω heq hd
      rw [hYs k]
      simp only [abs_of_nonneg ENNReal.toReal_nonneg]
      refine ENNReal.rpow_le_rpow ?_ (by linarith)
      exact ENNReal.ofReal_toReal_le.trans (heq ▸ hd)
  obtain ⟨b, hb, hbound⟩ := capped_envelope_chain_density (δ := δ) (Cinit := Cinit)
    localSigma hSigma hℓ color hp ha
    hblock A Y R hAm hYm hR hAnn hY0 hR0 (fun ω k => (hAs ω k).le) hYloc hVlocal hcore
    hgauss hinit
  refine ⟨Y, A, hYloc, fun k => ?_, hA0, hAs, b, hb, hbound⟩
  filter_upwards [hYheq k, hdom k] with ω heq hd
  by_cases htop : Yret k ω = ∞
  · exact Or.inr htop
  · left
    rw [hYs k]
    simp only
    rw [ENNReal.ofReal_toReal (heq ▸ ne_top_of_le_ne_top htop hd), heq]

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.exists_local_core_version
#print axioms PositiveQMetric.S15.capped_envelope_chain_density_intrinsic
