import LBMHigherDim.ConeGMC.VersionMap
import LBMHigherDim.ConeLBM.Version

/-!
# A Borel version of a GMC on `ℝ^d ∖ {0}` of any coupled field (blueprint L5, Lemma L5.19 (a), Lemma L5.20a)

**`exists_version_of_isGMCOf`**: if `M` is the `α`-GMC (Definition L0.5, `IsGMCOf`) on `ℝ^d ∖ {0}` of a field `G` on some
probability space, `M` a.s. finite on the compacts of `ℝ^d ∖ {0}` and without atom at `0`, then there is a BOREL map
`m : DistRd d → Measure (Rd d)` (without atom at `0`, finite on the compacts of `ℝ^d ∖ {0}` for every `g`) which is the
`α`-GMC on `ℝ^d ∖ {0}` of the canonical field under the law `P.map G`, and `m ∘ G = M` a.s.

Proof (Lemma L5.19 (a)'s construction): a diagonal sequence `ε_k ↓ 0` along which the Definition L0.5 functionals of the
countable family `testFam · c_j` converge a.s. (`exists_seq_ae_tendsto_of_tendstoInMeasure`); on that event every
`annulusLim α ε j (G ω)` is `c_j M(ω)` (`annulusLim_eq_of_tendsto`: GMC/VagueSeq's Riesz step (V) and FIELD's
`ext_of_integral_vagueFam_eq`; the approximations are a.s. eventually finite when `∫ c_j dM > 0`, since a Bochner integral of
a non-integrable function is `0`), so `versionOf α ε (G ω) = M(ω)` (`versionOf_eq`); the convergence in probability then
transfers to the law (`tendstoInMeasure_of_map`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The countable test family -/

/-- The countable family `1`, `cutoffBall d n`, `vagueFam d n i`. -/
noncomputable def testFam (d : ℕ) : Option (ℕ ⊕ ℕ × ℕ) → Rd d → ℝ
  | none => fun _ => 1
  | some (Sum.inl n) => cutoffBall d n
  | some (Sum.inr p) => vagueFam d p.1 p.2

theorem continuous_testFam (s : Option (ℕ ⊕ ℕ × ℕ)) : Continuous (testFam d s) := by
  rcases s with _ | n | ⟨n, i⟩
  · exact continuous_const
  · exact continuous_cutoffBall n
  · exact continuous_vagueFam n i

/-! ### Convergence in measure under a push-forward -/

/-- Convergence in measure of `f_i ∘ G → F ∘ G` under `P` is convergence of `f_i → F` under `P.map G`, for measurable `f_i`, `F`. -/
theorem tendstoInMeasure_of_map {Ω X E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [PseudoEMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] {P : Measure Ω} {G : Ω → X}
    (hG : AEMeasurable G P) {l : Filter ι} {f : ι → X → E} {F : X → E} (hf : ∀ i, Measurable (f i)) (hF : Measurable F)
    (h : TendstoInMeasure P (fun i ω => f i (G ω)) l fun ω => F (G ω)) : TendstoInMeasure (P.map G) f l F := by
  intro δ hδ
  refine (h δ hδ).congr fun i => ?_
  rw [Measure.map_apply_of_aemeasurable hG (measurableSet_le measurable_const ((hf i).edist hF))]
  rfl

/-! ### Identification of the vague limits on an annulus -/

/-- **Identification on the annulus `A_j`**: if along `ε_k` the Definition L0.5 functionals of `testFam s · c_j` converge to
the integrals against `µ` and `µ(supp c_j) < ∞`, then `annulusLim α ε j g = c_j µ`. -/
theorem annulusLim_eq_of_tendsto {α : ℝ} {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) {g : DistRd d} {μ : Measure (Rd d)} {j : ℤ}
    (hμK : μ (tsupport (annulusCut d j)) < ⊤)
    (h : ∀ s, Tendsto (fun k => ∫ x, testFam d s x * annulusCut d j x * gmcApproxDens α (ε k) g x) atTop
      (𝓝 (∫ x, testFam d s x * annulusCut d j x ∂μ))) :
    annulusLim α ε j g = μ.withDensity fun x => ENNReal.ofReal (annulusCut d j x) := by
  set ν := μ.withDensity fun x => ENNReal.ofReal (annulusCut d j x) with hν
  have hcm : Measurable fun x => ENNReal.ofReal (annulusCut d j x) := (continuous_annulusCut j).measurable.ennreal_ofReal
  have hνuniv : ν univ < ⊤ := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_measure_tsupport (annulusCut_le_one j)).trans_lt hμK
  have hνfin : IsFiniteMeasure ν := ⟨hνuniv⟩
  have hint : ∀ f : Rd d → ℝ, ∫ x, f x ∂ν = ∫ x, f x * annulusCut d j x ∂μ := by
    intro f
    rw [hν, integral_withDensity_eq_integral_toReal_smul hcm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (annulusCut_nonneg j x), smul_eq_mul, mul_comm]
  set μs : ℕ → Measure (Rd d) := fun k => finCut (cutApprox α j (ε k) g) with hμs
  have hcutI : ∀ k (f : Rd d → ℝ), cutApprox α j (ε k) g univ < ⊤ →
      ∫ x, f x ∂(μs k) = ∫ x, f x * annulusCut d j x * gmcApproxDens α (ε k) g x := fun k f hk => by
    rw [hμs]
    dsimp only
    rw [finCut_of_lt_top hk, integral_cutApprox α j (hε k).le]
  -- the integrals of the family converge to those of `ν`
  have hconv : ∀ s, Tendsto (fun k => ∫ x, testFam d s x ∂(μs k)) atTop (𝓝 (∫ x, testFam d s x ∂ν)) := by
    intro s
    rw [hint]
    by_cases hpos : 0 < ∫ x, testFam d none x * annulusCut d j x ∂μ
    · -- eventually the approximations are finite
      have hev : ∀ᶠ k in atTop, cutApprox α j (ε k) g univ < ⊤ := by
        filter_upwards [(h none).eventually (lt_mem_nhds hpos)] with k hk
        by_contra hk'
        refine hk.ne' (integral_undef fun hi => hk' ?_)
        rw [cutApprox_univ]
        have hi' : Integrable (fun x => annulusCut d j x * gmcApproxDens α (ε k) g x) volume :=
          hi.congr (ae_of_all _ fun x => by simp only [testFam, one_mul])
        refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
          mul_nonneg (annulusCut_nonneg j x) (gmcApproxDens_nonneg α (hε k).le g x))).1 hi'.2
      refine (h s).congr' ?_
      filter_upwards [hev] with k hk
      exact (hcutI k _ hk).symm
    · -- otherwise `ν = 0` and both sides tend to `0`
      have hν0 : ν = 0 := by
        have e1 : ∫ x, testFam d none x * annulusCut d j x ∂μ = (ν univ).toReal := by
          rw [← hint]
          simp only [testFam]
          rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
        have hle : (ν univ).toReal ≤ 0 := by rw [← e1]; exact not_lt.1 hpos
        have : ν univ = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hle ENNReal.toReal_nonneg) with h0 | h0
          · exact h0
          · exact absurd h0 hνuniv.ne
        exact Measure.measure_univ_eq_zero.1 this
      have hlim0 : ∫ x, testFam d s x * annulusCut d j x ∂μ = 0 := by
        rw [← hint, hν0, integral_zero_measure]
      rw [hlim0]
      have hb := (h s).norm
      rw [hlim0, norm_zero] at hb
      refine squeeze_zero_norm (fun k => ?_) hb
      by_cases hk : cutApprox α j (ε k) g univ < ⊤
      · rw [hcutI k _ hk]
      · rw [hμs]
        dsimp only
        rw [finCut_of_not hk, integral_zero_measure, norm_zero]
        exact norm_nonneg _
  -- the vague limit exists and is `ν`
  have hlf : ∀ k, IsLocallyFiniteMeasure (μs k) := fun k => inferInstance
  obtain ⟨ν', hν'⟩ := exists_isVagueLimitSeq_of_family hlf (fun n => ⟨_, hconv (some (Sum.inl n))⟩)
    fun n i => ⟨_, hconv (some (Sum.inr (n, i)))⟩
  have e : annulusLim α ε j g = ν' := vagueLim_eq hν'
  rw [e]
  have := hν'.1
  refine ext_of_integral_vagueFam_eq fun n i => ?_
  exact tendsto_nhds_unique (hν'.2 _ (continuous_vagueFam n i) (hasCompactSupport_vagueFam n i))
    (hconv (some (Sum.inr (n, i))))

/-! ### The Borel version -/

/-- **A Borel version of the GMC of any field on `ℝ^d ∖ {0}`** (blueprint L5, Lemma L5.19 (a), Definition L5.20, Lemma
L5.20a): if `M` is the `α`-GMC of `G` on `ℝ^d ∖ {0}` (Definition L0.5), a.s. finite on the compacts of `ℝ^d ∖ {0}` and
without atom at `0`, there is a Borel map `m` (no atom at `0`, finite on the compacts of `ℝ^d ∖ {0}`) which is the `α`-GMC
of the canonical field under the law of `G`, with `m ∘ G = M` a.s. -/
theorem exists_version_of_isGMCOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → DistRd d}
    (hG : AEMeasurable G P) {α : ℝ} {M : Ω → Measure (Rd d)} (hM : IsGMCOf P α G {0}ᶜ M)
    (hfin : ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → K ⊆ {0}ᶜ → M ω K < ⊤) (hM0 : ∀ᵐ ω ∂P, M ω {0} = 0) :
    ∃ m : DistRd d → Measure (Rd d), Measurable m ∧ (∀ g, m g {0} = 0) ∧
      (∀ g (K : Set (Rd d)), IsCompact K → K ⊆ {0}ᶜ → m g K < ⊤) ∧
      IsGMCOf (P.map G) α id {0}ᶜ m ∧ ∀ᵐ ω ∂P, m (G ω) = M ω := by
  set φ : ℤ × Option (ℕ ⊕ ℕ × ℕ) → Rd d → ℝ := fun i x => testFam d i.2 x * annulusCut d i.1 x with hφ
  have hφc : ∀ i, Continuous (φ i) := fun i => (continuous_testFam i.2).mul (continuous_annulusCut i.1)
  have hφk : ∀ i, HasCompactSupport (φ i) := fun i => (hasCompactSupport_annulusCut i.1).mul_left
  have hφU : ∀ i, tsupport (φ i) ⊆ {0}ᶜ := fun i =>
    (tsupport_mul_subset_right (f := testFam d i.2)).trans (tsupport_annulusCut_subset_compl i.1)
  obtain ⟨ε, hε0, -, hae⟩ := exists_seq_ae_tendsto_of_tendstoInMeasure
    (f := fun i (ε : ℝ) ω => ∫ x, φ i x * (ε ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (G ω) ε x)))
    (F := fun i ω => ∫ x, φ i x ∂(M ω)) fun i => hM (φ i) (hφc i) (hφk i) (hφU i)
  have hver : ∀ᵐ ω ∂P, versionOf α ε (G ω) = M ω := by
    filter_upwards [hae, hfin, hM0] with ω h1 h2 h3
    refine versionOf_eq h3 fun j => annulusLim_eq_of_tendsto hε0
      (h2 _ (hasCompactSupport_annulusCut j) (tsupport_annulusCut_subset_compl j)) fun s => ?_
    exact h1 (j, s)
  refine ⟨versionOf α ε, measurable_versionOf α fun k => (hε0 k).le, versionOf_zero α ε,
    fun g K hK hK0 => versionOf_lt_top α ε g hK hK0, ?_, hver⟩
  intro ψ hψ hψc hψU
  have hEq : (fun ω => ∫ x, ψ x ∂(M ω)) =ᵐ[P] fun ω => ∫ x, ψ x ∂(versionOf α ε (G ω)) :=
    hver.mono fun ω h => by simp only [h]
  have h2 := (hM ψ hψ hψc hψU).congr_right hEq
  refine tendstoInMeasure_of_map hG (fun ε' => ?_) (measurable_integral_versionOf α (fun k => (hε0 k).le) hψ hψc hψU) h2
  have h : Measurable fun p : DistRd d × Rd d => ψ p.2 * gmcApproxDens α ε' p.1 p.2 :=
    (hψ.measurable.comp measurable_snd).mul (measurable_gmcApproxDens α ε')
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))).measurable

end LBMHigherDim
