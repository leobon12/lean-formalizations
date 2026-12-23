import NonposCharge.Defs.S10Can
import NonposCharge.Checks.S10
import NonposCharge.Proofs.S08CloRat
import NonposCharge.Proofs.S10LimC

/-!
# Lemma 10.12, fourth part: the numbers `κ_j` are in compact intervals, and `ω^{t,s}` in a compact metrizable space

`EnvL γ` is the space `𝔛` of the text without the bounds for the numbers: the laws have the first marginal `γ`. `EnvL.toEnv` embeds it into `Env d`. `envL S t s` is `ω^{t,s}` in this space; by Theorem 8.6 all
its values are in one compact set (`exists_compact_envL`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Lim

variable {d : ℕ}

theorem compactSpace_famLSC : CompactSpace (FamLSC d) := by
  have := fun F : Polycube d => (lscOn_compact_metrizable F.1).1
  infer_instance

theorem metrizableSpace_famLSC : MetrizableSpace (FamLSC d) := by
  have := fun F : Polycube d => (lscOn_compact_metrizable F.1).2
  infer_instance

theorem borelSpace_famLSC : BorelSpace (FamLSC d) := by
  have := fun F : Polycube d => (lscOn_compact_metrizable F.1).1
  have := fun F : Polycube d => (lscOn_compact_metrizable F.1).2
  have := fun F : Polycube d => secondCountable_of_compact (LSCOn F.1)
  infer_instance

/-- The laws of `(W,(M^F)_F,(N^F)_F)` for which `W` has the law `γ`. -/
abbrev LawL (γ : Measure (Noise d)) := lawSet γ (FamLSC d × FamLSC d)

theorem lawL_compact_metrizable {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {u : ℕ → WhiteNoiseIndex d}
    {N : WhiteNoiseIndex d → ℕ → ℕ} (h : IsCoded γ u N) : CompactSpace (LawL γ) ∧ MetrizableSpace (LawL γ) := by
  have := compactSpace_famLSC (d := d)
  have := metrizableSpace_famLSC (d := d)
  have := borelSpace_famLSC (d := d)
  have := secondCountable_of_compact (FamLSC d)
  exact lawSet_compact_metrizable h

/-- The space `𝔛` without the bounds for the numbers. -/
abbrev EnvL (γ : Measure (Noise d)) := (ℕ → PosReal) × (ℕ → PosReal) × (ℕ → LawL γ)

/-- The inclusion into `Env d`. -/
def EnvL.toEnv {γ : Measure (Noise d)} (e : EnvL γ) : Env d := (e.1, e.2.1, fun j => (e.2.2 j).1)

theorem isEmbedding_toEnv {γ : Measure (Noise d)} : IsEmbedding (EnvL.toEnv : EnvL γ → Env d) :=
  IsEmbedding.id.prodMap (IsEmbedding.id.prodMap (IsEmbedding.piMap fun _ => IsEmbedding.subtypeVal))

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The law of the noise of a setup. -/
def noiseLaw (S : Setup K P) : Measure (Noise d) := P.map fun ω v => S.W v ω

theorem measurable_noise (S : Setup K P) : Measurable fun ω v => S.W v ω := measurable_pi_iff.2 fun v => S.whiteNoise.measurable v

instance (S : Setup K P) : IsProbabilityMeasure (noiseLaw S) := by
  have := S.isProbabilityMeasure
  unfold noiseLaw; infer_instance

theorem exists_isCoded (S : Setup K P) : ∃ (u : ℕ → WhiteNoiseIndex d) (N : WhiteNoiseIndex d → ℕ → ℕ), IsCoded (noiseLaw S) u N := by
  obtain ⟨u, N, h⟩ := exists_coords S.whiteNoise
  refine ⟨u, N, fun v => ?_⟩
  have hm : MeasurableSet {w : Noise d | Tendsto (fun k => w (u (N v k))) atTop (𝓝 (w v))} :=
    measurableSet_tendsto_fun (fun k => measurable_pi_apply (u (N v k))) (measurable_pi_apply v)
  exact (ae_map_iff (measurable_noise S).aemeasurable hm).2 (h v)

theorem lawWith_mem (S : Setup K P) {X : Type*} [MeasurableSpace X] {f : Ω → X} (hf : Measurable f) : S.lawWith f ∈ lawSet (noiseLaw S) X := by
  change (P.map fun ω => (fun v => S.W v ω, f ω)).map Prod.fst = _
  rw [Measure.map_map measurable_fst ((measurable_noise S).prodMk hf)]
  rfl

/-- `ω^{t,s}` as an element of `EnvL`. -/
def envL (S : Setup K P) (hξ : 0 ≤ ξ) (t s : ℝ≥0) : EnvL (noiseLaw S) :=
  (S.kap ξ t, S.kap ξ s, fun j => ⟨S.lawWith fun ω => ((S.dMet ξ (t - j) ω).fam, (S.dMet ξ (s - j) ω).fam),
    lawWith_mem S ((measurable_fam.comp (S.measurable_dMet hξ _)).prodMk (measurable_fam.comp (S.measurable_dMet hξ _)))⟩)

theorem toEnv_envL (S : Setup K P) (hξ : 0 ≤ ξ) (t s : ℝ≥0) : (envL S hξ t s).toEnv = S.env ξ t s := rfl

/-- `κ_j = a_{(t-j)^+}/a_t` is in a compact interval of `(0,∞)` which does not depend on `t`. -/
theorem exists_kap_bounds (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (j : ℕ) :
    ∃ c C : PosReal, ∀ t : ℝ≥0, S.kap ξ t j ∈ Icc c C := by
  obtain ⟨C, hC, h⟩ := Clo.exists_ratio hd K hξ hq one_pos
  have h2 : ∀ b x : ℝ, 0 ≤ x → x ≤ j → (2 : ℝ) ^ (-(|b| * j)) ≤ (2 : ℝ) ^ (-b * x) ∧ (2 : ℝ) ^ (-b * x) ≤ (2 : ℝ) ^ (|b| * j) := fun b x hx hxj => by
    have h3 : |b * x| ≤ |b| * j := by rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_left hxj (abs_nonneg b)
    have h4 := abs_le.1 h3
    exact ⟨Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith), Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)⟩
  set A := C⁻¹ * (2 : ℝ) ^ (-(|chi K ξ + 1| * j)) with hA
  set B := C * (2 : ℝ) ^ (|chi K ξ - 1| * j) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  refine ⟨⟨B⁻¹, inv_pos.2 hB0⟩, ⟨A⁻¹, inv_pos.2 hA0⟩, fun t => ?_⟩
  have hle : t - (j : ℝ≥0) ≤ t := tsub_le_self
  obtain ⟨h5, h6⟩ := h S (t - j) (t - (t - j))
  rw [add_tsub_cancel_of_le hle] at h5 h6
  have hu : ((t - (t - (j : ℝ≥0)) : ℝ≥0) : ℝ) ≤ j := by
    have : t - (t - (j : ℝ≥0)) ≤ j := tsub_tsub_le
    exact_mod_cast this
  have h7 := h2 (chi K ξ + 1) _ (t - (t - (j : ℝ≥0))).2 hu
  have h8 := h2 (chi K ξ - 1) _ (t - (t - (j : ℝ≥0))).2 hu
  have h9 : A ≤ S.a ξ t / S.a ξ (t - j) := le_trans (mul_le_mul_of_nonneg_left h7.1 (inv_pos.2 hC).le) h5
  have h10 : S.a ξ t / S.a ξ (t - j) ≤ B := le_trans h6 (mul_le_mul_of_nonneg_left h8.2 hC.le)
  have e : (S.kap ξ t j : ℝ) = (S.a ξ t / S.a ξ (t - j))⁻¹ := by rw [S.coe_kap hξ, inv_div]
  have hp : 0 < S.a ξ t / S.a ξ (t - j) := hA0.trans_le h9
  refine ⟨?_, ?_⟩
  · rw [← Subtype.coe_le_coe, e]; exact inv_anti₀ hp h10
  · rw [← Subtype.coe_le_coe, e]; exact inv_anti₀ hA0 h9

theorem isCompact_Icc_posReal (c C : PosReal) : IsCompact (Icc c C) := by
  refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  have h : (Subtype.val '' Icc c C : Set ℝ) = Icc (c : ℝ) C := by
    ext x
    refine ⟨?_, fun h => ⟨⟨x, c.2.trans_le h.1⟩, h, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩; exact hy
  rw [h]; exact isCompact_Icc

/-- All `ω^{t,s}` are in one compact subset of `EnvL`. -/
theorem exists_compact_envL (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) :
    ∃ C : Set (EnvL (noiseLaw S)), IsCompact C ∧ ∀ t s : ℝ≥0, envL S hξ.le t s ∈ C := by
  obtain ⟨u, N, h⟩ := exists_isCoded S
  have := (lawL_compact_metrizable h).1
  choose c C hcC using fun j => exists_kap_bounds hd hξ hq S j
  have h1 : IsCompact (univ.pi fun j => Icc (c j) (C j)) := isCompact_univ_pi fun j => isCompact_Icc_posReal _ _
  exact ⟨(univ.pi fun j => Icc (c j) (C j)) ×ˢ (univ.pi fun j => Icc (c j) (C j)) ×ˢ univ, h1.prod (h1.prod isCompact_univ),
    fun t s => ⟨fun j _ => hcC j t, fun j _ => hcC j s, mem_univ _⟩⟩

end NonposCharge.Proofs.S10Lim
