import PositiveQMetric.S04.Discharges
import PositiveQMetric.S04.B_17

/-!
# SV-04.15–04.17 for the actual convolution field: the backward inputs discharged

Lemma 4.5, (4.10)–(4.12), paper pp. 21–22, source text lines 1113–1178.

* `sv03RawSuccessiveMeshInput_source`: the named input `SV03RawSuccessiveMeshInput`
  (Proposition 3.3, (3.4)–(3.5)) for F-0's sharp coarse fields and stationary
  convolution field, every working cube `B̄_R(z)` and proximity constant `C₀ ≤ 1`, from
  S03's input-free `proposition_3_3_unconditional`.
* `sv04PointMomentsInput_source`: the named input `SV04PointMomentsInput` ((4.10) for a
  finite family) for every finite family of buffered point geometries (open domain,
  connected buffer), from SV-04.15 `point_moment_upper_source`.
* `simultaneous_pointEnvelope_chain_source`: SV-04.17, (4.12), in the convolution model
  with no named input.

The only hypothesis beyond the data is `Q_p > 0`, i.e. `0 < 1 + γ_p` (the regime of the
paper), at a level `q` above a threshold `q₀ < 1`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)

namespace PositiveQMetric

section Raw

variable {d : ℕ} [NeZero d]

/-- SV-03.11 / Proposition 3.3 in the exact form of `SV03RawSuccessiveMeshInput`, for
the actual fields, working cube `B̄_R(z)` and every proximity constant `C₀ ≤ 1`. -/
theorem sv03RawSuccessiveMeshInput_source (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (z : Space d) (R : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) {C₀ : ℝ} (hC₀ : C₀ ≤ 1) :
    SV03RawSuccessiveMeshInput P ξ
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n)
      (fun n : ℕ => sourceStationary ρ Fd n) (cbox z R) C₀ := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨q₀, c, C, hq₀, hq₀1, hc, hC, h⟩ :=
    proposition_3_3_unconditional hd hW K hF ρ hH hK hRρ hρ z R
  have hCr := rawChainConstant_pos d
  refine ⟨q₀, max C (rawChainConstant d), c, rawTubeConstant Rρ, hq₀, hq₀1,
    lt_max_of_lt_left hC, hc, by unfold rawTubeConstant; linarith, fun q hq hq1 => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  let E : ℕ → ℕ → Set Ω := fun m n =>
    if m ≤ n then sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
      (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
      ξ q (cbox z R) m n else univ
  refine ⟨E, fun m n => ?_, fun m n hmn => ?_,
    fun m n hmn ω hω r hmr hrn S U hU hS hSb hfit x hx y hy hxy => ?_⟩
  · by_cases hmn : m ≤ n
    · simp only [E, hmn, if_true]; exact (h ξ q hξ hq hq1 m n hmn).1
    · simp only [E, hmn, if_false]; exact MeasurableSet.univ
  · simp only [E, hmn, if_true]
    have h2 := (h ξ q hξ hq hq1 m n hmn).2.1
    let f : ℕ → ℝ := fun j => (2 : ℝ) ^ (d * j) * Real.exp (-c * (1 + (j : ℝ)) ^ 2)
    have hf : Summable f := s04_summable_mesh_failure d hc
    have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
    have hg : Summable (fun j : ℕ => if m - 1 ≤ j then f j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hf
      · split_ifs
        · exact hf0 j
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact hf0 j
    have hshift : (∑' j : ℕ, if m - 1 ≤ j then f j else 0) = ∑' k : ℕ, f (k + (m - 1)) := by
      rw [← hg.sum_add_tsum_nat_add (m - 1)]
      have h0 : ∑ i ∈ Finset.range (m - 1), (if m - 1 ≤ i then f i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by simp only [Finset.mem_range] at hi; omega)
      rw [h0, zero_add]
      exact tsum_congr fun k => if_pos (by omega)
    have hsN : Summable fun k => f (k + (m - 1)) := (summable_nat_add_iff (m - 1)).mpr hf
    have hT0 : 0 ≤ ∑' k : ℕ, f (k + (m - 1)) := tsum_nonneg fun k => hf0 _
    calc P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
            (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
            ξ q (cbox z R) m n)ᶜ
        = ENNReal.ofReal (P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
            (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
            ξ q (cbox z R) m n)ᶜ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C * ∑' k : ℕ, f (k + (m - 1))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hshift]
          exact h2
      _ ≤ ENNReal.ofReal (max C (rawChainConstant d) * ∑' k : ℕ, f (k + (m - 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0)
      _ = ENNReal.ofReal (max C (rawChainConstant d)) *
            ∑' k : ℕ, ENNReal.ofReal (f (k + (m - 1))) := by
          rw [ENNReal.ofReal_mul (le_max_of_le_left hC.le),
            ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 _) hsN]
  · simp only [E, hmn, if_true] at hω
    have hxy' : maxDistance x y ≤ rscale r :=
      hxy.trans (mul_le_of_le_one_left (rscale_pos r).le hC₀)
    have h3 := ((h ξ q hξ hq hq1 m n hmn).2.2 ω hω).1 r hmr hrn S U (cbox z R) hU hS hSb
      subset_rfl hfit x hx y hy hxy'
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold rawChainBudget
    have hSum : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j *
        pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q (n - j) *
        Real.exp (ξ * tubeSup (sourceSharp Hs (fun k => (hH k).continuous) j ω)
          (rawTubeConstant Rρ) j S) := by
      apply Finset.sum_nonneg
      intro j _
      have hb := (point_quantile_unconditional hd hW K hF ρ ξ q hq0 hq1 (n - j)).1
      have := rscale_pos j
      positivity
    have hT : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup (sourceStationary ρ Fd n ω) (rawTubeConstant Rρ) n S) := by
      have := rscale_pos n
      positivity
    have h1 := mul_le_mul_of_nonneg_right (le_max_right C (rawChainConstant d)) hSum
    have h2 := mul_le_mul_of_nonneg_right (le_max_right C (rawChainConstant d)) hT
    simp only [Finset.mul_sum] at h1 ⊢
    rw [mul_add]
    simp only [Finset.mul_sum]
    linarith

end Raw

section Moments

/-- A lintegral `p`-moment bound gives integrability and the moment root bound. -/
theorem moment_root_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} (hDm : Measurable D) (hD0 : ∀ ω, 0 ≤ D ω) {p K : ℝ} (hp : 0 < p)
    (hK : 0 ≤ K) (h : ∫⁻ ω, ENNReal.ofReal (D ω) ^ p ∂P ≤ ENNReal.ofReal K) :
    Integrable (fun ω => D ω ^ p) P ∧ (∫ ω, D ω ^ p ∂P) ^ (1 / p) ≤ K ^ (1 / p) := by
  have heq : ∀ ω, ENNReal.ofReal (D ω) ^ p = ENNReal.ofReal (D ω ^ p) := fun ω =>
    ENNReal.ofReal_rpow_of_nonneg (hD0 ω) hp.le
  simp_rw [heq] at h
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (D ω ^ p)) P :=
    (ENNReal.measurable_ofReal.comp (hDm.pow_const p)).aemeasurable
  have hfin : ∫⁻ ω, ENNReal.ofReal (D ω ^ p) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hint : Integrable (fun ω => D ω ^ p) P := by
    refine (integrable_toReal_of_lintegral_ne_top hm hfin).congr (ae_of_all _ fun ω => ?_)
    simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (hD0 ω) p)]
  refine ⟨hint, ?_⟩
  have hI : ∫ ω, D ω ^ p ∂P ≤ K := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => Real.rpow_nonneg (hD0 ω) p) hint.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK h
  exact Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (hD0 ω) p) hI
    (by positivity)

variable {d : ℕ} [NeZero d]

/-- SV-04.15 for one buffered geometry in the real moment-root form of (4.10):
`‖D_n(x,y;U)‖_p ≤ C 2^{-(χ_p-δ)n}` with `χ_p = 1 - ξ Q_p`, `Q_p = (1+γ_p)/ξ`. -/
theorem point_moment_root_source (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ : ℝ} (hξ : 0 < ξ) (G : BufferedPointGeometry d) (hGc : IsPreconnected G.V)
    (hGU : IsOpen G.U) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      ∀ p : ℝ, 0 < p →
        p < 2 * ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ) / ξ →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Integrable (fun ω =>
          (lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y) ^ p) P ∧
        (∫ ω, (lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y) ^ p ∂P) ^ (1 / p) ≤
          C * (2 : ℝ) ^ (-(1 - ξ * ((1 + upperPointExponent P
            (fun k => sourceStationary ρ Fd k) ξ q) / ξ) - δ) * (n : ℝ)) := by
  obtain ⟨q₀, hq₀, hq₀1, h⟩ :=
    point_moment_upper_source hd hW K hF ρ hH hK hRρ hρ hξ G hGc
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγ p hp hpQ δ hδ => ?_⟩
  set γ := upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q with hγdef
  have hpQ' : p < 2 * (1 + γ) / ξ ^ 2 := by
    have he : 2 * ((1 + γ) / ξ) / ξ = 2 * (1 + γ) / ξ ^ 2 := by field_simp
    rwa [he] at hpQ
  obtain ⟨C₁, hC₁, hb⟩ := h q hq hq1 hγ p hp hpQ' δ hδ
  have hVU : G.V ⊆ G.U := fun w hw => G.buffer w hw (fun i => by simp [G.β_pos.le])
  have hj : PcwJoined G.U G.x G.y :=
    (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected G.isOpen_V hGc G.x_mem_V
      G.y_mem_V).mono hVU
  refine ⟨C₁ ^ (1 / p), Real.rpow_pos_of_pos hC₁ _, fun n => ?_⟩
  have hDm : Measurable fun ω => lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y :=
    (measurable_lfppDistOn_continuousMap hGU ξ G.x G.y).comp
      (measurable_sourceStationary ρ hF.measurable n)
  have hK0 : 0 ≤ C₁ * (2 : ℝ) ^ (p * (γ + δ) * n) := by positivity
  have hlin : ∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y) ^ p
      ∂P ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (p * (γ + δ) * n)) := by
    refine le_trans (le_of_eq ?_) (hb n)
    apply lintegral_congr
    intro ω
    rw [weightedDistanceIn_eq_ofReal ξ (sourceStationary ρ Fd n ω).continuous hj]
  obtain ⟨hint, hroot⟩ := moment_root_of_lintegral_le hDm
    (fun ω => lfppDistOn_nonneg _ _ _ _ _) hp hK0 hlin
  refine ⟨hint, hroot.trans (le_of_eq ?_)⟩
  have he : -(1 - ξ * ((1 + γ) / ξ) - δ) * (n : ℝ) = p * (γ + δ) * n * (1 / p) := by
    field_simp
    ring
  rw [he, Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- **`SV04PointMomentsInput` holds for the actual convolution field**, for every finite
family of buffered point geometries (open domain, connected buffer), at
`Q = Q_p = (1+γ_p)/ξ`, for every level `q` above a threshold `q₀ < 1` with `Q_p > 0`. -/
theorem sv04PointMomentsInput_source (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    (Gs : Finset (Space d × Space d × Set (Space d)))
    (hGs : ∀ g ∈ Gs, ∃ B : BufferedPointGeometry d, IsPreconnected B.V ∧ IsOpen B.U ∧
      B.x = g.1 ∧ B.y = g.2.1 ∧ B.U = g.2.2) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      SV04PointMomentsInput P ξ
        ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ)
        (fun n : ℕ => sourceStationary ρ Fd n) Gs := by
  classical
  have hper : ∀ g ∈ Gs, ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      ∀ p : ℝ, 0 < p →
        p < 2 * ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ) / ξ →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Integrable (fun ω =>
          (lfppDistOn ξ (sourceStationary ρ Fd n ω) g.2.2 g.1 g.2.1) ^ p) P ∧
        (∫ ω, (lfppDistOn ξ (sourceStationary ρ Fd n ω) g.2.2 g.1 g.2.1) ^ p ∂P) ^ (1 / p) ≤
          C * (2 : ℝ) ^ (-(1 - ξ * ((1 + upperPointExponent P
            (fun k => sourceStationary ρ Fd k) ξ q) / ξ) - δ) * (n : ℝ)) := by
    intro g hg
    obtain ⟨B, hBc, hBU, hx, hy, hU⟩ := hGs g hg
    rw [← hx, ← hy, ← hU]
    exact point_moment_root_source hd hW K hF ρ hH hK hRρ hρ hξ B hBc hBU
  choose! q₀f hq₀f using hper
  let q₀ : ℝ := Gs.fold max (1 / 2 : ℝ) q₀f
  have hq₀ge : ∀ g ∈ Gs, q₀f g ≤ q₀ := fun g hg =>
    (Finset.le_fold_max (q₀f g)).mpr (Or.inr ⟨g, hg, le_rfl⟩)
  have hq₀pos : 0 < q₀ :=
    lt_of_lt_of_le (by norm_num) ((Finset.le_fold_max (1 / 2 : ℝ)).mpr (Or.inl le_rfl))
  have hq₀1 : q₀ < 1 :=
    (Finset.fold_max_lt (1 : ℝ)).mpr ⟨by norm_num, fun g hg => (hq₀f g hg).2.1⟩
  refine ⟨q₀, hq₀pos, hq₀1, fun q hq hq1 hγ p hp hpQ δ hδ => ?_⟩
  have hC : ∀ g ∈ Gs, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun ω =>
        (lfppDistOn ξ (sourceStationary ρ Fd n ω) g.2.2 g.1 g.2.1) ^ p) P ∧
      (∫ ω, (lfppDistOn ξ (sourceStationary ρ Fd n ω) g.2.2 g.1 g.2.1) ^ p ∂P) ^ (1 / p) ≤
        C * (2 : ℝ) ^ (-(1 - ξ * ((1 + upperPointExponent P
          (fun k => sourceStationary ρ Fd k) ξ q) / ξ) - δ) * (n : ℝ)) := fun g hg =>
    (hq₀f g hg).2.2 q (lt_of_le_of_lt (hq₀ge g hg) hq) hq1 hγ p hp hpQ δ hδ
  choose! Cf hCf using hC
  have hCf0 : ∀ g ∈ Gs, 0 ≤ Cf g := fun g hg => (hCf g hg).1.le
  refine ⟨1 + ∑ g ∈ Gs, Cf g, by linarith [Finset.sum_nonneg hCf0], fun n g hg => ?_⟩
  obtain ⟨hint, hle⟩ := (hCf g hg).2 n
  refine ⟨hint, hle.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [Finset.single_le_sum hCf0 hg]

end Moments

section Chains

variable {d : ℕ} [NeZero d]

/-- **SV-04.17, (4.12), for the actual convolution field, with no named input.** For a
nonempty finite family of buffered point geometries containing the reference, a working
cube `W = B̄_R(z)` and proximity constant `C₀ ≤ 1`, at `Q = Q_p` for every level
`q ∈ (q₀,1)` with `Q_p > 0`. -/
theorem simultaneous_pointEnvelope_chain_source (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    (z : Space d) (R : ℝ) {C₀ : ℝ} (hC₀ : C₀ ≤ 1)
    (Gs : Finset (Space d × Space d × Set (Space d))) (hG : Gs.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ Gs)
    (hGs : ∀ g ∈ Gs, ∃ B : BufferedPointGeometry d, IsPreconnected B.V ∧ IsOpen B.U ∧
      B.x = g.1 ∧ B.y = g.2.1 ∧ B.U = g.2.2) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      ∀ {p ε : ℝ}, 0 < p →
        p < 2 * ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ) / ξ →
        0 < ε →
      ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
        ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
          (∀ m n, MeasurableSet (E m n)) ∧
          Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
          (∀ m n, m ≤ n → ∀ ω ∈ E m n,
            ∀ x ∈ cbox z R, ∀ y ∈ cbox z R, ∀ U : Set (Space d), IsOpen U →
            maxDistance x y ≤ C₀ * rscale m →
            (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ cbox z R) →
            weightedDistanceIn ξ (sourceStationary ρ Fd n ω) U x y /
              ENNReal.ofReal (pointMomentEnvelope (s04PointMomentMaximum P ξ
                (fun n : ℕ => sourceStationary ρ Fd n) p Gs hG)
                (1 - ξ * ((1 + upperPointExponent P
                  (fun k => sourceStationary ρ Fd k) ξ q) / ξ)) η n) ≤ ENNReal.ofReal
              (C * (∑ k ∈ Finset.Ico m n,
                (2 : ℝ) ^ (-(ξ * ((1 + upperPointExponent P
                  (fun k => sourceStationary ρ Fd k) ξ q) / ξ) - ε) * k) * Real.exp
                  (ξ * sSup ((sourceSharp Hs (fun k => (hH k).continuous) k ω) ''
                    (tube A k {x} ∪ tube A k {y}))) +
                (2 : ℝ) ^ (-(ξ * ((1 + upperPointExponent P
                  (fun k => sourceStationary ρ Fd k) ξ q) / ξ) - ε) * n) * Real.exp
                  (ξ * sSup ((sourceStationary ρ Fd n ω) ''
                    (tube A n {x} ∪ tube A n {y})))))) := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨q₀, hq₀, hq₀1, hmom⟩ :=
    sv04PointMomentsInput_source hd hW K hF ρ hH hK hRρ hρ hξ Gs hGs
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγ p ε hp hpQ hε => ?_⟩
  exact simultaneous_pointEnvelope_chain hd P ξ _
    (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n)
    (fun n : ℕ => sourceStationary ρ Fd n)
    (fun n => measurable_sourceStationary ρ hF.measurable n) (cbox z R) C₀ Gs hG href
    (sv03RawSuccessiveMeshInput_source hd hW K hF ρ hH hK hRρ hρ z R hξ hC₀)
    (hmom q hq hq1 hγ) hp hpQ hε

end Chains

section Envelope

variable {d : ℕ} [NeZero d]

/-- **SV-04.16, all assertions of (4.11), for the actual convolution field, with no named
input**: positivity and the quantile lower bound of the finite moment maximum `A_n`, the
envelope `B_n^{pt} ≥ A_n`, its ratio bound, and both limsup identities `= γ_p = -χ_p`. -/
theorem pointMomentEnvelope_source_conv (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    (Gs : Finset (Space d × Space d × Set (Space d))) (hG : Gs.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ Gs)
    (hGs : ∀ g ∈ Gs, ∃ B : BufferedPointGeometry d, IsPreconnected B.V ∧ IsOpen B.U ∧
      B.x = g.1 ∧ B.y = g.2.1 ∧ B.U = g.2.2) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      ∀ {p : ℝ}, 0 < p →
        p < 2 * ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ) / ξ →
      ∀ {η : ℝ}, 0 < η →
      let X : ℕ → Ω → C(Space d, ℝ) := fun n => sourceStationary ρ Fd n
      let χ := -upperPointExponent P X ξ q
      let A := s04PointMomentMaximum P ξ X p Gs hG
      (∀ n, 0 < A n) ∧
      (∀ n, (1 - q) ^ (1 / p) * pointQuantile P X ξ q n ≤ A n) ∧
      (∀ n, A n ≤ pointMomentEnvelope A χ η n) ∧
      (∀ n k : ℕ, k ≤ n →
        pointMomentEnvelope A χ η (n - k) / pointMomentEnvelope A χ η n ≤
          (2 : ℝ) ^ ((χ + η) * k)) ∧
      limsup (fun n : ℕ => Real.log (A n) / Real.log 2 / n) atTop = -χ ∧
      limsup (fun n : ℕ => Real.log (pointMomentEnvelope A χ η n) / Real.log 2 / n)
        atTop = -χ := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨q₀, hq₀, hq₀1, hmom⟩ :=
    sv04PointMomentsInput_source hd hW K hF ρ hH hK hRρ hρ hξ Gs hGs
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγ p hp hpQ η hη => ?_⟩
  intro X χ A
  have hq0 : 0 < q := hq₀.trans hq
  have hmq := hmom q hq hq1 hγ
  have hXm : ∀ n, Measurable (X n) := fun n => measurable_sourceStationary ρ hF.measurable n
  set Qp := (1 + upperPointExponent P X ξ q) / ξ with hQp
  have hA : ∀ n, 0 < A n := fun n =>
    s04_pointMomentMaximum_pos hd P ξ Qp X hXm Gs hG href hmq hp hpQ n
  have hlow : ∀ n, (1 - q) ^ (1 / p) * pointQuantile P X ξ q n ≤ A n := by
    intro n
    have h := s04_pointQuantile_le_momentMaximum hd P ξ Qp X hXm Gs hG href hmq hp hpQ
      hq0 hq1 n
    have hc : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (sub_pos.mpr hq1) _
    calc (1 - q) ^ (1 / p) * pointQuantile P X ξ q n
        ≤ (1 - q) ^ (1 / p) * (((1 - q) ^ (1 / p))⁻¹ * A n) :=
          mul_le_mul_of_nonneg_left h hc.le
      _ = A n := by field_simp
  have hupper : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n : ℕ, A n ≤ C * (2 : ℝ) ^ ((-χ + ε) * n) := by
    intro ε hε
    obtain ⟨C, hC, hbound⟩ := hmq p hp hpQ ε hε
    refine ⟨C, hC, fun n => ?_⟩
    apply Finset.sup'_le
    intro g hg
    have h := (hbound n g hg).2
    have he : -(1 - ξ * Qp - ε) * (n : ℝ) = (-χ + ε) * n := by
      simp only [hQp, χ]
      field_simp
      ring
    rw [he] at h
    exact h
  have hbpos : ∀ n, 0 < pointQuantile P X ξ q n := fun n =>
    point_quantile_pos hd P X hXm ξ q hq0 hq1 n
  obtain ⟨B, hB⟩ := pointQuantile_normalized_abs_bdd_source hd hW K hF ρ hξ hq0 hq1
  have habove : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => Real.log (pointQuantile P X ξ q n) / Real.log 2 / n) :=
    isBoundedUnder_of_eventually_le (a := B) (hB.mono fun n hn => (le_abs_self _).trans hn)
  have hbelow : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => Real.log (pointQuantile P X ξ q n) / Real.log 2 / n) :=
    isBoundedUnder_of_eventually_ge (a := -B) (hB.mono fun n hn => by
      have := neg_abs_le (Real.log (pointQuantile P X ξ q n) / Real.log 2 / n)
      linarith)
  have hL : limsup (fun n : ℕ => Real.log (pointQuantile P X ξ q n) / Real.log 2 / n) atTop
      = -χ := by
    simp only [χ, neg_neg]
    rfl
  have hlim := pointMomentEnvelope_limsup A (pointQuantile P X ξ q) χ η ((1 - q) ^ (1 / p)) hη
    (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _) hA hbpos habove hbelow hL hlow hupper
  exact ⟨hA, hlow, fun n => le_pointMomentEnvelope A χ η n,
    fun n k hk => pointMomentEnvelope_ratio A χ η hA hk, hlim.1, hlim.2⟩

end Envelope

end PositiveQMetric

#print axioms PositiveQMetric.sv03RawSuccessiveMeshInput_source
#print axioms PositiveQMetric.point_moment_root_source
#print axioms PositiveQMetric.sv04PointMomentsInput_source
#print axioms PositiveQMetric.simultaneous_pointEnvelope_chain_source
#print axioms PositiveQMetric.pointMomentEnvelope_source_conv
