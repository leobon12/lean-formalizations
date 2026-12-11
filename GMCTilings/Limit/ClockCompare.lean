import GMCTilings.Limit.Intensity
import GMCTilings.Limit.Quenched

/-!
# The functional clock comparison: Proposition 7.4 and Remark 7.4.a of T6

From Lemma 7.1 in probability (`ClockLawInput`), monotonicity gives the uniform control of the partial sums (Remark 7.4.a(c)), and (7.1) moves it to intensity `ε⁻¹`. Nonexplosion (T7 (In7)) comes from the same bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric Limit

variable {d : ℕ}

/-- The real partial sums `s_n`. -/
noncomputable def clockReal (p : (ℕ → ℝ≥0∞) × (ℕ → ℝ)) (n : ℕ) : ℝ := (clockSum p n).toReal

/-- The partial sums are finite. -/
def FiniteClock : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ)) := {p | ∀ n, clockSum p n ≠ ⊤}

lemma measurable_clockSum (n : ℕ) : Measurable fun p : (ℕ → ℝ≥0∞) × (ℕ → ℝ) => clockSum p n :=
  Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp measurable_fst).mul (ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd))

lemma measurable_clockReal (n : ℕ) : Measurable fun p : (ℕ → ℝ≥0∞) × (ℕ → ℝ) => clockReal p n :=
  ENNReal.measurable_toReal.comp (measurable_clockSum n)

lemma measurableSet_finiteClock : MeasurableSet FiniteClock := by
  have : FiniteClock = ⋂ n, {p | clockSum p n ≠ ⊤} := by
    ext p; simp [FiniteClock]
  rw [this]
  exact MeasurableSet.iInter fun n => (measurableSet_eq_fun (measurable_clockSum n) measurable_const).compl

lemma clockSum_mono (p : (ℕ → ℝ≥0∞) × (ℕ → ℝ)) : Monotone (clockSum p) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

lemma clockReal_mono {p : (ℕ → ℝ≥0∞) × (ℕ → ℝ)} (hp : p ∈ FiniteClock) : Monotone (clockReal p) := fun _ _ hmn =>
  ENNReal.toReal_mono (hp _) (clockSum_mono p hmn)

/-- **Remark 7.4.a(c), deterministic part.** Monotone partial sums close to `a t` on a grid of mesh `1/κ` stay within `ρ + a/κ` of `a n/N` for all `n ≤ M N`. -/
lemma abs_sub_le_of_grid {s : ℕ → ℝ} (hs : Monotone s) {a N M ρ : ℝ} (ha : 0 ≤ a) (hN : 0 < N) {κ : ℕ} (hκ : 1 ≤ κ)
    (hgrid : ∀ k : ℕ, k ≤ (⌈M⌉₊ + 1) * κ → |s ⌈(k : ℝ) / κ * N⌉₊ / N - a * ((k : ℝ) / κ)| ≤ ρ) {n : ℕ} (hn : (n : ℝ) ≤ M * N) :
    |s n / N - a * ((n : ℝ) / N)| ≤ ρ + a / κ := by
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast hκ
  set u : ℝ := (n : ℝ) / N with hu
  have hu0 : 0 ≤ u := by positivity
  have huM : u ≤ M := by rw [hu, div_le_iff₀ hN]; exact hn
  set k := ⌊u * κ⌋₊ with hk
  have hk1 : (k : ℝ) ≤ u * κ := Nat.floor_le (by positivity)
  have hk2 : u * κ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have htk : (k : ℝ) / κ ≤ u := by rwa [div_le_iff₀ hκpos]
  have htk' : u < ((k + 1 : ℕ) : ℝ) / κ := by
    push_cast
    rwa [lt_div_iff₀ hκpos]
  have hklow : k + 1 ≤ (⌈M⌉₊ + 1) * κ := by
    have h1 : (k : ℝ) ≤ (⌈M⌉₊ : ℝ) * κ := by
      refine hk1.trans ?_
      exact mul_le_mul_of_nonneg_right (huM.trans (Nat.le_ceil M)) hκpos.le
    have h2 : k ≤ ⌈M⌉₊ * κ := by exact_mod_cast h1
    nlinarith
  have hnN : (n : ℝ) = u * N := by rw [hu]; field_simp
  have hm1 : ⌈(k : ℝ) / κ * N⌉₊ ≤ n := by
    refine Nat.ceil_le.2 ?_
    rw [hnN]
    exact mul_le_mul_of_nonneg_right htk hN.le
  have hm2 : n ≤ ⌈((k + 1 : ℕ) : ℝ) / κ * N⌉₊ := by
    have : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / κ * N := by
      rw [hnN]
      exact mul_le_mul_of_nonneg_right htk'.le hN.le
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hlo := abs_le.1 (hgrid k (by omega))
  have hhi := abs_le.1 (hgrid (k + 1) hklow)
  have h1 : s ⌈(k : ℝ) / κ * N⌉₊ / N ≤ s n / N := div_le_div_of_nonneg_right (hs hm1) hN.le
  have h2 : s n / N ≤ s ⌈((k + 1 : ℕ) : ℝ) / κ * N⌉₊ / N := div_le_div_of_nonneg_right (hs hm2) hN.le
  have h3 : a * ((k + 1 : ℕ) : ℝ) / κ ≤ a * u + a / κ := by
    have : a * (((k + 1 : ℕ) : ℝ) / κ) ≤ a * (u + 1 / κ) := by
      refine mul_le_mul_of_nonneg_left ?_ ha
      push_cast
      rw [add_div]
      linarith
    calc a * ((k + 1 : ℕ) : ℝ) / κ = a * (((k + 1 : ℕ) : ℝ) / κ) := by ring
      _ ≤ a * (u + 1 / κ) := this
      _ = a * u + a / κ := by ring
  have h4 : a * u ≤ a * ((k : ℝ) / κ) + a / κ := by
    have hle : u ≤ (k : ℝ) / κ + 1 / κ := by
      have := htk'
      push_cast at this
      rwa [add_div] at this |> le_of_lt
    calc a * u ≤ a * ((k : ℝ) / κ + 1 / κ) := mul_le_mul_of_nonneg_left hle ha
      _ = a * ((k : ℝ) / κ) + a / κ := by ring
  rw [abs_le]
  constructor
  · linarith [hlo.1]
  · have : a * (((k + 1 : ℕ) : ℝ) / κ) = a * ((k + 1 : ℕ) : ℝ) / κ := by ring
    linarith [hhi.2]

lemma expMeasure_one_ae_pos : ∀ᵐ y ∂expMeasure 1, 0 < y := by
  have h1 : expMeasure 1 (Iio 0) = 0 := by
    change (volume.withDensity (gammaPDF 1 1)) (Iio 0) = 0
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have h2 : expMeasure 1 {(0 : ℝ)} = 0 :=
    (withDensity_absolutelyContinuous volume (gammaPDF 1 1)) (by simp)
  have h3 : expMeasure 1 {y : ℝ | ¬ 0 < y} = 0 := by
    refine measure_mono_null (t := Iio 0 ∪ {0}) (fun y hy => ?_) (measure_union_null h1 h2)
    rcases lt_or_eq_of_le (not_lt.1 hy) with h | h
    · exact Or.inl h
    · exact Or.inr h
  exact measure_eq_zero_iff_ae_notMem.1 h3 |>.mono fun _ hy => not_not.1 hy

/-- The exponential marks are positive. -/
lemma ae_expIid_pos : ∀ᵐ e ∂expIid, ∀ j, 0 < e j := by
  refine ae_all_iff.2 fun j => ?_
  have hm : Measurable fun e : ℕ → ℝ => e j := measurable_pi_apply j
  have hmap : expIid.map (fun e : ℕ → ℝ => e j) = expMeasure 1 := Measure.infinitePi_map_eval _ j
  have := expMeasure_one_ae_pos
  rw [← hmap] at this
  exact (ae_map_iff hm.aemeasurable measurableSet_Ioi).1 this

/-- A product with a fixed law, through an a.e. measurable map. -/
lemma map_prod_eq_of_aemeasurable {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B] {L : Measure X} [SFinite L] {f : X → Y}
    (hf : AEMeasurable f L) (ν₀ : Measure B) [SFinite ν₀] [SFinite (L.map f)] :
    (L.map f).prod ν₀ = (L.prod ν₀).map (Prod.map f id) := by
  have h1 : L.map f = L.map (hf.mk f) := Measure.map_congr hf.ae_eq_mk
  have hm := hf.measurable_mk
  have hprod : (L.map (hf.mk f)).prod ν₀ = (L.prod ν₀).map (Prod.map (hf.mk f) id) := by
    conv_lhs => rw [← Measure.map_id (μ := ν₀)]
    rw [Measure.map_prod_map _ _ hm measurable_id]
  rw [h1, hprod]
  refine Measure.map_congr ?_
  have : ∀ᵐ p ∂L.prod ν₀, f p.1 = hf.mk f p.1 := Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk
  filter_upwards [this] with p hp
  simp [Prod.map, hp]

lemma speedRatio_smul (c : ℝ≥0∞) (ν : Measure (Euc d)) (S : Set (Euc d)) (v : Euc d) :
    speedRatio (c • ν) S v = c * speedRatio ν S v := by
  simp [speedRatio, mul_div_assoc]

/-- The relation between the clock of `natMap` and the partial sums. -/
lemma coe_jumpTimes_eq {g : ℕ → ℝ≥0∞} {e : ℕ → ℝ} (hg : ∀ j, g j ≠ ⊤) (he : ∀ j, 0 ≤ e j) (n : ℕ) :
    ((jumpTimes (fun j => 2 * (g j).toReal * e j) n : ℝ≥0) : ℝ) = 2 * clockReal (g, e) n := by
  induction n with
  | zero => simp [clockReal, clockSum]
  | succ n ih =>
    have hpos : 0 ≤ 2 * (g n).toReal * e n := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (he n)
    have hfin : ∀ m, clockSum (g, e) m ≠ ⊤ := fun m =>
      ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (hg j) ENNReal.ofReal_ne_top
    rw [jumpTimes_succ, NNReal.coe_add, ih, Real.coe_toNNReal _ hpos, clockReal, clockReal]
    have hsucc : clockSum (g, e) (n + 1) = clockSum (g, e) n + g n * ENNReal.ofReal (e n) := by
      simp [clockSum, Finset.sum_range_succ]
    rw [hsucc, ENNReal.toReal_add (hfin n) (ENNReal.mul_ne_top (hg n) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (he n)]
    ring

section Cone

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {G : Set (Config (Euc d))}

/-- The event of Remark 7.4.a(c): `max_{n ≤ M N} |N⁻¹ s_n - n/(Z N)| ≥ ρ`. -/
def UnifDev (Z : ℝ≥0∞) (N M ρ : ℝ) : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ)) :=
  {p | ∃ n : ℕ, (n : ℝ) ≤ M * N ∧ ρ ≤ |clockReal p n / N - 1 / Z.toReal * ((n : ℝ) / N)|}

lemma measurableSet_unifDev (Z : ℝ≥0∞) (N M ρ : ℝ) : MeasurableSet (UnifDev Z N M ρ) := by
  have : UnifDev Z N M ρ = ⋃ n : ℕ, ⋃ _ : (n : ℝ) ≤ M * N,
      {p | ρ ≤ |clockReal p n / N - 1 / Z.toReal * ((n : ℝ) / N)|} := by
    ext p; simp [UnifDev]
  rw [this]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_le measurable_const (((measurable_clockReal n).div_const _).sub_const _).abs

lemma measurableSet_clockDeviation (Z : ℝ≥0∞) (n : ℕ) (η : ℝ) : MeasurableSet (clockDeviation Z n η) :=
  measurableSet_le measurable_const (((measurable_clockReal n).div_const _).sub_const _).abs

/-- Almost sure statements for `clockLaw` from statements on trajectories in the nuclei with positive marks. -/
lemma IsWalkLaw.ae_clockLaw {S : Set (Euc d)} {o : Euc d} {L : Measure (ℕ → Euc d)} (hL : IsWalkLaw S o L) (hS : S.Countable) (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) (ν : Measure (Euc d)) {E : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ))} (hE : MeasurableSet E)
    (hmem : ∀ x : ℕ → Euc d, (∀ i, x i ∈ S) → ∀ e : ℕ → ℝ, (∀ j, 0 < e j) → (speedSeq ν S x, e) ∈ E) :
    ∀ᵐ p ∂((L.map (speedSeq ν S)).prod expIid), p ∈ E := by
  have := hL.prob
  have hae := hL.aemeasurable_speedSeq hS ho hπ ν
  rw [map_prod_eq_of_aemeasurable hae expIid]
  have hm : AEMeasurable (Prod.map (speedSeq ν S) id : (ℕ → Euc d) × (ℕ → ℝ) → _) (L.prod expIid) := by
    have h1 : AEMeasurable (fun p : (ℕ → Euc d) × (ℕ → ℝ) => speedSeq ν S p.1) (L.prod expIid) :=
      hae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.prodMk measurable_snd.aemeasurable
  refine (ae_map_iff hm hE).2 ?_
  have h1 : ∀ᵐ p ∂L.prod expIid, ∀ i, p.1 i ∈ S := Measure.quasiMeasurePreserving_fst.ae (hL.ae_mem hS ho hπ)
  have h2 : ∀ᵐ p ∂L.prod expIid, ∀ j, 0 < p.2 j := Measure.quasiMeasurePreserving_snd.ae ae_expIid_pos
  filter_upwards [h1, h2] with p hp1 hp2
  exact hmem p.1 hp1 p.2 hp2

lemma IsGoodNuclei.pi {S : Set (Euc d)} (h : IsGoodNuclei S) : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤ :=
  fun v hv => ⟨h.pi_ne_zero v hv, h.pi_ne_top v hv⟩

/-- The speed ratio is positive and finite on a good set of nuclei with the bounds of Lemma 3.1. -/
lemma speedRatio_ne {M ν : Measure (Euc d)} (hmb : IsMassBounded M ν) {S : Set (Euc d)} (hS : IsGoodNuclei S) {v : Euc d} (hv : v ∈ S) :
    speedRatio ν S v ≠ 0 ∧ speedRatio ν S v ≠ ⊤ := by
  obtain ⟨h0, htop⟩ := hmb.cell_mass hS hv
  refine ⟨?_, ?_⟩
  · simp only [speedRatio, ne_eq, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨h0, hS.pi_ne_top v hv⟩
  · exact (ENNReal.div_lt_top htop (hS.pi_ne_zero v hv)).ne

namespace ConeData

variable (D : ConeData d γ P h G)

include D

lemma hmass : ∀ᵐ ω ∂P, IsMassBounded (gmc γ (h ω)) (gmc (alpha d γ) (h ω)) :=
  D.inputs.mass d γ D.range Ω _ P inferInstance h D.cone

/-- The shift `b_ε`. -/
lemma ae_clockLaw_eq_ker {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ N ∈ G,
    clockKer d γ G (addConst (h ω) (γ⁻¹ * Real.log ε⁻¹), N) = clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei N) := by
  have hγ := D.range
  have hexp2 : Real.exp (alpha d γ * (γ⁻¹ * Real.log ε⁻¹)) = ε ^ (-theta d γ) := by
    rw [Real.rpow_def_of_pos hε, Real.log_inv, theta]
    congr 1
    field_simp [hγ.pos.ne']
  filter_upwards [D.inputs.gmc.ae_isGMCLimit d γ hγ Ω _ P inferInstance h D.cone] with ω hω N hN
  rw [D.clockKer_of_mem hN, gmc_addConst D.inputs.gmc hω.2, hexp2]

/-- The kernel in the field shifted by `b_ε`, against the Poisson law at intensity `ε⁻¹`. -/
lemma lintegral_clockLaw_eq {pts : Ω → Config (Euc d)} {ε : ℝ} (hε : 0 < ε) (hcox : IsCoxGiven h pts (poissonIntensity γ ε) P)
    {E : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ))} (hE : MeasurableSet E) :
    ∫⁻ ω, clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ω)) E ∂P =
      ∫⁻ ω, ∫⁻ N, clockKer d γ G (addConst (h ω) (γ⁻¹ * Real.log ε⁻¹), N) E ∂pppLaw (poissonIntensity γ ε (h ω)) ∂P := by
  set b := γ⁻¹ * Real.log ε⁻¹
  have hacm : Measurable fun f : DistRd d => addConst f b := measurable_addConst_left b
  have hg : Measurable fun p : DistRd d × Config (Euc d) => clockKer d γ G (addConst p.1 b, p.2) E :=
    (Measure.measurable_coe hE).comp (D.measurable_clockKer.comp ((hacm.comp measurable_fst).prodMk measurable_snd))
  have hk : Measurable fun f : DistRd d => pppLaw (poissonIntensity γ ε f) := D.measurable_pppLaw_smul _ ENNReal.ofReal_ne_top γ
  have hp : ∀ f : DistRd d, IsProbabilityMeasure (pppLaw (poissonIntensity γ ε f)) := fun f => D.pppLaw_prob _ ENNReal.ofReal_ne_top f γ
  rw [← hcox.lintegral_eq D.cone.measurable hk hp hg]
  refine lintegral_congr_ae ?_
  filter_upwards [D.ae_pts_mem hε hcox, D.ae_clockLaw_eq_ker hε] with ω h1 h2
  rw [h2 _ h1]

/-- A.e. measurability in the field of the clock law at intensity `ε⁻¹`. -/
lemma aemeasurable_clockLaw {pts : Ω → Config (Euc d)} {ε : ℝ} (hε : 0 < ε) (hcox : IsCoxGiven h pts (poissonIntensity γ ε) P)
    {E : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ))} (hE : MeasurableSet E) :
    AEMeasurable (fun ω => clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ω)) E) P := by
  have hm : Measurable fun ω => clockKer d γ G (addConst (h ω) (γ⁻¹ * Real.log ε⁻¹), pts ω) E :=
    (Measure.measurable_coe hE).comp (D.measurable_clockKer.comp
      (((measurable_addConst_left _).comp D.cone.measurable).prodMk hcox.measurable))
  refine hm.aemeasurable.congr ?_
  filter_upwards [D.ae_pts_mem hε hcox, D.ae_clockLaw_eq_ker hε] with ω h1 h2
  rw [h2 _ h1]

lemma aemeasurable_clockLaw_one {pts : Ω → Config (Euc d)} (hcox : IsCoxGiven h pts (gmc γ) P) {E : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ))} (hE : MeasurableSet E) :
    AEMeasurable (fun ω => clockLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ω)) E) P := by
  have hcox' : IsCoxGiven h pts (poissonIntensity γ 1) P := by rwa [poissonIntensity_one]
  simpa using D.aemeasurable_clockLaw one_pos hcox' hE

/-- Lemma 7.1 at unit intensity. -/
lemma tendsto_deviation {N₁ : Ω → Config (Euc d)} (hN₁ : IsCoxGiven h N₁ (gmc γ) P) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ∫⁻ ω, clockLaw (gmc (alpha d γ) (h ω)) (nuclei (N₁ ω)) (clockDeviation (normalizer d γ (P.map h)) n η) ∂P) atTop (𝓝 0) :=
  D.inputs.clockLaw d γ D.range Ω _ P inferInstance h D.cone N₁ hN₁ η hη

/-- The partial sums are finite under the clock law of a good configuration, for a speed measure with finite cell masses. -/
lemma ae_finiteClock {N : Config (Euc d)} (hN : N ∈ G) {ν : Measure (Euc d)} (hν : ∀ v ∈ nuclei N, ν (voronoiCell (nuclei N) v) ≠ ⊤) :
    clockLaw ν (nuclei N) FiniteClockᶜ = 0 := by
  have hgood := D.good N hN
  have := (D.isWalkLaw hN).ae_clockLaw hgood.countable hgood.root_mem.1 hgood.pi ν measurableSet_finiteClock
    (fun x hx e _ n => ENNReal.sum_ne_top.2 fun j _ =>
      ENNReal.mul_ne_top (ENNReal.div_lt_top (hν _ (hx j)) (hgood.pi_ne_zero _ (hx j))).ne ENNReal.ofReal_ne_top)
  exact measure_eq_zero_iff_ae_notMem.2 (this.mono fun p hp => not_not.2 hp)

end ConeData

/-- **Remark 7.4.a(c), set form.** -/
lemma unifDev_subset {Z : ℝ≥0∞} {N M ρ : ℝ} {κ : ℕ} (ha : 0 < 1 / Z.toReal) (hN : 1 ≤ N) (hκ : 1 ≤ κ) (hρ : 0 < ρ)
    (haκ : 1 / Z.toReal / κ ≤ ρ / 4) (haN : 1 / Z.toReal / N ≤ ρ / 4 / 2) :
    UnifDev Z N M ρ ⊆ FiniteClockᶜ ∪ ⋃ k ∈ Finset.Icc 1 ((⌈M⌉₊ + 1) * κ),
      clockDeviation Z ⌈(k : ℝ) / κ * N⌉₊ (ρ / 4 / (2 * ((k : ℝ) / κ + 1))) := by
  set a := 1 / Z.toReal with hadef
  have hNpos : 0 < N := by linarith
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast hκ
  rintro p ⟨n, hn, hdev⟩
  by_contra hcon
  simp only [mem_union, mem_compl_iff, not_or, not_not, mem_iUnion, Finset.mem_Icc, exists_prop, not_exists, not_and] at hcon
  obtain ⟨hp, hnot⟩ := hcon
  have hgrid : ∀ k : ℕ, k ≤ (⌈M⌉₊ + 1) * κ → |clockReal p ⌈(k : ℝ) / κ * N⌉₊ / N - a * ((k : ℝ) / κ)| ≤ ρ / 4 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h0 : clockReal p 0 = 0 := by simp [clockReal, clockSum]
      simp only [Nat.cast_zero, zero_div, zero_mul, Nat.ceil_zero, h0, mul_zero, sub_zero, abs_zero]
      positivity
    · set t : ℝ := (k : ℝ) / κ with ht
      have htpos : 0 < t := by positivity
      set m := ⌈t * N⌉₊ with hm
      have hm1 : t * N ≤ m := Nat.le_ceil _
      have hm2 : (m : ℝ) < t * N + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
      set η := ρ / 4 / (2 * (t + 1)) with hη
      have hηpos : 0 < η := by positivity
      have hlt : |clockReal p m / m - a| < η := by
        have := hnot k ⟨hkpos, hk⟩
        exact not_le.1 this
      have hid : clockReal p m / N - a * t = ((m : ℝ) / N) * (clockReal p m / m - a) + a * ((m : ℝ) / N - t) := by
        field_simp
        ring
      have hdiff : |(m : ℝ) / N - t| ≤ 1 / N := by
        rw [abs_le]
        constructor
        · have : t ≤ (m : ℝ) / N := by rwa [le_div_iff₀ hNpos]
          have h1N : 0 ≤ 1 / N := by positivity
          linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ hNpos]
          field_simp
          linarith
      have hmN : (m : ℝ) / N ≤ t + 1 := by
        rw [div_le_iff₀ hNpos]
        nlinarith
      have h1 : |((m : ℝ) / N) * (clockReal p m / m - a)| ≤ (t + 1) * η := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / N)]
        exact mul_le_mul hmN hlt.le (abs_nonneg _) (by positivity)
      have h2 : |a * ((m : ℝ) / N - t)| ≤ a * (1 / N) := by
        rw [abs_mul, abs_of_pos ha]
        exact mul_le_mul_of_nonneg_left hdiff ha.le
      have h3 : (t + 1) * η = ρ / 4 / 2 := by
        rw [hη]
        field_simp
      have h4 : a * (1 / N) = a / N := by ring
      rw [hid]
      calc _ ≤ |((m : ℝ) / N) * (clockReal p m / m - a)| + |a * ((m : ℝ) / N - t)| := abs_add_le _ _
        _ ≤ ρ / 4 / 2 + a / N := by rw [← h3, ← h4]; exact add_le_add h1 h2
        _ ≤ ρ / 4 := by linarith
  have hfinal := abs_sub_le_of_grid (clockReal_mono hp) ha.le hNpos hκ hgrid hn
  linarith

namespace ConeData

variable (D : ConeData d γ P h G)

include D

/-- **Remark 7.4.a(c).** The uniform control of the partial sums, in probability, as real `N → ∞`. -/
theorem tendsto_unifDev {N₁ : Ω → Config (Euc d)} (hN₁ : IsCoxGiven h N₁ (gmc γ) P) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun N : ℝ => ∫⁻ ω, clockLaw (gmc (alpha d γ) (h ω)) (nuclei (N₁ ω)) (UnifDev (normalizer d γ (P.map h)) N M ρ) ∂P) atTop (𝓝 0) := by
  classical
  set Z := normalizer d γ (P.map h) with hZ
  obtain ⟨hZ0, hZtop⟩ := D.inputs.normalizer d γ D.range Ω _ P inferInstance h D.cone
  have hZr : 0 < Z.toReal := ENNReal.toReal_pos hZ0.ne' hZtop.ne
  set a := 1 / Z.toReal with hadef
  have ha : 0 < a := by positivity
  obtain ⟨κ₀, hκ₀⟩ := exists_nat_gt (4 * a / ρ)
  set κ := κ₀ + 1 with hκdef
  have hκ : 1 ≤ κ := by omega
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have haκ : a / κ ≤ ρ / 4 := by
    have h1 : 4 * a / ρ < κ := by
      refine hκ₀.trans ?_
      rw [hκdef]; push_cast; linarith
    rw [div_lt_iff₀ hρ] at h1
    rw [div_le_iff₀ hκpos]
    nlinarith
  set I := Finset.Icc 1 ((⌈M⌉₊ + 1) * κ) with hI
  let t : ℕ → ℝ := fun k => (k : ℝ) / κ
  let ηk : ℕ → ℝ := fun k => ρ / 4 / (2 * (t k + 1))
  let F : ℕ → ℕ → ℝ≥0∞ := fun k m =>
    ∫⁻ ω, clockLaw (gmc (alpha d γ) (h ω)) (nuclei (N₁ ω)) (clockDeviation Z m (ηk k)) ∂P
  have ht : ∀ k ∈ I, 0 < t k := fun k hk => by
    have : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hk' : (0 : ℝ) < k := by exact_mod_cast this
    positivity
  have hF : ∀ k ∈ I, Tendsto (F k) atTop (𝓝 0) := fun k hk =>
    D.tendsto_deviation hN₁ (by have := ht k hk; positivity)
  have hsum : Tendsto (fun N : ℝ => ∑ k ∈ I, F k ⌈t k * N⌉₊) atTop (𝓝 0) := by
    have := tendsto_finsetSum I fun k hk =>
      (hF k hk).comp (tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (ht k hk)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => zero_le) ?_
  have hbig : ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧ a / N ≤ ρ / 4 / 2 := by
    have h1 : Tendsto (fun N : ℝ => a / N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_ge_atTop 1, h1.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ρ / 4 / 2))] with N h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hbig] with N hN
  have hmeasF : ∀ k ∈ I, AEMeasurable (fun ω => clockLaw (gmc (alpha d γ) (h ω)) (nuclei (N₁ ω)) (clockDeviation Z ⌈t k * N⌉₊ (ηk k))) P :=
    fun k _ => D.aemeasurable_clockLaw_one hN₁ (measurableSet_clockDeviation _ _ _)
  have hsumint : ∑ k ∈ I, F k ⌈t k * N⌉₊ =
      ∫⁻ ω, ∑ k ∈ I, clockLaw (gmc (alpha d γ) (h ω)) (nuclei (N₁ ω)) (clockDeviation Z ⌈t k * N⌉₊ (ηk k)) ∂P :=
    (lintegral_finsetSum' I hmeasF).symm
  rw [hsumint]
  refine lintegral_mono_ae ?_
  have hcox' : IsCoxGiven h N₁ (poissonIntensity γ 1) P := by rwa [poissonIntensity_one]
  filter_upwards [D.ae_pts_mem one_pos hcox', D.hmass] with ω hω hmb
  have hfin := D.ae_finiteClock hω (ν := gmc (alpha d γ) (h ω)) fun v hv => (hmb.cell_mass (D.good _ hω) hv).2
  refine (measure_mono (unifDev_subset ha hN.1 hκ hρ haκ hN.2)).trans ((measure_union_le _ _).trans ?_)
  rw [hfin, zero_add]
  exact measure_biUnion_finset_le _ _

/-- `N_ε = ε^{-ϑ} → ∞`. -/
lemma tendsto_scale (hθ : 0 < theta d γ) : Tendsto (fun ε : ℝ => ε ^ (-theta d γ)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ε : ℝ => (ε⁻¹) ^ theta d γ) (𝓝[>] 0) atTop := (tendsto_rpow_atTop hθ).comp tendsto_inv_nhdsGT_zero
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.inv_rpow (le_of_lt hε), Real.rpow_neg (le_of_lt hε)]

/-- **Proposition 7.4, the clock part, at intensity `ε⁻¹`**, through (7.1). -/
theorem tendsto_unifDev_intensity {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P)
    (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ => ∫⁻ ω, clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))
      (UnifDev (normalizer d γ (P.map h)) (ε ^ (-theta d γ)) M ρ) ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hN₁ : IsCoxGiven h (pts 1) (gmc γ) P := by
    have := hcox 1 one_pos
    rwa [poissonIntensity_one] at this
  have h1 := (D.tendsto_unifDev hN₁ M hρ).comp (D.tendsto_scale D.range.theta_pos)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (D.clockLaw_intensity hcox (measurableSet_unifDev _ _ _ _) hε).symm

/-- The event that the partial sums stay bounded. -/
def BddClock (C : ℝ) : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ)) := FiniteClock ∩ {p | ∀ n, clockReal p n ≤ C}

omit D in
lemma measurableSet_bddClock (C : ℝ) : MeasurableSet (BddClock C) := by
  have : {p : (ℕ → ℝ≥0∞) × (ℕ → ℝ) | ∀ n, clockReal p n ≤ C} = ⋂ n, {p | clockReal p n ≤ C} := by
    ext p; simp
  unfold BddClock
  rw [this]
  exact measurableSet_finiteClock.inter (MeasurableSet.iInter fun n => measurableSet_le (measurable_clockReal n) measurable_const)

/-- The partial sums are unbounded at unit intensity (Remark 7.4.a(d)). -/
lemma lintegral_bddClock_eq_zero {N₁ : Ω → Config (Euc d)} (hN₁ : IsCoxGiven h N₁ (gmc γ) P) (C : ℝ) :
    ∫⁻ ω, clockLaw (gmc (alpha d γ) (h ω)) (nuclei (N₁ ω)) (BddClock C) ∂P = 0 := by
  set Z := normalizer d γ (P.map h) with hZ
  obtain ⟨hZ0, hZtop⟩ := D.inputs.normalizer d γ D.range Ω _ P inferInstance h D.cone
  have hZr : 0 < Z.toReal := ENNReal.toReal_pos hZ0.ne' hZtop.ne
  set a := 1 / Z.toReal with hadef
  have ha : 0 < a := by positivity
  have hlim := D.tendsto_deviation hN₁ (η := a / 2) (by positivity)
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  have hbig : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ C / m ≤ a / 2 := by
    have h1 : Tendsto (fun m : ℕ => C / (m : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, h1.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < a / 2))] with m h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hbig] with m hm
  refine lintegral_mono fun ω => measure_mono ?_
  rintro p ⟨-, hp⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm.1
  have h0 : 0 ≤ clockReal p m := ENNReal.toReal_nonneg
  have h1 : clockReal p m / m ≤ a / 2 := (div_le_div_of_nonneg_right (hp m) hmpos.le).trans hm.2
  change a / 2 ≤ |clockReal p m / m - a|
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- A configuration whose bounded clock events are null at some intensity has a good natural chain. -/
lemma goodChain_of_bdd {ν M : Measure (Euc d)} (hmb : IsMassBounded M ν) {N : Config (Euc d)} (hNG : N ∈ G) {Nε : ℝ} (hNεpos : 0 < Nε)
    (hnull' : ∀ C : ℕ, clockLaw (ENNReal.ofReal Nε • ν) (nuclei N) (BddClock (C : ℝ)) = 0) : GoodChain ν (nuclei N) := by
  classical
  set c := ENNReal.ofReal Nε with hc
  refine ⟨D.good N hNG, D.isWalkLaw hNG, ?_⟩
  have hgood := D.good N hNG
  set S := nuclei N with hS
  have hL := D.isWalkLaw hNG
  have := hL.prob
  have hae := D.aemeasurable_speed hNG (c • ν)
  have hE' : MeasurableSet (⋃ C : ℕ, BddClock (C : ℝ)) := MeasurableSet.iUnion fun C => measurableSet_bddClock _
  have hnull : clockLaw (c • ν) S (⋃ C : ℕ, BddClock (C : ℝ)) = 0 := measure_iUnion_null hnull'
  have hae2 : ∀ᵐ q ∂(walkTrajLaw S).prod expIid, (speedSeq (c • ν) S q.1, q.2) ∉ ⋃ C : ℕ, BddClock (C : ℝ) := by
    have h1 : ∀ᵐ p ∂clockLaw (c • ν) S, p ∉ ⋃ C : ℕ, BddClock (C : ℝ) := measure_eq_zero_iff_ae_notMem.1 hnull
    rw [clockLaw, map_prod_eq_of_aemeasurable hae expIid] at h1
    have hm : AEMeasurable (Prod.map (speedSeq (c • ν) S) id : (ℕ → Euc d) × (ℕ → ℝ) → _) ((walkTrajLaw S).prod expIid) :=
      (hae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
    exact (ae_map_iff hm hE'.compl).1 h1
  have hmem : ∀ᵐ q ∂(walkTrajLaw S).prod expIid, ∀ i, q.1 i ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae (hL.ae_mem hgood.countable hgood.root_mem.1 hgood.pi)
  have hepos : ∀ᵐ q ∂(walkTrajLaw S).prod expIid, ∀ j, 0 < q.2 j := Measure.quasiMeasurePreserving_snd.ae ae_expIid_pos
  filter_upwards [hae2, hmem, hepos] with q hq hqS hqe
  obtain ⟨x, e⟩ := q
  simp only at hq hqS hqe
  have hg : ∀ j, speedRatio ν S (x j) ≠ 0 ∧ speedRatio ν S (x j) ≠ ⊤ := fun j => speedRatio_ne hmb hgood (hqS j)
  set g : ℕ → ℝ≥0∞ := fun j => speedRatio ν S (x j) with hgdef
  have hgpos : ∀ j, 0 < (g j).toReal := fun j => ENNReal.toReal_pos (hg j).1 (hg j).2
  refine goodTimes_iff.2 ⟨by simp, fun n => ?_, fun C => ?_⟩
  · rw [jumpTimes_succ]
    refine lt_add_of_pos_right _ (Real.toNNReal_pos.2 ?_)
    exact mul_pos (mul_pos (by norm_num) (hgpos n)) (hqe n)
  · -- the scaled partial sums are unbounded
    have hfunE : (fun j => holdScale ν S (x j) * e j) = fun j => 2 * (g j).toReal * e j := rfl
    have hsp : speedSeq (c • ν) S x = fun j => c * g j := by
      funext j
      exact speedRatio_smul c ν S (x j)
    have hscale : ∀ n, clockReal (speedSeq (c • ν) S x, e) n = Nε * clockReal (g, e) n := by
      intro n
      have hmul : clockSum (speedSeq (c • ν) S x, e) n = c * clockSum (g, e) n := by
        simp only [clockSum, hsp, Finset.mul_sum, mul_assoc]
      rw [clockReal, hmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hNεpos.le]
      rfl
    have hfin : (speedSeq (c • ν) S x, e) ∈ FiniteClock := fun n =>
      ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (by
        rw [hsp]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg j).2) ENNReal.ofReal_ne_top
    have hnot : (speedSeq (c • ν) S x, e) ∉ BddClock ((⌈Nε * C⌉₊ : ℕ) : ℝ) := fun hmemB => hq (mem_iUnion.2 ⟨_, hmemB⟩)
    have hex : ∃ n, ((⌈Nε * C⌉₊ : ℕ) : ℝ) < clockReal (speedSeq (c • ν) S x, e) n := by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨hfin, hcon⟩
    obtain ⟨n, hn⟩ := hex
    refine ⟨n, ?_⟩
    rw [hfunE, ← NNReal.coe_le_coe, coe_jumpTimes_eq (fun j => (hg j).2) (fun j => (hqe j).le) n]
    have h1 : Nε * C < Nε * clockReal (g, e) n := by
      rw [← hscale n]
      exact (Nat.le_ceil _).trans_lt hn
    have h2 := lt_of_mul_lt_mul_left h1 hNεpos.le
    have h0 : 0 ≤ clockReal (g, e) n := ENNReal.toReal_nonneg
    push_cast
    linarith


/-- **Nonexplosion (T7 (In7)) and the good chain.** For almost every field, at intensity `ε⁻¹`, almost every configuration is good and has a nonexplosive natural chain. -/
theorem ae_ae_goodChain {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), N ∈ G ∧ GoodChain (gmc (alpha d γ) (h ω)) (nuclei N) := by
  classical
  have hγ := D.range
  have hN₁ : IsCoxGiven h (pts 1) (gmc γ) P := by
    have := hcox 1 one_pos
    rwa [poissonIntensity_one] at this
  set b := γ⁻¹ * Real.log ε⁻¹ with hb
  set Nε := ε ^ (-theta d γ) with hNε
  have hNεpos : 0 < Nε := Real.rpow_pos_of_pos hε _
  set c := ENNReal.ofReal Nε with hc
  have hk : Measurable fun f : DistRd d => pppLaw (poissonIntensity γ ε f) := D.measurable_pppLaw_smul _ ENNReal.ofReal_ne_top γ
  have hp : ∀ f : DistRd d, IsProbabilityMeasure (pppLaw (poissonIntensity γ ε f)) := fun f => D.pppLaw_prob _ ENNReal.ofReal_ne_top f γ
  let κ : Kernel (DistRd d) (Config (Euc d)) := ⟨fun f => pppLaw (poissonIntensity γ ε f), hk⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  -- the bounded events are null at every level, almost surely
  have hzero : ∀ C : ℕ, ∀ᵐ ω ∂P, ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), clockKer d γ G (addConst (h ω) b, N) (BddClock C) = 0 := by
    intro C
    have hE := measurableSet_bddClock (C : ℝ)
    have h1 : ∫⁻ ω, ∫⁻ N, clockKer d γ G (addConst (h ω) b, N) (BddClock C) ∂pppLaw (poissonIntensity γ ε (h ω)) ∂P = 0 := by
      rw [← D.lintegral_clockLaw_eq hε (hcox ε hε) hE, D.clockLaw_intensity hcox hE hε, D.lintegral_bddClock_eq_zero hN₁]
    have hg : Measurable fun p : DistRd d × Config (Euc d) => clockKer d γ G (addConst p.1 b, p.2) (BddClock C) :=
      (Measure.measurable_coe hE).comp (D.measurable_clockKer.comp (((measurable_addConst_left b).comp measurable_fst).prodMk measurable_snd))
    have hinner : Measurable fun f : DistRd d => ∫⁻ N, clockKer d γ G (addConst f b, N) (BddClock C) ∂κ f :=
      Measurable.lintegral_kernel_prod_right' (κ := κ) hg
    have h2 := (lintegral_eq_zero_iff (hinner.comp D.cone.measurable)).1 h1
    filter_upwards [h2] with ω hω
    have hgω : Measurable fun N : Config (Euc d) => clockKer d γ G (addConst (h ω) b, N) (BddClock C) :=
      hg.comp measurable_prodMk_left
    exact (lintegral_eq_zero_iff hgω).1 hω
  filter_upwards [ae_all_iff.2 hzero, D.good_full, D.ae_clockLaw_eq_ker hε, D.hmass] with ω hω hfull hker hmb
  have hGN : ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), N ∈ G :=
    measure_eq_zero_iff_ae_notMem.1 (hfull ε⁻¹ (inv_pos.2 hε)) |>.mono fun _ hN => not_not.1 hN
  filter_upwards [ae_all_iff.2 hω, hGN] with N hN hNG
  exact ⟨hNG, D.goodChain_of_bdd hmb hNG hNεpos fun C => by
    have h1 := hN C
    rwa [hker N hNG] at h1⟩
/-- The configurations of the family are almost surely good, with a nonexplosive natural chain. -/
theorem ae_goodChain_pts {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, pts ε ω ∈ G ∧ GoodChain (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω)) := by
  have hN₁ : IsCoxGiven h (pts 1) (gmc γ) P := by
    have := hcox 1 one_pos
    rwa [poissonIntensity_one] at this
  have hNεpos : 0 < ε ^ (-theta d γ) := Real.rpow_pos_of_pos hε _
  have hzero : ∀ C : ℕ, ∀ᵐ ω ∂P, clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ε ω)) (BddClock (C : ℝ)) = 0 := by
    intro C
    have hE := measurableSet_bddClock (C : ℝ)
    have h1 := D.clockLaw_intensity hcox hE hε
    rw [D.lintegral_bddClock_eq_zero hN₁] at h1
    exact (lintegral_eq_zero_iff' (D.aemeasurable_clockLaw hε (hcox ε hε) hE)).1 h1
  filter_upwards [ae_all_iff.2 hzero, D.ae_pts_mem hε (hcox ε hε), D.hmass] with ω h1 h2 h3
  exact ⟨h2, D.goodChain_of_bdd h3 h2 hNεpos h1⟩

end ConeData

end Cone

end GMCTilings
