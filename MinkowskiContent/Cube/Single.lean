import MinkowskiContent.Cube.Cubes
import MinkowskiContent.Endgame.Local

/-!
# Cube assembly (packet MA-6): individual cubes (13.6) (blueprint A §A13.6–A13.7)

* `ascount ρ D A ε = ∫ ρ(v) N_{vε}(A; D) dv` (ambient closed balls, centres anywhere);
* `exists_scount_eq_ascount` (**A13.6**, smoothed): for cubes of side `≥ L₁` in a compact `K`, internal and ambient
  smoothed counts agree for small `ε` (MA-5's `exists_internalCoverNum_tripleCube_eq`);
* `tendsto_ascount_cube` (**(13.6)**, deterministic core): if the translation averages over the boxes
  `Z₊ = cube (x₀ − 2η_k) (2η_k)` (roots of side `s + 2η_k`) and `Z₋ = cube x₀ (2η_k)` (side `s − 2η_k`) converge to
  `c ∫_{Z±} µ(cube z L±) dz` and `µ(∂C) = 0`, then `ε^Δ N̄_ε(C; D) → c µ(C)` for `C = cube x₀ s`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)

variable {d : ℕ}

/-- The ambient smoothed count `∫ ρ(v) N_{vε}(A; D) dv`. -/
def ascount (ρ : ℝ → ℝ) (D : ContMetric d) (A : Set (Rd d)) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (ρ v) * (coverNum D (v * ε) A : ℝ≥0∞)

theorem ascount_mono_set (ρ : ℝ → ℝ) (D : ContMetric d) {A B : Set (Rd d)} (h : A ⊆ B) (ε : ℝ) :
    ascount ρ D A ε ≤ ascount ρ D B ε :=
  lintegral_mono fun _ => mul_le_mul_right (ENat.toENNReal_le.2 (Endgame.coverNum_mono_set D _ h)) _

theorem exists_scount_eq_ascount {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {D : ContMetric d}
    (hD : D.IsLength) {K : Set (Rd d)} (hK : IsCompact K) {L₁ : ℝ} (hL₁ : 0 < L₁) :
    ∃ ε₁ > 0, ∀ (a : Fin d → ℝ) (s : ℝ), L₁ ≤ s → cube a s ⊆ K → ∀ ε, 0 ≤ ε → ε < ε₁ →
      scount ρ D a s ε = ascount ρ D (cube a s) ε := by
  obtain ⟨ε₀, hε₀, h⟩ := Endgame.exists_internalCoverNum_tripleCube_eq hD hK hL₁
  have hvu : 0 < vu := hρ.pos.trans_le hρ.le
  refine ⟨ε₀ / vu, div_pos hε₀ hvu, fun a s hs hsK ε hε hεε => ?_⟩
  unfold scount ascount
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ Icc vl vu
  · rw [tcount, h a s hs hsK]
    calc v * ε ≤ vu * ε := mul_le_mul_of_nonneg_right hv.2 hε
      _ < ε₀ := by rwa [lt_div_iff₀ hvu, mul_comm] at hεε
  · rw [hρ.eq_zero_of_notMem hv, ENNReal.ofReal_zero, zero_mul, zero_mul]

/-- The shrinking parameter `η_k = min(s, 1 − s) / (8(k + 1))`. -/
def etaK (s : ℝ) (k : ℕ) : ℝ := min s (1 - s) / (8 * ((k : ℝ) + 1))

theorem etaK_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (k : ℕ) : 0 < etaK s k := by
  unfold etaK; have : 0 < min s (1 - s) := lt_min hs (by linarith); positivity

theorem etaK_le {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (k : ℕ) : 8 * etaK s k ≤ min s (1 - s) := by
  unfold etaK
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have : 0 < min s (1 - s) := lt_min hs (by linarith)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

theorem etaK_anti (s : ℝ) (hs : 0 < s) (hs1 : s < 1) : Antitone (etaK s) := fun k k' hkk' => by
  unfold etaK
  have : 0 < min s (1 - s) := lt_min hs (by linarith)
  exact div_le_div_of_nonneg_left this.le (by positivity) (by gcongr)

theorem tendsto_etaK (s : ℝ) : Tendsto (etaK s) atTop (𝓝 0) := by
  unfold etaK
  have : Tendsto (fun k : ℕ => 8 * ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  exact tendsto_const_nhds.div_atTop this

/-- `⋂_k cube (x₀ − 2η_k) (s + 4η_k) = cube x₀ s`. -/
theorem iInter_cube_outer (x₀ : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ⋂ k, cube (fun i => x₀ i - 2 * etaK s k) (s + 4 * etaK s k) = cube x₀ s := by
  ext x
  simp only [mem_iInter, cube, mem_ofPred_eq]
  constructor
  · intro h i
    have h1 : Tendsto (fun k => x₀ i - 2 * etaK s k) atTop (𝓝 (x₀ i)) := by
      simpa using tendsto_const_nhds.sub ((tendsto_etaK s).const_mul 2)
    have h2 : Tendsto (fun k => x₀ i - 2 * etaK s k + (s + 4 * etaK s k)) atTop (𝓝 (x₀ i + s)) := by
      simpa using (tendsto_const_nhds.sub ((tendsto_etaK s).const_mul 2)).add
        (tendsto_const_nhds.add ((tendsto_etaK s).const_mul 4))
    exact ⟨le_of_tendsto' h1 fun k => (h k i).1, ge_of_tendsto' h2 fun k => (h k i).2⟩
  · intro h k i
    have := etaK_pos hs hs1 k
    constructor <;> linarith [(h i).1, (h i).2]

/-- `⋃_k cube (x₀ + 2η_k) (s − 4η_k) = openCube x₀ s`. -/
theorem iUnion_cube_inner (x₀ : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ⋃ k, cube (fun i => x₀ i + 2 * etaK s k) (s - 4 * etaK s k) = openCube x₀ s := by
  ext x
  simp only [mem_iUnion, cube, openCube, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩ i
    have := etaK_pos hs hs1 k
    constructor <;> linarith [(hk i).1, (hk i).2]
  · intro h
    -- a uniform gap
    obtain ⟨g, hg, hgi⟩ : ∃ g > 0, ∀ i, x₀ i + g ≤ x i ∧ x i ≤ x₀ i + s - g := by
      rcases isEmpty_or_nonempty (Fin d) with hd | hd
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      refine ⟨Finset.univ.inf' Finset.univ_nonempty fun i => min (x i - x₀ i) (x₀ i + s - x i), ?_, fun i => ?_⟩
      · rw [gt_iff_lt, Finset.lt_inf'_iff]
        intro i _; exact lt_min (by linarith [(h i).1]) (by linarith [(h i).2])
      · have := Finset.inf'_le (fun i => min (x i - x₀ i) (x₀ i + s - x i)) (Finset.mem_univ i)
        constructor <;> linarith [min_le_left (x i - x₀ i) (x₀ i + s - x i), min_le_right (x i - x₀ i) (x₀ i + s - x i)]
    obtain ⟨k, hk⟩ := ((tendsto_etaK s).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < g / 4))).exists
    refine ⟨k, fun i => ?_⟩
    constructor <;> linarith [(hgi i).1, (hgi i).2]

theorem tendsto_measure_outer (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] (x₀ : Fin d → ℝ) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) :
    Tendsto (fun k => μ (cube (fun i => x₀ i - 2 * etaK s k) (s + 4 * etaK s k))) atTop (𝓝 (μ (cube x₀ s))) := by
  rw [← iInter_cube_outer x₀ hs hs1]
  refine tendsto_measure_iInter_atTop (fun k => (Scale.isCompact_cube _ _).isClosed.measurableSet.nullMeasurableSet)
    (fun k k' hkk' => ?_) ⟨0, (Scale.isCompact_cube _ _).measure_lt_top.ne⟩
  have h := etaK_anti s hs hs1 hkk'
  intro x hx i
  constructor <;> linarith [(hx i).1, (hx i).2]

theorem tendsto_measure_inner (μ : Measure (Rd d)) (x₀ : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Tendsto (fun k => μ (cube (fun i => x₀ i + 2 * etaK s k) (s - 4 * etaK s k))) atTop (𝓝 (μ (openCube x₀ s))) := by
  rw [← iUnion_cube_inner x₀ hs hs1]
  refine tendsto_measure_iUnion_atTop fun k k' hkk' => ?_
  have h := etaK_anti s hs hs1 hkk'
  intro x hx i
  constructor <;> linarith [(hx i).1, (hx i).2]

/-- **(13.6), deterministic core**: the individual-cube limit from the two families of translation averages. -/
theorem tendsto_ascount_cube {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {D : ContMetric d}
    (hD : D.IsLength) {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {Δ c : ℝ} (x₀ : Fin d → ℝ) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hbd : μ (openCube x₀ s) = μ (cube x₀ s))
    (hup : ∀ k : ℕ, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) *
        ∫⁻ z in cube (fun i => x₀ i - 2 * etaK s k) (2 * etaK s k), scount ρ D (fun i => z i) (s + 2 * etaK s k) ε)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * ∫⁻ z in cube (fun i => x₀ i - 2 * etaK s k) (2 * etaK s k),
        μ (cube (fun i => z i) (s + 2 * etaK s k)))))
    (hlow : ∀ k : ℕ, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) *
        ∫⁻ z in cube x₀ (2 * etaK s k), scount ρ D (fun i => z i) (s - 2 * etaK s k) ε)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * ∫⁻ z in cube x₀ (2 * etaK s k),
        μ (cube (fun i => z i) (s - 2 * etaK s k))))) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount ρ D (cube x₀ s) ε) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal c * μ (cube x₀ s))) := by
  refine tendsto_order.2 ⟨fun A hA => ?_, fun B hB => ?_⟩
  · -- lower bound, inner cubes
    have hT := ENNReal.Tendsto.const_mul (tendsto_measure_inner μ x₀ hs hs1) (Or.inr (ENNReal.ofReal_ne_top (r := c)))
    rw [hbd] at hT
    obtain ⟨k, hk⟩ := (hT.eventually (lt_mem_nhds hA)).exists
    have hη := etaK_pos hs hs1 k
    have h8 := etaK_le hs hs1 k
    have h8a := min_le_left s (1 - s)
    set η := etaK s k
    have hZm : MeasurableSet (cube x₀ (2 * η)) := (Scale.isCompact_cube _ _).isClosed.measurableSet
    have hvol0 : volume (cube x₀ (2 * η)) ≠ 0 := by rw [volume_cube']; positivity
    have hvolT : volume (cube x₀ (2 * η)) ≠ ⊤ := volume_cube_ne_top _ _
    have hsub3 : ∀ z ∈ cube x₀ (2 * η), cube (fun i => z i) (s - 2 * η) ⊆ cube x₀ s := fun z hz y hy i => by
      constructor <;> linarith [(hz i).1, (hz i).2, (hy i).1, (hy i).2]
    have hsub4 : ∀ z ∈ cube x₀ (2 * η), cube (fun i => x₀ i + 2 * η) (s - 4 * η) ⊆ cube (fun i => z i) (s - 2 * η) :=
      fun z hz y hy i => by constructor <;> linarith [(hz i).1, (hz i).2, (hy i).1, (hy i).2]
    have hlimge : A * volume (cube x₀ (2 * η)) <
        ENNReal.ofReal c * ∫⁻ z in cube x₀ (2 * η), μ (cube (fun i => z i) (s - 2 * η)) :=
      calc A * volume (cube x₀ (2 * η))
          < ENNReal.ofReal c * μ (cube (fun i => x₀ i + 2 * η) (s - 4 * η)) * volume (cube x₀ (2 * η)) :=
            (ENNReal.mul_lt_mul_iff_left hvol0 hvolT).2 hk
        _ = ENNReal.ofReal c * ∫⁻ z in cube x₀ (2 * η), μ (cube (fun i => x₀ i + 2 * η) (s - 4 * η)) := by
            rw [setLIntegral_const, mul_assoc]
        _ ≤ ENNReal.ofReal c * ∫⁻ z in cube x₀ (2 * η), μ (cube (fun i => z i) (s - 2 * η)) :=
            mul_le_mul_right (setLIntegral_mono' hZm fun z hz => measure_mono (hsub4 z hz)) _
    obtain ⟨ε₁, hε₁, hEq⟩ := exists_scount_eq_ascount hρ hD (Scale.isCompact_cube x₀ s) (L₁ := s - 2 * η)
      (by linarith)
    filter_upwards [(hlow k).eventually (lt_mem_nhds hlimge), Ioo_mem_nhdsGT hε₁] with ε hε hε'
    have hle : ∫⁻ z in cube x₀ (2 * η), scount ρ D (fun i => z i) (s - 2 * η) ε ≤
        ascount ρ D (cube x₀ s) ε * volume (cube x₀ (2 * η)) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hZm fun z hz => ?_
      rw [hEq _ _ le_rfl (hsub3 z hz) ε hε'.1.le hε'.2]
      exact ascount_mono_set ρ D (hsub3 z hz) ε
    have : A * volume (cube x₀ (2 * η)) <
        ENNReal.ofReal (ε ^ Δ) * ascount ρ D (cube x₀ s) ε * volume (cube x₀ (2 * η)) :=
      hε.trans_le (by rw [mul_assoc]; exact mul_le_mul_right hle _)
    exact (ENNReal.mul_lt_mul_iff_left hvol0 hvolT).1 this
  · -- upper bound, outer cubes
    have hT := ENNReal.Tendsto.const_mul (tendsto_measure_outer μ x₀ hs hs1) (Or.inr (ENNReal.ofReal_ne_top (r := c)))
    obtain ⟨k, hk⟩ := (hT.eventually (gt_mem_nhds hB)).exists
    have hη := etaK_pos hs hs1 k
    have h8 := etaK_le hs hs1 k
    have h8b := min_le_right s (1 - s)
    set η := etaK s k
    have hZm : MeasurableSet (cube (fun i => x₀ i - 2 * η) (2 * η)) :=
      (Scale.isCompact_cube _ _).isClosed.measurableSet
    have hvol0 : volume (cube (fun i => x₀ i - 2 * η) (2 * η)) ≠ 0 := by rw [volume_cube']; positivity
    have hvolT : volume (cube (fun i => x₀ i - 2 * η) (2 * η)) ≠ ⊤ := volume_cube_ne_top _ _
    have hsub1 : ∀ z ∈ cube (fun i => x₀ i - 2 * η) (2 * η), cube x₀ s ⊆ cube (fun i => z i) (s + 2 * η) :=
      fun z hz y hy i => by constructor <;> linarith [(hz i).1, (hz i).2, (hy i).1, (hy i).2]
    have hsub2 : ∀ z ∈ cube (fun i => x₀ i - 2 * η) (2 * η),
        cube (fun i => z i) (s + 2 * η) ⊆ cube (fun i => x₀ i - 2 * η) (s + 4 * η) :=
      fun z hz y hy i => by constructor <;> linarith [(hz i).1, (hz i).2, (hy i).1, (hy i).2]
    have hlimle : ENNReal.ofReal c * ∫⁻ z in cube (fun i => x₀ i - 2 * η) (2 * η),
        μ (cube (fun i => z i) (s + 2 * η)) < B * volume (cube (fun i => x₀ i - 2 * η) (2 * η)) :=
      calc ENNReal.ofReal c * ∫⁻ z in cube (fun i => x₀ i - 2 * η) (2 * η), μ (cube (fun i => z i) (s + 2 * η))
          ≤ ENNReal.ofReal c * ∫⁻ z in cube (fun i => x₀ i - 2 * η) (2 * η),
              μ (cube (fun i => x₀ i - 2 * η) (s + 4 * η)) :=
            mul_le_mul_right (setLIntegral_mono' hZm fun z hz => measure_mono (hsub2 z hz)) _
        _ = ENNReal.ofReal c * μ (cube (fun i => x₀ i - 2 * η) (s + 4 * η)) *
              volume (cube (fun i => x₀ i - 2 * η) (2 * η)) := by rw [setLIntegral_const, mul_assoc]
        _ < B * volume (cube (fun i => x₀ i - 2 * η) (2 * η)) := (ENNReal.mul_lt_mul_iff_left hvol0 hvolT).2 hk
    obtain ⟨ε₁, hε₁, hEq⟩ := exists_scount_eq_ascount hρ hD (Scale.isCompact_cube (fun i => x₀ i - 2 * η)
      (s + 4 * η)) (L₁ := s + 2 * η) (by linarith)
    filter_upwards [(hup k).eventually (gt_mem_nhds hlimle), Ioo_mem_nhdsGT hε₁] with ε hε hε'
    have hle : ascount ρ D (cube x₀ s) ε * volume (cube (fun i => x₀ i - 2 * η) (2 * η)) ≤
        ∫⁻ z in cube (fun i => x₀ i - 2 * η) (2 * η), scount ρ D (fun i => z i) (s + 2 * η) ε := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hZm fun z hz => ?_
      rw [hEq _ _ le_rfl (hsub2 z hz) ε hε'.1.le hε'.2]
      exact ascount_mono_set ρ D (hsub1 z hz) ε
    have : ENNReal.ofReal (ε ^ Δ) * ascount ρ D (cube x₀ s) ε * volume (cube (fun i => x₀ i - 2 * η) (2 * η)) <
        B * volume (cube (fun i => x₀ i - 2 * η) (2 * η)) :=
      (by rw [mul_assoc]; exact mul_le_mul_right hle _ : _ ≤ _).trans_lt hε
    exact (ENNReal.mul_lt_mul_iff_left hvol0 hvolT).1 this

/-! ## Null boundaries and the a.s. statement for rational cubes -/

theorem volume_openCube (a : Fin d → ℝ) (s : ℝ) : volume (openCube a s) = ENNReal.ofReal s ^ d := by
  have e : openCube a s = (fun z : Rd d => z.ofLp) ⁻¹' (univ.pi fun i => Ioo (a i) (a i + s)) := by
    ext z; simp only [openCube, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, mem_Ioo, true_imp_iff]
  rw [e, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp

theorem measurableSet_openCube (a : Fin d → ℝ) (s : ℝ) : MeasurableSet (openCube a s) :=
  (Scale.isOpen_openCube a s).measurableSet

theorem volume_cube_diff_openCube (a : Fin d → ℝ) (s : ℝ) : volume (cube a s \ openCube a s) = 0 := by
  rw [measure_sdiff (fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩) (measurableSet_openCube a s).nullMeasurableSet
    (by rw [volume_openCube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top), volume_cube', volume_openCube,
    tsub_self]

theorem measure_openCube_eq_of_null {μ : Measure (Rd d)} {a : Fin d → ℝ} {s : ℝ}
    (h : μ (cube a s \ openCube a s) = 0) : μ (openCube a s) = μ (cube a s) := by
  refine le_antisymm (measure_mono fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩) ?_
  calc μ (cube a s) ≤ μ (openCube a s ∪ (cube a s \ openCube a s)) := measure_mono fun x hx => by
        by_cases h' : x ∈ openCube a s
        · exact Or.inl h'
        · exact Or.inr ⟨hx, h'⟩
    _ ≤ μ (openCube a s) + μ (cube a s \ openCube a s) := measure_union_le _ _
    _ = μ (openCube a s) := by rw [h, add_zero]

section Prob

variable [NeZero d] {ξ Q γ δ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : HigherDimLFPP.WN d → Ω → ℝ}

open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Chaos (IsParam chaosMeasure)

/-- **(13.6)**: a.s., for every cube with rational corner and rational side `s ∈ (0, 1)`,
`ε^Δ N̄_ε(C; D_X) → c_ρ M_X(C)` (ambient smoothed counts). -/
theorem ae_tendsto_ascount_ratCube (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (hp : IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m)
    (hOcc : BOccStatement d γ δ Q (profR d)) (hToll : BTollStatement d ξ γ D m) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : IsRadDensity ρ vl vu) :
    ∀ᵐ ω ∂P, ∀ (x₀ : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
      Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
          ascount ρ (D (fieldX P W ω)) (cube (fun i => (x₀ i : ℝ)) (s : ℝ)) ε) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (cRho ξ γ δ D ρ m) * chaosMeasure P W γ ω (cube (fun i => (x₀ i : ℝ)) (s : ℝ)))) := by
  refine ae_all_iff.2 fun x₀ => ae_all_iff.2 fun s => ?_
  by_cases h : 0 < s ∧ s < 1
  · have hs : (0 : ℝ) < s := by exact_mod_cast h.1
    have hs1 : (s : ℝ) < 1 := by exact_mod_cast h.2
    have hη := etaK_pos hs hs1
    have h8 := etaK_le hs hs1
    have hmin1 := min_le_left (s : ℝ) (1 - s)
    have hmin2 := min_le_right (s : ℝ) (1 - s)
    have hup := ae_all_iff.2 fun k : ℕ => ae_tendsto_average hd hξ hD hW hp hm hOcc hToll hρ
      (L := (s : ℝ) + 2 * etaK s k) (by linarith [hη k]) (by linarith [hη k, h8 k])
      (fun i => (x₀ i : ℝ) - 2 * etaK s k) (η := 2 * etaK s k) (by linarith [hη k]) (by linarith [hη k, h8 k])
    have hlow := ae_all_iff.2 fun k : ℕ => ae_tendsto_average hd hξ hD hW hp hm hOcc hToll hρ
      (L := (s : ℝ) - 2 * etaK s k) (by linarith [hη k, h8 k]) (by linarith [hη k, h8 k])
      (fun i => (x₀ i : ℝ)) (η := 2 * etaK s k) (by linarith [hη k]) (by linarith [hη k, h8 k])
    have hbd := Chaos.ae_chaosMeasure_null (γ := γ) hW hp
      ((Scale.isCompact_cube (fun i => (x₀ i : ℝ)) (s : ℝ)).isClosed.measurableSet.diff
        (measurableSet_openCube _ _)) (volume_cube_diff_openCube _ _)
    filter_upwards [Field.ae_isLength_fieldX hD hW, hup, hlow, hbd] with ω hlen hupω hlowω hbdω _ _
    exact tendsto_ascount_cube hρ hlen _ hs hs1 (measure_openCube_eq_of_null hbdω) hupω hlowω
  · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ h

end Prob

end MinkowskiContent.Cube
