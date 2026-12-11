import MinkowskiContent.Cube.Average

/-!
# Cube assembly (packet MA-6): the averaged limit (13.5) (blueprint A §A13.5)

`integral_vbar_eq_tsum`: on the a.s. events of `Average.lean`, for every `j`,
`∫_{Z₀} V̄_{ε_j}(cube z L) dz = Σ_n e^{d t_n} ∫ w_n(x) φ_ρ(Q t_n − X_{t_n}(x) − √j, g_{t_n,x}, Z_n(x)) dx`
(telescope (13.1), Fubini with the absolute bound B-OCC (i), translation (13.3), scaling (13.4)).

`ae_tendsto_vbar_seq` (**(13.5) along `ε_j = e^{−ξ√j}`**): a.s.
`e^{−γ√j} ∫_{Z₀} V̄_{ε_j}(cube z L) dz → c_ρ ∫ w dM_X` (B-OCC (ii) on `E_{a}(K)`, (10.5), B-BARRIER).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (prof)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Chaos (IsParam barrier harmLim chaosMeasure)
open MinkowskiContent.Filtration (height)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## The weight `w` as a volume -/

theorem ofReal_max_zero (y : ℝ) : ENNReal.ofReal (max y 0) = ENNReal.ofReal y := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

theorem volume_setOf_mem_cube (L : ℝ) (b : Fin d → ℝ) (η : ℝ) (x : Rd d) :
    volume {z : Rd d | z ∈ cube b η ∧ x ∈ cube (fun i => z i) L} = ENNReal.ofReal (wlim L b η x) := by
  have e : {z : Rd d | z ∈ cube b η ∧ x ∈ cube (fun i => z i) L} = (fun z : Rd d => z.ofLp) ⁻¹'
      (univ.pi fun i => Icc (max (b i) (x i - L)) (min (b i + η) (x i))) := by
    ext z
    simp only [cube, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, mem_Icc, true_imp_iff, max_le_iff,
      le_min_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨⟨(h1 i).1, by linarith [(h2 i).2]⟩, (h1 i).2, (h2 i).1⟩
    · intro h
      exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).2.2, by linarith [(h i).1.2]⟩⟩
  rw [e, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet,
    Set.pi_univ_Icc (fun i => max (b i) (x i - L)) (fun i => min (b i + η) (x i)), Real.volume_Icc_pi, wlim,
    ENNReal.ofReal_prod_of_nonneg fun i _ => le_max_right _ _]
  simp only [ofReal_max_zero]

theorem measurableSet_cube_pair (L : ℝ) (b : Fin d → ℝ) (η : ℝ) :
    MeasurableSet {p : Rd d × Rd d | p.2 ∈ cube b η ∧ p.1 ∈ cube (fun i => p.2 i) L} := by
  have hc : ∀ i : Fin d, Continuous fun x : Rd d => x i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  have e : {p : Rd d × Rd d | p.2 ∈ cube b η ∧ p.1 ∈ cube (fun i => p.2 i) L} =
      ⋂ i, ({p : Rd d × Rd d | b i ≤ p.2 i} ∩ {p | p.2 i ≤ b i + η}) ∩
        ({p | p.2 i ≤ p.1 i} ∩ {p | p.1 i ≤ p.2 i + L}) := by
    ext p
    simp only [cube, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [e]
  refine IsClosed.measurableSet (isClosed_iInter fun i => ?_)
  have h1 : Continuous fun p : Rd d × Rd d => p.2 i := (hc i).comp continuous_snd
  have h2 : Continuous fun p : Rd d × Rd d => p.1 i := (hc i).comp continuous_fst
  exact ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)).inter
    ((isClosed_le h1 h2).inter (isClosed_le h2 (h1.add continuous_const)))

/-- `∫ w dµ = ∫_{Z₀} µ(cube z L) dz` (Tonelli). -/
theorem lintegral_wlim_eq (μ : Measure (Rd d)) [SFinite μ] (L : ℝ) (b : Fin d → ℝ) (η : ℝ) :
    ∫⁻ x, ENNReal.ofReal (wlim L b η x) ∂μ = ∫⁻ z in cube b η, μ (cube (fun i => z i) L) := by
  have hS := measurableSet_cube_pair (d := d) L b η
  have hZ : MeasurableSet (cube b η) := (Scale.isCompact_cube b η).isClosed.measurableSet
  let S : Set (Rd d × Rd d) := {p | p.2 ∈ cube b η ∧ p.1 ∈ cube (fun i => p.2 i) L}
  calc ∫⁻ x, ENNReal.ofReal (wlim L b η x) ∂μ
      = ∫⁻ x, (∫⁻ z, S.indicator 1 (x, z)) ∂μ := by
        refine lintegral_congr fun x => ?_
        have hmeas : MeasurableSet {z : Rd d | z ∈ cube b η ∧ x ∈ cube (fun i => z i) L} :=
          measurable_prodMk_left hS
        rw [← volume_setOf_mem_cube, ← lintegral_indicator_one hmeas]
        refine lintegral_congr fun z => ?_
        by_cases hzx : (x, z) ∈ S
        · rw [indicator_of_mem hzx, indicator_of_mem (show z ∈ {z : Rd d | z ∈ cube b η ∧ x ∈ cube (fun i => z i) L}
            from hzx)]; rfl
        · rw [indicator_of_notMem hzx, indicator_of_notMem (show z ∉ {z : Rd d | z ∈ cube b η ∧
            x ∈ cube (fun i => z i) L} from hzx)]
    _ = ∫⁻ z, (∫⁻ x, S.indicator 1 (x, z) ∂μ) :=
        lintegral_lintegral_swap (f := fun x z => S.indicator (1 : Rd d × Rd d → ℝ≥0∞) (x, z))
          (measurable_one.indicator hS).aemeasurable
    _ = ∫⁻ z, (cube b η).indicator (fun z => μ (cube (fun i => z i) L)) z := by
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ cube b η
        · rw [indicator_of_mem hz, ← lintegral_indicator_one ((Scale.isCompact_cube _ L).isClosed.measurableSet)]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ cube (fun i => z i) L
          · rw [indicator_of_mem hx, indicator_of_mem (show (x, z) ∈ S from ⟨hz, hx⟩)]; rfl
          · rw [indicator_of_notMem hx, indicator_of_notMem (show (x, z) ∉ S from fun h => hx h.2)]
        · rw [indicator_of_notMem hz]
          refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
          show S.indicator 1 (x, z) = 0
          rw [indicator_of_notMem (show (x, z) ∉ S from fun h => hz h.1)]
    _ = ∫⁻ z in cube b η, μ (cube (fun i => z i) L) := lintegral_indicator hZ _

/-! ## The identity chain -/

theorem indicator_one_ennreal {α : Type*} (s : Set α) (y : α) :
    s.indicator (1 : α → ℝ≥0∞) y = ENNReal.ofReal (s.indicator (1 : α → ℝ) y) := by
  by_cases h : y ∈ s <;> simp [h]

theorem sum_indicator_eq_exp_mul_wn {m : ℕ} (hm : 0 < m) {L : ℝ} (hL : 0 < L) (b : Fin d → ℝ) (η : ℝ) (n : ℕ)
    (x : Rd d) : ∑ κ ∈ descIdx d m n, (cube b η).indicator (1 : Rd d → ℝ) (x - latPt (L / m ^ n) κ) =
      Real.exp (d * (-Real.log L + n * Real.log m)) * wn m L b η n x := by
  unfold wn
  have h1 : Real.exp (d * (-Real.log L + n * Real.log m)) * (L / (m : ℝ) ^ n) ^ d = 1 := by
    rw [← exp_neg_tgrid hL hm n, ← Real.exp_nat_mul, ← Real.exp_add, tgrid]
    ring_nf
    exact Real.exp_zero
  rw [← mul_assoc, h1, one_mul]


section Chain

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `Φ_{n,j}(x) = φ_ρ(Q t_n − X_{t_n}(x) − √j, g_{t_n,x}, Z_n(x))`. -/
def phiN (P : Measure Ω) (W : WN d → Ω → ℝ) (D : DistRd d → ContMetric d) (ρ : ℝ → ℝ) (ξ Q : ℝ) (m : ℕ)
    (L : ℝ) (n j : ℕ) (x : Rd d) (ω : Ω) : ℝ :=
  phiRho ξ m (Q * (-Real.log L + n * Real.log m) - bandField P W (-Real.log L + n * Real.log m) x ω - Real.sqrt j)
    (prof P W (profR d) (-Real.log L + n * Real.log m) x ω) (fineMark P W D ρ m (-Real.log L) (Real.log m) n x ω)

/-- **The identity chain** (13.1) + (13.3) + (13.4): for a fixed `ω` in the good events and every `j`,
`∫_{Z₀} V̄_{ε_j}(cube z L) dz = Σ_n e^{d t_n} ∫ w_n Φ_{n,j}`. -/
theorem integral_vbar_eq_tsum {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 0 < m)
    {L : ℝ} (hL : 0 < L) (b : Fin d → ℝ) (η : ℝ) {ω : Ω} {SB : Ω × (Fin d → ℝ) × ℝ × ℝ → ℝ≥0∞}
    (hSB : Measurable SB)
    (hSBω : ∀ (a : Fin d → ℝ) (s ε : ℝ), 0 < s → scount ρ (D (fieldX P W ω)) a s ε = SB (ω, a, s, ε))
    (hsc : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ j : ℕ,
      chiBar ρ m (D (fieldX P W ω)) (fun i => x i) (L / m ^ n) (Real.exp (-(ξ * Real.sqrt j))) =
        phiN P W D ρ ξ Q m L n j x ω)
    (htel : ∀ᵐ z ∂(volume : Measure (Rd d)), Tendsto (fun n => ⨆ κ : descIdx d m n,
      diamIn (D (fieldX P W ω)) (tripleCube (descCorner (fun i => z i) L m n κ) (L / m ^ n))
        (cube (descCorner (fun i => z i) L m n κ) (L / m ^ n))) atTop (𝓝 0))
    (j : ℕ)
    (hfin : ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log L + n * Real.log m)) * |wn m L b η n x| *
      |phiN P W D ρ ξ Q m L n j x ω|) < ⊤) :
    Integrable (fun z : Rd d => vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j))))
        (volume.restrict (cube b η)) ∧
      ∫ z in cube b η, vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j))) =
        ∑' n : ℕ, Real.exp (d * (-Real.log L + n * Real.log m)) *
          ∫ x, wn m L b η n x * phiN P W D ρ ξ Q m L n j x ω := by
  have hε0 : 0 < Real.exp (-(ξ * Real.sqrt j)) := Real.exp_pos _
  have hc : Measurable fun x : Rd d => (fun i => x i : Fin d → ℝ) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  let G : ℕ → Rd d → ℝ := fun n x =>
    chiBar ρ m (D (fieldX P W ω)) (fun i => x i) (L / m ^ n) (Real.exp (-(ξ * Real.sqrt j)))
  have hGm : ∀ n, Measurable (G n) := fun n => by
    have e : G n = fun x => chiBarB SB m ω (fun i => x i) (L / m ^ n) (Real.exp (-(ξ * Real.sqrt j))) :=
      funext fun x => chiBar_eq_chiBarB hm hSBω _ (by positivity) _
    rw [e]
    exact (measurable_chiBarB hSB m _ _).comp (measurable_const.prodMk hc)
  let f : ℕ → Rd d → ℝ := fun n z => ∑ κ ∈ descIdx d m n, G n (z + latPt (L / m ^ n) κ)
  have hfm : ∀ n, Measurable (f n) := fun n =>
    Finset.measurable_sum _ fun κ _ => (hGm n).comp (measurable_add_const _)
  have hsum : ∀ᵐ z ∂(volume : Measure (Rd d)),
      HasSum (fun n => f n z) (vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j)))) := by
    filter_upwards [htel] with z hz
    have h := hasSum_chiBar_desc hρ hm (D (fieldX P W ω)) (fun i => z i) hL hε0 hz
    convert h using 2 with n
    simp only [f, G, descCorner_eq_latPt]
  have hGΦ : ∀ n, G n =ᵐ[volume] fun x => phiN P W D ρ ξ Q m L n j x ω := fun n =>
    (hsc n).mono fun x hx => hx j
  have hI : ∀ n, ∫⁻ x, ∑ κ ∈ descIdx d m n, (cube b η).indicator 1 (x - latPt (L / m ^ n) κ) * ‖G n x‖ₑ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log L + n * Real.log m)) * |wn m L b η n x| *
        |phiN P W D ρ ξ Q m L n j x ω|) := fun n => by
    refine lintegral_congr_ae ((hGΦ n).mono fun x hx => ?_)
    simp only at hx
    show ∑ κ ∈ descIdx d m n, (cube b η).indicator 1 (x - latPt (L / m ^ n) κ) * ‖G n x‖ₑ = _
    rw [hx, ← Finset.sum_mul]
    simp only [indicator_one_ennreal]
    have hnn : ∀ κ ∈ descIdx d m n, 0 ≤ (cube b η).indicator (1 : Rd d → ℝ) (x - latPt (L / m ^ n) κ) :=
      fun κ _ => by by_cases h : x - latPt (L / m ^ n) κ ∈ cube b η <;> simp [h]
    rw [← ENNReal.ofReal_sum_of_nonneg hnn,
      sum_indicator_eq_exp_mul_wn hm hL, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul
        (mul_nonneg (Real.exp_pos _).le (wn_nonneg m hL.le b η n x)), abs_of_nonneg (wn_nonneg m hL.le b η n x)]
  have hlint : ∀ n, ∫⁻ z in cube b η, ‖f n z‖ₑ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log L + n * Real.log m)) *
      |wn m L b η n x| * |phiN P W D ρ ξ Q m L n j x ω|) := fun n => by
    calc ∫⁻ z in cube b η, ‖f n z‖ₑ ≤ ∫⁻ z in cube b η, ∑ κ ∈ descIdx d m n, ‖G n (z + latPt (L / m ^ n) κ)‖ₑ :=
          lintegral_mono fun z => enorm_sum_le _ _
      _ = ∫⁻ x, ∑ κ ∈ descIdx d m n, (cube b η).indicator 1 (x - latPt (L / m ^ n) κ) * ‖G n x‖ₑ :=
          lintegral_sum_desc_eq b η _ _ (hGm n).enorm
      _ = _ := hI n
  have htsum : ∑' n, ∫⁻ z in cube b η, ‖f n z‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.ne (ENNReal.tsum_le_tsum hlint)
  have h1 : ∫ z in cube b η, vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j))) =
      ∫ z in cube b η, ∑' n, f n z :=
    integral_congr_ae (ae_restrict_of_ae (hsum.mono fun z hz => hz.tsum_eq.symm))
  have hvm : Measurable fun z : Rd d =>
      vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j))) := by
    have e : (fun z : Rd d => vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j)))) =
        fun z => (SB (ω, fun i => z i, L, Real.exp (-(ξ * Real.sqrt j)))).toReal - 1 :=
      funext fun z => by rw [vbar, hSBω _ _ _ hL]
    rw [e]
    exact ((hSB.comp (measurable_const.prodMk (hc.prodMk measurable_const))).ennreal_toReal).sub_const _
  have hint : Integrable (fun z : Rd d => vbar ρ (D (fieldX P W ω)) (fun i => z i) L
      (Real.exp (-(ξ * Real.sqrt j)))) (volume.restrict (cube b η)) := by
    refine ⟨hvm.aestronglyMeasurable, ?_⟩
    show ∫⁻ z in cube b η, ‖vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j)))‖ₑ < ⊤
    calc ∫⁻ z in cube b η, ‖vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j)))‖ₑ
        = ∫⁻ z in cube b η, ‖∑' n, f n z‖ₑ :=
          lintegral_congr_ae (ae_restrict_of_ae (hsum.mono fun z hz => by
            show ‖vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j)))‖ₑ = ‖∑' n, f n z‖ₑ
            rw [hz.tsum_eq]))
      _ ≤ ∫⁻ z in cube b η, ∑' n, ‖f n z‖ₑ := lintegral_mono fun z => enorm_tsum_le_tsum_enorm
      _ = ∑' n, ∫⁻ z in cube b η, ‖f n z‖ₑ := lintegral_tsum fun n => (hfm n).enorm.aemeasurable
      _ < ⊤ := htsum.lt_top
  refine ⟨hint, ?_⟩
  rw [h1, integral_tsum (fun n => (hfm n).aestronglyMeasurable) htsum]
  refine tsum_congr fun n => ?_
  have hfin_n : ∫⁻ x, ∑ κ ∈ descIdx d m n, (cube b η).indicator 1 (x - latPt (L / m ^ n) κ) * ‖G n x‖ₑ < ⊤ := by
    rw [hI n]
    exact lt_of_le_of_lt (ENNReal.le_tsum (f := fun n : ℕ => ∫⁻ x, ENNReal.ofReal
      (Real.exp (d * (-Real.log L + n * Real.log m)) * |wn m L b η n x| * |phiN P W D ρ ξ Q m L n j x ω|)) n) hfin
  rw [integral_sum_desc_eq b η _ _ (hGm n) hfin_n, ← integral_const_mul]
  refine integral_congr_ae ((hGΦ n).mono fun x hx => ?_)
  simp only at hx
  show (∑ κ ∈ descIdx d m n, (cube b η).indicator (1 : Rd d → ℝ) (x - latPt (L / m ^ n) κ)) * G n x = _
  rw [hx, sum_indicator_eq_exp_mul_wn hm hL]
  ring

end Chain

section Main

variable [NeZero d] {ξ Q γ δ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

omit [NeZero d] in
theorem height_sub_eq (a t : ℝ) (x : Rd d) (ω : Ω) (j : ℕ) :
    height P W Q a t x ω - (Real.sqrt j + a) = Q * t - bandField P W t x ω - Real.sqrt j := by
  unfold height; ring

theorem tendsto_div_pow_atTop {L : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ => L / (m : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < m)))

/-- **(13.5) along `ε_j = e^{−ξ√j}`**: a.s. `e^{−γ√j} ∫_{Z₀} V̄_{ε_j}(cube z L) dz → c_ρ ∫ w dM_X`. -/
theorem ae_tendsto_vbar_seq (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (hp : IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m) (hOcc : BOccStatement d γ δ Q (profR d))
    (hToll : BTollStatement d ξ γ D m) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (b : Fin d → ℝ) {η : ℝ} (_hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᵐ ω ∂P, (∀ j : ℕ, Integrable (fun z : Rd d => vbar ρ (D (fieldX P W ω)) (fun i => z i) L
        (Real.exp (-(ξ * Real.sqrt j)))) (volume.restrict (cube b η))) ∧
      Tendsto (fun j : ℕ => Real.exp (-(γ * Real.sqrt j)) *
        ∫ z in cube b η, vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j))))
      atTop (𝓝 (cRho ξ γ δ D ρ m * ∫ x, wlim L b η x ∂(chaosMeasure P W γ ω))) := by
  have := hW.isProbabilityMeasure
  have hm0 : 0 < m := by omega
  have ht₀ : 0 ≤ -Real.log L := by have := Real.log_nonpos hL.le hL1; linarith
  have hℓ : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hmk := isLocalMarks_fineMark hD hW hρ.measurable hm0 ht₀ hℓ.le
  obtain ⟨η', κ', C, p, hη', hκ', hC, hp1, hφ1, hφp⟩ := hToll ρ vl vu hρ
  have hK : IsCompact (cube b (η + L)) := Scale.isCompact_cube _ _
  have hwm := (continuous_wlim (d := d) L b η).measurable
  have hw1 : ∀ x, |wlim L b η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (wlim_nonneg L b η x)]; exact wlim_le_one L b hη1 x
  have hws1 : ∀ n x, |wn m L b η n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (wn_nonneg m hL.le b η n x)]; exact wn_le_one hm0 hL.le hL1 b η n x
  have hwK : ∀ x ∉ cube b (η + L), wlim L b η x = 0 := fun x hx => wlim_eq_zero hx
  have hwsK : ∀ n, ∀ x ∉ cube b (η + L), wn m L b η n x = 0 := fun n x hx => wn_eq_zero hL.le n hx hm0
  have hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |wn m L b η n x - wlim L b η x| ≤ ε := by
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => (d : ℝ) * (2 * (L / (m : ℝ) ^ n))) atTop (𝓝 0) := by
      simpa using ((tendsto_div_pow_atTop (L := L) hm).const_mul 2).const_mul (d : ℝ)
    filter_upwards [h0.eventually (Iic_mem_nhds hε)] with n hn x
    exact (abs_wn_sub_wlim_le hm0 hL hL1 b η n x).trans hn
  have hocc := fun a : ℕ => hOcc hp profR_pos P W hW (markLaw D ρ m)
    (fineMark P W D ρ m (-Real.log L) (Real.log m)) (profR d + 2) (-Real.log L) (Real.log m)
    (by linarith [profR_pos (d := d)]) ht₀ hℓ hmk (phiRho ξ m) η' κ' C p hη' hκ' hC hp1 hφ1 hφp
    ((a : ℝ) + 1) ((a : ℝ) + 1) (by positivity) (cube b (η + L)) hK (wlim L b η) (wn m L b η) 1 hwm
    (measurable_wn m L b η) hw1 hws1 hwK hwsK hconv
  obtain ⟨SB, hSB, hSBae⟩ := exists_measurable_scount hD hW hρ.measurable
  have hsc := ae_ae_chiBar_eq_phiRho hD hW hρ hm0 hL hL1
  have htel := ae_ae_tendsto_diam_desc hd hξ hD hW hp hm hL hL1
  have hi := (hocc 0).1
  have hii := ae_all_iff.2 fun a : ℕ => (hocc a).2
  have hcc : HasCompactSupport (wlim L b η) := HasCompactSupport.intro hK hwK
  have htsK : tsupport (wlim L b η) ⊆ cube b (η + L) :=
    closure_minimal (Function.support_subset_iff'.2 hwK) hK.isClosed
  have h105 := ae_all_iff.2 fun a : ℕ => Chaos.ae_integral_chaosMeasure_eq (P := P) hW hp
    (by positivity : (0 : ℝ) < (a : ℝ) + 1) hK (continuous_wlim L b η) hcc htsK
  have hbar : ∀ᵐ ω ∂P, ω ∈ ⋃ a : ℕ, barrier P W Q a (cube b (η + L)) :=
    Chaos.measure_compl_iUnion_barrier hW hp hK
  filter_upwards [hSBae, hsc, htel, hi, hii, h105, hbar] with ω hSBω hscω htelω hiω hiiω h105ω hbarω
  obtain ⟨a, ha⟩ := mem_iUnion.1 hbarω
  have ha' : ω ∈ barrier P W Q ((a : ℝ) + 1) (cube b (η + L)) := Chaos.barrier_mono (by linarith) subset_rfl ha
  have hfin : ∀ j : ℕ, ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log L + n * Real.log m)) *
      |wn m L b η n x| * |phiN P W D ρ ξ Q m L n j x ω|) < ⊤ := fun j => by
    have h := hiω j
    simp only [height_sub_eq] at h
    exact h
  have key := fun j : ℕ => integral_vbar_eq_tsum (W := W) (Q := Q) hρ hm0 hL b η hSB hSBω hscω htelω j (hfin j)
  refine ⟨fun j => (key j).1, ?_⟩
  have hlim := hiiω a ha'
  simp only [height_sub_eq] at hlim
  have hlim2 := hlim.const_mul (Real.exp (γ * ((a : ℝ) + 1)))
  have hδ : δ ≠ 0 := hp.δ_pos.ne'
  convert hlim2 using 1
  · funext j
    rw [(key j).2, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [h105ω a ha', cRho]
    field_simp

end Main

end MinkowskiContent.Cube
