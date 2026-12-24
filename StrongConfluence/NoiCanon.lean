import StrongConfluence.NoiDefs
import NonposCharge.Proofs.S10LimB
import NonposCharge.Proofs.S10LocH
import NonposCharge.Proofs.S16Rea
import NonposCharge.Proofs.S02CM

/-!
# The noise set-up: one probability space with a white noise on which every shift is a map

`Ω₀ = ℕ → ℝ` (standard Borel), `P₀ d` = the law of the values of a white noise at a dense sequence of `L²(ℝ × ℝ^d)`, `W₀ d v` = a function of these values. The shift by `u` adds `⟨u_n, u⟩` to the `n`-th coordinate; it is a measurable map
`shiftMap u : Ω₀ → Ω₀`, and `isShift : IsShift S u (shiftMap u)` for every `u ∈ L²` and every setup `S` on this space with the noise `W₀`. `canon K` is such a setup.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.S10Lim
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Noi

variable {d : ℕ}

/-- `S10Lim.exists_coords` (NonposCharge/Proofs/S10LimA.lean), same proof, with the convergence `u_{N v k} → v` in the conclusion. -/
theorem exists_coords' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∃ (u : ℕ → WhiteNoiseIndex d) (N : WhiteNoiseIndex d → ℕ → ℕ),
      ∀ v, Tendsto (fun k => u (N v k)) atTop (𝓝 v) ∧ ∀ᵐ ω ∂P, Tendsto (fun k => W (u (N v k)) ω) atTop (𝓝 (W v ω)) := by
  have := hW.isProbabilityMeasure
  have : SeparableSpace (WhiteNoiseIndex d) := HigherDimLFPP.instSeparableWN d
  let u := denseSeq (WhiteNoiseIndex d)
  have key : ∀ v, ∃ N : ℕ → ℕ, Tendsto (fun k => u (N k)) atTop (𝓝 v) ∧ ∀ᵐ ω ∂P, Tendsto (fun k => W (u (N k)) ω) atTop (𝓝 (W v ω)) := fun v => by
    obtain ⟨x, hx, hxv⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeq (WhiteNoiseIndex d) v)
    choose n hn using hx
    have hun : Tendsto (fun k => u (n k)) atTop (𝓝 v) := by simpa only [u, hn] using hxv
    have hu : Tendsto (fun k => ‖u (n k) - v‖ ^ 2) atTop (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hun).pow 2
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h1
    have hlim : TendstoInMeasure P (fun k => W (u (n k))) atTop (W v) := by
      refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
      have hb : ∀ k, P {ω | ε ≤ ‖W (u (n k)) ω - W v ω‖} ≤ ENNReal.ofReal (‖u (n k) - v‖ ^ 2 / ε ^ 2) := fun k => by
        have h1 := meas_ge_le_variance_div_sq (hW.memLp (u (n k) - v) 2 ENNReal.ofNat_ne_top) hε
        rw [hW.variance_eq, hW.integral_eq_zero] at h1
        refine le_trans (measure_mono_ae ?_) h1
        filter_upwards [hW.sub_ae (u (n k)) v] with ω hω h2
        rw [sub_zero, hω]; exact h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hb
      have h2 := ENNReal.tendsto_ofReal (hu.div_const (ε ^ 2))
      rwa [zero_div, ENNReal.ofReal_zero] at h2
    obtain ⟨ns, hm, hns⟩ := hlim.exists_seq_tendsto_ae
    exact ⟨fun k => n (ns k), hun.comp hm.tendsto_atTop, hns⟩
  choose N hN using key
  exact ⟨u, N, hN⟩

/-! ### The space -/

variable (d) in
theorem exists_data : ∃ (W : WhiteNoiseIndex d → (ℕ → ℝ) → ℝ) (u : ℕ → WhiteNoiseIndex d) (N : WhiteNoiseIndex d → ℕ → ℕ), IsWhiteNoise LQGDimension.ExistAsm.stdP W ∧
    ∀ v, Tendsto (fun k => u (N v k)) atTop (𝓝 v) ∧ ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP, Tendsto (fun k => W (u (N v k)) ω) atTop (𝓝 (W v ω)) := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨u, N, h⟩ := exists_coords' hW
  exact ⟨W, u, N, hW, h⟩

/-- an auxiliary white noise -/
def auxW (d : ℕ) : WhiteNoiseIndex d → (ℕ → ℝ) → ℝ := (exists_data d).choose
/-- the dense sequence -/
def seq (d : ℕ) : ℕ → WhiteNoiseIndex d := (exists_data d).choose_spec.choose
/-- the indices with `seq (idx v k) → v` -/
def idx (d : ℕ) : WhiteNoiseIndex d → ℕ → ℕ := (exists_data d).choose_spec.choose_spec.choose

theorem auxW_noise (d : ℕ) : IsWhiteNoise LQGDimension.ExistAsm.stdP (auxW d) := (exists_data d).choose_spec.choose_spec.choose_spec.1
theorem seq_tendsto (v : WhiteNoiseIndex d) : Tendsto (fun k => seq d (idx d v k)) atTop (𝓝 v) := ((exists_data d).choose_spec.choose_spec.choose_spec.2 v).1
theorem auxW_tendsto (v : WhiteNoiseIndex d) : ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP, Tendsto (fun k => auxW d (seq d (idx d v k)) ω) atTop (𝓝 (auxW d v ω)) :=
  ((exists_data d).choose_spec.choose_spec.choose_spec.2 v).2

/-- the sample space -/
abbrev Ω₀ : Type := ℕ → ℝ

/-- the values at the dense sequence -/
def coord (d : ℕ) (ω : ℕ → ℝ) : Ω₀ := fun n => auxW d (seq d n) ω

theorem measurable_coord (d : ℕ) : Measurable (coord d) := measurable_pi_iff.2 fun _ => (auxW_noise d).measurable _

/-- the probability measure -/
def P₀ (d : ℕ) : Measure Ω₀ := LQGDimension.ExistAsm.stdP.map (coord d)

/-- the white noise -/
def W₀ (d : ℕ) (v : WhiteNoiseIndex d) (y : Ω₀) : ℝ := recon (idx d) y v

theorem measurable_W₀ (v : WhiteNoiseIndex d) : Measurable (W₀ d v) := (measurable_pi_apply v).comp (measurable_recon (idx d))

theorem W₀_coord (v : WhiteNoiseIndex d) : ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP, W₀ d v (coord d ω) = auxW d v ω := by
  filter_upwards [auxW_tendsto v] with ω h using h.limsup_eq

theorem isWhiteNoise_W₀ (d : ℕ) : IsWhiteNoise (P₀ d) (W₀ d) :=
  isWhiteNoise_map measurable_W₀ (measurable_coord d) (NonposCharge.Proofs.isWhiteNoise_congr (auxW_noise d) (fun f => (measurable_W₀ f).comp (measurable_coord d)) W₀_coord)

instance (d : ℕ) : IsProbabilityMeasure (P₀ d) := (isWhiteNoise_W₀ d).isProbabilityMeasure

theorem W₀_tendsto (v : WhiteNoiseIndex d) : ∀ᵐ y ∂P₀ d, Tendsto (fun k => y (idx d v k)) atTop (𝓝 (W₀ d v y)) := by
  have hm : MeasurableSet {y : Ω₀ | Tendsto (fun k => y (idx d v k)) atTop (𝓝 (W₀ d v y))} :=
    measurableSet_tendsto_fun (fun k => measurable_pi_apply (idx d v k)) (measurable_W₀ v)
  refine (ae_map_iff (measurable_coord d).aemeasurable hm).2 ?_
  filter_upwards [auxW_tendsto v, W₀_coord v] with ω h1 h2
  rw [h2]; exact h1

/-! ### The shift -/

/-- the shift by `u` -/
def shiftMap (u : WhiteNoiseIndex d) (y : Ω₀) : Ω₀ := fun n => y n + ⟪u, seq d n⟫

theorem measurable_shiftMap (u : WhiteNoiseIndex d) : Measurable (shiftMap u) := measurable_pi_iff.2 fun n => (measurable_pi_apply n).add_const _

theorem map_shiftMap (u : WhiteNoiseIndex d) : (P₀ d).map (shiftMap u) = (P₀ d).withDensity fun y => ENNReal.ofReal (Real.exp (W₀ d u y - ‖u‖ ^ 2 / 2)) := by
  set Q := LQGDimension.ExistAsm.stdP
  let res : Noise d → Ω₀ := fun w n => w (seq d n)
  have hres : Measurable res := measurable_pi_iff.2 fun n => measurable_pi_apply _
  have hW : Measurable fun ω v => auxW d v ω := measurable_pi_iff.2 (auxW_noise d).measurable
  have hW' : Measurable fun ω v => auxW d v ω + ⟪u, v⟫ := measurable_pi_iff.2 fun v => ((auxW_noise d).measurable v).add_const _
  have hD : Measurable fun w : Noise d => ENNReal.ofReal (Real.exp (w u - ‖u‖ ^ 2 / 2)) := (Real.measurable_exp.comp ((measurable_pi_apply u).sub_const _)).ennreal_ofReal
  have hg : Measurable fun y => ENNReal.ofReal (Real.exp (W₀ d u y - ‖u‖ ^ 2 / 2)) := (Real.measurable_exp.comp ((measurable_W₀ u).sub_const _)).ennreal_ofReal
  have h1 : (P₀ d).map (shiftMap u) = (Q.map fun ω v => auxW d v ω + ⟪u, v⟫).map res := by
    rw [P₀, Measure.map_map (measurable_shiftMap u) (measurable_coord d), Measure.map_map hres hW']; rfl
  have h2 : (P₀ d).withDensity (fun y => ENNReal.ofReal (Real.exp (W₀ d u y - ‖u‖ ^ 2 / 2))) = (Q.withDensity fun ω => ENNReal.ofReal (Real.exp (auxW d u ω - ‖u‖ ^ 2 / 2))).map (coord d) := by
    rw [P₀, ← NonposCharge.Proofs.S10Loc.map_withDensity_comp Q (measurable_coord d) hg]
    congr 1
    refine withDensity_congr_ae ?_
    filter_upwards [W₀_coord u] with ω h; rw [h]
  rw [h1, whiteNoise_cameronMartin (auxW_noise d) u, h2, ← NonposCharge.Proofs.S10Loc.map_withDensity_comp Q hW hD, Measure.map_map hres hW]; rfl

variable [NeZero d] {K : NoiseKernel d}

theorem isShift (S : Setup K (P₀ d)) (hS : S.W = W₀ d) (u : WhiteNoiseIndex d) : IsShift S u (shiftMap u) := by
  refine ⟨measurable_shiftMap u, by rw [hS]; exact map_shiftMap u, fun v => ?_⟩
  rw [hS]
  have h1 : ∀ᵐ y ∂P₀ d, Tendsto (fun k => shiftMap u y (idx d v k)) atTop (𝓝 (W₀ d v (shiftMap u y))) := by
    refine ae_of_ae_map (p := fun y : Ω₀ => Tendsto (fun k => y (idx d v k)) atTop (𝓝 (W₀ d v y))) (measurable_shiftMap u).aemeasurable ?_
    rw [map_shiftMap]; exact (withDensity_absolutelyContinuous _ _).ae_le (W₀_tendsto v)
  filter_upwards [h1, W₀_tendsto v] with y h2 h3
  refine tendsto_nhds_unique h2 (h3.add ?_)
  rw [real_inner_comm]
  exact ((continuous_const.inner continuous_id).tendsto v).comp (seq_tendsto v)

/-- a setup on `(Ω₀, P₀)` with the noise `W₀` -/
def canon (K : NoiseKernel d) : Setup K (P₀ d) := (Setup.exists_setup (isWhiteNoise_W₀ d) K).choose

theorem canon_W (K : NoiseKernel d) : (canon K).W = W₀ d := (Setup.exists_setup (isWhiteNoise_W₀ d) K).choose_spec

theorem canon_shift (K : NoiseKernel d) (u : WhiteNoiseIndex d) : IsShift (canon K) u (shiftMap u) := isShift _ (canon_W K) u

end StrongConfluence.Noi
