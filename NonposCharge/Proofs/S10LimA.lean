import NonposCharge.Defs.S10
import HigherDimLFPP.Field.WhiteNoise
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Lemma 10.12, first part: finite-dimensional laws, and noises as functions of countably many coordinates

`co v (w,x) = ((w(v_i))_i, x)`. A finite measure on `Noise d × X` is determined by its images under the maps `co v` (`ext_of_co`). The set `lawSet γ X` of all laws in `NoiseLaw d X` with first marginal `γ`
is closed under limits in `NoiseLaw d X` (`mem_lawSet_of_tendsto`). For white noise there are a sequence `u` in `L²` and indices `N v k` with `W(u_{N v k}) → W(v)` almost surely (`exists_coords`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Lim

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

/-- `((w(v_i))_i, x)`. -/
def co {m : ℕ} (v : Fin m → WhiteNoiseIndex d) (p : Noise d × X) : (Fin m → ℝ) × X := (fun i => p.1 (v i), p.2)

theorem measurable_co {m : ℕ} (v : Fin m → WhiteNoiseIndex d) : Measurable (co v : Noise d × X → (Fin m → ℝ) × X) :=
  (measurable_pi_iff.2 fun i => (measurable_pi_apply (v i)).comp measurable_fst).prodMk measurable_snd

/-- A finite measure on `Noise d × X` is determined by its finite-dimensional images. -/
theorem ext_of_co {μ ν : Measure (Noise d × X)} [IsFiniteMeasure μ]
    (h : ∀ (m : ℕ) (v : Fin m → WhiteNoiseIndex d), μ.map (co v) = ν.map (co v)) : μ = ν := by
  have hs : IsCountablySpanning (measurableCylinders fun _ : WhiteNoiseIndex d => ℝ) :=
    ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, iUnion_const _⟩
  have ht : IsCountablySpanning {t : Set X | MeasurableSet t} := ⟨fun _ => univ, fun _ => MeasurableSet.univ, iUnion_const _⟩
  have hgen := generateFrom_prod_eq hs ht
  rw [generateFrom_measurableCylinders, MeasurableSpace.generateFrom_measurableSet] at hgen
  have key : ∀ (m : ℕ) (v : Fin m → WhiteNoiseIndex d) (S : Set ((Fin m → ℝ) × X)), MeasurableSet S →
      μ (co v ⁻¹' S) = ν (co v ⁻¹' S) := fun m v S hS => by
    rw [← Measure.map_apply (measurable_co v) hS, h, Measure.map_apply (measurable_co v) hS]
  refine ext_of_generate_finite _ hgen (isPiSystem_measurableCylinders.prod MeasurableSpace.isPiSystem_measurableSet) ?_ ?_
  · rintro _ ⟨c, hc, t, ht, rfl⟩
    obtain ⟨s, A, hA, rfl⟩ := (mem_measurableCylinders _).1 hc
    let e := s.equivFin
    have hm : Measurable fun (y : Fin s.card → ℝ) (i : s) => y (e i) := measurable_pi_iff.2 fun i => measurable_pi_apply _
    have h1 := key s.card (fun i => (e.symm i : WhiteNoiseIndex d)) (((fun (y : Fin s.card → ℝ) (i : s) => y (e i)) ⁻¹' A) ×ˢ t)
      ((hm hA).prod ht)
    have h2 : (co fun i => (e.symm i : WhiteNoiseIndex d)) ⁻¹' (((fun (y : Fin s.card → ℝ) (i : s) => y (e i)) ⁻¹' A) ×ˢ t) =
        cylinder s A ×ˢ t := by
      ext p
      simp only [co, mem_preimage, mem_prod, mem_cylinder, Equiv.symm_apply_apply]
      rfl
    rwa [h2] at h1
  · simpa using key 0 Fin.elim0 univ MeasurableSet.univ

/-- The same for measures on `Noise d`. -/
theorem ext_noise {μ ν : Measure (Noise d)} [IsFiniteMeasure μ]
    (h : ∀ (m : ℕ) (v : Fin m → WhiteNoiseIndex d), μ.map (fun w i => w (v i)) = ν.map fun w i => w (v i)) : μ = ν := by
  have hi : Measurable fun w : Noise d => (w, ()) := measurable_id.prodMk measurable_const
  have hm : ∀ {m : ℕ} (v : Fin m → WhiteNoiseIndex d), Measurable fun (w : Noise d) i => w (v i) := fun v =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (v i)
  have hj : ∀ m : ℕ, Measurable fun y : Fin m → ℝ => (y, ()) := fun m => measurable_id.prodMk measurable_const
  have h1 : μ.map (fun w => (w, ())) = ν.map fun w => (w, ()) := ext_of_co fun m v => by
    have e : (co v : Noise d × Unit → _) ∘ (fun w => (w, ())) = (fun y : Fin m → ℝ => (y, ())) ∘ fun w i => w (v i) := rfl
    rw [Measure.map_map (measurable_co v) hi, Measure.map_map (measurable_co v) hi, e, ← Measure.map_map (hj m) (hm v),
      ← Measure.map_map (hj m) (hm v), h]
  have h2 := congrArg (Measure.map Prod.fst) h1
  rw [Measure.map_map measurable_fst hi, Measure.map_map measurable_fst hi] at h2
  simpa [Function.comp_def] using h2

/-- The laws of `(W,X)` for which `W` has the law `γ`. -/
def lawSet (γ : Measure (Noise d)) (X : Type*) [MeasurableSpace X] : Set (NoiseLaw d X) := {ν | ν.toMeasure.map Prod.fst = γ}

theorem isProbabilityMeasure_of_mem {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {ν : NoiseLaw d X} (h : ν ∈ lawSet γ X) :
    IsProbabilityMeasure ν.toMeasure := by
  refine ⟨?_⟩
  have h1 := Measure.map_apply (μ := ν.toMeasure) measurable_fst MeasurableSet.univ
  rw [show ν.toMeasure.map Prod.fst = γ from h, measure_univ, preimage_univ] at h1
  exact h1.symm

/-- `lawSet γ X` is closed under limits. -/
theorem mem_lawSet_of_tendsto [TopologicalSpace X] {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → NoiseLaw d X} {ν : NoiseLaw d X} (hμ : ∀ i, μ i ∈ lawSet γ X) (h : Tendsto μ l (𝓝 ν)) : ν ∈ lawSet γ X := by
  have hlim := noiseLaw_tendsto_iff.1 h
  have hν : IsProbabilityMeasure ν.toMeasure := by
    have h1 := hlim 0 Fin.elim0 (BoundedContinuousFunction.const _ 1)
    have h2 : ∀ i, ∫ _, (1 : ℝ) ∂(μ i).toMeasure = 1 := fun i => by
      have := isProbabilityMeasure_of_mem (hμ i)
      simp
    simp only [BoundedContinuousFunction.const_apply, h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    rw [integral_const, smul_eq_mul, mul_one] at h3
    exact isProbabilityMeasure_iff_real.2 h3
  refine ext_noise fun m v => ?_
  have hm : Measurable fun (w : Noise d) i => w (v i) := measurable_pi_iff.2 fun i => measurable_pi_apply (v i)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have e : ∀ ρ : Measure (Noise d × X), ∫ y, f y ∂(ρ.map Prod.fst).map (fun w i => w (v i)) = ∫ p, f (fun i => p.1 (v i)) ∂ρ := fun ρ => by
    rw [Measure.map_map hm measurable_fst, integral_map (hm.comp measurable_fst).aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  have h1 := hlim m v (f.compContinuous ⟨Prod.fst, continuous_fst⟩)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, ← e] at h1
  simp only [fun i => show (μ i).toMeasure.map Prod.fst = γ from hμ i] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- White noise is almost surely a function of countably many of its values: `W(v) = lim_k W(u_{N v k})`. -/
theorem exists_coords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∃ (u : ℕ → WhiteNoiseIndex d) (N : WhiteNoiseIndex d → ℕ → ℕ),
      ∀ v, ∀ᵐ ω ∂P, Tendsto (fun k => W (u (N v k)) ω) atTop (𝓝 (W v ω)) := by
  have := hW.isProbabilityMeasure
  have : SeparableSpace (WhiteNoiseIndex d) := HigherDimLFPP.instSeparableWN d
  let u := denseSeq (WhiteNoiseIndex d)
  have key : ∀ v, ∃ N : ℕ → ℕ, ∀ᵐ ω ∂P, Tendsto (fun k => W (u (N k)) ω) atTop (𝓝 (W v ω)) := fun v => by
    obtain ⟨x, hx, hxv⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeq (WhiteNoiseIndex d) v)
    choose n hn using hx
    have hu : Tendsto (fun k => ‖u (n k) - v‖ ^ 2) atTop (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hxv).pow 2
      simpa only [u, hn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h1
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
    obtain ⟨ns, -, hns⟩ := hlim.exists_seq_tendsto_ae
    exact ⟨fun k => n (ns k), hns⟩
  choose N hN using key
  exact ⟨u, N, hN⟩

end NonposCharge.Proofs.S10Lim
