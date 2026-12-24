import ChargeContinuity.SkelCB
import ChargeContinuity.SkelA
import NonposCharge.Proofs.S03Rat

/-!
# `StC11`, the probabilistic tools: change of the probability space; the masses are not small

* `off_transfer`: "off probability `p`, `Q(Y)`" depends on the law of `Y` only, for ANY property `Q`, measurable or not, if the first space is standard Borel. So no measurability of the punctured distance is needed.
* `main_q`: `Skel.StC11q`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open NonposCharge.Proofs.Mean (Fld lev measurable_lev)
open HigherDimLFPP.Perc (Zd LAdj)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.C11

/-- **Transfer.** `Y₀` lives on a standard Borel space, `Y` has the same law. `Q` is arbitrary. -/
theorem off_transfer {T Ω₀ Ω : Type*} [MeasurableSpace T] (hdiag : MeasurableSet (diagonal T)) [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₀ : Ω₀ → T} (hY₀ : Measurable Y₀)
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → T} (hY : Measurable Y) (hlaw : P.map Y = P₀.map Y₀) {Q : T → Prop} {p : ℝ} (h : Off P₀ p fun ω => Q (Y₀ ω)) : Off P p fun ω => Q (Y ω) := by
  obtain ⟨E, hE, hEp, hEQ⟩ := h.exists_measurable
  have hμ : IsProbabilityMeasure (P₀.map Y₀) := (Measure.isProbabilityMeasure_map_iff hY₀.aemeasurable).2 inferInstance
  -- the image of the good event
  set A : Set T := {s | ∃ ω, (s, ω) ∈ {q : T × Ω₀ | q.2 ∈ E ∧ (q.1, Y₀ q.2) ∈ diagonal T}} with hA
  have hAm : NullMeasurableSet A (P₀.map Y₀) :=
    A5.nullMeasurableSet_proj ((measurable_snd hE).inter ((measurable_fst.prodMk (hY₀.comp measurable_snd)) hdiag))
  have hAQ : ∀ s ∈ A, Q s := by
    rintro s ⟨ω, h1, h2⟩
    have h3 : s = Y₀ ω := h2
    rw [h3]; exact hEQ ω h1
  have h1 : P₀.map Y₀ Aᶜ ≤ ENNReal.ofReal p := by
    rw [Measure.map_apply₀ hY₀.aemeasurable hAm.compl]
    refine (measure_mono fun ω (hω : Y₀ ω ∉ A) h2 => hω ⟨ω, h2, rfl⟩).trans hEp
  rw [← hlaw] at h1 hAm
  rw [Measure.map_apply₀ hY.aemeasurable hAm.compl] at h1
  exact (measure_mono fun ω (hω : ¬ Q (Y ω)) h2 => hω (hAQ _ h2)).trans h1

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the levels `(H_j)_j` have the same law for every noise -/
theorem map_lev_eq {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') : P.map (lev S) = P'.map (lev S') := by
  let Ψ : Noi.All d → Fld d := fun p j => p.2.2.1 ⟨2⁻¹ ^ j, by positivity⟩ - p.2.2.1 ⟨1, one_pos⟩
  have hΨ : Measurable Ψ := by
    have h1 : ∀ r : Scale, Measurable fun p : Noi.All d => p.2.2.1 r := fun r => (measurable_pi_apply r).comp measurable_snd.snd.fst
    exact measurable_pi_iff.2 fun j => (h1 _).sub (h1 _)
  have h : ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), P.map (lev S) = (P.map (Noi.all S)).map Ψ := fun S => by
    rw [Measure.map_map hΨ (Noi.measurable_all S)]
    congr 1; funext ω j; ext x
    change S.bandC 0 j ω x = Noi.H S (2⁻¹ ^ j) ω x - Noi.H S 1 ω x
    rw [Noi.H_dyadic, Noi.H_one, S.bandC_apply (Nat.cast_nonneg j)]
    ring
  have h' : P'.map (lev S') = (P'.map (Noi.all S')).map Ψ := by
    rw [Measure.map_map hΨ (Noi.measurable_all S')]
    congr 1; funext ω j; ext x
    change S'.bandC 0 j ω x = Noi.H S' (2⁻¹ ^ j) ω x - Noi.H S' 1 ω x
    rw [Noi.H_dyadic, Noi.H_one, S'.bandC_apply (Nat.cast_nonneg j)]
    ring
  rw [h S, h', Noi.map_all_eq S S']

/-- the chaos, read off from the levels -/
def chF (β : ℝ) (k : ℕ) (f : Fld d) : Measure (Space d) :=
  LBMHigherDim.vagueLim fun n : ℕ => volume.withDensity fun x => ENNReal.ofReal (Real.exp (-β * (f (k + n) x - f k x) - β ^ 2 / 2 * (n * Real.log 2)))

theorem ae_chaosK_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (β : ℝ) (k : ℕ) : ∀ᵐ ω ∂P, chaosK S β k ω = chF β k (lev S ω) := by
  have h : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ x, S.H 0 (k + n) x ω = S.H 0 k x ω + S.H k (k + n) x ω := ae_all_iff.2 fun n =>
    NonposCharge.Proofs.ae_band_add S k.cast_nonneg (le_add_of_nonneg_right n.cast_nonneg)
  filter_upwards [h] with ω hω
  rw [chaosK, CanHi.chaosK, chF]
  congr 1; funext n
  rw [CanHi.apxK]
  congr 1; funext x
  rw [CanHi.densR]
  have h1 : lev S ω (k + n) x = S.H 0 (k + n) x ω := by
    change S.bandC 0 ((k + n : ℕ) : ℝ) ω x = _
    rw [S.bandC_apply (Nat.cast_nonneg _), Nat.cast_add]
  have h2 : lev S ω k x = S.H 0 k x ω := S.bandC_apply (Nat.cast_nonneg _) ω x
  rw [h1, h2, hω n x, add_sub_cancel_left]

/-- the edges from `0` are in a finite set -/
theorem edge_mem {k' : ℕ} {i' : Zd d} (h : IsEdge 0 0 k' i') : (k', i') ∈ Finset.range 2 ×ˢ Finset.Icc (-1 : Zd d) 1 := by
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · have h1 : ∀ j, |i' j| ≤ 1 := fun j => by
      have h2 : ∑ j, |(0 : Zd d) j - i' j| = 1 := h
      have h3 := Finset.single_le_sum (f := fun j => |(0 : Zd d) j - i' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      rw [h2] at h3; simpa using h3
    exact ⟨by norm_num, fun j => (abs_le.1 (h1 j)).1, fun j => (abs_le.1 (h1 j)).2⟩
  · refine ⟨by norm_num, fun j => ?_, fun j => ?_⟩ <;>
    · by_cases hj : j = 0 <;> simp [child, e1, hj]

/-- the mass of one ball -/
theorem ev_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {β : ℝ} (hβ : β ^ 2 < 2 * d) (k : ℕ) (i : Zd d) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, Off P p fun ω => ENNReal.ofReal (1 / (n + 1)) < chaosK S β k ω (sball k i) := by
  have hprob : IsProbabilityMeasure P := S.whiteNoise.isProbabilityMeasure
  have hm : Measurable fun ω => chaosK S β k ω (sball k i) := (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp (CanHi.measurable_chaosK S β k)
  let A : ℕ → Set Ω := fun n => {ω | ¬ ENNReal.ofReal (1 / (n + 1)) < chaosK S β k ω (sball k i)}
  have hA : ∀ n, MeasurableSet (A n) := fun n => (measurableSet_lt measurable_const hm).compl
  have hanti : Antitone A := fun n n' hn ω hω h => hω (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by gcongr))) h)
  have h0 : P (⋂ n, A n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (CanHi.ae_chaosK_pos S k.cast_nonneg hβ))
    intro h1
    have h2 : 0 < chaosK S β k ω (sball k i) := (h1 _ Metric.isOpen_ball (Metric.nonempty_ball.2 (by have := msh_pos k; positivity : 0 < msh k / 32))).trans_le (measure_mono Metric.ball_subset_closedBall)
    have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨n, hn⟩ := (h3.eventually_lt_const h2).exists
    exact mem_iInter.1 hω n hn
  have h4 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hA n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at h4
  exact (h4.eventually_lt_const (ENNReal.ofReal_pos.2 hp)).mono fun n hn => hn.le

/-- **`StC11`, the masses are not small** -/
theorem main_q (d : ℕ) [NeZero d] : StC11q d := by
  intro hd K β h0 h1 p hp
  have hβ := CanHi.sq_lt_of_lt_sqrt h0 h1
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  have hev : ∀ᶠ n : ℕ in atTop, ∀ e ∈ Finset.range 2 ×ˢ Finset.Icc (-1 : Zd d) 1, Off P₀ (p / 2) fun ω => ENNReal.ofReal (1 / (n + 1)) < chaosK S₀ β e.1 ω (sball e.1 e.2) :=
    (Finset.eventually_all _).2 fun e _ => ev_mass S₀ hβ e.1 e.2 (half_pos hp)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨1 / (n + 1), by positivity, fun {Ω _ P} S k' i' he => ?_⟩
  have hdiag : MeasurableSet (diagonal (Fld d)) := measurableSet_diagonal
  have key : ∀ k i, (k, i) ∈ Finset.range 2 ×ˢ Finset.Icc (-1 : Zd d) 1 → Off P (p / 2) fun ω => ENNReal.ofReal (1 / (n + 1)) < chaosK S β k ω (sball k i) := fun k i h => by
    have h2 : Off P₀ (p / 2) fun ω => ENNReal.ofReal (1 / (n + 1)) < chF β k (lev S₀ ω) (sball k i) := (hn _ h).of_ae ((ae_chaosK_eq S₀ β k).mono fun ω hω h3 => hω ▸ h3)
    exact (off_transfer (Q := fun f => ENNReal.ofReal (1 / (n + 1)) < chF β k f (sball k i)) hdiag (measurable_lev S₀) (measurable_lev S) (map_lev_eq S S₀) h2).of_ae ((ae_chaosK_eq S β k).mono fun ω hω h3 => hω ▸ h3)
  exact ((key 0 0 (by simp)).and (key k' i' (edge_mem he)) (by positivity) (by positivity)).le (add_halves p).le

end ChargeContinuity.C11
