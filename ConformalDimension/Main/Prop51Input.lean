import ConformalDimension.Graph.Weights
import ConformalDimension.Hull.MetricMeasurabilityBasic
import ConformalDimension.Radial.Stationary
import ConformalDimension.Field.Env
import HigherDimLQGMetric.Field.Measurable
import ConformalDimension.Covariant.Construction

/-!
# Proposition 5.1 in the form consumed by Proposition 7.2 (packet PC7, item 1)

**The metric of the environment.** For an environment `e = (w, g, ϑ)` let `h(e) = P(w − a·) + g` (PB5's
`Field.envField a e`, an LGF under `P₀`) and `J₀(e) = ∫_{−∞}^0 e^{ξ w}` (PB12's `Radial.jInt ξ e 0`). The canonical field is
`F(e) = h(e) − γ log|·| − a c_K − ξ⁻¹ log J₀(e)` (PB5's `envF`, `envH_eq`, with `γ = Q − a`); it is singular at the root `0`.
Its metric is DEFINED here (`envMetric`) as the limit of the metrics of the cut-off fields
`F_n(e) + f = h(e) − γ log max(|·|, 1/(n+1)) − a c_K − ξ⁻¹ log J₀(e) + f` (`envCutMetric`), which are metrics of an LGF plus
a continuous function: `envMetric D γ a ξ e f = lim_n D(F_n(e) + f)` when the sequence is nondecreasing and locally uniformly
Cauchy (a countable, measurable condition on the dense sequence, `IsMonoCauchy`), and `D(F_0(e) + f)` otherwise (junk).

Why not `D(F(e) + f)` literally (packet's first wording). The axioms of a strong metric are almost-sure statements at
LGF-plus-continuous inputs and at FIXED coordinate changes; the field `F(e) + f` has a `γ`-log singularity at the fixed point
`0`, and `D` may be modified on the measurable set of distributions with such a singularity at `0` (thick point at `0`) without
violating any of the properties (I)–(IV) and without changing `D` at the rooted fields `h̄ + γK̄(x,·)` for `x ≠ 0`. So `D(F(e) + f)` is not
determined by the axioms and cannot be compared with the rooted metric `D(h̄ + γK̄(x,·))` (ruling C10: no translation
covariance at random points). The limit `envMetric` is determined: for Lebesgue-a.e. root `x`, almost surely,
`envMetric(Env(W^x), f) = τ_x D(h̄ + γK̄(x,·) + g)` for an explicit continuous `g` (`Main/Prop72ProofIdent.lean`, from
PC4b's `ae_ae_tendstoUniformly_cut`), and `Env(W^x)` has the law `P₀`; this is the "part C completion at 0" of blueprint B
§B11 (ruling C14), i.e. the singular Weyl scaling of `D(h)` by `−γ log|·| − a c_K − ξ⁻¹ log J₀ + f`.

**`Prop51Input d γ ξ D p`** (blueprint B Proposition B11.1 for this `p > d`, in the form the proof of Proposition 7.2
consumes): with `a = d/γ − γ/2` and `P_* = palmLaw d a ξ (residualLaw d)`: there is `ζ ∈ (0, 1)` such that for every `α₀ > 0`
there are `α ∈ (0, α₀]`, `η ∈ (0, α)`, `q > γ/ξ`, `C` and a multiplier `b > 1` with
`E_*[(∏_{j=1}^n v_j^{(b)}(envMetric(e, f), 0; R₀))^p] ≤ C α^{qn}` for every `n ≥ 1`, every `R₀ > 0` and every deterministic
continuous `f` with `|f| ≤ 1`. This is no stronger than §B11 (which gives every `b` near `1`, every `L_f`, random `f`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Graph (vWeight)
open ConformalDimension.Hull (dseq denseRange_dseq)

variable {d : ℕ}

/-! ### Monotone locally uniformly Cauchy sequences of continuous metrics and their limits -/

/-- A sequence of continuous metrics is **monotone and locally uniformly Cauchy**, in a countable form on the dense
sequence `dseq d`: nondecreasing at all pairs of dense points, and for every `k, m` there is `N` with
`M_n ≤ M_N + 1/(m+1)` at all pairs of dense points in `B(0, k)` for `n ≥ N`. -/
def IsMonoCauchy (M : ℕ → ContMetric d) : Prop :=
  (∀ n i j : ℕ, (M n).1 (dseq d i, dseq d j) ≤ (M (n + 1)).1 (dseq d i, dseq d j)) ∧
  ∀ k m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i j : ℕ, ‖dseq d i‖ < k → ‖dseq d j‖ < k →
    (M n).1 (dseq d i, dseq d j) ≤ (M N).1 (dseq d i, dseq d j) + 1 / ((m : ℝ) + 1)

/-- The pointwise supremum of a sequence of continuous metrics. -/
def metricSup (M : ℕ → ContMetric d) (p : Rd d × Rd d) : ℝ := ⨆ n, (M n).1 p

theorem denseRange_dseq_pair : DenseRange fun ij : ℕ × ℕ => (dseq d ij.1, dseq d ij.2) :=
  (denseRange_dseq (d := d)).prodMap denseRange_dseq

namespace IsMonoCauchy

variable {M : ℕ → ContMetric d}

/-- Monotonicity at every pair (closed condition, dense pairs). -/
theorem le_succ (h : IsMonoCauchy M) (n : ℕ) (p : Rd d × Rd d) : (M n).1 p ≤ (M (n + 1)).1 p :=
  denseRange_dseq_pair.induction_on p (isClosed_le (M n).continuous_apply (M (n + 1)).continuous_apply)
    fun ij => h.1 n ij.1 ij.2

theorem monotone (h : IsMonoCauchy M) (p : Rd d × Rd d) : Monotone fun n => (M n).1 p :=
  monotone_nat_of_le_succ fun n => h.le_succ n p

/-- The Cauchy bound at every pair of points of `B(0, k)`. -/
theorem le_add (h : IsMonoCauchy M) (k m : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Rd d × Rd d, ‖p.1‖ < k → ‖p.2‖ < k →
      (M n).1 p ≤ (M N).1 p + 1 / ((m : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := h.2 k m
  refine ⟨N, fun n hn p hp1 hp2 => ?_⟩
  set U : Set (Rd d × Rd d) := Metric.ball 0 k ×ˢ Metric.ball 0 k with hU
  have hUo : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hpU : p ∈ U := ⟨mem_ball_zero_iff.2 hp1, mem_ball_zero_iff.2 hp2⟩
  have hS : IsClosed {q : Rd d × Rd d | (M n).1 q ≤ (M N).1 q + 1 / ((m : ℝ) + 1)} :=
    isClosed_le (M n).continuous_apply ((M N).continuous_apply.add continuous_const)
  have hsub : U ∩ range (fun ij : ℕ × ℕ => (dseq d ij.1, dseq d ij.2)) ⊆
      {q : Rd d × Rd d | (M n).1 q ≤ (M N).1 q + 1 / ((m : ℝ) + 1)} := by
    rintro q ⟨⟨hq1, hq2⟩, ⟨ij, rfl⟩⟩
    exact hN n hn ij.1 ij.2 (mem_ball_zero_iff.1 hq1) (mem_ball_zero_iff.1 hq2)
  have hcl := denseRange_dseq_pair.open_subset_closure_inter hUo hpU
  exact closure_minimal hsub hS hcl

theorem bddAbove (h : IsMonoCauchy M) (p : Rd d × Rd d) : BddAbove (range fun n => (M n).1 p) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖p.1‖ ‖p.2‖)
  obtain ⟨N, hN⟩ := h.le_add k 0
  refine ⟨(M N).1 p + 1 / ((0 : ℕ) + 1 : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases le_total N n with hn | hn
  · exact hN n hn p ((le_max_left _ _).trans_lt hk) ((le_max_right _ _).trans_lt hk)
  · have := h.monotone p hn
    simp only at this
    have h1 : (0 : ℝ) ≤ 1 / ((0 : ℕ) + 1 : ℝ) := by positivity
    linarith

theorem le_metricSup (h : IsMonoCauchy M) (n : ℕ) (p : Rd d × Rd d) : (M n).1 p ≤ metricSup M p :=
  le_ciSup (h.bddAbove p) n

/-- The supremum is at most `M_N + 1/(m+1)` on `B(0, k)²`. -/
theorem metricSup_le (h : IsMonoCauchy M) (k m : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Rd d × Rd d, ‖p.1‖ < k → ‖p.2‖ < k →
      metricSup M p ≤ (M n).1 p + 1 / ((m : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := h.le_add k m
  refine ⟨N, fun n hn p hp1 hp2 => ?_⟩
  have hNn : (M N).1 p ≤ (M n).1 p := h.monotone p hn
  refine ciSup_le fun n' => ?_
  rcases le_total N n' with hn' | hn'
  · have := hN n' hn' p hp1 hp2
    linarith
  · have := h.monotone p hn'
    simp only at this
    have h1 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- Local uniform convergence to the supremum. -/
theorem tendstoUniformlyOn (h : IsMonoCauchy M) (k : ℕ) :
    TendstoUniformlyOn (fun n p => (M n).1 p) (metricSup M) atTop
      (Metric.ball (0 : Rd d) k ×ˢ Metric.ball (0 : Rd d) k) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h.metricSup_le k m
  filter_upwards [eventually_ge_atTop N] with n hn p hp
  have h1 := hN n hn p (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2)
  have h2 := h.le_metricSup n p
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem continuous_metricSup (h : IsMonoCauchy M) : Continuous (metricSup M) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖p.1‖ ‖p.2‖)
  have hU : IsOpen (Metric.ball (0 : Rd d) k ×ˢ Metric.ball (0 : Rd d) k) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hpU : p ∈ Metric.ball (0 : Rd d) k ×ˢ Metric.ball (0 : Rd d) k :=
    ⟨mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt hk), mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hk)⟩
  have hc := (h.tendstoUniformlyOn k).continuousOn
    (Frequently.of_forall fun n => (M n).continuous_apply.continuousOn)
  exact hc.continuousAt (hU.mem_nhds hpU)

/-- The supremum of a monotone locally uniformly Cauchy sequence of continuous metrics is a continuous metric inducing
the Euclidean topology (it dominates `M 0`). -/
theorem isContinuousMetric (h : IsMonoCauchy M) :
    IsContinuousMetric (⟨metricSup M, h.continuous_metricSup⟩ : C(Rd d × Rd d, ℝ)) where
  self_eq_zero x := by
    show ⨆ n, (M n).1 (x, x) = 0
    simp only [ContMetric.apply_self, ciSup_const]
  eq_of_eq_zero x y hxy := by
    have h0 := h.le_metricSup 0 (x, y)
    have hxy' : metricSup M (x, y) = 0 := hxy
    exact (M 0).2.eq_of_eq_zero x y (le_antisymm (h0.trans hxy'.le) ((M 0).nonneg x y))
  symm x y := by
    show ⨆ n, (M n).1 (x, y) = ⨆ n, (M n).1 (y, x)
    simp only [(M _).2.symm x y]
  triangle x y z := by
    show ⨆ n, (M n).1 (x, z) ≤ (⨆ n, (M n).1 (x, y)) + ⨆ n, (M n).1 (y, z)
    refine ciSup_le fun n => ((M n).2.triangle x y z).trans ?_
    exact add_le_add (h.le_metricSup n (x, y)) (h.le_metricSup n (y, z))
  euclidean_of_small x ε hε := by
    obtain ⟨δ, hδ, hδε⟩ := (M 0).2.euclidean_of_small x ε hε
    refine ⟨δ, hδ, fun y hy => hδε y (lt_of_le_of_lt (h.le_metricSup 0 (x, y)) hy)⟩

end IsMonoCauchy

open Classical in
/-- **The limit metric**: the supremum of `M` if `M` is monotone and locally uniformly Cauchy (`IsMonoCauchy`), else `M 0`. -/
def limMetric (M : ℕ → ContMetric d) : ContMetric d :=
  if h : IsMonoCauchy M then ⟨⟨metricSup M, h.continuous_metricSup⟩, h.isContinuousMetric⟩ else M 0

open Classical in
theorem limMetric_apply (M : ℕ → ContMetric d) (p : Rd d × Rd d) :
    (limMetric M).1 p = if IsMonoCauchy M then ⨆ n, (M n).1 p else (M 0).1 p := by
  unfold limMetric
  split_ifs <;> rfl

theorem limMetric_apply_of {M : ℕ → ContMetric d} (h : IsMonoCauchy M) (p : Rd d × Rd d) :
    (limMetric M).1 p = ⨆ n, (M n).1 p := by
  simp only [limMetric_apply, h, ↓reduceIte]

/-- **Identification of the limit**: a nondecreasing sequence of continuous metrics converging uniformly to a continuous
metric `L` is monotone and locally uniformly Cauchy, and its limit metric is `L`. -/
theorem limMetric_eq_of_tendstoUniformly {M : ℕ → ContMetric d} (hmono : ∀ n p, (M n).1 p ≤ (M (n + 1)).1 p)
    {L : ContMetric d} (hu : TendstoUniformly (fun n p => (M n).1 p) (fun p => L.1 p) atTop) :
    limMetric M = L := by
  have hmon : ∀ p, Monotone fun n => (M n).1 p := fun p => monotone_nat_of_le_succ fun n => hmono n p
  have hlim : ∀ p, Tendsto (fun n => (M n).1 p) atTop (𝓝 (L.1 p)) := fun p => hu.tendsto_at p
  have hle : ∀ n p, (M n).1 p ≤ L.1 p := fun n p => (hmon p).ge_of_tendsto (hlim p) n
  have hMC : IsMonoCauchy M := by
    refine ⟨fun n i j => hmono n _, fun k m => ?_⟩
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hu _ hε)
    refine ⟨N, fun n hn i j _ _ => ?_⟩
    have h1 := hN N le_rfl (dseq d i, dseq d j)
    have h2 := hle n (dseq d i, dseq d j)
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  apply Subtype.ext
  ext p
  show (limMetric M).1 p = L.1 p
  rw [limMetric_apply_of hMC]
  exact tendsto_nhds_unique (tendsto_atTop_ciSup (hmon p) (hMC.bddAbove p)) (hlim p)

/-- The limit metric dominates the first metric of the sequence. -/
theorem le_limMetric (M : ℕ → ContMetric d) (p : Rd d × Rd d) : (M 0).1 p ≤ (limMetric M).1 p := by
  classical
  rw [limMetric_apply]
  split_ifs with h
  · exact h.le_metricSup 0 p
  · exact le_rfl

/-- If the first metric of the sequence is proper, so is the limit metric (it dominates it; coercivity). -/
theorem properSpace_limMetric (M : ℕ → ContMetric d) [ProperSpace (M 0).Space] :
    ProperSpace (limMetric M).Space := by
  refine Hull.properSpace_of_coercive _ fun K => ?_
  obtain ⟨R, hR⟩ := Hull.exists_lt_metric_of_norm_ge (M 0) 0 K
  exact ⟨R, fun z hz => (hR z (by rwa [sub_zero])).trans_le (le_limMetric M (0, z))⟩

/-! ### Measurability -/

section Measurability

variable {α : Type*} [MeasurableSpace α]

theorem measurableSet_isMonoCauchy {M : α → ℕ → ContMetric d} (hM : ∀ n, Measurable fun a => M a n) :
    MeasurableSet {a | IsMonoCauchy (M a)} := by
  have hev : ∀ n (p : Rd d × Rd d), Measurable fun a => (M a n).1 p := fun n p =>
    (Covariant.measurable_contMetric_iff.1 (hM n)) p
  have h1 : MeasurableSet {a | ∀ n i j : ℕ, (M a n).1 (dseq d i, dseq d j) ≤ (M a (n + 1)).1 (dseq d i, dseq d j)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le (hev n _) (hev (n + 1) _)
  have h2 : MeasurableSet {a | ∀ k m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i j : ℕ, ‖dseq d i‖ < k → ‖dseq d j‖ < k →
      (M a n).1 (dseq d i, dseq d j) ≤ (M a N).1 (dseq d i, dseq d j) + 1 / ((m : ℝ) + 1)} := by
    simp only [ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn => MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun j => MeasurableSet.iInter fun hi => MeasurableSet.iInter fun hj => ?_
    exact measurableSet_le (hev n _) ((hev N _).add measurable_const)
  exact h1.inter h2

theorem measurable_limMetric {M : α → ℕ → ContMetric d} (hM : ∀ n, Measurable fun a => M a n) :
    Measurable fun a => limMetric (M a) := by
  classical
  refine Covariant.measurable_contMetric_iff.2 fun p => ?_
  have hev : ∀ n, Measurable fun a => (M a n).1 p := fun n =>
    (Covariant.measurable_contMetric_iff.1 (hM n)) p
  simp only [limMetric_apply]
  exact Measurable.ite (measurableSet_isMonoCauchy hM) (Measurable.iSup hev) (hev 0)

end Measurability

/-! ### The metric of the environment -/

section Env

variable [NeZero d]

/-- The cut-off weight `−γ log max(|z|, 1/(n+1)) − a c_K − ξ⁻¹ log J₀(e)` of the canonical field of the environment `e`. -/
def envCutW (γ a ξ : ℝ) (n : ℕ) (e : Radial.envSpace d) : C(Rd d, ℝ) :=
  ⟨fun z => -γ * Real.log (max ‖z‖ (1 / ((n : ℝ) + 1))) - a * Field.cK d - ξ⁻¹ * Real.log (Radial.jInt ξ e 0), by
    have hpos : ∀ z : Rd d, max ‖z‖ (1 / ((n : ℝ) + 1)) ≠ 0 := fun z =>
      (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'
    exact ((continuous_const.mul ((continuous_norm.max continuous_const).log hpos)).sub continuous_const).sub
      continuous_const⟩

theorem envCutW_apply (γ a ξ : ℝ) (n : ℕ) (e : Radial.envSpace d) (z : Rd d) :
    envCutW γ a ξ n e z =
      -γ * Real.log (max ‖z‖ (1 / ((n : ℝ) + 1))) - a * Field.cK d - ξ⁻¹ * Real.log (Radial.jInt ξ e 0) := rfl

/-- The metric of the cut-off field `F_n(e) + f = h(e) + envCutW n e + f` (an LGF plus a continuous function under `P₀`). -/
def envCutMetric (D : DistRd d → ContMetric d) (γ a ξ : ℝ) (n : ℕ) (e : Radial.envSpace d) (f : C(Rd d, ℝ)) :
    ContMetric d :=
  D (addFun (Field.envField a e) (envCutW γ a ξ n e + f))

/-- **The metric of the canonical field `F(e) + f` of the environment**: the limit of the cut-off metrics
(`limMetric`). -/
def envMetric (D : DistRd d → ContMetric d) (γ a ξ : ℝ) (e : Radial.envSpace d) (f : C(Rd d, ℝ)) : ContMetric d :=
  limMetric fun n => envCutMetric D γ a ξ n e f

/-- **Properness of the environment metric from that of the first cut-off metric** (deterministic): `envMetric`
dominates `envCutMetric … 0`, the metric of the LGF-plus-continuous field `h(e) − γ log max(|·|, 1) − a c_K − ξ⁻¹ log J₀(e) + f`. -/
theorem properSpace_envMetric {D : DistRd d → ContMetric d} {γ a ξ : ℝ} {e : Radial.envSpace d} {f : C(Rd d, ℝ)}
    [ProperSpace (envCutMetric D γ a ξ 0 e f).Space] : ProperSpace (envMetric D γ a ξ e f).Space :=
  properSpace_limMetric fun n => envCutMetric D γ a ξ n e f

theorem envMetric_ge (D : DistRd d → ContMetric d) (γ a ξ : ℝ) (e : Radial.envSpace d) (f : C(Rd d, ℝ))
    (p : Rd d × Rd d) : (envCutMetric D γ a ξ 0 e f).1 p ≤ (envMetric D γ a ξ e f).1 p :=
  le_limMetric (fun n => envCutMetric D γ a ξ n e f) p

theorem measurable_envCutW (γ a ξ : ℝ) (n : ℕ) :
    Measurable (envCutW (d := d) γ a ξ n) := by
  refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
  simp only [envCutW_apply]
  have hJ : Measurable fun e : Radial.envSpace d => Radial.jInt ξ e 0 :=
    (Radial.measurable_jInt_uncurry (d := d) ξ).comp (measurable_const.prodMk measurable_id)
  exact measurable_const.sub (measurable_const.mul (Real.measurable_log.comp hJ))

theorem measurable_envCutMetric {D : DistRd d → ContMetric d} (hD : Measurable D) (γ a ξ : ℝ) (n : ℕ)
    (f : C(Rd d, ℝ)) : Measurable fun e => envCutMetric D γ a ξ n e f :=
  hD.comp ((Field.measurable_envField a).addFun ((measurable_envCutW γ a ξ n).add measurable_const))

theorem measurable_envMetric {D : DistRd d → ContMetric d} (hD : Measurable D) (γ a ξ : ℝ) (f : C(Rd d, ℝ)) :
    Measurable fun e => envMetric D γ a ξ e f :=
  measurable_limMetric fun n => measurable_envCutMetric hD γ a ξ n f

/-! ### The input -/

/-- **Proposition 5.1 as consumed by Proposition 7.2** (blueprint B Proposition B11.1 for one exponent `p > d`, together
with the properness clause of blueprint C §C.1.2 B-iii). With `a = d/γ − γ/2` (`= Q − γ`, `Q = d/γ + γ/2`),
`P₀ = Radial.envLaw₀ d a (Field.residualLaw d)`, `P_* = Radial.palmLaw d a ξ (Field.residualLaw d)` and the environment
metric `envMetric D γ a ξ e f` of the field `F(e) + f`:
1. (properness, B-iii "Also") for every continuous `f` with `|f| ≤ 1`, `P₀`-a.s. `envMetric(e, f)` is proper;
2. (the product estimate, B11.1) there is `ζ ∈ (0, 1)` such that for every `α₀ > 0` there are `α ∈ (0, α₀]`,
   `η ∈ (0, α)`, `q > γ/ξ`, `C` and a multiplier `b > 1` such that for every `n ≥ 1`, every `R₀ > 0` and every continuous
   `f` with `|f| ≤ 1`: `E_*[(∏_{j=1}^n v_j^{(b)}(envMetric(e, f), 0; R₀))^p] ≤ C α^{qn}`
   (`v_j^{(b)}(M, 0; R₀) = vWeight M α ζ η R₀ b j 0`, scales `r_j = R₀ α^j`, `u_j = R₀ α^{j−1+ζ}`). -/
def Prop51Input (d : ℕ) [NeZero d] (γ ξ : ℝ) (D : DistRd d → ContMetric d) (p : ℝ) : Prop :=
  (∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
    ∀ᵐ e ∂(Radial.envLaw₀ d ((d : ℝ) / γ - γ / 2) (Field.residualLaw d)),
      ProperSpace (envMetric D γ ((d : ℝ) / γ - γ / 2) ξ e f).Space) ∧
  ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ∀ α₀ : ℝ, 0 < α₀ → ∃ α : ℝ, 0 < α ∧ α ≤ α₀ ∧ ∃ η : ℝ, 0 < η ∧ η < α ∧
    ∃ q : ℝ, γ / ξ < q ∧ ∃ C : ℝ, ∃ b : ℝ, 1 < b ∧
      ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (envMetric D γ ((d : ℝ) / γ - γ / 2) ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
          ∂(Radial.palmLaw d ((d : ℝ) / γ - γ / 2) ξ (Field.residualLaw d)) ≤
          ENNReal.ofReal (C * α ^ (q * n))

end Env

end ConformalDimension
