import CriticalCase.CD.Radial.Markov
import ConformalDimension.Rooting.SingularWeylApprox
import ConformalDimension.Main.Prop51Input
import ConformalDimension.Radial.PB12Limit

/-!
# RC: root completion — the Cauchy property of the critical cut-offs (packet P-CD-RC)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, §5.1 (l. 795–850); blueprint `blueprint/CD-R.md` §R12.5
(route A); plan `planning/PACKETS-CD.md`, card RC. **Early start** (plan rule D-6, ruling CR16); report
`planning/reports/P-CD-RC.md`.

**Verdict: BLOCKED.** The plan headline `ae_isMonoCauchy_critCut` (and its D-6 form with the headlines of CR-A, R12a, R2d,
R9 as hypotheses) is not reached. This file proves that, given R12a's headline, the headline is EQUIVALENT to one
explicit statement, the uniform root continuity of the cut-off metrics (`CritRootContStatement`); that statement is what
the predecessors do not provide (GCR-RC-1 of the report: R9's envelope geometry bounds escape levels of filled hulls, not
`D_n(·, 0)` near the root).

* **Deterministic core** (`isMonoCauchy_of_rootCont`): metrics `M_n = e^{ξ c_n}·D₀` (Weyl scalings, everywhere) with
  nondecreasing weights `c_n`, eventually constant off every ball `B(0, r)`, and uniformly continuous at the root
  (`sup_n M_n(u, 0) → 0` as `u → 0`) are monotone and locally uniformly Cauchy. The Cauchy bound is CDL's path surgery
  `IsLocalWeylModel.ofReal_le_weylScale_add`: `M_n ≤ M_N + 2 sup_{|u| ≤ r} M_n(u, 0)`. Converse:
  `rootCont_of_isMonoCauchy`.
* **The critical cut-off weights** on `critGood`: `u(t) ≥ −ε|t| − K` (sublinearity of `w`, `exists_le_uClock`), hence
  `|P(2u⁻)(x)| ≤ ε |log |x|| + A` (`exists_abs_radCorr_le`, with the kernel bound `|k̇| ≤ C e^{−|t − log |x||}`), hence
  `−γ log |x| + P(2u⁻)(x) → +∞` at `0` (`exists_le_sing`), so the dependent `if` of `critCutW` takes its first branch
  (`continuous_cutF`, `critCutW_apply`); the weights are nondecreasing (`cutF_mono`) and eventually constant off every
  ball (`cutF_eventually_eq`).
* **Weyl at `h(βω)`** (`ae_weyl_brownianPart`): property (III) at the LGF `envField 0` under `envLaw₀ d 0`, transferred
  through R12a's headline `(critLaw).map β = envLaw₀ d 0` and the measurability of `β` (local copy of R12a's
  `measurable_brownianPart`; in this Mathlib the push-forward by a non-measurable map is a Dirac mass, not `0`, so the map
  equation alone does not give measurability).
* **Reduction** `ae_isMonoCauchy_critCut_of_rootCont` and equivalence `ae_isMonoCauchy_critCut_iff_rootCont`.
* **Completion form of the missing input** (`CritCompletionStatement`: almost surely the punctured local Weyl metric of the
  singular weight extends to a continuous length metric on `ℝ^d`, i.e. the metric conclusion of
  `cd.s5.1.root-completion`): it implies root continuity (`rootCont_of_completion`, by domination
  `M_n ≤ D₁` through CDL's singular-Weyl identification), hence the headline
  (`ae_isMonoCauchy_critCut_of_completion`); conversely the headline plus properness give it, with the limit metric as
  the completion (`completion_of_isMonoCauchy`, `ae_completion_of_isMonoCauchy`).
* **Measurability** (toward `cd.s5.1.measurability`, no Cauchy property needed): a measurable modification of the cut-off
  weights (`critCutWMod`, `measurable_critCutWMod_add`) and `aemeasurable_envMetricCrit`,
  `aemeasurable_envCutMetricCrit` under `critLaw`.
* **Length property** of the limit, conditional on the headline and properness (`ae_isLength_envMetricCrit_of`, toward
  `#geodesic`).

**Interface definitions.** `brownianPart`, `radCorr`, `critCutW` are owned by R12a (`EnvField.lean`, not landed). This
file carries verbatim copies of their plan texts (`planning/drafts/PLAN-CD/ProbeR.lean`), and verbatim copies of R12a's
measurability proofs for `β` (`continuous_uClock_zero` … `measurable_brownianPart`), in
`CriticalCase.CD.Radial.RootCompletion.Local` (also `envMetricCrit`); when R12a lands, delete that block and import R12a's module instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Local copies of R12a's definitions (verbatim plan texts; delete when R12a lands) -/

namespace CriticalCase.CD.Radial.RootCompletion.Local

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

open Classical in
/-- R12.1: `β(ω) = (w − 2u⁻, g, ϑ)` (junk branch off continuity). Verbatim copy of the plan text (owner R12a). -/
def brownianPart (ξ : ℝ) (ω : envSpace d) : envSpace d :=
  if h : Continuous (fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0) then (⟨_, h⟩, ω.2) else ω

/-! Measurability of `β` (verbatim copies of R12a's proofs in `EnvField.lean`; delete when R12a lands) -/

/-- An integrable tail on `(−∞, 0]` of a continuous function gives integrability on every `(−∞, t]`. -/
theorem integrableOn_Iic_of_Iic_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : IntegrableOn f (Iic 0)) (t : ℝ) :
    IntegrableOn f (Iic t) := by
  rcases le_or_gt t 0 with ht | ht
  · exact h0.mono_set (Iic_subset_Iic.2 ht)
  · have h1 : IntegrableOn f (Icc 0 t) := hf.continuousOn.integrableOn_Icc
    refine (h0.union h1).mono_set fun v (hv : v ≤ t) => ?_
    rcases le_or_gt v 0 with hv0 | hv0
    · exact Or.inl hv0
    · exact Or.inr ⟨hv0.le, hv⟩

/-- Integrability on some `(−∞, t]` gives integrability on `(−∞, 0]`. -/
theorem integrableOn_Iic_zero_of_Iic {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : IntegrableOn f (Iic t)) :
    IntegrableOn f (Iic 0) := by
  rcases le_or_gt 0 t with h | h
  · exact ht.mono_set (Iic_subset_Iic.2 h)
  · have h1 : IntegrableOn f (Icc t 0) := hf.continuousOn.integrableOn_Icc
    refine (ht.union h1).mono_set fun v (hv : v ≤ 0) => ?_
    rcases le_or_gt v t with hvt | hvt
    · exact Or.inl hvt
    · exact Or.inr ⟨hvt.le, hv⟩

theorem continuous_expPath' (ξ : ℝ) (ω : envSpace d) : Continuous fun v => Real.exp (ξ * ω.1 v) :=
  Real.continuous_exp.comp (continuous_const.mul ω.1.continuous)

/-- **`u` is continuous for every environment** (at `a = 0`): off `goodSet` it is the identity; on `goodSet` either the
exponential is integrable at `−∞` (then `J` is continuous and positive) or `J ≡ 0` (then `u ≡ 0`). -/
theorem continuous_uClock_zero (ξ : ℝ) (ω : envSpace d) : Continuous (uClock ξ 0 ω) := by
  by_cases hg : ω ∈ goodSet d 0
  · have e : uClock ξ 0 ω = fun t => ξ⁻¹ * Real.log (jInt ξ ω t / jInt ξ ω 0) := funext (uClock_of_mem hg)
    rw [e]
    have hc := continuous_expPath' ξ ω
    by_cases hI : IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Iic 0)
    · have hIt := integrableOn_Iic_of_Iic_zero hc hI
      have hpos : ∀ t, 0 < jInt ξ ω t := fun t => by
        rw [jInt, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => (Real.exp_pos _).le) (hIt t)]
        have hs : Function.support (fun v => Real.exp (ξ * ω.1 v)) = univ :=
          Function.support_eq_univ fun v => (Real.exp_pos _).ne'
        rw [hs, univ_inter, Real.volume_Iic]
        exact ENNReal.zero_lt_top
      have hJ : ∀ t, jInt ξ ω t = jInt ξ ω 0 + ∫ v in (0 : ℝ)..t, Real.exp (ξ * ω.1 v) := fun t => by
        rw [← intervalIntegral.integral_Iic_sub_Iic (hIt 0) (hIt t), jInt, jInt]
        ring
      have hJc : Continuous fun t => jInt ξ ω t := by
        have h := intervalIntegral.continuous_primitive (μ := volume)
          (fun a b => hc.intervalIntegrable a b) 0
        exact (continuous_const.add h).congr fun t => (hJ t).symm
      refine continuous_const.mul ((hJc.div_const _).log fun t => ?_)
      exact (div_pos (hpos t) (hpos 0)).ne'
    · have h0 : ∀ t, jInt ξ ω t = 0 := fun t => by
        rw [jInt]
        refine integral_undef fun hit => hI ?_
        exact integrableOn_Iic_zero_of_Iic hc hit
      simp only [h0, div_zero, Real.log_zero, mul_zero]
      exact continuous_const
  · have e : uClock ξ 0 ω = fun t => t := funext (uClock_of_not_mem hg)
    rw [e]
    exact continuous_id

theorem continuous_bpFun (ξ : ℝ) (ω : envSpace d) :
    Continuous fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0 :=
  ω.1.continuous.sub (continuous_const.mul ((continuous_uClock_zero ξ ω).min continuous_const))

/-- The path `w − 2u⁻` of an environment (always continuous). -/
def bpPath (ξ : ℝ) (ω : envSpace d) : C(ℝ, ℝ) := ⟨fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0, continuous_bpFun ξ ω⟩

theorem bpPath_apply (ξ : ℝ) (ω : envSpace d) (t : ℝ) : bpPath ξ ω t = ω.1 t - 2 * min (uClock ξ 0 ω t) 0 := rfl

/-- The dependent `if` of `brownianPart` always takes its first branch. -/
theorem brownianPart_eq (ξ : ℝ) (ω : envSpace d) : brownianPart ξ ω = (bpPath ξ ω, ω.2) := by
  unfold brownianPart
  split_ifs with h
  · rfl
  · exact absurd (continuous_bpFun ξ ω) h

@[simp] theorem brownianPart_snd (ξ : ℝ) (ω : envSpace d) : (brownianPart ξ ω).2 = ω.2 := by
  rw [brownianPart_eq]

theorem brownianPart_fst (ξ : ℝ) (ω : envSpace d) : (brownianPart ξ ω).1 = bpPath ξ ω := by
  rw [brownianPart_eq]

theorem measurable_bpPath (ξ : ℝ) : Measurable (bpPath (d := d) ξ) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 : Measurable fun ω : envSpace d => ω.1 t := (continuous_eval_const t).measurable.comp measurable_fst
  exact h1.sub (measurable_const.mul ((measurable_uClock ξ 0 t).min measurable_const))

theorem measurable_brownianPart (ξ : ℝ) : Measurable (brownianPart (d := d) ξ) := by
  have e : brownianPart (d := d) ξ = fun ω => (bpPath ξ ω, ω.2) := funext (brownianPart_eq ξ)
  rw [e]
  exact (measurable_bpPath ξ).prodMk measurable_snd


section NeZeroDefs

variable [NeZero d]

/-- R12.2: the radial correction `P(2u⁻)`. Verbatim copy of the plan text (owner R12a). -/
def radCorr (ξ : ℝ) (ω : envSpace d) (x : Rd d) : ℝ := Field.projP (fun t => 2 * min (uClock ξ 0 ω t) 0) x

open Classical in
/-- R12.2: the critical cut-off weight (junk branch off continuity). Verbatim copy of the plan text (owner R12a). -/
def critCutW (γ ξ : ℝ) (n : ℕ) (ω : envSpace d) : C(Rd d, ℝ) :=
  let F : Rd d → ℝ := fun z =>
    (if z = 0 then γ * Real.log (n + 1) else min (-γ * Real.log ‖z‖ + radCorr ξ ω z) (γ * Real.log (n + 1))) -
      ξ⁻¹ * Real.log (jInt ξ ω 0)
  if h : Continuous F then ⟨F, h⟩ else 0

/-- R12.2: the critical environment metric (monotone limit of the cut-offs). Verbatim copy of the plan text (owner
R12a). -/
def envMetricCrit (D : DistRd d → ContMetric d) (γ ξ : ℝ) (ω : envSpace d) (f : C(Rd d, ℝ)) : ContMetric d :=
  limMetric fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW γ ξ n ω + f))

end NeZeroDefs

end CriticalCase.CD.Radial.RootCompletion.Local

namespace CriticalCase.CD.Radial.RootCompletion

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull (dseq)
open CriticalCase.CD.Radial.RootCompletion.Local

/-! ### The deterministic core: root continuity gives the Cauchy property -/

section Det

variable {d : ℕ}

/-- A continuous metric that is a Weyl scaling everywhere is a local Weyl model at every point. -/
theorem isLocalWeylModel_of_forall_eq {ξ : ℝ} {c : C(Rd d, ℝ)} {D₀ M : ContMetric d}
    (hW : ∀ z w, ENNReal.ofReal (M.1 (z, w)) = weylScale ξ c D₀ z w) (x : Rd d) :
    Rooting.IsLocalWeylModel ξ c x D₀ M := fun y hy =>
  ⟨{x}ᶜ, c, M, isOpen_compl_singleton, mem_compl_singleton_iff.2 hy, by simp, fun _ _ => rfl, hW,
    fun _ _ _ _ => rfl⟩

/-- Weyl scalings with ordered weights are ordered (`ξ ≥ 0`). -/
theorem le_of_weylScale_le {ξ : ℝ} (hξ : 0 ≤ ξ) {c c' : C(Rd d, ℝ)} {D₀ M M' : ContMetric d}
    (hW : ∀ z w, ENNReal.ofReal (M.1 (z, w)) = weylScale ξ c D₀ z w)
    (hW' : ∀ z w, ENNReal.ofReal (M'.1 (z, w)) = weylScale ξ c' D₀ z w) (hcc : ∀ x, c x ≤ c' x)
    (z w : Rd d) : M.1 (z, w) ≤ M'.1 (z, w) := by
  have h := weylScale_mono_of_le (D := D₀) (z := z) (w := w) hξ hcc
  rw [← hW, ← hW'] at h
  exact (ENNReal.ofReal_le_ofReal_iff (M'.nonneg _ _)).1 h

/-- **Deterministic core of route A.** Weyl scalings `M_n = e^{ξ c_n}·D₀` with nondecreasing weights that are eventually
constant off every ball `B(0, r)` and uniformly continuous at the root are monotone and locally uniformly Cauchy. -/
theorem isMonoCauchy_of_rootCont {ξ : ℝ} (hξ : 0 ≤ ξ) {D₀ : ContMetric d} {c : ℕ → C(Rd d, ℝ)}
    {M : ℕ → ContMetric d}
    (hW : ∀ n z w, ENNReal.ofReal ((M n).1 (z, w)) = weylScale ξ (c n) D₀ z w)
    (hmono : ∀ n x, c n x ≤ c (n + 1) x)
    (hev : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Rd d, r ≤ ‖x‖ → c n x = c N x)
    (hroot : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (u : Rd d), ‖u‖ ≤ r → (M n).1 (u, 0) ≤ ε) :
    IsMonoCauchy M := by
  refine ⟨fun n i j => le_of_weylScale_le hξ (hW n) (hW (n + 1)) (hmono n) _ _, fun k m => ?_⟩
  have hm : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
  obtain ⟨r, hr, hB⟩ := hroot _ hm
  obtain ⟨N, hN⟩ := hev r hr
  refine ⟨N, fun n hn i j _ _ => ?_⟩
  have h := (isLocalWeylModel_of_forall_eq (hW n) 0).ofReal_le_weylScale_add (ψ := c N) hr
    (fun y hy => (hN n hn y (by rwa [dist_zero_right] at hy)).symm)
    (B := 1 / (2 * ((m : ℝ) + 1))) (fun u hu => hB n u (by rwa [dist_zero_right] at hu)) (dseq d i) (dseq d j)
  rw [← hW N, ← ENNReal.ofReal_add ((M N).nonneg _ _) (by positivity)] at h
  have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg ((M N).nonneg _ _) (by positivity))).1 h
  have e : 2 * (1 / (2 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by field_simp
  rw [e] at h2
  exact h2

/-- **Converse**: a monotone locally uniformly Cauchy sequence is uniformly continuous at the root. -/
theorem rootCont_of_isMonoCauchy {M : ℕ → ContMetric d} (h : IsMonoCauchy M) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (u : Rd d), ‖u‖ ≤ r → (M n).1 (u, 0) ≤ ε := by
  intro ε hε
  have hc := h.continuous_metricSup.continuousAt (x := ((0 : Rd d), (0 : Rd d)))
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδε⟩ := hc ε hε
  refine ⟨δ / 2, by positivity, fun n u hu => ?_⟩
  have h0 : metricSup M ((0 : Rd d), (0 : Rd d)) = 0 := by
    show ⨆ n, (M n).1 ((0 : Rd d), (0 : Rd d)) = 0
    simp only [ContMetric.apply_self, ciSup_const]
  have hd : dist (u, (0 : Rd d)) ((0 : Rd d), (0 : Rd d)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg u)]
    linarith
  have h1 := hδε hd
  rw [h0, Real.dist_eq, sub_zero] at h1
  exact (h.le_metricSup n _).trans (le_of_lt (lt_of_abs_lt h1))

end Det

/-! ### A projection bound with a small logarithmic coefficient -/

section ProjBound

variable {d : ℕ}

/-- If `|v(t)| ≤ a|t| + b` then `|P(v)(x)| ≤ C I (a |log |x|| + a + b)` (`C` the kernel constant, `I` the profile
integral): the coefficient of `|log |x||` is proportional to the linear growth rate `a` alone. -/
theorem abs_projP_le_of_le {v : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : ∀ t, |v t| ≤ a * |t| + b)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : Rd d, x ≠ 0 → ∀ t, |Field.kdot x t| ≤ C * Real.exp (-|t - Real.log ‖x‖|)) (x : Rd d) :
    |Field.projP v x| ≤ C * Field.profileInt * (a * |Real.log ‖x‖| + a + b) := by
  have hI := Field.profileInt_nonneg
  by_cases hx : x = 0
  · subst hx
    rw [Field.projP_zero_right, abs_zero]
    positivity
  set c := Real.log ‖x‖ with hc
  have hpt : ∀ t, |v t * Field.kdot x t| ≤
      C * (a * |c| + a + b) * ((1 + |t - c|) * Real.exp (-|t - c|)) := by
    intro t
    have h1 : |v t| ≤ (a * |c| + a + b) * (1 + |t - c|) := by
      have ht : |t| ≤ |c| + |t - c| := by
        calc |t| = |c + (t - c)| := by ring_nf
          _ ≤ |c| + |t - c| := abs_add_le _ _
      nlinarith [hv t, mul_le_mul_of_nonneg_left ht ha, mul_nonneg (mul_nonneg ha (abs_nonneg c)) (abs_nonneg (t - c)),
        mul_nonneg hb (abs_nonneg (t - c)), abs_nonneg (t - c)]
    rw [abs_mul]
    calc |v t| * |Field.kdot x t| ≤ ((a * |c| + a + b) * (1 + |t - c|)) * (C * Real.exp (-|t - c|)) :=
          mul_le_mul h1 (hC x hx t) (abs_nonneg _) (by positivity)
      _ = C * (a * |c| + a + b) * ((1 + |t - c|) * Real.exp (-|t - c|)) := by ring
  have hint : Integrable fun t : ℝ => C * (a * |c| + a + b) * ((1 + |t - c|) * Real.exp (-|t - c|)) :=
    (Field.integrable_one_add_abs_mul_exp_neg_abs.comp_sub_right c).const_mul _
  calc |Field.projP v x| ≤ ∫ t, |v t * Field.kdot x t| := abs_integral_le_integral_abs
    _ ≤ ∫ t, C * (a * |c| + a + b) * ((1 + |t - c|) * Real.exp (-|t - c|)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _) hint (Eventually.of_forall hpt)
    _ = C * Field.profileInt * (a * |c| + a + b) := by
        rw [integral_const_mul, Field.profileInt,
          integral_sub_right_eq_self (fun s : ℝ => (1 + |s|) * Real.exp (-|s|)) c]
        ring

end ProjBound

/-! ### The clock and the radial correction on `critGood` -/

section Clock

variable {d : ℕ} {ξ : ℝ} {ω : envSpace d}

/-- **Sublinear lower bound of the clock**: on `critGood`, `u(t) ≥ −(ε|t| + K)` for all `t` (for `t ≤ 0` from
`J_t ≥ ∫_{t−1}^t e^{ξ w}` and the sublinearity of `w`; for `t ≥ 0` from `u ≥ u(0) = 0`). -/
theorem exists_le_uClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, -(ε * |t| + K) ≤ uClock ξ 0 ω t := by
  obtain ⟨C, hC⟩ := hω.1.1.2 ε hε
  have hw : ∀ v, |ω.1 v| ≤ ε * |v| + C := fun v => by
    have := hC v
    simpa [driftAdd] using this
  have hJ0 := jInt_pos_crit hω 0
  refine ⟨ε + |C| + |ξ⁻¹ * Real.log (jInt ξ ω 0)|, by positivity, fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · have hu : uClock ξ 0 ω 0 ≤ uClock ξ 0 ω t := (strictMono_uClock_crit hξ hω).monotone ht
    rw [uClock_zero] at hu
    have : 0 ≤ ε * |t| + (ε + |C| + |ξ⁻¹ * Real.log (jInt ξ ω 0)|) := by positivity
    linarith
  · have hlow : ∀ v ∈ Icc (t - 1) t, Real.exp (-(ξ * (ε * (|t| + 1) + C))) ≤ Real.exp (ξ * ω.1 v) := by
      intro v hv
      apply Real.exp_le_exp.2
      have hv' : |v| ≤ |t| + 1 := by
        rw [abs_of_nonpos (by linarith [hv.2] : v ≤ 0), abs_of_nonpos ht]
        linarith [hv.1]
      have h1 := (abs_le.1 (hw v)).1
      have h2 : ε * |v| ≤ ε * (|t| + 1) := mul_le_mul_of_nonneg_left hv' hε.le
      have h3 : -(ε * (|t| + 1) + C) ≤ ω.1 v := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hξ.le
      linarith
    have hJt : jInt ξ ω t = jInt ξ ω (t - 1) + ∫ v in (t - 1)..t, Real.exp (ξ * ω.1 v) :=
      jInt_eq_add_crit hω (t - 1) t
    have hint : Real.exp (-(ξ * (ε * (|t| + 1) + C))) ≤ ∫ v in (t - 1)..t, Real.exp (ξ * ω.1 v) := by
      have := intervalIntegral.integral_mono_on (by linarith : t - 1 ≤ t) (intervalIntegrable_const (μ := volume))
        ((continuous_expPath ξ ω).intervalIntegrable _ _) hlow
      simpa using this
    have hJt1 := jInt_pos_crit hω (t - 1)
    have hJ : Real.exp (-(ξ * (ε * (|t| + 1) + C))) ≤ jInt ξ ω t := by linarith
    have hlog : -(ξ * (ε * (|t| + 1) + C)) ≤ Real.log (jInt ξ ω t) := by
      rw [← Real.log_exp (-(ξ * (ε * (|t| + 1) + C)))]
      exact Real.log_le_log (Real.exp_pos _) hJ
    rw [uClock_of_mem hω.1.1, Real.log_div (jInt_pos_crit hω t).ne' hJ0.ne']
    have h3 : ξ⁻¹ * (-(ξ * (ε * (|t| + 1) + C))) ≤ ξ⁻¹ * Real.log (jInt ξ ω t) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hξ.le)
    have h4 : ξ⁻¹ * (-(ξ * (ε * (|t| + 1) + C))) = -(ε * (|t| + 1) + C) := by
      field_simp
    have h6 := le_abs_self (ξ⁻¹ * Real.log (jInt ξ ω 0))
    have h7 := le_abs_self C
    have e : ξ⁻¹ * (Real.log (jInt ξ ω t) - Real.log (jInt ξ ω 0)) =
        ξ⁻¹ * Real.log (jInt ξ ω t) - ξ⁻¹ * Real.log (jInt ξ ω 0) := by ring
    rw [e]
    linarith

/-- The integrand `2u⁻ = 2 min(u, 0)` of the radial correction is measurable on `critGood`. -/
theorem measurable_radV (hω : ω ∈ critGood d ξ) : Measurable fun t => 2 * min (uClock ξ 0 ω t) 0 :=
  (continuous_const.mul ((Markov.continuous_uClock hω).min continuous_const)).measurable

/-- `|2u⁻(t)| ≤ 2ε|t| + 2K` on `critGood`. -/
theorem abs_radV_le (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |2 * min (uClock ξ 0 ω t) 0| ≤ 2 * ε * |t| + 2 * K := by
  obtain ⟨K, hK0, hK⟩ := exists_le_uClock hξ hω hε
  refine ⟨K, hK0, fun t => abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 : -(ε * |t| + K) ≤ min (uClock ξ 0 ω t) 0 :=
      le_min (hK t) (by have := abs_nonneg t; nlinarith)
    linarith
  · have h1 : min (uClock ξ 0 ω t) 0 ≤ 0 := min_le_right _ _
    have := abs_nonneg t
    nlinarith

theorem linGrowth_radV (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    Field.LinGrowth fun t => 2 * min (uClock ξ 0 ω t) 0 := by
  obtain ⟨K, hK0, hK⟩ := abs_radV_le hξ hω one_pos
  refine ⟨2 + 2 * K, fun t => ?_⟩
  have := hK t
  have h1 := abs_nonneg t
  nlinarith

/-- **The radial correction grows slower than any multiple of `|log |x||`** on `critGood`. -/
theorem exists_abs_radCorr_le (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Rd d, |radCorr ξ ω x| ≤ ε * |Real.log ‖x‖| + A := by
  obtain ⟨C, hC0, hC⟩ := Field.exists_abs_kdot_le_exp (d := d)
  have hI := Field.profileInt_nonneg
  have hpos : 0 < C * Field.profileInt + 1 := by positivity
  have hε₁ : 0 < ε / (2 * (C * Field.profileInt + 1)) := by positivity
  obtain ⟨K, hK0, hK⟩ := abs_radV_le hξ hω hε₁
  refine ⟨C * Field.profileInt * (2 * (ε / (2 * (C * Field.profileInt + 1))) + 2 * K), by positivity,
    fun x => ?_⟩
  have h := abs_projP_le_of_le (by positivity) (by positivity) hK hC0 hC x
  have key : 2 * (ε / (2 * (C * Field.profileInt + 1))) * (C * Field.profileInt + 1) = ε := by
    field_simp
  have hce : C * Field.profileInt * (2 * (ε / (2 * (C * Field.profileInt + 1)))) ≤ ε := by
    nlinarith
  have hl := abs_nonneg (Real.log ‖x‖)
  show |Field.projP _ x| ≤ _
  calc |Field.projP _ x|
      ≤ C * Field.profileInt * (2 * (ε / (2 * (C * Field.profileInt + 1))) * |Real.log ‖x‖| +
          2 * (ε / (2 * (C * Field.profileInt + 1))) + 2 * K) := h
    _ = C * Field.profileInt * (2 * (ε / (2 * (C * Field.profileInt + 1)))) * |Real.log ‖x‖| +
          C * Field.profileInt * (2 * (ε / (2 * (C * Field.profileInt + 1))) + 2 * K) := by ring
    _ ≤ ε * |Real.log ‖x‖| + C * Field.profileInt * (2 * (ε / (2 * (C * Field.profileInt + 1))) + 2 * K) := by
        gcongr

/-- The radial correction is continuous off the root on `critGood`. -/
theorem continuousOn_radCorr (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    ContinuousOn (radCorr ξ ω : Rd d → ℝ) {x | x ≠ 0} :=
  Field.continuousOn_projP (linGrowth_radV hξ hω) (measurable_radV hω)

/-- **The singular part tends to `+∞` at the root**: `−γ log |z| + P(2u⁻)(z) → +∞` as `z → 0`, on `critGood`. -/
theorem exists_le_sing {γ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Rd d, z ≠ 0 → ‖z‖ < δ → T ≤ -γ * Real.log ‖z‖ + radCorr ξ ω z := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_radCorr_le hξ hω (half_pos hγ)
  refine ⟨min 1 (Real.exp (-(2 * (|T| + A) / γ))), by positivity, fun z hz hzδ => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : ‖z‖ < 1 := hzδ.trans_le (min_le_left _ _)
  have h2 : ‖z‖ < Real.exp (-(2 * (|T| + A) / γ)) := hzδ.trans_le (min_le_right _ _)
  have hlog1 : Real.log ‖z‖ < 0 := Real.log_neg hn h1
  have hlog2 : Real.log ‖z‖ < -(2 * (|T| + A) / γ) := by
    rw [← Real.log_exp (-(2 * (|T| + A) / γ))]
    exact Real.log_lt_log hn h2
  have hr := (abs_le.1 (hA z)).1
  rw [abs_of_neg hlog1] at hr
  have h3 : γ / 2 * (2 * (|T| + A) / γ) = |T| + A := by field_simp
  have h4 : γ / 2 * (2 * (|T| + A) / γ) < γ / 2 * (-Real.log ‖z‖) :=
    mul_lt_mul_of_pos_left (by linarith) (half_pos hγ)
  have h5 := le_abs_self T
  nlinarith

/-! ### The cut-off weights -/

/-- The pre-weight `F_n` inside `critCutW` (its `let`-body). -/
def cutF (γ ξ : ℝ) (n : ℕ) (ω : envSpace d) (z : Rd d) : ℝ :=
  (if z = 0 then γ * Real.log (n + 1) else min (-γ * Real.log ‖z‖ + radCorr ξ ω z) (γ * Real.log (n + 1))) -
    ξ⁻¹ * Real.log (jInt ξ ω 0)

open Classical in
theorem critCutW_eq_dite (γ ξ : ℝ) (n : ℕ) (ω : envSpace d) :
    critCutW γ ξ n ω = if h : Continuous (cutF γ ξ n ω) then ⟨_, h⟩ else 0 := rfl

theorem critCutW_apply {γ : ℝ} {n : ℕ} (hc : Continuous (cutF γ ξ n ω)) (z : Rd d) :
    critCutW γ ξ n ω z = cutF γ ξ n ω z := by
  simp only [critCutW_eq_dite, hc, ↓reduceDIte]
  rfl

/-- **The dependent `if` of `critCutW` takes its first branch** on `critGood` (every `n`). -/
theorem continuous_cutF {γ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (n : ℕ) :
    Continuous (cutF γ ξ n ω) := by
  have hrc := continuousOn_radCorr hξ hω
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    obtain ⟨δ, hδ, hT⟩ := exists_le_sing hγ hξ hω (γ * Real.log ((n : ℝ) + 1))
    have hev : cutF γ ξ n ω =ᶠ[𝓝 0] fun _ => γ * Real.log ((n : ℝ) + 1) - ξ⁻¹ * Real.log (jInt ξ ω 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Rd d) hδ] with z hz
      rw [mem_ball_zero_iff] at hz
      unfold cutF
      by_cases h0 : z = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte, min_eq_right (hT z h0 hz)]
    exact continuousAt_const.congr hev.symm
  · have hU : {x : Rd d | x ≠ 0} ∈ 𝓝 z₀ := isOpen_compl_singleton.mem_nhds hz₀
    have h1 : ContinuousAt (fun z : Rd d => Real.log ‖z‖) z₀ :=
      continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz₀)
    have h2 : ContinuousAt (radCorr ξ ω) z₀ := hrc.continuousAt hU
    have hG : ContinuousAt (fun z => min (-γ * Real.log ‖z‖ + radCorr ξ ω z) (γ * Real.log ((n : ℝ) + 1)) -
        ξ⁻¹ * Real.log (jInt ξ ω 0)) z₀ :=
      (((continuousAt_const.mul h1).add h2).min continuousAt_const).sub continuousAt_const
    refine hG.congr ?_
    filter_upwards [hU] with z hz
    have hz' : z ≠ 0 := hz
    simp only [cutF, hz', ↓reduceIte]

/-- The cut-off weights are nondecreasing in `n` (`γ ≥ 0`). -/
theorem cutF_mono {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (z : Rd d) : cutF γ ξ n ω z ≤ cutF γ ξ (n + 1) ω z := by
  have hlog : γ * Real.log ((n : ℝ) + 1) ≤ γ * Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hγ
    push_cast
    linarith
  unfold cutF
  by_cases h0 : z = 0
  · simp only [h0, ↓reduceIte]
    linarith
  · simp only [h0, ↓reduceIte]
    have := min_le_min_left (-γ * Real.log ‖z‖ + radCorr ξ ω z) hlog
    linarith

/-- Off every ball `B(0, r)` the cut-off weights eventually equal the singular weight, on `critGood`. -/
theorem cutF_eq_sing_eventually {γ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ z : Rd d, r ≤ ‖z‖ →
      cutF γ ξ n ω z = -γ * Real.log ‖z‖ + radCorr ξ ω z - ξ⁻¹ * Real.log (jInt ξ ω 0) := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_radCorr_le hξ hω hγ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp ((2 * γ * |Real.log r| + A) / γ))
  have hbound : ∀ z : Rd d, r ≤ ‖z‖ → -γ * Real.log ‖z‖ + radCorr ξ ω z ≤ 2 * γ * |Real.log r| + A := by
    intro z hz
    have hlr : Real.log r ≤ Real.log ‖z‖ := Real.log_le_log hr hz
    have h1 := (abs_le.1 (hA z)).2
    have h2 := neg_abs_le (Real.log r)
    have h3 : 0 ≤ γ * |Real.log r| := mul_nonneg hγ.le (abs_nonneg _)
    rcases le_total 0 (Real.log ‖z‖) with hl | hl
    · rw [abs_of_nonneg hl] at h1
      linarith
    · rw [abs_of_nonpos hl] at h1
      have h4 := mul_le_mul_of_nonneg_left (show -Real.log ‖z‖ ≤ |Real.log r| by linarith) hγ.le
      linarith
  have hTN : ∀ n, N ≤ n → 2 * γ * |Real.log r| + A ≤ γ * Real.log ((n : ℝ) + 1) := by
    intro n hn
    have h1 : Real.exp ((2 * γ * |Real.log r| + A) / γ) ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    have h2 : (2 * γ * |Real.log r| + A) / γ ≤ Real.log ((n : ℝ) + 1) := by
      rw [← Real.log_exp ((2 * γ * |Real.log r| + A) / γ)]
      exact Real.log_le_log (Real.exp_pos _) h1
    rw [div_le_iff₀ hγ] at h2
    linarith
  refine ⟨N, fun n hn z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => by
    rw [h, norm_zero] at hz
    linarith
  unfold cutF
  simp only [hz0, ↓reduceIte, min_eq_left ((hbound z hz).trans (hTN n hn))]

/-- The cut-off weights are eventually constant off every ball `B(0, r)` on `critGood`. -/
theorem cutF_eventually_eq {γ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ z : Rd d, r ≤ ‖z‖ → cutF γ ξ n ω z = cutF γ ξ N ω z := by
  obtain ⟨N, hN⟩ := cutF_eq_sing_eventually hγ hξ hω hr
  exact ⟨N, fun n hn z hz => by rw [hN n hn z hz, hN N le_rfl z hz]⟩

end Clock

/-! ### Property (III) at the field of `β(ω)`, `critLaw`-almost surely -/

section Weyl

variable {d : ℕ} [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- **Weyl scaling at `h(βω)`**: property (III) at the LGF `envField 0` under `envLaw₀ d 0`, transferred to
`critLaw` through the Brownian-part map (R12a's headline as the hypothesis `hβ`). -/
theorem ae_weyl_brownianPart (hD : IsStrongExpMetric d ξ Q D)
    (hβ : (critLaw d ξ (Field.residualLaw d)).map (brownianPart ξ) = envLaw₀ d 0 (Field.residualLaw d)) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ g (D (Field.envField 0 (brownianPart ξ ω))) z w =
        ENNReal.ofReal ((D (addFun (Field.envField 0 (brownianPart ξ ω)) g)).1 (z, w)) := by
  have hh : IsLGFPlusCont (Field.envField (d := d) 0) (envLaw₀ d 0 (Field.residualLaw d)) :=
    (Field.isWholeSpaceLGF_envField 0).isLGFPlusCont
  have hW := hD.weyl _ (Field.envField 0) hh
  rw [← hβ] at hW
  exact ae_of_ae_map (measurable_brownianPart ξ).aemeasurable hW

end Weyl

/-! ### The reduction: the headline is equivalent to uniform root continuity -/

section Reduction

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **Uniform root continuity of the critical cut-off metrics** (the input the predecessors do not provide, GCR-RC-1):
for every continuous `f`, almost surely, `sup_n D_n(u, 0) → 0` as `u → 0`, where
`D_n = D(h(βω) + critCutW n ω + f)`. -/
def CritRootContStatement (d : ℕ) [NeZero d] (ξ : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ (n : ℕ) (u : Rd d), ‖u‖ ≤ r →
      (D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f))).1 (u, 0) ≤ ε

/-- **Reduction of the RC headline to uniform root continuity** (closes no node; the extra hypotheses are R12a's
headline, verbatim, and `CritRootContStatement`). -/
theorem ae_isMonoCauchy_critCut_of_rootCont (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hR12a : ∀ (d : ℕ) {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      (critLaw d ξ μG).map (brownianPart ξ) = envLaw₀ d 0 μG)
    (hroot : CritRootContStatement d ξ D) (f : C(Rd d, ℝ)) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      IsMonoCauchy fun n =>
        D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f)) := by
  have hγ : 0 < Real.sqrt (2 * (d : ℝ)) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.sqrt_pos.2 (by linarith)
  have hβ := hR12a d (μG := Field.residualLaw d) hξ
  filter_upwards [ae_weyl_brownianPart hD hβ, (ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2, hroot f]
    with ω hW hω hr
  have hc : ∀ n, Continuous (cutF (Real.sqrt (2 * (d : ℝ))) ξ n ω) := continuous_cutF hγ hξ hω
  refine isMonoCauchy_of_rootCont hξ.le (D₀ := D (Field.envField 0 (brownianPart ξ ω)))
    (c := fun n => critCutW (Real.sqrt (2 * (d : ℝ))) ξ n ω + f) (fun n z w => (hW _ z w).symm)
    (fun n x => ?_) (fun r hr => ?_) hr
  · simp only [ContinuousMap.add_apply, critCutW_apply (hc n), critCutW_apply (hc (n + 1))]
    linarith [cutF_mono (ξ := ξ) (ω := ω) hγ.le n x]
  · obtain ⟨N, hN⟩ := cutF_eventually_eq hγ hξ hω hr
    exact ⟨N, fun n hn x hx => by
      simp only [ContinuousMap.add_apply, critCutW_apply (hc n), critCutW_apply (hc N), hN n hn x hx]⟩

/-- **Necessity**: the RC headline (for every `f`) implies uniform root continuity. -/
theorem rootCont_of_ae_isMonoCauchy_critCut
    (h : ∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      IsMonoCauchy fun n =>
        D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f))) :
    CritRootContStatement d ξ D :=
  fun f => (h f).mono fun _ hω => rootCont_of_isMonoCauchy hω

/-- **Equivalence**: given R12a's headline, the RC headline (for every `f`) holds iff the cut-off metrics are uniformly
continuous at the root. -/
theorem ae_isMonoCauchy_critCut_iff_rootCont (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hR12a : ∀ (d : ℕ) {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      (critLaw d ξ μG).map (brownianPart ξ) = envLaw₀ d 0 μG) :
    (∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      IsMonoCauchy fun n =>
        D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f))) ↔
      CritRootContStatement d ξ D :=
  ⟨rootCont_of_ae_isMonoCauchy_critCut, fun hroot f => ae_isMonoCauchy_critCut_of_rootCont hd hξ hD hR12a hroot f⟩

end Reduction

/-! ### Measurability of the critical environment metric in the environment (toward `cd.s5.1.measurability`) -/

section Measurability

variable {d : ℕ} {ξ γ : ℝ}

/-- The clock is jointly measurable in `(t, ω)` (continuous in `t` for every `ω`, measurable in `ω` for every `t`). -/
theorem measurable_uClock_uncurry_zero (ξ : ℝ) :
    Measurable fun p : ℝ × envSpace d => uClock ξ 0 p.2 p.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t (ω : envSpace d) => uClock ξ 0 ω t)
    (fun ω => continuous_uClock_zero ξ ω) (fun t => measurable_uClock ξ 0 t)

/-- The radial correction at a fixed point is a measurable function of the environment. -/
theorem measurable_radCorr_env (ξ : ℝ) (z : Rd d) : Measurable fun ω : envSpace d => radCorr ξ ω z := by
  have hU : Measurable fun p : envSpace d × ℝ => uClock ξ 0 p.1 p.2 :=
    (measurable_uClock_uncurry_zero ξ).comp measurable_swap
  have hk : Measurable fun p : envSpace d × ℝ => Field.kdot z p.2 :=
    (Field.continuous_kdot.comp (continuous_const.prodMk continuous_id)).measurable.comp measurable_snd
  have hf : Measurable fun p : envSpace d × ℝ => 2 * min (uClock ξ 0 p.1 p.2) 0 * Field.kdot z p.2 :=
    (measurable_const.mul (hU.min measurable_const)).mul hk
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The pre-weight at a fixed point is a measurable function of the environment. -/
theorem measurable_cutF_env (γ ξ : ℝ) (n : ℕ) (z : Rd d) : Measurable fun ω : envSpace d => cutF γ ξ n ω z := by
  have hJ : Measurable fun ω : envSpace d => ξ⁻¹ * Real.log (jInt ξ ω 0) :=
    measurable_const.mul (measurable_jInt ξ 0).log
  by_cases hz : z = 0
  · simp only [cutF, hz, ↓reduceIte]
    exact measurable_const.sub hJ
  · simp only [cutF, hz, ↓reduceIte]
    exact ((measurable_const.add (measurable_radCorr_env ξ z)).min measurable_const).sub hJ

open Classical in
/-- **Measurable modification of the cut-off weight**: `critCutW` on `critGood`, `0` elsewhere. -/
def critCutWMod (γ ξ : ℝ) (n : ℕ) (ω : envSpace d) : C(Rd d, ℝ) :=
  if ω ∈ critGood d ξ then critCutW γ ξ n ω else 0

theorem critCutWMod_of_mem {n : ℕ} {ω : envSpace d} (hω : ω ∈ critGood d ξ) :
    critCutWMod γ ξ n ω = critCutW γ ξ n ω := by
  simp only [critCutWMod, hω, ↓reduceIte]

/-- The modified cut-off weight (plus a fixed continuous `f`) is measurable in the environment. -/
theorem measurable_critCutWMod_add (hγ : 0 < γ) (hξ : 0 < ξ) (n : ℕ) (f : C(Rd d, ℝ)) :
    Measurable fun ω : envSpace d => critCutWMod γ ξ n ω + f := by
  refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
  have e : (fun ω : envSpace d => (critCutWMod γ ξ n ω + f) z) =
      fun ω => (critGood d ξ).indicator (fun ω => cutF γ ξ n ω z) ω + f z := by
    funext ω
    by_cases hω : ω ∈ critGood d ξ
    · rw [ContinuousMap.add_apply, critCutWMod_of_mem hω, Set.indicator_of_mem hω,
        critCutW_apply (continuous_cutF hγ hξ hω n)]
    · simp only [critCutWMod, hω, ↓reduceIte, ContinuousMap.add_apply, ContinuousMap.zero_apply,
        Set.indicator_of_notMem hω]
  rw [e]
  exact ((measurable_cutF_env γ ξ n z).indicator (measurableSet_critGood ξ)).add_const _

variable [NeZero d] {D : DistRd d → ContMetric d} {μG : Measure (DistRd d)}

/-- The cut-off metrics built from the modified weights are measurable in the environment. -/
theorem measurable_envCutMetricCritMod (hDm : Measurable D) (hγ : 0 < γ) (hξ : 0 < ξ) (n : ℕ)
    (f : C(Rd d, ℝ)) :
    Measurable fun ω : envSpace d =>
      D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutWMod γ ξ n ω + f)) :=
  hDm.comp (measurable_addFun.comp
    (((Field.measurable_envField 0).comp (measurable_brownianPart ξ)).prodMk
      (measurable_critCutWMod_add hγ hξ n f)))

/-- The limit metric built from the modified weights is measurable in the environment (CDL's
`measurable_limMetric`; no Cauchy property needed, thanks to the junk branch of `limMetric`). -/
theorem measurable_envMetricCritMod (hDm : Measurable D) (hγ : 0 < γ) (hξ : 0 < ξ) (f : C(Rd d, ℝ)) :
    Measurable fun ω : envSpace d =>
      limMetric fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutWMod γ ξ n ω + f)) :=
  measurable_limMetric fun n => measurable_envCutMetricCritMod hDm hγ hξ n f

omit [NeZero d] in
/-- On `critGood` the critical environment metric equals its measurable modification. -/
theorem envMetricCrit_eq_mod {ω : envSpace d} (hω : ω ∈ critGood d ξ) (f : C(Rd d, ℝ)) :
    envMetricCrit D γ ξ ω f =
      limMetric fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutWMod γ ξ n ω + f)) := by
  simp only [envMetricCrit, critCutWMod_of_mem hω]

/-- **The critical environment metric is a random variable**: `ω ↦ envMetricCrit D γ ξ ω f` is
`critLaw`-almost-everywhere measurable (equal a.s. to the measurable modification), for every `γ > 0`, every law
`μG` of the residual field and every continuous `f`. No Cauchy property is needed. -/
theorem aemeasurable_envMetricCrit (hDm : Measurable D) (hγ : 0 < γ) (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (f : C(Rd d, ℝ)) :
    AEMeasurable (fun ω => envMetricCrit D γ ξ ω f) (critLaw d ξ μG) := by
  refine ⟨_, measurable_envMetricCritMod hDm hγ hξ f, ?_⟩
  filter_upwards [(ae_critGood_critLaw (μG := μG) hξ).2] with ω hω
  exact envMetricCrit_eq_mod hω f

/-- The cut-off metrics themselves are `critLaw`-almost-everywhere measurable. -/
theorem aemeasurable_envCutMetricCrit (hDm : Measurable D) (hγ : 0 < γ) (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (n : ℕ) (f : C(Rd d, ℝ)) :
    AEMeasurable (fun ω => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW γ ξ n ω + f)))
      (critLaw d ξ μG) := by
  refine ⟨_, measurable_envCutMetricCritMod hDm hγ hξ n f, ?_⟩
  filter_upwards [(ae_critGood_critLaw (μG := μG) hξ).2] with ω hω
  simp only [critCutWMod_of_mem hω]

end Measurability

/-! ### The limit is a length metric (toward `cd.s5.1.root-completion#geodesic`, conditional) -/

section Geodesic

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **Length property of the critical environment metric**, conditional on the RC headline for `f` (`hMC`, a.s. Cauchy
property) and on properness of the limit (`hprop`, RCP's clause): almost surely the critical environment metric is a
length metric (each cut-off is a Weyl scaling, hence a length metric; CDL's `isLength_limMetric`). With R12a's
headline as `hβ`. -/
theorem ae_isLength_envMetricCrit_of (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hβ : (critLaw d ξ (Field.residualLaw d)).map (brownianPart ξ) = envLaw₀ d 0 (Field.residualLaw d))
    (f : C(Rd d, ℝ))
    (hMC : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      IsMonoCauchy fun n =>
        D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f)))
    (hprop : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      ProperSpace (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).Space) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).IsLength := by
  filter_upwards [ae_weyl_brownianPart hD hβ, hMC, hprop] with ω hW hM hP
  have : ProperSpace (limMetric fun n =>
      D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f))).Space := hP
  exact PB12.isLength_limMetric hM fun n => isLength_of_eq_weylScale _ fun z w => (hW _ z w).symm

end Geodesic

/-! ### A sufficient condition in the form of the root-completion node: a continuous completion exists -/

section Completion

variable {d : ℕ}

/-- A continuous metric is small near the diagonal point `(0, 0)`. -/
theorem exists_rad_le (L : ContMetric d) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Rd d, ‖u‖ ≤ r → L.1 (u, 0) ≤ ε := by
  have hc := L.continuous_apply.continuousAt (x := ((0 : Rd d), (0 : Rd d)))
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδε⟩ := hc ε hε
  refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
  have hd : dist (u, (0 : Rd d)) ((0 : Rd d), (0 : Rd d)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg u)]
    linarith
  have h1 := hδε hd
  rw [ContMetric.apply_self, Real.dist_eq, sub_zero] at h1
  exact le_of_lt (lt_of_abs_lt h1)

/-- **Domination criterion**: cut-off metrics dominated at the root by ONE continuous metric are uniformly continuous at
the root. -/
theorem rootCont_of_le {M : ℕ → ContMetric d} {L : ContMetric d} (hle : ∀ n (u : Rd d), (M n).1 (u, 0) ≤ L.1 (u, 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (u : Rd d), ‖u‖ ≤ r → (M n).1 (u, 0) ≤ ε := by
  intro ε hε
  obtain ⟨r, hr, h⟩ := exists_rad_le L hε
  exact ⟨r, hr, fun n u hu => (hle n u).trans (h u hu)⟩

/-- A Weyl scaling by a weight below the singular one is dominated by any continuous length metric that is a local Weyl
model of the singular weight (CDL's identification `IsLocalWeylModel.ofReal_eq_singWeylScale` and
`weylScale_le_singWeylScale`). -/
theorem le_of_isLocalWeylModel {ξ : ℝ} {φ : Rd d → ℝ} {D₀ D₁ M : ContMetric d} {c : C(Rd d, ℝ)}
    (hloc : Rooting.IsLocalWeylModel ξ φ 0 D₀ D₁) (hlen : D₁.IsLength)
    (hbdd : ∃ b r, 0 < r ∧ ∀ y, y ≠ 0 → dist y 0 < r → b ≤ ξ * φ y)
    (hW : ∀ z w, ENNReal.ofReal (M.1 (z, w)) = weylScale ξ c D₀ z w)
    (hc : ∀ y, y ≠ 0 → ξ * c y ≤ ξ * φ y) (z w : Rd d) : M.1 (z, w) ≤ D₁.1 (z, w) := by
  have h1 := Rooting.weylScale_le_singWeylScale (M := D₀) (x := 0) hc z w
  rw [← hW, ← hloc.ofReal_eq_singWeylScale hlen hbdd] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (D₁.nonneg _ _)).1 h1

/-- The singular critical weight `−γ log |z| + P(2u⁻)(z) − ξ⁻¹ log J₀ + f(z)` (its value at `0` is irrelevant). -/
def critSingW [NeZero d] (γ ξ : ℝ) (ω : envSpace d) (f : C(Rd d, ℝ)) (z : Rd d) : ℝ :=
  -γ * Real.log ‖z‖ + radCorr ξ ω z - ξ⁻¹ * Real.log (jInt ξ ω 0) + f z

variable [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **The completion statement** (the conclusion of `cd.s5.1.root-completion` in metric form): for every continuous `f`,
almost surely the punctured local Weyl metric `e^{ξ φ}·D(h(βω))` on `ℝ^d ∖ {0}`, `φ = critSingW`, is the restriction
of a continuous length metric on `ℝ^d` (the completion adds exactly one point, with the Euclidean topology). -/
def CritCompletionStatement (d : ℕ) [NeZero d] (ξ : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∃ D₁ : ContMetric d, D₁.IsLength ∧
    Rooting.IsLocalWeylModel ξ (critSingW (Real.sqrt (2 * d)) ξ ω f) 0 (D (Field.envField 0 (brownianPart ξ ω))) D₁

/-- **Completion ⇒ uniform root continuity**: every cut-off metric is dominated by the completed metric. -/
theorem rootCont_of_completion (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hβ : (critLaw d ξ (Field.residualLaw d)).map (brownianPart ξ) = envLaw₀ d 0 (Field.residualLaw d))
    (hcomp : CritCompletionStatement d ξ D) : CritRootContStatement d ξ D := by
  have hγ : 0 < Real.sqrt (2 * (d : ℝ)) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.sqrt_pos.2 (by linarith)
  intro f
  filter_upwards [ae_weyl_brownianPart hD hβ, (ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2, hcomp f]
    with ω hW hω hc
  obtain ⟨D₁, hlen, hloc⟩ := hc
  set γ := Real.sqrt (2 * (d : ℝ)) with hγdef
  have hbdd : ∃ b r, 0 < r ∧ ∀ y : Rd d, y ≠ 0 → dist y 0 < r → b ≤ ξ * critSingW γ ξ ω f y := by
    obtain ⟨δ, hδ, hT⟩ := exists_le_sing hγ hξ hω 0
    have hf := f.continuous.continuousAt (x := (0 : Rd d))
    rw [Metric.continuousAt_iff] at hf
    obtain ⟨r₁, hr₁, hf1⟩ := hf 1 one_pos
    refine ⟨ξ * (-(ξ⁻¹ * Real.log (jInt ξ ω 0)) + (f 0 - 1)), min δ r₁, lt_min hδ hr₁, fun y hy hyr => ?_⟩
    have h1 := hT y hy (by rw [← dist_zero_right]; exact hyr.trans_le (min_le_left _ _))
    have h2 := hf1 (hyr.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h2
    have h3 : f 0 - 1 ≤ f y := by linarith [(abs_lt.1 h2).1]
    refine mul_le_mul_of_nonneg_left ?_ hξ.le
    simp only [critSingW]
    linarith
  refine rootCont_of_le (L := D₁) fun n u => le_of_isLocalWeylModel hloc hlen hbdd
    (fun z w => (hW (critCutW γ ξ n ω + f) z w).symm) (fun y hy => ?_) u 0
  refine mul_le_mul_of_nonneg_left ?_ hξ.le
  rw [ContinuousMap.add_apply, critCutW_apply (continuous_cutF hγ hξ hω n)]
  simp only [cutF, hy, ↓reduceIte, critSingW]
  linarith [min_le_left (-γ * Real.log ‖y‖ + radCorr ξ ω y) (γ * Real.log ((n : ℝ) + 1))]

/-- **The RC headline from the completion statement** (closes no node; extra hypotheses: R12a's headline verbatim and
`CritCompletionStatement`, the metric form of the root-completion node's conclusion). -/
theorem ae_isMonoCauchy_critCut_of_completion (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hR12a : ∀ (d : ℕ) {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      (critLaw d ξ μG).map (brownianPart ξ) = envLaw₀ d 0 μG)
    (hcomp : CritCompletionStatement d ξ D) (f : C(Rd d, ℝ)) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      IsMonoCauchy fun n =>
        D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f)) :=
  ae_isMonoCauchy_critCut_of_rootCont hd hξ hD hR12a
    (rootCont_of_completion hd hξ hD (hR12a d (μG := Field.residualLaw d) hξ) hcomp) f

/-- **Converse (Cauchy property and properness ⇒ completion)**: at an environment of `critGood` where (III) holds at
`h(βω)`, the cut-offs are `IsMonoCauchy` and the limit is proper, the critical environment metric itself is a continuous
length metric that is a local Weyl model of the singular weight at `0`. -/
theorem completion_of_isMonoCauchy (hd : 2 ≤ d) (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (hW : ∀ (g : C(Rd d, ℝ)) (z w : Rd d), weylScale ξ g (D (Field.envField 0 (brownianPart ξ ω))) z w =
        ENNReal.ofReal ((D (addFun (Field.envField 0 (brownianPart ξ ω)) g)).1 (z, w)))
    (f : C(Rd d, ℝ))
    (hM : IsMonoCauchy fun n =>
      D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f)))
    (hP : ProperSpace (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).Space) :
    (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).IsLength ∧
      Rooting.IsLocalWeylModel ξ (critSingW (Real.sqrt (2 * d)) ξ ω f) 0
        (D (Field.envField 0 (brownianPart ξ ω))) (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f) := by
  have hγ : 0 < Real.sqrt (2 * (d : ℝ)) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.sqrt_pos.2 (by linarith)
  set γ := Real.sqrt (2 * (d : ℝ)) with hγdef
  set h₀ := Field.envField 0 (brownianPart ξ ω) with hh₀
  have hc : ∀ n, Continuous (cutF γ ξ n ω) := continuous_cutF hγ hξ hω
  have hWn : ∀ n z w, ENNReal.ofReal ((D (addFun h₀ (critCutW γ ξ n ω + f))).1 (z, w)) =
      weylScale ξ (critCutW γ ξ n ω + f) (D h₀) z w := fun n z w => (hW _ z w).symm
  have : ProperSpace (limMetric fun n => D (addFun h₀ (critCutW γ ξ n ω + f))).Space := hP
  refine ⟨PB12.isLength_limMetric hM fun n => isLength_of_eq_weylScale _ (hWn n), fun y hy => ?_⟩
  have hr : 0 < ‖y‖ / 2 := by have := norm_pos_iff.2 hy; positivity
  obtain ⟨N, hN⟩ := cutF_eq_sing_eventually hγ hξ hω hr
  set U : Set (Rd d) := {x | ‖y‖ / 2 < ‖x‖} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU : ∀ x ∈ U, ‖y‖ / 2 ≤ ‖x‖ := fun x hx => le_of_lt hx
  refine ⟨U, critCutW γ ξ N ω + f, D (addFun h₀ (critCutW γ ξ N ω + f)), hUo, ?_, ?_, fun u hu => ?_, hWn N,
    fun a _ b _ => ?_⟩
  · show ‖y‖ / 2 < ‖y‖
    linarith
  · show ¬ (‖y‖ / 2 < ‖(0 : Rd d)‖)
    rw [norm_zero]
    linarith
  · rw [ContinuousMap.add_apply, critCutW_apply (hc N), hN N le_rfl u (hU u hu)]
    simp only [critSingW]
  · have hint : (limMetric fun n => D (addFun h₀ (critCutW γ ξ n ω + f))).internal U =
        (D (addFun h₀ (critCutW γ ξ N ω + f))).internal U := by
      refine PB12.internal_limMetric_eq hM fun n hn P hP hPU => ?_
      rw [ContMetric.len_def, ContMetric.len_def,
        curveLength_eq_weightedLength_of_weyl (hWn n) hP, curveLength_eq_weightedLength_of_weyl (hWn N) hP]
      refine weightedLength_congr_weight fun s hs => ?_
      simp only [Function.comp_apply, ContMetric.weylWeight_pt, ContinuousMap.add_apply]
      rw [critCutW_apply (hc n), critCutW_apply (hc N), hN n hn _ (hU _ (hPU hs)), hN N le_rfl _ (hU _ (hPU hs))]
    show (limMetric fun n => D (addFun h₀ (critCutW γ ξ n ω + f))).internal U a b = _
    rw [hint]

/-- **Almost-sure converse**: given R12a's map equation, the RC headline for `f` and properness of the limit for `f`
(RCP's clause), the completion statement holds for `f`. Together with `rootCont_of_completion`, the RC headline (for all
`f`) is equivalent, modulo properness, to the completion statement. -/
theorem ae_completion_of_isMonoCauchy (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hβ : (critLaw d ξ (Field.residualLaw d)).map (brownianPart ξ) = envLaw₀ d 0 (Field.residualLaw d))
    (f : C(Rd d, ℝ))
    (hMC : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      IsMonoCauchy fun n =>
        D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f)))
    (hprop : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      ProperSpace (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).Space) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∃ D₁ : ContMetric d, D₁.IsLength ∧
      Rooting.IsLocalWeylModel ξ (critSingW (Real.sqrt (2 * d)) ξ ω f) 0
        (D (Field.envField 0 (brownianPart ξ ω))) D₁ := by
  filter_upwards [ae_weyl_brownianPart hD hβ, (ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2, hMC, hprop]
    with ω hW hω hM hP
  exact ⟨_, completion_of_isMonoCauchy hd hξ hω hW f hM hP⟩

end Completion

end CriticalCase.CD.Radial.RootCompletion
