import CriticalCase.CD.Rooting.RootSampler
import CriticalCase.CD.Rooting.RootedWeyl
import CriticalCase.CD.Radial.RootCompletion
import CriticalCase.CD.Radial.EnvMeasurable
import CriticalCase.CD.Deficit.SumPlug
import ConformalDimension.Rooting.RFieldIdentity
import ConformalDimension.Rooting.RootTranslate
import ConformalDimension.Rooting.LocalComparisonTranslate
import HigherDimLQGMetric.Metric.WeylCompose
import HigherDimLQGMetric.Sharp.ScaledMetric
import CriticalCase.CD.Rooting.RootedPlug
import CriticalCase.CD.Rooting.RootConst

/-!
# ID: the environment sampler and the metric identification at a root (packet P-CD-E-ID-r2)

Plan `planning/PLAN-CD-ENDGAME.md`, step ID (rulings CR28, CR29); normative statement `-- STEP ID` of
`planning/drafts/PLAN-CD-ENDGAME/Probe.lean`. Source: CD l. 1168–1198 ((7.7)–(7.8) and the identification of the rooted
metric with `e^{ξφ}·D(h(βS))`). Report: `planning/reports/P-CD-E-ID-r2.md`.

**Status: PROVED.** `exists_rootSampler_of (hRLW : RootedWeylStatement) (hCC : RootConstStatement)` proves the probe
text from RLW's probe statement and CCREP's `exists_rootConst` statement (report `P-CD-E-ID.md` §3), both copied
verbatim as propositions (rule D-6). Both predecessors have landed (`RootedPlug.lean`, `RootConst.lean`), so the
probe's `exists_rootSampler` follows by one application.

Witnesses: `S := rootSampler P W` (landed, `RootSampler.lean`), `f₀ := idrF0 d = γ P(t ↦ t⁺)`, and `cc := idrCC cc₀ ξ =
cc₀ + ξ⁻¹ log J̃ + γ c_K` (CR29's `cc₀ + ξ⁻¹ log J̃ − γ m₁` with `m₁ = −c_K`). Here `J̃ = idrJF` is a measurable inward
integral that equals `J_X` on band fields with continuous slices.

Proof of the identification (clause 6), for a.e. `x` and a.s. `q`:
* `τ_x h̄ = h^{(3.1)}(W^x) + c` with `c = coarsePt + h̄(θ)` (`ae_affineComp_hbar`), and `τ_x D(h̄) = D(τ_x h̄)`
  (`ae_eq_affine_translate`);
* on the balls `V_i = B(c_i, r_i)` of a countable basis of `ℝ^d ∖ {0}` (`IdrIdx`, `idr_basis`), the field of the
  Brownian part of `S x q` is `h(Env(W^x)) − Δ_i`, where `Δ_i` is a continuous truncation of `P(B − w_{βS})`
  (`idr_restrict_eq`). Locality (II) turns this into equality of internal metrics. It is used once for both sides,
  through a fair-coin mixture (`idr_exists_locality_pair`), and transferred by the laws of `β ∘ S` (`idr_ae_of_envLaw0`)
  and of the environment pair (`idr_ae_of_envPair`);
* the path identity `1_{t≤0} ζ(−t) + B(t) − w_{βS}(t) = γ t⁺ − γ t + 2 min(u(t), 0)` (`idr_path_identity`) gives the
  weight identity on each ball (`idr_weight_eq`). Together with the J-cancellation `J̃ = realJ = J₀(S x q)`, it gives
  the deterministic core `idr_isLocalWeylModel_core`.

**Copies, made to avoid import cycles.** `idr_barrierEnvLaw_ac` reproves `barrierEnvLaw ≪ critLaw` (RCB's
`RootCompletionPlug` will import this file). `idrApx`, `idrJF`, … copy RID2's `J̃` machinery
(`Main/RootedLocalBound.lean` is downstream of ID). `idrPastPath`, `idr_projP_pastPath`, `idr_rootFieldDens_add` copy
RID's scratch `planning/drafts/P-CD-RID/Defect.lean`. `idr_ofReal_transl_eq_weylScale` copies
`RootCompletionPlug.ofReal_transl_eq_weylScale` (same reason).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open CriticalCase.CD.Radial

/-! ### Deterministic metric facts -/

section DetMetric

variable {d : ℕ}

/-- **Shrinking an internal-metric identity**: equal internal metrics on `U` give equal internal metrics on every
`V ⊆ U` (lengths of curves in `U` agree). -/
theorem idr_internal_eq_of_subset {D₁ D₂ : ContMetric d} {U V : Set (Rd d)}
    (h : ∀ a ∈ U, ∀ b ∈ U, D₁.internal U a b = D₂.internal U a b) (hVU : V ⊆ U) (a b : Rd d) :
    D₁.internal V a b = D₂.internal V a b := by
  rw [ContMetric.internal_eq_iInf_len, ContMetric.internal_eq_iInf_len]
  refine iInf_congr fun P => iInf_congr fun hc => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun hPV => ?_
  rw [ContMetric.len_def, ContMetric.len_def]
  exact curveLength_eq_of_internal_eq h hc fun τ hτ => hVU (hPV hτ)

/-- **Translation commutes with Weyl scaling** (copy of RCB's `ofReal_transl_eq_weylScale`; RCB's module is a
consumer of this step). -/
theorem idr_ofReal_transl_eq_weylScale {ξ : ℝ} {g : C(Rd d, ℝ)} {M₁ M₂ : ContMetric d}
    (hM : ∀ a b, ENNReal.ofReal (M₂.1 (a, b)) = weylScale ξ g M₁ a b) (x a b : Rd d) :
    ENNReal.ofReal ((ConformalDimension.Rooting.transl x M₂).1 (a, b)) =
      weylScale ξ (g.comp (ContMetric.affineMap 1 x)) (ConformalDimension.Rooting.transl x M₁) a b := by
  rw [ConformalDimension.Rooting.transl_apply, hM, weylScale_affine one_ne_zero x M₁ a b,
    ContMetric.affineMap_apply, ContMetric.affineMap_apply, one_smul, one_smul]

/-- The internal metric of a translate. -/
theorem idr_internal_transl (x : Rd d) (M : ContMetric d) (V : Set (Rd d)) (a b : Rd d) :
    (ConformalDimension.Rooting.transl x M).internal V a b =
      M.internal ((fun u => u + x) '' V) (a + x) (b + x) := by
  rw [ConformalDimension.Rooting.transl, ContMetric.internal_affine]
  simp only [one_smul]

/-- **The deterministic core of ID.** Let `M_R` be a local Weyl model of `ψ_ζ` at `x` over `M_h` (RLW), with
`τ_x M_h = D(F₁ + c)` (coordinate change at the fixed root plus `τ_x h̄ = h^{(3.1)}(W^x) + c_x`), where (III) holds at
`F₁` and at `A`. Suppose that on every set `V` of a family `𝒱` the internal metrics of `D(A)` and `D(F₁ − Δ_V)` agree
(locality), that `ψ_ζ(· + x) + c + Δ_V = φ` on `V` (the field identity), and that `𝒱` is a basis of the punctured
space. Then `τ_x M_R` is a local Weyl model of `φ` at `0` over `D(A)`. -/
theorem idr_isLocalWeylModel_core {ξ : ℝ} {D : DistRd d → ContMetric d} {x : Rd d} {ψζ φ : Rd d → ℝ}
    {Mh MR : ContMetric d} {F₁ A : DistRd d} {c : ℝ} {ι : Type*} {V : ι → Set (Rd d)}
    {Δ : ι → C(Rd d, ℝ)}
    (hloc : ConformalDimension.Rooting.IsLocalWeylModel ξ ψζ x Mh MR)
    (htr : ConformalDimension.Rooting.transl x Mh = D (addConst F₁ c))
    (hWF : ∀ (f : C(Rd d, ℝ)) (z w : Rd d), weylScale ξ f (D F₁) z w = ENNReal.ofReal ((D (addFun F₁ f)).1 (z, w)))
    (hWA : ∀ (f : C(Rd d, ℝ)) (z w : Rd d), weylScale ξ f (D A) z w = ENNReal.ofReal ((D (addFun A f)).1 (z, w)))
    (hVo : ∀ i, IsOpen (V i))
    (hV : ∀ i, ∀ z ∈ V i, ∀ w ∈ V i, (D A).internal (V i) z w = (D (addFun F₁ (-Δ i))).internal (V i) z w)
    (hφ : ∀ i, ∀ u ∈ V i, ψζ (u + x) + c + Δ i u = φ u)
    (hbasis : ∀ y : Rd d, y ≠ 0 → ∀ O : Set (Rd d), IsOpen O → y ∈ O → ∃ i, y ∈ V i ∧ V i ⊆ O ∧ (0 : Rd d) ∉ V i) :
    ConformalDimension.Rooting.IsLocalWeylModel ξ φ 0 (D A) (ConformalDimension.Rooting.transl x MR) := by
  intro y hy
  have hyx : y + x ≠ x := fun h => hy (by simpa using h)
  obtain ⟨U', ψ', E', hU', hyU', -, hψ', hE', hint'⟩ := hloc (y + x) hyx
  have hO : IsOpen ((fun u => u + x) ⁻¹' U') := hU'.preimage (continuous_id.add continuous_const)
  obtain ⟨i, hyi, hiO, h0i⟩ := hbasis y hy _ hO hyU'
  set g : C(Rd d, ℝ) := ψ'.comp (ContMetric.affineMap 1 x) + ContinuousMap.const (Rd d) c with hg
  set ψ : C(Rd d, ℝ) := g + Δ i with hψ
  refine ⟨V i, ψ, D (addFun A ψ), hVo i, hyi, h0i, fun u hu => ?_, fun a b => (hWA ψ a b).symm,
    fun a ha b hb => ?_⟩
  · have hux : u + x ∈ U' := hiO hu
    simp only [hψ, hg, ContinuousMap.add_apply, ContinuousMap.comp_apply, ContMetric.affineMap_apply, one_smul,
      ContinuousMap.const_apply]
    rw [hψ' _ hux]
    exact hφ i u hu
  · -- the translate of `E'` is `e^{ξ g}·D(F₁)`, hence `e^{ξ ψ}·D(F₁ − Δ)`
    have hsub : (fun u => u + x) '' V i ⊆ U' := by
      rintro _ ⟨u, hu, rfl⟩
      exact hiO hu
    have h1 : (ConformalDimension.Rooting.transl x MR).internal (V i) a b =
        (ConformalDimension.Rooting.transl x E').internal (V i) a b := by
      rw [idr_internal_transl, idr_internal_transl]
      exact idr_internal_eq_of_subset hint' hsub _ _
    have hc : ∀ z w, ENNReal.ofReal ((D (addConst F₁ c)).1 (z, w)) =
        weylScale ξ (ContinuousMap.const (Rd d) c) (D F₁) z w := fun z w => by
      rw [hWF]; rfl
    have hT : ∀ z w, ENNReal.ofReal ((ConformalDimension.Rooting.transl x E').1 (z, w)) =
        weylScale ξ g (D F₁) z w := fun z w => by
      rw [idr_ofReal_transl_eq_weylScale hE' x z w, htr, weylScale_of_eq_weylScale hc]
    have hM₂ : ∀ z w, ENNReal.ofReal ((D (addFun F₁ (-Δ i))).1 (z, w)) = weylScale ξ (-Δ i) (D F₁) z w :=
      fun z w => (hWF _ z w).symm
    have hT' : ∀ z w, ENNReal.ofReal ((ConformalDimension.Rooting.transl x E').1 (z, w)) =
        weylScale ξ ψ (D (addFun F₁ (-Δ i))) z w := fun z w => by
      rw [hT, weylScale_of_eq_weylScale hM₂]
      congr 1
      ext u
      simp only [hψ, ContinuousMap.add_apply, ContinuousMap.neg_apply]
      ring
    rw [h1]
    exact internal_weyl_eq_of_internal_eq (hVo i) hT' (fun z w => (hWA ψ z w).symm)
      (fun z hz w hw => (hV i z hz w hw).symm) (fun _ _ => rfl) a b

end DetMetric

/-! ### A measurable inward integral of a band function (copy of RID2's `jF`; RID2's module is a consumer) -/

section JF

variable {d : ℕ}

/-- Finite-range approximations of the points of `ℝ × ℝ^d`. -/
def idrApx (n : ℕ) : SimpleFunc (ℝ × Rd d) (ℝ × Rd d) :=
  SimpleFunc.approxOn id measurable_id univ 0 (mem_univ _) n

theorem idr_tendsto_apx (p : ℝ × Rd d) : Tendsto (fun n => idrApx n p) atTop (𝓝 p) :=
  SimpleFunc.tendsto_approxOn measurable_id (mem_univ _) (by rw [closure_univ]; exact mem_univ _)

theorem idr_measurable_eval_simpleFunc (a : SimpleFunc (ℝ × Rd d) (ℝ × Rd d)) :
    Measurable fun q : (ℝ × Rd d) × (ℝ × Rd d → ℝ) => q.2 (a q.1) := by
  have e : (fun q : (ℝ × Rd d) × (ℝ × Rd d → ℝ) => q.2 (a q.1)) = fun q =>
      ∑ v ∈ a.range, (a ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) q.1 * q.2 v := by
    funext q
    rw [Finset.sum_eq_single (a q.1)]
    · rw [indicator_of_mem (show q.1 ∈ a ⁻¹' {a q.1} from rfl), one_mul]
    · intro v _ hv
      rw [indicator_of_notMem (show q.1 ∉ a ⁻¹' {v} from fun h => hv h.symm), zero_mul]
    · intro h
      exact absurd (a.mem_range_self q.1) h
  rw [e]
  refine Finset.measurable_sum _ fun v _ => ?_
  exact ((measurable_const.indicator (a.measurableSet_fiber v)).comp measurable_fst).mul
    ((measurable_pi_apply v).comp measurable_snd)

/-- **A measurable inward integral of a band function** at the root `x` (in `[0, ∞]`); equal to
`∫_0^∞ e^{ξ(F(t, x) − γ t)} dt` when `F` is continuous at every `(t, x)`, `t > 0`. -/
def idrJF (ξ γ : ℝ) (x : Rd d) (F : ℝ × Rd d → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), liminf (fun n => ENNReal.ofReal (Real.exp (ξ * (F (idrApx n (t, x)) - γ * t)))) atTop

theorem idr_measurable_jF (ξ γ : ℝ) : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) => idrJF ξ γ p.1 p.2 := by
  refine Measurable.lintegral_prod_right' (f := fun q : (Rd d × (ℝ × Rd d → ℝ)) × ℝ =>
    liminf (fun n => ENNReal.ofReal (Real.exp (ξ * (q.1.2 (idrApx n (q.2, q.1.1)) - γ * q.2)))) atTop) ?_
  refine Measurable.liminf fun n => ?_
  have h1 : Measurable fun q : (Rd d × (ℝ × Rd d → ℝ)) × ℝ => q.1.2 (idrApx n (q.2, q.1.1)) :=
    (idr_measurable_eval_simpleFunc (idrApx n)).comp
      ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (h1.sub (measurable_const.mul measurable_snd))))

theorem idr_jF_eq_of_continuousAt {ξ γ : ℝ} {x : Rd d} {F : ℝ × Rd d → ℝ}
    (hF : ∀ t : ℝ, 0 < t → ContinuousAt F (t, x)) :
    idrJF ξ γ x F = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ξ * (F (t, x) - γ * t))) := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  refine Tendsto.liminf_eq ?_
  have h1 : Tendsto (fun n => F (idrApx n (t, x))) atTop (𝓝 (F (t, x))) :=
    (hF t ht).tendsto.comp (idr_tendsto_apx (t, x))
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
    (tendsto_const_nhds.mul (h1.sub tendsto_const_nhds)))

/-- At a band function continuous at every `(t, x)`, `t > 0`, `(jF).toReal` is the inward integral (Bochner, with
its junk value `0` exactly when the lower integral is `∞`). -/
theorem idr_toReal_jF_eq {ξ γ : ℝ} {x : Rd d} {F : ℝ × Rd d → ℝ} (hF : ∀ t : ℝ, 0 < t → ContinuousAt F (t, x))
    (hFm : Measurable fun t : ℝ => F (t, x)) :
    (idrJF ξ γ x F).toReal = ∫ t in Ioi (0 : ℝ), Real.exp (ξ * (F (t, x) - γ * t)) := by
  have hm : Measurable fun t : ℝ => Real.exp (ξ * (F (t, x) - γ * t)) :=
    Real.measurable_exp.comp (measurable_const.mul (hFm.sub (measurable_const.mul measurable_id)))
  rw [idr_jF_eq_of_continuousAt hF, integral_eq_lintegral_of_nonneg_ae (f := fun t => Real.exp (ξ * (F (t, x) - γ * t)))
    (Eventually.of_forall fun t => (Real.exp_pos _).le) hm.aestronglyMeasurable]

/-- Continuity of the rooted band at positive scales (copy of RID2's `continuousAt_rootBand`). -/
theorem idr_continuousAt_rootBand (γ : ℝ) (x : Rd d) {F : ℝ → Rd d → ℝ}
    (hF : Continuous fun p : ℝ × Rd d => F p.1 p.2) {X : ℝ → ℝ} (hX : Continuous X) {t : ℝ} (ht : 0 < t)
    (y : Rd d) : ContinuousAt (fun p : ℝ × Rd d => CriticalCase.Chaos.rootBand γ x F X p.1 p.2) (t, y) := by
  set c : ℝ → ℝ := fun u => X u - F u x with hcdef
  have hc : Continuous c := hX.sub (hF.comp (continuous_id.prodMk continuous_const))
  have hsub : Continuous fun p : ℝ × Rd d => p.2 - x := continuous_snd.sub continuous_const
  have h2 : Continuous fun p : ℝ × Rd d => ConformalDimension.Chaos.bandG p.1 (p.2 - x) :=
    ConformalDimension.Chaos.continuous_bandG.comp (continuous_fst.prodMk hsub)
  have h3 : Continuous fun p : ℝ × Rd d => CriticalCase.Chaos.Rooting.kap p.1 (p.2 - x) :=
    (CriticalCase.Chaos.Rooting.continuous_kap (d := d)).comp (f := fun p : ℝ × Rd d => (p.1, p.2 - x))
      (continuous_fst.prodMk hsub)
  have h4 : Continuous fun p : ℝ × Rd d =>
      ∫ u in (0 : ℝ)..p.1, c u * CriticalCase.Chaos.Rooting.kapD u (p.2 - x) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × Rd d) (u : ℝ) => c u * CriticalCase.Chaos.Rooting.kapD u (p.2 - x)) ?_ continuous_fst
    exact (hc.comp continuous_snd).mul (CriticalCase.Chaos.Rooting.continuous_kapD.comp
      (continuous_snd.prodMk (continuous_fst.snd.sub continuous_const)))
  have hg : Continuous fun p : ℝ × Rd d => F p.1 p.2 + γ * ConformalDimension.Chaos.bandG p.1 (p.2 - x) +
      (CriticalCase.Chaos.Rooting.kap p.1 (p.2 - x) * c p.1 -
        ∫ u in (0 : ℝ)..p.1, c u * CriticalCase.Chaos.Rooting.kapD u (p.2 - x)) :=
    (hF.add (continuous_const.mul h2)).add ((h3.mul (hc.comp continuous_fst)).sub h4)
  refine hg.continuousAt.congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < (t, y).1 from ht)]
    with p hp
  simp only [CriticalCase.Chaos.rootBand]
  rw [CriticalCase.Chaos.Rooting.radialProj_of_pos x p.2 _ hp]

/-- **`J̃` at the rooted band is the canonical inward integral**, for every sample. -/
theorem idr_toReal_jF_rootedBand [NeZero d] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (ξ : ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) :
    (idrJF ξ (Real.sqrt (2 * d)) x (rootedBand P W x q)).toReal = Lemma71.realJ ξ q.2 := by
  have hX : Continuous fun u : ℝ => q.2 u.toNNReal := q.2.continuous.comp continuous_real_toNNReal
  have hF : Continuous fun p : ℝ × Rd d => CriticalCase.Chaos.bandPathFun P W q.1 p.1 p.2 :=
    MinkowskiContent.Field.continuous_bandField q.1
  unfold rootedBand
  rw [idr_jF_eq_of_continuousAt fun t ht => idr_continuousAt_rootBand _ x hF hX ht x]
  have e : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ξ * (CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x
      (CriticalCase.Chaos.bandPathFun P W q.1) (fun u => q.2 u.toNNReal) t x - Real.sqrt (2 * d) * t))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ξ * q.2 t.toNNReal)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [CriticalCase.CD.Rooting.rootBand_self_of_pos _ x _ _ ht, add_sub_cancel_left]
  rw [e, Lemma71.realJ, integral_eq_lintegral_of_nonneg_ae (f := fun s : ℝ => Real.exp (ξ * q.2 s.toNNReal))
    (Eventually.of_forall fun t => (Real.exp_pos _).le)
    (Real.continuous_exp.comp (continuous_const.mul hX)).aestronglyMeasurable]

end JF

/-! ### The deterministic weight `f₀`, cut-offs and truncated radial projections -/

section Kernel

variable {d : ℕ}

/-- `|t₊ k̇(z, t)| ≤ C R² e^{-t} 1_{t ≥ 0}` for `‖z‖ ≤ R`. -/
theorem idr_abs_max_mul_kdot_le {C R : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (x : Rd d) (t : ℝ), |Field.kdot x t| ≤ C * (Real.exp (-t) * ‖x‖) ^ 2) {z : Rd d} (hz : ‖z‖ ≤ R)
    (t : ℝ) : ‖max t 0 * Field.kdot z t‖ ≤ (Ici (0 : ℝ)).indicator (fun t => C * R ^ 2 * Real.exp (-t)) t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [max_eq_right ht.le, zero_mul, norm_zero, indicator_of_notMem (fun h => absurd (mem_Ici.1 h) (not_le.2 ht))]
  · rw [max_eq_left ht, indicator_of_mem (mem_Ici.2 ht), Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
    have hR : 0 ≤ R := (norm_nonneg z).trans hz
    have h1 := hC z t
    have h2 : (Real.exp (-t) * ‖z‖) ^ 2 ≤ Real.exp (-t) ^ 2 * R ^ 2 := by
      rw [mul_pow]; gcongr
    have h3 : t * Real.exp (-t) ^ 2 ≤ Real.exp (-t) := by
      have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hpos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      calc t * Real.exp (-t) ^ 2 = (t * Real.exp (-t)) * Real.exp (-t) := by ring
        _ ≤ 1 * Real.exp (-t) := by
            gcongr
            calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) := by gcongr
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = Real.exp (-t) := one_mul _
    calc t * |Field.kdot z t| ≤ t * (C * (Real.exp (-t) * ‖z‖) ^ 2) := by gcongr
      _ ≤ t * (C * (Real.exp (-t) ^ 2 * R ^ 2)) := by gcongr
      _ = C * R ^ 2 * (t * Real.exp (-t) ^ 2) := by ring
      _ ≤ C * R ^ 2 * Real.exp (-t) := by gcongr

/-- `z ↦ P(t ↦ t₊)(z)` is continuous on all of `ℝ^d` (at `0` it is the junk value `0`, and `P(t₊)(z) = O(‖z‖²)`). -/
theorem idr_continuous_projP_pos : Continuous fun z : Rd d => Field.projP (fun t => max t 0) z := by
  obtain ⟨C, hC0, hC⟩ := Field.exists_abs_kdot_le (d := d)
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  refine continuousAt_of_dominated (bound := (Ici (0 : ℝ)).indicator fun t => C * (‖z₀‖ + 1) ^ 2 * Real.exp (-t))
    (Eventually.of_forall fun z => ((continuous_id.max continuous_const).measurable.mul
      ((Field.continuous_kdot (d := d)).comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable)
    ?_ ?_ (Eventually.of_forall fun t => ?_)
  · filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z hz
    refine Eventually.of_forall fun t => idr_abs_max_mul_kdot_le hC0 (fun x t => (hC x t).1) ?_ t
    have := norm_le_norm_add_norm_sub' z z₀
    rw [mem_ball, dist_eq_norm] at hz
    linarith
  · have hI : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa using exp_neg_integrableOn_Ioi 0 one_pos
    exact (integrable_indicator_iff measurableSet_Ici).2 (hI.const_mul _)
  · have hk : Continuous fun x : Rd d => Field.kdot x t :=
      (Field.continuous_kdot (d := d)).comp (continuous_id.prodMk continuous_const)
    exact (continuous_const.mul hk).continuousAt

/-- **The deterministic weight** `f₀ = γ P(t ↦ t₊)` (`γ = √(2d)`): continuous on `ℝ^d`, and
`f₀(z) = γ(log ‖z‖ − c_K) + γ P(t ↦ (−t)₊)(z)` off `0` (`projP_const_mul_id`). -/
def idrF0 (d : ℕ) : C(Rd d, ℝ) :=
  ⟨fun z => Real.sqrt (2 * d) * Field.projP (fun t => max t 0) z, continuous_const.mul idr_continuous_projP_pos⟩

theorem idrF0_apply (z : Rd d) : idrF0 d z = Real.sqrt (2 * d) * Field.projP (fun t => max t 0) z := rfl

/-- The cut-off `χ_{c,r}`: `1` on `B̄(c, r)`, `0` off `B(c, 2r)`. -/
def idrChi (c : Rd d) (r : ℝ) : C(Rd d, ℝ) :=
  ⟨fun z => max 0 (min 1 (2 - dist z c / r)), by fun_prop⟩

theorem idrChi_eq_one {c z : Rd d} {r : ℝ} (hr : 0 < r) (hz : dist z c ≤ r) : idrChi c r z = 1 := by
  show max 0 (min 1 (2 - dist z c / r)) = 1
  have : dist z c / r ≤ 1 := (div_le_one hr).2 hz
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem idrChi_eq_zero {c z : Rd d} {r : ℝ} (hr : 0 < r) (hz : 2 * r ≤ dist z c) : idrChi c r z = 0 := by
  show max 0 (min 1 (2 - dist z c / r)) = 0
  have : 2 ≤ dist z c / r := (le_div_iff₀ hr).2 (by linarith)
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- The truncation `v(max (min t 0) T)` of a path (bounded, hence of linear growth). -/
def idrClamp (T : ℝ) (v : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  v.comp ⟨fun t => max (min t 0) T, by fun_prop⟩

theorem idrClamp_apply (T : ℝ) (v : C(ℝ, ℝ)) (t : ℝ) : idrClamp T v t = v (max (min t 0) T) := rfl

theorem idr_linGrowth_clamp (T : ℝ) (v : C(ℝ, ℝ)) : Field.LinGrowth (idrClamp T v) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := min T 0) (b := max T 0)).exists_bound_of_continuousOn
    v.continuous.continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  have hm : max (min t 0) T ∈ Icc (min T 0) (max T 0) :=
    ⟨le_trans (min_le_left _ _) (le_max_right _ _),
      max_le (le_trans (min_le_right _ _) (le_max_right _ _)) (le_max_left _ _)⟩
  have h1 : |idrClamp T v t| ≤ max M 0 := by
    rw [idrClamp_apply, ← Real.norm_eq_abs]; exact (hM _ hm).trans (le_max_left _ _)
  have h2 : 0 ≤ max M 0 := le_max_right _ _
  nlinarith [abs_nonneg t]

theorem idr_measurable_projP_path (x : Rd d) : Measurable fun w : C(ℝ, ℝ) => Field.projP w x := by
  have hj : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 * Field.kdot x p.2 :=
    (continuous_eval.measurable).mul
      (((Field.continuous_kdot (d := d)).comp (continuous_const.prodMk continuous_id)).measurable.comp measurable_snd)
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

/-- Truncation does not change `P(v)(z)` for `‖z‖ > ρ`, `T = log ρ − log 2`, if `v` is constant on `[0, ∞)`. -/
theorem idr_projP_clamp {v : C(ℝ, ℝ)} (hv : ∀ t, 0 ≤ t → v t = v 0) {ρ : ℝ} (hρ : 0 < ρ) {z : Rd d}
    (hz : ρ < ‖z‖) : Field.projP (idrClamp (Real.log ρ - Real.log 2) v) z = Field.projP v z := by
  obtain ⟨C, -, hC⟩ := Field.exists_abs_kdot_le (d := d)
  unfold Field.projP
  congr 1
  funext t
  set T := Real.log ρ - Real.log 2 with hT
  by_cases ht : T ≤ t
  · rw [idrClamp_apply]
    congr 1
    rcases le_or_gt t 0 with h0 | h0
    · rw [min_eq_left h0, max_eq_left ht]
    · rw [min_eq_right h0.le, hv t h0.le]
      rcases le_or_gt T 0 with hT0 | hT0
      · rw [max_eq_left hT0]
      · rw [max_eq_right hT0.le, hv T hT0.le]
  · have h1 : Real.exp (-T) * ρ = 2 := by
      rw [show -T = Real.log 2 - Real.log ρ by rw [hT]; ring, Real.exp_sub, Real.exp_log two_pos,
        Real.exp_log hρ]
      field_simp
    have h2 : Real.exp (-T) < Real.exp (-t) := Real.exp_lt_exp.2 (by linarith)
    have h3 : Real.exp (-T) * ρ < Real.exp (-t) * ‖z‖ :=
      mul_lt_mul'' h2 hz (Real.exp_pos _).le hρ.le
    rw [(hC z t).2 (by linarith), mul_zero, mul_zero]

/-- A continuous function vanishing near `0` times a function continuous off `0` is continuous. -/
theorem idr_continuous_mul_of_eq_zero {χ : C(Rd d, ℝ)} {g : Rd d → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hχ : ∀ z : Rd d, ‖z‖ < ρ → χ z = 0) (hg : ContinuousOn g {z | z ≠ 0}) : Continuous fun z => χ z * g z := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  by_cases hz₀ : ‖z₀‖ < ρ
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz₀] with z hz
    rw [hχ z hz, zero_mul]
  · have hne : z₀ ≠ 0 := fun h => hz₀ (by rw [h, norm_zero]; exact hρ)
    exact χ.continuous.continuousAt.mul (hg.continuousAt (isOpen_compl_singleton.mem_nhds hne))

/-- **The truncated radial correction on the ball `B(c, r)`**: `χ_{c,r} · P(v(max (min · 0) T))`, `T = log(‖c‖ − 2r) −
log 2`; continuous for every path `v` (`2r < ‖c‖`). -/
def idrDelta (c : Rd d) (r : ℝ) (hr : 0 < r) (hc : 2 * r < ‖c‖) (v : C(ℝ, ℝ)) : C(Rd d, ℝ) :=
  ⟨fun z => idrChi c r z * Field.projP (idrClamp (Real.log (‖c‖ - 2 * r) - Real.log 2) v) z, by
    refine idr_continuous_mul_of_eq_zero (ρ := ‖c‖ - 2 * r) (by linarith) (fun z hz => idrChi_eq_zero hr ?_)
      (Field.continuousOn_projP (idr_linGrowth_clamp _ v) (idrClamp _ v).continuous.measurable)
    have := norm_sub_norm_le c z
    rw [dist_comm, dist_eq_norm]
    linarith⟩

theorem idrDelta_apply (c : Rd d) (r : ℝ) (hr : 0 < r) (hc : 2 * r < ‖c‖) (v : C(ℝ, ℝ)) (z : Rd d) :
    idrDelta c r hr hc v z =
      idrChi c r z * Field.projP (idrClamp (Real.log (‖c‖ - 2 * r) - Real.log 2) v) z := rfl

/-- On `B(c, r)` the truncated correction is `P(v)` (for `v` constant on `[0, ∞)`). -/
theorem idrDelta_eq_of_mem {c : Rd d} {r : ℝ} (hr : 0 < r) (hc : 2 * r < ‖c‖) {v : C(ℝ, ℝ)}
    (hv : ∀ t, 0 ≤ t → v t = v 0) {z : Rd d} (hz : z ∈ ball c r) :
    idrDelta c r hr hc v z = Field.projP v z := by
  rw [idrDelta_apply, idrChi_eq_one hr (le_of_lt hz), one_mul]
  refine idr_projP_clamp hv (by linarith) ?_
  have := norm_sub_norm_le c z
  rw [mem_ball, dist_comm, dist_eq_norm] at hz
  linarith

theorem idr_measurable_delta {α : Type*} [MeasurableSpace α] (c : Rd d) (r : ℝ) (hr : 0 < r) (hc : 2 * r < ‖c‖)
    {v : α → C(ℝ, ℝ)} (hv : Measurable v) : Measurable fun a => idrDelta c r hr hc (v a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
  simp only [idrDelta_apply]
  refine measurable_const.mul ((idr_measurable_projP_path z).comp ?_)
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [idrClamp_apply]
  exact (continuous_eval_const _).measurable.comp hv

end Kernel

/-! ### Laws: `barrierEnvLaw ≪ critLaw`, the environment pair, the mixture locality -/

section Laws

variable {d : ℕ} [NeZero d]

/-- **`Q_L`-environments `≪ P_*`**, from (7.3) (`exists_isQL_barrierEnvLaw_le`) and `IsQL.unique` (local copy of RCB's
`barrierEnvLaw_absolutelyContinuous_critLaw`; RCB's module is a consumer of this step). -/
theorem idr_barrierEnvLaw_ac {ξ : ℝ} (hξ : 0 < ξ) {L : ℝ} (hL : 0 < L)
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) :
    barrierEnvLaw d Q (Field.residualLaw d) ≪ critLaw d ξ (Field.residualLaw d) := by
  obtain ⟨Q', hQ', h73⟩ := exists_isQL_barrierEnvLaw_le (d := d) (μG := Field.residualLaw d) hξ
    Field.isDilationInvariant_residualLaw hL
  obtain rfl : Q' = Q := hQ'.unique hQ
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  have hT : ∀ n : ℕ, barrierEnvLaw d Q' (Field.residualLaw d) (s ∩ {ω | jInt ξ ω 0 ≤ (n : ℝ) + 1}) = 0 := by
    intro n
    obtain ⟨C, hC⟩ := h73 ((n : ℝ) + 1) (by positivity)
    have h := hC (s.indicator 1) (measurable_one.indicator hs)
    rw [lintegral_indicator_one hs, hs0, mul_zero] at h
    have e : (fun ω => (Iic ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * s.indicator 1 ω) =
        (s ∩ {ω | jInt ξ ω 0 ≤ (n : ℝ) + 1}).indicator 1 := by
      funext ω
      by_cases h1 : ω ∈ s <;> by_cases h2 : jInt ξ ω 0 ≤ (n : ℝ) + 1 <;>
        simp [Set.indicator, h1, h2]
    rw [e, lintegral_indicator_one (hs.inter (measurableSet_le (measurable_jInt ξ 0) measurable_const))] at h
    have hL' : ENNReal.ofReal L ≠ 0 := by simpa using hL
    exact (mul_eq_zero.1 (le_zero_iff.1 h)).resolve_left hL'
  have hU : s = ⋃ n : ℕ, s ∩ {ω | jInt ξ ω 0 ≤ (n : ℝ) + 1} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_ge (jInt ξ ω 0)
      exact ⟨n, hω, by linarith⟩
    · rintro ⟨_, hω, _⟩
      exact hω
  rw [hU]
  exact measure_iUnion_null hT

/-- `((a, b), c) ↦ ((a, c), b)` pushes `(μ₁ ⊗ μ₂) ⊗ μ₃` to `(μ₁ ⊗ μ₃) ⊗ μ₂`. -/
theorem idr_map_rearr3 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    ((μ₁.prod μ₂).prod μ₃).map (fun p => ((p.1.1, p.2), p.1.2)) = (μ₁.prod μ₃).prod μ₂ := by
  have h1 : ((μ₁.prod μ₂).prod μ₃).map MeasurableEquiv.prodAssoc = μ₁.prod (μ₂.prod μ₃) := Measure.prodAssoc_prod
  have h2 : (μ₁.prod (μ₂.prod μ₃)).map (Prod.map id Prod.swap) = μ₁.prod (μ₃.prod μ₂) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.prod_swap, Measure.map_id]
  have h3 : (μ₁.prod (μ₃.prod μ₂)).map MeasurableEquiv.prodAssoc.symm = (μ₁.prod μ₃).prod μ₂ := by
    rw [← Measure.prodAssoc_prod (μ := μ₁) (ν := μ₃) (τ := μ₂),
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]
  have e : (fun p : (α × β) × γ => ((p.1.1, p.2), p.1.2)) =
      MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc := by
    funext p; rfl
  rw [e, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      ((measurable_id.prodMap measurable_swap).comp MeasurableEquiv.prodAssoc.measurable),
    ← Measure.map_map (measurable_id.prodMap measurable_swap) MeasurableEquiv.prodAssoc.measurable, h1, h2, h3]

variable {Ω : Type} [MeasurableSpace Ω]

/-- The environment of the translated noise together with the inward path: `q ↦ (Env(W^x)(ω, ϑ), X)`. -/
def idrEnvPair (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle) :
    envSpace d × C(ℝ≥0, ℝ) :=
  (Field.envMap P (Field.wnTranslate W x) 0 (q.1.1, q.2), q.1.2)

/-- Gluing an environment's forward half to an inward path. -/
def idrGlue (y : envSpace d × C(ℝ≥0, ℝ)) : envSpace d :=
  glueEnv ((fwdPath y.1.1, y.2), (y.1.2.1, y.1.2.2))

omit [NeZero d] in
theorem idr_measurable_glue : Measurable (idrGlue (d := d)) :=
  measurable_glueEnv.comp (((measurable_fwdPath.comp measurable_fst.fst).prodMk measurable_snd).prodMk
    ((measurable_fst.comp measurable_fst.snd).prodMk (measurable_snd.comp measurable_fst.snd)))

variable {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem idr_driftAdd_zero (w : C(ℝ, ℝ)) : driftAdd 0 w = w := by
  ext t; simp [driftAdd]

theorem idr_glue_envPair (x : Rd d) (q : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle) :
    idrGlue (idrEnvPair P W x q) = rootSampler P W x q := by
  simp only [idrGlue, idrEnvPair, Field.envMap, rootSampler, idr_driftAdd_zero]

theorem idr_measurable_envPair (hW : IsWhiteNoise P W) (x : Rd d) : Measurable (idrEnvPair P W x) :=
  ((Field.measurable_envMap (Field.isWhiteNoise_wnTranslate hW x) 0).comp
    (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

theorem idr_map_envPair (hW : IsWhiteNoise P W) (x : Rd d) {Q : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure Q] :
    ((P.prod Q).prod circleLaw).map (idrEnvPair P W x) = (envLaw₀ d 0 (Field.residualLaw d)).prod Q := by
  have := hW.isProbabilityMeasure
  have hE := Field.measurable_envMap (Field.isWhiteNoise_wnTranslate hW x) 0
  have e : idrEnvPair P W x = Prod.map (Field.envMap P (Field.wnTranslate W x) 0) id ∘
      (fun p : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle => ((p.1.1, p.2), p.1.2)) := by
    funext q; rfl
  have hr : Measurable (fun p : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle => ((p.1.1, p.2), p.1.2)) := by fun_prop
  rw [e, ← Measure.map_map (hE.prodMap measurable_id) hr, idr_map_rearr3 P Q circleLaw,
    ← Measure.map_prod_map _ _ hE measurable_id, Field.map_envMap_wnTranslate hW x 0, Measure.map_id]

/-- **Transfer through the sampler** (side (a)): an `envLaw₀`-a.s. property of an environment holds at the Brownian
part of the sampled environment, `(P ⊗ Q_L) ⊗ Haar`-a.s. (`β_* P_* = envLaw₀`, `barrierEnvLaw ≪ P_*`, law of `S x`). -/
theorem idr_ae_of_envLaw0 {ξ : ℝ} (hξ : 0 < ξ) (hW : IsWhiteNoise P W) {L : ℝ} (hL : 0 < L)
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) (x : Rd d) {p : envSpace d → Prop}
    (h : ∀ᵐ ω' ∂(envLaw₀ d 0 (Field.residualLaw d)), p ω') :
    ∀ᵐ q ∂((P.prod Q).prod circleLaw), p (brownianPart ξ (rootSampler P W x q)) := by
  have := hQ.1
  have h1 : ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)), p (brownianPart ξ e) :=
    ae_of_ae_map (measurable_brownianPart ξ).aemeasurable (by rw [map_brownianPart_critLaw hξ]; exact h)
  have h2 := (idr_barrierEnvLaw_ac hξ hL hQ).ae_le h1
  exact ae_of_ae_map (measurable_rootSampler hW x).aemeasurable (by rw [map_rootSampler hW x (Q := Q)]; exact h2)

/-- **Transfer through the environment pair** (side (b)). -/
theorem idr_ae_of_envPair (hW : IsWhiteNoise P W) (x : Rd d) {Q : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure Q]
    {p : envSpace d × C(ℝ≥0, ℝ) → Prop} (h : ∀ᵐ y ∂((envLaw₀ d 0 (Field.residualLaw d)).prod Q), p y) :
    ∀ᵐ q ∂((P.prod Q).prod circleLaw), p (idrEnvPair P W x q) :=
  ae_of_ae_map (idr_measurable_envPair hW x).aemeasurable (by rw [idr_map_envPair hW x]; exact h)

/-- The fair coin on `Bool`. -/
def idrCoin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure idrCoin := by
  constructor
  simp only [idrCoin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem idr_coin_ae {p : Bool → Prop} (h : ∀ᵐ b ∂idrCoin, p b) : p true ∧ p false := by
  rw [ae_iff] at h
  have hb : ∀ b : Bool, ¬ p b → idrCoin {b} ≠ 0 := fun b _ => by
    simp only [idrCoin, Measure.smul_apply, Measure.add_apply, smul_eq_mul, ne_eq, mul_eq_zero,
      ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero]
    cases b <;> simp
  constructor
  · by_contra hn
    exact hb true hn (measure_mono_null (fun b hb' => by rw [mem_singleton_iff.1 hb']; exact hn) h)
  · by_contra hn
    exact hb false hn (measure_mono_null (fun b hb' => by rw [mem_singleton_iff.1 hb']; exact hn) h)

/-- **One locality version for the environment field and its perturbations** (`U` open, `Ψ` measurable): property
(II) applied once, on `Bool × (envSpace d × C(ℝ≥0, ℝ))` with law `coin ⊗ (envLaw₀ ⊗ Q)`, to the field
`h(ω') + 1_{b = false} Ψ(ω', X)` (an LGF plus a continuous function: its base `h(ω')` has the LGF law on both
components). -/
theorem idr_exists_locality_pair {ξ Q₀ : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q₀ D)
    {Q : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure Q] (U : TopologicalSpace.Opens (Rd d))
    (Ψ : envSpace d × C(ℝ≥0, ℝ) → C(Rd d, ℝ)) (hΨ : Measurable Ψ) :
    ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧
      (∀ᵐ ω' ∂(envLaw₀ d 0 (Field.residualLaw d)), ∀ z ∈ U, ∀ w ∈ U,
        (D (Field.envField 0 ω')).internal U z w = F (restrictTo U (Field.envField 0 ω')) z w) ∧
      (∀ᵐ y ∂((envLaw₀ d 0 (Field.residualLaw d)).prod Q), ∀ z ∈ U, ∀ w ∈ U,
        (D (addFun (Field.envField 0 y.1) (Ψ y))).internal U z w =
          F (restrictTo U (addFun (Field.envField 0 y.1) (Ψ y))) z w) := by
  set μY := (envLaw₀ d 0 (Field.residualLaw d)).prod Q with hμY
  have hmap : (idrCoin.prod μY).map (fun p : Bool × (envSpace d × C(ℝ≥0, ℝ)) => p.2.1) =
      envLaw₀ d 0 (Field.residualLaw d) := by
    rw [show (fun p : Bool × (envSpace d × C(ℝ≥0, ℝ)) => p.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, hμY,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hLGF : IsWholeSpaceLGF (fun p : Bool × (envSpace d × C(ℝ≥0, ℝ)) => Field.envField 0 p.2.1)
      (idrCoin.prod μY) :=
    Field.IsWholeSpaceLGF.comp_of_map (f := fun p : Bool × (envSpace d × C(ℝ≥0, ℝ)) => p.2.1)
      (measurable_fst.comp measurable_snd) (by rw [hmap]; exact Field.isWholeSpaceLGF_envField 0)
  have hpert : Measurable fun p : Bool × (envSpace d × C(ℝ≥0, ℝ)) => if p.1 = true then (0 : C(Rd d, ℝ))
      else Ψ p.2 :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const (hΨ.comp measurable_snd)
  have hH := hLGF.isLGFPlusCont.addFun hpert
  obtain ⟨F, hFm, hF⟩ := hD.locality (idrCoin.prod μY) _ hH U
  have h2 := idr_coin_ae (Measure.ae_ae_of_ae_prod hF)
  refine ⟨F, hFm, ?_, ?_⟩
  · have h3 := Measure.ae_ae_of_ae_prod h2.1
    filter_upwards [h3] with ω' hω'
    have : (ae Q).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero Q)
    have h4 : ∀ᵐ X ∂Q, ∀ z ∈ U, ∀ w ∈ U,
        (D (Field.envField 0 ω')).internal U z w = F (restrictTo U (Field.envField 0 ω')) z w :=
      hω'.mono fun X hX => by simpa only [↓reduceIte, addFun_zero] using hX
    exact (Filter.eventually_const (f := ae Q)).1 h4
  · filter_upwards [h2.2] with y hy
    simpa only [Bool.false_eq_true, ite_false] using hy

end Laws

/-! ### The field identity (7.7) at the root, pointwise and on balls -/

section FieldIdentity

variable {d : ℕ}

/-- The past-side path `t ↦ 1_{t ≤ 0} ζ(−t)` (copy of RID's scratch `pastPath`). -/
def idrPastPath (ζ : ℝ → ℝ) : ℝ → ℝ := (Iic (0 : ℝ)).indicator fun t => ζ (-t)

/-- `P(1_{t≤0} ζ(−t))(z) = −psiA x ζ (x + z)` (copy of RID's scratch `projP_pastPath`). -/
theorem idr_projP_pastPath (x z : Rd d) (ζ : ℝ → ℝ) :
    Field.projP (idrPastPath ζ) z = -psiA x ζ (x + z) := by
  unfold Field.projP psiA idrPastPath
  have e : (fun t => (Iic (0 : ℝ)).indicator (fun t => ζ (-t)) t * Field.kdot z t) =
      (Iic (0 : ℝ)).indicator (fun t => ζ (-t) * Field.kdot z t) := by
    funext t
    by_cases ht : t ∈ Iic (0 : ℝ) <;> simp [ht]
  have h := integral_comp_neg_Ioi (0 : ℝ) (fun t => ζ (-t) * Field.kdot z t)
  rw [neg_zero] at h
  rw [e, integral_indicator (measurableSet_Iic (a := (0 : ℝ))), ← h, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun s _ => ?_
  simp only [neg_neg, add_sub_cancel_left, kDer]
  ring

/-- **(7.7), shift part**: `ψ_ζ(x + z) = cX x ζ + P(1_{t≤0} ζ(−t))(z)` (copy of RID's scratch `rootFieldDens_add`). -/
theorem idr_rootFieldDens_add (hd : 2 ≤ d) (x z : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) :
    rootFieldDens x ζ (x + z) = cX x ζ + Field.projP (idrPastPath ζ) z := by
  rw [rootFieldDens_eq hd x hζ hζg, idr_projP_pastPath x z ζ]
  ring

theorem idr_linGrowth_pastPath {ζ : ℝ → ℝ} (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) :
    Field.LinGrowth (idrPastPath ζ) := by
  obtain ⟨C, hC⟩ := hζg
  have hC0 : 0 ≤ C := by have := hC 0; simp only [abs_zero, add_zero, mul_one] at this; linarith [abs_nonneg (ζ 0)]
  refine ⟨C, fun t => ?_⟩
  unfold idrPastPath
  by_cases ht : t ∈ Iic (0 : ℝ)
  · rw [indicator_of_mem ht]
    have := hC (-t)
    rwa [abs_neg] at this
  · rw [indicator_of_notMem ht, abs_zero]
    positivity

theorem idr_measurable_pastPath {ζ : ℝ → ℝ} (hζ : Continuous ζ) : Measurable (idrPastPath ζ) :=
  (hζ.comp continuous_neg).measurable.indicator measurableSet_Iic

theorem idr_linGrowth_add {v w : ℝ → ℝ} (hv : Field.LinGrowth v) (hw : Field.LinGrowth w) :
    Field.LinGrowth fun t => v t + w t := by
  obtain ⟨A, hA⟩ := hv
  obtain ⟨B, hB⟩ := hw
  exact ⟨A + B, fun t => (abs_add_le _ _).trans (by have := hA t; have := hB t; nlinarith)⟩

theorem idr_linGrowth_neg {v : ℝ → ℝ} (hv : Field.LinGrowth v) : Field.LinGrowth fun t => -v t := by
  obtain ⟨A, hA⟩ := hv
  exact ⟨A, fun t => by rw [abs_neg]; exact hA t⟩

theorem idr_linGrowth_const_mul {v : ℝ → ℝ} (hv : Field.LinGrowth v) (a : ℝ) :
    Field.LinGrowth fun t => a * v t := by
  obtain ⟨A, hA⟩ := hv.exists_nonneg
  exact ⟨|a| * A, fun t => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hA.2 t) (abs_nonneg a)⟩

theorem idr_linGrowth_congr {v w : ℝ → ℝ} (hv : Field.LinGrowth v) (h : ∀ t, v t = w t) : Field.LinGrowth w := by
  obtain ⟨A, hA⟩ := hv
  exact ⟨A, fun t => h t ▸ hA t⟩

theorem idr_projP_sub {v w : ℝ → ℝ} (hv : Field.LinGrowth v) (hw : Field.LinGrowth w) (hvm : Measurable v)
    (hwm : Measurable w) (x : Rd d) : Field.projP (fun t => v t - w t) x = Field.projP v x - Field.projP w x := by
  rw [Field.projP, Field.projP, Field.projP, ← integral_sub (Field.integrable_mul_kdot hv hvm.aestronglyMeasurable x)
    (Field.integrable_mul_kdot hw hwm.aestronglyMeasurable x)]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

theorem idr_projP_const_mul (v : ℝ → ℝ) (a : ℝ) (x : Rd d) :
    Field.projP (fun t => a * v t) x = a * Field.projP v x := by
  rw [Field.projP, Field.projP, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

/-- The path difference `w_{env} − (w − 2u⁻)_{glued}` (constant on `[0, ∞)`). -/
def idrPathDiff (ξ : ℝ) (y : envSpace d × C(ℝ≥0, ℝ)) : C(ℝ, ℝ) := y.1.1 - bpPath ξ (idrGlue y)

theorem idr_pathDiff_of_nonneg {ξ : ℝ} (hξ : 0 < ξ) (y : envSpace d × C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    idrPathDiff ξ y t = y.1.1 0 := by
  simp only [idrPathDiff, ContinuousMap.sub_apply, bpPath_apply,
    min_eq_right (EnvMeasurable.uClock_nonneg_of_nonneg hξ _ ht), mul_zero, sub_zero, idrGlue, glueEnv]
  rw [twoSidedPath_of_nonneg _ ht, fwdPath_apply, fwdPath_apply, Real.coe_toNNReal t ht]
  simp

theorem idr_pathDiff_const {ξ : ℝ} (hξ : 0 < ξ) (y : envSpace d × C(ℝ≥0, ℝ)) (t : ℝ) (ht : 0 ≤ t) :
    idrPathDiff ξ y t = idrPathDiff ξ y 0 := by
  rw [idr_pathDiff_of_nonneg hξ y ht, idr_pathDiff_of_nonneg hξ y le_rfl]

theorem idr_measurable_pathDiff (ξ : ℝ) : Measurable (idrPathDiff (d := d) ξ) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [idrPathDiff, ContinuousMap.sub_apply]
  exact ((continuous_eval_const t).measurable.comp measurable_fst.fst).sub
    ((continuous_eval_const t).measurable.comp ((measurable_bpPath ξ).comp idr_measurable_glue))

/-- The countable family of balls `B(c_i, 1/(j+1))` (dense centres) with `2/(j+1) < ‖c_i‖`. -/
abbrev IdrIdx (d : ℕ) : Type := {p : ℕ × ℕ // 2 * (1 / ((p.2 : ℝ) + 1)) < ‖TopologicalSpace.denseSeq (Rd d) p.1‖}

example : Countable (IdrIdx d) := inferInstance

/-- Centre, radius and ball of an index. -/
def idrC (i : IdrIdx d) : Rd d := TopologicalSpace.denseSeq (Rd d) i.1.1
def idrR (i : IdrIdx d) : ℝ := 1 / ((i.1.2 : ℝ) + 1)
theorem idrR_pos (i : IdrIdx d) : 0 < idrR i := by unfold idrR; positivity
theorem idrC_norm (i : IdrIdx d) : 2 * idrR i < ‖idrC i‖ := i.2
def idrV (i : IdrIdx d) : TopologicalSpace.Opens (Rd d) := ⟨ball (idrC i) (idrR i), isOpen_ball⟩
theorem idrV_coe (i : IdrIdx d) : (idrV i : Set (Rd d)) = ball (idrC i) (idrR i) := rfl

/-- The truncated correction for the index `i` at the environment pair `y`. -/
def idrDel (ξ : ℝ) (i : IdrIdx d) (y : envSpace d × C(ℝ≥0, ℝ)) : C(Rd d, ℝ) :=
  idrDelta (idrC i) (idrR i) (idrR_pos i) (idrC_norm i) (idrPathDiff ξ y)

theorem idr_measurable_negDel (ξ : ℝ) (i : IdrIdx d) : Measurable fun y : envSpace d × C(ℝ≥0, ℝ) => -idrDel ξ i y := by
  have h := idr_measurable_delta (idrC i) (idrR i) (idrR_pos i) (idrC_norm i) (idr_measurable_pathDiff (d := d) ξ)
  refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
  simp only [ContinuousMap.neg_apply]
  exact (ContinuousMap.measurable_iff_eval.1 h z).neg

/-- The balls form a basis of the punctured space. -/
theorem idr_basis (y : Rd d) (hy : y ≠ 0) (O : Set (Rd d)) (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ i : IdrIdx d, y ∈ (idrV i : Set (Rd d)) ∧ (idrV i : Set (Rd d)) ⊆ O ∧ (0 : Rd d) ∉ (idrV i : Set (Rd d)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO y hyO
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  set δ := min ε ‖y‖ / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ0
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_mem_open isOpen_ball
    (nonempty_ball.2 (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity) : (ball y (1 / ((j : ℝ) + 1))).Nonempty)
  rw [mem_ball] at hn
  have hδε : δ ≤ ε / 4 := by rw [hδ]; gcongr; exact min_le_left _ _
  have hδy : δ ≤ ‖y‖ / 4 := by rw [hδ]; gcongr; exact min_le_right _ _
  have hc : 2 * (1 / ((j : ℝ) + 1)) < ‖TopologicalSpace.denseSeq (Rd d) n‖ := by
    have := norm_sub_norm_le y (TopologicalSpace.denseSeq (Rd d) n)
    rw [← dist_eq_norm, dist_comm] at this
    linarith
  refine ⟨⟨(n, j), hc⟩, ?_, ?_, ?_⟩
  · rw [idrV_coe, mem_ball, dist_comm]; exact hn
  · intro z hz
    rw [idrV_coe, mem_ball] at hz
    refine hball ?_
    rw [mem_ball]
    calc dist z y ≤ dist z (TopologicalSpace.denseSeq (Rd d) n) + dist (TopologicalSpace.denseSeq (Rd d) n) y :=
          dist_triangle _ _ _
      _ < ε := by simp only [idrC, idrR] at hz; linarith
  · rw [idrV_coe, mem_ball, dist_zero_left]
    have := idrC_norm (⟨(n, j), hc⟩ : IdrIdx d)
    have := idrR_pos (⟨(n, j), hc⟩ : IdrIdx d)
    linarith

variable [NeZero d]

/-- **The field identity on a ball, as distributions**: for an environment pair `y` with `y.1` and the Brownian part
of the glued environment in `Ω_good`, `h(y.1) − Δ_i(y) = h(β(glue y))` on `B(c_i, r_i)`. -/
theorem idr_restrict_eq {ξ : ℝ} (hξ : 0 < ξ) (y : envSpace d × C(ℝ≥0, ℝ)) (hy1 : y.1 ∈ goodSet d 0)
    (hy2 : brownianPart ξ (idrGlue y) ∈ goodSet d 0) (i : IdrIdx d) :
    restrictTo (idrV i) (addFun (Field.envField 0 y.1) (-idrDel ξ i y)) =
      restrictTo (idrV i) (Field.envField 0 (brownianPart ξ (idrGlue y))) := by
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hL1 : Field.LinGrowth y.1.1 := by
    have := Field.linGrowth_of_mem_goodSet hy1; rwa [neg_zero, idr_driftAdd_zero] at this
  have hL2 : Field.LinGrowth (bpPath ξ (idrGlue y)) := by
    have := Field.linGrowth_of_mem_goodSet hy2; rwa [neg_zero, idr_driftAdd_zero, brownianPart_fst] at this
  have hm1 : Measurable y.1.1 := y.1.1.continuous.measurable
  have hm2 : Measurable (bpPath ξ (idrGlue y)) := (bpPath ξ (idrGlue y)).continuous.measurable
  ext φ
  set ψ := testIncl (idrV i) φ with hψ
  have hψ0 : ∀ z, z ∉ (idrV i : Set (Rd d)) → ψ z = 0 := fun z hz => by
    rw [hψ, testIncl_apply]
    exact image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
  rw [restrictTo_apply, restrictTo_apply, addFun_apply, ← hψ, Field.envField, Field.envField, add_apply, add_apply,
    Field.envRadial, Field.envRadial, indicator_of_mem hy1, indicator_of_mem hy2, neg_zero, idr_driftAdd_zero,
    idr_driftAdd_zero, brownianPart_fst, brownianPart_snd, Field.projPDist_apply hd1 hL1 hm1,
    Field.projPDist_apply hd1 hL2 hm2]
  have hcont : Continuous fun z => ψ z * (-idrDel ξ i y) z := ψ.continuous.mul (-idrDel ξ i y).continuous
  have hint2 : Integrable fun z => ψ z * (-idrDel ξ i y) z :=
    hcont.integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_right)
  have hy12 : (idrGlue y).2.1 = y.1.2.1 := rfl
  rw [hy12, add_right_comm, ← integral_add (Field.integrable_mul_projP hd1 hL1 hm1 ψ) hint2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (idrV i : Set (Rd d))
  · have h1 : idrDel ξ i y z = Field.projP y.1.1 z - Field.projP (bpPath ξ (idrGlue y)) z := by
      rw [idrDel, idrDelta_eq_of_mem _ _ (idr_pathDiff_const hξ y) hz, idrPathDiff]
      exact idr_projP_sub hL1 hL2 hm1 hm2 z
    simp only [ContinuousMap.neg_apply, h1]
    ring
  · simp only [hψ0 z hz, zero_mul, add_zero]

end FieldIdentity

/-! ### The pointwise weight identity on the balls -/

section Weight

variable {d : ℕ}

theorem idr_linGrowth_id : Field.LinGrowth fun t : ℝ => t :=
  ⟨1, fun t => by rw [one_mul]; linarith [abs_nonneg t]⟩

theorem idr_linGrowth_max : Field.LinGrowth fun t : ℝ => max t 0 :=
  ⟨1, fun t => by
    rw [one_mul, abs_of_nonneg (le_max_right t 0)]
    exact max_le (by linarith [le_abs_self t, abs_nonneg t]) (by linarith [abs_nonneg t])⟩

theorem idr_projP_add {v w : ℝ → ℝ} (hv : Field.LinGrowth v) (hw : Field.LinGrowth w) (hvm : Measurable v)
    (hwm : Measurable w) (x : Rd d) : Field.projP (fun t => v t + w t) x = Field.projP v x + Field.projP w x := by
  rw [Field.projP, Field.projP, Field.projP, ← integral_add (Field.integrable_mul_kdot hv hvm.aestronglyMeasurable x)
    (Field.integrable_mul_kdot hw hwm.aestronglyMeasurable x)]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

theorem idr_ne_zero_of_mem (i : IdrIdx d) {u : Rd d} (hu : u ∈ (idrV i : Set (Rd d))) : u ≠ 0 := by
  intro h0
  rw [idrV_coe, h0, mem_ball, dist_zero_left] at hu
  linarith [idrC_norm i, idrR_pos i]

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The path identity behind (7.7)**: with `ζ` the rooting path, `B` the radial Brownian motion of `W^x` and
`e = S x q` the sampled environment, `1_{t≤0} ζ(−t) + (B − (w_e − 2u_e⁻))(t) = γ t⁺ − γ t + 2 min(u_e(t), 0)`. -/
theorem idr_path_identity {ξ : ℝ} {x : Rd d} {q : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle} (hX0 : q.1.2 0 = 0)
    (hH : ∀ s, 0 ≤ s → ConformalDimension.Chaos.bandField P W s x q.1.1 =
      Field.radialBM P (Field.wnTranslate W x) q.1.1 (-s)) (t : ℝ) :
    idrPastPath (rootPath P W x q.1) t + idrPathDiff ξ (idrEnvPair P W x q) t =
      Real.sqrt (2 * d) * max t 0 - Real.sqrt (2 * d) * t +
        2 * min (uClock ξ 0 (rootSampler P W x q) t) 0 := by
  have hg : idrGlue (idrEnvPair P W x q) = rootSampler P W x q := idr_glue_envPair x q
  have hy : (idrEnvPair P W x q).1.1 = Field.radialBM P (Field.wnTranslate W x) q.1.1 := by
    simp only [idrEnvPair, Field.envMap, idr_driftAdd_zero]
  have hS : (rootSampler P W x q).1 = LBMHigherDim.Copy.twoSidedPath
      (fwdPath (Field.radialBM P (Field.wnTranslate W x) q.1.1), q.1.2) := rfl
  simp only [idrPathDiff, ContinuousMap.sub_apply, hg, bpPath_apply, hy, hS]
  rcases le_or_gt t 0 with ht | ht
  · rw [twoSidedPath_of_nonpos _ ht, max_eq_right ht]
    have hB : Field.radialBM P (Field.wnTranslate W x) q.1.1 t =
        ConformalDimension.Chaos.bandField P W (-t) x q.1.1 := by
      rw [hH (-t) (by linarith), neg_neg]
    simp only [idrPastPath, indicator_of_mem (show t ∈ Iic (0 : ℝ) from ht), rootPath, hX0, hB]
    ring
  · rw [twoSidedPath_of_nonneg _ ht.le, max_eq_left ht.le]
    simp only [idrPastPath, indicator_of_notMem (show t ∉ Iic (0 : ℝ) from not_le.2 ht), fwdPath_apply,
      Real.coe_toNNReal t ht.le, NNReal.coe_zero, Field.radialBM_zero]
    ring

/-- The root constant `cc = cc₀ + ξ⁻¹ log J̃ + γ c_K` (ruling CR29: `cc₀ + ξ⁻¹ log J̃ − γ m₁` with `m₁ = −c_K`). -/
def idrCC (cc₀ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ) (ξ : ℝ) (x : Rd d) (F : ℝ × Rd d → ℝ) (h : DistRd d) : ℝ :=
  cc₀ x F h + ξ⁻¹ * Real.log (idrJF ξ (Real.sqrt (2 * d)) x F).toReal + Real.sqrt (2 * d) * Field.cK d

/-- **(7.7)–(7.8) on a ball**: the rooting density, shifted by the root constant and corrected by `Δ_i`, is the
critical weight `−γ log|u| + radCorr − ξ⁻¹ log J + f₀` plus the root constant. -/
theorem idr_weight_eq (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {cc₀ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ} {x : Rd d}
    {q : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle} (hX0 : q.1.2 0 = 0)
    (hH : ∀ s, 0 ≤ s → ConformalDimension.Chaos.bandField P W s x q.1.1 =
      Field.radialBM P (Field.wnTranslate W x) q.1.1 (-s))
    (hζg : ∃ C : ℝ, ∀ s, |rootPath P W x q.1 s| ≤ C * (1 + |s|))
    (hβ : brownianPart ξ (rootSampler P W x q) ∈ goodSet d 0)
    (hJ : jInt ξ (rootSampler P W x q) 0 = Lemma71.realJ ξ q.1.2)
    (hcc : cc₀ x (rootedBand P W x q.1) (rootedField P W x q.1) =
      ConformalDimension.Rooting.coarsePt P W x q.1.1 + ConformalDimension.Chaos.hbar P W q.1.1 (theta d) +
        cX x (rootPath P W x q.1))
    (i : IdrIdx d) (u : Rd d) (hu : u ∈ (idrV i : Set (Rd d))) :
    rootFieldDens x (rootPath P W x q.1) (u + x) +
        (ConformalDimension.Rooting.coarsePt P W x q.1.1 + ConformalDimension.Chaos.hbar P W q.1.1 (theta d)) +
        idrDel ξ i (idrEnvPair P W x q) u =
      RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (rootSampler P W x q) (idrF0 d) u +
        idrCC cc₀ ξ x (rootedBand P W x q.1) (rootedField P W x q.1) := by
  have hu0 := idr_ne_zero_of_mem i hu
  have hy11 : (idrEnvPair P W x q).1.1 = Field.radialBM P (Field.wnTranslate W x) q.1.1 := by
    simp only [idrEnvPair, Field.envMap, idr_driftAdd_zero]
  have hB : Field.LinGrowth (idrEnvPair P W x q).1.1 := by
    rw [hy11]; exact Field.linGrowth_radialBM _ _ _
  have hbp : Field.LinGrowth (bpPath ξ (idrGlue (idrEnvPair P W x q))) := by
    have := Field.linGrowth_of_mem_goodSet hβ
    rwa [neg_zero, idr_driftAdd_zero, brownianPart_fst, ← idr_glue_envPair (P := P) (W := W) x q] at this
  have hDl : Field.LinGrowth (idrPathDiff ξ (idrEnvPair P W x q)) :=
    idr_linGrowth_congr (idr_linGrowth_add hB (idr_linGrowth_neg hbp))
      (fun t => by simp [idrPathDiff, sub_eq_add_neg])
  have hDm : Measurable (idrPathDiff ξ (idrEnvPair P W x q)) := (idrPathDiff ξ _).continuous.measurable
  have hPl := idr_linGrowth_pastPath hζg
  have hPm := idr_measurable_pastPath (rlw_continuous_rootPath P W x q.1)
  have hAl : Field.LinGrowth fun t => Real.sqrt (2 * d) * max t 0 :=
    idr_linGrowth_const_mul idr_linGrowth_max _
  have hAm : Measurable fun t : ℝ => Real.sqrt (2 * d) * max t 0 := by fun_prop
  have hCl : Field.LinGrowth fun t => Real.sqrt (2 * d) * t := idr_linGrowth_const_mul idr_linGrowth_id _
  have hCm : Measurable fun t : ℝ => Real.sqrt (2 * d) * t := by fun_prop
  have hvl : Field.LinGrowth fun t =>
      idrPastPath (rootPath P W x q.1) t + idrPathDiff ξ (idrEnvPair P W x q) t := idr_linGrowth_add hPl hDl
  have hvm : Measurable fun t =>
      idrPastPath (rootPath P W x q.1) t + idrPathDiff ξ (idrEnvPair P W x q) t := hPm.add hDm
  have hwl : Field.LinGrowth fun t => Real.sqrt (2 * d) * max t 0 - Real.sqrt (2 * d) * t :=
    idr_linGrowth_congr (idr_linGrowth_add hAl (idr_linGrowth_neg hCl)) (fun t => by ring)
  have hwm : Measurable fun t : ℝ => Real.sqrt (2 * d) * max t 0 - Real.sqrt (2 * d) * t := hAm.sub hCm
  have hmin : Field.projP (fun t => 2 * min (uClock ξ 0 (rootSampler P W x q) t) 0) u =
      Field.projP (idrPastPath (rootPath P W x q.1)) u + Field.projP (idrPathDiff ξ (idrEnvPair P W x q)) u -
        (Real.sqrt (2 * d) * Field.projP (fun t => max t 0) u -
          (Real.sqrt (2 * d) * Real.log ‖u‖ - Real.sqrt (2 * d) * Field.cK d)) := by
    have e1 : (fun t => 2 * min (uClock ξ 0 (rootSampler P W x q) t) 0) =
        fun t => (idrPastPath (rootPath P W x q.1) t + idrPathDiff ξ (idrEnvPair P W x q) t) -
          (Real.sqrt (2 * d) * max t 0 - Real.sqrt (2 * d) * t) := by
      funext t; rw [idr_path_identity hX0 hH t]; ring
    rw [e1, idr_projP_sub hvl hwl hvm hwm, idr_projP_add hPl hDl hPm hDm, idr_projP_sub hAl hCl hAm hCm,
      show Field.projP (fun t => Real.sqrt (2 * d) * max t 0) u =
        Real.sqrt (2 * d) * Field.projP (fun t => max t 0) u from idr_projP_const_mul _ _ u,
      Field.projP_const_mul_id _ hu0]
  have hDel : idrDel ξ i (idrEnvPair P W x q) u = Field.projP (idrPathDiff ξ (idrEnvPair P W x q)) u :=
    idrDelta_eq_of_mem _ _ (idr_pathDiff_const hξ _) hu
  have hJF : (idrJF ξ (Real.sqrt (2 * d)) x (rootedBand P W x q.1)).toReal = Lemma71.realJ ξ q.1.2 :=
    idr_toReal_jF_rootedBand P W ξ x q.1
  rw [add_comm u x, idr_rootFieldDens_add hd x u (rlw_continuous_rootPath P W x q.1) hζg, hDel]
  simp only [RootCompletion.critSingW, RootCompletion.Local.radCorr, idrCC, idrF0_apply, hcc, hJF, hJ, hmin]
  ring

end Weight


/-! ### The predecessor statements (probe text, verbatim) and the headline -/

/-- **Early-start hypothesis (D-6): RLW.** The probe statement of `ae_ae_rootedField_isLocalWeylModel`
(STEP RLW of `planning/drafts/PLAN-CD-ENDGAME/Probe.lean`), verbatim, universally quantified. -/
def RootedWeylStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
    {D : DistRd d → ContMetric d} [IsProbabilityMeasure P] (_hd : 2 ≤ d) (_hξ : 0 < ξ)
    (_hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (_hW : IsWhiteNoise P W)
    {L : ℝ} (_hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (_hQ : CriticalCase.Prob.IsQL L Q),
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q),
      (D (rootedField P W x q)).IsLength ∧ ProperSpace (D (rootedField P W x q)).Space ∧
      ConformalDimension.Rooting.IsLocalWeylModel ξ
        (CriticalCase.CD.Rooting.rootFieldDens x (rootPath P W x q)) x
        (D (ConformalDimension.Chaos.hbar P W q.1)) (D (rootedField P W x q))

/-- **Hypothesis (ruling CR29): the root constant `cc₀`** (`exists_rootConst`, the statement of report
`planning/reports/P-CD-E-ID.md` §3): a jointly measurable functional of `(x, band field, field)` which is the coarse
constant `coarsePt + h̄(θ)` on the unrooted side for every `x`, and acquires exactly `cX x ζ` on the rooted side. -/
def RootConstStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (_hd : 2 ≤ d) (_hW : IsWhiteNoise P W),
    ∃ cc₀ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ,
      (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc₀ p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, ∀ x, cc₀ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω) =
        ConformalDimension.Rooting.coarsePt P W x ω +
          ConformalDimension.Chaos.hbar P W ω (HigherDimLQGMetric.theta d)) ∧
      ∀ {L : ℝ}, 0 < L → ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
        ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q),
          cc₀ x (rootedBand P W x q) (rootedField P W x q) =
            ConformalDimension.Rooting.coarsePt P W x q.1 +
              ConformalDimension.Chaos.hbar P W q.1 (HigherDimLQGMetric.theta d) +
              cX x (rootPath P W x q)

section Headline

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **STEP ID (conditional on RLW and on the root constant, rulings D-6/CR29)**: the environment sampler `S =
rootSampler`, the continuous part `f₀ = γ P(t⁺)` and the root constant `cc = cc₀ + ξ⁻¹ log J̃ + γ c_K` satisfy the
probe's ID clauses: measurability, joint measurability and unrooted continuity of `cc`, the law `barrierEnvLaw` of `S
x`, the inward integral `J = J̃`, and the local Weyl identification `e^{ξφ}·D(h(β S)) = τ_x D(h^x)` near every point of
`ℝ^d ∖ {0}`. -/
theorem exists_rootSampler_of (hRLW : RootedWeylStatement) (hCC : RootConstStatement)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W) :
    ∃ (S : Rd d → (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle → envSpace d) (f₀ : C(Rd d, ℝ))
      (cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ),
      (∀ x, Measurable (S x)) ∧
      (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous fun x => cc x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
        (ConformalDimension.Chaos.hbar P W ω)) ∧
      ∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
        (∀ x, ((P.prod Q).prod circleLaw).map (S x) = barrierEnvLaw d Q (Field.residualLaw d)) ∧
        (∀ x, ∀ᵐ q ∂((P.prod Q).prod circleLaw), jInt ξ (S x q) 0 = Lemma71.realJ ξ q.1.2) ∧
        ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂((P.prod Q).prod circleLaw),
          ConformalDimension.Rooting.IsLocalWeylModel ξ
            (fun z => RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x q) f₀ z +
              cc x (rootedBand P W x q.1) (rootedField P W x q.1))
            0 (D (Field.envField 0 (brownianPart ξ (S x q))))
            (ConformalDimension.Rooting.transl x (D (rootedField P W x q.1))) := by
  obtain ⟨cc₀, hcc₀m, hcc₀P, hcc₀Q⟩ := hCC (P := P) hd hW
  refine ⟨rootSampler P W, idrF0 d, idrCC cc₀ ξ, fun x => measurable_rootSampler hW x, ?_, ?_, ?_⟩
  · -- joint measurability of `cc`
    have h0 := idr_measurable_jF (d := d) ξ (Real.sqrt (2 * d))
    have hp : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => (p.1, p.2.1) :=
      measurable_fst.prodMk measurable_snd.fst
    have h1 : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => idrJF ξ (Real.sqrt (2 * d)) p.1 p.2.1 :=
      fun s hs => hp (h0 hs)
    have h2 : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d =>
        ξ⁻¹ * Real.log (idrJF ξ (Real.sqrt (2 * d)) p.1 p.2.1).toReal :=
      measurable_const.mul (Real.measurable_log.comp (ENNReal.measurable_toReal.comp h1))
    exact (hcc₀m.add h2).add measurable_const
  · -- continuity on the unrooted side: `cc₀ = coarsePt + h̄(θ)` and `J̃ = J_X > 0` continuous
    filter_upwards [hcc₀P, CriticalCase.CD.Deficit.ae_jX_crit hd hW hξ] with ω h1 h2
    obtain ⟨-, hpos, hcont, -⟩ := h2
    have hJ : ∀ x, (idrJF ξ (Real.sqrt (2 * d)) x
        (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)).toReal =
        ConformalDimension.Chaos.jX (ConformalDimension.Chaos.bandField P W) ξ (Real.sqrt (2 * d)) x ω := fun x =>
      (idr_toReal_jF_eq (fun t _ => ((ConformalDimension.Chaos.isBandField_bandField hW).continuous ω).continuousAt)
        (((ConformalDimension.Chaos.isBandField_bandField hW).continuous ω).comp
          (continuous_id.prodMk continuous_const)).measurable).trans rfl
    simp only [idrCC, h1, hJ]
    exact (((ConformalDimension.Rooting.continuous_coarsePt P W ω).add continuous_const).add
      (continuous_const.mul (hcont.log fun x => (hpos x).ne'))).add continuous_const
  · intro L hL Q hQ
    have hQp : IsProbabilityMeasure Q := hQ.1
    refine ⟨fun x => map_rootSampler hW x, fun x => ae_jInt_rootSampler hQ x, ?_⟩
    -- one locality version per ball, for the environment field and its `Δ_i`-perturbation
    choose F _hFm hFa hFb using fun i : IdrIdx d =>
      idr_exists_locality_pair hD (Q := Q) (idrV i) (fun y => -idrDel ξ i y) (idr_measurable_negDel ξ i)
    -- the Weyl property at the environment field
    have hWe := hD.weyl (envLaw₀ d 0 (Field.residualLaw d)) (Field.envField 0)
      (Field.isWholeSpaceLGF_envField 0).isLGFPlusCont
    have hhbar := (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.isLGFPlusCont
    filter_upwards [hRLW hd hξ hD hW hL hQ, hcc₀Q hL hQ] with x hRx hCx
    have A1 := idr_ae_of_envLaw0 hξ hW hL hQ x hWe
    have A2 := idr_ae_of_envLaw0 hξ hW hL hQ x (ae_all_iff.2 hFa)
    have A3 := idr_ae_of_envLaw0 hξ hW hL hQ x (ae_goodSet 0 (Field.residualLaw d))
    have A4 := idr_ae_of_envPair hW x (ae_all_iff.2 hFb)
    have A5 := idr_ae_of_envPair hW x (Q := Q) (ae_prod_of_ae_fst hWe)
    have A6 := ae_jInt_rootSampler (P := P) (ξ := ξ) (W := W) hQ x
    have A7 : ∀ᵐ q ∂((P.prod Q).prod circleLaw), q.1.2 0 = 0 :=
      ae_prod_of_ae_fst (ae_prod_of_ae_snd (ae_zero_of_isQL hQ))
    have A8 := ae_prod_of_ae_fst (ν := circleLaw) (ae_prod_of_ae_fst (ν := Q)
      (ConformalDimension.Chaos.IsBandField.ae_eq_radialBM (ConformalDimension.Chaos.isBandField_bandField hW) hW x))
    have A9 := ae_prod_of_ae_fst (ν := circleLaw) (ae_prod_of_ae_fst (ν := Q)
      (ConformalDimension.Rooting.ae_affineComp_hbar hW x))
    have A10 := ae_prod_of_ae_fst (ν := circleLaw) (ae_prod_of_ae_fst (ν := Q)
      (ConformalDimension.Rooting.ae_eq_affine_translate hD hhbar x))
    have A11 := ae_prod_of_ae_fst (ν := circleLaw) (rlw_ae_rootPath_linGrowth hW hL hQ x)
    have A12 := ae_prod_of_ae_fst (ν := circleLaw) hRx
    have A13 := ae_prod_of_ae_fst (ν := circleLaw) hCx
    filter_upwards [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13] with q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      a11 a12 a13
    have hy1 : (idrEnvPair P W x q).1 ∈ goodSet d 0 :=
      Field.envMap_mem_goodSet P (Field.wnTranslate W x) 0 (q.1.1, q.2)
    have hge : idrGlue (idrEnvPair P W x q) = rootSampler P W x q := idr_glue_envPair x q
    have hβ' : brownianPart ξ (idrGlue (idrEnvPair P W x q)) ∈ goodSet d 0 := by rw [hge]; exact a3
    have hF1 : Field.envField 0 (idrEnvPair P W x q).1 = Field.field31 P (Field.wnTranslate W x) q.1.1 :=
      Field.envField_envMap_wnTranslate x 0 (q.1.1, q.2)
    refine idr_isLocalWeylModel_core (Mh := D (ConformalDimension.Chaos.hbar P W q.1.1))
      (F₁ := Field.envField 0 (idrEnvPair P W x q).1)
      (c := ConformalDimension.Rooting.coarsePt P W x q.1.1 + ConformalDimension.Chaos.hbar P W q.1.1 (theta d))
      (V := fun i : IdrIdx d => (idrV i : Set (Rd d))) (Δ := fun i => idrDel ξ i (idrEnvPair P W x q))
      a12.2.2 ?_ a5 a1 (fun i => isOpen_ball) ?_ ?_ idr_basis
    · rw [hF1, ← a9, a10]
    · intro i z hz w hw
      have hb := a4 i z hz w hw
      rw [a2 i z hz w hw, hb, idr_restrict_eq hξ _ hy1 hβ' i, hge]
    · intro i u hu
      exact idr_weight_eq hd hξ a7 a8 a11 a3 a6 a13 i u hu

/-- **STEP ID** (probe statement `-- STEP ID`, verbatim): the predecessors RLW (`ae_ae_rootedField_isLocalWeylModel`,
`RootedPlug.lean`) and CCREP (`exists_rootConst`, `RootConst.lean`) have landed, so `exists_rootSampler_of` applies
outright. -/
theorem exists_rootSampler [IsProbabilityMeasure P] (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W) :
    ∃ (S : Rd d → (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle → envSpace d) (f₀ : C(Rd d, ℝ))
      (cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ),
      (∀ x, Measurable (S x)) ∧
      (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous fun x => cc x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
        (ConformalDimension.Chaos.hbar P W ω)) ∧
      ∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
        (∀ x, ((P.prod Q).prod circleLaw).map (S x) = barrierEnvLaw d Q (Field.residualLaw d)) ∧
        (∀ x, ∀ᵐ q ∂((P.prod Q).prod circleLaw), jInt ξ (S x q) 0 = Lemma71.realJ ξ q.1.2) ∧
        ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂((P.prod Q).prod circleLaw),
          ConformalDimension.Rooting.IsLocalWeylModel ξ
            (fun z => RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x q) f₀ z +
              cc x (rootedBand P W x q.1) (rootedField P W x q.1))
            0 (D (Field.envField 0 (brownianPart ξ (S x q))))
            (ConformalDimension.Rooting.transl x (D (rootedField P W x q.1))) :=
  exists_rootSampler_of (by
      intro _ _ _ _ _ _ _ _ _ hd hξ hD hW _ hL _ hQ
      exact ae_ae_rootedField_isLocalWeylModel hd hξ hD hW hL hQ)
    (fun hd hW => exists_rootConst hd hW) hd hξ hD hW

end Headline

end CriticalCase.CD.Rooting
