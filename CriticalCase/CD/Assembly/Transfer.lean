import ConformalDimension.Main.Theorem12Assembly
import ConformalDimension.Chaos.NormCov
import ConformalDimension.Field.Env
import HigherDimLQGMetric.WNSplit.LawUnique
import HigherDimLQGMetric.Field.StandardBorel
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# XFER: law transfer — the white-noise coupling of an arbitrary whole-space LGF

Packet XFER of `planning/PACKETS-CD.md` (blueprint `blueprint/CD-A.md` §4.2–4.3; repair of the manuscript flaw
IMPRECISE I-A1, [CD] l. 1452–1470). Graph node `cd.thm.1.2.crit#law-transfer` (contract
`cd.thm.1.2.crit#law-transfer@crit-1`, SOURCE_GAP, [CD] l. 125–131 and 1452–1486).

The proof of [CD] Theorem 1.2 is written for the pinned white-noise realization (3.1) of the field, whereas the theorem
quantifies over every whole-space LGF `h` on every probability space. We realize any `(Ω, P, h)` on
`Ω × (ℕ → ℝ)` with the measure `P ⊗ₘ κ`, where `κ ω` is the regular conditional law of a fixed white noise `W₀` given its
normalized field `h̄₀`, evaluated at `h̄(ω) = h(ω) − h₁(0)(ω)`:

* `Assembly.exists_coupling_wn` (headline): on `P ⊗ₘ κ` there is a white noise `W` whose normalized field `hbar` equals
  `h ∘ fst − h₁(0) ∘ fst` almost surely;
* `Assembly.ae_of_ae_compProd_fst`: an a.s. property of the first coordinate under `P ⊗ₘ κ` holds `P`-a.s. (no
  measurability of the property needed);
* `Assembly.lawTransfer_crit` (node `cd.thm.1.2.crit#law-transfer`): the conclusions (A) and (B) of Theorem 1.2 transfer
  from the realization (3.1) (`ConformalDimension.Field.field31`) on every white-noise space to `(Ω, P, h)`.

Ingredients: `DistRd d` is standard Borel (HDM `standardBorelSpace_distOn`), so its diagonal is measurable
(`measurableSet_diagonal_distRd`); the law of `h̄` does not depend on the realization (HDM `normalizedLawUnique`);
Mathlib's `condDistrib` and `compProd_map_condDistrib`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace CriticalCase.CD

open ConformalDimension HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

variable {d : ℕ}

namespace Assembly

/-- **XFER pull-back** (blueprint CD-A §4.2; BP-A's probe): a property of the first coordinate that holds a.s. under
`P ⊗ₘ κ` (κ Markov) holds `P`-a.s. No measurability of `C` is needed. -/
theorem ae_of_ae_compProd_fst {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] (P : Measure Ω)
    [IsProbabilityMeasure P] (κ : Kernel Ω Ω₀) [IsMarkovKernel κ]
    {C : Ω → Prop} (h : ∀ᵐ x ∂(P ⊗ₘ κ), C x.1) : ∀ᵐ ω ∂P, C ω := by
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with ω hω
  have : (ae (κ ω)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨_, hc⟩ := hω.exists
  exact hc

/-- The diagonal of `𝒟'(ℝ^d)` (cylinder σ-algebra) is measurable: `DistRd d` is standard Borel
(HDM `standardBorelSpace_distOn`). -/
theorem measurableSet_diagonal_distRd : MeasurableSet (diagonal (DistRd d)) :=
  measurableSet_diagonal

/-- Pushing `μ ⊗ₘ (η ∘ f)` forward by `f × id` gives `(f_* μ) ⊗ₘ η`. -/
theorem map_compProd_comap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsProbabilityMeasure μ] (η : Kernel β γ) [IsMarkovKernel η] {f : α → β}
    (hf : Measurable f) :
    (μ ⊗ₘ η.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ η := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs,
    Measure.compProd_apply ((hf.prodMap measurable_id) hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

/-- **XFER headline** (blueprint CD-A §4.3; plan card XFER): every whole-space LGF `h` on `(Ω, P)` is coupled, through
a Markov kernel `κ`, with a white noise `W` on `(Ω × Ω₀, P ⊗ₘ κ)` whose normalized field is `h − h₁(0)` almost surely.
Here `Ω₀ = ℕ → ℝ` and `κ ω = condDistrib id h̄₀ P₀ (h(ω) − h₁(0)(ω))` for the fixed white noise
`W₀ = ConformalDimension.Field.stdWN d` on `(ℕ → ℝ, stdP)`. -/
theorem exists_coupling_wn (hd : 2 ≤ d) [NeZero d] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (κ : Kernel Ω Ω₀) (_ : IsMarkovKernel κ) (W : WN d → Ω × Ω₀ → ℝ),
      IsWhiteNoise (P ⊗ₘ κ) W ∧ ∀ᵐ x ∂(P ⊗ₘ κ),
        ConformalDimension.Chaos.hbar (P ⊗ₘ κ) W x = addConst (h x.1) (-sphereAvg (h x.1) 1 0) := by
  -- the reference white noise and its normalized field
  set P₀ : Measure (ℕ → ℝ) := LQGDimension.ExistAsm.stdP with hP₀
  set W₀ : WN d → (ℕ → ℝ) → ℝ := Field.stdWN d with hW₀def
  have hW₀ : IsWhiteNoise P₀ W₀ := Field.isWhiteNoise_stdWN
  set g₀ : (ℕ → ℝ) → DistRd d := Chaos.hbar P₀ W₀ with hg₀def
  have hg₀ : Measurable g₀ := (Chaos.isNormalizedLGF_hbar hd hW₀).1.measurable
  -- the normalized field of `h`
  set hn : Ω → DistRd d := fun ω => addConst (h ω) (-sphereAvg (h ω) 1 0) with hndef
  have hnm : Measurable hn := (isWholeSpaceLGF_normalize hh).measurable
  have hlaw : P.map hn = P₀.map g₀ :=
    normalizedLawUnique hd P P₀ h (Field.lgfReal P₀ W₀) hh (Field.isWholeSpaceLGF_lgfReal hW₀)
  -- the coupling kernel
  set κ : Kernel Ω (ℕ → ℝ) := (condDistrib id g₀ P₀).comap hn hnm with hκ
  set W : WN d → Ω × (ℕ → ℝ) → ℝ := fun f x => W₀ f x.2 with hWdef
  refine ⟨ℕ → ℝ, inferInstance, κ, inferInstance, W, ?_⟩
  -- the joint law of `(h̄ ∘ fst, snd)`
  have hjoint : (P ⊗ₘ κ).map (Prod.map hn id) = P₀.map (fun ω => (g₀ ω, ω)) := by
    rw [hκ, map_compProd_comap, hlaw, compProd_map_condDistrib hg₀.aemeasurable aemeasurable_id]
    rfl
  have hsnd : (P ⊗ₘ κ).map Prod.snd = P₀ := by
    have e := congrArg (Measure.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hnm.prodMap measurable_id),
      Measure.map_map measurable_snd (hg₀.prodMk measurable_id')] at e
    exact e.trans Measure.map_id
  have hmp : MeasurePreserving Prod.snd (P ⊗ₘ κ) P₀ := ⟨measurable_snd, hsnd⟩
  have hsndLaw : HasLaw (Prod.snd : Ω × (ℕ → ℝ) → ℕ → ℝ) P₀ (P ⊗ₘ κ) :=
    ⟨measurable_snd.aemeasurable, hsnd⟩
  -- `W` is a white noise
  have hW : IsWhiteNoise (P ⊗ₘ κ) W :=
    ⟨fun f => (hW₀.measurable f).comp measurable_snd, fun f c => (hW₀.hasLaw f c).comp hsndLaw⟩
  refine ⟨hW, ?_⟩
  -- the diagonal event `h̄(x.1) = h̄₀(x.2)` has full measure
  have hdiag : ∀ᵐ x ∂(P ⊗ₘ κ), hn x.1 = g₀ x.2 := by
    have hm : Measurable fun x : Ω × (ℕ → ℝ) => (hn x.1, g₀ x.2) :=
      (hnm.comp measurable_fst).prodMk (hg₀.comp measurable_snd)
    have hlaw2 : (P ⊗ₘ κ).map (fun x => (hn x.1, g₀ x.2)) = P₀.map (fun ω => (g₀ ω, g₀ ω)) := by
      have e : (fun x : Ω × (ℕ → ℝ) => (hn x.1, g₀ x.2)) = Prod.map id g₀ ∘ Prod.map hn id := rfl
      rw [e, ← Measure.map_map (measurable_id.prodMap hg₀) (hnm.prodMap measurable_id), hjoint,
        Measure.map_map (measurable_id.prodMap hg₀) (hg₀.prodMk measurable_id')]
      rfl
    have hd' : ∀ᵐ y ∂(P₀.map fun ω => (g₀ ω, g₀ ω)), y ∈ diagonal (DistRd d) := by
      exact (ae_map_iff (hg₀.prodMk hg₀).aemeasurable (p := fun y => y ∈ diagonal (DistRd d))
        measurableSet_diagonal_distRd).2 (ae_of_all _ fun ω => rfl)
    rw [← hlaw2] at hd'
    exact ae_of_ae_map hm.aemeasurable hd'
  -- version consistency: `lgfReal (P ⊗ₘ κ) W = lgfReal P₀ W₀ ∘ snd` a.s.
  have hlgf : ∀ᵐ x ∂(P ⊗ₘ κ), Field.lgfReal (P ⊗ₘ κ) W x = Field.lgfReal P₀ W₀ x.2 := by
    have h1 : ∀ j : ℕ × ℕ, ∀ᵐ x ∂(P ⊗ₘ κ),
        Field.lgfReal (P ⊗ₘ κ) W x (distGen ⊤ j) = Field.lgfReal P₀ W₀ x.2 (distGen ⊤ j) := by
      intro j
      have a := Field.lgfReal_ae hW (distGen ⊤ j)
      have b := hmp.quasiMeasurePreserving.ae_eq_comp (Field.lgfReal_ae hW₀ (distGen ⊤ j))
      filter_upwards [a, b] with x ha hb
      rw [ha]
      exact hb.symm
    filter_upwards [ae_all_iff.2 h1] with x hx
    exact injective_distOn_pairings ⊤ (funext hx)
  filter_upwards [hlgf, hdiag] with x h1 h2
  have e : Chaos.hbar (P ⊗ₘ κ) W x = g₀ x.2 := by
    simp only [hg₀def, Chaos.hbar, h1]
  rw [e, ← h2]

/-! ## The node: transfer of the conclusions (A) and (B) of Theorem 1.2 -/

/-- If `D' = K·D` pointwise with `K > 0`, then `D = K⁻¹·D'`. -/
theorem eq_inv_mul_of_eq_mul {D D' : ContMetric d} {K : ℝ} (hK : 0 < K)
    (hDD' : ∀ x y, D'.1 (x, y) = K * D.1 (x, y)) : ∀ x y, D.1 (x, y) = K⁻¹ * D'.1 (x, y) := by
  intro x y
  rw [hDD', ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]

/-- On a white-noise space, the metric of the realization (3.1) is a positive multiple of the metric of the
normalized field obtained from any coupled LGF: the step `D_{h^{(3.1)}} = e^{ξ c} D_{h̄}` of the law transfer. -/
theorem ae_field31_eq_mul_of_coupling [NeZero d] (hd : 2 ≤ d) {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {W : WN d → Ω₁ → ℝ} (hW : IsWhiteNoise P₁ W) :
    ∀ᵐ ω ∂P₁, ∃ K : ℝ, 0 < K ∧ ∀ x y : Rd d,
      (D (Field.field31 P₁ W ω)).1 (x, y) = K * (D (Chaos.hbar P₁ W ω)).1 (x, y) := by
  filter_upwards [ae_apply_eq_exp_mul_normalize hD (Field.isWholeSpaceLGF_field31 hW),
    Chaos.ae_normalize_field31_eq_hbar hd hW] with ω h1 h2
  rw [h2] at h1
  exact ⟨_, Real.exp_pos _, h1⟩

/-- **Node `cd.thm.1.2.crit#law-transfer`, part (A)** (contract `@crit-1`; [CD] l. 125–131, 1452–1486, I-A1): if on
every white-noise space almost surely `Cdim(ℝ^d, D_{h^{(3.1)}}) = d`, then almost surely `Cdim(ℝ^d, D_h) = d` for every
whole-space LGF `h` on every probability space. -/
theorem lawTransfer_confDim (hd : 2 ≤ d) [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D)
    (hA : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (W : WN d → Ω₁ → ℝ),
      IsWhiteNoise P₁ W → ∀ᵐ ω ∂P₁, confDim (D (Field.field31 P₁ W ω)).Space = d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, confDim (D (h ω)).Space = d := by
  obtain ⟨Ω₀, _, κ, _, W, hW, heq⟩ := exists_coupling_wn hd P h hh
  have H : ∀ᵐ ω ∂P, confDim (D (addConst (h ω) (-sphereAvg (h ω) 1 0))).Space = d := by
    refine ae_of_ae_compProd_fst P κ
      (C := fun ω => confDim (D (addConst (h ω) (-sphereAvg (h ω) 1 0))).Space = d) ?_
    filter_upwards [hA (P ⊗ₘ κ) W hW, ae_field31_eq_mul_of_coupling hd hD hW, heq] with x h1 h2 h3
    obtain ⟨K, hK, hDK⟩ := h2
    rw [confDim_eq_of_eq_mul hK hDK, h3] at h1
    exact h1
  filter_upwards [H, ae_apply_eq_exp_mul_normalize hD hh] with ω h1 h2
  rw [confDim_eq_of_eq_mul (Real.exp_pos _) h2]
  exact h1

/-- **Node `cd.thm.1.2.crit#law-transfer`, part (B)** at a fixed `p` (contract `@crit-1`; [CD] l. 125–131,
1472–1486, I-A1): if on every white-noise space almost surely some metric `δ` makes the identity
`(ℝ^d, D_{h^{(3.1)}}) → (ℝ^d, δ)` quasisymmetric with `H^p_δ(ℝ^d) = 0`, then the same holds almost surely for `D_h`, for
every whole-space LGF `h` on every probability space. -/
theorem lawTransfer_qs (hd : 2 ≤ d) [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (p : ℝ)
    (hB : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (W : WN d → Ω₁ → ℝ),
      IsWhiteNoise P₁ W → ∀ᵐ ω ∂P₁, ∃ δ : MetricOn (D (Field.field31 P₁ W ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space, IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  obtain ⟨Ω₀, _, κ, _, W, hW, heq⟩ := exists_coupling_wn hd P h hh
  have H : ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (addConst (h ω) (-sphereAvg (h ω) 1 0))).Space,
      IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
    refine ae_of_ae_compProd_fst P κ
      (C := fun ω => ∃ δ : MetricOn (D (addConst (h ω) (-sphereAvg (h ω) 1 0))).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0) ?_
    filter_upwards [hB (P ⊗ₘ κ) W hW, ae_field31_eq_mul_of_coupling hd hD hW, heq] with x h1 h2 h3
    obtain ⟨K, hK, hDK⟩ := h2
    rw [← h3]
    exact exists_metricOn_of_eq_mul (inv_pos.2 hK) (eq_inv_mul_of_eq_mul hK hDK) h1
  filter_upwards [H, ae_apply_eq_exp_mul_normalize hD hh] with ω h1 h2
  exact exists_metricOn_of_eq_mul (Real.exp_pos _) h2 h1

/-- **Node `cd.thm.1.2.crit#law-transfer`** (contract `cd.thm.1.2.crit#law-transfer@crit-1`, SOURCE_GAP; [CD]
l. 125–131 and 1452–1486; manuscript flaw IMPRECISE I-A1): for a metric `D` of the class at `Q = √(2d)` (only its
simultaneous Weyl scaling by constants is used), the conclusions (A) and (B) of Theorem 1.2 for the pinned white-noise
realization (3.1) on every white-noise space imply the same conclusions for every whole-space LGF `h` on every
probability space; the exceptional events stay separate for (A) and for each `p`. -/
theorem lawTransfer_crit (hd : 2 ≤ d) [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hA : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (W : WN d → Ω₁ → ℝ),
      IsWhiteNoise P₁ W → ∀ᵐ ω ∂P₁, confDim (D (Field.field31 P₁ W ω)).Space = d)
    (hB : ∀ p : ℝ, (d : ℝ) < p → ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (W : WN d → Ω₁ → ℝ), IsWhiteNoise P₁ W → ∀ᵐ ω ∂P₁, ∃ δ : MetricOn (D (Field.field31 P₁ W ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 :=
  ⟨lawTransfer_confDim hd hD hA P h hh, fun p hp => lawTransfer_qs hd hD p (hB p hp) P h hh⟩

end Assembly

end CriticalCase.CD
