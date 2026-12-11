import PositiveQMetric.S14.BridgedSrcMeshA

/-!
# SV-14.11–14 with nonsingularity only at the lattice nodes, derived from SV-14.10

The `_onA` chain of `BridgedSrcMeshA.lean` asks `∀ q, ∀ᵐ ω, (E ω).Nonsingular q`, but uses it
only at the points of the core menus `coreMenu z r L` (lattice nodes of rational annuli).

* `nonsingular_latNode_of_fineEdge`: a finite SV-14.10 fine-edge norm makes its base node
  nonsingular (a finite weighted connection to the neighbouring node is a finite connection).
* `ae_nonsingular_coreMenu_of_fineEdge`: hence the fine-edge moment bound alone gives almost sure
  nonsingularity at every core-menu node.
* `meshCoreEventBound_of_steps_onN`, `meshCoreEventBound_of_literal_labels_onN`: verbatim copies
  of the `_onA` theorems with `hns` asked only at core-menu nodes of the family `A`.
* `meshCoreEventBound_of_literal_labels_val`: the `_onA` conclusion with `hns` replaced by
  continuity of `val` for `E` (which the weight continuity `hcont` already needs).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

open Bridges Classical

/-- A finite fine-edge norm makes its base node nonsingular. -/
theorem nonsingular_latNode_of_fineEdge {d : ℕ} {Ω : Type*}
    (E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ) (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (cE : ℝ → ℝ) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {m : ℕ} (a : Zd d) (i : Fin d)
    (neg : Bool) {ω : Ω} (hval : Continuous (E ω).toExtMetric.val)
    (hG : Continuous fun x => G z r m x ω)
    (hfin : fineEdgeNorm E ξ G cE z r m a i neg ω < ⊤) :
    (E ω).toExtMetric.Nonsingular (latNode z r m a) := by
  have hW : (E ω).toExtMetric.weightedDistOn
      (fun y => Real.exp (-ξ * G z r m (coordEquiv d y) ω))
      {y | ‖y - latNode z r m a‖ < 2 * r * rscale m}
      (latNode z r m a, latNode z r m (coreEdgeTarget a i neg)) < ⊤ := by
    have hfin' := hfin.ne
    unfold fineEdgeNorm at hfin'
    rw [Ne, ENNReal.div_eq_top] at hfin'
    push Not at hfin'
    exact lt_top_iff_ne_top.mpr fun h => ENNReal.ofReal_ne_top (hfin'.2 h)
  have hwc : ContinuousOn ((fun y => Real.exp (-ξ * G z r m (coordEquiv d y) ω)) ∘
      (E ω).toExtMetric.val) ((E ω).toExtMetric.pt '' {y | ‖y - latNode z r m a‖ < 2 * r * rscale m}) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (hG.comp ((continuous_coordEquiv d).comp hval)))).continuousOn)
  rw [(E ω).toExtMetric.weightedDistOn_eq_iInf_unitSpeed _ _ hwc (fun _ _ => Real.exp_pos _)] at hW
  simp only [iInf_lt_iff] at hW
  obtain ⟨L, P, hL, _, hu, h0, h1, _, _⟩ := hW
  have hxy := edist_le_curveLength P hL
  rw [curveLength_of_hasUnitSpeedOn hu ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩, sub_zero, h0, h1] at hxy
  refine ⟨latNode z r m (coreEdgeTarget a i neg), ?_, ?_⟩
  · intro hyx
    have hyx' := congrFun hyx i
    have e : ∀ b : Zd d, (latPt (rscale m) b).ofLp i = rscale m * (b i : ℝ) := fun b => rfl
    simp only [latNode] at hyx'
    rw [e, e] at hyx'
    have hs : r * rscale m ≠ 0 := (mul_pos hr (rscale_pos m)).ne'
    have h2 : r * rscale m * (((coreEdgeTarget a i neg i : ℤ) : ℝ) - ((a i : ℤ) : ℝ)) = 0 := by
      linear_combination hyx'
    rcases mul_eq_zero.mp h2 with h | h
    · exact hs h
    · have h3 : coreEdgeTarget a i neg i = a i := by exact_mod_cast sub_eq_zero.mp h
      unfold coreEdgeTarget at h3
      cases neg <;> simp at h3
  · show (E ω).toExtMetric (latNode z r m a, latNode z r m (coreEdgeTarget a i neg)) < ⊤
    exact hxy.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)

/-- SV-14.10's fine-edge moment bound gives almost sure nonsingularity at every core-menu node of
a family of annuli. -/
theorem ae_nonsingular_coreMenu_of_fineEdge {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (A : (Fin d → ℝ) → ℝ → Prop)
    (E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ) (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (cE : ℝ → ℝ) (hval : ∀ ω, Continuous (E ω).toExtMetric.val)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r m a i neg, (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm) :
    ∀ z r, A z r → 0 < r → ∀ L : ℕ, ∀ q ∈ coreMenu z r L,
      ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q := by
  intro z r hA hr L q hq
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hq
  let i : Fin d := ⟨0, NeZero.pos d⟩
  have hfin : ∀ᵐ ω ∂P, fineEdgeNorm E ξ G cE z r L a i false ω < ⊤ := by
    have hlt : (∫⁻ ω, fineEdgeNorm E ξ G cE z r L a i false ω ^ p ∂P) ≠ ⊤ :=
      ne_top_of_le_ne_top hCm (hmomY z r L a i false)
    have := ae_lt_top' ((hYm z r L a i false).pow_const p).aemeasurable hlt
    filter_upwards [this] with ω hω
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp] at hω
    exact lt_irrefl _ hω
  filter_upwards [hfin] with ω hω
  exact nonsingular_latNode_of_fineEdge E ξ G cE hr a i false (hval ω) (hGc z r hA L ω) hω

set_option maxHeartbeats 1600000 in
theorem meshCoreEventBound_of_steps_onN {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    (A : (Fin d → ℝ) → ℝ → Prop)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a T C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hT : 0 < T) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hns : ∀ z r, A z r → 0 < r → ∀ L : ℕ, ∀ q ∈ coreMenu z r L,
      ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q)
    -- the coarse fields of the annulus `(z,r)`, at mesh scales `r 2^-n`
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, A z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, A z r → ∀ n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r, A z r → ∀ (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    -- SV-14.11: the §3 hypotheses on the upper fine good-edge labels
    (GoodEv : (Fin d → ℝ) → ℝ → ℕ → Zd d → Set Ω)
    (R N : ℕ) (ε θ : ℝ≥0∞) (hθ : θ ≤ 1)
    (hεθ : ε ≤ θ ^ ((R + 1) ^ d)) (h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hmG : ∀ z r m a, MeasurableSet (GoodEv z r m a))
    (hmN : ∀ z r m a, MeasurableSet (niceEvent (GoodEv z r) m a))
    (hεG : ∀ z r m a, P (GoodEv z r m a)ᶜ ≤ ε)
    (hεN : ∀ z r m a, P (niceEvent (GoodEv z r) m a)ᶜ ≤ ε)
    (hPBG : ∀ z r, A z r → ∀ m, ProductBound P (fun a => (GoodEv z r m a)ᶜ) R)
    (hPBN : ∀ z r, A z r → ∀ m, ProductBound P (fun a => (niceEvent (GoodEv z r) m a)ᶜ) R)
    (hNG : ∀ z r m a ω, ω ∉ GoodEv z r m a → WithinInf ((N * 2 ^ m : ℕ) : ℤ) a 0)
    (hNN : ∀ z r m a ω, ω ∉ niceEvent (GoodEv z r) m a →
      WithinInf ((N * 2 ^ m : ℕ) : ℤ) a 0)
    (hedge : ∀ z r ω m a, ω ∈ GoodEv z r m a →
      (fun i => z i + r * latPt (rscale m) a i) ∈ workingAnnulus z r →
      ∀ a', LAdj a a' →
        (E ω).toExtMetric.weightedDistOn (fun y => Real.exp (-ξ * G z r m (coordEquiv d y) ω))
          {y | ‖y - (fun i => z i + r * latPt (rscale m) a i)‖ < 2 * r * rscale m}
          ((fun i => z i + r * latPt (rscale m) a i),
            (fun i => z i + r * latPt (rscale m) a' i)) ≤
          ENNReal.ofReal (T * cE (r * rscale m)))
    -- SV-14.10: inverse moments of the fine shell crossings, uniform in the cell
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (hA : A z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r (hA : A z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBoundOn A P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) := by
  classical
  -- global deterministic constants, fixed before the annulus
  set α : ℝ := τ * Real.log 2 / (2 * ξ) with hα
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hαpos : 0 < α := by positivity
  have hsd : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  set A : ℝ := 69 * Real.sqrt d + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  set Cup : ℝ := 2 * ((10 * 2 + 27 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * T with hCup
  have hCup0 : 0 ≤ Cup := by positivity
  set κ : ℝ := 3 * Real.sqrt d + 1 with hκ
  have hκ1 : 1 ≤ κ := by linarith
  obtain ⟨Cτ, hCτ, tailLow, htailLow, Nlow, hlow⟩ := lower_mesh_charges hW K hξ hτ ha hdecay
    2 A hA1 ((9 : ℝ≥0∞) ^ d) (by simp) Cinv hCinv Cup Cprof hCup0 hCprof
  obtain ⟨Lup, hup⟩ := upper_mesh_links hd
  obtain ⟨Lcore, hcore⟩ := mesh_core_connects_representatives hd 2
  obtain ⟨cmom, hcmom⟩ := core_increment_sum_moment hW K h hsph hκ1 hξ
  refine ⟨Cτ, hCτ, fun p hp => ?_⟩
  set upTail : ℕ → ℝ := fun L => (2 * (2 * (N : ℝ) + 1) ^ d) *
    ∑' m : ℕ, if L - 1 ≤ m then meshTailWeight d m else 0 with hupTail
  have hupT : Tendsto upTail atTop (𝓝 0) := by
    simpa only [mul_zero] using (meshTail_tendsto_zero d).const_mul (2 * (2 * (N : ℝ) + 1) ^ d)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (hupT.eventually (Iic_mem_nhds (half_pos hp)))
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.mp (htailLow.eventually
    (Iic_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hp))))
  refine ⟨max (max (max Lup Lcore) (max Nlow Lm)) (max (max L₂ L₃) 5), fun L₀ hL₀ => ?_⟩
  have hLup : Lup ≤ L₀ := by omega
  have hLcore : Lcore ≤ L₀ := by omega
  have hNlow : max Nlow Lm ≤ L₀ := by omega
  have hL2 : L₂ ≤ L₀ := by omega
  have hL3 : L₃ ≤ L₀ := by omega
  have hL5 : 5 ≤ L₀ := by omega
  set C₁ : ℝ := 4 * (d : ℝ) * (7 : ℝ) ^ d * T with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set Cz : ℝ := C₁ * (2 : ℝ) ^ (d * L₀) * (C₀ * (2 : ℝ) ^ L₀) *
    Real.exp (cmom * ((L₀ : ℝ) + 1)) with hCz
  refine ⟨Cz, fun z r hA hr => ?_⟩
  -- the annulus objects
  let e := coordEquiv d
  let Glow : ℕ → Space d → Ω → ℝ := fun ℓ => G z r (ℓ + 1)
  let σ : ℕ → Scale := fun ℓ => ⟨r * rscale (ℓ + 1), mul_pos hr (rscale_pos _)⟩
  let cells : ℕ → Finset (Space d) := fun ℓ => (relevantCenters z r ℓ).image e
  have hcount : ∀ n, ((cells n).card : ℝ≥0∞) ≤
      (9 : ℝ≥0∞) ^ d * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * n)) :=
    fun n => by
      have h1 : (cells n).card ≤ (relevantCenters z r n).card := Finset.card_image_le
      exact le_trans (by exact_mod_cast h1) (card_relevantCenters_le z r n)
  let M : Bool → Ω → ExtMetric (Space d) := fun m ω => toSpace (cond m (E ω) (D ω)).toExtMetric
  let U : ℕ → Space d → Set (Space d) := fun ℓ v => shellSet (r * rscale ℓ) (e.symm v)
  let Ain : ∀ ℓ v, Set (U ℓ v) := fun ℓ v => shellIn (r * rscale ℓ) (e.symm v)
  let Bout : ∀ ℓ v, Set (U ℓ v) := fun ℓ v => shellOut (r * rscale ℓ) (e.symm v)
  let c : Bool → ℕ → ℝ := fun m ℓ => cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))
  have hc : ∀ m ℓ, 0 < c m ℓ := by
    intro m ℓ
    cases m
    · exact hcD _ (mul_pos hr (rscale_pos _))
    · exact hcE _ (mul_pos hr (rscale_pos _))
  have hU : ∀ ℓ v, U ℓ v ⊆ Metric.closedBall v ((σ ℓ).1 * (A * (1 + (ℓ : ℝ)) ^ 2)) := by
    intro ℓ v y hy
    have h1 := shellSet_subset_ball (d := d) (ρ := r * rscale ℓ) (e.symm v) hy
    refine Metric.closedBall_subset_closedBall ?_ h1
    have hrs := rscale_double_succ ℓ
    have hp : 1 ≤ (1 + (ℓ : ℝ)) ^ 2 := by nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
    have hpos : 0 < r * rscale (ℓ + 1) := mul_pos hr (rscale_pos _)
    change 2 * Real.sqrt d * (r * rscale ℓ) ≤ r * rscale (ℓ + 1) * (A * (1 + (ℓ : ℝ)) ^ 2)
    rw [hrs]
    have hA' : 4 * Real.sqrt d ≤ A * (1 + (ℓ : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hR : 0 < cE r / cD r := div_pos (hcE r hr) (hcD r hr)
  obtain ⟨evLow, hPlow, hLowω⟩ := hlow M cells hcount σ Glow (fun n ω => hGc z r hA (n + 1) ω)
    (fun n x => hGa z r hA (n + 1) x) (fun m n ω => hcont z r hA m (n + 1) ω) U Ain Bout hU c hc Lm
    (fun m ℓ v => hY z r hA m ℓ v) (fun ℓ hℓ m v _ => hmom z r hA hr ℓ hℓ m v) (cE r / cD r) hR
    (fun ℓ => hprofR r hr ℓ) L₀ hNlow
  obtain ⟨evUp, _, hPup, hsmallUp, hlinks⟩ := hup P (fun ω => (E ω).toExtMetric) (GoodEv z r)
    (hmG z r) (hmN z r) R N ε θ hθ hεθ h3 (hεG z r) (hεN z r) (hPBG z r hA) (hPBN z r hA)
    (hNG z r) (hNN z r) z r T hr hT (fun n => cE (r * rscale n))
    (fun n => hcE _ (mul_pos hr (rscale_pos n))) ξ (fun ω n y => G z r n (e y) ω)
    (fun _ m _ => α * m) (workingAnnulus z r) subset_rfl (hedge z r) L₀ hLup
  -- the core envelope (13.7)
  let ez := e z
  let S : Ω → ℝ := fun ω => ⨆ x : Metric.closedBall ez (κ * r), |G z r L₀ x ω - G z r L₀ ez ω|
  let Y : Ω → ℝ := fun ω => G z r L₀ ez ω - HigherDimLQGMetric.sphereAvg (h ω) r ez
  let Kc : ℝ := C₁ * (2 : ℝ) ^ (d * L₀) * (cE (r * rscale L₀) / cE r)
  let Z : Ω → ℝ := fun ω => Kc * Real.exp (ξ * (S ω + Y ω))
  obtain ⟨hSm, hSmom⟩ := hcmom L₀ ⟨r, hr⟩ ez (G z r L₀) (hGc z r hA L₀) (hGm z r hA L₀) (hGa z r hA L₀)
  have hKc0 : 0 ≤ Kc := by
    have := hcE (r * rscale L₀) (mul_pos hr (rscale_pos _))
    have := hcE r hr
    positivity
  have hKc : Kc ≤ C₁ * (2 : ℝ) ^ (d * L₀) * (C₀ * (2 : ℝ) ^ L₀) := by
    have hratio : cE (r * rscale L₀) / cE r ≤ C₀ * (2 : ℝ) ^ L₀ := by
      have hs : 0 < r * rscale L₀ := mul_pos hr (rscale_pos _)
      have hsr : r * rscale L₀ ≤ r := by
        have : rscale L₀ ≤ 1 := by unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      refine (hprofE _ r hs hsr).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
      rw [show r * rscale L₀ / r = rscale L₀ by field_simp]
      exact rscale_rpow_le L₀ (by nlinarith [mul_pos hξ hQ])
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  refine ⟨coreMenu z r L₀, core_menu_subset z hr L₀, fun q hq => hns z r hA hr L₀ q hq, Z, ?_, ?_,
    evUp ∩ evLow, ?_, ?_⟩
  · -- measurability of the envelope
    have hY : Measurable Y := (hGm z r hA L₀ ez).sub (HigherDimLQGMetric.Measurable.sphereAvg hh r ez)
    exact ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul
      (Real.measurable_exp.comp_aemeasurable ((hSm.add hY.aemeasurable).const_mul ξ)))
  · -- its first moment
    calc ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P
        = ∫⁻ ω, ENNReal.ofReal Kc * ENNReal.ofReal (Real.exp (ξ * (S ω + Y ω))) ∂P :=
          lintegral_congr fun ω => ENNReal.ofReal_mul hKc0
      _ = ENNReal.ofReal Kc * ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * (S ω + Y ω))) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Kc * ENNReal.ofReal (Real.exp (cmom * ((L₀ : ℝ) + 1))) :=
          mul_le_mul' le_rfl hSmom
      _ ≤ ENNReal.ofReal Cz := by
          rw [← ENNReal.ofReal_mul hKc0, hCz]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKc (Real.exp_pos _).le)
  · -- failure probability
    have hup' : P evUpᶜ ≤ ENNReal.ofReal (p / 2) := by
      have h1 : P evUpᶜ = ENNReal.ofReal (P evUpᶜ).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (hPup.trans (hL₂ L₀ hL2))
    have hlow' : P evLowᶜ ≤ ENNReal.ofReal (p / 2) := hPlow.trans (hL₃ L₀ hL3)
    rw [compl_inter]
    calc P (evUpᶜ ∪ evLowᶜ) ≤ P evUpᶜ + P evLowᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) := add_le_add hup' hlow'
      _ = ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · rintro ω ⟨hωU, hωL⟩ H hZH
    -- (i) the SV-14.12 oscillation clause gives the SV-14.11 routing hypothesis
    have hosc : ∀ x : Fin d → ℝ, x ∈ testBand z r → ∀ m, L₀ ≤ m → ∀ y : Fin d → ℝ,
        ‖y - x‖ < ((3 * 2 + 11 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) * r →
        ξ * G z r (m + 1) (e y) ω ≤
          ξ * G z r (m + 1) (e (cellCenter z (r * rscale m) x)) ω + ξ * (α * m) := by
      intro x hx m hm y hy
      set v := cellCenter z (r * rscale m) x with hv
      have hvrel : v ∈ relevantCenters z r m := cellCenter_mem_relevantCenters z hr m hx.2
      have hcell : e v ∈ cells m := Finset.mem_image_of_mem e hvrel
      have hO := (hLowω ω hωL m hm (e v) hcell).1
      have hdist := cellCenter_dist_le z (mul_pos hr (rscale_pos m)) x
      have hyv := routing_dist_le hr m hy hdist
      have hball : e y ∈ Metric.closedBall (e v) ((σ m).1 * (A * (1 + (m : ℝ)) ^ 2)) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := norm_coordEquiv_le (y - v)
        have h2 : ‖e y - e v‖ = ‖coordEquiv d (y - v)‖ := rfl
        rw [h2]
        refine h1.trans ?_
        change Real.sqrt d * ‖y - v‖ ≤ r * rscale (m + 1) * (A * (1 + (m : ℝ)) ^ 2)
        exact (mul_le_mul_of_nonneg_left hyv hsd).trans
          (sqrt_routing_le (mul_pos hr (rscale_pos _)).le (by positivity))
      have hGy := (abs_le.mp (hO (e y) hball)).2
      have hle : G z r (m + 1) (e y) ω ≤ G z r (m + 1) (e v) ω + α * m := by
        change Glow m (e y) ω - Glow m (e v) ω ≤ α * m at hGy
        change Glow m (e y) ω ≤ Glow m (e v) ω + α * m
        linarith
      have := mul_le_mul_of_nonneg_left hle hξ.le
      rw [mul_add] at this
      exact this
    -- (ii) representatives and links (SV-14.11) at every point of the test band
    have hrep : ∀ x : Fin d → ℝ, ∃ sx : ℕ → Zd d, x ∈ testBand z r →
        (∀ m, L₀ ≤ m →
          sx m ∈ infCluster (NiceSitesOf {b | ω ∈ GoodEv z r m b}
            {b | ω ∈ GoodEv z r (m + 1) b}) ∧
          ‖(fun i => z i + r * latPt (rscale m) (sx m) i) - x‖ ≤
            ((2 : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m * r) ∧
        ∀ m, L₀ ≤ m →
          ∃ J : Path ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale m) (sx m) i))
              ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale (m + 1)) (sx (m + 1)) i)),
            pathLength J ≤ ENNReal.ofReal
              ((2 * ((10 * 2 + 27 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * T) *
                (1 + (m : ℝ)) ^ (2 * d) * cE (r * rscale (m + 1)) * Real.exp
                  (ξ * G z r (m + 1) (e (cellCenter z (r * rscale m) x)) ω + ξ * (α * m))) ∧
            (∀ t, (E ω).toExtMetric.val (J t) ∈ workingAnnulus z r) ∧
            ∀ t, ‖(E ω).toExtMetric.val (J t) - x‖ <
              (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 * rscale m * r := by
      intro x
      by_cases hx : x ∈ testBand z r
      · have hphys := phys_normalized z x hr
        have hx' : (fun i => z i + r * (e (r⁻¹ • (x - z))) i) ∈ testBand z r := by
          rw [hphys]; exact hx
        obtain ⟨sx, h1, h2⟩ := hlinks ω hωU (e (r⁻¹ • (x - z))) hx' (by
          rw [hphys]
          exact hosc x hx)
        rw [hphys] at h1 h2
        exact ⟨sx, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => 0, fun h => absurd h hx⟩
    choose sx hsx using hrep
    have hJ : ∀ x (hx : x ∈ testBand z r) m (_hm : L₀ ≤ m),
        ∃ J : Path ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale m) (sx x m) i))
            ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale (m + 1)) (sx x (m + 1)) i)),
          pathLength J ≤ ENNReal.ofReal
            ((2 * ((10 * 2 + 27 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * T) *
              (1 + (m : ℝ)) ^ (2 * d) * cE (r * rscale (m + 1)) * Real.exp
                (ξ * G z r (m + 1) (e (cellCenter z (r * rscale m) x)) ω + ξ * (α * m))) ∧
          (∀ t, (E ω).toExtMetric.val (J t) ∈ workingAnnulus z r) ∧
          ∀ t, ‖(E ω).toExtMetric.val (J t) - x‖ <
            (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 * rscale m * r :=
      fun x hx m hm => (hsx x hx).2 m hm
    choose Jf hJf using hJ
    -- (iii) the core at depth L₀ (SV-14.13)
    have hfin : ({a | ω ∈ GoodEv z r L₀ a})ᶜ.Finite :=
      (withinInf_origin_finite ((N * 2 ^ L₀ : ℕ) : ℤ)).subset fun a ha => hNG z r L₀ a ω ha
    have hsm := (hsmallUp ω hωU L₀ (by omega)).1
    have hGV : ∀ y ∈ workingAnnulus z r,
        ξ * G z r L₀ (e y) ω ≤ ξ * (G z r L₀ ez ω + S ω) := by
      intro y hy
      have hball : e y ∈ Metric.closedBall ez (κ * r) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := norm_coordEquiv_le (y - z)
        have hyz : ‖y - z‖ < 3 * r := hy.2
        calc ‖e y - ez‖ = ‖coordEquiv d (y - z)‖ := rfl
          _ ≤ Real.sqrt d * ‖y - z‖ := h1
          _ ≤ Real.sqrt d * (3 * r) := mul_le_mul_of_nonneg_left hyz.le hsd
          _ ≤ κ * r := by rw [hκ]; nlinarith
      have h := abs_sub_le_iSup_closedBall (fun x => G z r L₀ x ω) (hGc z r hA L₀ ω) ez hball
      have h' := (abs_le.mp h).2
      have : G z r L₀ (e y) ω ≤ G z r L₀ ez ω + S ω := by
        change G z r L₀ (e y) ω - G z r L₀ ez ω ≤ S ω at h'
        linarith
      exact mul_le_mul_of_nonneg_left this hξ.le
    obtain ⟨mass, hmass, hconn⟩ := hcore L₀ hLcore (E ω).toExtMetric
      {a | ω ∈ GoodEv z r L₀ a} {a | ω ∈ GoodEv z r (L₀ + 1) a} hfin hsm z r T
      (cE (r * rscale L₀)) hr hT (hcE _ (mul_pos hr (rscale_pos _))) ξ
      (fun y => G z r L₀ (e y) ω) (ξ * (G z r L₀ ez ω + S ω)) hGV
      (fun a ha hnode a' hadj => hedge z r ω L₀ a ha hnode a' hadj)
    -- (iv) the core cost is at most `H R_r sᴰ_r(z)` when `Z ≤ H`
    have hcost : mass ≤ ENNReal.ofReal (H * (cE r / cD r) *
        (cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z)))) := by
      refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
      exact core_cost_le (hcE r hr) (hcD r hr) hZH
    -- (v) the realization
    have hband_V : ∀ x, x ∈ testBand z r → x ∈ workingAnnulus z r :=
      fun x hx => testBand_subset_workingAnnulus z hr hx
    have hcoreconn : ∀ x (hx : x ∈ testBand z r) x' (hx' : x' ∈ testBand z r),
        sx x L₀ ∈ coreMenuIndices d L₀ ∧ sx x' L₀ ∈ coreMenuIndices d L₀ ∧
        ∃ J : Path ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale L₀) (sx x L₀) i))
            ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale L₀) (sx x' L₀) i)),
          pathLength J ≤ mass ∧ ∀ t, (E ω).toExtMetric.val (J t) ∈ workingAnnulus z r := by
      intro x hx x' hx'
      obtain ⟨hu, hux⟩ := (hsx x hx).1 L₀ le_rfl
      obtain ⟨hu', hux'⟩ := (hsx x' hx').1 L₀ le_rfl
      have hclose : ∀ y (u : Zd d), ‖(fun i => z i + r * latPt (rscale L₀) u i) - y‖ ≤
          ((2 : ℝ) + 2) * (1 + (L₀ : ℝ)) ^ 2 * rscale L₀ * r →
          ‖WithLp.ofLp (latPt (rscale L₀) u) - r⁻¹ • (y - z)‖ ≤
            ((2 : ℕ) + 2) * (1 + (L₀ : ℝ)) ^ 2 * rscale L₀ := by
        intro y u hyu
        rw [norm_phys_sub z y (WithLp.ofLp (latPt (rscale L₀) u)) hr] at hyu
        push_cast
        have : r * ‖WithLp.ofLp (latPt (rscale L₀) u) - r⁻¹ • (y - z)‖ ≤
            r * (((2 : ℝ) + 2) * (1 + (L₀ : ℝ)) ^ 2 * rscale L₀) := by linarith
        exact le_of_mul_le_mul_left this hr
      exact hconn _ _ _ _ (normalized_mem_testBand hr hx) (normalized_mem_testBand hr hx')
        hu hu' (hclose x _ hux) (hclose x' _ hux')
    have hρ5 : ∀ k, r * rscale (L₀ + k) ≤ r / 32 := by
      intro k
      have h1 : rscale (L₀ + k) ≤ rscale 5 := by
        unfold rscale
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : rscale 5 = 1 / 32 := by unfold rscale; norm_num
      rw [h2] at h1
      calc r * rscale (L₀ + k) ≤ r * (1 / 32) := mul_le_mul_of_nonneg_left h1 hr.le
        _ = r / 32 := by ring
    have hlowerM : ∀ (m : Bool) (k : ℕ) (i : Fin d → ℤ) (Pc : ℝ → Fin d → ℝ) (a b : ℝ),
        (cond m (E ω) (D ω)).toExtMetric.IsCurve Pc a b →
        ‖Pc a - meshCenter z (r * rscale (L₀ + k)) i‖ = r * rscale (L₀ + k) →
        ‖Pc b - meshCenter z (r * rscale (L₀ + k)) i‖ = 2 * (r * rscale (L₀ + k)) →
        MapsTo Pc (Icc a b) (testBand (meshCenter z (r * rscale (L₀ + k)) i) (r * rscale (L₀ + k))) →
        meshCenter z (r * rscale (L₀ + k)) i ∈ relevantCenters z r (L₀ + k) →
        ENNReal.ofReal (lowerShellCharge (L₀ + k) τ (c m (L₀ + k)) ξ
          (Glow (L₀ + k) (e (meshCenter z (r * rscale (L₀ + k)) i)) ω)
          (τ * Real.log 2 / (2 * ξ) * ((L₀ + k : ℕ) : ℝ))) ≤
          (cond m (E ω) (D ω)).toExtMetric.len Pc a b := by
      intro m k i Pc a b hP h0 h1 hmaps hrel
      have hcell : e (meshCenter z (r * rscale (L₀ + k)) i) ∈ cells (L₀ + k) :=
        Finset.mem_image_of_mem e hrel
      have hPU : MapsTo (e ∘ Pc) (Icc a b)
          (U (L₀ + k) (e (meshCenter z (r * rscale (L₀ + k)) i))) :=
        fun t ht => ⟨Pc t, hmaps ht, rfl⟩
      have hl := (hLowω ω hωL (L₀ + k) (Nat.le_add_right _ _) _ hcell).2.1 m (e ∘ Pc) a b
        (toSpace_isCurve _ hP) hPU h0 h1
      rwa [toSpace_len] at hl
    refine ⟨{
      ρ_mem := fun k => ⟨mul_pos hr (rscale_pos _), hρ5 k⟩
      U := fun ℓ v => if v ∈ relevantCenters z r ℓ then
        upperLinkCharge d ℓ Cup (c true ℓ) ξ (Glow ℓ (e v) ω) (τ * Real.log 2 / (2 * ξ) * ℓ)
        else 0
      LD := fun ℓ v => if v ∈ relevantCenters z r ℓ then
        lowerShellCharge ℓ τ (c false ℓ) ξ (Glow ℓ (e v) ω) (τ * Real.log 2 / (2 * ξ) * ℓ)
        else 0
      LE := fun ℓ v => if v ∈ relevantCenters z r ℓ then
        lowerShellCharge ℓ τ (c true ℓ) ξ (Glow ℓ (e v) ω) (τ * Real.log 2 / (2 * ξ) * ℓ)
        else 0
      U_nonneg := ?_
      ratioD := ?_
      ratioE := ?_
      lowerD := ?_
      lowerE := ?_
      rep := fun ℓ x => fun i => z i + r * latPt (rscale ℓ) (sx x ℓ) i
      link := fun k x hx => Jf x hx (L₀ + k) (Nat.le_add_right _ _)
      link_len := ?_
      link_V := fun k x hx t => (hJf x hx (L₀ + k) (Nat.le_add_right _ _)).2.1 t
      radius := fun k => (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + ((L₀ + k : ℕ) : ℝ)) ^ 2 *
        rscale (L₀ + k) * r
      radius_tendsto := ?_
      link_near := ?_
      rep_tendsto := ?_
      rep_menu := ?_
      menu_V := core_menu_subset z hr L₀
      core := ?_ }⟩
    · intro k i
      split_ifs
      · have hc1 := hc true (L₀ + k)
        unfold upperLinkCharge
        positivity
      · exact le_rfl
    · intro k i
      split_ifs with hrel
      · have hcell : e (meshCenter z (r * rscale (L₀ + k)) i) ∈ cells (L₀ + k) :=
          Finset.mem_image_of_mem e hrel
        have hr' := (hLowω ω hωL (L₀ + k) (Nat.le_add_right _ _) _ hcell).2.2.1
        calc _ ≤ _ := hr'
          _ = _ := by ring
      · simp
    · intro k i
      split_ifs with hrel
      · have hcell : e (meshCenter z (r * rscale (L₀ + k)) i) ∈ cells (L₀ + k) :=
          Finset.mem_image_of_mem e hrel
        exact (hLowω ω hωL (L₀ + k) (Nat.le_add_right _ _) _ hcell).2.2.2
      · simp
    · intro k i P' a b hP _ _ h0 h1 hmaps
      split_ifs with hrel
      · exact hlowerM false k i P' a b hP h0 h1 hmaps hrel
      · simp
    · intro k i P' a b hP _ _ h0 h1 hmaps
      split_ifs with hrel
      · exact hlowerM true k i P' a b hP h0 h1 hmaps hrel
      · simp
    · intro k x hx
      have hrel := cellCenter_mem_relevantCenters z hr (L₀ + k) hx.2
      dsimp only
      rw [if_pos hrel]
      exact (hJf x hx (L₀ + k) (Nat.le_add_right _ _)).1
    · have hf : Tendsto (fun m : ℕ => (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 *
          rscale m * r) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (polynomial_mesh_radius_tendsto_zero (2 * ((3 * 2 + 11 : ℕ) : ℝ))).mul_const r
      have := (tendsto_add_atTop_iff_nat L₀).mpr hf
      refine this.congr fun k => ?_
      rw [Nat.add_comm k L₀]
    · intro k x hx t
      rw [dist_eq_norm]
      exact (le_of_lt ((hJf x hx (L₀ + k) (Nat.le_add_right _ _)).2.2 t))
    · intro x hx
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hf : Tendsto (fun m : ℕ => ((2 : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m * r)
          atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (polynomial_mesh_radius_tendsto_zero ((2 : ℝ) + 2)).mul_const r
      have hg : Tendsto (fun k : ℕ => ((2 : ℝ) + 2) * (1 + ((L₀ + k : ℕ) : ℝ)) ^ 2 *
          rscale (L₀ + k) * r) atTop (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat L₀).mpr hf).congr fun k => by rw [Nat.add_comm k L₀]
      exact squeeze_zero (fun k => norm_nonneg _)
        (fun k => ((hsx x hx).1 (L₀ + k) (Nat.le_add_right _ _)).2) hg
    · intro x hx
      obtain ⟨hu, _, _⟩ := hcoreconn x hx x hx
      exact Finset.mem_image.mpr ⟨sx x L₀, hu, rfl⟩
    · intro x hx x' hx'
      obtain ⟨_, _, J, hJm, hJV⟩ := hcoreconn x hx x' hx'
      refine le_trans ?_ (hJm.trans hcost)
      exact internalEDist_le_pathLength (Y := (E ω).toExtMetric.pt '' workingAnnulus z r) J
        (fun t => ⟨(E ω).toExtMetric.val (J t), hJV t, rfl⟩)

theorem meshCoreEventBound_of_literal_labels_onN {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    (A : (Fin d → ℝ) → ℝ → Prop)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hns : ∀ z r, A z r → 0 < r → ∀ L : ℕ, ∀ q ∈ coreMenu z r L,
      ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, A z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, A z r → ∀ n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r, A z r → ∀ (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    -- SV-14.10 for the fine edges: a uniform moment bound
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r m a i neg, (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm)
    -- SV-12.16: independence of the labels of separated sites, for every threshold
    (R : ℕ)
    (hind : ∀ T z r, A z r → ∀ m,
      SeparatedLabelIndependence P (fun b => (literalGood (fineEdgeNorm E ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ G cE) T z r) m b)ᶜ) R)
    -- SV-14.10: inverse moments of the fine shell crossings
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (hA : A z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r (hA : A z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBoundOn A P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) := by
  classical
  -- Peierls constants
  set θ : ℝ≥0∞ := (2 * 3 ^ d)⁻¹ with hθdef
  have h3d : (3 : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3dt : (3 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hθ0 : θ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num) h3dt)
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    apply ENNReal.inv_le_one.mpr
    calc (1 : ℝ≥0∞) ≤ 2 := by norm_num
      _ ≤ 2 * 3 ^ d := le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))
  have h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ := by
    rw [hθdef, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm (2⁻¹ : ℝ≥0∞), ← mul_assoc, ENNReal.mul_inv_cancel h3d h3dt, one_mul]
  set ε : ℝ≥0∞ := θ ^ ((R + 1) ^ d) with hεdef
  have hε0 : ε ≠ 0 := pow_ne_zero _ hθ0
  have hεt : ε ≠ ⊤ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hθ1)
  set c13 : ℝ≥0∞ := 1 + 13 ^ d with hc13
  have hc13t : c13 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.pow_ne_top (by norm_num)⟩
  have hc130 : c13 ≠ 0 := by simp [hc13]
  set εg : ℝ≥0∞ := ε / c13 with hεg
  have hεg0 : 0 < εg := ENNReal.div_pos hε0 hc13t
  -- the deterministic good-edge threshold
  obtain ⟨T₀, hT00, hT0t, hT0⟩ := goodEdge_threshold_uniform P
    (ι := (Fin d → ℝ) × ℝ × ℕ × Zd d)
    (fun j => fineEdgeNorm E ξ G cE j.1 j.2.1 j.2.2.1 j.2.2.2) hp Cm hCm
    (fun j i neg => ((hYm _ _ _ _ i neg).pow_const p).aemeasurable)
    (fun j i neg => hmomY _ _ _ _ i neg) εg hεg0
  have hTpos : 0 < T₀.toReal := ENNReal.toReal_pos hT00 hT0t
  let Good := fun z r m b => literalGood (fineEdgeNorm E ξ G cE) T₀ z r m b
  have hgoodfail : ∀ z r m b, P (Good z r m b)ᶜ ≤ εg := by
    intro z r m b
    refine (measure_mono fun ω hω => ?_).trans (hT0 (z, r, m, b))
    intro hall
    exact hω (Or.inr hall)
  have hεG : ∀ z r m b, P (Good z r m b)ᶜ ≤ ε :=
    fun z r m b => (hgoodfail z r m b).trans (ENNReal.div_le_of_le_mul
      (le_mul_of_one_le_right' (by rw [hc13]; exact le_self_add)))
  have hεN : ∀ z r m b, P (niceEvent (Good z r) m b)ᶜ ≤ ε := by
    intro z r m b
    refine (niceEvent_failure_le P (Good z r) εg (hgoodfail z r) m b).trans (le_of_eq ?_)
    rw [← hc13, hεg, ENNReal.mul_div_cancel hc130 hc13t]
  exact meshCoreEventBound_of_steps_onN hd A P hW K h hh hsph D E hξ hQ hτ ha hdecay hTpos hC₀ hCprof
    cD cE hcD hcE hprofE hprofR hns G hGc hGm hGa hcont Good R 6 ε θ hθ1 le_rfl h3
    (fun z r m b => literalGood_measurable _ T₀ hYm z r m b)
    (fun z r m b => niceEvent_measurable _ (literalGood_measurable _ T₀ hYm z r) m b)
    hεG hεN
    (fun z r hA m => productBound_of_separated P _ R (hind T₀ z r hA m).1)
    (fun z r hA m => productBound_of_separated P _ R (hind T₀ z r hA m).2)
    (fun z r m b ω hω => literalGood_finiteRange _ T₀ z r m b ω hω)
    (fun z r m b ω hω => literalNice_finiteRange _ T₀ z r m b ω hω)
    (fun z r ω m b hω hnode b' hadj => by
      have hr : 0 < r := by
        have h1 := hnode.1
        have h2 := hnode.2
        linarith [norm_nonneg ((fun i => z i + r * latPt (rscale m) b i) - z)]
      exact literalGood_edge E ξ G cE hT0t hr (hcE _ (mul_pos hr (rscale_pos m))) ω hω hnode
        b' hadj)
    Cinv hCinv Lm hY hmom

/-- The `_onA` conclusion with nonsingularity replaced by continuity of `val` for `E`: the nodes
are nonsingular by SV-14.10's fine-edge moments. -/
theorem meshCoreEventBound_of_literal_labels_val {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    (A : (Fin d → ℝ) → ℝ → Prop)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hval : ∀ ω, Continuous (E ω).toExtMetric.val)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, A z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, A z r → ∀ n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r, A z r → ∀ (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r m a i neg, (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm)
    (R : ℕ)
    (hind : ∀ T z r, A z r → ∀ m,
      SeparatedLabelIndependence P (fun b => (literalGood (fineEdgeNorm E ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ G cE) T z r) m b)ᶜ) R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (hA : A z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r (hA : A z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBoundOn A P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) :=
  meshCoreEventBound_of_literal_labels_onN hd A P hW K h hh hsph D E hξ hQ hτ ha hdecay hC₀ hCprof
    cD cE hcD hcE hprofE hprofR
    (ae_nonsingular_coreMenu_of_fineEdge P A E ξ G cE hval hGc hp Cm hCm hYm hmomY)
    G hGc hGm hGa hcont hp Cm hCm hYm hmomY R hind Cinv hCinv Lm hY hmom

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.nonsingular_latNode_of_fineEdge
#print axioms PositiveQMetric.S14.ae_nonsingular_coreMenu_of_fineEdge
#print axioms PositiveQMetric.S14.meshCoreEventBound_of_literal_labels_val
