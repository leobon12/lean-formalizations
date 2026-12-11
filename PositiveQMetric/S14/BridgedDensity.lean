import PositiveQMetric.S14.DenseComparison
import PositiveQMetric.S14.FineRestoration
import PositiveQMetric.Prelim.E24CoarseFirst
import PositiveQMetric.S14.Transport

/-!
# SV-14.18's density input from Lemma 2.9 (coarse threshold first) and SV-14.17

Corollary 13.9, paper text lines 3213–3240: "Lemma 2.9 applies before and after
determination". This file derives `AnnularMixedDensityInput` (the density input
of `comparison_of_profile_small_on_dense_blocks`) from:

* Lemma 2.9 with the coarse threshold chosen first, E-24-c2's
  `e24_many_good_annuli_every_point_coarse_first` (the repair of finding F1);
* the SV-14.17 fine labels: the fine mixed-success failure events of the
  actual fine metrics `e^{-ξG}·D`, `e^{-ξG}·E`, where `G` is E-24's coarse
  increment anchored at the annulus centre (`e24FineFailure`). Their failure
  probability comes from SV-14.14 (`FullMixedEventBound`) and the coarse
  oscillation bound `e24_coarse_osc_small` (Markov on E-24's proved uniform
  coarse mean, i.e. Lemma 2.5 for this field) through the deletion lemma
  `mixedSuccess_fine_of_full`; the transfer is the restoration lemma
  `mixedSuccess_full_of_fine` at the threshold `M` fixed first;
* the independence of fine labels on disjoint fine footprints, the named input
  `FineMixedFailureIndependenceInput` (SV-12.16 local fine kernels with the
  SV-14.15–16 locality of the fine mixed-success event).

The fine coefficient `ε e^{-2ξM}` is chosen after `M`, exactly as the blueprint
("start with a correspondingly smaller fine coefficient") requires.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLFPP

namespace PositiveQMetric.S14

/-- The actual fine metric: `M` weighted by `e^{-ξ g}` (coordinates of `Space d`). -/
def e24Fine {d : ℕ} (M : LSCMetric (Fin d → ℝ)) (hval : Continuous M.toExtMetric.val)
    (ξ : ℝ) (g : Rd d → ℝ) (hg : Continuous g) : ExtMetric (Fin d → ℝ) :=
  M.toExtMetric.weighted (fun x => Real.exp (-ξ * g (coordEquiv d x)))
    ((Real.continuous_exp.comp (continuous_const.mul (hg.comp (continuous_coordEquiv d)))).comp
      hval) (fun _ => Real.exp_pos _)

/-- The SV-14.17 fine label: failure of fine mixed success at the annulus of
radius `r` centred at `z`, with E-24's coarse field `G r z` deleted. -/
def e24FineFailure {d : ℕ} {Ω : Type*} (D E : Ω → LSCMetric (Fin d → ℝ))
    (hvalD : ∀ ω, Continuous (D ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E ω).toExtMetric.val) (ξ : ℝ)
    (G : Scale → Rd d → Rd d → Ω → ℝ) (hGc : ∀ r z ω, Continuous fun x => G r z x ω)
    (cD cE : ℝ → ℝ) (ε' K' : ℝ) (r : Scale) (z : Rd d) : Set Ω :=
  {ω | ¬ MixedSuccess (e24Fine (D ω) (hvalD ω) ξ (fun x => G r z x ω) (hGc r z ω))
    (e24Fine (E ω) (hvalE ω) ξ (fun x => G r z x ω) (hGc r z ω))
    ε' (K' * (cE r.1 / cD r.1)) 3 (WithLp.ofLp z) r.1}

/-- Producing steps SV-12.16 (local fine-buffer conditional kernels,
`fine_buffer_conditional_kernel`; product of local kernels as in E-24's
`E24PermittedLabels`) with the SV-14.15–16 locality of the fine mixed-success
event: fine labels on pairwise disjoint fine footprints are independent. -/
def FineMixedFailureIndependenceInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → LSCMetric (Fin d → ℝ))
    (hvalD : ∀ ω, Continuous (D ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E ω).toExtMetric.val) (ξ : ℝ)
    (G : Scale → Rd d → Rd d → Ω → ℝ) (hGc : ∀ r z ω, Continuous fun x => G r z x ω)
    (cD cE : ℝ → ℝ) (U : Set (Rd d)) (δ : ℝ) : Prop :=
  ∀ ε' K' : ℝ, ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d),
    Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i)) (e24Footprint U δ (z j) (r j))) →
    iIndepSet (fun i => e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' (r i) (z i)) P

/-- Lemma 2.5 for E-24's coarse increments (uniform in scale, centre and
mollifier): by Markov on the proved uniform mean `e24_coarse_uniform_mean`,
the supremum on the scaled box `z + r·[-3,3]^d` exceeds a deterministic `M₂`
with probability at most `p`. -/
theorem e24_coarse_osc_small {d : ℕ} (K : NoiseKernel d) (γ : Scale) (p : ℝ) (hp : 0 < p) :
    ∃ M₂ : ℝ, 0 < M₂ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (W : WN d → Ω → ℝ), HigherDimLFPP.IsWhiteNoise P W →
      ∀ (r : Scale) (μ : ProbabilityMeasure (Rd d)) (z : Rd d) (G : Rd d → Ω → ℝ),
        E24IsCoarseIncrement P W K (e24SplitScale γ r) μ z G →
        P {ω | M₂ < ⨆ u : Osc.box (0 : Rd d) 3, |G (z + r.1 • (u : Rd d)) ω|} ≤
          ENNReal.ofReal p := by
  obtain ⟨C, hC, hmean⟩ := e24_coarse_uniform_mean K γ (R := 3) (by norm_num)
  refine ⟨C / p, div_pos hC hp, fun {Ω} _ P _ W hW r μ z G hG => ?_⟩
  obtain ⟨hint, hle⟩ := hmean P W hW r μ z G hG
  set S : Ω → ℝ := fun ω => ⨆ u : Osc.box (0 : Rd d) 3, |G (z + r.1 • (u : Rd d)) ω|
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  have hM : ENNReal.ofReal (C / p) ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hC hp)).ne'
  calc P {ω | C / p < S ω} ≤ P {ω | ENNReal.ofReal (C / p) ≤ ENNReal.ofReal (S ω)} :=
        measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (le_of_lt hω)
    _ ≤ (∫⁻ ω, ENNReal.ofReal (S ω) ∂P) / ENNReal.ofReal (C / p) :=
        meas_ge_le_lintegral_div hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal hM
          ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (∫ ω, S ω ∂P) / ENNReal.ofReal (C / p) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hS0)]
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal (C / p) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hle) _
    _ = ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_div_of_pos (div_pos hC hp)]
        congr 1
        field_simp

/-- A point of the working annulus `V(ofLp z, r)` is `z + r u` with `u` in the box
`[-3,3]^d`, so the anchored coarse field there is bounded by the box supremum. -/
theorem abs_le_boxSup {d : ℕ} (g : Rd d → ℝ) (hg : Continuous g) {z : Rd d} {r : ℝ}
    (hr : 0 < r) {x : Fin d → ℝ} (hx : x ∈ workingAnnulus (WithLp.ofLp z) r) :
    |g (coordEquiv d x)| ≤ ⨆ u : Osc.box (0 : Rd d) 3, |g (z + r • (u : Rd d))| := by
  set u : Rd d := r⁻¹ • (coordEquiv d x - z) with hu
  have hbox : u ∈ Osc.box (0 : Rd d) 3 := by
    intro i
    have hn : ‖x - WithLp.ofLp z‖ < 3 * r := hx.2
    have hi := (norm_le_pi_norm (x - WithLp.ofLp z) i).trans_lt hn
    have hx' : |x i - z i| < 3 * r := by simpa [Real.norm_eq_abs] using hi
    have heq : u i - (0 : Rd d) i = r⁻¹ * (x i - z i) := by
      simp only [hu, PiLp.zero_apply, sub_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rfl
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    linarith
  have hxe : coordEquiv d x = z + r • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hbdd : BddAbove (range fun u : Osc.box (0 : Rd d) 3 => |g (z + r • (u : Rd d))|) := by
    obtain ⟨B, hB⟩ := ((Osc.isCompact_box (0 : Rd d) 3).image
      (by fun_prop : Continuous fun u : Rd d => |g (z + r • u)|)).bddAbove
    exact ⟨B, by rintro _ ⟨v, rfl⟩; exact hB ⟨v, v.2, rfl⟩⟩
  rw [hxe]
  exact le_ciSup (f := fun u : Osc.box (0 : Rd d) 3 => |g (z + r • (u : Rd d))|) hbdd ⟨u, hbox⟩

/-- A point of `V(ofLp z, r)` is `z + r u` with `u` in the box `[-3,3]^d`. -/
theorem working_mem_box {d : ℕ} {z : Rd d} {r : ℝ} (hr : 0 < r) {x : Fin d → ℝ}
    (hx : x ∈ workingAnnulus (WithLp.ofLp z) r) :
    r⁻¹ • (coordEquiv d x - z) ∈ Osc.box (0 : Rd d) 3 ∧
      coordEquiv d x = z + r • (r⁻¹ • (coordEquiv d x - z)) := by
  refine ⟨fun i => ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]⟩
  have hn : ‖x - WithLp.ofLp z‖ < 3 * r := hx.2
  have hi := (norm_le_pi_norm (x - WithLp.ofLp z) i).trans_lt hn
  have hx' : |x i - z i| < 3 * r := by simpa [Real.norm_eq_abs] using hi
  have heq : (r⁻¹ • (coordEquiv d x - z)) i - (0 : Rd d) i = r⁻¹ * (x i - z i) := by
    simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rfl
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
  linarith

/-- The fixed annular region of the fine labels: it contains the working
annulus `V(0,1)` and the cutoff enlargement. -/
def e24WorkRegion (d : ℕ) : Set (Rd d) :=
  {u | 1 / 4 < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < 4}

theorem two_rpow_neg_nat (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ)) = (2⁻¹ : ℝ) ^ m := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

/-- SV-14.18's density input from Lemma 2.9 (coarse threshold first, E-24-c2)
and the SV-14.17 fine labels (`annularMixedDensity_of_coarse_first`). The
coarse fields are E-24's anchored coarse increments at scale `γ r`; the only
remaining input is the independence of fine labels on disjoint fine footprints
(`FineMixedFailureIndependenceInput`, SV-12.16). -/
theorem annularMixedDensity_of_coarse_first {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    (hDL : ∀ ω, (D ω).toExtMetric.IsLength) (hEL : ∀ ω, (E ω).toExtMetric.IsLength)
    (hvalD : ∀ ω, Continuous (D ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E ω).toExtMetric.val)
    {ξ : ℝ} (hξ : 0 < ξ) (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r)
    (hfull : FullMixedEventBound P D E (fun r => cE r / cD r))
    (G : Scale → Rd d → Rd d → Ω → ℝ) (μ0 : ProbabilityMeasure (Rd d))
    (hG : ∀ r z, E24IsCoarseIncrement P W K (e24SplitScale γ r) μ0 z (G r z))
    (hind : FineMixedFailureIndependenceInput P D E hvalD hvalE ξ G
      (fun r z ω => (hG r z).1 ω) cD cE (e24WorkRegion d) (1 / 64)) :
    AnnularMixedDensityInput P (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric)
      cD cE := by
  classical
  obtain ⟨L, κ, C, hL, hκ, hκa, hC, -, hdens⟩ :=
    e24_many_good_annuli_every_point_coarse_first P W hW K γ (R := 3) (a := 1 / 4) (b := 4)
      (δ := 1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (e24WorkRegion d) (fun u hu => hu)
  refine ⟨L, 1 / 4, hL, by norm_num, by norm_num, fun ε hε q hq => ?_⟩
  obtain ⟨M, p, hM, hp, hev⟩ := hdens q hq
  have hGc : ∀ r z ω, Continuous fun x => G r z x ω := fun r z ω => (hG r z).1 ω
  -- the fine coefficient, chosen after `M`
  set ε' : ℝ := ε * Real.exp (-(2 * (ξ * M))) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨M₂, hM₂, hosc2⟩ := e24_coarse_osc_small K γ (p / 2) (by positivity)
  set ε'' : ℝ := ε' * Real.exp (-(2 * (ξ * M₂))) with hε''
  obtain ⟨K0, hK0, hfullev⟩ := hfull ε'' (p / 2) (by positivity) (by positivity)
  set K' : ℝ := Real.exp (2 * (ξ * M₂)) * K0 with hK'
  set Kf : ℝ := Real.exp (2 * (ξ * M)) * K' with hKf
  refine ⟨Kf, 3, by positivity, by norm_num, ?_⟩
  -- weights continuity
  have hw : ∀ (g : Rd d → ℝ), Continuous g → ∀ (s : ℝ) (Mt : LSCMetric (Fin d → ℝ)),
      Continuous Mt.toExtMetric.val →
      Continuous ((fun x => Real.exp (s * g (coordEquiv d x))) ∘ Mt.toExtMetric.val) :=
    fun g hg s Mt hv => (Real.continuous_exp.comp (continuous_const.mul
      (hg.comp (continuous_coordEquiv d)))).comp hv
  -- fine failure probability ≤ p (deletion, SV-14.17)
  have hfail : ∀ (r : Scale) (z : Rd d),
      P (e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' r z) ≤ ENNReal.ofReal p := by
    intro r z
    obtain ⟨ev, hev', hevω⟩ := hfullev (WithLp.ofLp z) r.1 r.2
    have hsub : e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' r z ⊆
        evᶜ ∪ {ω | M₂ < ⨆ u : Osc.box (0 : Rd d) 3, |G r z (z + r.1 • (u : Rd d)) ω|} := by
      intro ω hω
      by_contra hno
      simp only [mem_union, mem_compl_iff, not_or, not_not, mem_setOf_eq, not_lt] at hno
      apply hω
      have hosc : ∀ x ∈ workingAnnulus (WithLp.ofLp z) r.1,
          |G r z (coordEquiv d x) ω - G r z (coordEquiv d (WithLp.ofLp z)) ω| ≤ M₂ := by
        intro x hx
        have h0 : G r z (coordEquiv d (WithLp.ofLp z)) ω = 0 := (hG r z).2.2.1 ω
        rw [h0, sub_zero]
        exact (abs_le_boxSup (fun y => G r z y ω) (hGc r z ω) r.2 hx).trans hno.2
      have hfine := mixedSuccess_fine_of_full (D ω).toExtMetric (E ω).toExtMetric (hEL ω)
        hξ.le (fun x => G r z (coordEquiv d x) ω)
        (hw _ (hGc r z ω) (-ξ) (D ω) (hvalD ω)) (hw _ (hGc r z ω) (-ξ) (E ω) (hvalE ω))
        r.2 (by positivity) (mul_nonneg hK0.le (div_pos (hcE _ r.2) (hcD _ r.2)).le) hosc
        (hevω ω hno.1)
      have e1 : Real.exp (2 * (ξ * M₂)) * ε'' = ε' := by
        rw [hε'', mul_comm ε', ← mul_assoc, ← Real.exp_add]; simp
      have e2 : Real.exp (2 * (ξ * M₂)) * (K0 * (cE r.1 / cD r.1)) = K' * (cE r.1 / cD r.1) := by
        rw [hK']; ring
      rw [e1, e2] at hfine
      exact hfine
    calc P (e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' r z)
        ≤ P evᶜ + P {ω | M₂ < ⨆ u : Osc.box (0 : Rd d) 3, |G r z (z + r.1 • (u : Rd d)) ω|} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) :=
          add_le_add hev' (hosc2 P W hW r μ0 z (G r z) (hG r z))
      _ = ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- the labels of the stage candidates
  let bad : ∀ s (_z : Rd d) (_i : Fin (s / L + 1)), Set Ω := fun s z i =>
    e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' (e24StageRadius L s i) z
  let full : ∀ s (_z : Rd d) (_i : Fin (s / L + 1)), Set Ω := fun s z i =>
    {ω | MixedSuccess (D ω).toExtMetric (E ω).toExtMetric ε
      (Kf * dyadicProfileRatio cD cE (s + L * i.val)) 3 (WithLp.ofLp z)
      ((2⁻¹ : ℝ) ^ (s + L * i.val))}
  -- transfer: restoration at the threshold `M` (SV-14.17)
  have htrans : ∀ s z i ω, ω ∉ bad s z i →
      (∀ u v : Osc.box (0 : Rd d) 3,
        |G (e24StageRadius L s i) z (z + (e24StageRadius L s i).1 • (u : Rd d)) ω -
          G (e24StageRadius L s i) z (z + (e24StageRadius L s i).1 • (v : Rd d)) ω| ≤ M) →
      ω ∈ full s z i := by
    intro s z i ω hω hbox
    set r := e24StageRadius L s i with hr
    have hosc : ∀ x ∈ workingAnnulus (WithLp.ofLp z) r.1,
        |G r z (coordEquiv d x) ω - G r z (coordEquiv d (WithLp.ofLp z)) ω| ≤ M := by
      intro x hx
      obtain ⟨hu, hxe⟩ := working_mem_box r.2 hx
      have h0box : (0 : Rd d) ∈ Osc.box (0 : Rd d) 3 := fun j => by simp
      have := hbox ⟨_, hu⟩ ⟨0, h0box⟩
      simp only [smul_zero, add_zero] at this
      rw [hxe]
      exact this
    have hres := mixedSuccess_full_of_fine (D ω).toExtMetric (E ω).toExtMetric (hDL ω) (hEL ω)
      hξ.le (fun x => G r z (coordEquiv d x) ω)
      (hw _ (hGc r z ω) (-ξ) (D ω) (hvalD ω)) (hw _ (hGc r z ω) (-ξ) (E ω) (hvalE ω))
      (hw _ (hGc r z ω) ξ (D ω) (hvalD ω)) (hw _ (hGc r z ω) ξ (E ω) (hvalE ω))
      r.2 hε'0.le (mul_nonneg (by positivity) (div_pos (hcE _ r.2) (hcD _ r.2)).le) hosc
      (not_not.mp hω)
    have hr1 : r.1 = (2⁻¹ : ℝ) ^ (s + L * i.val) := by rw [hr]; simp [e24StageRadius]
    have hratio : cE r.1 / cD r.1 = dyadicProfileRatio cD cE (s + L * i.val) := by
      rw [dyadicProfileRatio, two_rpow_neg_nat, hr1]
    have e1 : Real.exp (2 * (ξ * M)) * ε' = ε := by
      rw [hε', mul_comm ε, ← mul_assoc, ← Real.exp_add]; simp
    have e2 : Real.exp (2 * (ξ * M)) * (K' * (cE r.1 / cD r.1)) =
        Kf * dyadicProfileRatio cD cE (s + L * i.val) := by
      rw [hKf, ← hratio]; ring
    rw [e1, e2, hr1] at hres
    exact hres
  have hae := hev (fun _ _ _ => μ0) (fun s z i => G (e24StageRadius L s i) z) bad full
    (fun s z i => hG _ _)
    (fun s z hdisj => hind ε' K' (fun i => e24StageRadius L s i) (fun _ => z) hdisj)
    (fun s z i => ENNReal.toReal_le_of_le_ofReal hp.le (hfail _ _)) htrans
  filter_upwards [hae] with ω hω
  intro R
  filter_upwards [hω R] with s hs
  intro x hx
  have hxbox : coordEquiv d x ∈ Osc.box (0 : Rd d) R := by
    intro j
    have := (norm_le_pi_norm x j).trans hx
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.zero_apply, sub_zero]
    exact this
  obtain ⟨z, -, hclose, -, hcount⟩ := hs (coordEquiv d x) hxbox
  refine ⟨WithLp.ofLp z, fun i => ?_, ?_⟩
  · have h := (hclose i).2
    have hr1 : (e24StageRadius L s i).1 = (2⁻¹ : ℝ) ^ (s + L * i.val) := by
      simp [e24StageRadius]
    rw [hr1] at h
    have heq : WithLp.ofLp (coordEquiv d x - z) = x - WithLp.ofLp z := rfl
    rw [heq] at h
    linarith
  · convert hcount using 3
    rfl

/-- SV-14.18 with its density input discharged through Lemma 2.9 (coarse first)
and SV-14.17: the profile-density comparison for the canonical/strong pair,
conditional on SV-14.14's event bound, the a.s. geometry, and the
independence of fine labels on disjoint footprints. -/
theorem comparison_of_profile_small_bridged {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    (hDL : ∀ ω, (D ω).toExtMetric.IsLength) (hEL : ∀ ω, (E ω).toExtMetric.IsLength)
    (hvalD : ∀ ω, Continuous (D ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E ω).toExtMetric.val)
    {ξ : ℝ} (hξ : 0 < ξ) (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r)
    {αD αE : ℝ} (hαD : 0 < αD) (hαE : 0 < αE)
    (hgeom : ∀ᵐ ω ∂P, LowerSemicontinuous (E ω).toExtMetric.dist ∧
      FiniteGeodesics (D ω).toExtMetric ∧ FiniteGeodesics (E ω).toExtMetric ∧
      GermInverseHolder (D ω).toExtMetric αD ∧ GermInverseHolder (E ω).toExtMetric αE)
    (hfull : FullMixedEventBound P D E (fun r => cE r / cD r))
    (G : Scale → Rd d → Rd d → Ω → ℝ) (μ0 : ProbabilityMeasure (Rd d))
    (hG : ∀ r z, E24IsCoarseIncrement P W K (e24SplitScale γ r) μ0 z (G r z))
    (hind : FineMixedFailureIndependenceInput P D E hvalD hvalE ξ G
      (fun r z ω => (hG r z).1 ω) cD cE (e24WorkRegion d) (1 / 64)) :
    ProfileDenseComparisonInput P (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric)
      cD cE :=
  comparison_of_profile_small_on_dense_blocks hd P _ _ cD cE hαD hαE hgeom
    (annularMixedDensity_of_coarse_first P W hW K γ D E hDL hEL hvalD hvalE hξ cD cE hcD hcE
      hfull G μ0 hG hind)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.e24_coarse_osc_small
#print axioms PositiveQMetric.S14.abs_le_boxSup
#print axioms PositiveQMetric.S14.working_mem_box
#print axioms PositiveQMetric.S14.annularMixedDensity_of_coarse_first
#print axioms PositiveQMetric.S14.comparison_of_profile_small_bridged
