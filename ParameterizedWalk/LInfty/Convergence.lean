import ParameterizedWalk.LInfty.TilingBounds
import ParameterizedWalk.Frozen.Theorem113Statement
import ParameterizedWalk.Frozen.Theorem114Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `L^∞` convergence along a tiling sequence: Paper Theorems 1.13 and 1.14

The deduction map of blueprint W3 (request Q7(5)): Thm 1.13(1) = Prop 5.2 (finite), 1.13(2) = Thm 5.5 (with `b ∈ L^∞`, ruling
W23), 1.13(3) = Thm 5.4 (finite); Thm 1.14(1) = Prop 5.2 (`f ≡ 0`), 1.14(2) = Thm 5.4 (`ν ≡ 0`).

* `linftyConclusion_of_shape` (Thm 5.4), `linftyConclusion_of_volume` (Thm 5.5), `linftyConclusion_two_dim` (Prop 5.2):
  the conclusion `LInftyConclusion` along the sequence;
* `linftyConvergence_infiniteTilings_proof : Theorem114Statement`;
* `linftyConvergence_finiteTilings_of_regularity`: `Theorem113Statement` from the interior regularity
  `BoundedDensityRegularity` (blueprint Cor 9.7.A with bounded densities), used by Thm 5.5 only; proved in `Regularity.lean`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {U D : Set (Euc d)} {G : ℕ → OrthogonalTiling d} {uC : Euc d → ℝ}
  {μ ν₁ ν₂ : Measure (Euc d)}

lemma tendsto_mesh_toReal (hG : IsTilingSequenceFor G D) :
    Tendsto (fun n => (G n).mesh.toReal) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => (G n).mesh) atTop (𝓝 0) := hG.mesh
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  rwa [ENNReal.toReal_zero] at h

lemma eventually_mesh_ne_top (hG : IsTilingSequenceFor G D) : ∀ᶠ n in atTop, (G n).mesh ≠ ⊤ :=
  (Tendsto.eventually (show Tendsto (fun n => (G n).mesh) atTop (𝓝 0) from hG.mesh)
    (gt_mem_nhds ENNReal.zero_lt_top)).mono fun _ h => h.ne

/-- The hypotheses of §4 along the sequence, with constants that do not depend on `n` (blueprint W3, Thm 5.5, "for `n` large"). -/
theorem exists_seqHypotheses (hS : StandingDomains d U D) (hG : IsTilingSequenceFor G D) {α : ℝ≥0}
    (hu : IsC1HolderOn uC D α) (hw : IsWeakSolution D μ ν₁ ν₂ uC) {δ₀ δ₁ δ₂ C₀ C₁ C₂ : ℝ}
    (hμ : DecayCondition D μ δ₀ C₀) (hν₁ : DecayCondition D ν₁ δ₁ C₁) (hν₂ : DecayCondition D ν₂ δ₂ C₂) :
    ∃ (V : Set (Euc d)) (s Mu Mg Md : ℝ), 0 < s ∧ ∀ᶠ n in atTop, (G n).mesh ≠ ⊤ ∧
      EnergyHypotheses (G n) U V D (G n).mesh.toReal uC Mu Mg Md α μ ν₁ ν₂ ∧
      Metric.cthickening ((G n).mesh.toReal + s / 4) U ⊆ V := by
  obtain ⟨V, s, Mu, Mg, Md, hs, hT⟩ := exists_energyHypotheses hS.bounded hS.isOpen_D hS.closure_subset hu hw
    hμ hν₁ hν₂
  refine ⟨V, s, Mu, Mg, Md, hs, ?_⟩
  have hs8 : (0 : ℝ) < 3 * s / 8 := by positivity
  filter_upwards [eventually_mesh_ne_top hG, (tendsto_mesh_toReal hG).eventually (gt_mem_nhds hs8)] with n hm hε
  have hsetup := hG.energySetup hS.two_le hS.isOpen_D hS.bounded_D n
  have hdist : ∀ v ∈ closedCellsMeeting (G n) U, ∀ x ∈ ((G n).cell v).carrier, ∀ y ∈ ((G n).cell v).carrier,
      dist x y ≤ (G n).mesh.toReal := fun v _ x hx y hy => (G n).toTilingData.dist_le_mesh hx hy hm
  refine ⟨hm, hT (G n) _ hsetup hdist (by linarith), ?_⟩
  have H' := hT (G n) (3 * s / 8) hsetup (fun v hv x hx y hy => (hdist v hv x hx y hy).trans hε.le) (by linarith)
  refine (Metric.cthickening_mono ?_ U).trans H'.mesh.cthickening_subset
  linarith

/-- The conclusion of Theorems 1.13, 1.14, for discrete solutions. -/
def LInftyConclusion (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D) (U : Set (Euc d))
    (uC : Euc d → ℝ) (μ ν₁ ν₂ : Measure (Euc d)) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ u : (G n).V → ℝ,
    IsDiscreteSolution (G n) (hG.locallyFinite n) (cellKilling (G n) μ) (cellsMeeting (G n) U)
      (cellSource (G n) ν₁ ν₂) u →
    (∀ v ∈ (G n).vertexBoundary (cellsMeeting (G n) U), u v = uC ((G n).pos v)) →
    ∀ v ∈ closedCellsMeeting (G n) U, |u v - uC ((G n).pos v)| ≤ η

/-- Lemma 4.D(f) along the sequence: the discrete problem can be solved on subsets of `V_n[U]`. -/
def SolvableAlong (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D) (U : Set (Euc d))
    (uC : Euc d → ℝ) (μ ν₁ ν₂ : Measure (Euc d)) : Prop :=
  ∀ (n : ℕ) (V : Set (Euc d)) (ε Mu Mg Md α : ℝ),
    EnergyHypotheses (G n) U V D ε uC Mu Mg Md α μ ν₁ ν₂ →
    ∀ S ⊆ cellsMeeting (G n) U, ∃ u', IsDiscreteSolution (G n) (hG.locallyFinite n) (cellKilling (G n) μ) S
      (cellSource (G n) ν₁ ν₂) u' ∧ ∀ v ∉ S, u' v = uC ((G n).pos v)

lemma pos_mesh_toReal {T : OrthogonalTiling d} (hd : 1 ≤ d) (hm : T.mesh ≠ ⊤) (v : T.V) : 0 < T.mesh.toReal :=
  ENNReal.toReal_pos (mesh_pos T hd v).ne' hm

/-- `K x^α log(1/x) ≤ η` for small `x > 0`. -/
lemma exists_mul_rpow_mul_log_le (K : ℝ) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ x, 0 < x → x < δ₀ → K * x ^ α * Real.log x⁻¹ ≤ η := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero hα).const_mul (-K)).eventually (gt_mem_nhds
    (by simpa using hη : (-K) * 0 < η))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  refine ⟨u, hu, fun x hx hxu => ?_⟩
  have h1 : -K * (Real.log x * x ^ α) < η := hsub ⟨hx, hxu⟩
  rw [Real.log_inv]
  nlinarith

/-- `Γ (c ε_n)^{2α} ≤ d / 4` eventually. -/
lemma eventually_gamma_mul_rpow_le (hG : IsTilingSequenceFor G D) (Γ c : ℝ) {α : ℝ} (hα : 0 < α) {B : ℝ}
    (hB : 0 < B) : ∀ᶠ n in atTop, Γ * (c * (G n).mesh.toReal) ^ (2 * α) < B := by
  have h1 : Tendsto (fun n => c * (G n).mesh.toReal) atTop (𝓝 (c * 0)) :=
    (tendsto_mesh_toReal hG).const_mul c
  have h2 := h1.rpow_const (p := 2 * α) (Or.inr (by positivity))
  rw [mul_zero, Real.zero_rpow (by positivity)] at h2
  have h3 := h2.const_mul Γ
  rw [mul_zero] at h3
  exact h3.eventually (gt_mem_nhds hB)

/-- **Paper Thm 5.4 along the sequence** (the shape condition, Theorems 1.13(3), 1.14(2)). -/
theorem linftyConclusion_of_shape (hS : StandingDomains d U D) (hG : IsTilingSequenceFor G D) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hu : IsC1HolderOn uC D α) (hw : IsWeakSolution D μ ν₁ ν₂ uC)
    {δ₀ δ₁ δ₂ C₀ C₁ C₂ : ℝ} (hμ : DecayCondition D μ δ₀ C₀) (hν₁ : DecayCondition D ν₁ δ₁ C₁)
    (hν₂ : DecayCondition D ν₂ δ₂ C₂) (hshape : ShapeCondition G)
    (hsolv : SolvableAlong G hG U uC μ ν₁ ν₂) : LInftyConclusion G hG U uC μ ν₁ ν₂ := by
  obtain ⟨V, s, Mu, Mg, Md, hs, hseq⟩ := exists_seqHypotheses hS hG hu hw hμ hν₁ hν₂
  obtain ⟨J, β, hJ, hβ, hsh⟩ := hshape
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hd4 : (0 : ℝ) < d / 4 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    positivity
  intro η hη
  obtain ⟨r, hr, hK⟩ := exists_mul_rpow_mul_log_le
    (shapeConstant (domainDiam D) (gammaConst d Mg Md) J (domainArea D μ) β α) hα0 hη
  have hlim := tendsto_mesh_toReal hG
  filter_upwards [hseq, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    hlim.eventually (gt_mem_nhds hr), eventually_gamma_mul_rpow_le hG (gammaConst d Mg Md) 3 hα0 hd4]
    with n hn h1 h2 h3 u hu' hbd v hv
  obtain ⟨hm, H, -⟩ := hn
  have hε := pos_mesh_toReal hd1 hm v
  exact (H.abs_sub_le_of_shape (hG.locallyFinite n) hα0 hα1 hε h1.le h3.le hJ.le hβ (fun x _ => hsh n x)
    (hsolv n V _ Mu Mg Md _ H) hu' hbd hv).trans (hK _ hε h2)

/-- **Paper Thm 5.5 along the sequence** (the volume condition, Theorem 1.13(2)). The regularity step of Thm 5.5
(`u_C ∈ C^{1,α}_loc`, for the `α` of the volume condition) is the hypothesis `hreg`. -/
theorem linftyConclusion_of_volume (hS : StandingDomains d U D) (hG : IsTilingSequenceFor G D)
    (hV : VolumeCondition G) (hreg : ∀ a : ℝ, 0 < a → a < 1 → IsC1HolderOn uC D a.toNNReal)
    (hw : IsWeakSolution D μ ν₁ ν₂ uC) {δ₀ δ₁ δ₂ C₀ C₁ C₂ : ℝ} (hμ : DecayCondition D μ δ₀ C₀)
    (hν₁ : DecayCondition D ν₁ δ₁ C₁) (hν₂ : DecayCondition D ν₂ δ₂ C₂)
    (hsolv : SolvableAlong G hG U uC μ ν₁ ν₂) : LInftyConclusion G hG U uC μ ν₁ ν₂ := by
  obtain ⟨a, ha0, ha1, q, hq, hvol⟩ := hV
  obtain ⟨V, s, Mu, Mg, Md, hs, hseq⟩ := exists_seqHypotheses hS hG (hreg a ha0 ha1) hw hμ hν₁ hν₂
  have hcoe : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal a ha0.le
  rw [hcoe] at hseq
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hd4 : (0 : ℝ) < d / 4 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    positivity
  set C₁' := (2 * domainDiam D * √(gammaConst d Mg Md) + 1 + 2) * (|Real.logb 2 (domainArea D μ)| + 4) with hC₁'
  have hDh := one_le_domainDiam D
  have hC₁'0 : 0 ≤ C₁' := by
    have : 0 ≤ domainDiam D := by linarith
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro η hη
  have hlim := tendsto_mesh_toReal hG
  have hpow : Tendsto (fun n => (G n).mesh.toReal ^ a) atTop (𝓝 0) := by
    have := hlim.rpow_const (p := a) (Or.inr ha0.le)
    rwa [Real.zero_rpow ha0.ne'] at this
  have habs : Tendsto (fun n => (G n).mesh.toReal ^ a * |q n|) atTop (𝓝 0) := by
    have h1 := hq.abs
    rw [abs_zero] at h1
    refine h1.congr fun n => ?_
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  have hB : Tendsto (fun n => C₁' * (((G n).mesh.toReal ^ a * |q n| + (G n).mesh.toReal ^ a * Real.log 2) /
      Real.log 2)) atTop (𝓝 (C₁' * ((0 + 0 * Real.log 2) / Real.log 2))) :=
    ((habs.add (hpow.mul_const _)).div_const _).const_mul _
  simp only [zero_mul, add_zero, zero_div, mul_zero] at hB
  filter_upwards [hseq, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hvol,
    eventually_gamma_mul_rpow_le hG (gammaConst d Mg Md) 1 ha0 hd4, hB.eventually (gt_mem_nhds hη)]
    with n hn h1 hn3 h3 h5 u hu' hbd v hv
  obtain ⟨hm, H, -⟩ := hn
  have hε := pos_mesh_toReal hd1 hm v
  rw [one_mul] at h3
  -- the threshold `y`
  set y := min (Real.exp (-q n)) (1 / 2) with hy
  have hy0 : 0 < y := lt_min (Real.exp_pos _) (by norm_num)
  have hy2 : y ≤ 1 / 2 := min_le_right _ _
  have hyvol : ∀ x ∈ cellsMeeting (G n) U, ENNReal.ofReal y ≤ volume ((G n).cell x).carrier := fun x _ =>
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hn3 x)
  have hlogb : Real.logb 2 y⁻¹ ≤ (|q n| + Real.log 2) / Real.log 2 := by
    rw [Real.logb]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    rw [Real.log_inv, neg_le_iff_add_nonneg]
    rcases le_total (Real.exp (-q n)) (1 / 2) with h | h
    · rw [hy, min_eq_left h, Real.log_exp]
      have := neg_abs_le (q n)
      have := le_abs_self (q n)
      linarith
    · rw [hy, min_eq_right h, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
      have := abs_nonneg (q n)
      linarith
  have hmain := H.abs_sub_le_of_volume (hG.locallyFinite n) ha0 ha1.le hε h1.le h3.le hy0 hy2 hyvol
    (hsolv n V _ Mu Mg Md _ H) hu' hbd hv
  refine hmain.trans (le_trans ?_ h5.le)
  rw [← hC₁']
  refine mul_le_mul_of_nonneg_left ?_ hC₁'0
  have hpow0 : 0 ≤ (G n).mesh.toReal ^ a := Real.rpow_nonneg hε.le _
  calc (G n).mesh.toReal ^ a * Real.logb 2 y⁻¹
      ≤ (G n).mesh.toReal ^ a * ((|q n| + Real.log 2) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlogb hpow0
    _ = _ := by ring

/-! ### Bounded densities -/

/-- (5.3): `μ(P_v) ≤ M_b Vol(P_v)`. -/
lemma HasBoundedDensity.exists_cellKilling_le (hμ : HasBoundedDensity D μ) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ (T : OrthogonalTiling d) (v : T.V),
      (cellKilling T μ v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal := by
  obtain ⟨b, -, hb0, ⟨M, hM⟩, rfl⟩ := hμ
  refine ⟨max M 0, le_max_right _ _, fun T v => ?_⟩
  have hP := (T.cell v).compact
  have hPm := hP.measurableSet
  have hvol : volume (T.cell v).carrier ≠ ⊤ := hP.measure_lt_top.ne
  have h1 : ((volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)) (T.cell v).carrier ≤
      ENNReal.ofReal (max M 0) * volume (T.cell v).carrier := by
    rw [withDensity_apply _ hPm]
    calc ∫⁻ x in (T.cell v).carrier, ENNReal.ofReal (b x) ∂volume.restrict D
        ≤ ∫⁻ _ in (T.cell v).carrier, ENNReal.ofReal (max M 0) ∂volume.restrict D :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((hM x).trans (le_max_left _ _))
      _ = ENNReal.ofReal (max M 0) * ((volume.restrict D).restrict (T.cell v).carrier) univ := by
          rw [lintegral_const]
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          rw [Measure.restrict_apply_univ, Measure.restrict_apply hPm]
          exact measure_mono inter_subset_left
  have h2 : (cellKilling T ((volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)) v : ℝ) =
      (((volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)) (T.cell v).carrier).toReal := rfl
  rw [h2]
  calc _ ≤ (ENNReal.ofReal (max M 0) * volume (T.cell v).carrier).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol) h1
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _)]

/-- (5.3): `|ν(P_v)| ≤ M_f Vol(P_v)`. -/
lemma HasBoundedSignedDensity.exists_abs_cellSource_le (hν : HasBoundedSignedDensity D ν₁ ν₂) :
    ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ (T : OrthogonalTiling d) (v : T.V),
      |cellSource T ν₁ ν₂ v| ≤ Mf * (volume (T.cell v).carrier).toReal := by
  obtain ⟨f, -, ⟨M, hM⟩, hint⟩ := hν
  refine ⟨max M 0, le_max_right _ _, fun T v => ?_⟩
  have hP := (T.cell v).compact
  have hvol : volume (T.cell v).carrier ≠ ⊤ := hP.measure_lt_top.ne
  have h1 := hint _ hP.measurableSet hP.isBounded
  have h2 : cellSource T ν₁ ν₂ v = ∫ x in (T.cell v).carrier ∩ D, f x := h1
  rw [h2, ← Real.norm_eq_abs]
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := (T.cell v).carrier ∩ D) (f := f)
    (C := max M 0) ((measure_mono inter_subset_left).trans_lt hP.measure_lt_top)
    (fun x _ => by rw [Real.norm_eq_abs]; exact (hM x).trans (le_max_left _ _))
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  exact ENNReal.toReal_mono hvol (measure_mono inter_subset_left)

/-- **Paper Prop 5.2 along the sequence** (`d = 2`, Theorems 1.13(1), 1.14(1)). -/
theorem linftyConclusion_two_dim {U D : Set (Euc 2)} {G : ℕ → OrthogonalTiling 2} {uC : Euc 2 → ℝ}
    {μ ν₁ ν₂ : Measure (Euc 2)} (hS : StandingDomains 2 U D) (hG : IsTilingSequenceFor G D) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hu : IsC1HolderOn uC D α) (hw : IsWeakSolution D μ ν₁ ν₂ uC)
    {δ₀ δ₁ δ₂ C₀ C₁ C₂ : ℝ} (hμ : DecayCondition D μ δ₀ C₀) (hν₁ : DecayCondition D ν₁ δ₁ C₁)
    (hν₂ : DecayCondition D ν₂ δ₂ C₂) (hμd : HasBoundedDensity D μ) (hνd : HasBoundedSignedDensity D ν₁ ν₂) :
    LInftyConclusion G hG U uC μ ν₁ ν₂ := by
  obtain ⟨V, s, Mu, Mg, Md, hs, hseq⟩ := exists_seqHypotheses hS hG hu hw hμ hν₁ hν₂
  obtain ⟨Mb, hMb, hb⟩ := hμd.exists_cellKilling_le
  obtain ⟨Mf, hMf, hf⟩ := hνd.exists_abs_cellSource_le
  intro η hη
  have hlim := tendsto_mesh_toReal hG
  have hP0 : 0 < 2 * (α : ℝ) / 3 := by positivity
  have hpow : Tendsto (fun n => (G n).mesh.toReal ^ (2 * (α : ℝ) / 3)) atTop (𝓝 0) := by
    have := hlim.rpow_const (p := 2 * (α : ℝ) / 3) (Or.inr hP0.le)
    rwa [Real.zero_rpow hP0.ne'] at this
  have hB := (hpow.const_mul (twoDimConstant (domainDiam D) (gammaConst 2 Mg Md) (domainArea D μ)
    (max Mg (2 * Mu / (s / 4))) (Mf + Mb * Mu))).eventually (gt_mem_nhds (by simpa using hη))
  filter_upwards [hseq, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hB]
    with n hn h1 h2 u hu' hbd v hv
  obtain ⟨hm, H, hth⟩ := hn
  have hε := pos_mesh_toReal (by norm_num) hm v
  exact (H.abs_sub_le_two_dim (hG.locallyFinite n) hα0 hα1 hε h1.le hMf hMb (by positivity) hth
    (fun x _ => hf _ x) (fun x _ => hb _ x) hu' hbd hv).trans h2.le

/-! ### Theorems 1.13 and 1.14 -/

/-- The interior regularity used in Thm 5.5 (blueprint W3, Thm 5.5, "Regularity"; blueprint W5 Cor 9.7.A with bounded densities):
a `C¹` weak solution of `-Δu + uμ = ν`, with `μ, ν` of bounded density, is `C^{1,a}_loc` for every `a < 1`. -/
def BoundedDensityRegularity : Prop :=
  ∀ (d : ℕ) (D : Set (Euc d)), 2 ≤ d → IsOpen D → Bornology.IsBounded D →
  ∀ (μ ν₁ ν₂ : Measure (Euc d)) (uC : Euc d → ℝ), HasBoundedDensity D μ → HasBoundedSignedDensity D ν₁ ν₂ →
    ContDiffOn ℝ 1 uC D → (∃ δ C, DecayCondition D ν₁ δ C) → (∃ δ C, DecayCondition D ν₂ δ C) →
    IsWeakSolution D μ ν₁ ν₂ uC → ∀ a : ℝ, 0 < a → a < 1 → IsC1HolderOn uC D a.toNNReal

/-- **Paper Theorem 1.13** (`L^∞` convergence for finite tilings), from the interior regularity `BoundedDensityRegularity`, which only
case (2) (the volume condition, Thm 5.5) uses. Cases (1) and (3) are Prop 5.2 and Thm 5.4. -/
theorem linftyConvergence_finiteTilings_of_regularity (hreg : BoundedDensityRegularity) :
    Theorem113Statement := by
  intro d U D hS G hG hfinite μ ν₁ ν₂ δ C hδ _ _ _ hμ hν₁ hν₂ uC hu hw hcases
  have hδ1 : δ < 1 := hμ.2.1
  set α := (1 - δ).toNNReal with hαdef
  have hα : (α : ℝ) = 1 - δ := Real.coe_toNNReal _ (by linarith)
  have hα0 : 0 < (α : ℝ) := by rw [hα]; linarith
  have hα1 : (α : ℝ) ≤ 1 := by rw [hα]; linarith
  have hfinA : ∀ n, (cellsMeeting (G n) U).Finite := fun n => by
    have := hfinite n
    exact Set.toFinite _
  have hsolv : SolvableAlong G hG U uC μ ν₁ ν₂ := fun n V ε Mu Mg Md a H =>
    H.solvable_of_finite (hG.locallyFinite n) (hfinA n)
  have hconcl : LInftyConclusion G hG U uC μ ν₁ ν₂ := by
    rcases hcases with ⟨rfl, hμd, hνd⟩ | ⟨hV, hμd, hνd⟩ | hshape
    · exact linftyConclusion_two_dim hS hG hα0 hα1 hu hw hμ hν₁ hν₂ hμd hνd
    · exact linftyConclusion_of_volume hS hG hV
        (hreg d D hS.two_le hS.isOpen_D hS.bounded_D μ ν₁ ν₂ uC hμd hνd hu.1 ⟨_, _, hν₁⟩ ⟨_, _, hν₂⟩ hw) hw hμ hν₁ hν₂
        hsolv
    · exact linftyConclusion_of_shape hS hG hα0 hα1 hu hw hμ hν₁ hν₂ hshape hsolv
  refine ⟨?_, fun η hη => (hconcl η hη).mono fun n hn u hu' =>
    hn u (isDiscreteSolution_of_finite (hfinA n) hu'.1) hu'.2⟩
  obtain ⟨V, s, Mu, Mg, Md, hs, hseq⟩ := exists_seqHypotheses hS hG hu hw hμ hν₁ hν₂
  filter_upwards [hseq] with n hn
  obtain ⟨-, H, -⟩ := hn
  obtain ⟨u, hu', hbd⟩ := exists_isDiscreteSolution_of_finite (hfin := hG.locallyFinite n)
    (b := cellKilling (G n) μ) (H.mesh.cellsAccessible H.setup H.subset) (hfinA n) (cellSource (G n) ν₁ ν₂)
    (fun v => uC ((G n).pos v))
  exact ⟨u, fun v hv => hu'.neg_laplacian_add_eq hv, hbd⟩

/-- **Paper Theorem 1.14** (`L^∞` convergence for infinite tilings, `ν = 0`): case (1) is Prop 5.2 with `f ≡ 0`, case (2) is
Thm 5.4 with `ν ≡ 0`. -/
theorem linftyConvergence_infiniteTilings_proof : Theorem114Statement := by
  intro d U D hS G hG μ δ C hδ _ hμ uC hu hw hcases
  have hδ1 : δ < 1 := hμ.2.1
  set α := (1 - δ).toNNReal with hαdef
  have hα : (α : ℝ) = 1 - δ := Real.coe_toNNReal _ (by linarith)
  have hα0 : 0 < (α : ℝ) := by rw [hα]; linarith
  have hα1 : (α : ℝ) ≤ 1 := by rw [hα]; linarith
  have h0 : DecayCondition D (0 : Measure (Euc d)) δ C := hμ.zero_measure
  have hsolv : SolvableAlong G hG U uC μ 0 0 := fun n V ε Mu Mg Md a H =>
    EnergyHypotheses.solvable_zero (hG.locallyFinite n) H
  have hconcl : LInftyConclusion G hG U uC μ 0 0 := by
    rcases hcases with ⟨rfl, hμd⟩ | hshape
    · refine linftyConclusion_two_dim hS hG hα0 hα1 hu hw hμ h0 h0 hμd ?_
      exact ⟨fun _ => 0, measurable_const, ⟨0, by simp⟩, by simp⟩
    · exact linftyConclusion_of_shape hS hG hα0 hα1 hu hw hμ h0 h0 hshape hsolv
  obtain ⟨V, s, Mu, Mg, Md, hs, hseq⟩ := exists_seqHypotheses hS hG hu hw hμ h0 h0
  have hμfin : ∀ {n ε}, EnergyHypotheses (G n) U V D ε uC Mu Mg Md α μ 0 0 →
      ∀ v ∈ cellsMeeting (G n) U, μ ((G n).cell v).carrier ≠ ⊤ := fun H v hv =>
    (measure_lt_top_of_subset hμ hS.bounded_D (H.cell_subset_D Subset.rfl hv)).ne
  refine ⟨?_, fun η hη => ?_⟩
  · filter_upwards [hseq] with n hn
    obtain ⟨-, H, -⟩ := hn
    obtain ⟨u, hu'⟩ := exists_isCellMinimizer (hfin := hG.locallyFinite n) (b := cellKilling (G n) μ)
      (φ := fun v => uC ((G n).pos v)) (H.mesh.cellsAccessible H.setup H.subset)
      ⟨_, fun _ _ => rfl, H.cellEnergy_lt_top (hG.locallyFinite n) Subset.rfl⟩
    exact ⟨u, (isDiscreteEnergyMinimizer_iff_isCellMinimizer (hG.locallyFinite n) (hμfin H)).2 hu'⟩
  · filter_upwards [hseq, hconcl η hη] with n hn hc u hu' v hv
    obtain ⟨-, H, -⟩ := hn
    have hmin := (isDiscreteEnergyMinimizer_iff_isCellMinimizer (hG.locallyFinite n) (hμfin H)).1 hu'
    have hacc := H.mesh.cellsAccessible H.setup H.subset
    have hsol := hmin.isDiscreteSolution hacc
      ⟨Mu, fun x hx => H.abs_uC_le (Or.inr hx)⟩
    have hzero : cellSource (G n) (0 : Measure (Euc d)) 0 = 0 := by
      funext x
      simp [cellSource, cellMass]
    rw [← hzero] at hsol
    exact hc u hsol hmin.boundary v hv

end ParameterizedWalk
