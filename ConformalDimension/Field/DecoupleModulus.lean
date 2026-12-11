import ConformalDimension.Field.DecoupleSplit
import HigherDimLQGContinuity.ConvTransfer.Moments

/-!
# The coarse modulus (blueprint B Lemma B5.2, packet PB6)

For a residual band field `H = H^⊥_S` with `S ⊆ [b, ∞)` (`bandField P W S`, which vanishes at `0`), with constants
depending only on `d`:

* `bandField_tail`: `P(∃ x ∈ B̄(0, ρ b), κ ρ + s < |H(x)|) ≤ 2 exp(−s² / (2 ρ² L))` (chaining and Borell–TIS,
  HigherDimLQGMetric's `wns_block_tail`, with `H(0) = 0`);
* `lintegral_exp_supAbs_bandField_le`: `E exp(l sup_{B̄(0, ρ b)} |H|) ≤ 3 exp(κ (lρ) + 16 L (lρ)²)` for `l, ρ > 0`
  (HigherDimLQGContinuity's `convEnv_lintegral_exp_of_gaussian_tail`).

**[CHANGED]** The blueprint's random constants `L_j` (a sup over dyadic radii) are not needed: B5.3 is proved with
the per-radius sub-Gaussian bound above and Jensen's inequality over finitely many bands (`DecoupleMoments`).

Utilities: `supAbs K f = sup_{x ∈ K} |f x|` for `f : C(ℝ^d, ℝ)` (`0` for `K = ∅`), its measurability on
`C(ℝ^d, ℝ)` for compact `K` (`measurable_supAbs`, via a dense sequence), monotonicity and subadditivity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Suprema over compact sets -/

/-- `sup_{x ∈ K} |f x|` (real supremum over the subtype; `0` if `K = ∅`). -/
def supAbs (K : Set (Rd d)) (f : C(Rd d, ℝ)) : ℝ := ⨆ x : K, |f x|

theorem supAbs_nonneg (K : Set (Rd d)) (f : C(Rd d, ℝ)) : 0 ≤ supAbs K f :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem bddAbove_abs_of_isCompact {K : Set (Rd d)} (hK : IsCompact K) (f : C(Rd d, ℝ)) :
    BddAbove (range fun x : K => |f x|) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact (isCompact_range (continuous_abs.comp (f.continuous.comp continuous_subtype_val))).bddAbove

theorem abs_le_supAbs {K : Set (Rd d)} (hK : IsCompact K) (f : C(Rd d, ℝ)) {x : Rd d} (hx : x ∈ K) :
    |f x| ≤ supAbs K f :=
  le_ciSup (f := fun x : K => |f x|) (bddAbove_abs_of_isCompact hK f) ⟨x, hx⟩

theorem supAbs_le {K : Set (Rd d)} (f : C(Rd d, ℝ)) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ K, |f x| ≤ c) :
    supAbs K f ≤ c := by
  rcases K.eq_empty_or_nonempty with hK | hK
  · have : IsEmpty K := by rw [hK]; exact Set.isEmpty_coe_sort.2 rfl
    rw [supAbs, Real.iSup_of_isEmpty]; exact hc
  · have : Nonempty K := hK.to_subtype
    exact ciSup_le fun x => h x x.2

theorem supAbs_mono {K K' : Set (Rd d)} (hK' : IsCompact K') (hKK' : K ⊆ K') (f : C(Rd d, ℝ)) :
    supAbs K f ≤ supAbs K' f :=
  supAbs_le f (supAbs_nonneg K' f) fun _ hx => abs_le_supAbs hK' f (hKK' hx)

theorem supAbs_add_le {K : Set (Rd d)} (hK : IsCompact K) (f g : C(Rd d, ℝ)) :
    supAbs K (f + g) ≤ supAbs K f + supAbs K g :=
  supAbs_le _ (add_nonneg (supAbs_nonneg K f) (supAbs_nonneg K g)) fun x hx =>
    (abs_add_le (f x) (g x)).trans (add_le_add (abs_le_supAbs hK f hx) (abs_le_supAbs hK g hx))

theorem supAbs_sum_le {ι : Type*} (s : Finset ι) {K : Set (Rd d)} (hK : IsCompact K) (f : ι → C(Rd d, ℝ)) :
    supAbs K (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supAbs K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact supAbs_le _ le_rfl fun x _ => by simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supAbs_add_le hK _ _).trans (add_le_add le_rfl ih)

/-- For a nonempty compact `K`, `sup_K |f| = sup_n |f(u_n)|` along a dense sequence `u` of `K`. -/
theorem supAbs_eq_iSup_denseSeq {K : Set (Rd d)} (hK : IsCompact K) [Nonempty K] (f : C(Rd d, ℝ)) :
    supAbs K f = ⨆ n, |f (TopologicalSpace.denseSeq K n)| :=
  LQGMetric.SupTail.iSup_eq_iSup_denseSeq (f := fun x : K => |f x|)
    (continuous_abs.comp (f.continuous.comp continuous_subtype_val))
    (TopologicalSpace.denseRange_denseSeq K) (bddAbove_abs_of_isCompact hK f)

/-- `f ↦ sup_K |f|` is measurable on `C(ℝ^d, ℝ)` for compact `K`. -/
theorem measurable_supAbs {K : Set (Rd d)} (hK : IsCompact K) :
    Measurable (supAbs K : C(Rd d, ℝ) → ℝ) := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · have : IsEmpty K := by rw [hK0]; exact Set.isEmpty_coe_sort.2 rfl
    have e : (supAbs K : C(Rd d, ℝ) → ℝ) = fun _ => 0 := funext fun f => Real.iSup_of_isEmpty _
    rw [e]; exact measurable_const
  · have : Nonempty K := hKne.to_subtype
    have e : (supAbs K : C(Rd d, ℝ) → ℝ) = fun f => ⨆ n, |f (TopologicalSpace.denseSeq K n)| :=
      funext fun f => supAbs_eq_iSup_denseSeq hK f
    rw [e]
    exact Measurable.iSup fun n => (continuous_eval_const _).measurable.abs

/-! ## Lemma B5.2: Gaussian tails of the band fields on balls -/

/-- The constant `L' = kQuad d + 1 > 0` of the band increments. -/
def bandL (d : ℕ) : ℝ := kQuad d + 1

theorem bandL_pos : 0 < bandL d := by have := kQuad_nonneg (d := d); unfold bandL; linarith

/-- The chaining constant `κ` with `blockConst d L' ρ = κ ρ`. -/
def bandKappa (d : ℕ) : ℝ := 40 * √5 * √(bandL d * √(d : ℝ) * ((d : ℝ) + 1))

theorem bandKappa_nonneg : 0 ≤ bandKappa d := by unfold bandKappa; positivity

theorem blockConst_bandL (ρ : ℝ) : HigherDimLFPP.Osc.blockConst d (bandL d) ρ = bandKappa d * ρ := by
  simp only [HigherDimLFPP.Osc.blockConst, bandKappa]
  ring

/-- **Lemma B5.2 (coarse modulus, tail form)**: for a band `S ⊆ [b, ∞)` and `ρ, s ≥ 0`,
`P(∃ x ∈ B̄(0, ρ b), κ ρ + s < |H^⊥_S(x)|) ≤ 2 exp(−s² / (2 ρ² L'))`, with `κ = bandKappa d`, `L' = bandL d`
independent of `S` and `b`. -/
theorem bandField_tail (hW : IsWhiteNoise P W) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b)
    (hSb : S ⊆ Ici b) {ρ : ℝ} (hρ : 0 ≤ ρ) {s : ℝ} (hs : 0 ≤ s) :
    P {ω | ∃ x ∈ closedBall (0 : Rd d) (ρ * b), bandKappa d * ρ + s < |bandField P W S ω x|} ≤
      ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * (ρ ^ 2 * bandL d)))) := by
  have hu := hasLipIncr_bandResVec (d := d) hS hb hSb
  have hL : ∀ z w : Rd d, ‖bandResVec S z - bandResVec S w‖ ^ 2 ≤ bandL d * ‖z - w‖ ^ 2 / b ^ 2 :=
    fun z w => (norm_bandResVec_sub_sq_le hS hb hSb z w).trans (by
      unfold bandL; gcongr; linarith)
  have h := HigherDimLQGMetric.wns_block_tail hW (Y := fun x ω => bandField P W S ω x)
    (continuous_contVersion P W _) (contVersion_ae hW hu) hb bandL_pos.le hL 0 hρ hs
  rw [blockConst_bandL] at h
  refine (measure_mono_ae ?_).trans h
  filter_upwards [bandField_zero_ae hW hS hb hSb] with ω h0 hω
  obtain ⟨x, hx, hlt⟩ := hω
  exact ⟨x, hx, by rwa [h0, sub_zero]⟩

/-- **Lemma B5.2 (exponential moments)**: `E exp(l sup_{B̄(0, ρ b)} |H^⊥_S|) ≤ 3 exp(κ (l ρ) + 16 L' (l ρ)²)`. -/
theorem lintegral_exp_supAbs_bandField_le (hW : IsWhiteNoise P W) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ}
    (hb : 0 < b) (hSb : S ⊆ Ici b) {ρ : ℝ} (hρ : 0 < ρ) {l : ℝ} (hl : 0 < l) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * supAbs (closedBall (0 : Rd d) (ρ * b)) (bandField P W S ω))) ∂P ≤
      ENNReal.ofReal (3 * Real.exp (bandKappa d * (l * ρ) + 16 * bandL d * (l * ρ) ^ 2)) := by
  have := hW.isProbabilityMeasure
  set K : Set (Rd d) := closedBall 0 (ρ * b) with hK
  have hKc : IsCompact K := isCompact_closedBall 0 _
  have hKne : K.Nonempty := ⟨0, mem_closedBall_self (by positivity)⟩
  have : Nonempty K := hKne.to_subtype
  set X : Ω → ℝ := fun ω => supAbs K (bandField P W S ω) with hX
  have hXm : Measurable X := (measurable_supAbs hKc).comp (measurable_bandField hW hS hb hSb)
  set M : ℝ := bandKappa d * ρ with hM
  set V : ℝ := 4 * (ρ ^ 2 * bandL d) with hV
  have hM0 : 0 ≤ M := mul_nonneg bandKappa_nonneg hρ.le
  have hV0 : 0 < V := by have := bandL_pos (d := d); positivity
  have htail : ∀ u : ℝ, 0 ≤ u → P {ω | M + u ≤ X ω} ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * V))) := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · refine prob_le_one.trans ?_
      rw [show (0 : ℝ) ^ 2 = 0 by ring, neg_zero, zero_div, Real.exp_zero, mul_one]
      norm_num
    · have hsub : {ω | M + u ≤ X ω} ⊆
          {ω | ∃ x ∈ K, bandKappa d * ρ + u / 2 < |bandField P W S ω x|} := by
        intro ω hω
        have hlt : M + u / 2 < X ω := lt_of_lt_of_le (by linarith) hω
        obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup hlt
        exact ⟨x, x.2, hx⟩
      refine (measure_mono hsub).trans ((bandField_tail hW hS hb hSb hρ.le (by positivity : 0 ≤ u / 2)).trans
        (ENNReal.ofReal_le_ofReal ?_))
      rw [show -(u / 2) ^ 2 / (2 * (ρ ^ 2 * bandL d)) = -u ^ 2 / (2 * V) by rw [hV]; ring]
  have h := HigherDimLQGContinuity.convEnv_lintegral_exp_of_gaussian_tail (P := P) (X := X)
    (fun ω => supAbs_nonneg K _) hXm.aemeasurable hM0 hV0 hl htail
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : l * (M + 4 * l * V) = bandKappa d * (l * ρ) + 16 * bandL d * (l * ρ) ^ 2 := by
    rw [hM, hV]; ring
  have e2 : Real.exp (2 * l * M) * Real.exp (-l * (M + 4 * l * V)) ≤
      Real.exp (bandKappa d * (l * ρ) + 16 * bandL d * (l * ρ) ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hM, hV]
    have := bandL_pos (d := d)
    nlinarith [sq_nonneg (l * ρ)]
  rw [e1]
  linarith

end ConformalDimension.Field
