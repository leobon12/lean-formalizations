import NonposCharge.Proofs.S12CloC
import NonposCharge.Proofs.S12CloD
import NonposCharge.Proofs.S12CloE
import NonposCharge.Proofs.S12Deq

/-!
# Lemma 12.2 (`lem:close`), `D` and `E` are close at most depths

`limits_close_at_most_depths` is the statement of the text.
`exists_goodSet`: up to a small probability, uniformly in `ω`, most labels are certified at all large scales and `H_b(0)` is bounded. `far_tendsto_zero`: if `ω_k → ω₀` in `𝔒_*`, and `D = E` and `κ = κ'` at `ω₀`, then the
probability of `𝒩_{ε,A}` under `P_{ω_k}` tends to `0`. By Corollary 12.1 almost every `ω₀` has this property for every invariant `Π`, and `avg_tendsto_zero` gives the lemma.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

namespace Clo12
open S10Lim S10Can

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The regular outcomes with certified labels at the scales `J ≥ J₀` and `|H_b(0)| ≤ m`. -/
def goodSet₂ (S : Setup K P) (ω : S.limitSet ξ) (V : (S.canon ξ).Field K ω) (b Λ J₀ m : ℕ) : Set (Triple d) :=
  {p | (IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2) ∧ |V.1.levels p b 0| ≤ m ∧ ∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ (charge K ξ) ((S.canon ξ).kD · ω) ((S.canon ξ).kE · ω) (V.1.levels p) p.2.1 p.2.2 Λ ⊤
      (centerAt j x) j} : ℝ) ≤ 1 / 4 * J}

theorem exists_goodSet (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (b : ℕ) : ∃ Λ : ℕ, ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ J₀ m : ℕ, ∀ (ω : S.limitSet ξ) (V : (S.canon ξ).Field K ω), (S.canon ξ).law ω (goodSet₂ S ω V b Λ J₀ m)ᶜ ≤ δ := by
  obtain ⟨Λ, Js, C, h⟩ := certified_labels_scaleFamily hd hξ hq (S.canon ξ) (canonical_scaleFamily hd hξ hq S).1 (1 / 4) ⟨by norm_num, by norm_num⟩ 1
  refine ⟨Λ, fun δ hδ => ?_⟩
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- the labels
  have hsum : Summable fun J : ℕ => C * ((20 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-(1 * J : ℝ)) := by
    refine ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (C * ((20 : ℕ) : ℝ) ^ d)).congr fun J => ?_
    rw [one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have htail := ENNReal.tendsto_sum_nat_add (fun J : ℕ => ENNReal.ofReal (C * ((20 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-(1 * J : ℝ)))) hsum.tsum_ofReal_ne_top
  obtain ⟨J₀, hJ₀, hJ₁⟩ := ((htail.eventually (gt_mem_nhds hδ2)).and (eventually_ge_atTop Js)).exists
  -- the field at `0`
  have hlm : Measurable fun w : Noise d => |lev S w b 0| :=
    ((continuous_eval_const (0 : Space d)).measurable.comp ((measurable_pi_apply b).comp (measurable_lev S))).abs
  have hN : ∀ m : ℕ, MeasurableSet {w : Noise d | (m : ℝ) < |lev S w b 0|} := fun m => measurableSet_lt measurable_const hlm
  have h0 : Tendsto (fun m : ℕ => noiseLaw S {w | (m : ℝ) < |lev S w b 0|}) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := noiseLaw S) (fun m => (hN m).nullMeasurableSet)
      (fun m m' hm w (hw : (m' : ℝ) < _) => (show (m : ℝ) ≤ m' by exact_mod_cast hm).trans_lt hw) ⟨0, measure_ne_top _ _⟩
    have h2 : ⋂ m : ℕ, {w : Noise d | (m : ℝ) < |lev S w b 0|} = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge |lev S w b 0|
      exact absurd (mem_iInter.1 hw m) (not_lt.2 hm)
    rwa [h2, measure_empty] at h1
  obtain ⟨m, hm⟩ := (h0.eventually (gt_mem_nhds hδ2)).exists
  refine ⟨J₀, m, fun ω V => ?_⟩
  let B : ℕ → Set (Triple d) := fun i => {p | ¬ ∀ x ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-((0 : ℕ) : ℝ)) * (20 : ℕ)), (Set.ncard {j : ℕ | 0 + (i + J₀) ≤ j ∧ j ≤ 0 + 2 * (i + J₀) ∧
    ¬ LabelCertified ξ (charge K ξ) ((S.canon ξ).kD · ω) ((S.canon ξ).kE · ω) (V.1.levels p) p.2.1 p.2.2 Λ ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * ((i + J₀ : ℕ) : ℝ)}
  have hB : ∀ i, (S.canon ξ).law ω (B i) ≤ ENNReal.ofReal (C * ((20 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-(1 * ((i + J₀ : ℕ) : ℝ)))) := fun i =>
    h ω V 0 20 (i + J₀) (by norm_num) (by omega)
  have hsub : ∀ᵐ p ∂(S.canon ξ).law ω, p ∈ (goodSet₂ S ω V b Λ J₀ m)ᶜ → p ∈ (Prod.fst ⁻¹' {w | (m : ℝ) < |lev S w b 0|}) ∪ ⋃ i, B i := by
    filter_upwards [canon_regular hd hξ hq S ω, ae_lev_field hd hξ hq S ω V] with p h1 h2 hp
    by_contra hn
    rw [mem_union, not_or, mem_iUnion, not_exists] at hn
    refine hp ⟨h1, ?_, fun J hJ x hx => ?_⟩
    · rw [h2]; exact not_lt.1 hn.1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hJ
      have h3 := not_not.1 (hn.2 i) x (by simpa using hx)
      simpa only [zero_add] using h3
  calc (S.canon ξ).law ω (goodSet₂ S ω V b Λ J₀ m)ᶜ
      ≤ (S.canon ξ).law ω (Prod.fst ⁻¹' {w | (m : ℝ) < |lev S w b 0|}) + (S.canon ξ).law ω (⋃ i, B i) := (measure_mono_ae hsub).trans (measure_union_le _ _)
    _ ≤ δ / 2 + ∑' i : ℕ, ENNReal.ofReal (C * ((20 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-(1 * ((i + J₀ : ℕ) : ℝ)))) := by
        refine add_le_add ?_ ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hB))
        rw [← Measure.map_apply measurable_fst (hN m), canon_fst hd hξ hq S ω]
        exact hm.le
    _ ≤ δ / 2 + δ / 2 := add_le_add le_rfl hJ₀.le
    _ = δ := ENNReal.add_halves δ

/-- The pairs `(D̂^{0,b}, Ê^{0,b}) ∈ 𝒩_{ε,A}`. -/
def farSet (S : Setup K P) (V : ∀ ω, (S.canon ξ).Field K ω) (b : ℕ) (A ε : ℝ) (ω : S.limitSet ξ) : Set (Triple d) :=
  {p | IsFar ε A (labelMet ξ ((S.canon ξ).kD · ω) ((V ω).1.levels p) p.2.1 0 b) (labelMet ξ ((S.canon ξ).kE · ω) ((V ω).1.levels p) p.2.2 0 b)}

theorem far_tendsto_zero (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (V : ∀ ω, (S.canon ξ).Field K ω) (b : ℕ) {A ε : ℝ}
    (hA : 1 ≤ A) (hε : 0 < ε) {ω : ℕ → S.limitSet ξ} {ω₀ : S.limitSet ξ} (hω : Tendsto ω atTop (𝓝 ω₀))
    (hDE : ∀ᵐ p ∂(S.canon ξ).law ω₀, p.2.1 = p.2.2) (hκ : ∀ j, (S.canon ξ).kD j ω₀ = (S.canon ξ).kE j ω₀) :
    Tendsto (fun k => (S.canon ξ).law (ω k) (farSet S V b A ε (ω k))) atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, ⟨-, hcD, hcE⟩, -⟩ := limitSet_compact hd hξ hq S
  obtain ⟨Λ, hΛ⟩ := exists_goodSet hd hξ hq S b
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨J₀, m, hgood⟩ := hΛ (δ / 2) hδ2
  have h1 := limit_sets hd hξ hq S hω hDE (fun k => farSet S V b A ε (ω k) ∩ goodSet₂ S (ω k) (V (ω k)) b Λ J₀ m) ?_
  · filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 (δ / 2) hδ2] with k hk
    calc (S.canon ξ).law (ω k) (farSet S V b A ε (ω k))
        ≤ (S.canon ξ).law (ω k) (farSet S V b A ε (ω k) ∩ goodSet₂ S (ω k) (V (ω k)) b Λ J₀ m) + (S.canon ξ).law (ω k) (goodSet₂ S (ω k) (V (ω k)) b Λ J₀ m)ᶜ := by
          refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
          by_cases h : p ∈ goodSet₂ S (ω k) (V (ω k)) b Λ J₀ m
          exacts [Or.inl ⟨hp, h⟩, Or.inr h]
      _ ≤ δ / 2 + δ / 2 := add_le_add hk (hgood _ _)
      _ = δ := ENNReal.add_halves δ
  · intro X hX n p hn hp hDX hEX
    have hωn := hω.comp hn
    exact not_far hd hξ (charge K ξ) Λ J₀ hDX hEX (fun i => (hp i).2.1.1) (fun i => (hp i).2.1.2) hX
      (κ := fun i j => (S.canon ξ).kD j (ω (n i))) (κ' := fun i j => (S.canon ξ).kE j (ω (n i))) (κ₀ := fun j => (S.canon ξ).kD j ω₀)
      (f := fun i => (V (ω (n i))).1.levels (p i)) (fun i => continuous_levels (V (ω (n i))).1 (p i))
      (fun j => ((hcD j).tendsto ω₀).comp hωn) (fun j => by rw [hκ j]; exact ((hcE j).tendsto ω₀).comp hωn)
      (fun i => (hp i).2.2.2) (fun i => (hp i).2.2.1) hA hε fun i => (hp i).1

end Clo12

/-- **Lemma 12.2** (`lem:close`), `D` and `E` are close at most depths. -/
theorem limits_close_at_most_depths (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setup K P) (V : ∀ ω, (S.canon ξ).Field K ω) (ω : S.limitSet ξ) (b : ℕ) {A ε : ℝ} (hA : 1 ≤ A) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun J : ℕ => (∑ j ∈ Finset.Icc J (2 * J), (S.canon ξ).law ((S.canon ξ).shift^[j] ω) {p | IsFar ε A
        (labelMet ξ ((S.canon ξ).kD · ((S.canon ξ).shift^[j] ω)) ((V ((S.canon ξ).shift^[j] ω)).1.levels p) p.2.1 0 b)
        (labelMet ξ ((S.canon ξ).kE · ((S.canon ξ).shift^[j] ω)) ((V ((S.canon ξ).shift^[j] ω)).1.levels p) p.2.2 0 b)}) / ((J : ℝ≥0∞) + 1))
      atTop (𝓝 0) := by
  obtain ⟨-, h1, h2, h3, ⟨h4, -⟩, -⟩ := limitSet_compact hd hξ hq S
  have hA' := (canonical_scaleFamily hd hξ hq S).1
  refine Clo12.avg_tendsto_zero h4 ω (fun ω => (S.canon ξ).law ω (Clo12.farSet S V b A ε ω)) (fun ω => ?_) fun Pi hPi hinv => ?_
  · have := hA'.isProbabilityMeasure ω
    exact prob_le_one
  · filter_upwards [canonical_rigidity hd hξ hq S Pi hPi hinv] with ω₀ h5 u hu
    exact Clo12.far_tendsto_zero hd hξ hq S V b hA hε.1 hu h5.1 h5.2

end NonposCharge.Proofs
