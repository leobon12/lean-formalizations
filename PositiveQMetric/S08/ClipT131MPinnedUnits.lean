import PositiveQMetric.S08.ClipT131MNoArm
import PositiveQMetric.S08.VertexUnits

/-!
# Round 5's clipped cores in pinned units on T08-VX's source model (PR-SV-08, round 5)

T08-VX (`S08/VertexUnits.lean`) solved §8's units for the vertex form: crossing quantiles satisfy
`c_n ≥ k a_n` (`t08vu_cross`, Markov on Theorem 11.1(2)), so the crossing envelope of slope `χ - 1`
satisfies `C_n ≥ k c' a_n` (`t08vx_envelope_ge`, Theorem 11.1(1)). Here the same lemmas bound the record
ratio of §8's own moment form. The moment form's upper sequence is §7's reference moment
`A_n = s08SrcA = (E D_n(0,e₁)^p)^{1/p}`, not `a_n`: the landed moment form of Proposition 8.2
(`proposition_8_2_actual`) is wired to it. Two unit facts are therefore needed beyond T08-VX:

* `hA`: (7.4) in pinned units, `A_n ≤ K_A a_n` (the `p`-th moment of the fine point distance; from
  Theorem 11.1(3) plus exponential moments of the smooth correction);
* `hc`: the upper crossing bound `c_n ≤ K_c a_n` (T08-VX has the lower one only).

**`s08_clip_srcModel_pinnedUnits`**: on the source model (`srcP`, `F = srcFineAt p.d stdUnit`,
`D_N = s08PrelimitMetric p.ξ p.ρ F N`), from `0 < Q p`, `UniformEstimates p`, `hA` and `hc`: one
measurable `Ŷ_N` with all moments bounded uniformly in `N`, such that for every clip with `8R ≥ 63` off
the near-face clips, eventually in `j`, `t131mBufCore(D_N) ≤ a_{2^{-N}} Ŷ_N` for every `N` and `ω`.
Here `a_{2^{-N}} = i07cNormalizer p N` is the target's normalizer at dyadic cutoffs.
-/

noncomputable section
open Set Filter Topology MeasureTheory Metric
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces HigherDimLQGMetric S15

variable {p : Parameters}

/-- A record ratio is at most `max 1 M` when every ratio `A_j / C_j` is at most `M`. -/
theorem s08_recordRatio_le_of_ratio {A C : ℕ → ℝ} {M : ℝ} (h : ∀ j, A j / C j ≤ M) (N : ℕ) :
    recordRatio A C N ≤ max 1 M := by
  unfold recordRatio
  exact max_le_max le_rfl (Finset.sup'_le _ _ fun j _ => h j)

/-- **Round 5's clipped cores in pinned units on the source model** (off the near-face clips; from
`0 < Q p`, `UniformEstimates p`, (7.4) in pinned units and the upper crossing bound). -/
theorem s08_clip_srcModel_pinnedUnits (hQ : 0 < Q p) (est : UniformEstimates p)
    {pm : ℝ} (hpm : 0 < pm) (hpm8 : pm < 1 / 8) (hpmQ : 2 * pm * p.ξ.1 < Q p)
    (hA : ∃ KA : ℝ, ∀ n : ℕ,
      s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit) n ≤ KA * i07cNormalizer p n)
    (hc : ∀ p₀ : ℝ, 0 < p₀ → p₀ < 1 → ∃ Kc : ℝ, ∀ n : ℕ,
      s08SrcQuantile srcP p.ξ.1 ((1 : ℕ) : ℝ) (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) n ≤
        Kc * i07cNormalizer p n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Yh : ℕ → SrcΩ → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂srcP ≤ Mq) ∧
      ∀ (z : Space p.d) (Rc : ℝ), 63 ≤ 8 * Rc →
        ¬ (4 * Rc - 11 / 4 < cubicalRadius z ∧ cubicalRadius z ≤ 4 * Rc + 1) →
        ¬ (Rc / 4 - 1 ≤ cubicalRadius z ∧ cubicalRadius z < Rc / 4 + 11 / 4 ∧
            247 / 4 < cubicalRadius z + Rc / 4) →
        ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : SrcΩ),
          t131mBufCore (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (t21r4UnitRegion z Rc) (cbox (0 : Space p.d) 1) (obox (0 : Space p.d) 64) ε j ≤
            ENNReal.ofReal (i07cNormalizer p N) * Yh N ω := by
  classical
  have hd : 3 ≤ p.d := p.dimension
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨1, zero_lt_one⟩
      (srcFineAt p.d stdUnit) := by
    have h := S11UnitProp112Small.srcFine_isFine (p := p) stdUnit
    rw [stdUnit_eq] at h ⊢
    exact h
  choose Hs hH using fun k : ℝ≥0 => exists_sharpVersion (srcW_spec p.d) (srcKernel p.d) k
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  have hρ : tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ := B_tsupport_subset_of_radius hRρv
  obtain ⟨p₀, θ, hp₀, hp₀h, hθ1, hθ, hpSmall, hsmall⟩ :=
    s10b2_exists_params p.d 1 (srcR p.d) Rρ
  have hQa : annularQ (srcKernel p.d) p.ξ.1 = Q p :=
    s10b2_annularQIdentification p (srcKernel p.d) hQ
  have hpξ : 2 * pm * p.ξ.1 ^ 2 < p.ξ.1 * annularQ (srcKernel p.d) p.ξ.1 := by
    rw [hQa]
    have := mul_lt_mul_of_pos_left hpmQ hξ
    nlinarith
  -- the units (T08-VX)
  obtain ⟨kc, hkc, hck⟩ := t08vu_cross est (R := 1) one_pos hp₀ (by linarith)
  obtain ⟨c', hc', hge⟩ := t08vx_envelope_ge est (η := 1) one_pos
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨Kc, hKc⟩ := hc p₀ hp₀ (by linarith)
  have han : ∀ n : ℕ, 0 < i07cNormalizer p n := fun n => (i01_holds p).1 _
  set KA' : ℝ := max KA 0 with hKA'
  set Kc' : ℝ := max Kc 0 with hKc'
  have hKA'0 : 0 ≤ KA' := le_max_right _ _
  have hKc'0 : 0 ≤ Kc' := le_max_right _ _
  set Cs := s08SrcC srcP p.ξ.1 (annularQ (srcKernel p.d) p.ξ.1) ((1 : ℕ) : ℝ) 1
    (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) with hCsdef
  set cq := s08SrcQuantile srcP p.ξ.1 ((1 : ℕ) : ℝ) (ENNReal.ofReal p₀) p.ρ
    (srcFineAt p.d stdUnit) with hcqdef
  have hCs_eq : Cs = crossingEnvelope cq (χ p - 1) := by
    rw [hCsdef, hcqdef]
    unfold s08SrcC
    congr 1
    rw [χ, hQa]
    try ring
  have hCge : ∀ n : ℕ, kc * c' * i07cNormalizer p n ≤ Cs n := by
    intro n
    rw [hCs_eq]
    exact hge cq kc hkc.le hck n
  have hCle : ∀ n : ℕ, Cs n ≤ Kc' * i07cNormalizer p n := by
    intro n
    rw [hCs_eq]
    refine (crossingEnvelope_le_term cq (χ p - 1) (le_refl n)).trans ?_
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, pow2_zero, mul_one]
    exact (hKc n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (han n).le)
  set KR : ℝ := max 1 (KA' / (kc * c')) with hKR
  have hRR : ∀ N, recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N ≤ KR := by
    refine s08_recordRatio_le_of_ratio fun j => ?_
    have hpos : 0 < kc * c' * i07cNormalizer p j := by have := han j; positivity
    have hCj : 0 < Cs j := hpos.trans_le (hCge j)
    rw [div_le_iff₀ hCj]
    calc s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit) j
        ≤ KA' * i07cNormalizer p j :=
          (hKA j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (han j).le)
      _ = KA' / (kc * c') * (kc * c' * i07cNormalizer p j) := by
          field_simp
      _ ≤ KA' / (kc * c') * Cs j :=
          mul_le_mul_of_nonneg_left (hCge j) (by positivity)
  -- §8 on the source model (round 5)
  obtain ⟨Yh, hYm, hmom, hY⟩ :=
    s08_t131mBufCore_eventually_moments hd srcP (srcW_spec p.d) (srcKernel p.d) hF p.ρ hH
      (srcR_spec p.d) (srcR_pos p.d).le hRρ0.le hρ hξ hpm hpm8 hpξ (R := 1) one_pos
      (η₇ := 1) one_pos hp₀ (by linarith) hθ1 hθ hpSmall hsmall hε hRR
  -- pinned units
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (KR * Kc') with hc₀
  have hKR0 : 0 ≤ KR := le_trans zero_le_one (le_max_left _ _)
  refine ⟨fun N ω => c₀ * Yh N ω, fun N => measurable_const.mul (hYm N), fun q hq => ?_,
    fun z Rc h8 hO hI => ?_⟩
  · obtain ⟨Mq, hMq, hb⟩ := hmom q hq
    refine ⟨c₀ ^ q * Mq, ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le
      ENNReal.ofReal_ne_top) hMq, fun N => ?_⟩
    calc ∫⁻ ω, (c₀ * Yh N ω) ^ q ∂srcP = ∫⁻ ω, c₀ ^ q * Yh N ω ^ q ∂srcP := by
          congr 1
          funext ω
          exact ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ = c₀ ^ q * ∫⁻ ω, Yh N ω ^ q ∂srcP := lintegral_const_mul _ ((hYm N).pow_const _)
      _ ≤ c₀ ^ q * Mq := mul_le_mul' le_rfl (hb N)
  · filter_upwards [hY z Rc h8 hO hI] with j hj N ω
    refine (hj N ω).trans ?_
    have hB : combinedEnvelope (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N ≤
        i07cNormalizer p N * (KR * Kc') := by
      unfold combinedEnvelope
      have hR0 : 0 ≤ recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N :=
        le_trans zero_le_one (one_le_recordRatio _ _ N)
      calc recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N * Cs N
          ≤ KR * (Kc' * i07cNormalizer p N) :=
            mul_le_mul (hRR N) (hCle N)
              (le_trans (by have := han N; positivity) (hCge N)) hKR0
        _ = i07cNormalizer p N * (KR * Kc') := by ring
    calc ENNReal.ofReal (combinedEnvelope (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N) *
          Yh N ω ≤ ENNReal.ofReal (i07cNormalizer p N * (KR * Kc')) * Yh N ω :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl
      _ = ENNReal.ofReal (i07cNormalizer p N) * (c₀ * Yh N ω) := by
          rw [ENNReal.ofReal_mul (han N).le, mul_assoc]

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s08_clip_srcModel_pinnedUnits
