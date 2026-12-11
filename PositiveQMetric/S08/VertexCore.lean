import PositiveQMetric.S08.VertexDepth
import PositiveQMetric.S10.LimitStdCore
import PositiveQMetric.S10.B2_ThinShell
import PositiveQMetric.S10.B2_Final
import PositiveQMetric.S10.B_16Event
import PositiveQMetric.S09.BridgedNetCurve
import PositiveQMetric.S05.B_ConvTame
import PositiveQMetric.S11.EventLocality

/-!
# T08-VX: `S10IntPinnedCore` from the vertex form of Proposition 8.2

`S10IntPinnedCore p (s10fA p.d b)` (PR-SV-10 round 7, `S10/LimitStdCore.lean`) is the core part of
SV-10.14 for the pinned field at integer cutoffs on the two fixed centred annuli. It follows from
the same statement for the source model's fine field (`S10IntFineCore`,
`s10f_intPinnedCore_of_intFineCore`), which is proved here from §8's vertex form
(`s08v_vertex_depth_actual`) on the source model `srcP`, with `X_n = ρ_{2^{-n}} * F`, `F` the fine
field below `1`:

* one fixed depth `m` (chosen from `ε` and `p*`) and the deterministic finite set `S` of the
  mesh-`2^{-m}` lattice points of `s08Cells (β + α/4) m` lying in the buffer;
* on the success event at `m` (probability `≥ 1 - p*/4` for every `N > m`) and a level event for
  the sharp field at the fixed cutoff `m`, the eligible vertices lie on §8's connected core, so their
  pairwise constrained distances are at most the core mass, which is `≤ T b_N`; the S10 core is
  rebuilt from these pairwise distances (`s10b_exists_core_of_pairwise`);
* every S10 arm contains a sub-arm in the closed annulus (`s19_exists_crossing_subinterval`), which
  is a §8 curve for the shared prelimit metric (`len_le_lfppLength_of_le`); §8's vertex clause
  attaches it to an eligible vertex at cost `≤ C_rel R_N 2^{-cm} len ≤ ε len`.

The units are those of SV-10.8 (PR-SV-10's finding: "what then remains is SV-10.8"): the record
ratio `R_N` of §8's actual envelopes must be bounded, and the point quantiles of `X_n` at most a
constant times the pinned normalizer. This is the one named input `S08VSrcUnitsInput p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

variable (p : Parameters)

/-- **SV-10.8 for the source model's stationary field, in pinned units**, at one crossing level:
for the fine field below `1` and `X_n = ρ_{2^{-n}} * F`,
* every point quantile of `X_n` (the `q`-quantile of `D_n(0, e₁)` in the unit cube) is at most a
  constant times the pinned normalizer `a_{2^{-n}}`;
* the `p₀`-quantile `c_n` of §7's shell crossing of `X_n` at radius `R` is at least a constant times
  `a_{2^{-n}}`. -/
def S08VSrcUnits (R : ℕ) (p₀ : ℝ) : Prop :=
  (∀ q : ℝ, 0 < q → q < 1 → ∃ K : ℝ, ∀ n : ℕ,
    pointQuantile srcP (fun k : ℕ => sourceStationary p.ρ (srcFineAt p.d stdUnit) (k : ℝ≥0))
        p.ξ.1 q n ≤ K * i07cNormalizer p n) ∧
  ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ,
    k * i07cNormalizer p n ≤
      s08SrcQuantile srcP p.ξ.1 R (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) n

/-- **T08-VX's named input**: `S08VSrcUnits` at every shell radius `R ≥ 1` and crossing level
`0 < p₀ < 1`. -/
def S08VSrcUnitsInput : Prop :=
  ∀ (R : ℕ) (p₀ : ℝ), 0 < R → 0 < p₀ → p₀ < 1 → S08VSrcUnits p R p₀

variable {p}

/-- An exponential with a positive rate is eventually small. -/
theorem t08vx_exists_exp_le {a C ε : ℝ} (ha : 0 < a) (hC : 0 < C) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ m : ℕ, L ≤ m → C * Real.exp (-a * m) ≤ ε := by
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.log (C / ε) / a)
  refine ⟨L, fun m hm => ?_⟩
  have hm' : (L : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (C / ε) ≤ a * m := by
    have := (div_lt_iff₀ ha).mp hL
    nlinarith
  have h2 : Real.exp (-a * m) ≤ ε / C := by
    have h3 : Real.exp (-a * m) ≤ Real.exp (-Real.log (C / ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h3
  calc C * Real.exp (-a * m) ≤ C * (ε / C) := mul_le_mul_of_nonneg_left h2 hC.le
    _ = ε := by field_simp

/-- The integer-cutoff field of I07 is §8's stationary field. -/
theorem t08vx_field_eq (N : ℕ) (g : Distribution p.d) :
    i07cField p (N : ℝ) g = ⇑(mollifiedField p.ρ (dyadicScale (N : ℝ≥0)) g) := by
  unfold i07cField i07cScale
  rw [Real.toNNReal_natCast]
  rfl

theorem t08vx_normalizer_eq (N : ℕ) :
    i07cNormalizer p (N : ℝ) = a p (dyadicScale (N : ℝ≥0)) := by
  unfold i07cNormalizer i07cScale
  rw [Real.toNNReal_natCast]

/-- The pinned normalizer at `N - m` is at most a constant (depending on `m`) times the one at
`N` (Theorem 11.1(1) of `UniformEstimates`). -/
theorem t08vx_normalizer_shift (est : UniformEstimates p) (m : ℕ) :
    ∃ Km : ℝ, 0 < Km ∧ ∀ N : ℕ, m ≤ N →
      i07cNormalizer p ((N - m : ℕ) : ℝ) ≤ Km * i07cNormalizer p (N : ℝ) := by
  obtain ⟨c, C, hc, hC, hr⟩ := est.1 1 one_pos
  refine ⟨C * (2 : ℝ) ^ ((χ p + 1) * (m : ℝ)), by positivity, fun N hmN => ?_⟩
  rw [t08vx_normalizer_eq, t08vx_normalizer_eq]
  have hst : ((N - m : ℕ) : ℝ≥0) ≤ (N : ℝ≥0) := by exact_mod_cast Nat.sub_le N m
  have h := (hr _ _ hst).2
  have hpos : 0 < a p (dyadicScale (N : ℝ≥0)) := (i01_holds p).1 _
  have hts : (((N : ℝ≥0) : ℝ) - (((N - m : ℕ) : ℝ≥0) : ℝ)) = (m : ℝ) := by
    rw [NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub hmN]; ring
  rw [hts, div_le_iff₀ hpos] at h
  exact h

/-- `A_n ≤ B_n = R_n C_n` for positive `C_n`. -/
theorem t08vx_le_combinedEnvelope (A C : ℕ → ℝ) (hC : ∀ n, 0 < C n) (n : ℕ) :
    A n ≤ combinedEnvelope A C n := by
  unfold combinedEnvelope recordRatio
  have h1 : A n / C n ≤ (Finset.range (n + 1)).sup' (by simp) (fun j => A j / C j) :=
    Finset.le_sup' (fun j => A j / C j) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have h2 : A n / C n ≤ max 1 ((Finset.range (n + 1)).sup' (by simp) (fun j => A j / C j)) :=
    h1.trans (le_max_right _ _)
  have h3 := mul_le_mul_of_nonneg_right h2 (hC n).le
  rwa [div_mul_cancel₀ _ (hC n).ne'] at h3

/-- **The crossing envelope in pinned units.** If the crossing quantiles satisfy `c_n ≥ k a_n`,
then the envelope of slope `χ - η` satisfies `C_n ≥ k c' a_n` (Theorem 11.1(1)). -/
theorem t08vx_envelope_ge (est : UniformEstimates p) {η : ℝ} (hη : 0 < η) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (c : ℕ → ℝ) (k : ℝ), 0 ≤ k → (∀ n : ℕ, k * i07cNormalizer p n ≤ c n) →
      ∀ n : ℕ, k * c' * i07cNormalizer p n ≤ crossingEnvelope c (χ p - η) n := by
  obtain ⟨c', C', hc', hC', hr⟩ := est.1 η hη
  refine ⟨c', hc', fun c k hk hck n => ?_⟩
  unfold crossingEnvelope
  refine Finset.le_inf' _ _ fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hst : ((i : ℕ) : ℝ≥0) ≤ ((n : ℕ) : ℝ≥0) := by exact_mod_cast hin
  have h := (hr _ _ hst).1
  have hpos : 0 < a p (dyadicScale ((n : ℕ) : ℝ≥0)) := (i01_holds p).1 _
  have hts : ((((n : ℕ) : ℝ≥0) : ℝ) - (((i : ℕ) : ℝ≥0) : ℝ)) = ((n - i : ℕ) : ℝ) := by
    rw [NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub hin]
  rw [hts, le_div_iff₀ hpos] at h
  rw [t08vx_normalizer_eq]
  have hci := hck i
  rw [t08vx_normalizer_eq] at hci
  set x : ℝ := ((n - i : ℕ) : ℝ) with hx
  have hpow : (2 : ℝ) ^ ((χ p - η) * x) * pow2 (-(χ p - η) * x) = 1 := by
    unfold pow2
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
    exact Real.rpow_zero 2
  have hp2 : 0 < pow2 (-(χ p - η) * x) := pow2_pos _
  calc k * c' * a p (dyadicScale ((n : ℕ) : ℝ≥0))
      = k * (c' * (2 : ℝ) ^ ((χ p - η) * x) * a p (dyadicScale ((n : ℕ) : ℝ≥0))) *
          pow2 (-(χ p - η) * x) := by
        rw [show k * (c' * (2 : ℝ) ^ ((χ p - η) * x) * a p (dyadicScale ((n : ℕ) : ℝ≥0))) *
          pow2 (-(χ p - η) * x) = k * c' * a p (dyadicScale ((n : ℕ) : ℝ≥0)) *
            ((2 : ℝ) ^ ((χ p - η) * x) * pow2 (-(χ p - η) * x)) by ring, hpow, mul_one]
    _ ≤ k * a p (dyadicScale ((i : ℕ) : ℝ≥0)) * pow2 (-(χ p - η) * x) := by
        gcongr
    _ ≤ c i * pow2 (-(χ p - η) * x) := by gcongr

/-- **The record ratio in pinned units is bounded** when `A_n = a_{2^{-n}}` and `c_n ≥ k a_n`. -/
theorem t08vx_recordRatio_le (est : UniformEstimates p) {η : ℝ} (hη : 0 < η) (c : ℕ → ℝ) {k : ℝ}
    (hk : 0 < k) (hck : ∀ n : ℕ, k * i07cNormalizer p n ≤ c n) :
    ∃ Rbar : ℝ, ∀ N : ℕ,
      recordRatio (fun j : ℕ => i07cNormalizer p j) (crossingEnvelope c (χ p - η)) N ≤ Rbar := by
  obtain ⟨c', hc', hge⟩ := t08vx_envelope_ge est hη
  refine ⟨max 1 (1 / (k * c')), fun N => ?_⟩
  unfold recordRatio
  refine max_le_max le_rfl (Finset.sup'_le _ _ fun j _ => ?_)
  have haj : 0 < i07cNormalizer p j := (i01_holds p).1 _
  have h1 := hge c k hk.le hck j
  have hCj : 0 < crossingEnvelope c (χ p - η) j :=
    lt_of_lt_of_le (by positivity) h1
  rw [div_le_iff₀ hCj]
  calc i07cNormalizer p j = 1 / (k * c') * (k * c' * i07cNormalizer p j) := by
        field_simp
    _ ≤ 1 / (k * c') * crossingEnvelope c (χ p - η) j := by gcongr

/-- `V₂ = s08Band (3α/4) (β + α/4)` lies in the buffer of the centred annulus `(α, β)`. -/
theorem t08vx_band_subset_buffer (b : Bool) :
    s08Band (d := p.d) (s10fα b - s10fα b / 4) (s10fβ b + s10fα b / 4) ⊆
      annularBuffer (s10fA p.d b) := by
  intro x hx
  have hα := s10fα_pos b
  have hαβ := s10fαβ b
  obtain ⟨hx1, i, hi⟩ := hx
  refine s10f_mem_buffer_of rfl ?_ ?_
  · show s10fα b / 2 < cubicalRadius x
    have := s10f_abs_le_cR x i
    linarith
  · show cubicalRadius x < 2 * s10fβ b
    refine (s10f_cR_lt_iff (by linarith)).mpr fun j => ?_
    have := hx1 j
    linarith

set_option maxHeartbeats 1600000 in
/-- **`S10IntFineCore` on the two fixed annuli**, from §8's vertex form, conditional on SV-10.8 in
pinned units (`S08VSrcUnitsInput`). -/
theorem t08vx_intFineCore (hQ : 0 < Q p) (est : UniformEstimates p)
    (hU : S08VSrcUnitsInput p) (b : Bool) : S10IntFineCore p (s10fA p.d b) := by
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
  obtain ⟨p₀, θ, hp₀, hp₀h, hθ1, hθ, -, hsmall⟩ :=
    s10b2_exists_params p.d 1 (srcR p.d) Rρ
  have hQa : annularQ (srcKernel p.d) p.ξ.1 = Q p :=
    s10b2_annularQIdentification p (srcKernel p.d) hQ
  obtain ⟨hbq, kc, hkc, hck⟩ := hU 1 p₀ one_pos hp₀ (by linarith)
  -- the crossing envelope of slack `1` and the record ratio in pinned units
  set Cs : ℕ → ℝ := s08SrcC srcP p.ξ.1 (annularQ (srcKernel p.d) p.ξ.1) ((1 : ℕ) : ℝ) 1
    (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) with hCsdef
  have hCs_eq : Cs = crossingEnvelope (s08SrcQuantile srcP p.ξ.1 ((1 : ℕ) : ℝ)
      (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit)) (χ p - 1) := by
    rw [hCsdef]
    unfold s08SrcC
    congr 1
    rw [χ, hQa]
    try ring
  obtain ⟨Rbar, hRbar⟩ := t08vx_recordRatio_le est one_pos _ hkc hck
  rw [← hCs_eq] at hRbar
  have hCpos : ∀ n, 0 < Cs n :=
    crossingEnvelope_pos (s08SrcQuantile_pos hF p.ρ (by norm_num)
      (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr (by linarith))) _
  have hquant : ∀ q : ℝ, 0 < q → q < 1 → ∃ Kq : ℝ, 0 < Kq ∧ ∀ n,
      pointQuantile srcP (fun k : ℕ => (sourceStationary p.ρ (srcFineAt p.d stdUnit)) k) p.ξ.1 q n ≤
        Kq * combinedEnvelope (fun j : ℕ => i07cNormalizer p j) Cs n := by
    intro q hq0 hq1
    obtain ⟨K, hK⟩ := hbq q hq0 hq1
    refine ⟨max K 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun n => (hK n).trans ?_⟩
    have han : 0 < i07cNormalizer p n := (i01_holds p).1 _
    calc K * i07cNormalizer p n ≤ max K 1 * i07cNormalizer p n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) han.le
      _ ≤ max K 1 * combinedEnvelope (fun j : ℕ => i07cNormalizer p j) Cs n :=
          mul_le_mul_of_nonneg_left (t08vx_le_combinedEnvelope (fun j : ℕ => i07cNormalizer p j) Cs hCpos n)
            (le_trans zero_le_one (le_max_right _ _))
  -- the annulus
  set α : ℝ := s10fα b with hαdef
  set β : ℝ := s10fβ b with hβdef
  have hα : 0 < α := s10fα_pos b
  have hαβ : α < β := s10fαβ b
  -- §8's vertex form on the source model
  obtain ⟨Crel, c, q, hCrel, hc, hq0, hq1, hvert⟩ :=
    s08v_vertex_depth_actualA hd srcP (srcW_spec p.d) (srcKernel p.d) hF p.ρ hH (srcR_spec p.d)
      (srcR_pos p.d).le hRρ0.le hρ hξ (R := 1) one_pos 1 hp₀ (by linarith)
      hθ1 hθ hsmall (fun j : ℕ => i07cNormalizer p j) hquant (r₀ := α) (r₁ := β) (η := α / 4) hα
      hαβ (by positivity) (by linarith)
  obtain ⟨Kb, hKb⟩ := hbq q hq0 hq1
  clear hquant
  intro ε pStar hε hp0 hp1
  set Rb : ℝ := max Rbar 1 with hRbdef
  have hRb : 0 < Rb := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨L, hL⟩ := t08vx_exists_exp_le (a := c * Real.log 2)
    (mul_pos hc (Real.log_pos (by norm_num))) (mul_pos hCrel hRb) hε
  obtain ⟨m, hLm, hm2, hvm⟩ := hvert (pStar / 4) (by positivity) L
  -- the sharp field at the fixed cutoff `m`
  set Hm : SrcΩ → C(Space p.d, ℝ) := fun ω => (sourceSharp Hs fun k => (hH k).continuous) m ω
    with hHmdef
  set Bx : Set (Space p.d) := cbox 0 (β + α / 4 + Rρ) with hBx
  have hBxc : IsCompact Bx := HigherDimLQGMetric.DGZ.isCompact_cbox _ _
  have hBxne : Bx.Nonempty := ⟨0, fun i => by simp; linarith⟩
  set Y : SrcΩ → ℝ := fun ω => ConformalDimension.Field.supAbs Bx (Hm ω) with hYdef
  have hYm : Measurable Y :=
    (ConformalDimension.Field.measurable_supAbs hBxc).comp
      (Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k => (hH k).measurable) m)
  obtain ⟨M, hM0, hMP⟩ := i07c_exists_level (P := srcP) hYm (q := pStar / 4) (by positivity)
  obtain ⟨Km, hKm, hshift⟩ := t08vx_normalizer_shift est m
  -- the deterministic finite set and the constants
  set S : Finset (Space p.d) :=
    ((s08Cells (d := p.d) (β + α / 4) m).image (latPt (rscale m))).filter
      (· ∈ annularBuffer (s10fA p.d b)) with hSdef
  set cm : ℝ := ((2 * p.d * (2 * goodCoreBox (β + α / 4 / 2) m + 1) ^ p.d : ℕ) : ℝ) *
    (2 * rscale m) with hcmdef
  have hcm : 0 ≤ cm := by have := rscale_pos m; positivity
  set Tb : ℝ := cm * (max Kb 0 * Km) * Real.exp (p.ξ.1 * M) + 1 with hTbdef
  have hTb : 0 < Tb := by
    have : 0 ≤ cm * (max Kb 0 * Km) * Real.exp (p.ξ.1 * M) := by
      have := le_max_right Kb 0; positivity
    linarith
  refine ⟨S, m + 1, ((S.card : ℝ) ^ 2 + 1) * (2 * Tb), fun x hx => (Finset.mem_filter.mp hx).2,
    by positivity, fun N hN => ?_⟩
  have hmN : m < N := by omega
  obtain ⟨G, hGm, hGP, hGω⟩ := hvm N hmN
  -- the event
  refine ⟨G ∩ {ω | Y ω ≤ M}, hGm.inter (measurableSet_le hYm measurable_const), ?_, ?_⟩
  · have hc' : srcP (G ∩ {ω | Y ω ≤ M})ᶜ ≤ ENNReal.ofReal (pStar / 2) := by
      have hsub : (G ∩ {ω | Y ω ≤ M})ᶜ ⊆ Gᶜ ∪ {ω | M < Y ω} := by
        intro ω hω
        by_cases h : ω ∈ G
        · right
          simp only [mem_compl_iff, mem_inter_iff, mem_setOf_eq, not_and, not_le] at hω
          exact hω h
        · left; exact h
      calc srcP (G ∩ {ω | Y ω ≤ M})ᶜ ≤ srcP (Gᶜ ∪ {ω | M < Y ω}) := measure_mono hsub
        _ ≤ srcP Gᶜ + srcP {ω | M < Y ω} := measure_union_le _ _
        _ ≤ ENNReal.ofReal (pStar / 4) + ENNReal.ofReal (pStar / 4) := add_le_add hGP hMP
        _ = ENNReal.ofReal (pStar / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hmeas : MeasurableSet (G ∩ {ω | Y ω ≤ M}) :=
      hGm.inter (measurableSet_le hYm measurable_const)
    have hcompl := prob_compl_eq_one_sub (μ := srcP) hmeas.compl
    rw [compl_compl] at hcompl
    rw [hcompl]
    calc ENNReal.ofReal (1 - 3 * pStar / 4) ≤ ENNReal.ofReal (1 - pStar / 2) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 - ENNReal.ofReal (pStar / 2) := by
          rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
      _ ≤ 1 - srcP (G ∩ {ω | Y ω ≤ M})ᶜ := tsub_le_tsub_left hc' 1
  · rintro ω ⟨hωG, hωY⟩
    -- the fields and the shared prelimit metric
    have hφeq : i07cField p (N : ℝ) (srcFineAt p.d stdUnit ω) =
        ⇑((sourceStationary p.ρ (srcFineAt p.d stdUnit)) (N : ℝ≥0) ω) :=
      t08vx_field_eq N _
    rw [hφeq]
    set φ : C(Space p.d, ℝ) := (sourceStationary p.ρ (srcFineAt p.d stdUnit)) (N : ℝ≥0) ω
      with hφdef
    set D : ExtMetric (Space p.d) :=
      (approximationLSCMetric p.ξ.1 p.ρ (dyadicScale (N : ℝ≥0)) (srcFineAt p.d stdUnit ω)).toExtMetric
      with hDdef
    have hDlow : ∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric p.ξ.1 φ x y) ≤ D (x, y) :=
      fun x y => approximation_lfppMetric_le p.ξ.1 p.ρ _ (srcFineAt p.d stdUnit ω) x y
    have hDup : ∀ x y, D (x, y) ≤
        ENNReal.ofReal (HigherDimLFPP.lfppDistOn p.ξ.1 φ univ x y) := by
      intro x y
      change lfppDistance p.ξ.1 p.ρ (dyadicScale (N : ℝ≥0)) (srcFineAt p.d stdUnit ω) x y ≤ _
      unfold lfppDistance lfppDistanceIn
      rw [weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify p.ρ _ _)
        (HigherDimLFPP.PcwJoined.of_convex convex_univ (mem_univ x) (mem_univ y))]
      exact le_rfl
    obtain ⟨Gc, E, hGc, hGV, hGmass, hEne, hEtr, hEidx, harm⟩ := hGω ω hωG D hDlow
    have hV₂ := t08vx_band_subset_buffer (p := p) b
    -- the mass bound in pinned units
    have hmass : Gc.mass (fun z => ENNReal.ofReal (Real.exp (p.ξ.1 * φ z))) ≤
        ENNReal.ofReal (Tb * i07cNormalizer p N) := by
      refine hGmass.trans (ENNReal.ofReal_le_ofReal ?_)
      have haN : 0 < i07cNormalizer p N := (i01_holds p).1 _
      have hsup : sSup ((Hm ω) '' Bx) ≤ M :=
        (sSup_image_le_supAbs hBxc hBxne (Hm ω)).trans hωY
      have hexp : Real.exp (p.ξ.1 * sSup ((Hm ω) '' Bx)) ≤ Real.exp (p.ξ.1 * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsup hξ.le)
      have hq : pointQuantile srcP (fun k : ℕ => sourceStationary p.ρ (srcFineAt p.d stdUnit)
          (k : ℝ≥0)) p.ξ.1 q (N - m) ≤ max Kb 0 * Km * i07cNormalizer p N := by
        refine (hKb (N - m)).trans ?_
        have h1 := hshift N hmN.le
        have haNm : 0 ≤ i07cNormalizer p ((N - m : ℕ) : ℝ) := ((i01_holds p).1 _).le
        calc Kb * i07cNormalizer p ((N - m : ℕ) : ℝ)
            ≤ max Kb 0 * i07cNormalizer p ((N - m : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) haNm
          _ ≤ max Kb 0 * (Km * i07cNormalizer p N) :=
              mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
          _ = max Kb 0 * Km * i07cNormalizer p N := by ring
      have hq0' : 0 ≤ pointQuantile srcP (fun k : ℕ => sourceStationary p.ρ
          (srcFineAt p.d stdUnit) (k : ℝ≥0)) p.ξ.1 q (N - m) :=
        (point_quantile_pos hd srcP _ (fun k => measurable_sourceStationary p.ρ hF.measurable _)
          p.ξ.1 q hq0 hq1 _).le
      have hcm' : ((2 * p.d * (2 * goodCoreBox (β + α / 4 / 2) m + 1) ^ p.d : ℕ) : ℝ) *
          (2 * rscale m * pointQuantile srcP (fun k : ℕ => sourceStationary p.ρ
            (srcFineAt p.d stdUnit) (k : ℝ≥0)) p.ξ.1 q (N - m)) =
          cm * pointQuantile srcP (fun k : ℕ => sourceStationary p.ρ
            (srcFineAt p.d stdUnit) (k : ℝ≥0)) p.ξ.1 q (N - m) := by
        rw [hcmdef]; ring
      rw [hcm']
      calc cm * pointQuantile srcP (fun k : ℕ => sourceStationary p.ρ
            (srcFineAt p.d stdUnit) (k : ℝ≥0)) p.ξ.1 q (N - m) *
            Real.exp (p.ξ.1 * sSup ((Hm ω) '' Bx))
          ≤ cm * (max Kb 0 * Km * i07cNormalizer p N) * Real.exp (p.ξ.1 * M) := by
            gcongr
        _ = (cm * (max Kb 0 * Km) * Real.exp (p.ξ.1 * M)) * i07cNormalizer p N := by ring
        _ ≤ Tb * i07cNormalizer p N := by
            rw [hTbdef]; nlinarith
    -- pairwise distances of the eligible vertices
    have hEbuf : ∀ u ∈ E, u ∈ annularBuffer (s10fA p.d b) := fun u hu => hV₂ (hGV (hEtr u hu))
    have hpair : ∀ x ∈ E, ∀ y ∈ E, weightedDistanceIn p.ξ.1 φ (annularBuffer (s10fA p.d b)) x y ≤
        ENNReal.ofReal (Tb * i07cNormalizer p N) := by
      intro x hx y hy
      obtain ⟨γ, hγ, hγtr, hγm⟩ := Gc.exists_lfppPath_le_mass hGc.isPreconnected p.ξ.1
        φ.continuous (hEtr x hx) (hEtr y hy)
      refine (HigherDimLQGMetric.fieldDistIn_le_lfppLen hγ fun t ht => ?_).trans (hγm.trans hmass)
      exact hV₂ (hGV (hγtr ht))
    have haN : 0 < i07cNormalizer p N := (i01_holds p).1 _
    obtain ⟨Gs, hGsel, hGsall, hGsmass⟩ := s10b_exists_core_of_pairwise φ.continuous E
      (fun u hu => hEbuf u hu) hEne (mul_pos hTb haN) hpair
    have hES : E ⊆ S := by
      intro u hu
      obtain ⟨z, hz, rfl⟩ := hEidx u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, hEbuf _ hu⟩
    have hcard : (E.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hES
    refine ⟨Gs, fun v hv => hES (hGsel v hv), hGsmass.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · have h0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
      have h1 : (E.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 + 1 := by nlinarith
      calc (E.card : ℝ) ^ 2 * (2 * (Tb * i07cNormalizer p N))
          ≤ ((S.card : ℝ) ^ 2 + 1) * (2 * (Tb * i07cNormalizer p N)) := by
            gcongr
        _ = ((S.card : ℝ) ^ 2 + 1) * (2 * Tb) * i07cNormalizer p N := by ring
    -- every arm
    intro P hP
    obtain ⟨hpath, -, h0, h1⟩ := hP
    have hcr0 : cubicalRadius (P 0) = α := s10f_cR_of_mem_frontier hα h0
    have hcr1 : cubicalRadius (P 1) = β := s10f_cR_of_mem_frontier (hα.trans hαβ) h1
    obtain ⟨s₁, s₂, h0s, h12, h2s, hf1, hf2, hmid⟩ :=
      s19_exists_crossing_subinterval (f := fun u => cubicalRadius (P u)) zero_le_one
        (s10f_continuous_cR.comp_continuousOn hpath.continuousOn) hαβ hcr0.le hcr1.ge
    set Qp := HigherDimLFPP.subPath P s₁ s₂ with hQpdef
    have hQ : HigherDimLFPP.IsPcwC1Path Qp (Qp 0) (Qp 1) := by
      have := hpath.subPath h0s h12 h2s
      simpa [hQpdef] using this
    have hQband : MapsTo Qp (Icc 0 1) (s08TestBand α β) := by
      intro u hu
      obtain ⟨hlo, hhi⟩ := hmid _ (HigherDimLFPP.affine_mem_Icc h12 hu)
      refine ⟨(s10f_cR_le_iff (by linarith)).mp hhi, ?_⟩
      by_contra hno
      push Not at hno
      have := (s10f_cR_lt_iff hα).mpr hno
      exact absurd hlo (not_le.mpr this)
    have hQ0 : ∀ i, |Qp 0 i| ≤ α := by
      have : cubicalRadius (Qp 0) ≤ α := by
        rw [hQpdef, HigherDimLFPP.subPath_zero]; exact hf1.le
      exact (s10f_cR_le_iff hα.le).mp this
    have hQ1 : ∃ i, β ≤ |Qp 1 i| := by
      have : β ≤ cubicalRadius (Qp 1) := by
        rw [hQpdef, HigherDimLFPP.subPath_one]; exact hf2.ge
      by_contra hno
      push Not at hno
      have := (s10f_cR_lt_iff (hα.trans hαβ)).mpr hno
      linarith
    obtain ⟨hcurve, hlenQ⟩ := len_le_lfppLength_of_le D φ.continuous hDup hQ
    obtain ⟨s, hs, u, huE, hdist⟩ := harm Qp hcurve
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlenQ) hQ.continuousOn hQband hQ0 hQ1
    obtain ⟨v, hv, hvu⟩ := hGsall u huE
    have hs' : (s₂ - s₁) * s + s₁ ∈ Icc (0 : ℝ) 1 := by
      have := HigherDimLFPP.affine_mem_Icc h12 hs
      exact ⟨h0s.trans this.1, this.2.trans h2s⟩
    refine ⟨v, hv, (s₂ - s₁) * s + s₁, hs', ?_⟩
    rw [hvu]
    have hRN := hRbar N
    have hcoef : Crel * recordRatio (fun j : ℕ => i07cNormalizer p j) Cs N * Real.exp (-(c * Real.log 2) * m) ≤ ε := by
      have h2 := hL m hLm
      have h3 : recordRatio (fun j : ℕ => i07cNormalizer p j) Cs N ≤ Rb :=
        hRN.trans (le_max_left _ _)
      calc Crel * recordRatio (fun j : ℕ => i07cNormalizer p j) Cs N *
            Real.exp (-(c * Real.log 2) * m)
          ≤ Crel * Rb * Real.exp (-(c * Real.log 2) * m) := by gcongr
        _ ≤ ε := h2
    calc weightedDistanceIn p.ξ.1 φ (annularBuffer (s10fA p.d b)) (P ((s₂ - s₁) * s + s₁)) u
        ≤ weightedDistanceIn p.ξ.1 φ (s08Band (α - α / 4) (β + α / 4)) (Qp s) u :=
          HigherDimLQGMetric.fieldDistIn_mono hV₂
      _ ≤ ENNReal.ofReal (Crel * recordRatio (fun j : ℕ => i07cNormalizer p j) Cs N *
            Real.exp (-(c * Real.log 2) * m)) * D.len Qp 0 1 :=
          hdist
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (HigherDimLFPP.lfppLength p.ξ.1 φ Qp) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) hlenQ
      _ = ENNReal.ofReal ε * weightedLength p.ξ.1 φ Qp := by
          congr 1
          exact (HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous hQ).symm
      _ ≤ ENNReal.ofReal ε * weightedLength p.ξ.1 φ P :=
          mul_le_mul' le_rfl (s10f_weightedLength_subPath_le p.ξ.1 φ P h0s h12 h2s)

/-- **T08-VX target: `S10IntPinnedCore` on the two fixed annuli** (field 2's last input), from the
vertex form of Proposition 8.2, conditional on SV-10.8 in pinned units. -/
theorem t08vx_pinnedCore (hQ : 0 < Q p) (est : UniformEstimates p)
    (hU : S08VSrcUnitsInput p) : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b) := fun b =>
  s10f_intPinnedCore_of_intFineCore p (s10fA p.d b) rfl (t08vx_intFineCore hQ est hU b)

/-- **Field 2** (`S11StdCappedInput`) from the vertex form of Proposition 8.2, conditional on
SV-10.8 in pinned units. -/
theorem t08vx_stdCappedInput (hQ : 0 < Q p) (est : UniformEstimates p)
    (hU : S08VSrcUnitsInput p) : S11StdCappedInput p :=
  s10f_stdCappedInput_of_pinnedCore p est (t08vx_pinnedCore hQ est hU)

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.t08vx_intFineCore
#print axioms PositiveQMetric.S11.t08vx_pinnedCore
#print axioms PositiveQMetric.S11.t08vx_stdCappedInput
