import PositiveQMetric.S15.BridgedCappedSpanConsumer
import PositiveQMetric.S15.BridgedCoreSpan

/-!
# Lemma 13.14 in SV-18.5's capped form, from per-centre chain statements

`BridgedCappedSpanConsumer` shows that SV-18.5 needs only `S18CappedSpanEnvelopeInput`: the span
envelope on length-capped geodesics with clearance from `∂K_{0,R}`, at central-half points
separated from both endpoints. This file reduces that input to per-centre statements, as in the
paper ("a union bound over `O(L^{dn})` finest-grid chains gives the simultaneous all-point
assertion after increasing `B`", text lines 3444–3446).

* `ChainGoodLevel`: at a centre `x'` and window level `j`, every admissible capped geodesic has
  `cbox x' (4·64^j)` visit span at most `AH s_{64^j}(z)` for every site `z` with
  `ρ(z - x') < 64^j`. Admissible means capped, cleared from `∂K`, endpoints at distance
  `≥ ρR/2` from `x'`. The site range absorbs the unit comparison between nearby centres.
* `ChainSpanDensityInput`: for every cap and margin, uniformly in `R`, `ε` and the centre, at most
  a sixteenth of the window levels are bad outside probability `≤ C e^{-B |Win(ε,R)|}`, at the fixed
  rate `B = 2d log 64 + 1`. `constrained_lemma_13_14_chain` is its per-chain probabilistic content.
* `cappedSpanEvent_of_chains` (deterministic): if all centres of a `δ_g`-grid are good at
  fifteen sixteenths of the levels, the capped span event holds.
* **`s18CappedSpanEnvelope_of_chainDensity`**: `ChainSpanDensityInput` implies
  `S18CappedSpanEnvelopeInput`. The grid has `(2M+1)^d ≲ ε^{-2d} ≤ 64^{2d(|Win|+1)}` points, and
  `B = 2d log 64 + 1`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- A good window level at the centre `x'` (see the module docstring). -/
def ChainGoodLevel {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (AH Lcap ρ R sR : ℝ) (x' : Space d) (j : ℤ) : Prop :=
  ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
    L ≤ Lcap * sR →
    (∀ t ∈ Icc 0 L, ∀ y ∉ cappedConstraint (0 : Space d) R, ρ * R ≤ dist (Q t : Space d) y) →
    ρ * R / 2 ≤ dist (Q 0 : Space d) x' → ρ * R / 2 ≤ dist (Q L : Space d) x' →
    ∀ z : Space d, cubicalRadius (z - x') < (64 : ℝ) ^ j →
      S15.visitSpan (fun τ => (Q τ : Space d)) L
        (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ j)) ≤ AH * s ((64 : ℝ) ^ j) z

/-- **Per-centre Lemma 13.14** (the chain statement of SV-15.15, on S18's capped geodesics). -/
def ChainSpanDensityInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ) : Prop :=
  ∀ Lcap ρ : ℝ, 0 < ρ → ∃ Cc : ℝ, ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
    ∀ x' : Space d,
      P {ω | ¬ 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ ChainGoodLevel (A ω) (fun r z => s r z ω) AH Lcap ρ R (s R 0 ω) x' j}.ncard ≤
            (HigherDimLQGMetric.scaleWin ε R).ncard} ≤
        ENNReal.ofReal (Cc * Real.exp (-(2 * d * Real.log 64 + 1) *
          (HigherDimLQGMetric.scaleWin ε R).ncard))

/-- Coordinates are bounded by the cubical radius. -/
theorem abs_apply_le_cubicalRadius {d : ℕ} (v : Space d) (i : Fin d) :
    |v i| ≤ cubicalRadius v := by
  have := norm_le_pi_norm (fun i : Fin d => v i) i
  simpa [cubicalRadius, Real.norm_eq_abs] using this

/-- **Deterministic grid coverage.** If every centre of a grid that `δ_g`-covers `K_{0,R}` is good
at fifteen sixteenths of the window levels, the capped span event holds. -/
theorem cappedSpanEvent_of_chains {d : ℕ} {A : ExtMetric (Space d)} {s : ℝ → Space d → ℝ}
    {AH Lcap ρ R ε sR δg : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hδgr : δg ≤ ε ^ 2 * R / 2) (hδgρ : Real.sqrt d * δg ≤ ρ * R / 2)
    (grid : Set (Space d))
    (hcover : ∀ x ∈ cappedConstraint (0 : Space d) R, ∃ x' ∈ grid, cubicalRadius (x - x') ≤ δg)
    (hgood : ∀ x' ∈ grid, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
      ¬ ChainGoodLevel A s AH Lcap ρ R sR x' j}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard) :
    CappedSpanEvent A s AH Lcap ρ R ε sR := by
  intro L Q hgeo hunit hcap hclear t ht hsep0 hsepL
  obtain ⟨x', hx'g, hxx'⟩ := hcover (Q t : Space d) (Q t).2
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε hR
  have hdist : dist (Q t : Space d) x' ≤ ρ * R / 2 := by
    rw [dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans
      ((mul_le_mul_of_nonneg_left hxx' (Real.sqrt_nonneg _)).trans hδgρ)
  have hsep0' : ρ * R / 2 ≤ dist (Q 0 : Space d) x' := by
    have h1 := dist_triangle (Q t : Space d) x' (Q 0 : Space d)
    rw [dist_comm x' (Q 0 : Space d)] at h1
    linarith
  have hsepL' : ρ * R / 2 ≤ dist (Q L : Space d) x' := by
    have h1 := dist_triangle (Q t : Space d) x' (Q L : Space d)
    rw [dist_comm x' (Q L : Space d)] at h1
    linarith
  have hsub : {j ∈ HigherDimLQGMetric.scaleWin ε R |
      ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)} ⊆
      {j ∈ HigherDimLQGMetric.scaleWin ε R | ¬ ChainGoodLevel A s AH Lcap ρ R sR x' j} := by
    rintro j ⟨hjW, hbad⟩
    refine ⟨hjW, fun hgoodj => hbad ?_⟩
    have hr0 : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    have hrlo : ε ^ 2 * R ≤ (64 : ℝ) ^ j := hjW.1
    intro z hz t₁ ht₁ t₂ ht₂ h₁ h₂
    have hzx : cubicalRadius (z - (Q t : Space d)) < (64 : ℝ) ^ j / 2 := by
      rw [S15.cubicalRadius_sub_comm]; exact hz
    have hz' : cubicalRadius (z - x') < (64 : ℝ) ^ j := by
      have := S15.cubicalRadius_sub_le z (Q t : Space d) x'
      linarith
    have hspan := hgoodj L Q hgeo hunit hcap hclear hsep0' hsepL' z hz'
    have hmem : ∀ τ ∈ Icc 0 L, cubicalRadius ((Q τ : Space d) - z) ≤ 3 * (64 : ℝ) ^ j →
        τ ∈ S15.visitTimes (fun τ => (Q τ : Space d)) L
          (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ j)) := by
      intro τ hτ hτz
      refine ⟨hτ, fun i => ?_⟩
      have h1 := abs_apply_le_cubicalRadius ((Q τ : Space d) - x') i
      have h2 := S15.cubicalRadius_sub_le (Q τ : Space d) z x'
      simp only [PiLp.sub_apply] at h1
      linarith
    have hle := S15.sub_le_visitSpan (hmem t₁ ht₁ h₁) (hmem t₂ ht₂ h₂)
    linarith
  calc 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard
      ≤ 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ ChainGoodLevel A s AH Lcap ρ R sR x' j}.ncard :=
        Nat.mul_le_mul_left _ (Set.ncard_le_ncard hsub (hWfin.subset fun j hj => hj.1))
    _ ≤ _ := hgood x' hx'g

/-- The grid point `δg · m`. -/
def gridPt {d : ℕ} (δg : ℝ) (m : Fin d → ℤ) : Space d := WithLp.toLp 2 (fun i => δg * (m i : ℝ))

/-- Rounding to the `δg`-grid covers `K_{0,R}` with indices bounded by `M`. -/
theorem exists_gridPt_near {d : ℕ} {δg R : ℝ} (hδg : 0 < δg) (M : ℕ) (hM : 4 * R / δg + 1 ≤ M)
    {x : Space d} (hx : x ∈ cappedConstraint (0 : Space d) R) :
    ∃ m ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) M),
      cubicalRadius (x - gridPt δg m) ≤ δg := by
  have hx4 : cubicalRadius x ≤ 4 * R := by simpa using hx.2
  refine ⟨fun i => round (x i / δg), ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hr := abs_sub_round (x i / δg)
    have hxi : |x i| ≤ 4 * R := (abs_apply_le_cubicalRadius x i).trans (by simpa using hx4)
    have hy : |x i / δg| ≤ 4 * R / δg := by
      rw [abs_div, abs_of_pos hδg]; exact div_le_div_of_nonneg_right hxi hδg.le
    have hround : |(round (x i / δg) : ℝ)| ≤ (M : ℝ) := by
      have := abs_sub_abs_le_abs_sub (round (x i / δg) : ℝ) (x i / δg)
      rw [abs_sub_comm] at hr
      linarith
    have h1 := abs_le.mp hround
    constructor
    · have : (-(M : ℝ)) ≤ (round (x i / δg) : ℝ) := h1.1
      exact_mod_cast this
    · have : (round (x i / δg) : ℝ) ≤ (M : ℝ) := h1.2
      exact_mod_cast this
  · unfold cubicalRadius
    refine (pi_norm_le_iff_of_nonneg hδg.le).mpr fun i => ?_
    have hr := abs_sub_round (x i / δg)
    have heq : (x - gridPt δg fun i => round (x i / δg)) i = δg * (x i / δg - round (x i / δg)) := by
      simp only [gridPt, PiLp.sub_apply]
      field_simp
    rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos hδg]
    nlinarith [abs_nonneg (x i / δg - round (x i / δg))]

/-- `ε⁻¹ ≤ 64^{|Win(ε,R)| + 1}`. -/
theorem inv_le_exp_scaleWin {ε R : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 64) (hR : 0 < R) :
    ε⁻¹ ≤ Real.exp (((HigherDimLQGMetric.scaleWin ε R).ncard + 1) * Real.log 64) := by
  have hcount := HigherDimLQGMetric.s4c_scaleWin_count hε hε1 hR
  have hlog : Real.logb 64 ε⁻¹ ≤ (HigherDimLQGMetric.scaleWin ε R).ncard + 1 := by linarith
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 64) (inv_pos.mpr hε)).mp hlog
  rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 64), mul_comm] at h

/-- **Lemma 13.14 in SV-18.5's capped form from the per-centre chain statements.** -/
theorem s18CappedSpanEnvelope_of_chainDensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ)
    (h : ChainSpanDensityInput P A s AH) : S18CappedSpanEnvelopeInput P A s AH := by
  classical
  intro Lcap ρ hρ
  set c0 : ℝ := min (1 / 2) (ρ / (2 * (Real.sqrt d + 1))) with hc0def
  have hc0 : 0 < c0 := lt_min (by norm_num) (div_pos hρ (by positivity))
  set K₁ : ℝ := 8 / c0 + 5 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set B : ℝ := 2 * d * Real.log 64 + 1 with hB
  obtain ⟨Cc, hCc⟩ := h Lcap ρ hρ
  refine ⟨K₁ ^ d * Real.exp (2 * d * Real.log 64) * max Cc 0, 1, one_pos,
    fun R hR ε hε hε1 => ?_⟩
  set δg : ℝ := ε ^ 2 * R * c0 with hδgdef
  have hδg : 0 < δg := by positivity
  set M : ℕ := ⌈4 * R / δg⌉₊ + 1 with hMdef
  have hM : 4 * R / δg + 1 ≤ (M : ℝ) := by
    rw [hMdef]; push_cast; linarith [Nat.le_ceil (4 * R / δg)]
  set G := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) M) with hG
  set N := (HigherDimLQGMetric.scaleWin ε R).ncard with hN
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hδgr : δg ≤ ε ^ 2 * R / 2 := by
    have : c0 ≤ 1 / 2 := min_le_left _ _
    rw [hδgdef]; nlinarith [mul_pos (pow_pos hε 2) hR]
  have hδgρ : Real.sqrt d * δg ≤ ρ * R / 2 := by
    have hc : c0 ≤ ρ / (2 * (Real.sqrt d + 1)) := min_le_right _ _
    have hs : Real.sqrt d * c0 ≤ ρ / 2 := by
      calc Real.sqrt d * c0 ≤ (Real.sqrt d + 1) * (ρ / (2 * (Real.sqrt d + 1))) :=
            mul_le_mul (by linarith) hc hc0.le (by positivity)
        _ = ρ / 2 := by field_simp
    have hεR : ε ^ 2 * R ≤ R := by nlinarith
    calc Real.sqrt d * δg = (Real.sqrt d * c0) * (ε ^ 2 * R) := by rw [hδgdef]; ring
      _ ≤ ρ / 2 * R := mul_le_mul hs hεR (by positivity) (by positivity)
      _ = ρ * R / 2 := by ring
  -- the bad event lies in the union over the grid
  have hsub : {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)} ⊆
      ⋃ m ∈ G, {ω | ¬ 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ ChainGoodLevel (A ω) (fun r z => s r z ω) AH Lcap ρ R (s R 0 ω) (gridPt δg m) j}.ncard ≤
            (HigherDimLQGMetric.scaleWin ε R).ncard} := by
    intro ω hω
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
    apply hω
    refine cappedSpanEvent_of_chains hR hε hδgr hδgρ (gridPt δg '' (G : Set (Fin d → ℤ)))
      (fun x hx => ?_) ?_
    · obtain ⟨m, hmG, hm⟩ := exists_gridPt_near hδg M hM hx
      exact ⟨gridPt δg m, ⟨m, hmG, rfl⟩, hm⟩
    · rintro _ ⟨m, hmG, rfl⟩
      exact hnot m hmG
  -- the cardinality of the grid
  have hcard : (G.card : ℝ) ≤ K₁ ^ d * Real.exp (2 * d * ((N + 1) * Real.log 64)) := by
    have hG1 : G.card = (2 * M + 1) ^ d := by
      rw [hG, Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    have h2M : ((2 * M + 1 : ℕ) : ℝ) ≤ K₁ * (ε⁻¹) ^ 2 := by
      have hM2 : (M : ℝ) ≤ 4 * R / δg + 2 := by
        rw [hMdef]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * R / δg by positivity)]
      have hRδ : 4 * R / δg = 4 / c0 * (ε⁻¹) ^ 2 := by
        rw [hδgdef]; field_simp
      have hε1' : 1 ≤ (ε⁻¹) ^ 2 := by
        have : 1 ≤ ε⁻¹ := by rw [one_le_inv₀ hε]; linarith
        nlinarith
      push_cast
      rw [hRδ] at hM2
      have hexp : K₁ * ε⁻¹ ^ 2 = 2 * (4 / c0 * ε⁻¹ ^ 2) + 5 * ε⁻¹ ^ 2 := by rw [hK₁]; ring
      rw [hexp]
      linarith
    have hinv := inv_le_exp_scaleWin hε hε1 hR
    have hpow : ((ε⁻¹) ^ 2) ^ d ≤ Real.exp (2 * d * ((N + 1) * Real.log 64)) := by
      have h1 : (ε⁻¹) ^ 2 ≤ Real.exp ((N + 1) * Real.log 64) ^ 2 :=
        pow_le_pow_left₀ (inv_pos.mpr hε).le hinv 2
      have h2 := pow_le_pow_left₀ (by positivity) h1 d
      calc ((ε⁻¹) ^ 2) ^ d ≤ (Real.exp ((N + 1) * Real.log 64) ^ 2) ^ d := h2
        _ = Real.exp (2 * d * ((N + 1) * Real.log 64)) := by
            rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hG1]
    push_cast
    calc ((2 * (M : ℝ) + 1)) ^ d ≤ (K₁ * (ε⁻¹) ^ 2) ^ d :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2M) d
      _ = K₁ ^ d * ((ε⁻¹) ^ 2) ^ d := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (pow_nonneg hK₁0 d)
  calc P {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)}
      ≤ P (⋃ m ∈ G, _) := measure_mono hsub
    _ ≤ ∑ m ∈ G, P _ := measure_biUnion_finset_le G _
    _ ≤ ∑ m ∈ G, ENNReal.ofReal (max Cc 0 * Real.exp (-B * N)) := by
        refine Finset.sum_le_sum fun m _ => (hCc R hR ε hε hε1 (gridPt δg m)).trans ?_
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le)
    _ = ENNReal.ofReal (G.card * (max Cc 0 * Real.exp (-B * N))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (K₁ ^ d * Real.exp (2 * d * Real.log 64) * max Cc 0 *
          Real.exp (-1 * N)) := by
        apply ENNReal.ofReal_le_ofReal
        have hX : 0 ≤ max Cc 0 * Real.exp (-B * N) :=
          mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
        calc (G.card : ℝ) * (max Cc 0 * Real.exp (-B * N))
            ≤ K₁ ^ d * Real.exp (2 * d * ((N + 1) * Real.log 64)) *
                (max Cc 0 * Real.exp (-B * N)) := mul_le_mul_of_nonneg_right hcard hX
          _ = K₁ ^ d * Real.exp (2 * d * Real.log 64) * max Cc 0 * Real.exp (-1 * N) := by
              rw [hB]
              have : Real.exp (2 * d * ((N + 1) * Real.log 64)) *
                  Real.exp (-(2 * d * Real.log 64 + 1) * N) =
                  Real.exp (2 * d * Real.log 64) * Real.exp (-1 * N) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc K₁ ^ d * Real.exp (2 * d * ((N + 1) * Real.log 64)) *
                    (max Cc 0 * Real.exp (-(2 * d * Real.log 64 + 1) * N))
                  = K₁ ^ d * max Cc 0 * (Real.exp (2 * d * ((N + 1) * Real.log 64)) *
                    Real.exp (-(2 * d * Real.log 64 + 1) * N)) := by ring
                _ = _ := by rw [this]; ring

end PositiveQMetric

#print axioms PositiveQMetric.cappedSpanEvent_of_chains
#print axioms PositiveQMetric.exists_gridPt_near
#print axioms PositiveQMetric.inv_le_exp_scaleWin
#print axioms PositiveQMetric.s18CappedSpanEnvelope_of_chainDensity
