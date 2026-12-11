import PositiveQMetric.S13.FineLabels
import PositiveQMetric.S13.GoodShell
import PositiveQMetric.S13.EscapeLaw
import PositiveQMetric.S13.B_Inputs
import PositiveQMetric.Prelim.E23SparseExponential
import Mathlib.Data.Fintype.Pi

/-!
# A good microscopic shell in every macroscopic crossing: the probabilistic bound

Blueprint SV-13.13, paper Lemma 13.2, text lines 2825–2836:
"Choose a small lower threshold `a > 0` so the probability of a bad site is
below a finite-range Peierls threshold. [...] the probability that a bad
component has macroscopic diameter is at most `C 2^{dm} e^{-c 2^m}`. Outside
this event every macroscopic crossing traverses a good microscopic shell. On a
fixed larger cube `W`, `X_1(0) ≥ a 2^{-mξQ} exp{ξ inf_W H_m}`."

Here the fine field at depth `m` is the actual unpinned fine version `F s_m`
below `s_m = 2^{-m}` and `G s_m` is the whole smooth correction, including the
pinning scalar, so that `h = F s_m + G s_m` (named input `FineDecompositionInput`).
Only sites in a fixed enlargement of the macroscopic cube are inspected; all
other sites are declared good. The exceptional event contains the null set on
which the base geometry or Weyl relations fail, so the lower bound holds at
every outcome outside it. The conclusion is exactly the predicate
`SV13_13Input` consumed by the SV-13.14 proof in `B_14.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc

namespace PositiveQMetric.S13

local instance (p : Assembly.Parameters) : NeZero p.d := ⟨by have := p.dimension; omega⟩

/-- The microscopic scale `2^{-m}` of depth `m`. -/
def depthScale (m : ℕ) : Scale := ⟨(2 : ℝ) ^ (-(m : ℝ)), Real.rpow_pos_of_pos two_pos _⟩

theorem depthScale_le_one (m : ℕ) : (depthScale m).1 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)

theorem inv_depthScale (m : ℕ) : ((depthScale m).1)⁻¹ = (2 : ℝ) ^ m := by
  change ((2 : ℝ) ^ (-(m : ℝ)))⁻¹ = _
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, Real.rpow_natCast]

/-- The actual compact infimum `inf_W f` of a continuous function. -/
def compactInf {d : ℕ} (f : C(Space d, ℝ)) (W : Set (Space d)) : ℝ := sInf (f '' W)

theorem compactInf_le {d : ℕ} (f : C(Space d, ℝ)) {W : Set (Space d)} (hW : IsCompact W)
    {x : Space d} (hx : x ∈ W) : compactInf f W ≤ f x :=
  csInf_le (hW.image f.continuous).bddBelow ⟨x, hx, rfl⟩

/-- The inspected sites of depth `m` for the outer radius `b`. -/
def inspected (d : ℕ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

theorem inspected_card (d N : ℕ) : (inspected d N).card = (2 * N + 1) ^ d := by
  simp only [inspected, Fintype.card_piFinset, Int.card_Icc]
  have he : (N : ℤ) + 1 + N = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [sub_neg_eq_add, he, Int.toNat_natCast, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Numerical form of the Peierls bound: `2|A| e^{-c' (D+1)} ≤ C 2^{dm} e^{-c 2^m}`. -/
theorem goodShell_numeric (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (m : ℕ)
    (hm : 8 ≤ (b - a) * (2 : ℝ) ^ m) :
    2 * (((2 * ⌈b * (2 : ℝ) ^ m⌉₊ + 1) ^ d : ℕ) : ℝ) *
        Real.exp (-(Real.log 2 / 4) * ((⌊(b - a) * (2 : ℝ) ^ m⌋₊ - 8 + 1 : ℕ) : ℝ)) ≤
      8 * (2 * b + 3) ^ d * (2 : ℝ) ^ (d * m) *
        Real.exp (-(Real.log 2 / 4 * (b - a)) * (2 : ℝ) ^ m) := by
  set T : ℝ := (2 : ℝ) ^ m with hT
  have hT1 : 1 ≤ T := one_le_pow₀ one_le_two
  have hb : 0 < b := ha.trans hab
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hceil : (⌈b * T⌉₊ : ℝ) ≤ b * T + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hbase : ((2 * ⌈b * T⌉₊ + 1 : ℕ) : ℝ) ≤ (2 * b + 3) * T := by
    push_cast
    nlinarith
  have hcard : (((2 * ⌈b * T⌉₊ + 1) ^ d : ℕ) : ℝ) ≤ (2 * b + 3) ^ d * (2 : ℝ) ^ (d * m) := by
    rw [Nat.cast_pow, pow_mul', ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbase d
  have h8 : 8 ≤ ⌊(b - a) * T⌋₊ := Nat.le_floor (by exact_mod_cast hm)
  have hfl : (b - a) * T - 1 < (⌊(b - a) * T⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((b - a) * T)
    linarith
  have hK : (b - a) * T - 8 ≤ ((⌊(b - a) * T⌋₊ - 8 + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub h8]
    push_cast
    linarith
  have hexp : Real.exp (-(Real.log 2 / 4) * ((⌊(b - a) * T⌋₊ - 8 + 1 : ℕ) : ℝ)) ≤
      4 * Real.exp (-(Real.log 2 / 4 * (b - a)) * T) := by
    have h4 : Real.exp (2 * Real.log 2) = 4 := by
      rw [two_mul, Real.exp_add, Real.exp_log two_pos]; norm_num
    calc Real.exp (-(Real.log 2 / 4) * ((⌊(b - a) * T⌋₊ - 8 + 1 : ℕ) : ℝ))
        ≤ Real.exp (2 * Real.log 2 + -(Real.log 2 / 4 * (b - a)) * T) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ Real.log 2 / 4)]
      _ = 4 * Real.exp (-(Real.log 2 / 4 * (b - a)) * T) := by rw [Real.exp_add, h4]
  have hE : 0 ≤ Real.exp (-(Real.log 2 / 4) * ((⌊(b - a) * T⌋₊ - 8 + 1 : ℕ) : ℝ)) :=
    (Real.exp_pos _).le
  calc 2 * (((2 * ⌈b * T⌉₊ + 1) ^ d : ℕ) : ℝ) *
        Real.exp (-(Real.log 2 / 4) * ((⌊(b - a) * T⌋₊ - 8 + 1 : ℕ) : ℝ))
      ≤ 2 * ((2 * b + 3) ^ d * (2 : ℝ) ^ (d * m)) *
        (4 * Real.exp (-(Real.log 2 / 4 * (b - a)) * T)) := by
        gcongr
    _ = 8 * (2 * b + 3) ^ d * (2 : ℝ) ^ (d * m) *
        Real.exp (-(Real.log 2 / 4 * (b - a)) * T) := by ring

/-- SV-13.13: for every macroscopic template `0 < a < b`, outside an event of
probability at most `C 2^{dm} exp(-c 2^m)` (for all `m ≥ m₀`), the unit crossing
satisfies `X_1(0) ≥ a₀ 2^{-mξQ} exp(ξ inf_W G_m)` with `W` the closed cube of
radius `b + 2` and `G_m` the whole smooth correction at depth `m`. -/
theorem goodShell_lowerBound (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (hW : IsWhiteNoise P W) (K : NoiseKernel p.d)
    (h : Ω → Distribution p.d) (hh : IsNormalizedLGF h P)
    (F : Scale → Ω → Distribution p.d) (hF : ∀ s, IsFineVersion P W K s (F s))
    (G : Scale → Ω → C(Space p.d, ℝ)) (hdec : FineDecompositionInput P h F G)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    SV13_13Input P (fun ω => cross (D (h ω)).toExtMetric 0 a b) p.d p.ξ.1 Q
      (fun m ω => compactInf (G (depthScale m) ω) (cbox 0 (b + 2))) := by
  classical
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hd1 : 1 ≤ p.d := by omega
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hb : 0 < b := ha.trans hab
  let μ := normLGFLaw p.d
  let := (normLGFLaw_spec_holds p.d hd).1
  have hbase := (normLGFLaw_spec_holds p.d hd).2.1
  have hcov : ∀ r : Scale, ∀ᵐ g ∂μ, ∀ x y : Space p.d,
      D g (r.1 • x, r.1 • y) = D (addConst (affineComp r.1 0 g)
        (Q * Real.log r.1)) (x, y) := by
    intro r
    simpa only [id_eq, add_zero] using hc μ id hbase.1.isLGFPlusCont r 0
  have hmap : P.map h = μ := wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  have hplus : ∀ s, IsLGFPlusCont (F s) P := fine_isLGFPlusCont_of_decomposition P h hh.1 F
    (fun s => (hF s).measurable) G hdec
  -- the dependence range and the Peierls threshold
  obtain ⟨R₀, hprod⟩ := fine_labels_productBound p D hD hQ hc P W hW K h hh F hF G hdec
  set θ : ℝ≥0∞ := ((2 * (3 : ℝ≥0∞) ^ p.d)⁻¹) ^ ((R₀ + 1) ^ p.d) with hθ
  have hθtop : θ ≠ ⊤ := by
    apply ENNReal.pow_ne_top
    exact ENNReal.inv_ne_top.mpr (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num)))
  have hθpos : 0 < θ.toReal := by
    apply ENNReal.toReal_pos _ hθtop
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)))
  -- the threshold a₀ for the unit fine crossing
  have hZpos : ∀ᵐ ω ∂P, 0 < cross (D (F ⟨1, one_pos⟩ ω)).toExtMetric 0 1 2 :=
    (ae_cross_pos_finite p D hD P (F ⟨1, one_pos⟩) (hplus _) 0 one_pos one_lt_two).mono
      fun ω hω => hω.1
  obtain ⟨a₀, ha₀, hPa₀⟩ := exists_pos_lower_threshold P
    ((measurable_cross_rule p D hD.borel 0 1 2).comp (hF ⟨1, one_pos⟩).measurable) hZpos hθpos
  rw [ENNReal.ofReal_toReal hθtop] at hPa₀
  -- one event for all depths
  let W₀ : Set (Space p.d) := cbox 0 (b + 2)
  have hW₀ : IsCompact W₀ := HigherDimLQGMetric.DGZ.isCompact_cbox 0 (b + 2)
  have hgeo := ae_comp_of_map_eq hh.1.measurable.aemeasurable hmap
    (ae_strong_geometry p D hD hQ hcov)
  let good : Ω → Prop := fun ω => (D (h ω)).toExtMetric.IsLength ∧
      Continuous (D (h ω)).toExtMetric.val ∧
      ∀ m : ℕ, h ω = addFun (F (depthScale m) ω) (G (depthScale m) ω) ∧
        (∀ f : C(Space p.d, ℝ), ∀ x y, D (addFun (F (depthScale m) ω) f) (x, y) =
          (D (F (depthScale m) ω)).toExtMetric.weightedDistOn
            (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)) ∧
        (∀ f : C(Space p.d, ℝ), ∀ x y, D (addFun (h ω) f) (x, y) =
          (D (h ω)).toExtMetric.weightedDistOn
            (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
  have hgood : ∀ᵐ ω ∂P, good ω := by
    have hdecm : ∀ᵐ ω ∂P, ∀ m : ℕ,
        h ω = addFun (F (depthScale m) ω) (G (depthScale m) ω) :=
      ae_all_iff.mpr fun m => (hdec (depthScale m)).2
    have hwm : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ f : C(Space p.d, ℝ), ∀ x y,
        D (addFun (F (depthScale m) ω) f) (x, y) =
          (D (F (depthScale m) ω)).toExtMetric.weightedDistOn
            (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y) :=
      ae_all_iff.mpr fun m => hD.weyl P (F (depthScale m)) (hplus _)
    filter_upwards [hD.length P h hh.1.isLGFPlusCont, hgeo, hdecm, hwm,
      hD.weyl P h hh.1.isLGFPlusCont] with ω hL hg hdc hw hwh
    refine ⟨hL, ?_, fun m => ⟨hdc m, hw m, hwh⟩⟩
    apply (D (h ω)).continuous_val_of_bounded_balls
    intro x
    refine (hg.2.1 x 1 ENNReal.one_lt_top).subset fun y hy => ?_
    change D (h ω) (x, y) ≤ 1
    exact (le_of_eq ((D (h ω)).toExtMetric.comm x y)).trans hy
  obtain ⟨N₀, hN₀, hN₀m, hN₀0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  -- the constants
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, 8 ≤ (b - a) * (2 : ℝ) ^ m₀ := by
    obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (8 / (b - a)) one_lt_two
    exact ⟨m₀, by rw [div_lt_iff₀ (by linarith)] at hm₀; linarith⟩
  refine ⟨a₀, Real.log 2 / 4 * (b - a), 8 * (2 * b + 3) ^ p.d,
    ha₀, by have := Real.log_pos one_lt_two; positivity, by positivity, m₀, ?_⟩
  -- the exceptional events
  let sm : ℕ → Scale := depthScale
  let A : ℕ → Finset (Fin p.d → ℤ) := fun m => inspected p.d ⌈b * (2 : ℝ) ^ m⌉₊
  let t : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (a₀ * (sm m).1 ^ (p.ξ.1 * Q))
  let bad : ℕ → (Fin p.d → ℤ) → Set Ω := fun m u => if u ∈ A m then
    {ω | cross (D (F (sm m) ω)).toExtMetric (latPt (sm m).1 u) (sm m).1 (2 * (sm m).1) <
      t m} else ∅
  let Dl : ℕ → ℕ := fun m => ⌊(b - a) * (2 : ℝ) ^ m⌋₊ - 8
  let PE : ℕ → Set Ω := fun m => {ω | ∃ S : Set (Fin p.d → ℤ), ConnIn S SAdj ∧
    (∀ y ∈ S, ω ∈ bad m y) ∧ (∃ z ∈ S, z ∈ A m) ∧
    ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf (((Dl m + 1 : ℕ) : ℤ) - 1) y y'}
  refine ⟨fun m => PE m ∪ N₀, fun m hm => ⟨?_, ?_⟩⟩
  · -- probability of the exceptional event
    have hmarg : ∀ u, P (bad m u) ≤ θ := by
      intro u
      by_cases hu : u ∈ A m
      · simp only [bad, hu, ↓reduceIte]
        have hlaw := normalized_fine_cross_identDistrib p D hD Q hc P W hW K h hh F hF G hdec
          (sm m) (latPt (sm m).1 u) 1 2
        have hs0 : (0 : ℝ) < (sm m).1 ^ (p.ξ.1 * Q) := Real.rpow_pos_of_pos (sm m).2 _
        have hset : {ω | cross (D (F (sm m) ω)).toExtMetric (latPt (sm m).1 u) (sm m).1
            (2 * (sm m).1) < t m} =
            (fun ω => cross (D (F (sm m) ω)).toExtMetric (latPt (sm m).1 u) (1 * (sm m).1)
              (2 * (sm m).1) / ENNReal.ofReal ((sm m).1 ^ (p.ξ.1 * Q))) ⁻¹'
              Iio (ENNReal.ofReal a₀) := by
          ext ω
          simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iio, one_mul, t]
          rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hs0).ne')
            (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul ha₀.le]
        rw [hset, hlaw.measure_mem_eq measurableSet_Iio]
        refine (measure_mono ?_).trans hPa₀
        intro ω hω
        have hω' : cross (D (F ⟨1, one_pos⟩ ω)).toExtMetric 0 1 2 < ENNReal.ofReal a₀ := hω
        exact le_of_lt hω'
      · simp only [bad, hu, ↓reduceIte, measure_empty, zero_le]
    have hpe := e23_sparse_bad_sites_exponential P (bad m) R₀
      (by simpa only [bad, sm] using hprod (sm m) (t m) (A m)) hmarg (A m) (Dl m + 1)
    have hN₀P : P N₀ = 0 := hN₀0
    calc P (PE m ∪ N₀) ≤ P (PE m) + P N₀ := measure_union_le _ _
      _ = P (PE m) := by rw [hN₀P, add_zero]
      _ ≤ ENNReal.ofReal (2 * ((A m).card : ℝ) *
            Real.exp (-(Real.log 2 / 4) * ((Dl m + 1 : ℕ) : ℝ))) := hpe
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hmm : 8 ≤ (b - a) * (2 : ℝ) ^ m :=
          hm₀.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hm)
            (by linarith))
        have hnum := goodShell_numeric p.d ha hab m hmm
        simp only [A, inspected_card, Dl] at hnum ⊢
        refine hnum.trans_eq ?_
        ring_nf
  · -- the deterministic implication outside the exceptional event
    intro ω hω
    have hωPE : ω ∉ PE m := fun h' => hω (Or.inl h')
    have hωgood : ω ∉ N₀ := fun h' => hω (Or.inr h')
    have hpω : good ω := by
      by_contra hn
      exact hωgood (hN₀ hn)
    obtain ⟨hL, hval, hrel⟩ := hpω
    obtain ⟨hdc, hwF, hwh⟩ := hrel m
    set s := (sm m).1 with hs_def
    have hs : 0 < s := (sm m).2
    have hs1 : s ≤ 1 := depthScale_le_one m
    set Gm := G (sm m) ω
    -- the fine metric is a Weyl reweighting of the base metric
    have hFval : Continuous (D (F (sm m) ω)).toExtMetric.val := by
      have heq : ∀ x y, D (F (sm m) ω) (x, y) = (D (h ω)).toExtMetric.weightedDistOn
          (fun z => Real.exp (p.ξ.1 * (-Gm) z)) univ (x, y) := by
        intro x y
        have e : addFun (h ω) (-Gm) = F (sm m) ω := by rw [hdc]; exact addFun_neg _ _
        have := hwh (-Gm) x y
        rwa [e] at this
      exact continuous_val_of_weighted (D (h ω)) (D (F (sm m) ω)) hval _
        (Real.continuous_exp.comp (continuous_const.mul (-Gm).continuous))
        (fun _ => Real.exp_pos _) heq
    have hheq : ∀ x y, D (h ω) (x, y) = (D (F (sm m) ω)).toExtMetric.weightedDistOn
        (fun z => Real.exp (p.ξ.1 * Gm z)) univ (x, y) := by
      intro x y
      rw [hdc]
      exact hwF Gm x y
    set ginf := compactInf Gm W₀
    -- every inspected good site pays the coarse-weighted microscopic threshold
    let O : Set (Fin p.d → ℤ) := {u | ω ∉ bad m u}
    have hcont : ∀ {P' : ℝ → Space p.d}, (D (h ω)).toExtMetric.IsCurve P' 0 1 →
        (D (h ω)).toExtMetric.len P' 0 1 < ⊤ → ContinuousOn P' (Icc 0 1) :=
      fun hP _ => hval.comp_continuousOn hP.2
    have hDl : (Dl m : ℝ) * s + 8 * s ≤ b - a := by
      have hmm : 8 ≤ (b - a) * (2 : ℝ) ^ m :=
        hm₀.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hm) (by linarith))
      have h8 : 8 ≤ ⌊(b - a) * (2 : ℝ) ^ m⌋₊ := Nat.le_floor (by exact_mod_cast hmm)
      have hfl := Nat.floor_le (show 0 ≤ (b - a) * (2 : ℝ) ^ m by linarith)
      have hcast : (Dl m : ℝ) = (⌊(b - a) * (2 : ℝ) ^ m⌋₊ : ℝ) - 8 := by
        simp only [Dl]; rw [Nat.cast_sub h8]; norm_num
      have hsT : s * (2 : ℝ) ^ m = 1 := by
        rw [← inv_depthScale m]; exact mul_inv_cancel₀ hs.ne'
      rw [hcast]
      nlinarith
    have hdiam : ∀ C, IsClosedCluster O C → ∀ y ∈ C, ∀ y' ∈ C, WithinInf (Dl m : ℤ) y y' := by
      intro C hC y hy y' hy'
      by_contra hfar
      apply hωPE
      obtain ⟨⟨z, hz⟩, hCO, hconn, -⟩ := hC
      have hbadC : ∀ v ∈ C, ω ∈ bad m v := fun v hv => by
        have := hCO hv
        simpa [O] using this
      have hzA : z ∈ A m := by
        have := hbadC z hz
        by_contra hzA
        simp only [bad, hzA, ↓reduceIte, mem_empty_iff_false] at this
      refine ⟨C, hconn, hbadC, ⟨z, hz, hzA⟩, y, hy, y', hy', ?_⟩
      simpa using hfar
    have hopen : ∀ u ∈ O, (∀ i, s * |(u i : ℝ)| ≤ b) →
        ENNReal.ofReal (Real.exp (p.ξ.1 * ginf)) * t m ≤
          cross (D (h ω)).toExtMetric (latPt s u) s (2 * s) := by
      intro u hu hreg
      have huA : u ∈ A m := by
        simp only [A, inspected, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hi := hreg i
        have hsT : s * (2 : ℝ) ^ m = 1 := by
          rw [← inv_depthScale m]; exact mul_inv_cancel₀ hs.ne'
        have hab' : |(u i : ℝ)| ≤ b * (2 : ℝ) ^ m := by
          have : |(u i : ℝ)| = (s * |(u i : ℝ)|) * (2 : ℝ) ^ m := by
            rw [mul_comm s, mul_assoc, hsT, mul_one]
          rw [this]
          exact mul_le_mul_of_nonneg_right hi (by positivity)
        have hc' := Nat.le_ceil (b * (2 : ℝ) ^ m)
        have habs : |(u i : ℝ)| ≤ (⌈b * (2 : ℝ) ^ m⌉₊ : ℝ) := hab'.trans hc'
        rw [abs_le] at habs
        constructor
        · have : (-(⌈b * (2 : ℝ) ^ m⌉₊ : ℤ) : ℝ) ≤ (u i : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : (u i : ℝ) ≤ ((⌈b * (2 : ℝ) ^ m⌉₊ : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      have hgoodu : t m ≤ cross (D (F (sm m) ω)).toExtMetric (latPt s u) s (2 * s) := by
        have : ω ∉ bad m u := hu
        simp only [bad, huA, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at this
        exact this
      have hshell : cbox (latPt s u) (2 * s) \ obox (latPt s u) s ⊆ W₀ := by
        intro x hx i
        have h1 := hx.1 i
        have h2 : s * |(u i : ℝ)| ≤ b := hreg i
        have h3 : |(latPt s u) i| = s * |(u i : ℝ)| := by
          simp only [latPt, abs_mul, abs_of_pos hs]
        simp only [PiLp.zero_apply, sub_zero]
        calc |x i| ≤ |x i - (latPt s u) i| + |(latPt s u) i| := by
              have := abs_add_le (x i - (latPt s u) i) ((latPt s u) i)
              simpa using this
          _ ≤ 2 * s + b := by rw [h3]; linarith
          _ ≤ b + 2 := by linarith
      have hlow := weyl_cross_lower (D (F (sm m) ω)) (D (h ω)) hFval
        (fun z => Real.exp (p.ξ.1 * Gm z))
        (Real.continuous_exp.comp (continuous_const.mul Gm.continuous))
        (fun _ => Real.exp_pos _) hheq (latPt s u) (by linarith : s < 2 * s) W₀ hshell
        (Real.exp_pos (p.ξ.1 * ginf))
        (fun x hx => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (compactInf_le Gm hW₀ hx) hξ.le))
      exact le_trans (mul_le_mul' le_rfl hgoodu) hlow
    have hmain := le_cross_of_smallDiam hd1 (D (h ω)) hL hcont hs ha.le hdiam
      (by linarith [hDl]) hopen
    refine le_trans (le_of_eq ?_) hmain
    simp only [t]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hpow : s ^ (p.ξ.1 * Q) = (2 : ℝ) ^ (-(m : ℝ) * p.ξ.1 * Q) := by
      simp only [hs_def, sm, depthScale]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    rw [hpow]
    ring

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.goodShell_numeric
#print axioms PositiveQMetric.S13.goodShell_lowerBound
