import GMCTilings.Voronoi.SepCover
import GMCTilings.Poisson.Rain
import GMCTilings.Interfaces.Inputs

/-!
# Lemma 7.9: local geometry uniformly across intensities

Let `M` satisfy the mass bounds of Lemma 3.1 (`LocalMassBounds`, T7's (In2)) and let `W` be a Poisson process on `ℝ^d × ℝ` with intensity
`M ⊗ Leb` (T7's `Π`). With `S_m = nuclei (rainSlice m W)` (T7's `𝓡_m`):

* `ae_sepCover`: almost surely, for every `R ∈ ℕ`, there is `m_R` with `SepCover S_m R (m^{-p}) (2^{1+ζ} m^{-ζ})` for every real `m ≥ m_R`. These are
  (a), (b) of Lemma 7.9; (c), (e) are the deterministic consequences in `SepCover`.
* `ae_hasLocalGeometry`: along any `m_n → ∞`, the nuclei have `HasLocalGeometry`, with exponents independent of `R` ((d) of Lemma 7.9).
* `retainedTilingInput`: **the input `RetainedTilingInput` of block J** (bridges 1, 2 of ruling G9 under the rain).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk GMCTilings.Poisson

variable {d : ℕ}

/-- The mass bounds of Lemma 3.1 that Lemma 7.9 uses, for one measure: T7's (In2). -/
structure LocalMassBounds (M : Measure (Euc d)) (δ ℓ : ℝ) : Prop where
  upper : ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedBall (0 : Euc d) R, ∀ r : ℝ, 0 < r → r ≤ 1 →
    M (ball z r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - δ))
  lower : ∀ R : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall (0 : Euc d) R, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ENNReal.ofReal (c * r ^ ℓ) ≤ M (ball z r)

/-- The input `IsMassBounded` of block D gives the bounds of Lemma 7.9. -/
theorem _root_.GMCTilings.IsMassBounded.localMassBounds {M ν : Measure (Euc d)} (h : IsMassBounded M ν) :
    LocalMassBounds M (3 / 4) (2 * d + 1) := by
  refine ⟨fun R => ?_, fun R => ?_⟩
  · obtain ⟨C, c, hC, -, hb⟩ := h.bounds R
    exact ⟨C, hC, fun z hz r hr hr1 => (le_self_add).trans (hb z hz r hr hr1).1⟩
  · obtain ⟨C, c, -, hc, hb⟩ := h.bounds R
    refine ⟨c, hc, fun z hz r hr hr1 => ?_⟩
    have h1 := (hb z hz r hr hr1).2.1
    have e : r ^ ((2 : ℝ) * d + 1) = r ^ (2 * d + 1) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rwa [e]

/-- Finite atoms of a restriction: every set of positive mass inside `A` has an atom. -/
lemma exists_atom_of_ne_zero {N : Config (Euc d)} {A B : Set (Euc d)}
    (hpt : IsPointMeasure (N.restrict A : Config (Euc d))) (hBA : B ⊆ A) (hB : MeasurableSet B) (hne : N B ≠ 0) :
    ∃ x ∈ B, N {x} ≠ 0 := by
  obtain ⟨n, y, hy⟩ := hpt
  have h1 : (N.restrict A) B = N B := by rw [Measure.restrict_apply hB, inter_eq_left.2 hBA]
  rw [← h1, hy, Measure.finsetSum_apply] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hiB : y i ∈ B := by
    by_contra hcon
    apply hi
    rw [Measure.dirac_apply' _ hB]
    simp [hcon]
  refine ⟨y i, hiB, fun hzero => ?_⟩
  have h2 : (N.restrict A) {y i} = 0 := le_antisymm
    (by rw [Measure.restrict_apply (measurableSet_singleton _)]
        exact (measure_mono inter_subset_left).trans hzero.le) bot_le
  rw [hy, Measure.finsetSum_apply] at h2
  have h3 := (Finset.sum_eq_zero_iff.1 h2) i (Finset.mem_univ i)
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h3
  simp at h3

/-- The atoms of a point measure, in `A`, are finitely many. -/
lemma finite_nuclei_inter {N : Config (Euc d)} {A : Set (Euc d)}
    (hpt : IsPointMeasure (N.restrict A : Config (Euc d))) : (nuclei N ∩ A).Finite := by
  obtain ⟨n, y, hy⟩ := hpt
  refine (Set.finite_range y).subset fun x hx => ?_
  by_contra hcon
  apply hx.1
  have h1 : (N.restrict A) {x} = N {x} := by
    rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.2 (singleton_subset_iff.2 hx.2)]
  rw [← h1, hy, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  have : y i ∉ ({x} : Set (Euc d)) := fun h => hcon ⟨i, h⟩
  simp [this]

lemma nuclei_mono {N N' : Config (Euc d)} (h : N ≤ N') : nuclei N ⊆ nuclei N' := fun x hx hzero =>
  hx (le_antisymm ((Measure.le_iff'.1 h {x}).trans hzero.le) bot_le)

/-- `B^j exp(-c b^j)` is summable for `b > 1`. -/
lemma summable_pow_mul_exp_neg_pow {B b c : ℝ} (hB : 0 < B) (hb : 1 < b) (hc : 0 < c) :
    Summable fun j : ℕ => B ^ j * Real.exp (-(c * b ^ j)) := by
  have hb0 : 0 < b := by linarith
  -- choose `k` with `B ≤ b^k / 2`
  have hk : ∃ k : ℕ, 2 * B ≤ b ^ k := (tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop _ |>.exists
  obtain ⟨k, hk⟩ := hk
  have hbound : ∀ j : ℕ, B ^ j * Real.exp (-(c * b ^ j)) ≤ (k.factorial / c ^ k) * (1 / 2) ^ j := by
    intro j
    have hx : 0 ≤ c * b ^ j := by positivity
    have hexp : (c * b ^ j) ^ k / k.factorial ≤ Real.exp (c * b ^ j) := Real.pow_div_factorial_le_exp _ hx k
    have hpos : 0 < (c * b ^ j) ^ k := by positivity
    have hinv : Real.exp (-(c * b ^ j)) ≤ k.factorial / (c * b ^ j) ^ k := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      exact hexp
    have hratio : B ^ j / (b ^ j) ^ k ≤ (1 / 2) ^ j := by
      rw [← pow_mul, mul_comm j k, pow_mul, ← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ j
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc B ^ j * Real.exp (-(c * b ^ j)) ≤ B ^ j * (k.factorial / (c * b ^ j) ^ k) := by gcongr
      _ = (k.factorial / c ^ k) * (B ^ j / (b ^ j) ^ k) := by
          rw [mul_pow]
          field_simp
      _ ≤ _ := by gcongr
  refine Summable.of_nonneg_of_le (fun j => by positivity) hbound ?_
  exact (summable_geometric_two).mul_left _

variable {M : Measure (Euc d)} [IsLocallyFiniteMeasure M]

lemma measure_closedBall_ne_top (c : Euc d) (R : ℝ) : M (closedBall c R) ≠ ⊤ :=
  (isCompact_closedBall c R).measure_lt_top.ne

omit [IsLocallyFiniteMeasure M] in
lemma smul_measure_ne_top {m : ℝ} {A : Set (Euc d)} (hA : M A ≠ ⊤) : (ENNReal.ofReal m • M) A ≠ ⊤ := by
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA

/-- T7's event `𝓔_j` at scale `s`, for one Poisson process with intensity `m M`. -/
theorem measure_close_pair_le {L : Measure (Config (Euc d))} {m : ℝ} (hL : IsPoissonLaw (ENNReal.ofReal m • M) L) {R s C θ : ℝ}
    (hC : ∀ z ∈ closedBall (0 : Euc d) R, M (ball z s) ≤ ENNReal.ofReal (C * s ^ θ)) :
    L {N | ∃ x ∈ closedBall (0 : Euc d) R, ∃ y ∈ closedBall (0 : Euc d) R, x ≠ y ∧ (x, y) ∈ {p : Euc d × Euc d | dist p.1 p.2 < s} ∧
        N {x} ≠ 0 ∧ N {y} ≠ 0} ≤
      ENNReal.ofReal m * ENNReal.ofReal (C * s ^ θ) * (ENNReal.ofReal m * M (closedBall 0 R)) := by
  set K : Set (Euc d) := closedBall 0 R with hK
  have hKm : MeasurableSet K := measurableSet_closedBall
  have hR : MeasurableSet {p : Euc d × Euc d | dist p.1 p.2 < s} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hD : MeasurableSet (diagonal (Euc d)) := isClosed_diagonal.measurableSet
  refine (hL.measure_pair_le hKm (smul_measure_ne_top (measure_closedBall_ne_top 0 R)) hD hR).trans ?_
  set M' := ENNReal.ofReal m • M with hM'
  have hinner : ∀ x ∈ K, ∫⁻ y in K, ({p : Euc d × Euc d | dist p.1 p.2 < s} \ diagonal (Euc d)).indicator 1 (x, y) ∂M' ≤
      ENNReal.ofReal m * ENNReal.ofReal (C * s ^ θ) := by
    intro x hx
    calc ∫⁻ y in K, ({p : Euc d × Euc d | dist p.1 p.2 < s} \ diagonal (Euc d)).indicator 1 (x, y) ∂M'
        ≤ ∫⁻ y, (ball x s).indicator 1 y ∂M' := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
          by_cases hy : y ∈ ball x s
          · rw [indicator_of_mem hy]
            exact indicator_le_self' (fun _ _ => zero_le) _ |>.trans (by simp)
          · have : (x, y) ∉ {p : Euc d × Euc d | dist p.1 p.2 < s} \ diagonal (Euc d) := by
              rintro ⟨h1, -⟩
              apply hy
              rw [mem_ball, dist_comm]
              exact h1
            rw [indicator_of_notMem this]
            exact bot_le
      _ = M' (ball x s) := lintegral_indicator_one measurableSet_ball
      _ = ENNReal.ofReal m * M (ball x s) := by rw [hM', Measure.smul_apply, smul_eq_mul]
      _ ≤ _ := by gcongr; exact hC x hx
  calc ∫⁻ x in K, ∫⁻ y in K, ({p : Euc d × Euc d | dist p.1 p.2 < s} \ diagonal (Euc d)).indicator 1 (x, y) ∂M' ∂M'
      ≤ ∫⁻ _ in K, ENNReal.ofReal m * ENNReal.ofReal (C * s ^ θ) ∂M' := setLIntegral_mono' hKm hinner
    _ = ENNReal.ofReal m * ENNReal.ofReal (C * s ^ θ) * (M'.restrict K) univ := by rw [lintegral_const]
    _ = _ := by
      rw [Measure.restrict_apply_univ, hM', Measure.smul_apply, smul_eq_mul]

/-- T7's event `F_j`: a void ball among the finite net `T`. -/
theorem measure_void_le {L : Measure (Config (Euc d))} {m : ℝ} (hm : 0 ≤ m) (hL : IsPoissonLaw (ENNReal.ofReal m • M) L) {ε a : ℝ}
    (T : Finset (Euc d)) (ha : ∀ z ∈ T, ENNReal.ofReal a ≤ M (ball z ε)) :
    L {N | ∃ z ∈ T, N (ball z ε) = 0} ≤ T.card * ENNReal.ofReal (Real.exp (-(m * a))) := by
  have hset : {N : Config (Euc d) | ∃ z ∈ T, N (ball z ε) = 0} ⊆ ⋃ z ∈ T, {N | N (ball z ε) = 0} := by
    rintro N ⟨z, hz, hN⟩
    exact mem_iUnion₂.2 ⟨z, hz, hN⟩
  refine (measure_mono hset).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
  have hfin : M (ball z ε) ≠ ⊤ := measure_ball_lt_top.ne
  rw [hL.void measurableSet_ball (smul_measure_ne_top hfin)]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm]
  have h1 : a ≤ (M (ball z ε)).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).1 (ha z hz)
  have := mul_le_mul_of_nonneg_left h1 hm
  linarith


section Assembly

variable {δ ℓ p ζ : ℝ}

/-- The almost sure events behind (a), (b): Borel–Cantelli along dyadic intensities. -/
theorem ae_dyadic_events {L : Measure (Config (Euc d × ℝ))} (hL : IsPoissonLaw (rainIntensity M) L) (hM : LocalMassBounds M δ ℓ)
    (hp : 0 < p) (hpθ : 2 < p * ((d : ℝ) - δ)) (hζ : 0 < ζ) (hζℓ : ζ * ℓ < 1) :
    ∀ᵐ W ∂L, ∀ R : ℕ,
      (∀ᶠ j : ℕ in atTop, ∀ x y : Euc d, ‖x‖ ≤ R + 3 → ‖y‖ ≤ R + 3 → x ≠ y → rainSlice ((2 : ℝ) ^ (j + 1)) W {x} ≠ 0 →
        rainSlice ((2 : ℝ) ^ (j + 1)) W {y} ≠ 0 → (((2 : ℝ) ^ (-p)) ^ j) ≤ ‖x - y‖) ∧
      (∀ᶠ j : ℕ in atTop, ∀ y : Euc d, ‖y‖ ≤ R + 2 → ∃ z : Euc d, ‖z‖ ≤ R + 2 ∧ dist y z ≤ ((2 : ℝ) ^ (-ζ)) ^ j ∧
        rainSlice ((2 : ℝ) ^ j) W (ball z (((2 : ℝ) ^ (-ζ)) ^ j)) ≠ 0) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  set θ : ℝ := (d : ℝ) - δ with hθ
  set q : ℝ := (2 : ℝ) ^ (-p) with hq
  set e : ℝ := (2 : ℝ) ^ (-ζ) with he
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
  have he0 : 0 < e := by positivity
  have he1 : e < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
  refine ae_all_iff.2 fun R => Filter.Eventually.and ?_ ?_
  · -- the pair event
    obtain ⟨C, hC0, hC⟩ := hM.upper ((R : ℝ) + 3)
    set K : Set (Euc d) := closedBall 0 ((R : ℝ) + 3) with hK
    let Bad : ℕ → Set (Config (Euc d)) := fun j => {N | ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ (x, y) ∈ {p' : Euc d × Euc d | dist p'.1 p'.2 < q ^ j} ∧
        N {x} ≠ 0 ∧ N {y} ≠ 0}
    have hbound : ∀ j, L (rainSlice ((2 : ℝ) ^ (j + 1)) ⁻¹' Bad j) ≤ ENNReal.ofReal (4 * C * (4 * q ^ θ) ^ j) * M K := by
      intro j
      have hLj := hL.rainSlice ((2 : ℝ) ^ (j + 1))
      have hsj : 0 < q ^ j := by positivity
      have hsj1 : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have h1 := measure_close_pair_le (R := (R : ℝ) + 3) (s := q ^ j) (C := C) (θ := θ) hLj
        fun z hz => hC z hz _ hsj hsj1
      refine (Measure.le_map_apply (measurable_rainSlice _).aemeasurable _).trans (h1.trans (le_of_eq ?_))
      have hval : (2 : ℝ) ^ (j + 1) * (C * (q ^ j) ^ θ) * (2 : ℝ) ^ (j + 1) = 4 * C * (4 * q ^ θ) ^ j := by
        have hrp : (q ^ j) ^ θ = (q ^ θ) ^ j := by
          rw [← Real.rpow_natCast q j, ← Real.rpow_mul hq0.le, mul_comm, Real.rpow_mul hq0.le, Real.rpow_natCast]
        rw [hrp, mul_pow, pow_succ, (by norm_num : (4 : ℝ) = 2 ^ 2), ← pow_mul, mul_comm 2 j, pow_mul]
        ring
      rw [← hval, ENNReal.ofReal_mul (p := (2 : ℝ) ^ (j + 1) * (C * (q ^ j) ^ θ)) (by positivity),
        ENNReal.ofReal_mul (p := (2 : ℝ) ^ (j + 1)) (by positivity), ← mul_assoc]
    have hr0 : 0 < 4 * q ^ θ := by positivity
    have hr1 : 4 * q ^ θ < 1 := by
      have e1 : q ^ θ = (2 : ℝ) ^ (-(p * θ)) := by
        rw [hq, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      have e2 : (2 : ℝ) ^ (-(p * θ)) < (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h2 (by linarith)
      have e3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num)]
        norm_num
      rw [e1]
      calc 4 * (2 : ℝ) ^ (-(p * θ)) < 4 * (2 : ℝ) ^ (-2 : ℝ) := mul_lt_mul_of_pos_left e2 (by norm_num)
        _ = 1 := by rw [e3]; norm_num
    have hsum : ∑' j, L (rainSlice ((2 : ℝ) ^ (j + 1)) ⁻¹' Bad j) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_ne_top ?_ (measure_closedBall_ne_top _ _)
      exact ((summable_geometric_of_lt_one hr0.le hr1).mul_left _).tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with W hW
    filter_upwards [hW] with j hj x y hx hy hxy hxN hyN
    by_contra hlt
    rw [not_le] at hlt
    exact hj ⟨x, by simpa [hK] using hx, y, by simpa [hK] using hy, hxy, by simpa [dist_eq_norm] using hlt, hxN, hyN⟩
  · -- the void event
    obtain ⟨c, hc0, hc⟩ := hM.lower ((R : ℝ) + 2)
    have hnet : ∀ j : ℕ, ∃ T : Finset (Euc d), (T : Set (Euc d)) ⊆ closedBall 0 ((R : ℝ) + 2) ∧
        (T.card : ℝ) ≤ (2 * ((R : ℝ) + 2 + 1) / e ^ j) ^ d ∧ ∀ y ∈ closedBall (0 : Euc d) ((R : ℝ) + 2), ∃ z ∈ T, dist y z ≤ e ^ j :=
      fun j => exists_net (by positivity) (by positivity) (pow_le_one₀ he0.le he1.le)
    choose T hT hTcard hTnet using hnet
    set b : ℝ := 2 * e ^ ℓ with hb
    have hb1 : 1 < b := by
      have e1 : e ^ ℓ = (2 : ℝ) ^ (-(ζ * ℓ)) := by
        rw [he, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      have e2 : b = (2 : ℝ) ^ (1 - ζ * ℓ) := by
        rw [hb, e1, Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_one, div_eq_mul_inv]
      rw [e2]
      exact Real.one_lt_rpow h2 (by linarith)
    set A : ℝ := 2 * ((R : ℝ) + 2 + 1) with hA
    have hA0 : 0 < A := by positivity
    set B : ℝ := (1 / e) ^ d with hB
    have hB0 : 0 < B := by positivity
    let Bad : ℕ → Set (Config (Euc d)) := fun j => {N | ∃ z ∈ T j, N (ball z (e ^ j)) = 0}
    have hbound : ∀ j, L (rainSlice ((2 : ℝ) ^ j) ⁻¹' Bad j) ≤ ENNReal.ofReal (A ^ d * (B ^ j * Real.exp (-(c * b ^ j)))) := by
      intro j
      have hLj := hL.rainSlice ((2 : ℝ) ^ j)
      have hej : 0 < e ^ j := by positivity
      have hej1 : e ^ j ≤ 1 := pow_le_one₀ he0.le he1.le
      have h1 := measure_void_le (m := (2 : ℝ) ^ j) (by positivity) hLj (ε := e ^ j) (a := c * (e ^ j) ^ ℓ) (T j)
        fun z hz => hc z (hT j hz) _ hej hej1
      refine (Measure.le_map_apply (measurable_rainSlice _).aemeasurable _).trans (h1.trans ?_)
      have hexp : (2 : ℝ) ^ j * (c * (e ^ j) ^ ℓ) = c * b ^ j := by
        have hrp : (e ^ j) ^ ℓ = (e ^ ℓ) ^ j := by
          rw [← Real.rpow_natCast e j, ← Real.rpow_mul he0.le, mul_comm, Real.rpow_mul he0.le, Real.rpow_natCast]
        rw [hrp, hb, mul_pow]
        ring
      rw [hexp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : (T j).card ≤ A ^ d * B ^ j := by
        refine (hTcard j).trans (le_of_eq ?_)
        rw [hB, div_pow, ← pow_mul, ← pow_mul, one_div, inv_pow, div_eq_mul_inv, mul_comm j d]
      calc ((T j).card : ℝ) * Real.exp (-(c * b ^ j)) ≤ A ^ d * B ^ j * Real.exp (-(c * b ^ j)) := by gcongr
        _ = _ := by ring
    have hsum : ∑' j, L (rainSlice ((2 : ℝ) ^ j) ⁻¹' Bad j) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      exact ((summable_pow_mul_exp_neg_pow hB0 hb1 hc0).mul_left _).tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with W hW
    filter_upwards [hW] with j hj y hy
    obtain ⟨z, hz, hyz⟩ := hTnet j y (by simpa using hy)
    refine ⟨z, by simpa using hT j hz, hyz, fun h0 => hj ⟨z, hz, h0⟩⟩

/-- Point structure of the rain at dyadic heights: on every ball, a finite sum of Dirac masses. -/
theorem ae_dyadic_isPointMeasure {L : Measure (Config (Euc d × ℝ))} (hL : IsPoissonLaw (rainIntensity M) L) :
    ∀ᵐ W ∂L, ∀ (j R : ℕ), IsPointMeasure ((rainSlice ((2 : ℝ) ^ j) W).restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) := by
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun R => ?_
  have hLj := hL.rainSlice ((2 : ℝ) ^ j)
  have h1 := hLj.ae_restrict_isPointMeasure (A := closedBall 0 (R : ℝ)) measurableSet_closedBall
    (smul_measure_ne_top (measure_closedBall_ne_top _ _))
  exact ae_of_ae_map (measurable_rainSlice _).aemeasurable h1

/-- **Lemma 7.9 (a), (b)**, simultaneously for all real intensities; and local finiteness. -/
theorem ae_sepCover {L : Measure (Config (Euc d × ℝ))} (hL : IsPoissonLaw (rainIntensity M) L) (hM : LocalMassBounds M δ ℓ)
    (hp : 0 < p) (hpθ : 2 < p * ((d : ℝ) - δ)) (hζ : 0 < ζ) (hζℓ : ζ * ℓ < 1) :
    ∀ᵐ W ∂L, (∀ m : ℝ, LocFin (nuclei (rainSlice m W))) ∧
      ∀ R : ℕ, ∃ mR : ℝ, ∀ m : ℝ, mR ≤ m → SepCover (nuclei (rainSlice m W)) R (m ^ (-p)) ((2 : ℝ) ^ (1 + ζ) * m ^ (-ζ)) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  filter_upwards [ae_dyadic_events hL hM hp hpθ hζ hζℓ, ae_dyadic_isPointMeasure hL] with W hev hpt
  refine ⟨fun m r => ?_, fun R => ?_⟩
  · obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt m h2
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine (finite_nuclei_inter (hpt j n)).subset fun x hx => ⟨nuclei_mono (rainSlice_mono hj.le W) hx.1, ?_⟩
    exact closedBall_subset_closedBall hn hx.2
  · obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (hev R).1
    obtain ⟨J₂, hJ₂⟩ := eventually_atTop.1 (hev R).2
    set J := max J₁ J₂ with hJ
    set m₀ : ℝ := (2 : ℝ) ^ ((3 + ζ) / ζ) with hm₀
    have hm₀1 : 1 ≤ m₀ := Real.one_le_rpow h2.le (by positivity)
    refine ⟨max ((2 : ℝ) ^ J) m₀, fun m hm => ?_⟩
    have hmJ : (2 : ℝ) ^ J ≤ m := (le_max_left _ _).trans hm
    have hmm₀ : m₀ ≤ m := (le_max_right _ _).trans hm
    have hm1 : 1 ≤ m := hm₀1.trans hmm₀
    have hm0 : 0 < m := by linarith
    obtain ⟨j, hj₁, hj₂⟩ := exists_nat_pow_near hm1 h2
    have hjJ : J ≤ j := by
      have : (2 : ℝ) ^ J < 2 ^ (j + 1) := lt_of_le_of_lt hmJ hj₂
      have := (pow_lt_pow_iff_right₀ h2).1 this
      omega
    have hc : (2 : ℝ) ^ (1 + ζ) * m ^ (-ζ) ≤ 1 / 4 := by
      have h1 : m ^ (-ζ) ≤ m₀ ^ (-ζ) := Real.rpow_le_rpow_of_nonpos (by positivity) hmm₀ (by linarith)
      have h3 : m₀ ^ (-ζ) = (2 : ℝ) ^ (-(3 + ζ)) := by
        rw [hm₀, ← Real.rpow_mul (by norm_num)]
        congr 1
        field_simp
      have h4 : (2 : ℝ) ^ (1 + ζ) * (2 : ℝ) ^ (-(3 + ζ)) = 1 / 4 := by
        rw [← Real.rpow_add (by norm_num), (by ring : 1 + ζ + -(3 + ζ) = (-2 : ℝ)), Real.rpow_neg (by norm_num)]
        norm_num
      calc (2 : ℝ) ^ (1 + ζ) * m ^ (-ζ) ≤ (2 : ℝ) ^ (1 + ζ) * (2 : ℝ) ^ (-(3 + ζ)) := by
            gcongr
            rwa [← h3]
        _ = 1 / 4 := h4
    refine ⟨by positivity, hc, by positivity, Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith), ?_, ?_⟩
    · -- (a)
      intro v hv w hw hvn hwn hvw
      have hle : m ≤ (2 : ℝ) ^ (j + 1) := hj₂.le
      have h1 := hJ₁ j ((le_max_left _ _).trans hjJ) v w hvn hwn hvw (nuclei_mono (rainSlice_mono hle W) hv)
        (nuclei_mono (rainSlice_mono hle W) hw)
      refine le_trans ?_ h1
      have e1 : ((2 : ℝ) ^ (-p)) ^ j = ((2 : ℝ) ^ j) ^ (-p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num), mul_comm]
      rw [e1]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hj₁ (by linarith)
    · -- (b)
      intro y hy
      obtain ⟨z, hz, hyz, hne⟩ := hJ₂ j ((le_max_right _ _).trans hjJ) y hy
      have heps : ((2 : ℝ) ^ (-ζ)) ^ j ≤ 1 := pow_le_one₀ (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos h2.le (by linarith))
      have hsub : ball z (((2 : ℝ) ^ (-ζ)) ^ j) ⊆ closedBall 0 ((R + 3 : ℕ) : ℝ) := by
        intro u hu
        have h1 : dist u z < ((2 : ℝ) ^ (-ζ)) ^ j := mem_ball.1 hu
        rw [dist_eq_norm] at h1
        have h3 : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by simpa using norm_add_le z (u - z)
        rw [mem_closedBall, dist_zero_right]
        push_cast
        linarith
      obtain ⟨u, hu, huN⟩ := exists_atom_of_ne_zero (hpt j (R + 3)) hsub measurableSet_ball hne
      refine ⟨u, nuclei_mono (rainSlice_mono hj₁ W) huN, ?_⟩
      have h1 : dist u z < ((2 : ℝ) ^ (-ζ)) ^ j := mem_ball.1 hu
      have h3 : ‖y - u‖ ≤ dist y z + dist u z := by
        rw [← dist_eq_norm, dist_comm u z]
        exact dist_triangle _ _ _
      have h4 : 2 * ((2 : ℝ) ^ (-ζ)) ^ j ≤ (2 : ℝ) ^ (1 + ζ) * m ^ (-ζ) := by
        have h5 : ((2 : ℝ) ^ (j + 1)) ^ (-ζ) ≤ m ^ (-ζ) := Real.rpow_le_rpow_of_nonpos hm0 hj₂.le (by linarith)
        have h6 : ((2 : ℝ) ^ (j + 1)) ^ (-ζ) = (2 : ℝ) ^ (-ζ) * ((2 : ℝ) ^ (-ζ)) ^ j := by
          rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-ζ)),
            ← Real.rpow_mul (by norm_num), mul_comm]
        have h7 : (2 : ℝ) ^ (1 + ζ) * (2 : ℝ) ^ (-ζ) = 2 := by
          rw [← Real.rpow_add (by norm_num), (by ring : 1 + ζ + -ζ = (1 : ℝ)), Real.rpow_one]
        calc 2 * ((2 : ℝ) ^ (-ζ)) ^ j = (2 : ℝ) ^ (1 + ζ) * ((2 : ℝ) ^ (j + 1)) ^ (-ζ) := by
              rw [h6, ← mul_assoc, h7]
          _ ≤ _ := by gcongr
      linarith

/-- **Lemma 7.9 (c), (d)** along a sequence of intensities: `HasLocalGeometry`, with `C` and `ρ` independent of the radius. -/
theorem hasLocalGeometry_of_sepCover (hd : 0 < d) {W : Config (Euc d × ℝ)} {m : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hp : 0 < p) (hζ : 0 < ζ)
    (hS : ∀ R : ℕ, ∃ mR : ℝ, ∀ m : ℝ, mR ≤ m → SepCover (nuclei (rainSlice m W)) R (m ^ (-p)) ((2 : ℝ) ^ (1 + ζ) * m ^ (-ζ))) :
    HasLocalGeometry fun n => nuclei (rainSlice (m n) W) := by
  intro R
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set ρ : ℝ := ζ / (p * d) with hρ
  have hρ0 : 0 < ρ := by positivity
  set Vr : ℝ := (volume (ball (0 : Euc d) 1)).toReal with hVr
  have hV0 : volume (ball (0 : Euc d) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hVt : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hVr0 : 0 < Vr := ENNReal.toReal_pos hV0 hVt
  set κ : ℝ := (1 / 2) ^ d * Vr with hκ
  have hκ0 : 0 < κ := by positivity
  set C' : ℝ := 2 * (2 : ℝ) ^ (1 + ζ) with hC'
  have hC'0 : 0 < C' := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge |R|
  obtain ⟨mR, hmR⟩ := hS N
  refine ⟨C' / κ ^ ρ, ρ, fun n => C' * m n ^ (-ζ), ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hm.eventually_ge_atTop (max mR 1))
  refine ⟨n₀, by positivity, hρ0, ?_, fun n hn v hv hmeet => ?_⟩
  · have := ((tendsto_rpow_neg_atTop hζ).comp hm).const_mul C'
    simpa using this
  have hmn : max mR 1 ≤ m n := hn₀ n hn
  have hmn1 : 1 ≤ m n := (le_max_right _ _).trans hmn
  have hmn0 : 0 < m n := by linarith
  have hSC := hmR (m n) ((le_max_left _ _).trans hmn)
  obtain ⟨y, hy, hyb⟩ := hmeet
  have hyR : ‖y‖ ≤ (N : ℝ) + 1 := by
    have h1 : dist y 0 < R := mem_ball.1 hyb
    rw [dist_zero_right] at h1
    have := le_abs_self R
    linarith
  refine ⟨?_, ?_⟩
  · refine (hSC.ediam_le hy hyR).trans (le_of_eq ?_)
    congr 1
    simp only [hC']
    ring
  · -- the volume bound
    have hvol := hSC.volume_cell_ge hv hy hyR
    set s : ℝ := m n ^ (-p) with hs
    have hs0 : 0 < s := by positivity
    have hreal : ENNReal.ofReal ((s / 2) ^ d) * volume (ball (0 : Euc d) 1) = ENNReal.ofReal (s ^ d * κ) := by
      have : volume (ball (0 : Euc d) 1) = ENNReal.ofReal Vr := (ENNReal.ofReal_toReal hVt).symm
      rw [this, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hκ, div_eq_mul_one_div s 2, mul_pow]
      ring
    rw [hreal] at hvol
    have hpow := ENNReal.rpow_le_rpow hvol hρ0.le
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) hκ0.le] at hpow
    have hsρ : (s ^ d) ^ ρ = m n ^ (-ζ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hmn0.le, ← Real.rpow_mul hmn0.le]
      congr 1
      rw [hρ]
      field_simp
    rw [hsρ] at hpow
    calc ENNReal.ofReal (C' * m n ^ (-ζ))
        = ENNReal.ofReal (C' / κ ^ ρ) * ENNReal.ofReal (m n ^ (-ζ) * κ ^ ρ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ _ := by gcongr

/-- **The rain: `RetainedTilingInput` of block J** (T7 Lemma 7.9 with bridges 1 and 2 of ruling G9). -/
theorem retainedTilingInput : RetainedTilingInput := by
  intro d hd M ν hMν m hm0 hm
  have hLF := hMν.locallyFinite_left
  have hbounds := hMν.localMassBounds
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < d := by omega
  set ℓ : ℝ := 2 * d + 1 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set ζ : ℝ := 1 / (2 * ℓ) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζℓ : ζ * ℓ < 1 := by
    rw [hζ]
    field_simp
    norm_num
  have hpθ : 2 < (2 : ℝ) * ((d : ℝ) - 3 / 4) := by linarith
  let L := pppLaw (rainIntensity M)
  have hL : IsPoissonLaw (rainIntensity M) L := isPoissonLaw_pppLaw _
  have hprob := hL.prob
  refine ⟨Config (Euc d × ℝ), inferInstance, L, hprob, fun n W => rainSlice (m n) W,
    fun n => measurable_rainSlice _, fun n => map_rainSlice_pppLaw M (m n), ?_⟩
  filter_upwards [ae_sepCover hL hbounds (p := 2) (by norm_num) hpθ hζ0 hζℓ] with W hW R₀ _
  obtain ⟨hloc, hS⟩ := hW
  have hgeo := hasLocalGeometry_of_sepCover (p := 2) hd0 hm (by norm_num) hζ0 hS
  have hlocn : ∀ n R, (nuclei (rainSlice (m n) W) ∩ ball 0 R).Finite := fun n R =>
    (hloc (m n) R).subset (inter_subset_inter_right _ ball_subset_closedBall)
  have hne : ∀ᶠ n in atTop, (nuclei (rainSlice (m n) W)).Nonempty := by
    obtain ⟨mR, hmR⟩ := hS 0
    filter_upwards [hm.eventually_ge_atTop mR] with n hn
    obtain ⟨v, hv, -⟩ := (hmR (m n) hn).cover 0 (by simp)
    exact ⟨v, hv⟩
  exact exists_completePatches hgeo hlocn hne (R₀ : ℝ) subset_rfl

end Assembly

end GMCTilings.Voronoi
