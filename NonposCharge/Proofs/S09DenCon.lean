import NonposCharge.Defs.S09Cert
import NonposCharge.Proofs.S09DenSup
import NonposCharge.Proofs.S09DenKer

/-!
# Lemma 9.10 (`lem:density`), part (b): few levels have a large coarse increment
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

theorem sum_half_below (i n : ℕ) (h : n ≤ i + 1) :
    ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ ((i - m) + (m - i)) ≤ 2 * (1 / 2) ^ (i + 1 - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    rw [show i + 1 - n = (i - n) + 1 by omega, pow_succ] at h1
    rw [show i + 1 - (n + 1) = i - n by omega, show i - n + (n - i) = i - n by omega]
    linarith

/-- `∑_m 2^{-|i-m|} ≤ 4`. -/
theorem sum_half_le (i n : ℕ) : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ ((i - m) + (m - i)) ≤ 4 := by
  rcases le_total n (i + 1) with h | h
  · refine (sum_half_below i n h).trans ?_
    have : (1 / 2 : ℝ) ^ (i + 1 - n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have key : ∀ k : ℕ, ∑ m ∈ Finset.range (i + 1 + k), (1 / 2 : ℝ) ^ ((i - m) + (m - i)) ≤ 4 - 2 * (1 / 2) ^ k := by
      intro k
      induction k with
      | zero => have := sum_half_below i (i + 1) le_rfl; simp at this ⊢; linarith
      | succ k ih =>
        rw [← add_assoc, Finset.sum_range_succ, show i - (i + 1 + k) + (i + 1 + k - i) = k + 1 by omega, pow_succ]
        have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
        linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    linarith [key k]

variable {d : ℕ}

/-- Correlations of size `B 2^{-|i-i'|}` give `‖∑ ± u_{i,k}‖² ≤ 4 B d² N`. -/
theorem norm_sum_sq_le {N : ℕ} (v : Fin N × Fin d → WhiteNoiseIndex d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p q : Fin N × Fin d, |⟪v p, v q⟫| ≤ B * (1 / 2) ^ (((p.1 : ℕ) - q.1) + ((q.1 : ℕ) - p.1)))
    (s : Fin N × Fin d → ℝ) (hs : ∀ p, |s p| = 1) : ‖∑ p, s p • v p‖ ^ 2 ≤ 4 * B * d ^ 2 * N := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc ∑ p, ⟪s p • v p, ∑ q, s q • v q⟫ ≤ ∑ _p : Fin N × Fin d, 4 * B * d := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [inner_sum]
        calc ∑ q, ⟪s p • v p, s q • v q⟫
            ≤ ∑ q : Fin N × Fin d, B * (1 / 2) ^ (((p.1 : ℕ) - q.1) + ((q.1 : ℕ) - p.1)) := by
              refine Finset.sum_le_sum fun q _ => (le_abs_self _).trans ?_
              rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, hs, hs, one_mul, one_mul]
              exact h p q
          _ = d * (B * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (((p.1 : ℕ) - m) + (m - p.1))) := by
              rw [Fintype.sum_prod_type]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← Finset.mul_sum, ← Finset.mul_sum,
                Fin.sum_univ_eq_sum_range (fun m => (1 / 2 : ℝ) ^ (((p.1 : ℕ) - m) + (m - p.1))) N]
          _ ≤ d * (B * 4) := by have := sum_half_le p.1 N; gcongr
          _ = _ := by ring
    _ = _ := by simp; ring

theorem norm_le_of_mem_cbox17 {x : Space d} (hx : x ∈ cbox (0 : Space d) 17) : ‖x‖ ≤ 17 * √d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (17 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa using hx i
    _ = _ := by simp; ring

theorem norm_le_sum_apply (T : Space d →L[ℝ] ℝ) : ‖T‖ ≤ ∑ k, |T (eVec k)| := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun x => ?_
  have hx : x = ∑ k, x k • eVec k := by
    ext i
    simp [eVec, Finset.sum_apply, Pi.single_apply]
  calc ‖T x‖ = |∑ k, x k * T (eVec k)| := by
        conv_lhs => rw [hx]
        simp [map_sum]
    _ ≤ ∑ k, |x k * T (eVec k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |T (eVec k)| * ‖x‖ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le x k) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem convex_cbox17 : Convex ℝ (cbox (0 : Space d) 17) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_le.1 (hx i); have h2 := abs_le.1 (hy i)
  simp only [PiLp.zero_apply, sub_zero] at h1 h2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero]
  obtain rfl : b = 1 - a := by linarith
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- `‖g‖_* ≤ 17 d ∑_k sup |∂_k g|` for `g(0) = 0`. -/
theorem starNorm_le (hd : 1 ≤ d) {g : Space d → ℝ} (hg : Differentiable ℝ g) (h0 : g 0 = 0) {D : Fin d → Space d → ℝ}
    (hDc : ∀ k, Continuous (D k)) (hD : ∀ k x, fderiv ℝ g x (eVec k) = D k x) :
    starNorm g ≤ ENNReal.ofReal (17 * d * ∑ k, supBox (D k)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hS : ∀ x ∈ cbox (0 : Space d) 17, ‖fderiv ℝ g x‖ ≤ ∑ k, supBox (D k) := fun x hx =>
    (norm_le_sum_apply _).trans (Finset.sum_le_sum fun k _ => by rw [hD]; exact le_supBox (hDc k) hx)
  have hS0 : 0 ≤ ∑ k, supBox (D k) := (norm_nonneg _).trans (hS 0 zero_mem_cbox17)
  refine iSup₂_le fun x hx => max_le (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · have h1 := convex_cbox17.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (fun z _ => hg z) hS zero_mem_cbox17 hx
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h1
    have h2 : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    calc |g x| ≤ (∑ k, supBox (D k)) * ‖x‖ := h1
      _ ≤ (∑ k, supBox (D k)) * (17 * d) := by
          gcongr; exact (norm_le_of_mem_cbox17 hx).trans (by gcongr)
      _ = _ := by ring
  · exact (hS x hx).trans (by nlinarith)

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Continuous versions of the derivatives of the coarse increments. -/
theorem exists_grad_version (S : Setup K P) (b : ℕ) (z : Space d) (j : ℕ) :
    ∃ Y : Fin d → Space d → Ω → ℝ, (∀ k ω, Continuous fun x => Y k x ω) ∧
      (∀ k x, Y k x =ᵐ[P] S.W (gradKer K (j - b) j z k x)) ∧
      ∀ᵐ ω ∂P, starNorm (S.coarseIncr b z j ω) ≤ ENNReal.ofReal (17 * d * ∑ k, supBox fun x => Y k x ω) := by
  have hW := S.whiteNoise
  have hu := contDiff_zoomKer K (j - b) j z
  choose Y hYc _ hY using fun k : Fin d => exists_version_of_contDiff hW
    ((contDiff_dir hu (eVec k)).of_le (by exact_mod_cast le_top))
  refine ⟨Y, hYc, hY, ?_⟩
  set X : Space d → Ω → ℝ := fun x ω => S.H 0 ((j - b : ℕ) : ℝ) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω
  have hXc : ∀ ω, Continuous fun x => X x ω := fun ω => (S.continuous_H (Nat.cast_nonneg _) ω).comp (by fun_prop)
  have hX : ∀ x, X x =ᵐ[P] S.W (zoomKer K (j - b) j z x) := fun x => (S.band_le (Nat.cast_nonneg _)).ae_eq _
  have h1 : ∀ᵐ ω ∂P, ∀ k x, HasDerivAt (fun t : ℝ => X (x + t • eVec k) ω) (Y k x ω) 0 := ae_all_iff.2 fun k =>
    ae_hasDerivAt hW (hu.of_le two_le_infty) (eVec k) hXc hX (hYc k) (hY k)
  filter_upwards [h1, ae_contDiff_of_contDiff hW hu hXc hX] with ω h1 h2
  have hdiff : Differentiable ℝ fun x => X x ω := h2.differentiable (by simp)
  refine starNorm_le (NeZero.one_le) (g := S.coarseIncr b z j ω) (hdiff.sub_const _) (by simp [Setup.coarseIncr])
    (fun k => hYc k ω) fun k x => ?_
  have h3 : fderiv ℝ (S.coarseIncr b z j ω) x = fderiv ℝ (fun x => X x ω) x := fderiv_sub_const _
  rw [h3]
  have h4 : HasDerivAt (fun t : ℝ => x + t • eVec k) (eVec k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec k)).const_add x
  have h5 : HasFDerivAt (fun x => X x ω) (fderiv ℝ (fun x => X x ω) x)
      ((fun t : ℝ => x + t • eVec k) 0) := by
    simp only [zero_smul, add_zero]; exact (hdiff x).hasFDerivAt
  have h6 : HasDerivAt (fun t : ℝ => X (x + t • eVec k) ω) (fderiv ℝ (fun x => X x ω) x (eVec k)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x + t • eVec k) (0 : ℝ) h5 h4
  exact h6.unique (h1 k x)

/-- **Lemma 9.10 (b).** -/
theorem exists_count_tail (K : NoiseKernel d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (b L J₁ N : ℕ), 1 ≤ L → b ≤ J₁ → ∀ (z : Fin N → Space d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (S : Setup K P) (ε : ℝ), 0 < ε → ∀ ϑ ∈ Ioo (0 : ℝ) 1, C ≤ ε * ϑ * (2 : ℝ) ^ b →
        P {ω | ϑ * N ≤ Set.ncard {i : Fin N | ENNReal.ofReal ε < starNorm (S.coarseIncr b (z i) (J₁ + i * L) ω)}} ≤
          ENNReal.ofReal (2 * Real.exp (-c * ε ^ 2 * ϑ ^ 2 * (2 : ℝ) ^ (2 * b) * N)) := by
  obtain ⟨M, hM, hM1, hM2, hM3⟩ := exists_gradKer_bound K
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hC0 := supC_nonneg d
  refine ⟨1 / (9248 * d ^ 4 * M ^ 2), 34 * d ^ 2 * supC d * M + 1, by positivity, by positivity, ?_⟩
  intro b L J₁ N hL hJ z Ω _ P S ε hε ϑ hϑ hC
  have := S.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine prob_le_one.trans ?_
    simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hW := S.whiteNoise
  choose Y hYc hY hst using fun i : Fin N => exists_grad_version S b (z i) (J₁ + i * L)
  have hratio : ∀ i : ℕ, (2 : ℝ) ^ (J₁ + i * L - b) / 2 ^ (J₁ + i * L) = 1 / 2 ^ b := fun i => by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1; omega
  set σ : ℝ := M * (1 / 2 ^ b)
  have hσ : 0 ≤ σ := by positivity
  set Λ : ℝ := √(4 * σ ^ 2 * d ^ 2 * N)
  have hΛ2 : Λ ^ 2 = 4 * σ ^ 2 * d ^ 2 * N := Real.sq_sqrt (by positivity)
  set u : Fin N × Fin d → Space d → WhiteNoiseIndex d := fun p => gradKer K (J₁ + p.1 * L - b) (J₁ + p.1 * L) (z p.1) p.2
  -- correlations between levels
  have hcor1 : ∀ (p q : Fin N × Fin d) (x y : Space d), p.1 ≤ q.1 →
      |⟪u p x, u q y⟫| ≤ σ ^ 2 * (1 / 2) ^ (((p.1 : ℕ) - q.1) + ((q.1 : ℕ) - p.1)) := by
    intro p q x y hpq
    have hpq' : (p.1 : ℕ) ≤ q.1 := hpq
    have hm : (p.1 : ℕ) * L + ((q.1 : ℕ) - p.1) ≤ q.1 * L := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hpq'
      rw [he, add_mul]
      have := Nat.mul_le_mul_left e hL
      omega
    refine (hM3 _ _ _ _ _ _ _ _ _ _ (by omega)).trans ?_
    rw [hratio]
    have h1 : (2 : ℝ) ^ (J₁ + (p.1 : ℕ) * L - b) / 2 ^ (J₁ + (q.1 : ℕ) * L) ≤
        1 / 2 ^ b * (1 / 2) ^ (((p.1 : ℕ) - q.1) + ((q.1 : ℕ) - p.1)) := by
      rw [one_div_pow, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    calc _ ≤ M ^ 2 * (1 / 2 ^ b * (1 / 2 ^ b * (1 / 2) ^ (((p.1 : ℕ) - q.1) + ((q.1 : ℕ) - p.1)))) := by gcongr
      _ = _ := by simp only [σ]; ring
  have hcor : ∀ (p q : Fin N × Fin d) (x y : Space d),
      |⟪u p x, u q y⟫| ≤ σ ^ 2 * (1 / 2) ^ (((p.1 : ℕ) - q.1) + ((q.1 : ℕ) - p.1)) := by
    intro p q x y
    rcases le_total p.1 q.1 with h | h
    · exact hcor1 p q x y h
    · rw [real_inner_comm, add_comm]; exact hcor1 q p y x h
  set r : ℝ := ε * ϑ * N / (34 * d)
  have hr : 0 ≤ r := by have := hϑ.1; positivity
  have htail := sup_sum_tail hW (u := u) (Y := fun p => Y p.1 p.2) (σ := σ) (Λ := Λ) (fun p => hYc p.1 p.2)
    (fun p => hY p.1 p.2) hσ (fun p x _ => (hM1 _ _ _ _ _).trans_eq (by rw [hratio]))
    (fun p x _ y _ => (hM2 _ _ _ _ _ _ (Nat.sub_le _ _)).trans_eq (by rw [hratio]))
    (fun s x hs _ => by rw [hΛ2]; exact norm_sum_sq_le _ (sq_nonneg σ) (fun p q => hcor p q _ _) s hs) hr
  -- the event
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ϑ * N ≤ Set.ncard {i : Fin N | ENNReal.ofReal ε <
      starNorm (S.coarseIncr b (z i) (J₁ + i * L) ω)}} →
      ω ∈ {ω | supC d * σ * Fintype.card (Fin N × Fin d) + r ≤ ∑ p : Fin N × Fin d, supBox fun x => Y p.1 p.2 x ω} := by
    filter_upwards [ae_all_iff.2 hst] with ω hω hcount
    classical
    set T : Fin N → ℝ := fun i => ∑ k, supBox fun x => Y i k x ω
    have hT0 : ∀ i, 0 ≤ T i := fun i => Finset.sum_nonneg fun k _ =>
      (abs_nonneg _).trans (le_supBox (hYc i k ω) zero_mem_cbox17)
    set A : Finset (Fin N) := Finset.univ.filter fun i => ENNReal.ofReal ε < starNorm (S.coarseIncr b (z i) (J₁ + i * L) ω)
    have hA : (Set.ncard {i : Fin N | ENNReal.ofReal ε < starNorm (S.coarseIncr b (z i) (J₁ + i * L) ω)}) = A.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [A]
    have hcount' : ϑ * N ≤ (A.card : ℝ) := by rw [← hA]; exact hcount
    have hTA : ∀ i ∈ A, ε ≤ 17 * d * T i := fun i hi => by
      have h1 := ((Finset.mem_filter.1 hi).2.trans_le (hω i))
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 h1).le
    have h1 : ε * (ϑ * N) ≤ 17 * d * ∑ i, T i :=
      calc ε * (ϑ * N) ≤ ε * A.card := by gcongr
        _ = ∑ i ∈ A, ε := by simp [mul_comm]
        _ ≤ ∑ i ∈ A, 17 * d * T i := Finset.sum_le_sum hTA
        _ ≤ ∑ i, 17 * d * T i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
            have := hT0 i; positivity
        _ = _ := (Finset.mul_sum _ _ _).symm
    have h2 : supC d * σ * (N * d) ≤ r := by
      have h3 : 34 * d ^ 2 * supC d * M ≤ ε * ϑ * 2 ^ b := by linarith
      simp only [r, σ]
      rw [le_div_iff₀ (by positivity)]
      calc supC d * (M * (1 / 2 ^ b)) * (N * d) * (34 * d) = (34 * d ^ 2 * supC d * M) * (N / 2 ^ b) := by ring
        _ ≤ (ε * ϑ * 2 ^ b) * (N / 2 ^ b) := by gcongr
        _ = _ := by field_simp
    have h4 : r + r ≤ ∑ i, T i := by
      have h5 : r + r = ε * (ϑ * N) / (17 * d) := by simp only [r]; field_simp; ring
      rw [h5, div_le_iff₀ (by positivity)]
      linarith
    change _ ≤ _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (add_le_add_left h2 r).trans h4
  refine (measure_mono_ae hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
  have he : -r ^ 2 / (2 * Λ ^ 2) = -(1 / (9248 * d ^ 4 * M ^ 2)) * ε ^ 2 * ϑ ^ 2 * (2 : ℝ) ^ (2 * b) * N := by
    rw [hΛ2]
    simp only [r, σ]
    rw [pow_mul' (2 : ℝ) 2 b]
    field_simp
    ring
  rw [he]
  linarith [Real.exp_pos (-(1 / (9248 * d ^ 4 * M ^ 2)) * ε ^ 2 * ϑ ^ 2 * (2 : ℝ) ^ (2 * b) * N)]

end NonposCharge.Proofs
