import ThickPoints.QpLaw
import ThickPoints.QpFlat
import ThickPoints.QgMain
import ThickPoints.NhMain
import ThickPoints.OfMain
import ThickPoints.NfMain

/-!
# Step M18: from the material points to a crossing

* `lifted`: with probability at least `1/2` the field `G` of M17 has a chain of high points on one of the surfaces `X_s`;
* `annuli_small`: with probability at least `7/8` all small annuli have height below `(a+ζ) t_N`;
* `main_M18`: `StM17 → StM18`.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Qp
open RT8 (pt kern IsGaussianFamily)
open RT1 (errE)

variable {m : ℕ}

/-- **S2**, without hypotheses. -/
theorem S2 : X.StS2 := Nh.main_S2 (Of.main_L8a Nf.main_F9b) Nc.main_F8as

/-- For large `N`, with probability at least `7/8`, the heights of all small annuli are below `(a+ζ) t_N`. -/
theorem annuli_small {d : ℕ} (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a ζ : ℝ} (hζ : 0 < ζ) (ha : RT4.BandSlope d K a) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᶠ N : ℕ in atTop, P.real {ω | ∃ z ∈ centres d, (a + ζ) * (N * Real.log 2) ≤ annularHeight fun x => H N (z + (2 : ℝ)⁻¹ ^ 3 • x) ω} ≤ 1 / 8 := by
  have := hW.isProbabilityMeasure
  have hs := S2 K a hd hK ha P W H hW hH
  have h1 : ∀ z ∈ centres d, ∀ᶠ N : ℕ in atTop, P.real {ω | (a + ζ) * (N * Real.log 2) ≤ annularHeight fun x => H N (z + (2 : ℝ)⁻¹ ^ 3 • x) ω} ≤ 1 / (8 * ((centres d).card + 1)) := by
    intro z hz
    have hm : ∀ N : ℕ, Measurable fun ω => (annularHeight fun x => H N (z + (2 : ℝ)⁻¹ ^ 3 • x) ω) / (N * Real.log 2) := fun N =>
      (ST.measurable_annularHeight (H := fun x ω => H N (z + (2 : ℝ)⁻¹ ^ 3 • x) ω) (by omega) (fun ω => ((hH N).continuous ω).comp (by fun_prop)) fun x => (hH N).measurable _).div_const _
    have ht := tendstoInMeasure_iff_measureReal_norm.1 (tendstoInMeasure_of_tendsto_ae (μ := P) (g := fun _ => a) (fun N => (hm N).aestronglyMeasurable) (hs.mono fun ω hω => hω 3 z (centres_rat hz))) ζ hζ
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * ((centres d).card + 1)) by positivity)), eventually_ge_atTop 1] with N hN hN1
    refine (measureReal_mono fun ω hω => ?_).trans hN.le
    have hN0 : (0 : ℝ) < N * Real.log 2 := mul_pos (by exact_mod_cast hN1) (Real.log_pos one_lt_two)
    have h2 := (le_div_iff₀ hN0).2 hω
    change ζ ≤ ‖_ - a‖
    exact le_trans (by linarith) (le_abs_self _)
  filter_upwards [(Finset.eventually_all _).2 h1] with N hN
  have e : {ω | ∃ z ∈ centres d, (a + ζ) * (N * Real.log 2) ≤ annularHeight fun x => H N (z + (2 : ℝ)⁻¹ ^ 3 • x) ω} = ⋃ z ∈ centres d, {ω | (a + ζ) * (N * Real.log 2) ≤ annularHeight fun x => H N (z + (2 : ℝ)⁻¹ ^ 3 • x) ω} := by
    ext ω; simp
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hN).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The union bound: `#net · (16S)^(-2mn) ≤ 1/8`. -/
theorem union_num (hm : 1 ≤ m) (M₀ : ℕ) {n : ℕ} (hn : 2 ≤ n) : ((net m (mesh M₀ n)).card : ℝ) * (16 * 2 ^ M₀ : ℝ)⁻¹ ^ (2 * m * n) ≤ 1 / 8 := by
  set S : ℝ := 2 ^ M₀ with hS
  have hS1 : 1 ≤ S := one_le_pow₀ one_le_two
  have hM : (mesh M₀ n : ℝ) = (4 * S) ^ n := by rw [mesh_eq, mul_pow, hS, ← pow_mul, mul_comm n M₀, mul_comm]
  have h4 : (16 : ℝ) ≤ 4 ^ n := by calc (16 : ℝ) = 4 ^ 2 := by norm_num
                                     _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have h1 : 4 * (mesh M₀ n : ℝ) + 1 ≤ (16 * S) ^ n := by
    have h2 : (16 * S) ^ n = 4 ^ n * (4 * S) ^ n := by rw [← mul_pow]; ring
    have h3 : 1 ≤ (4 * S) ^ n := one_le_pow₀ (by linarith)
    rw [hM, h2]; nlinarith
  have hc : ((net m (mesh M₀ n)).card : ℝ) ≤ ((16 * S) ^ n) ^ m := by
    have h := card_net m (mesh M₀ n)
    calc ((net m (mesh M₀ n)).card : ℝ) ≤ (4 * (mesh M₀ n : ℝ) + 1) ^ m := by exact_mod_cast h
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 _
  have h16 : 8 ≤ (16 * S) ^ (m * n) := by
    calc (8 : ℝ) ≤ 16 * S := by linarith
      _ = (16 * S) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (Nat.mul_pos hm (by omega))
  calc ((net m (mesh M₀ n)).card : ℝ) * (16 * S)⁻¹ ^ (2 * m * n) ≤ ((16 * S) ^ n) ^ m * (16 * S)⁻¹ ^ (2 * m * n) := by gcongr
    _ = ((16 * S) ^ (m * n))⁻¹ := by
      rw [← pow_mul, mul_comm n m, inv_pow, show 2 * m * n = m * n + m * n by ring, pow_add]
      field_simp
    _ ≤ 1 / 8 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h16

/-- **The chain on a surface.** If `Z` has a chain of high points with probability `≥ 3/4` and `G ∘ X_σ` gains `c n` at each point of the net up to probability `(16S)^(-2mn)`, then `G` has with probability `≥ 1/2` a chain of high points on one of the surfaces. -/
theorem lifted (hm : 1 ≤ m) {M₀ n : ℕ} (hn : 2 ≤ n) {c h : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : ℕ} {σ : Ω → Fin J} {X : Fin J → Space m → Space (m + 1)}
    {G : Space (m + 1) → Ω → ℝ} {Z : Space m → Ω → ℝ} (hg : ∀ v : Space m, ‖v‖ ≤ 2 * √m → P {ω | G (X (σ ω) v) ω < Z v ω + c * n} ≤ ENNReal.ofReal ((16 * 2 ^ M₀ : ℝ)⁻¹ ^ (2 * m * n)))
    (hZ : 3 / 4 ≤ P.real {ω | IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ h ≤ Z v ω}}) :
    1 / 2 ≤ P.real {ω | ∃ s, IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ h + c * n ≤ G (X s v) ω}} := by
  have hsub : {ω | IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ h ≤ Z v ω}} ⊆
      {ω | ∃ s, IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ h + c * n ≤ G (X s v) ω}} ∪ ⋃ v ∈ net m (mesh M₀ n), {ω | G (X (σ ω) v) ω < Z v ω + c * n} := by
    intro ω hω
    by_cases hb : ω ∈ ⋃ v ∈ net m (mesh M₀ n), {ω | G (X (σ ω) v) ω < Z v ω + c * n}
    · exact Or.inr hb
    · refine Or.inl ⟨σ ω, ?_⟩
      obtain ⟨r, γ, h1, h2, h3, h4⟩ := hω
      refine ⟨r, γ, h1, h2, h3, fun i hi => ⟨(h4 i hi).1, ?_⟩⟩
      have h5 : ¬ G (X (σ ω) (γ i)) ω < Z (γ i) ω + c * n := fun h => hb (mem_iUnion₂.2 ⟨γ i, (h4 i hi).1, h⟩)
      have := (h4 i hi).2
      linarith [not_lt.1 h5]
  have d1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have d2 : P.real (⋃ v ∈ net m (mesh M₀ n), {ω | G (X (σ ω) v) ω < Z v ω + c * n}) ≤ 1 / 8 := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun v hv => ?_).trans ((by rw [Finset.sum_const, nsmul_eq_mul] : _ = _).le.trans (union_num hm M₀ hn)))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hg v (norm_le_of_mem_cube (net_subset_cube (one_le_mesh M₀ n) hv)))
  linarith

/-- **M18 from M17.** -/
theorem main_M18 (h17 : RT8.StM17) : RT8.StM18 := by
  intro m a a' hm ha' ha hT
  by_contra hlt
  rw [not_lt] at hlt
  classical
  have hK : IsBandKernel (kern (m + 1)) := (Qg.main_M11.1 (m + 1) (by omega)).1
  obtain ⟨M₀, c, lam, hM₀, hc, h1, h2, h17⟩ := h17 m hm
  obtain ⟨P, W, H, hP, hW, hH⟩ := Nh.exists_model hK
  obtain ⟨C, hC⟩ := Nc.main_F8 (kern (m + 1)) hK 2 1
  have hl2 := Real.log_pos one_lt_two
  set s := Real.log ((2 : ℝ) ^ M₀) with hs
  have hsM : s = M₀ * Real.log 2 := by rw [hs, Real.log_pow]
  have hM₀' : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
  have hs0 : 0 < s := by rw [hsM]; positivity
  have hS2 : (2 : ℝ) ≤ 2 ^ M₀ := by calc (2 : ℝ) = 2 ^ 1 := by norm_num
                                       _ ≤ _ := pow_le_pow_right₀ one_le_two hM₀
  have hl0 : 0 < Real.log lam := Real.log_pos (by linarith)
  have hNt : Tendsto (fun n : ℕ => n * M₀) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hM₀) tendsto_id
  have e2 := flat hm hK ha' hT hM₀ h1 h2 (ζ := c / (8 * s)) (ε := c / 8) (by positivity) (by positivity) hW hH
  have e3 := hNt.eventually (annuli_small (by omega) hK (ζ := c / (8 * s)) (by positivity) ha hW hH)
  have e4 := hNt.eventually (small_real C (show (0 : ℝ) < 1 / 8 by norm_num))
  have e5 := errE_small M₀ (show 0 < c / 8 / (|C| + 1) by positivity)
  obtain ⟨n, h17, e2, e3, e4, e5, hn⟩ := (h17.and (e2.and (e3.and (e4.and (e5.and (eventually_ge_atTop (3 * (m + 1) + 3))))))).exists
  obtain ⟨Ω', _, P', _, J, σ, X, G, Z, -, hG, hZ, hX, hg⟩ := h17
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN3 : 3 ≤ n * M₀ := (by omega : 3 ≤ n).trans (Nat.le_mul_of_pos_right n hM₀)
  have hN3' : (3 : ℝ) ≤ ((n * M₀ : ℕ) : ℝ) := by exact_mod_cast hN3
  obtain ⟨HT, hHT⟩ := ST.exists_isBand hK hW 0 (n * Real.logb 2 lam)
  have e2 := e2 HT hHT
  have fZ := family_isBand hK hW hHT (fun v : Space m => pt v 0) (√(s / Real.log lam))
  rw [Real.sq_sqrt (by positivity)] at fZ
  set h := a' * (n * s) - 2 * (c / (8 * s)) * (n * s) - c / 8 * n with hh
  rw [measureReal_def, transfer fZ hZ (net m (mesh M₀ n)) h (IsChain (mesh M₀ n)), ← measureReal_def] at e2
  have e6 := lifted hm (by omega) hg e2
  -- back to the bands of the model
  have fG := family_isBand hK hW (hH (n * M₀)) (fun x => x) 1
  simp only [one_mul, one_pow, Nat.cast_mul] at fG
  let F : Finset (Space (m + 1)) := (Finset.univ ×ˢ net m (mesh M₀ n)).image fun q : Fin J × Space m => X q.1 q.2
  let Q : Set (Space (m + 1)) → Prop := fun A => ∃ s, IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ X s v ∈ A}
  have eQ : ∀ {Ω₁ : Type} (Y : Space (m + 1) → Ω₁ → ℝ), {ω | ∃ s, IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ h + c * n ≤ Y (X s v) ω}} = {ω | Q {x | x ∈ F ∧ h + c * n ≤ Y x ω}} := by
    intro Ω₁ Y
    ext ω
    refine exists_congr fun s => ?_
    have : {v | v ∈ net m (mesh M₀ n) ∧ h + c * n ≤ Y (X s v) ω} = {v | v ∈ net m (mesh M₀ n) ∧ X s v ∈ {x | x ∈ F ∧ h + c * n ≤ Y x ω}} := by
      ext v
      exact ⟨fun hv => ⟨hv.1, Finset.mem_image.2 ⟨(s, v), Finset.mem_product.2 ⟨Finset.mem_univ _, hv.1⟩, rfl⟩, hv.2⟩, fun hv => ⟨hv.1, hv.2.2⟩⟩
    rw [this]
  rw [eQ, measureReal_def, transfer hG fG F _ Q, ← measureReal_def, ← eQ] at e6
  have c1 := e4 P _ (hC P W H ⟨hW, hH⟩ (n * M₀) (by omega)).1
  set E3 := {ω | ∃ s, IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ h + c * n ≤ H (n * M₀) (X s v) ω}} with hE3
  set B1 := {ω | ∃ k ≤ n * M₀, ∃ x ∈ cube (((n * M₀ : ℕ) : ℝ) ^ 2), ∃ y ∈ cube (((n * M₀ : ℕ) : ℝ) ^ 2), (∀ i, |x i - y i| ≤ ((n * M₀ : ℕ) : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ k) ∧ C * errE (n * M₀) < |H k x ω - H k y ω|} with hB1
  set B2 := {ω | ∃ z ∈ centres (m + 1), (a + c / (8 * s)) * (((n * M₀ : ℕ) : ℝ) * Real.log 2) ≤ annularHeight fun x => H (n * M₀) (z + (2 : ℝ)⁻¹ ^ 3 • x) ω} with hB2
  have hns : ¬ E3 ⊆ B1 ∪ B2 := fun hsub => by
    have := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    linarith
  obtain ⟨ω, ⟨j, hj⟩, hω⟩ := not_subset.1 hns
  have w1 : ω ∉ B1 := fun h => hω (Or.inl h)
  have w2 : ω ∉ B2 := fun h => hω (Or.inr h)
  have hp2 : (0 : ℝ) < 2 ^ (n * M₀) := by positivity
  have hnpow : 3 * ((m : ℝ) + 1) ≤ 2 ^ n := by
    have h3 : 3 * (m + 1) ≤ 2 ^ n := (by omega : 3 * (m + 1) ≤ n).trans Nat.lt_two_pow_self.le
    exact_mod_cast h3
  have hstep : (2 : ℝ) ^ n * ((m + 1) * (3 / mesh M₀ n)) ≤ (2 : ℝ)⁻¹ ^ (n * M₀) := by
    rw [mesh_eq, inv_pow, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num,
      show (2 : ℝ) ^ n * ((m + 1) * (3 / (2 ^ (n * M₀) * (2 ^ n * 2 ^ n)))) = 3 * (m + 1) / 2 ^ n * (2 ^ (n * M₀))⁻¹ by field_simp]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 hnpow)
  have h8 : (2 : ℝ)⁻¹ ^ (n * M₀) ≤ 1 / 8 := by
    calc (2 : ℝ)⁻¹ ^ (n * M₀) ≤ 2⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN3
      _ = _ := by norm_num
  have hM8 : 8 ≤ mesh M₀ n := by
    calc 8 = (2 ^ 3) ^ 1 := by norm_num
      _ ≤ (2 ^ (M₀ + 2)) ^ 1 := Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (by omega)) _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
  have hnorm : ∀ v ∈ net m (mesh M₀ n), ‖v‖ ≤ 2 * √m := fun v hv => norm_le_of_mem_cube (net_subset_cube (one_le_mesh M₀ n) hv)
  have hmod : ∀ x ∈ cube 3, ∀ y ∈ cube 3, ‖y - x‖ ≤ (2 : ℝ)⁻¹ ^ (n * M₀) → |H (n * M₀) y ω - H (n * M₀) x ω| ≤ C * errE (n * M₀) := by
    intro x hx y hy hxy
    have hsq : (3 : ℝ) ≤ ((n * M₀ : ℕ) : ℝ) ^ 2 := by nlinarith
    refine not_lt.1 fun hlt' => w1 ⟨n * M₀, le_rfl, y, On.cube_mono hsq hy, x, On.cube_mono hsq hx, fun i => ?_, hlt'⟩
    have h3 := (PiLp.norm_apply_le (y - x) i).trans hxy
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h3
    exact h3.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨z, hz, hz1⟩ := lift hM8 hj (X := X j) (f := fun x => H (n * M₀) x ω) ((hH (n * M₀)).continuous ω) (o := C * errE (n * M₀)) (ε := (2 : ℝ)⁻¹ ^ (n * M₀)) (L := 2 ^ n) h8
    (fun v hv => (hX j v v (hnorm v hv.1) (hnorm v hv.1)).1) (fun v hv v' hv' => (hX j v v' (hnorm v hv.1) (hnorm v' hv'.1)).2) (by positivity) hstep (fun v hv => hv.2)
    hmod
  have hz2 : (annularHeight fun x => H (n * M₀) (z + (2 : ℝ)⁻¹ ^ 3 • x) ω) < (a + c / (8 * s)) * (((n * M₀ : ℕ) : ℝ) * Real.log 2) := not_le.1 fun h => w2 ⟨z, hz, h⟩
  have q1 : C * errE (n * M₀) ≤ c / 8 * n := by
    have h3 := e5 (n * M₀) (by rw [mul_comm])
    have hE : 0 ≤ errE (n * M₀) := Real.sqrt_nonneg _
    calc C * errE (n * M₀) ≤ (|C| + 1) * errE (n * M₀) := by gcongr; linarith [le_abs_self C]
      _ ≤ (|C| + 1) * (c / 8 / (|C| + 1) * n) := by gcongr
      _ = _ := by field_simp
  have q2 : ((n * M₀ : ℕ) : ℝ) * Real.log 2 = n * s := by rw [hsM]; push_cast; ring
  have q3 : c / (8 * s) * (n * s) = c / 8 * n := by field_simp
  have q4 : a * (n * s) ≤ a' * (n * s) := mul_le_mul_of_nonneg_right hlt (by positivity)
  have q5 : 0 < c * n := by positivity
  rw [q2, add_mul, q3] at hz2
  have hz1' : h + c * n - C * errE (n * M₀) ≤ annularHeight fun x => H (n * M₀) (z + (2 : ℝ)⁻¹ ^ 3 • x) ω := hz1
  have hh' : h = a' * (n * s) - 2 * (c / 8 * n) - c / 8 * n := by rw [hh, mul_assoc 2, q3]
  linarith

end ThickPoints.Qp
