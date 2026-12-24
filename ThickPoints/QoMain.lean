import ThickPoints.QoPoint

/-!
# Step M17: the two fields on one space

`main_M17 : StM16 → StM17`. For fixed `n` (`exists_fields`): the sample space is `Ω₀^n`, `Ω₀` the space of the library's white noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open ThickPoints.RT8
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qo

variable {m n : ℕ}

/-- A finite set of lattice points which contains all neighbours of the points `u/δ`, `‖u‖ ≤ b`. -/
theorem exists_box (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (b : ℝ) : ∃ J₀ : Finset (Fin m → ℤ), ∀ u : Space m, ‖u‖ ≤ b → ∀ k, nb (δ⁻¹ • u) k ∈ J₀ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (δ⁻¹ * b + 2)
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N, fun u hu k => Fintype.mem_piFinset.2 fun i => ?_⟩
  have h1 := abs_sub_nb (δ⁻¹ • u) k i
  have h2 : |(δ⁻¹ • u) i| ≤ δ⁻¹ * b := by
    refine (PiLp.norm_apply_le (p := 2) (δ⁻¹ • u) i).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
    exact mul_le_mul_of_nonneg_left hu (inv_pos.2 hδ).le
  have h3 : |((nb (δ⁻¹ • u) k i : ℤ) : ℝ)| ≤ N := by
    have := abs_sub_abs_le_abs_sub ((nb (δ⁻¹ • u) k i : ℤ) : ℝ) ((δ⁻¹ • u) i)
    rw [abs_sub_comm] at this
    linarith
  rw [Finset.mem_Icc]
  have h4 := abs_le.1 h3
  constructor
  · have : ((-(N : ℤ) : ℤ) : ℝ) ≤ (nb (δ⁻¹ • u) k i : ℤ) := by push_cast; exact h4.1
    exact_mod_cast this
  · exact_mod_cast h4.2

/-- The numbers: both probabilities are `(16S)^{-3mn}`, and twice this is at most `(16S)^{-2mn}`. -/
theorem numbers {M₀ r : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : n ≤ 2 * r) {c : ℝ} (hc : 0 < c) {L : ℝ} (hL : L = Real.log (16 * 2 ^ M₀)) :
    ENNReal.ofReal (Real.exp (-(6 * m * L) * r)) + ENNReal.ofReal (2 ^ n * Real.exp (-(4 / c * (Real.log 2 + 3 * m * L) * (c * n / 4)))) ≤ ENNReal.ofReal ((16 * 2 ^ M₀ : ℝ)⁻¹ ^ (2 * m * n)) := by
  have hS : (1 : ℝ) ≤ 2 ^ M₀ := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < 16 * 2 ^ M₀ := by positivity
  have hL0 : 0 < L := hL ▸ Real.log_pos (by linarith)
  have hE : Real.exp (-L) = (16 * 2 ^ M₀ : ℝ)⁻¹ := by rw [hL, Real.exp_neg, Real.exp_log hpos]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (n : ℝ) ≤ 2 * r := by exact_mod_cast hr
  have h1 : Real.exp (-(6 * m * L) * r) ≤ Real.exp (-(3 * (m * n) * L)) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ (m : ℝ) * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr' this]
  have h2 : 2 ^ n * Real.exp (-(4 / c * (Real.log 2 + 3 * m * L) * (c * n / 4))) = Real.exp (-(3 * (m * n) * L)) := by
    have : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have h3 : Real.exp (-(m * n * L)) ≤ 1 / 2 := by
    have : L ≤ m * n * L := le_mul_of_one_le_left hL0.le (one_le_mul_of_one_le_of_one_le hm' hn')
    refine (Real.exp_le_exp.2 (neg_le_neg this)).trans ?_
    rw [hE, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h4 : ((16 * 2 ^ M₀ : ℝ)⁻¹) ^ (2 * m * n) = Real.exp (-(2 * (m * n) * L)) := by
    rw [← hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h5 : Real.exp (-(3 * (m * n) * L)) = Real.exp (-(2 * (m * n) * L)) * Real.exp (-(m * n * L)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, h4, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 := Real.exp_pos (-(2 * (m * n) * L))
  rw [h5] at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h3 h6.le]

variable {χ : Space m → ℝ} {δ ε θ lam R : ℝ} {K g : ℕ} {X : Signs m → Space m → Space (m + 1)} {T : ℕ → Signs m → WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)}
  {ρ : ℕ → Signs m → Space m → (Fin (m + 1) → ℝ) → WhiteNoiseIndex (m + 1)} {q : ℕ → Signs m → Space m → ℝ} {x : ℕ → Signs m → Space m → Fin (m + 1) → ℝ}

/-- **The two fields for fixed `n`.** `hgain` is `exists_gain`, `hM6` is M6. The bound holds for every `v` with `‖v‖ ≤ R`. -/
theorem exists_fields {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {ξ : WhiteNoiseIndex (m + 1) → Ω₀ → ℝ} (hξ : Qd.Isonormal P₀ ξ) {M₀ : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M₀) (hn : 1 ≤ n)
    (hχ : IsPart χ) (hθ : 0 < θ) (hδ : 0 < δ) (hKg : 2 * (g + 2) ≤ K) (hlam : (2 : ℝ) ^ M₀ ≤ lam) {c : ℝ} (hc : 0 < c)
    (hgain : ∀ u : Fin n → Space m, (Measure.pi fun _ : Fin n => P₀).real {ω | ∑ l : {l : Fin n // IsReveal K g l}, (1 / 2 * |ξ (RT8.gVec (2 ^ M₀) (u l)) (ω l)| - 2 * δ * incr ξ (gIncr (2 ^ M₀) δ (u l)) δ (ω l))
      ≤ c * Fintype.card {l : Fin n // IsReveal K g l}} ≤ Real.exp (-(6 * m * Real.log (16 * 2 ^ M₀)) * Fintype.card {l : Fin n // IsReveal K g l}))
    (hM6 : ∀ {I : Type} [Finite I] (ρ : I → WhiteNoiseIndex (m + 1)) (x : I → EuclideanSpace ℝ (Fin (m + 1))) (θ : ℝ), 0 < θ → (∀ i k, |x i k| ≤ 1) → (∀ i, ‖ρ i‖ ≤ ε * θ) →
      (∀ i j, ‖ρ i - ρ j‖ ^ 2 ≤ ε ^ 2 * θ ^ 2 * ‖x i - x j‖) → ∫⁻ ω, ENNReal.ofReal (Real.exp (4 / c * (Real.log 2 + 3 * m * Real.log (16 * 2 ^ M₀)) * ⨆ i, |ξ (ρ i) ω| / θ)) ∂P₀ ≤ 2)
    (h : Sys χ (2 ^ M₀) δ ε θ lam R K g n X T ρ q x) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (J : ℕ) (σ : Ω → Fin J) (X' : Fin J → Space m → Space (m + 1)) (G : Space (m + 1) → Ω → ℝ) (Z : Space m → Ω → ℝ),
      Measurable σ ∧ IsGaussianFamily P G (fun x y => bandCov (RT8.kern (m + 1)) 0 (n * M₀) x y) ∧
      IsGaussianFamily P Z (fun v v' => Real.log (2 ^ M₀) / Real.log lam * bandCov (RT8.kern (m + 1)) 0 (n * Real.logb 2 lam) (RT8.pt v 0) (RT8.pt v' 0)) ∧
      (∀ s v v', ‖v‖ ≤ R → ‖v'‖ ≤ R → ‖X' s v - RT8.pt v 0‖ ≤ 1 / 10 ∧ ‖X' s v - X' s v'‖ ≤ 2 ^ n * ‖v - v'‖) ∧
      ∀ v, ‖v‖ ≤ R → P {ω | G (X' (σ ω) v) ω < Z v ω + θ * c / 4 * n} ≤ ENNReal.ofReal ((16 * 2 ^ M₀ : ℝ)⁻¹ ^ (2 * m * n)) := by
  have hP := hξ.isProbabilityMeasure
  have hS : (1 : ℝ) < 2 ^ M₀ := one_lt_pow₀ (by norm_num) (by omega)
  have hlam1 : 1 ≤ lam := hS.le.trans hlam
  obtain ⟨J₀, hJ₀⟩ := exists_box m hδ (lam ^ n * R)
  let sg : (Fin n → Ω₀) → State n J₀ := sig n J₀ ξ (2 ^ M₀) δ K g
  have msg : Measurable sg := measurable_sig hξ
  let st : Fin n → (Fin n → Ω₀) → State n J₀ := fun l ω => trunc K g l (sg ω)
  have mst : ∀ l, Measurable (st l) := fun l => (measurable_of_finite (trunc K g l)).comp msg
  have had : ∀ l ω ω', (∀ i, rank K g i < rank K g l → ω i = ω' i) → st l ω = st l ω' := fun l ω ω' => trunc_adapted l ω ω'
  let e := Fintype.equivFin (State n J₀)
  refine ⟨Fin n → Ω₀, inferInstance, Measure.pi fun _ => P₀, inferInstance, Fintype.card (State n J₀), fun ω => e (sg ω), fun i => X (dec (e.symm i)),
    fun y ω => ∑ l : Fin n, ξ (T l (dec (st l ω)) (RT8.kVec (2 ^ M₀) (((2 : ℝ) ^ M₀) ^ (l : ℕ) • y))) (ω l), fun v ω => ∑ l : Fin n, ξ (RT8.pVec (2 ^ M₀) lam (lam ^ (l : ℕ) • v)) (ω l),
    (measurable_of_finite e).comp msg, ?_, ?_, fun s => h.X_bound _, fun v hv => ?_⟩
  · have h1 := Qd.gaussianFamily_adapted (fun _ : Fin n => hξ) (rank_injective K g) mst had (fun l s (y : Space (m + 1)) => T l (dec s) (RT8.kVec (2 ^ M₀) (((2 : ℝ) ^ M₀) ^ (l : ℕ) • y)))
      (fun l y y' => ⟪RT8.kVec ((2 : ℝ) ^ M₀) (((2 : ℝ) ^ M₀) ^ (l : ℕ) • y), RT8.kVec ((2 : ℝ) ^ M₀) (((2 : ℝ) ^ M₀) ^ (l : ℕ) • y')⟫) fun l s y y' => LinearIsometry.inner_map_map _ _ _
    simp only [sum_inner_kVec hM] at h1
    exact h1
  · have h1 := Qd.gaussianFamily_adapted (fun _ : Fin n => hξ) (rank_injective K g) mst had (fun l _ (v : Space m) => RT8.pVec (2 ^ M₀) lam (lam ^ (l : ℕ) • v))
      (fun l v v' => ⟪RT8.pVec (2 ^ M₀) lam (lam ^ (l : ℕ) • v), RT8.pVec (2 ^ M₀) lam (lam ^ (l : ℕ) • v')⟫) fun l s y y' => rfl
    simp only [sum_inner_pVec hS hlam] at h1
    exact h1
  · have hJ : ∀ (l : Fin n) k, nb (δ⁻¹ • (lam ^ (l : ℕ) • v)) k ∈ J₀ := fun l => hJ₀ _ (by
      rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_mul (pow_le_pow_right₀ hlam1 l.2.le) hv (norm_nonneg _) (by positivity))
    have hlow := point_lower hξ hχ hθ hδ h hv hJ
    have hr := card_reveals hKg n
    set r := Fintype.card {l : Fin n // IsReveal K g l} with hrdef
    have hr' : (n : ℝ) ≤ 2 * r := by exact_mod_cast hr
    have hβ : 0 ≤ 4 / c * (Real.log 2 + 3 * m * Real.log (16 * 2 ^ M₀)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 16 * 2 ^ M₀ by linarith)
      positivity
    have hA := hgain fun l => lam ^ (l : ℕ) • v
    have hB := errors hξ (rank_injective K g) mst had (errVec (2 ^ M₀) lam K g X T ρ x v) hβ (fun l s => h.lintegral_err hθ hM6 hv l s) (c * n / 4)
    refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans ((add_le_add ((ENNReal.ofReal_le_ofReal hA).trans' (ofReal_measureReal).ge) hB).trans (numbers hm hn hr hc rfl)))
    filter_upwards [hlow] with ω hω hlt
    by_contra hcon
    rw [mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_le, not_le] at hcon
    obtain ⟨h1', h2'⟩ := hcon
    have h3 : (∑ l : Fin n, ξ (T l (dec (st l ω)) (RT8.kVec (2 ^ M₀) (((2 : ℝ) ^ M₀) ^ (l : ℕ) • X (dec (e.symm (e (sg ω)))) v))) (ω l)) < ∑ l : Fin n, ξ (RT8.pVec (2 ^ M₀) lam (lam ^ (l : ℕ) • v)) (ω l) + θ * c / 4 * n := hlt
    rw [e.symm_apply_apply] at h3
    have h4 := hω.trans_lt (sub_lt_iff_lt_add'.2 h3)
    have h5 : θ * c / 4 * n = θ * (c * n / 4) := by ring
    rw [h5] at h4
    have h6 := lt_of_mul_lt_mul_left h4 hθ.le
    have h7 : c * n ≤ c * (2 * r) := mul_le_mul_of_nonneg_left hr' hc.le
    linarith

/-- **M17**, from M16. -/
theorem main_M17 (h16 : StM16) : StM17 := by
  intro m hm
  obtain ⟨χ, hχ⟩ := exists_isPart m
  obtain ⟨S₂, hS₂, h16⟩ := h16 m χ hm hχ
  obtain ⟨M, hM⟩ := exists_nat_ge S₂
  set M₀ : ℕ := max 1 M with hM₀
  have hM1 : 1 ≤ M₀ := le_max_left _ _
  have hS : (1 : ℝ) < 2 ^ M₀ := one_lt_pow₀ (by norm_num) (by omega)
  have hSS : S₂ ≤ 2 ^ M₀ := by
    refine hM.trans (le_trans (by exact_mod_cast le_max_right 1 M : (M : ℝ) ≤ (M₀ : ℝ)) ?_)
    exact_mod_cast (Nat.lt_two_pow_self (n := M₀)).le
  -- the vectors `g`
  obtain ⟨C, hC, hLip⟩ := Qg.exists_lipschitz_gVec (m := m) hS
  have hσ : 0 < Qg.sigma m (2 ^ M₀) := Qg.sigma_pos hS
  have hg : ∀ u : Space m, ‖RT8.gVec ((2 : ℝ) ^ M₀) u‖ = Qg.sigma m (2 ^ M₀) := Qg.norm_gVec hS
  have hLip' : ∀ u v : Space m, ‖RT8.gVec ((2 : ℝ) ^ M₀) u - RT8.gVec ((2 : ℝ) ^ M₀) v‖ ≤ C * ‖u - v‖ := hLip
  -- M5
  set s : ℝ := C * (2 * √m) with hs
  set B : ℝ := max (2 / Qg.sigma m (2 ^ M₀)) (1 + 2 * Fintype.card (Fin m → Fin 3) * Real.exp (s ^ 2 / 2)) with hB
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨c, δ₀, hc, hδ₀, hgain⟩ := exists_gain B (6 * m * Real.log (16 * 2 ^ M₀)) hB0
  set δ : ℝ := min 1 (δ₀ / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ2 : 2 * δ ≤ δ₀ := by have := min_le_right (1 : ℝ) (δ₀ / 2); linarith
  -- M16 and M6
  obtain ⟨K, g, hKg, h16⟩ := h16 (2 ^ M₀) δ hSS hδ (min_le_left _ _)
  have hβ : 0 ≤ 4 / c * (Real.log 2 + 3 * m * Real.log (16 * 2 ^ M₀)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 16 * 2 ^ M₀ by linarith)
    positivity
  obtain ⟨a₀, ha₀, hM6⟩ := Qd.lintegral_exp_small (m + 1) _ hβ
  set ε : ℝ := min a₀ 1 with hε
  have hε0 : 0 < ε := lt_min ha₀ one_pos
  obtain ⟨θ₀, hθ₀, h16⟩ := h16 ε hε0
  set θ : ℝ := min θ₀ 1 with hθdef
  have hθ : 0 < θ := lt_min hθ₀ one_pos
  obtain ⟨lam, hl1, hl2, h16⟩ := h16 θ hθ (min_le_left _ _)
  refine ⟨M₀, θ * c / 4, lam, hM1, by positivity, hl1, ?_, ?_⟩
  · have h1 : ε * θ ≤ 1 := (mul_le_mul (min_le_right _ _) (min_le_right _ _) hθ.le one_pos.le).trans_eq (one_mul 1)
    nlinarith
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hR : 0 < 2 * √(m : ℝ) := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                   positivity
  obtain ⟨X, T, ρ, q, x, h1, -, h3, h4⟩ := h16 n (2 * √m) hR
  have hsys : Sys χ (2 ^ M₀) δ ε θ lam (2 * √m) K g n X T ρ q x := ⟨h1, h3, h4⟩
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise (m + 1)
  have hξ : Qd.Isonormal _ W := ⟨hW.measurable, hW.hasLaw⟩
  refine exists_fields hξ hm hM1 hn hχ hθ hδ hKg hl1 hc (fun u => ?_) (fun ρ x θ => hM6 ε hε0.le (min_le_left _ _) hξ ρ x θ) hsys
  refine hgain hξ n (fun l : Fin n => IsReveal K g l) (fun l => RT8.gVec (2 ^ M₀) (u l)) (fun l => gIncr (2 ^ M₀) δ (u l)) s δ hδ hδ2 (fun l => ?_) (fun l => ?_) (fun l k => ?_) (le_max_right _ _)
  · rw [← norm_pos_iff, hg]; exact hσ
  · rw [hg]; exact le_max_left _ _
  · refine (hLip' _ _).trans ?_
    rw [hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sub_nb hδ _ k) hC

end ThickPoints.Qo
