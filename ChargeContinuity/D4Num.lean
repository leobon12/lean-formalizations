import ChargeContinuity.SkelDSeam2

/-!
# `StD4`, part 1: one realization, one path, one point; the numbers

* `iterate`: a nonincreasing sequence which contracts by `q` at the good levels.
* `decay`: levels `i₁ < j ≤ i₂` with sites of finest level `i₂`, at least half of them good: the span about `x` decays by `exp(-(i₂-i₁)/(2K'(1+A₁)))` from the radius `r₂ ≥ 6A^{-i₁}` to the radius `r₁ ≤ A^{-i₂}`.
* `levels`: the choice of `i₁`, `i₂` for given `r₁`, `r₂`.
* `depth`: the thresholds of `StD4`(b).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel ChargeContinuity.Skel.DSeam
open scoped ENNReal NNReal

namespace ChargeContinuity.D4

variable {d : ℕ}

open Classical in
theorem iterate {T : ℕ → ℝ} {q : ℝ} {G : ℕ → Prop} (hq : 0 ≤ q) {i₁ : ℕ} (i₂ : ℕ) (h12 : i₁ ≤ i₂)
    (h1 : ∀ j ∈ Finset.Ioc i₁ i₂, T j ≤ T (j - 1)) (h2 : ∀ j ∈ Finset.Ioc i₁ i₂, G j → T j ≤ q * T (j - 1)) :
    T i₂ ≤ q ^ ((Finset.Ioc i₁ i₂).filter G).card * T i₁ := by
  induction i₂, h12 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ih' := ih (fun j hj => h1 j (Finset.Ioc_subset_Ioc_right n.le_succ hj)) (fun j hj => h2 j (Finset.Ioc_subset_Ioc_right n.le_succ hj))
    have hmem : n + 1 ∈ Finset.Ioc i₁ (n + 1) := Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩
    have e : Finset.Ioc i₁ (n + 1) = insert (n + 1) (Finset.Ioc i₁ n) := by ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ (Finset.Ioc i₁ n).filter G := fun h => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h).1).2; omega
    by_cases hG : G (n + 1)
    · rw [e, Finset.filter_insert, ite_eq_left hG, Finset.card_insert_of_notMem hnot, pow_succ']
      have h3 := h2 _ hmem hG
      rw [Nat.add_sub_cancel] at h3
      rw [mul_assoc]
      exact h3.trans (mul_le_mul_of_nonneg_left ih' hq)
    · rw [e, Finset.filter_insert, ite_eq_right hG]
      have h3 := h1 _ hmem
      rw [Nat.add_sub_cancel] at h3
      exact h3.trans ih'

open Classical in
/-- **`StD4`(a), one realization.** `A₁` is the constant of `StB9` in `Joins`, `K₁ = K'`. -/
theorem decay {D : ExtMetric (Space d)} {w A A₁ K₁ u r₁ r₂ : ℝ} {x : Space d} {γ : ℝ → Space d} {ℓ : ℝ → ℝ} {s₀ s₁ : ℝ} {i₁ i₂ : ℕ} (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) (hA₁ : 0 ≤ A₁) (hK : 1 ≤ K₁)
    (h : IsRun D (Metric.ball x u) (Metric.ball x u) K₁ γ ℓ s₀ s₁) (h0 : u ≤ ‖γ s₀ - x‖) (h1 : u ≤ ‖γ s₁ - x‖) (h12 : i₁ < i₂) (hr₂ : 6 * A ^ (-(i₁ : ℤ)) ≤ r₂) (hu : r₂ ≤ u) (hr₁ : r₁ ≤ A ^ (-(i₂ : ℤ)))
    {G : ℕ → Prop} (hG : ∀ j ∈ Finset.Ioc i₁ i₂, G j → Joins D (Sep.site w A i₂ j x) (A ^ (-(j : ℤ))) A₁ 0) (hbad : (((Finset.Ioc i₁ i₂).filter fun j => ¬ G j).card : ℝ) ≤ 1 / 2 * ((i₂ : ℝ) - i₁)) :
    rspan γ ℓ s₀ s₁ (Metric.closedBall x r₁) ≤ Real.exp (-(((i₂ : ℝ) - i₁) / (2 * K₁ * (1 + A₁)))) * rspan γ ℓ s₀ s₁ (Metric.closedBall x r₂) := by
  have hA0 : 0 < A := by linarith
  set r : ℕ → ℝ := fun j => A ^ (-(j : ℤ)) with hr
  set z : ℕ → Space d := fun j => Sep.site w A i₂ j x with hz
  set T : ℕ → ℝ := fun j => rspan γ ℓ s₀ s₁ (Metric.closedBall (z j) (5 * r j)) with hT
  have rpos : ∀ j, 0 < r j := fun j => zpow_pos hA0 _
  have rstep : ∀ j, 1 ≤ j → r (j - 1) = A * r j := fun j hj => by
    simp only [hr]; rw [Nat.cast_sub hj, Nat.cast_one, ← zpow_one_add₀ hA0.ne']; congr 1; ring
  have rstep' : ∀ j, 1 ≤ j → 2 * r j ≤ r (j - 1) := fun j hj => by rw [rstep j hj]; exact mul_le_mul_of_nonneg_right hA (rpos j).le
  have ranti : ∀ j, i₁ < j → 2 * r j ≤ r i₁ := fun j hj => (rstep' j (by omega)).trans
    (zpow_le_zpow_right₀ (by linarith) (by omega))
  have hsite : ∀ j, j ≤ i₂ → ‖z j - x‖ ≤ 1 / 1000 * r j := fun j hj =>
    (Sep.norm_site_sub_le hw (by linarith) (by exact_mod_cast hj) x).trans (mul_le_mul_of_nonneg_right hw' (rpos j).le)
  have hnest : ∀ j ∈ Finset.Ioc i₁ i₂, Metric.closedBall (z j) (7 * r j) ⊆ Metric.closedBall (z (j - 1)) (5 * r (j - 1)) := fun j hj => by
    have hj := Finset.mem_Ioc.1 hj
    refine Metric.closedBall_subset_closedBall' ?_
    have h2 := hsite j hj.2
    have h3 := hsite (j - 1) (by omega)
    have h4 := rstep' j (by omega)
    have h5 : dist (z j) (z (j - 1)) ≤ ‖z j - x‖ + ‖z (j - 1) - x‖ := by rw [← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle_right _ _ _
    linarith [rpos j, rpos (j - 1)]
  have hstep : ∀ j ∈ Finset.Ioc i₁ i₂, T j ≤ T (j - 1) := fun j hj =>
    rspan_mono h.mono ((Metric.closedBall_subset_closedBall (by linarith [rpos j])).trans (hnest j hj))
  have hgood : ∀ j ∈ Finset.Ioc i₁ i₂, G j → T j ≤ K₁ * A₁ / (1 + K₁ * A₁) * T (j - 1) := fun j hj hg => by
    have hj' := Finset.mem_Ioc.1 hj
    have h2 := hsite j hj'.2
    have h3 := ranti j hj'.1
    have h4 : 12 * r j ≤ u := by linarith
    have hsub : ∀ y, ‖y - z j‖ ≤ 8 * r j → y ∈ Metric.ball x u := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub y (z j) x
      linarith [rpos j]
    have hfar : ∀ s, u ≤ ‖γ s - x‖ → 7 * r j ≤ ‖γ s - z j‖ := fun s hs => by
      have := norm_sub_le_norm_sub_add_norm_sub (γ s) (z j) x
      linarith [rpos j]
    have hrun : IsRun D (cband .round (z j) (r j) 6 7) (oband .round (z j) (r j) (11 / 2) 8) K₁ γ ℓ s₀ s₁ :=
      h.mono_sets (fun y hy => hsub y (by have : ‖y - z j‖ ≤ r j * 7 := hy.2; linarith [rpos j])) (fun y hy => hsub y (by have : ‖y - z j‖ < r j * 8 := hy.2; linarith)) le_rfl
    exact span_contract hrun (rpos j) (by linarith) hA₁ (hfar _ h0) (hfar _ h1) (hG j hj hg) (hnest j hj)
  have hKA : 0 ≤ K₁ * A₁ := by positivity
  have hq : 0 ≤ K₁ * A₁ / (1 + K₁ * A₁) := by positivity
  have hit := iterate hq i₂ h12.le hstep hgood
  have hcard : 1 / 2 * ((i₂ : ℝ) - i₁) ≤ ((Finset.Ioc i₁ i₂).filter G).card := by
    have e := Finset.card_filter_add_card_filter_not (s := Finset.Ioc i₁ i₂) G
    rw [Nat.card_Ioc] at e
    have e' : (((Finset.Ioc i₁ i₂).filter G).card : ℝ) + ((Finset.Ioc i₁ i₂).filter fun j => ¬ G j).card = (i₂ : ℝ) - i₁ := by
      rw [← Nat.cast_sub h12.le]; exact_mod_cast e
    linarith
  have hqe : K₁ * A₁ / (1 + K₁ * A₁) ≤ Real.exp (-(1 / (K₁ * (1 + A₁)))) := by
    have e1 : K₁ * A₁ / (1 + K₁ * A₁) = -(1 / (1 + K₁ * A₁)) + 1 := by field_simp; ring
    rw [e1]
    refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hpow : (K₁ * A₁ / (1 + K₁ * A₁)) ^ ((Finset.Ioc i₁ i₂).filter G).card ≤ Real.exp (-(((i₂ : ℝ) - i₁) / (2 * K₁ * (1 + A₁)))) := by
    refine (pow_le_pow_left₀ hq hqe _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have hp : 0 ≤ 1 / (K₁ * (1 + A₁)) := by positivity
    have := mul_le_mul_of_nonneg_right hcard hp
    have e2 : 1 / 2 * ((i₂ : ℝ) - i₁) * (1 / (K₁ * (1 + A₁))) = ((i₂ : ℝ) - i₁) / (2 * K₁ * (1 + A₁)) := by field_simp
    rw [e2] at this
    linarith
  have hT0 : 0 ≤ T i₁ := rspan_nonneg h.mono _
  have hin : rspan γ ℓ s₀ s₁ (Metric.closedBall x r₁) ≤ T i₂ := by
    refine rspan_mono h.mono (Metric.closedBall_subset_closedBall' ?_)
    rw [dist_comm, dist_eq_norm]
    have h2 := hsite i₂ le_rfl
    have h3 : r₁ ≤ r i₂ := hr₁
    linarith [rpos i₂]
  have hout : T i₁ ≤ rspan γ ℓ s₀ s₁ (Metric.closedBall x r₂) := by
    refine rspan_mono h.mono (Metric.closedBall_subset_closedBall' ?_)
    rw [dist_eq_norm]
    have h2 := hsite i₁ h12.le
    have h3 : 6 * r i₁ ≤ r₂ := hr₂
    linarith [rpos i₁]
  calc _ ≤ T i₂ := hin
    _ ≤ _ := hit
    _ ≤ Real.exp (-(((i₂ : ℝ) - i₁) / (2 * K₁ * (1 + A₁)))) * T i₁ := mul_le_mul_of_nonneg_right hpow hT0
    _ ≤ _ := mul_le_mul_of_nonneg_left hout (Real.exp_pos _).le

/-- **the levels** between the radii `r₁` and `r₂` -/
theorem levels {A N r₁ r₂ : ℝ} (hA : 2 ≤ A) (hN : 1 ≤ N) (h0 : 0 < r₁) (h1 : r₁ ≤ Real.exp (-(32 * (Real.log A + 1) * N))) (h2 : r₁ ^ (7 / 8 : ℝ) ≤ r₂) (h3 : r₂ ≤ 1) :
    ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ N ≤ i₂ ∧ (i₂ : ℝ) ≤ 16 * ((i₂ : ℝ) - i₁) ∧ 6 * A ^ (-(i₁ : ℤ)) ≤ r₂ ∧ r₁ ≤ A ^ (-(i₂ : ℤ)) ∧ Real.log (r₂ / r₁) ≤ 2 * Real.log A * ((i₂ : ℝ) - i₁) := by
  have hA0 : 0 < A := by linarith
  have hr2 : 0 < r₂ := (Real.rpow_pos_of_pos h0 _).trans_le h2
  have hl : 0 < Real.log A := Real.log_pos (by linarith)
  obtain ⟨l, hl'⟩ : ∃ l, Real.log A = l := ⟨_, rfl⟩
  rw [hl'] at hl h1 ⊢
  obtain ⟨y, hy⟩ : ∃ y, Real.log r₁ = -y := ⟨-Real.log r₁, by ring⟩
  obtain ⟨s, hs⟩ : ∃ s, Real.log r₂ = -s := ⟨-Real.log r₂, by ring⟩
  have e1 : 32 * (l + 1) * N ≤ y := by have := Real.log_le_log h0 h1; rw [Real.log_exp, hy] at this; linarith
  have e2 : s ≤ 7 / 8 * y := by have := Real.log_le_log (Real.rpow_pos_of_pos h0 _) h2; rw [Real.log_rpow h0, hy, hs] at this; linarith
  have e3 : 0 ≤ s := by have := Real.log_nonpos hr2.le h3; linarith
  have e4 : 32 * (l + 1) ≤ y := by nlinarith
  have e5 : 32 * l * N ≤ y := by nlinarith
  have hy0 : 0 ≤ y / l := div_nonneg (by linarith) hl.le
  have a1 := Nat.floor_le hy0
  have a2 := Nat.lt_floor_add_one (y / l)
  have a3 := Nat.le_ceil ((2 + s) / l)
  have a4 := Nat.ceil_lt_add_one (a := (2 + s) / l) (by positivity)
  set i₂ := ⌊y / l⌋₊
  set i₁ := ⌈(2 + s) / l⌉₊
  rw [le_div_iff₀ hl] at a1
  rw [div_lt_iff₀ hl] at a2
  rw [div_le_iff₀ hl] at a3
  have a4' : (i₁ : ℝ) * l < 2 + s + l := by
    have := mul_lt_mul_of_pos_right a4 hl
    rwa [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at this
  have b1 : (y - s) / 2 ≤ ((i₂ : ℝ) - i₁) * l := by nlinarith
  have hx : ∀ i : ℕ, A ^ (-(i : ℤ)) = Real.exp (-(i * l)) := fun i => by
    rw [← Real.exp_log (zpow_pos hA0 _), Real.log_zpow, hl']; push_cast; ring_nf
  refine ⟨i₁, i₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < ((i₂ : ℝ) - i₁) * l := by linarith
    have := pos_of_mul_pos_left this hl.le
    exact_mod_cast sub_pos.1 this
  · refine le_of_mul_le_mul_right ?_ hl
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hl
    nlinarith
  · rw [hx]
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    calc 6 * Real.exp (-(i₁ * l)) ≤ Real.exp 2 * Real.exp (-(i₁ * l)) := by gcongr
      _ = Real.exp (2 - i₁ * l) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
      _ = r₂ := by rw [← hs, Real.exp_log hr2]
  · rw [hx, ← Real.exp_log h0, hy]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [Real.log_div hr2.ne' h0.ne', hy, hs]
    linarith

/-- **the thresholds of `StD4`(b)**: the last hypothesis of `DSeam.reg_of_span` for the depth of `StD4` -/
theorem depth {C₀ C N M u c K₁ F : ℝ} (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 2 * C₀ + 3 + 8 / c ≤ C) (hN : 1 ≤ N) (hM : 1 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1) (hK : 1 ≤ K₁) (hF : 0 ≤ F)
    (k : ℕ) (hk : C * K₁ * (N + Real.log M + Real.log (1 / u)) + F ≤ k) :
    msh k ≤ Real.exp (-(C₀ * N)) ∧ msh k ^ (7 / 8 : ℝ) ≤ u ∧ msh k < u ∧ C₀ * N + F ≤ k ∧ Real.log M + c / K₁ * Real.log (1 / u) ≤ c / (4 * K₁) * (k * Real.log 2) := by
  have hr := msh_pos k
  have hlr : Real.log (msh k) = -(k * Real.log 2) := by rw [msh, Real.log_pow, Real.log_inv]; ring
  have hl2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM
  obtain ⟨v, hv⟩ : ∃ v, Real.log (1 / u) = v := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [← hv]; exact Real.log_nonneg ((one_le_div hu).2 hu1)
  have hlu : Real.log u = -v := by rw [← hv, one_div, Real.log_inv, neg_neg]
  rw [hv] at hk ⊢
  have h8 : 0 < 8 / c := by positivity
  set Y := N + Real.log M + v with hY
  have hY1 : 1 ≤ Y := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hKY : C * Y ≤ C * K₁ * Y := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hC0 (by linarith : 0 ≤ Y))
    linarith
  have hk1 : C * Y ≤ k := by linarith
  have g1 : (2 * C₀ + 3) * Y ≤ C * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have g2 : C₀ * N ≤ C₀ * Y := mul_le_mul_of_nonneg_left (by linarith) hC₀
  have g3 : 0 ≤ C₀ * Y := by positivity
  have g4 : (k : ℝ) / 2 ≤ k * Real.log 2 := by have := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) k); linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.exp_log hr, hlr]; exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.exp_log (Real.rpow_pos_of_pos hr _), Real.log_rpow hr, hlr, ← Real.exp_log hu, hlu]; exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.log_lt_log_iff hr hu, hlr, hlu]; linarith
  · linarith
  · have hK0 : 0 < K₁ := by linarith
    have k1 : c / K₁ ≤ 1 := by rw [div_le_one hK0]; linarith
    have k2 : c / K₁ * v ≤ v := by have := mul_le_mul_of_nonneg_right k1 hv0; linarith
    have k3 : 8 / c * K₁ * Y ≤ k := by
      have : 8 / c * K₁ * Y ≤ C * K₁ * Y := by gcongr; linarith
      linarith
    have k4 : c / (4 * K₁) * (8 / c * K₁ * Y / 2) = Y := by field_simp; norm_num
    have k5 : c / (4 * K₁) * (8 / c * K₁ * Y / 2) ≤ c / (4 * K₁) * (k * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- the local estimates of `StD1` with a larger constant `C` -/
theorem locEv_mono {M : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b₁ c₁ ρ L w₀ N C C' : ℝ} {Φ : ℝ → ℝ} (h : LocEv M φ g χ t b₁ c₁ ρ L w₀ C N Φ) (hN : 0 ≤ N) (hC : C ≤ C') :
    LocEv M φ g χ t b₁ c₁ ρ L w₀ C' N Φ where
  low x hx y hy := le_trans (ENNReal.ofReal_le_ofReal (by
    have h2 : 0 ≤ min ‖x - y‖ 1 ^ b₁ := Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _
    gcongr)) (h.low x hx y hy)
  avg k hk x hx := (h.avg k hk x hx).trans (by gcongr)
  exit ε h1 h2 k hk := h.exit ε h1 h2 k (le_trans (by gcongr) hk)
  join δ H k₀ h1 h2 h3 k hk x hx y hy a1 a2 a3 := (h.join δ H k₀ h1 h2 h3 k (le_trans (by gcongr) hk) x hx y hy a1 a2 a3).trans (by gcongr)
  reach δ H k₀ h1 h2 h3 k hk x hx a1 := by
    obtain ⟨y, hy, h4⟩ := h.reach δ H k₀ h1 h2 h3 k (le_trans (by gcongr) hk) x hx a1
    exact ⟨y, hy, h4.trans (by gcongr)⟩
  route δ H k₀ h1 h2 h3 σ a1 a2 a3 a4 := (h.route δ H k₀ h1 h2 h3 σ a1 a2 a3 a4).trans (by gcongr)

end ChargeContinuity.D4
