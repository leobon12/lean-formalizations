import AlmostSureLFPP.MsoUnit
import AlmostSureLFPP.SkelChB2

/-!
# Step B5, part 3: polynomial bounds for the units

`upper_one`: `s_1(v) ≤ C₁`. `lower_one`: B4a joins two cubes on the two sides of `A_1(0)`, so `1/Λ ≤ H Σ_{1≤j≤n} s_j(v) ≤ H n C₁^n s_1(v)`. `main_a : StB4a d → StB5u d` by `sT_add`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox latPt roundLat)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (normLGFLaw sphereAvg)
open scoped ENNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ}

/-- three events of small probability do not cover the space -/
theorem exists_out {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} {x : ℝ} (hx : x < 1) (hA : P A ≤ ENNReal.ofReal x) : ∃ ω, ω ∉ A := by
  by_contra! h
  have h1 : A = univ := eq_univ_of_forall h
  rw [h1, measure_univ, ENNReal.one_le_ofReal] at hA
  linarith

theorem rad_one : (rad 1 : ℝ) = 1 / 2 := by rw [rad_eq]; norm_num

theorem upper_one [NeZero d] (hd : 2 ≤ d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ Λ : ℝ, 0 < ψ → 1 ≤ Λ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Adm o ρ₀ → (∀ ε, 0 < a ε) → 1 ≤ v →
      W.Pkg o ψ a D Λ p₀ v → W.Pkg o ψ a D Λ p₀ (v - 1) → sT a v 1 ≤ C₁ := by
  classical
  let G : Finset (HigherDimLFPP.Perc.Zd d) := Low.sites d 1 (1 / 2)
  let p : ℝ := 1 / (4 * (G.card + 1))
  have hN : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
  have hp : 0 < p := by positivity
  refine ⟨p, hp, fun ψ Λ hψ hΛ => ?_⟩
  obtain ⟨B, hB⟩ := exists_tight_all hd G (f := fun z g => sphereAvg g (rad 1) (latPt (1 / 2) z)) (fun z => HigherDimLQGMetric.measurable_sphereAvg_left _ _) hp
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨max 1 (2 * Λ * Λ * Real.exp (ψ * B)), le_max_left _ _, ?_⟩
  intro q D hD Ω _ P _ W o ρ₀ a v ho ha hv h1 h2
  have h2' : W.Pkg o ψ a D Λ p (v - (1 : ℕ)) := by rwa [Nat.cast_one]
  let A₁ : HigherDimLFPP.Perc.Zd d → Set Ω := fun z => {ω | ¬ ENNReal.ofReal (Λ⁻¹ * (sT a v 1 * Real.exp (ψ * sphereAvg (W.h ω) (rad 1) (latPt (1 / 2) z)))) ≤ cr (W.T o ψ a v ω) (latPt (1 / 2) z) (rad 1)}
  let A₂ : HigherDimLFPP.Perc.Zd d → Set Ω := fun z => {ω | sphereAvg (W.h ω) (rad 1) (latPt (1 / 2) z) ≤ -B}
  have e1 : ∀ z ∈ G, P (A₁ z ∪ A₂ z) ≤ ENNReal.ofReal (p + p) := fun z hz => by
    rw [ENNReal.ofReal_add hp.le hp.le]
    refine (measure_union_le _ _).trans (add_le_add (low_T hd W hD ho ha _ 1 (by exact_mod_cast hv) h2') ?_)
    have h3 := law_h (P := P) hd W (S := {g | sphereAvg g (rad 1) (latPt (1 / 2) z) ≤ -B}) (measurableSet_le (HigherDimLQGMetric.measurable_sphereAvg_left _ _) measurable_const)
    exact h3.le.trans (hB z hz)
  have e2 : P ({ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v)} ∪ ⋃ z ∈ G, A₁ z ∪ A₂ z) ≤ ENNReal.ofReal (p + G.card * (p + p)) := by
    rw [ENNReal.ofReal_add hp.le (by positivity), ENNReal.ofReal_mul hN, ENNReal.ofReal_natCast]
    refine (measure_union_le _ _).trans (add_le_add h1 ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum e1).trans ?_)))
    rw [Finset.sum_const, nsmul_eq_mul]
  have hlt : p + G.card * (p + p) < 1 := by
    have : p + G.card * (p + p) ≤ 2 * (p * (G.card + 1)) := by nlinarith
    have h4 : p * (G.card + 1) = 1 / 4 := by simp only [p]; field_simp
    linarith
  obtain ⟨ω, hω⟩ := exists_out hlt e2
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hω
  have hpk : PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v) := not_not.1 hω.1
  obtain ⟨Q, s, t, hQ, hs, ht, -, hL⟩ := exists_curve_set (hpk.half_T.cross_upper.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith : Λ < 2 * Λ)))
  have hc : ContinuousOn Q (Icc s t) := eucCont_T ψ _ Q s t hQ hL.ne_top
  let z := roundLat (1 / 2) (Q s)
  have hz1 : latPt (1 / 2) z ∈ cbox (0 : Space d) 1 := Low.site_mem (by norm_num) hs.1
  have hzG : z ∈ G := Low.mem_sites (by norm_num) hz1
  have hz2 : Q s ∈ cbox (latPt (1 / 2) z) (1 / 2) := Low.mem_cbox_site (by norm_num) _
  obtain ⟨g1, g2⟩ := hω.2 z hzG
  have g1' := not_not.1 g1
  have g2' : -B < sphereAvg (W.h ω) (rad 1) (latPt (1 / 2) z) := not_le.1 g2
  have h5 : cr (W.T o ψ a v ω) (latPt (1 / 2) z) (rad 1) ≤ (W.T o ψ a v ω).len Q s t := by
    refine cr_le_len (rad 1).2 hQ hc ⟨s, left_mem_Icc.2 hQ.1, by rw [rad_one]; exact hz2⟩ ⟨t, right_mem_Icc.2 hQ.1, fun hw => ht.2 fun i => ?_⟩
    have k1 := hw i
    rw [rad_one] at k1
    have k2 := hz1 i
    have k3 := abs_add_le (Q t i - latPt (1 / 2) z i) (latPt (1 / 2) z i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at k3
    linarith
  have h6 := (g1'.trans h5).trans hL.le
  have h7 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h6
  refine le_trans ?_ (le_max_right _ _)
  have h8 : Real.exp (-(ψ * B)) ≤ Real.exp (ψ * sphereAvg (W.h ω) (rad 1) (latPt (1 / 2) z)) := Real.exp_le_exp.2 (by nlinarith)
  have h9 := sT_pos ha v 1
  have h10 : Λ⁻¹ * (sT a v 1 * Real.exp (-(ψ * B))) ≤ 2 * Λ := le_trans (by gcongr) h7
  rw [Real.exp_neg, inv_mul_le_iff₀ hΛ0, mul_inv_le_iff₀ (Real.exp_pos _)] at h10
  linarith [h10]

/-- powers of the bounds for `s_1` -/
theorem prod_bounds {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (v : ℝ) (m : ℕ) (h : ∀ i < m, lo ≤ sT a (v - i) 1 ∧ sT a (v - i) 1 ≤ hi) : lo ^ m ≤ sT a v m ∧ sT a v m ≤ hi ^ m := by
  induction m with
  | zero => simp [sT, rad, div_self (ha _).ne']
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (by omega)
    obtain ⟨h3, h4⟩ := h m (by omega)
    have h5 := sT_pos ha v m
    have h6 := sT_pos ha (v - m) 1
    rw [sT_add ha, pow_succ, pow_succ]
    exact ⟨mul_le_mul h1 h3 hlo h5.le, mul_le_mul h2 h4 h6.le (by positivity)⟩

/-- the crossing cost bounds distances across the shell -/
theorem cr_le_set {F : ExtMetric (Space d)} (hE : EucCont F) {z : Space d} {r : ℝ} (hr : 0 < r) {V A B : Set (Space d)} (hA : A ⊆ cbox z r) (hB : ∀ y ∈ B, y ∉ obox z (2 * r)) : cr F z r ≤ intSetDist F V A B := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨Q, s, t, hQ, hs, ht, -, hL⟩ := exists_curve_set hc
  exact (cr_le_len hr hQ (hE Q s t hQ hL.ne_top) ⟨s, left_mem_Icc.2 hQ.1, hA hs⟩ ⟨t, right_mem_Icc.2 hQ.1, hB _ ht⟩).trans_lt hL

theorem isConnected_obox (r : ℝ) (hr : 0 < r) : IsConnected (obox (0 : Space d) r) := by
  refine ⟨⟨0, fun i => by simpa using hr⟩, Convex.isPreconnected ?_⟩
  intro x hx y hy s t hs ht hst i
  have h1 := hx i
  have h2 := hy i
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [abs_lt] at h1 h2 ⊢
  rcases hs.eq_or_lt with rfl | hs'
  · obtain rfl : t = 1 := by linarith
    constructor <;> linarith
  · constructor <;> nlinarith

theorem vk_shift {ρ₀ v : ℝ} {n : ℕ} (h : ((n : ℝ) + 1) * vk ρ₀ ≤ v) : vk ρ₀ ≤ v - n := by
  have h1 := four_le_vk ρ₀
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `StB4a` with a side condition `Q ψ q` (nothing, or "`q` is the charge") -/
def B4aP (d : ℕ) [NeZero d] (Q : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Q ψ q → IsLQGMetric ψ q D → ∀ (Λ η p : ℝ) (m₀ : ℕ) (U K₀ : Set (Space d)), 1 ≤ Λ → 0 < η → 0 < p → IsOpen U → IsConnected U → IsCompact K₀ → K₀ ⊆ U →
  ∃ (n : ℕ) (H v₁ : ℝ), m₀ ≤ n ∧ 0 < H ∧ 1 ≤ v₁ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    P {ω | ¬ ∀ x ∈ K₀, ∀ y ∈ K₀, intSetDist (W.M D ω) U (cbox x η) (cbox y η) ≤ ENNReal.ofReal H ∧ intSetDist (W.T o ψ a v ω) U (cbox x η) (cbox y η) ≤ ENNReal.ofReal (H * ∑ j ∈ Finset.Icc m₀ n, sT a v j)} ≤ ENNReal.ofReal p

/-- `StB5u` with a side condition -/
def B5uP (d : ℕ) [NeZero d] (Q : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Q ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ A₁ v₁ : ℝ, 1 ≤ A₁ ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ m : ℕ, 2 * (m : ℝ) ≤ v → A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * m)) ≤ sT a v m ∧ sT a v m ≤ A₁ * (2 : ℝ) ^ (A₁ * m)

theorem core_a (d : ℕ) [NeZero d] {Q : ℝ → ℝ → Prop} (h4 : B4aP d Q) : B5uP d Q := by
  intro hd k
  obtain ⟨p₁, hp₁, H1⟩ := upper_one (d := d) hd
  obtain ⟨p₂, hp₂, H2⟩ := h4 hd k
  refine ⟨min (min p₁ p₂) (1 / 4), by positivity, fun ψ q D hQ hD Λ hΛ => ?_⟩
  have hψ := psi_pos hD
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C₁, hC₁, H1⟩ := H1 ψ Λ hψ hΛ
  let y₀ : Space d := WithLp.toLp 2 fun _ => 5 / 2
  obtain ⟨n, H, v₁, hn, hH, hv₁, H2⟩ := H2 ψ q D hQ hD Λ (1 / 4) (1 / 4) 1 (obox 0 3) {0, y₀} hΛ (by norm_num) (by norm_num) (HigherDimLFPP.DGZ.isOpen_obox _ _) (isConnected_obox 3 (by norm_num)) (Set.toFinite _).isCompact (by
    rintro x (rfl | rfl) i
    · simp
    · simp only [y₀, PiLp.zero_apply, sub_zero]; norm_num [abs_of_pos])
  -- one step
  let c₁ : ℝ := (Λ * H * (n * C₁ ^ n))⁻¹
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc₁ : 0 < c₁ := by positivity
  have up : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ (min (min p₁ p₂) (1 / 4)) v → vk ρ₀ ≤ v - 1 → sT a v 1 ≤ C₁ := by
    intro Ω _ P _ W o ρ₀ a v hW hv
    have h1 := four_le_vk ρ₀
    have hle : min (min p₁ p₂) (1 / 4) ≤ p₁ := (min_le_left _ _).trans (min_le_left _ _)
    exact H1 q D hD P W o ρ₀ a v hW.adm hW.nrm (by linarith) ((hW.pkg v ⟨by linarith, le_rfl⟩).mono hΛ0 le_rfl hle) ((hW.pkg (v - 1) ⟨hv, by linarith⟩).mono hΛ0 le_rfl hle)
  have low : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ (min (min p₁ p₂) (1 / 4)) v → (v₁ + n + 1) * vk ρ₀ ≤ v → c₁ ≤ sT a v 1 := by
    intro Ω _ P _ W hk o ρ₀ a v hW hv
    have h1 := four_le_vk ρ₀
    have hv2 : v₁ * vk ρ₀ ≤ v := le_trans (by gcongr; linarith) hv
    have hv3 : vk ρ₀ ≤ v - n := vk_shift (le_trans (by gcongr; linarith) hv)
    have h2 := H2 P W hk o ρ₀ a v (hW.mono hΛ0 le_rfl ((min_le_left _ _).trans (min_le_right _ _)) le_rfl) hv2
    have h3 : W.Pkg o ψ a D Λ (1 / 4) v := (hW.pkg v ⟨by linarith, le_rfl⟩).mono hΛ0 le_rfl (min_le_right _ _)
    obtain ⟨ω, hω⟩ := exists_out (P := P) (x := 1 / 4 + 1 / 4) (by norm_num) ((measure_union_le _ _).trans ((add_le_add h3 h2).trans (ENNReal.ofReal_add (by norm_num) (by norm_num)).ge))
    simp only [mem_union, not_or] at hω
    have hpk : PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v) := not_not.1 hω.1
    have h4 := ((not_not.1 hω.2) 0 (Or.inl rfl) y₀ (Or.inr rfl)).2
    have h5 : ENNReal.ofReal Λ⁻¹ ≤ cr (W.T o ψ a v ω) 0 1 := by
      have h6 := cross_le_cr (F := W.T o ψ a v ω) (NonposCharge.pathMet_isLength ψ _) (eucCont_T ψ _) (z := 0) one_pos
      rw [mul_one] at h6
      exact hpk.half_T.cross_lower.trans h6
    have h6 := (h5.trans (cr_le_set (eucCont_T ψ _) one_pos (fun x hx i => (hx i).trans (by norm_num)) fun y hy hy' => by
      have i : Fin d := ⟨0, by omega⟩
      have k1 := abs_le.1 (hy i)
      have k2 := abs_lt.1 (hy' i)
      simp only [y₀, PiLp.zero_apply, sub_zero] at k1 k2
      linarith)).trans h4
    have hs : ∀ j ∈ Finset.Icc 1 n, sT a v j ≤ sT a v 1 * C₁ ^ n := fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
      obtain ⟨i, rfl⟩ : ∃ i, j = 1 + i := ⟨j - 1, by omega⟩
      have hin : ((1 + i : ℕ) : ℝ) ≤ n := by exact_mod_cast j2
      push_cast at hin
      rw [sT_add hW.nrm, Nat.cast_one]
      have k3 := (prod_bounds hW.nrm (lo := 0) le_rfl (by linarith : (0 : ℝ) ≤ C₁) (v - 1) i fun l hl => ⟨(sT_pos hW.nrm _ _).le, up P W o ρ₀ a (v - 1 - l) (hW.mono hΛ0 le_rfl le_rfl (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith)) (by
        have : (l : ℝ) + 1 ≤ i := by exact_mod_cast hl
        linarith)⟩).2
      exact mul_le_mul_of_nonneg_left (k3.trans (pow_le_pow_right₀ hC₁ (by omega))) (sT_pos hW.nrm _ _).le
    have h7 : ∑ j ∈ Finset.Icc 1 n, sT a v j ≤ n * (sT a v 1 * C₁ ^ n) := by
      have := Finset.sum_le_card_nsmul _ _ _ hs
      rwa [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
    have hs1 := sT_pos hW.nrm v 1
    have h8 : Λ⁻¹ ≤ H * (n * (sT a v 1 * C₁ ^ n)) := by
      have := h6.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h7 hH.le))
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    change (Λ * H * (n * C₁ ^ n))⁻¹ ≤ _
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    rw [inv_le_iff_one_le_mul₀ hΛ0] at h8
    calc (1 : ℝ) ≤ _ := h8
      _ = _ := by ring
  -- the exponent
  let L : ℝ := Real.log 2
  have hL : 0 < L := Real.log_pos one_lt_two
  let A₁ : ℝ := max 1 (max (Real.log C₁ / L) (-Real.log c₁ / L))
  have hA1 : (1 : ℝ) ≤ A₁ := le_max_left _ _
  have hA2 : C₁ ≤ (2 : ℝ) ^ A₁ := by
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_rpow two_pos, ← div_le_iff₀ hL]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : (2 : ℝ) ^ (-A₁) ≤ c₁ := by
    rw [← Real.log_le_log_iff (by positivity) hc₁, Real.log_rpow two_pos, neg_mul, neg_le, ← div_le_iff₀ hL]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A₁, 2 * (v₁ + n + 1), hA1, by nlinarith, ?_⟩
  intro Ω _ P _ W hk o ρ₀ a v hW hv m hm
  have h1 := four_le_vk ρ₀
  obtain ⟨b1, b2⟩ := prod_bounds hW.nrm hc₁.le (by linarith : (0 : ℝ) ≤ C₁) v m fun i hi => by
    have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h2 : (v₁ + n + 1) * vk ρ₀ ≤ v / 2 := by linarith
    have h3 : vk ρ₀ ≤ (v₁ + n + 1) * vk ρ₀ := le_mul_of_one_le_left (by linarith) (by linarith)
    have hW' : W.Fam o ψ a D ρ₀ Λ (min (min p₁ p₂) (1 / 4)) (v - i) := hW.mono hΛ0 le_rfl le_rfl (by linarith)
    exact ⟨low P W hk o ρ₀ a (v - i) hW' (by linarith), up P W o ρ₀ a (v - i) hW' (by linarith)⟩
  have e1 : (2 : ℝ) ^ (A₁ * m) = ((2 : ℝ) ^ A₁) ^ m := Real.rpow_mul_natCast two_pos.le _ _
  have e2 : (2 : ℝ) ^ (-(A₁ * m)) = ((2 : ℝ) ^ (-A₁)) ^ m := by rw [← neg_mul]; exact Real.rpow_mul_natCast two_pos.le _ _
  constructor
  · rw [e2]
    exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hA1)).trans ((pow_le_pow_left₀ (by positivity) hA3 m).trans b1)
  · rw [e1]
    exact b2.trans ((pow_le_pow_left₀ (by linarith) hA2 m).trans (le_mul_of_one_le_left (by positivity) hA1))

/-- **B5u** -/
theorem main_a (d : ℕ) [NeZero d] (h4 : Skel.StB4a d) : Skel.StB5u d := by
  have h := core_a d (Q := fun _ _ => True) fun hd k => let ⟨p, hp, h⟩ := h4 hd k; ⟨p, hp, fun ψ q D _ hD => h ψ q D hD⟩
  exact fun hd k => let ⟨p, hp, h⟩ := h hd k; ⟨p, hp, fun ψ q D hD => h ψ q D trivial hD⟩

end AlmostSureLFPP.Mso
