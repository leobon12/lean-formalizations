import NonposCharge.Proofs.S08CoaPro
import NonposCharge.Proofs.S06Mom

/-!
# Proposition 6.4 (`prop:coarse`): the coarse comparison
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S08Coa

variable {d : ℕ} [NeZero d]

theorem inserted_eq_sub {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (x y z : Space d) (ω : Ω) :
    S.inserted ξ t x y z ω = S.H 0 t z ω - insertion S ξ 0 t x y z := by
  unfold Setup.inserted insertion; ring

theorem continuous_inserted {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (x y : Space d) (ω : Ω) :
    Continuous fun z => S.inserted ξ t x y z ω := by
  simp only [inserted_eq_sub]
  exact (S.continuous_H t.coe_nonneg ω).sub (continuous_insertion S ξ t.coe_nonneg x y)

/-- The estimate for almost every outcome outside of the exceptional event. The points `x, y` are in `C_{R-1}`. -/
theorem outcome (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₁ : ℝ) {R : ℝ} (hR : 1 < R)
    {P₀ : Polynomial ℝ} (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁ : ℕ, ∀ (m₀ : ℕ), n₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₁ B → ∀ (m : ℕ) (s : ℝ≥0), 1 ≤ m → s ∈ Θ → s + m ∈ Θ → 0 < K₁ →
        ∀ x ∈ cbox (0 : Space d) (R - 1), ∀ y ∈ cbox (0 : Space d) (R - 1), 1 ≤ ‖y - x‖ → ∀ᵐ ω ∂P,
          X.depth ⟨S06Mom.geo d (R - 1) (by linarith), C₀, P₀, m₀, B⟩ (s + m) ω ≤ m →
          (∀ a ∈ (S06Mom.geo d (R - 1) (by linarith)).domPlus, ∀ b ∈ (S06Mom.geo d (R - 1) (by linarith)).domPlus,
            (∀ i, |a i - b i| ≤ 16 * P₀.eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) → |S.H 0 m a ω - S.H 0 m b ω| ≤ Real.log 2 * δ / (8 * ξ) * m) →
          weightedDistanceIn ξ (fun z => S.inserted ξ (s + m) x y z ω) (cbox 0 R) x y ≤
            ENNReal.ofReal ((2 : ℝ) ^ (δ * (m : ℝ)) * B s) * weightedDistanceIn ξ (fun z => S.inserted ξ m x y z ω) (cbox 0 R) x y +
            ENNReal.ofReal (K₁ * (2 : ℝ) ^ (-((chi K ξ + 1 / 100) * (m : ℝ))) * B s *
              ∑ j ∈ Finset.Icc m ⌊s + m⌋₊, (2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j x ω)) +
            ENNReal.ofReal (K₁ * (2 : ℝ) ^ (-((chi K ξ + 1 / 100) * (m : ℝ))) * B s *
              ∑ j ∈ Finset.Icc m ⌊s + m⌋₊, (2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j y ω)) := by
  obtain ⟨-, -, ⟨hβ, -⟩, -⟩ := parameter_margins hd K hξ hq
  have hR1 : 0 < R - 1 := by linarith
  set G := S06Mom.geo d (R - 1) hR1 with hG
  have hdom : G.dom = obox 0 R := by change obox 0 (R - 1 + 1) = _; rw [sub_add_cancel]
  obtain ⟨n₁, hn₁⟩ := chains hd hξ hq G K₁ hP₀ hC₀
  obtain ⟨n₂, hn₂⟩ := S05Cor.exists_good (K := K) hd hξ G K₁ hP₀ hC₀
  obtain ⟨Ci, -, hins⟩ := insertion_log_lower hd K (Polynomial.C (Real.sqrt d) * P₀)
  obtain ⟨n₃, hn₃⟩ := S06Tam.exists_log_small (ξ * betaPar d ξ * Ci)
  obtain ⟨Cc, hCc, hcov⟩ := cov_osc hd K (Polynomial.C (Real.sqrt d * 16) * P₀)
  obtain ⟨n₄, hn₄⟩ := kap_le (d := d) hξ hδ (2 * betaPar d ξ * Cc) (C₀ := C₀) P₀
  refine ⟨n₁ + n₂ + n₃ + n₄, fun m₀ hm₀ Ω _ P S X Θ B hB m s hm hs ht hK x hx y hy hxy => ?_⟩
  set t : ℝ≥0 := s + m with htd
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  have hmt : (m : ℝ≥0) ≤ t := by rw [htd]; exact le_add_self
  have hmT : m ≤ ⌊t⌋₊ := Nat.le_floor hmt
  have hts : t - m = s := by rw [htd]; exact add_tsub_cancel_right _ _
  have hBs : 0 < B s := hB.pos s hs
  filter_upwards [hn₁ m₀ (by omega) X Θ B hB t ht, hn₂ m₀ (by omega) X Θ B hB t ht] with ω hch hgood hdep hosc
  have hm0 : m₀ ≤ m := (goodLevel_of_depth_le X D t ω hdep hmt).1
  have hcomp := (hP₀.component (X.labels D t ω) m G.isBounded_dom hmT (goodLevel_of_depth_le X D t ω hdep hmt).2.1).2
  choose v₀ hv₀ using hcomp
  obtain ⟨v, -, hg⟩ := hgood m hdep hmT v₀ fun x _ => hv₀ x
  have hins0 : ∀ z w, 0 ≤ betaPar d ξ * S.bandCov 0 t z w := fun z w => mul_nonneg hβ.le (bandCov_nonneg' S t.coe_nonneg z w)
  set g : Space d → ℝ := fun z => S.inserted ξ t x y z ω with hgd
  have hgc : Continuous g := continuous_inserted S ξ t x y ω
  -- Step 4
  have hend : ∀ w ∈ cbox (0 : Space d) (R - 1), (∀ z, g z ≤ S.H 0 t z ω - betaPar d ξ * S.bandCov 0 t z w) →
      weightedDistanceIn ξ g D.geo.dom (X.pt t m (v m w) ω) w ≤
        ENNReal.ofReal (K₁ * (2 : ℝ) ^ (-((chi K ξ + 1 / 100) * (m : ℝ))) * B s *
          ∑ j ∈ Finset.Icc m ⌊t⌋₊, (2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) := fun w hw hgw => by
    refine end_le hg hmT hw (by positivity) (fun j hj hjT => ?_) ?_ hgc hgw hβ (L := fun j => Ci * Real.log ((j : ℝ) + 2)) (fun j _ hj z hz => ?_) fun j hj => ?_
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h1 : ((m + i : ℕ) : ℝ≥0) ≤ t := (Nat.cast_le.2 hjT).trans (Nat.floor_le zero_le)
      have h2 : (i : ℝ≥0) ≤ s := by rw [htd, Nat.cast_add, add_comm s] at h1; exact le_of_add_le_add_left h1
      have h3 : t - ((m + i : ℕ) : ℝ≥0) = s - i := by rw [Nat.cast_add, ← tsub_tsub, hts]
      change B (t - ((m + i : ℕ) : ℝ≥0)) ≤ _
      rw [h3]
      refine (hB.sub_le s hs i h2).trans (le_of_eq ?_)
      have e : (chi K ξ + 1 / 100) * (i : ℝ) = -((chi K ξ + 1 / 100) * (m : ℝ)) + (chi K ξ + 1 / 100) * ((m + i : ℕ) : ℝ) := by push_cast; ring
      rw [e, Real.rpow_add two_pos]; ring
    · obtain ⟨⟨Q, p, h1, h2, h3⟩, -, -⟩ := hch w hw m hdep hmt _ (hg.near m le_rfl hmT w)
      exact ⟨Q, p, h1, h2, fun j hj hjT => ⟨(h3 j hj hjT).1, (h3 j hj hjT).2.1, (h3 j hj hjT).2.2.2⟩⟩
    · refine hins S j t ((Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)) z w ((norm_le_of_mem_cbox_S04Aco hz).trans_eq ?_)
      simp only [Con.rad, Polynomial.eval_mul, Polynomial.eval_C]; ring
    · have := hn₃ j (by omega)
      linarith
  have hE1 := hend x hx fun z => by have := hins0 z y; simp only [hgd, Setup.inserted]; linarith
  have hE2 := hend y hy fun z => by have := hins0 z x; simp only [hgd, Setup.inserted]; linarith
  rw [weightedDistanceIn_comm ξ hgc] at hE1
  -- Steps 2 and 3
  have hE3 := mid_le (f := fun z => S.inserted ξ m x y z ω) (g := g) hg hmT hR.le hdom (hg.rad_le m le_rfl) hx hy
    ((Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)).trans hxy) (continuous_inserted S ξ m x y ω) hgc (fun z => ?_)
    (err := Real.log 2 * δ / (8 * ξ) * m + 2 * betaPar d ξ * Cc * Real.log ((m : ℝ) + 2)) fun a ha b hb hab => ?_
  · have hκ := hn₄ m (by omega) D t rfl rfl (by rw [hts]; exact hBs)
    rw [hts] at hκ
    have hsub : D.geo.dom ⊆ cbox 0 R := by rw [show D.geo.dom = obox 0 R from hdom]; exact HigherDimLFPP.DGZ.obox_subset_cbox _ _
    refine (weightedDistanceIn_anti ξ g hsub x y).trans ((weightedDistanceIn_triangle ξ hgc _ _ (X.pt t m (v m x) ω) _).trans ((add_le_add hE1
      ((weightedDistanceIn_triangle ξ hgc _ _ (X.pt t m (v m y) ω) _).trans (add_le_add
        (hE3.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hκ) le_rfl)) hE2))).trans (le_of_eq ?_)))
    ring
  · have h1 := hg.split m hmT z
    have h2 := insertion_add S ξ (m.cast_nonneg (α := ℝ)) (by exact_mod_cast hmt : (m : ℝ) ≤ t) x y z
    have h3 := insertion_nonneg S hβ.le (by exact_mod_cast hmt : (m : ℝ) ≤ t) x y z
    simp only [hgd, inserted_eq_sub, NNReal.coe_natCast]
    linarith
  · have h1 := (abs_le.1 (hosc a ha b hb hab)).2
    have hn : ‖b - a‖ ≤ (Polynomial.C (Real.sqrt d * 16) * P₀).eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) :=
      (norm_le_of_mem_cbox_S04Aco (x := a) (w := b) fun i => by rw [abs_sub_comm]; exact hab i).trans_eq (by
        simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring)
    have h2 := mul_le_mul_of_nonneg_left (hcov S m hm b a x hn) hβ.le
    have h3 := mul_le_mul_of_nonneg_left (hcov S m hm b a y hn) hβ.le
    simp only [Setup.inserted, NNReal.coe_natCast]
    linarith

/-- The average over the outcomes: `T` is the exceptional event, `F ≤ a D' + M Σ + M Σ'` outside of `T`. -/
theorem average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {F D' U V : Ω → ℝ≥0∞} (hD' : Measurable D')
    (hU : Measurable U) (hV : Measurable V) {a b M e : ℝ≥0∞} {T₀ : Set Ω}
    (hgood : ∀ᵐ ω ∂P, ω ∉ T₀ → F ω ≤ a * D' ω + M * U ω + M * V ω) (hUb : M ^ p * ∫⁻ ω, U ω ^ p ∂P ≤ b ^ p) (hVb : M ^ p * ∫⁻ ω, V ω ^ p ∂P ≤ b ^ p)
    (hbad : ∀ T : Set Ω, P T = P T₀ → ∫⁻ ω in T, F ω ^ p ∂P ≤ e ^ p) :
    momNorm P p F ≤ ENNReal.ofReal (4 ^ (1 / p)) * (a * momNorm P p D' + b + e) := by
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by positivity)) (sum_root_le hp _ _ _)
  have hTm := measurableSet_toMeasurable P T₀
  rw [← lintegral_add_compl _ hTm, add_comm]
  refine add_le_add ?_ (hbad _ (measure_toMeasurable T₀))
  have hA : (a * momNorm P p D') ^ p = a ^ p * ∫⁻ ω, D' ω ^ p ∂P := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, momNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have h1 : ∫⁻ ω in (toMeasurable P T₀)ᶜ, F ω ^ p ∂P ≤ ∫⁻ ω, a ^ p * D' ω ^ p + M ^ p * U ω ^ p + M ^ p * V ω ^ p ∂P := by
    refine (lintegral_mono_ae ((ae_restrict_iff' hTm.compl).2 ?_)).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [hgood] with ω hω hωT
    refine (ENNReal.rpow_le_rpow (hω fun h => hωT (subset_toMeasurable P T₀ h)) hp.le).trans ?_
    refine (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add ((ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add ?_ ?_)) ?_) <;>
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  refine h1.trans ?_
  rw [lintegral_add_right _ ((hV.pow_const _).const_mul _), lintegral_add_right _ ((hU.pow_const _).const_mul _),
    lintegral_const_mul _ (hD'.pow_const _), lintegral_const_mul _ (hU.pow_const _), lintegral_const_mul _ (hV.pow_const _), hA]
  exact add_le_add (add_le_add le_rfl hUb) hVb

theorem measurable_inserted_dist (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (t : ℝ≥0) {R : ℝ} (hR : 0 < R) {x y : Space d} (hx : x ∈ cbox (0 : Space d) R) (hy : y ∈ cbox (0 : Space d) R) :
    Measurable fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 R) x y := by
  have h2 := (measurable_dist_sub hd hξ (openOrConvex_cbox (0 : Space d) hR) (continuous_insertion S ξ t.coe_nonneg x y) hx hy).comp (S.measurable_bandC 0 t)
  have h3 : (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 R) x y) =
      (fun g : C(Space d, ℝ) => weightedDistanceIn ξ (fun z => g z - insertion S ξ 0 t x y z) (cbox 0 R) x y) ∘ S.bandC 0 t := by
    funext ω
    simp only [Function.comp_apply, S.bandC_apply t.coe_nonneg, inserted_eq_sub]
  rw [h3]; exact h2

/-- Proposition 6.4 for large `m`, on a probability space with mesh points. -/
theorem coarse_mesh (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c C : ℝ) (m₁ : ℕ), 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (_ : MeshPoints S ξ) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₀ B → ∀ (m : ℕ) (s : ℝ≥0), m₁ ≤ m → 1 ≤ m → s ∈ Θ → s + m ∈ Θ →
        S.A ξ (s + m) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (δ * m) * B s) * S.A ξ m +
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * m) * B s) +
          ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) * B (s + m)) := by
  have hp := pPar_pos hξ
  have hp1 : pPar ξ ≤ 1 := by linarith [pPar_le ξ]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 1 ≤ ellZero d := by unfold ellZero; linarith
  have hr : ellZero d + 1 ≤ rZero d := by unfold ellZero rZero; nlinarith
  have hR : 1 < rZero d := by linarith
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨RK, hRK⟩ := exists_isKernelRadius K
  set K₁ := |K₀| + 1 with hK₁
  have hK : 0 < K₁ := by positivity
  set G := S06Mom.geo d (rZero d - 1) (by linarith) with hG
  obtain ⟨_, -, hM⟩ := good_depth_tail hd RK
  obtain ⟨C₀, hC₀, hM⟩ := hM K hRK ξ hξ hq G K₁ P₀ hP₀
  obtain ⟨c₁, D₁, hc₁, hD₁, htail⟩ := hM C₀ le_rfl
  obtain ⟨c₂, D₂, hc₂, hD₂, hosc⟩ := S05Mta.osc_tail K (div_pos (mul_pos (Real.log_pos one_lt_two) hδ) (by positivity) : 0 < Real.log 2 * δ / (8 * ξ)) G P₀
  obtain ⟨n₁, hn₁⟩ := outcome hd K hξ hq K₁ hR hP₀ hC₀ hδ
  obtain ⟨CM, hCM, hmom⟩ := inserted_distance_moments hd K hξ hq K₁
  obtain ⟨CS, hCS, hser⟩ := tail_moment hd K hξ hq
  set p := pPar ξ with hpd
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  set C₄ := (CM ^ (1 / 4 : ℝ) * (D₁ + D₂) ^ (3 / 4 : ℝ)) ^ (1 / p) with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set C₅ := K₁ * CS ^ (1 / p) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  set F₀ : ℝ := 4 ^ (1 / p) with hF₀
  have hF0 : 0 < F₀ := by positivity
  refine ⟨3 / (4 * p) * c, F₀ * (1 + C₅ + C₄), n₁, by positivity, by positivity, fun {Ω _ P} S X Θ B hB₀ m s hm hm1 hs ht => ?_⟩
  have hB : IsUpperProfile S ξ Θ K₁ B := ⟨hB₀.index, hB₀.pos, hB₀.A_le, fun s hs k hk => (hB₀.sub_le s hs k hk).trans (by
    have := hB₀.pos s hs
    have h1 : K₀ ≤ K₁ := by rw [hK₁]; linarith [le_abs_self K₀]
    gcongr)⟩
  have hBs : 0 < B s := hB.pos s hs
  have hBt : 0 < B (s + m) := hB.pos _ ht
  set y : Space d := ellZero d • e₁ d with hy
  have hy1 : y ∈ cbox (0 : Space d) (rZero d - 1) := fun i => by
    simp only [hy, e₁, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, sub_zero]
    split_ifs
    · rw [mul_one, abs_of_pos (by linarith)]; linarith
    · rw [mul_zero, abs_zero]; linarith
  have hx1 : (0 : Space d) ∈ cbox (0 : Space d) (rZero d - 1) := fun i => by rw [sub_self, abs_zero]; linarith
  have hxy : 1 ≤ ‖y - 0‖ := by rw [sub_zero, norm_ellZero_smul hd]; exact hl
  have hmt : (m : ℝ≥0) ≤ s + m := le_add_self
  set M : ℝ := K₁ * (2 : ℝ) ^ (-((chi K ξ + 1 / 100) * (m : ℝ))) * B s with hMd
  have hM0 : 0 ≤ M := by positivity
  set T₀ : Set Ω := {ω | ¬ X.depth ⟨G, C₀, P₀, n₁, B⟩ (s + m) ω ≤ m} ∪ {ω | ¬ ∀ a ∈ G.domPlus, ∀ b ∈ G.domPlus,
    (∀ i, |a i - b i| ≤ 16 * P₀.eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) → |S.H 0 m a ω - S.H 0 m b ω| ≤ Real.log 2 * δ / (8 * ξ) * m} with hT₀
  have hPT : P T₀ ≤ ENNReal.ofReal ((D₁ + D₂) * S05Mta.tl c m) :=
    S05Mta.tl_add hD₁ hD₂ m (measure_union_le _ _) (htail n₁ X Θ B hB _ ht m hm hmt).1 (hosc S m)
  have hSm : ∀ w : Space d, Measurable fun ω => ENNReal.ofReal (∑ j ∈ Finset.Icc m ⌊s + m⌋₊, (2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) :=
    fun w => (Finset.measurable_fun_sum _ fun j _ => (Real.measurable_exp.comp ((S.measurable_H j.cast_nonneg w).const_mul _)).const_mul _).ennreal_ofReal
  have hSb : ∀ w : Space d, ENNReal.ofReal M ^ p * ∫⁻ ω, ENNReal.ofReal (∑ j ∈ Finset.Icc m ⌊s + m⌋₊, (2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) *
      Real.exp (ξ * S.H 0 j w ω)) ^ p ∂P ≤ ENNReal.ofReal (CS ^ (1 / p) * (2 : ℝ) ^ (-(2 / 5) * (m : ℝ)) * M) ^ p := fun w =>
    (mul_le_mul' le_rfl (hser S w m _)).trans_eq (chain_eq hp hCS hM0)
  have hZm := measurable_inserted_dist hd hξ S (s + m) (R := rZero d) (by linarith) (Con.cbox_le (by linarith) hx1) (Con.cbox_le (by linarith) hy1)
  have main := average hp hp1 (P := P) (F := fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ (s + m) 0 y z ω) (cbox 0 (rZero d)) 0 y)
    (D' := fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ m 0 y z ω) (cbox 0 (rZero d)) 0 y) (T₀ := T₀) (M := ENNReal.ofReal M)
    (a := ENNReal.ofReal ((2 : ℝ) ^ (δ * (m : ℝ)) * B s))
    (e := ENNReal.ofReal (C₄ * Real.exp (3 / (4 * p) * (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) * B (s + m)))
    (measurable_inserted_dist hd hξ S m (by linarith) (Con.cbox_le (by linarith) hx1) (Con.cbox_le (by linarith) hy1)) (hSm 0) (hSm y) ?_ (hSb 0) (hSb y) ?_
  · refine main.trans ?_
    have h2 : CS ^ (1 / p) * (2 : ℝ) ^ (-(2 / 5) * (m : ℝ)) * M ≤ C₅ * (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * (m : ℝ)) * B s := by
      have e1 : CS ^ (1 / p) * (2 : ℝ) ^ (-(2 / 5) * (m : ℝ)) * M =
          C₅ * ((2 : ℝ) ^ (-(2 / 5) * (m : ℝ)) * (2 : ℝ) ^ (-((chi K ξ + 1 / 100) * (m : ℝ)))) * B s := by rw [hMd, hC₅]; ring
      rw [e1, ← Real.rpow_add two_pos]
      have h3 := m.cast_nonneg (α := ℝ)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hC₅0.le) hBs.le
      nlinarith
    have e3 : 3 / (4 * p) * (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) = -(3 / (4 * p) * c) * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2) := by ring
    rw [e3, mul_add, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hF0.le, ← ENNReal.ofReal_mul hF0.le, ← ENNReal.ofReal_mul hF0.le]
    refine add_le_add (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) (ENNReal.ofReal_le_ofReal ?_)) (ENNReal.ofReal_le_ofReal ?_)
    · rw [← mul_assoc]; gcongr; exact le_mul_of_one_le_right hF0.le (by linarith)
    · refine (mul_le_mul_of_nonneg_left h2 hF0.le).trans ?_
      rw [← mul_assoc, ← mul_assoc]; gcongr; linarith
    · rw [← mul_assoc, ← mul_assoc]; gcongr; linarith
  · filter_upwards [hn₁ n₁ le_rfl X Θ B hB m s hm1 hs ht hK 0 hx1 y hy1 hxy] with ω hω hωT
    have h1 := not_or.1 hωT
    refine (hω (not_not.1 h1.1) (not_not.1 h1.2)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_mul hM0]
  · intro T hT
    have h1 := holder_event (P := P) (p := p) (hZm.div_const (ENNReal.ofReal (B (s + m)))).aemeasurable T
    have h2 := hmom S Θ B hB _ ht 0 y (cbox 0 (rZero d)) (Or.inl ⟨rfl, rfl, rfl⟩)
    have h3 := h1.trans (mul_le_mul' (ENNReal.rpow_le_rpow h2 (by norm_num)) (ENNReal.rpow_le_rpow (hT.le.trans hPT) (by norm_num)))
    have hne : ENNReal.ofReal (B (s + m)) ≠ 0 := (ENNReal.ofReal_pos.2 hBt).ne'
    rw [← event_eq hp hCM (add_pos hD₁ hD₂) hBt.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul' h3 le_rfl)
    rw [← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.div_mul_cancel hne ENNReal.ofReal_ne_top]

end S08Coa

variable {d : ℕ} [NeZero d]

/-- **Proposition 6.4** (`prop:coarse`). -/
theorem coarse_comparison (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
      (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ (m : ℕ) (s : ℝ≥0), 1 ≤ m → s ∈ Θ → s + m ∈ Θ →
        S.A ξ (s + m) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (δ * m) * B s) * S.A ξ m +
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * m) * B s) +
          ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) * B (s + m)) := by
  obtain ⟨-, -, ⟨hβ, -⟩, -⟩ := parameter_margins hd K hξ hq
  obtain ⟨c, C, m₁, hc, hC, h⟩ := S08Coa.coarse_mesh hd K hξ hq K₀ hδ
  set C' : ℝ := (2 : ℝ) ^ (ξ ^ 2 * m₁ / 2) * (2 : ℝ) ^ (|chi K ξ + 1 / 4| * m₁) with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨c, C + C', hc, by positivity, fun {Ω _ P} S Θ B hB m s hm hs ht => ?_⟩
  have hBs : 0 < B s := hB.pos s hs
  have hBt : 0 < B (s + m) := hB.pos _ ht
  rcases le_total m₁ m with h1 | h1
  · obtain ⟨Ω', _, P', e, he, ⟨X⟩, -⟩ := S06Tam.exists_mesh S ξ
    have h2 := h (S06Tam.pull S he) X Θ B (NonposCharge.Proofs.IsUpperProfile.transfer hd hξ _ hB) m s h1 hm hs ht
    rw [Setup.A_eq hd hξ (S06Tam.pull S he) S, Setup.A_eq hd hξ (S06Tam.pull S he) S] at h2
    refine h2.trans (add_le_add (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) (ENNReal.ofReal_le_ofReal ?_)) (ENNReal.ofReal_le_ofReal ?_)) <;>
    · gcongr; linarith
  · have hmm : (m : ℝ) ≤ m₁ := by exact_mod_cast h1
    refine le_trans ?_ (le_add_right le_add_self)
    refine (A_add_le hd S hξ hβ.le s m).trans ((mul_le_mul' le_rfl (hB.A_le s hs)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hBs.le)
    have h2 : (2 : ℝ) ^ (ξ ^ 2 * ((m : ℝ≥0) : ℝ) / 2) ≤ (2 : ℝ) ^ (ξ ^ 2 * m₁ / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [NNReal.coe_natCast]; gcongr
    have h3 : 1 ≤ (2 : ℝ) ^ (|chi K ξ + 1 / 4| * m₁) * (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * (m : ℝ)) := by
      rw [← Real.rpow_add two_pos]
      refine Real.one_le_rpow one_le_two ?_
      have h4 := mul_le_mul_of_nonneg_left hmm (abs_nonneg (chi K ξ + 1 / 4))
      have h5 := mul_le_mul_of_nonneg_right (le_abs_self (chi K ξ + 1 / 4)) (m.cast_nonneg (α := ℝ))
      linarith
    have h6 : (0 : ℝ) < (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * (m : ℝ)) := Real.rpow_pos_of_pos two_pos _
    calc _ ≤ (2 : ℝ) ^ (ξ ^ 2 * m₁ / 2) * 1 := by rw [mul_one]; exact h2
      _ ≤ (2 : ℝ) ^ (ξ ^ 2 * m₁ / 2) * ((2 : ℝ) ^ (|chi K ξ + 1 / 4| * m₁) * (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * (m : ℝ))) := by gcongr
      _ = C' * (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * (m : ℝ)) := by rw [hC']; ring
      _ ≤ _ := by gcongr; linarith

end NonposCharge.Proofs
