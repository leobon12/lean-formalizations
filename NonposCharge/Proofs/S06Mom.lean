import NonposCharge.Proofs.S06MomPro
import NonposCharge.Proofs.S06TamExt
import NonposCharge.Proofs.S06Ins
import NonposCharge.Proofs.S04LawTop
import NonposCharge.Proofs.S11ProfRoutes
import NonposCharge.Proofs.S16TilBase

/-!
# Proposition 6.2 (`prop:moment`): moments of inserted distances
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

namespace S06Mom

variable {d : ℕ} [NeZero d]

/-- `{M_t ≤ t}` is measurable: it is the event `𝓡_n ∩ 𝓢_n ∩ 𝓞_n`, `n = ⌊t⌋`, or empty. -/
theorem measurableSet_depth (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}
    (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) : MeasurableSet {ω | X.depth D t ω < ⊤} := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  have hnt : ((⌊t⌋₊ : ℕ) : ℝ≥0) ≤ t := Nat.floor_le zero_le
  by_cases h0 : D.m₀ ≤ ⌊t⌋₊
  · have e : {ω | X.depth D t ω < ⊤} = {ω | X.GoodLevel D t ⌊t⌋₊ ω} := by
      ext ω
      constructor
      · intro h
        obtain ⟨m, hm, -, hmt⟩ := X.depth_mem D t ω h
        exact (goodLevel_of_depth_le X D t ω (hm.le.trans (by exact_mod_cast Nat.le_floor hmt)) hnt).2
      · intro h
        refine lt_of_le_of_lt ((X.depth_le_iff D t ω h0 hnt).2 fun k hk hkt => ?_) (ENat.natCast_lt_top _)
        rw [le_antisymm (Nat.le_floor hkt) hk]; exact h
    rw [e]
    exact S05Mta.locSig_le X _ _ _ (S05Mta.measurableSet_goodLevel hd hξ X hR D hnt)
  · have e : {ω | X.depth D t ω < ⊤} = ∅ := eq_empty_of_forall_notMem fun ω h => by
      obtain ⟨m, -, hm0, hmt⟩ := X.depth_mem D t ω h
      exact h0 (hm0.trans (Nat.le_floor hmt))
    rw [e]; exact MeasurableSet.empty

omit [NeZero d] in
/-- The three parts of the way from `x` to `y`. -/
theorem three_le {ξ : ℝ} {f : Space d → ℝ} (hf : Continuous f) {V U : Set (Space d)} (hVU : V ⊆ U) {x p q y : Space d} {s₁ s₂ Y B u : ℝ}
    (hB : 0 < B) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (hY : 0 ≤ Y) (hu : 0 < u) (hu1 : u ≤ 1) (hx : weightedDistanceIn ξ f V x p ≤ ENNReal.ofReal (s₁ * B))
    (hpq : weightedDistanceIn ξ f V p q ≤ ENNReal.ofReal (Y * B)) (hy : weightedDistanceIn ξ f V q y ≤ ENNReal.ofReal (s₂ * B)) :
    (weightedDistanceIn ξ f U x y / ENNReal.ofReal B) ^ u ≤ ENNReal.ofReal s₁ ^ u + ENNReal.ofReal s₂ ^ u + ENNReal.ofReal (Y ^ u) := by
  have htot : weightedDistanceIn ξ f U x y ≤ ENNReal.ofReal ((s₁ + s₂ + Y) * B) := by
    refine (weightedDistanceIn_anti ξ f hVU x y).trans ((weightedDistanceIn_triangle ξ hf _ _ p _).trans ((add_le_add hx
      ((weightedDistanceIn_triangle ξ hf _ _ q _).trans (add_le_add hpq hy))).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hdiv : weightedDistanceIn ξ f U x y / ENNReal.ofReal B ≤ ENNReal.ofReal s₁ + ENNReal.ofReal s₂ + ENNReal.ofReal Y := by
    refine (ENNReal.div_le_div_right htot _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hB, mul_div_cancel_right₀ _ hB.ne', ENNReal.ofReal_add (by positivity) hY, ENNReal.ofReal_add h1 h2]
  rw [← ENNReal.ofReal_rpow_of_nonneg hY hu.le]
  exact (ENNReal.rpow_le_rpow hdiv hu.le).trans ((ENNReal.rpow_add_le_add_rpow _ _ hu.le hu1).trans
    (add_le_add (ENNReal.rpow_add_le_add_rpow _ _ hu.le hu1) le_rfl))

/-- Proposition 6.2 on a probability space with mesh points, for any two points of `C_a` and `U = C_b`, `b ≥ a + 1`. -/
theorem moment_mesh (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a + 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (_ : MeshPoints S ξ) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ x ∈ cbox (0 : Space d) a, ∀ y ∈ cbox (0 : Space d) a,
        ∫⁻ ω, (weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 b) x y / ENNReal.ofReal (B t)) ^ (4 * pPar ξ) ∂P ≤
          ENNReal.ofReal C := by
  obtain ⟨-, -, ⟨hβ, -⟩, -⟩ := parameter_margins hd K hξ hq
  have hu : 0 < 4 * pPar ξ := by have := pPar_pos hξ; positivity
  have hu1 : 4 * pPar ξ ≤ 1 := by linarith [pPar_le ξ]
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨RK, hRK⟩ := exists_isKernelRadius K
  set K₁ := |K₀| + 1 with hK₁
  have hK : 0 < K₁ := by positivity
  set G := geo d a ha with hG
  obtain ⟨_, -, hM⟩ := good_depth_tail hd RK
  obtain ⟨C₁, hC₁, hM⟩ := hM K hRK ξ hξ hq G K₁ P₀ hP₀
  obtain ⟨C₂, -, hcore⟩ := S05Cor.core_moments hd K hξ hq G K₁ hP₀
  set C₀ := max C₁ C₂ with hC₀d
  have hC₀ : 0 < C₀ := hC₁.trans_le (le_max_left _ _)
  obtain ⟨c, D₁, hc, hD₁, htail⟩ := hM C₀ (le_max_left _ _)
  obtain ⟨Ci, -, hins⟩ := insertion_log_lower hd K (Polynomial.C (Real.sqrt d) * P₀)
  obtain ⟨n₁, hn₁⟩ := chains hd hξ hq G K₁ hP₀ hC₀
  obtain ⟨n₂, hn₂⟩ := S05Cor.exists_good (K := K) hd hξ G K₁ hP₀ hC₀
  obtain ⟨n₃, hn₃⟩ := S06Tam.exists_log_small (ξ * betaPar d ξ * Ci)
  set R := max 1 a with hR
  obtain ⟨n₄, hn₄⟩ := Sha.exists_poly_le (Polynomial.C (2 * (3 * (R + 1)) ^ d * (2 * C₀) * K₁) * P₀) one_pos one_pos
  set m₀ := n₁ + n₂ + n₃ + n₄ with hm₀
  obtain ⟨CY, hCY, hY⟩ := hcore C₀ (le_max_right _ _) (S05Cor.cOne K ξ) m₀ (4 * pPar ξ) hu
  obtain ⟨CS, hCS, hS⟩ := chainSum_moment hd K hξ hq hK
  have hb : 0 < b := by linarith
  obtain ⟨CT, hCT, hT⟩ := top_le hd K hξ hq hK hb G C₀ P₀ m₀ hc hD₁ hu
  refine ⟨CS + CS + CY + CT, by positivity, fun {Ω _ P} S X Θ B hB₀ t ht x hx y hy => ?_⟩
  have hB : IsUpperProfile S ξ Θ K₁ B := ⟨hB₀.index, hB₀.pos, hB₀.A_le, fun s hs k hk => (hB₀.sub_le s hs k hk).trans (by
    have := hB₀.pos s hs
    have h1 : K₀ ≤ K₁ := by rw [hK₁]; linarith [le_abs_self K₀]
    gcongr)⟩
  have hBt : 0 < B t := hB.pos t ht
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  set F : Ω → ℝ≥0∞ := fun ω => (weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 b) x y / ENNReal.ofReal (B t)) ^ (4 * pPar ξ) with hF
  have hcov : ∀ z w, 0 ≤ betaPar d ξ * S.bandCov 0 t z w := fun z w => mul_nonneg hβ.le (bandCov_nonneg' S t.coe_nonneg z w)
  have hA := measurableSet_depth hd hξ X D t
  have hAc : {ω | X.depth D t ω < ⊤}ᶜ = {ω | X.depth D t ω = ⊤} := by ext ω; simp
  have hsubb : cbox (0 : Space d) a ⊆ cbox 0 b := Con.cbox_le (by linarith)
  -- Step 2
  have h2 : ∫⁻ ω in {ω | X.depth D t ω < ⊤}ᶜ, F ω ∂P ≤ ENNReal.ofReal CT := by
    rw [hAc]
    refine hT X Θ B hB t ht (fun m hm hmt => (htail m₀ X Θ B hB t ht m hm hmt).1) x (hsubb hx) y (hsubb hy) (fun ω z => S.inserted ξ t x y z ω) fun ω z => ?_
    have h1 := hcov z x; have h2 := hcov z y
    unfold Setup.inserted; linarith
  -- Step 1
  have hpt : ∀ᵐ ω ∂P, X.depth D t ω < ⊤ → F ω ≤
      (chainSum S ξ K₁ (4 * pPar ξ) x ω + chainSum S ξ K₁ (4 * pPar ξ) y ω) + ENNReal.ofReal (X.coreY D (S05Cor.cOne K ξ) t ω ^ (4 * pPar ξ)) := by
    filter_upwards [hn₁ m₀ (by omega) X Θ B hB t ht, hn₂ m₀ (by omega) X Θ B hB t ht] with ω hch hgood hdep
    obtain ⟨m, hm, hm0, hmt⟩ := X.depth_mem D t ω hdep
    have hmT : m ≤ ⌊t⌋₊ := Nat.le_floor hmt
    have hmm : m₀ ≤ m := hm0
    have hcomp := (hP₀.component (X.labels D t ω) m G.isBounded_dom hmT (goodLevel_of_depth_le X D t ω hm.le hmt).2.1).2
    choose v₀ hv₀ using hcomp
    obtain ⟨v, -, hg⟩ := hgood m hm.le hmT v₀ fun x _ => hv₀ x
    have hsub : ∀ j ≤ ⌊t⌋₊, D.B (t - j) ≤ K₁ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (j : ℝ)) * D.B t := fun j hj =>
      hB.sub_le t ht j ((Nat.cast_le.2 hj).trans (Nat.floor_le zero_le))
    set f : Space d → ℝ := fun z => S.inserted ξ t x y z ω with hf
    have hfc : Continuous f := ((S.continuous_H t.coe_nonneg ω).sub ((S.continuous_bandCov_left t.coe_nonneg x).const_mul _)).sub
      ((S.continuous_bandCov_left t.coe_nonneg y).const_mul _)
    have hend : ∀ w ∈ cbox (0 : Space d) a, (∀ z, f z ≤ S.H 0 t z ω - betaPar d ξ * S.bandCov 0 t z w) →
        weightedDistanceIn ξ f D.geo.dom (X.pt t m (v m w) ω) w ≤
          ENNReal.ofReal (K₁ * D.B t * ∑ j ∈ Finset.Icc m ⌊t⌋₊, (2 : ℝ) ^ (-rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) := fun w hw hfw => by
      refine end_le hg hmT hw hK.le hBt hsub ?_ hfc hfw hβ (L := fun j => Ci * Real.log ((j : ℝ) + 2)) (fun j _ hj z hz => ?_) fun j hj => ?_
      · obtain ⟨⟨Q, p, h1, h2, h3⟩, -, -⟩ := hch w hw m hm.le hmt _ (hg.near m le_rfl hmT w)
        exact ⟨Q, p, h1, h2, fun j hj hjT => ⟨(h3 j hj hjT).1, (h3 j hj hjT).2.1, (h3 j hj hjT).2.2.2⟩⟩
      · refine hins S j t ((Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)) z w ((norm_le_of_mem_cbox_S04Aco hz).trans_eq ?_)
        simp only [Con.rad, Polynomial.eval_mul, Polynomial.eval_C]; ring
      · have := hn₃ j (by omega)
        linarith
    have hE1 := hend x hx fun z => by have := hcov z y; simp only [hf, Setup.inserted]; linarith
    have hE2 := hend y hy fun z => by have := hcov z x; simp only [hf, Setup.inserted]; linarith
    have hcR : D.geo.core ⊆ cbox 0 R := Con.cbox_le (le_max_right _ _)
    have hE3 : weightedDistanceIn ξ f D.geo.dom (X.pt t m (v m x) ω) (X.pt t m (v m y) ω) ≤
        ENNReal.ofReal (X.coreY D (S05Cor.cOne K ξ) t ω * D.B t) :=
      (weightedDistanceIn_mono hξ.le (fun z => by
        have h1 := hcov z x; have h2 := hcov z y; simp only [hf, Setup.inserted, Setup.sharp_apply]; linarith) _ _ _).trans
        (core_le hg hmT hm hx hy (le_max_left _ _) hcR hBt (hsub m hmT) (by simpa using hn₄ m (by omega)))
    rw [weightedDistanceIn_comm ξ hfc] at hE1
    have hdom : D.geo.dom ⊆ cbox 0 b := fun z hz i => (hz i).le.trans hab
    have hY0 : 0 ≤ X.coreY D (S05Cor.cOne K ξ) t ω := by unfold MeshPoints.coreY; positivity
    rw [mul_right_comm] at hE1 hE2
    exact (three_le hfc hdom hBt (by positivity) (by positivity) hY0 hu hu1 hE1 hE3 hE2).trans
      (add_le_add (add_le_add (le_chainSum S hK.le hu hu1 x ω _) (le_chainSum S hK.le hu hu1 y ω _)) le_rfl)
  have h1 : ∫⁻ ω in {ω | X.depth D t ω < ⊤}, F ω ∂P ≤ ENNReal.ofReal CS + ENNReal.ofReal CS + ENNReal.ofReal CY := by
    refine (lintegral_mono_ae ((ae_restrict_iff' hA).2 hpt)).trans ?_
    rw [lintegral_add_left (f := fun ω => chainSum S ξ K₁ (4 * pPar ξ) x ω + chainSum S ξ K₁ (4 * pPar ξ) y ω)
      ((measurable_chainSum S ξ K₁ _ x).add (measurable_chainSum S ξ K₁ _ y)), lintegral_add_left (measurable_chainSum S ξ K₁ _ x)]
    exact add_le_add (add_le_add ((setLIntegral_le_lintegral _ _).trans (hS S x)) ((setLIntegral_le_lintegral _ _).trans (hS S y))) (hY X Θ B hB t ht)
  rw [← lintegral_add_compl F hA, ENNReal.ofReal_add (by positivity) hCT.le, ENNReal.ofReal_add (by positivity) hCY.le, ENNReal.ofReal_add hCS.le hCS.le]
  exact add_le_add h1 h2

theorem inserted_pull {K : NoiseKernel d} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P)
    {S' : Setup K P'} {e : Ω' → Ω} (h : ∀ s t x p, S'.H s t x p = S.H s t x (e p)) (ξ : ℝ) (t : ℝ≥0) (x y z : Space d) (p : Ω') :
    S'.inserted ξ t x y z p = S.inserted ξ t x y z (e p) := by
  unfold Setup.inserted
  rw [h, S'.bandCov_eq_integral t.coe_nonneg, S'.bandCov_eq_integral t.coe_nonneg, S.bandCov_eq_integral t.coe_nonneg, S.bandCov_eq_integral t.coe_nonneg]

/-- The same on every probability space. -/
theorem moment_box (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a + 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ x ∈ cbox (0 : Space d) a, ∀ y ∈ cbox (0 : Space d) a,
        ∫⁻ ω, (weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 b) x y / ENNReal.ofReal (B t)) ^ (4 * pPar ξ) ∂P ≤
          ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := moment_mesh hd K hξ hq K₀ ha hab
  refine ⟨C, hC, fun {Ω _ P} S Θ B hB t ht x hx y hy => ?_⟩
  obtain ⟨Ω', _, P', e, he, ⟨X⟩, -⟩ := S06Tam.exists_mesh S ξ
  have h1 := h (S06Tam.pull S he) X Θ B (NonposCharge.Proofs.IsUpperProfile.transfer hd hξ _ hB) t ht x hx y hy
  simp only [inserted_pull S (S' := S06Tam.pull S he) (e := e) fun _ _ _ _ => rfl] at h1
  have hsub : cbox (0 : Space d) a ⊆ cbox 0 b := Con.cbox_le (by linarith)
  have hm : Measurable fun ω => (weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 b) x y / ENNReal.ofReal (B t)) ^ (4 * pPar ξ) := by
    have h2 := (measurable_dist_sub hd hξ (openOrConvex_cbox (0 : Space d) (by linarith : 0 < b)) (continuous_insertion S ξ t.coe_nonneg x y)
      (hsub hx) (hsub hy)).comp (S.measurable_bandC 0 t)
    have h3 : (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 b) x y) =
        (fun g : C(Space d, ℝ) => weightedDistanceIn ξ (fun z => g z - insertion S ξ 0 t x y z) (cbox 0 b) x y) ∘ S.bandC 0 t := by
      rw [inserted_eq]
      funext ω
      simp only [insDist, Function.comp_apply, S.bandC_apply t.coe_nonneg]
    rw [← h3] at h2
    exact (h2.div_const _).pow_const _
  rwa [he.lintegral_comp hm] at h1

end S06Mom

variable {d : ℕ} [NeZero d]

/-- **Proposition 6.2** (`prop:moment`). -/
theorem inserted_distance_moments (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ (x y : Space d) (U : Set (Space d)),
        ((x = 0 ∧ y = ellZero d • e₁ d ∧ U = cbox 0 (rZero d)) ∨
          (x ∈ cbox (0 : Space d) 3 ∧ y ∈ cbox (0 : Space d) 3 ∧ 1 / 4 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1 / 2 * ellZero d ∧
            U = cbox 0 8)) →
        ∫⁻ ω, (weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) U x y / ENNReal.ofReal (B t)) ^ (4 * pPar ξ) ∂P ≤
          ENNReal.ofReal C := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0 < ellZero d := by unfold ellZero; linarith
  have hr : ellZero d + 1 ≤ rZero d := by unfold ellZero rZero; nlinarith
  obtain ⟨C₁, hC₁, h1⟩ := S06Mom.moment_box hd K hξ hq K₀ hl hr
  obtain ⟨C₂, hC₂, h2⟩ := S06Mom.moment_box hd K hξ hq K₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) + 1 ≤ 8)
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun {Ω _ P} S Θ B hB t ht x y U hU => ?_⟩
  rcases hU with ⟨rfl, rfl, rfl⟩ | ⟨hx, hy, -, -, rfl⟩
  · refine (h1 S Θ B hB t ht 0 (fun i => by simpa using hl.le) _ fun i => ?_).trans (ENNReal.ofReal_le_ofReal (by linarith))
    simp only [e₁, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, sub_zero]
    split_ifs <;> simp [abs_of_pos hl, hl.le]
  · exact (h2 S Θ B hB t ht x hx y hy).trans (ENNReal.ofReal_le_ofReal (by linarith))

end NonposCharge.Proofs
