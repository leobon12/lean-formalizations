import NonposCharge.Proofs.S06Mom

/-!
# Theorem 8.6 (`thm:closure`), part 5: positive moments of `T_t/𝔅_t` for an upper profile (Step 6)

On `{M_t ≤ t}` the mesh points of `0` and `3e₁` of level `M_t` are joined in `C_4°` at cost `Y 𝔅_t` (`S06Mom.core_le`), and this path crosses the shell `C_2 \ C_1`. On `{M_t = ∞}` the segment from `0` to `3e₁` is used
(`S06Mom.top_le`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Clo

variable {d : ℕ}

/-- A path from `C_1` to the complement of `C_2°` crosses the shell. -/
theorem crossing_le_of_mem {ξ : ℝ} {f : Space d → ℝ} (hf : Continuous f) (U : Set (Space d)) {x y : Space d} (hx : x ∈ cbox (0 : Space d) 1) (hy : y ∉ obox (0 : Space d) 2) :
    crossing ξ f ≤ weightedDistanceIn ξ f U x y := by
  refine le_iInf fun γ => ?_
  have hP := γ.2.1
  obtain ⟨a, ha, b, hb, hab⟩ := exists_arm hP.continuousOn (0 : Space d) one_pos one_lt_two
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hP.source]; exact hx⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hP.target]; exact hy⟩
  refine (setDistance_le_arm ξ hf hP ha.1 hb.2 hab).trans ?_
  change _ ≤ weightedLength ξ f γ.1
  rw [weightedLength_eq_lenDensity]
  exact lintegral_mono_set (Icc_subset_Icc ha.1 hb.2)

theorem three_e₁_coord (hd : 3 ≤ d) : ((3 : ℝ) • e₁ d) ⟨0, by omega⟩ = 3 := by simp [e₁]

theorem three_e₁_mem : (3 : ℝ) • e₁ d ∈ cbox (0 : Space d) 3 := fun i => by
  simp only [e₁, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, sub_zero]
  split_ifs <;> norm_num

variable [NeZero d]

theorem moment_mesh (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ : ℝ) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (_ : MeshPoints S ξ) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∫⁻ ω, (S.T ξ t ω / ENNReal.ofReal (B t)) ^ u ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨RK, hRK⟩ := exists_isKernelRadius K
  set K₁ := |K₀| + 1 with hK₁
  have hK : 0 < K₁ := by positivity
  set G := S06Mom.geo d 3 (by norm_num) with hG
  obtain ⟨_, -, hM⟩ := good_depth_tail hd RK
  obtain ⟨C₁, hC₁, hM⟩ := hM K hRK ξ hξ hq G K₁ P₀ hP₀
  obtain ⟨C₂, -, hcore⟩ := S05Cor.core_moments hd K hξ hq G K₁ hP₀
  set C₀ := max C₁ C₂ with hC₀d
  have hC₀ : 0 < C₀ := hC₁.trans_le (le_max_left _ _)
  obtain ⟨c, D₁, hc, hD₁, htail⟩ := hM C₀ (le_max_left _ _)
  obtain ⟨n₂, hn₂⟩ := S05Cor.exists_good (K := K) hd hξ G K₁ hP₀ hC₀
  obtain ⟨n₄, hn₄⟩ := Sha.exists_poly_le (Polynomial.C (2 * (3 * ((3 : ℝ) + 1)) ^ d * (2 * C₀) * K₁) * P₀) one_pos one_pos
  set m₀ := n₂ + n₄ with hm₀
  obtain ⟨CY, hCY, hY⟩ := hcore C₀ (le_max_right _ _) (S05Cor.cOne K ξ) m₀ u hu
  obtain ⟨CT, hCT, hT⟩ := S06Mom.top_le hd K hξ hq hK (by norm_num : (0 : ℝ) < 4) G C₀ P₀ m₀ hc hD₁ hu
  refine ⟨CY + CT, by positivity, fun {Ω _ P} S X Θ B hB₀ t ht => ?_⟩
  have hB : IsUpperProfile S ξ Θ K₁ B := ⟨hB₀.index, hB₀.pos, hB₀.A_le, fun s hs k hk => (hB₀.sub_le s hs k hk).trans (by
    have := hB₀.pos s hs
    have h1 : K₀ ≤ K₁ := by rw [hK₁]; linarith [le_abs_self K₀]
    gcongr)⟩
  have hBt : 0 < B t := hB.pos t ht
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  have hA := S06Mom.measurableSet_depth hd hξ X D t
  have hAc : {ω | X.depth D t ω < ⊤}ᶜ = {ω | X.depth D t ω = ⊤} := by ext ω; simp
  have h0c : (0 : Space d) ∈ cbox (0 : Space d) 3 := fun i => by simp
  have hsub4 : cbox (0 : Space d) 3 ⊆ cbox 0 4 := Con.cbox_le (by norm_num)
  have h2 : ∫⁻ ω in {ω | X.depth D t ω < ⊤}ᶜ, (S.T ξ t ω / ENNReal.ofReal (B t)) ^ u ∂P ≤ ENNReal.ofReal CT := by
    rw [hAc]
    refine le_trans (lintegral_mono fun ω => ?_) (hT X Θ B hB t ht (fun m hm hmt => (htail m₀ X Θ B hB t ht m hm hmt).1) 0 (hsub4 h0c) ((3 : ℝ) • e₁ d) (hsub4 three_e₁_mem)
      (fun ω z => S.H 0 t z ω) fun ω z => le_rfl)
    refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (crossing_le_of_mem (S.sharp t ω).continuous _ (fun i => by simp) fun h => ?_) _) hu.le
    have h3 := h ⟨0, by omega⟩
    rw [three_e₁_coord hd, PiLp.zero_apply] at h3
    norm_num at h3
  have hpt : ∀ᵐ ω ∂P, X.depth D t ω < ⊤ → (S.T ξ t ω / ENNReal.ofReal (B t)) ^ u ≤ ENNReal.ofReal (X.coreY D (S05Cor.cOne K ξ) t ω ^ u) := by
    filter_upwards [hn₂ m₀ (by omega) X Θ B hB t ht] with ω hgood hdep
    obtain ⟨m, hm, hm0, hmt⟩ := X.depth_mem D t ω hdep
    have hmT : m ≤ ⌊t⌋₊ := Nat.le_floor hmt
    have hmm : m₀ ≤ m := hm0
    have hcomp := (hP₀.component (X.labels D t ω) m G.isBounded_dom hmT (goodLevel_of_depth_le X D t ω hm.le hmt).2.1).2
    choose v₀ hv₀ using hcomp
    obtain ⟨v, -, hg⟩ := hgood m hm.le hmT v₀ fun x _ => hv₀ x
    have hE := S06Mom.core_le hg hmT hm h0c (three_e₁_mem (d := d)) (R := 3) (K₁ := K₁) (by norm_num) (le_refl (cbox (0 : Space d) 3)) hBt
      (hB.sub_le t ht m hmt) (by simpa using hn₄ m (by omega))
    have hr : Con.rad D m ≤ 1 / 2 := hg.rad_le m le_rfl
    have hx := Con.cbox_le hr (hg.pt_mem_rad le_rfl hmT (0 : Space d))
    have hy := Con.cbox_le hr (hg.pt_mem_rad le_rfl hmT ((3 : ℝ) • e₁ d))
    have h3 : S.T ξ t ω ≤ ENNReal.ofReal (X.coreY D (S05Cor.cOne K ξ) t ω * B t) := by
      refine (crossing_le_of_mem (S.sharp t ω).continuous D.geo.dom (Con.cbox_le (by norm_num) hx) fun h => ?_).trans hE
      have h4 := h ⟨0, by omega⟩
      have h5 := hy ⟨0, by omega⟩
      rw [three_e₁_coord hd] at h5
      rw [PiLp.zero_apply, sub_zero] at h4
      linarith [(abs_le.1 h5).1, (abs_lt.1 h4).2]
    have hY0 : 0 ≤ X.coreY D (S05Cor.cOne K ξ) t ω := by unfold MeshPoints.coreY; positivity
    rw [← ENNReal.ofReal_rpow_of_nonneg hY0 hu.le]
    refine ENNReal.rpow_le_rpow ((ENNReal.div_le_div_right h3 _).trans (le_of_eq ?_)) hu.le
    rw [← ENNReal.ofReal_div_of_pos hBt, mul_div_cancel_right₀ _ hBt.ne']
  have h1 : ∫⁻ ω in {ω | X.depth D t ω < ⊤}, (S.T ξ t ω / ENNReal.ofReal (B t)) ^ u ∂P ≤ ENNReal.ofReal CY :=
    (lintegral_mono_ae ((ae_restrict_iff' hA).2 hpt)).trans (hY X Θ B hB t ht)
  rw [← lintegral_add_compl _ hA, ENNReal.ofReal_add hCY.le hCT.le]
  exact add_le_add h1 h2

/-- **Step 6**: all positive moments of `T_t/𝔅_t` are bounded. -/
theorem crossing_moment (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ : ℝ) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∫⁻ ω, (S.T ξ t ω / ENNReal.ofReal (B t)) ^ u ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := moment_mesh hd K hξ hq K₀ hu
  refine ⟨C, hC, fun {Ω _ P} S Θ B hB t ht => ?_⟩
  obtain ⟨Ω', _, P', e, he, ⟨X⟩, -⟩ := S06Tam.exists_mesh S ξ
  have h1 := h (S06Tam.pull S he) X Θ B (NonposCharge.Proofs.IsUpperProfile.transfer hd hξ _ hB) t ht
  have h2 : ∀ p, (S06Tam.pull S he).T ξ t p = S.T ξ t (e p) := fun p => rfl
  simp only [h2] at h1
  rwa [he.lintegral_comp (((S.measurable_T ξ t).div_const _).pow_const _)] at h1

end NonposCharge.Proofs.Clo
