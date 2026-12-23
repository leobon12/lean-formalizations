import NonposCharge.Defs.S11Con
import NonposCharge.Proofs.S09Cert
import NonposCharge.Proofs.S09Loc
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Lemma 11.7 (`lem:restore`), first part: shells of cubes, level paths, lengths where the bump vanishes
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `|x|_∞`. -/
def supN (x : Space d) : ℝ := ‖(WithLp.ofLp x : Fin d → ℝ)‖

theorem continuous_supN : Continuous (supN : Space d → ℝ) := (PiLp.continuous_ofLp 2 _).norm

theorem mem_cbox_zero_S11Res {x : Space d} {r : ℝ} (hr : 0 ≤ r) : x ∈ cbox 0 r ↔ supN x ≤ r := by
  rw [supN, pi_norm_le_iff_of_nonneg hr]
  simp only [cbox, mem_ofPred_eq, PiLp.zero_apply, sub_zero, Real.norm_eq_abs]

theorem mem_obox_zero {x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ obox 0 r ↔ supN x < r := by
  rw [supN, pi_norm_lt_iff hr]
  simp only [obox, mem_ofPred_eq, PiLp.zero_apply, sub_zero, Real.norm_eq_abs]

theorem mem_shell {x : Space d} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : x ∈ cbox 0 s \ obox 0 r ↔ r ≤ supN x ∧ supN x ≤ s := by
  rw [Set.mem_sdiff, mem_cbox_zero_S11Res hs, mem_obox_zero hr, not_lt, and_comm]

theorem supN_lip (hd : 3 ≤ d) (y z : Space d) (r : ℝ) (h : z ∈ cbox y r) : |supN y - supN z| ≤ r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (h ⟨0, by omega⟩)
  refine (abs_norm_sub_norm_le _ _).trans ((pi_norm_le_iff_of_nonneg hr).2 fun i => ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
  exact h i

/-- The shell `{α ≤ |x|_∞ ≤ β}` is connected. -/
theorem isConnected_shell (hd : 3 ≤ d) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    IsConnected {x : Space d | α ≤ supN x ∧ supN x ≤ β} := by
  have hrk : 1 < Module.rank ℝ (Fin d → ℝ) := by
    rw [rank_fin_fun]; exact_mod_cast (by omega : 1 < d)
  have h1 := (isConnected_sphere hrk (0 : Fin d → ℝ) zero_le_one).prod (isConnected_Icc hαβ)
  have h2 := h1.image (fun p : (Fin d → ℝ) × ℝ => (WithLp.toLp 2 (p.2 • p.1) : Space d))
    ((PiLp.continuous_toLp 2 _).comp (continuous_snd.smul continuous_fst)).continuousOn
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨h3, h4⟩
    have hx : 0 < supN x := hα.trans_le h3
    refine ⟨((supN x)⁻¹ • WithLp.ofLp x, supN x), ⟨?_, h3, h4⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hx.le]
      exact inv_mul_cancel₀ hx.ne'
    · simp only [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  · rintro ⟨⟨p, t⟩, ⟨h3, h4⟩, rfl⟩
    have e : supN (WithLp.toLp 2 (t • p) : Space d) = t := by
      change ‖t • p‖ = t
      rw [norm_smul, mem_sphere_zero_iff_norm.1 h3, mul_one, Real.norm_of_nonneg (hα.le.trans h4.1)]
    exact ⟨e.symm ▸ h4.1, e.symm ▸ h4.2⟩

/-- The union of the cubes of mesh `2^{-l}` which meet the shell `{α ≤ |x|_∞ ≤ β}`. -/
theorem exists_cube_shell (hd : 3 ≤ d) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (l : ℕ) :
    ∃ T : Set (Space d), IsCubeUnion l T ∧ IsConnected T ∧ {x : Space d | α ≤ supN x ∧ supN x ≤ β} ⊆ T ∧
      ∀ x ∈ T, α - (2 : ℝ) ^ (-(l : ℝ)) ≤ supN x ∧ supN x ≤ β + (2 : ℝ) ^ (-(l : ℝ)) := by
  classical
  set s : ℝ := (2 : ℝ) ^ (-(l : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  set A : Set (Space d) := {x | α ≤ supN x ∧ supN x ≤ β} with hA
  set M : ℤ := ⌈β / s⌉ + 1 with hM
  set F : Finset (Zd d) := (Fintype.piFinset fun _ => Finset.Icc (-M) M).filter fun v => (gridCube (l : ℝ) v ∩ A).Nonempty with hF
  have hAT : A ⊆ ⋃ v ∈ F, gridCube (l : ℝ) v := by
    intro x hx
    have hc : x ∈ gridCube (l : ℝ) fun i => ⌊x i / s⌋ := fun i => by
      have h1 := Int.floor_le (x i / s)
      have h2 := (Int.lt_floor_add_one (x i / s)).le
      rw [le_div_iff₀ hs0] at h1
      rw [div_le_iff₀ hs0] at h2
      exact ⟨by linarith, by linarith⟩
    refine mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, x, hc, hx⟩, hc⟩
    have h1 : |x i| ≤ β := (norm_le_pi_norm (WithLp.ofLp x) i).trans hx.2
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 := Int.le_ceil (β / s)
    have h5 : x i / s ≤ β / s := by gcongr
    have h6 : -(β / s) ≤ x i / s := by rw [← neg_div]; gcongr
    constructor
    · rw [Int.le_floor, hM]; push_cast; linarith
    · have h7 := Int.floor_le (x i / s)
      have h8 : ((⌊x i / s⌋ : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by rw [hM]; push_cast; linarith
      exact_mod_cast h8
  have hAc := isConnected_shell hd hα hαβ
  obtain ⟨x₀, hx₀⟩ := hAc.nonempty
  refine ⟨_, ⟨F, rfl⟩, ⟨⟨x₀, hAT hx₀⟩, ?_⟩, hAT, ?_⟩
  · refine isPreconnected_of_forall x₀ fun y hy => ?_
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
    refine ⟨A ∪ gridCube (l : ℝ) v, union_subset hAT (subset_biUnion_of_mem (u := fun v => gridCube (l : ℝ) v) hv), .inl hx₀, .inr hyv, ?_⟩
    refine IsPreconnected.union' ?_ hAc.isPreconnected (convex_gridCube _ v).isPreconnected
    rw [inter_comm]; exact (Finset.mem_filter.1 hv).2
  · intro y hy
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
    obtain ⟨x, hxv, hx⟩ := (Finset.mem_filter.1 hv).2
    have h1 : y ∈ cbox x s := fun i => by
      have h2 := hxv i
      have h3 := hyv i
      rw [← hs] at h2 h3
      rw [abs_le]; constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
    have h2 := abs_le.1 (supN_lip hd x y s h1)
    constructor <;> linarith [h2.1, h2.2, hx.1, hx.2]

/-- First points on the levels exist. -/
theorem exists_isLevelPath_S11Res (hd : 3 ≤ d) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b α β : ℝ} {l : ℕ}
    (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) (hA : MapsTo P (Icc a b) annA)
    (hsub : ∀ τ ∈ Icc α β, ∃ s ∈ Icc a b, supN (P s) = τ) (hlong : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ β - α) :
    ∃ x : ℝ → Space d, IsLevelPath X supN P a b α β x l := by
  classical
  have hc : ContinuousOn (fun s => supN (P s)) (Icc a b) := continuous_supN.comp_continuousOn (isCurve_continuousOn hX hP)
  have key : ∀ τ ∈ Icc α β, ∃ s ∈ Icc a b, supN (P s) = τ ∧ ∀ s' ∈ Ico a s, supN (P s') ≠ τ := by
    intro τ hτ
    have hK : IsCompact (Icc a b ∩ (fun s => supN (P s)) ⁻¹' {τ}) :=
      isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨s, hs, hsm⟩ := hK.exists_isLeast ((hsub τ hτ).imp fun s h => ⟨h.1, h.2⟩)
    exact ⟨s, hs.1, hs.2, fun s' hs' h => (hsm ⟨⟨hs'.1, hs'.2.le.trans hs.1.2⟩, h⟩).not_gt hs'.2⟩
  choose! t ht1 ht2 ht3 using key
  refine ⟨fun τ => P (t τ), supN_lip hd, hP, hA, hL, fun τ hτ => ⟨_, ⟨t τ, ht1 τ hτ, rfl⟩, ht2 τ hτ⟩, hlong,
    fun τ hτ => ⟨t τ, ht1 τ hτ, ht2 τ hτ, rfl, ht3 τ hτ⟩⟩

/-- Where the bump vanishes, the discounted length is the length. -/
theorem discMet_len_eq {ξ : ℝ} {f : Space d → ℝ} (hf : IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X)
    {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b) (h0 : ∀ s ∈ Icc a b, f (P s) = 0) :
    (discMet ξ f X).len P a b = X.len P a b := by
  have hw : Continuous fun x => Real.exp (-ξ * f x) := Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hpos : ∀ x, 0 < Real.exp (-ξ * f x) := fun x => Real.exp_pos _
  have h1 : ∀ s ∈ Icc a b, Real.exp (-ξ * f (P s)) = 1 := fun s hs => by rw [h0 s hs, mul_zero, Real.exp_zero]
  by_cases hL : X.len P a b = ∞
  · rw [hL, discMet, weylMet_eq (hw.comp hX.continuous_val) hpos, X.len_weighted _ _ hpos hP.2]
    exact weightedLength_eq_top one_pos hP.1 (fun t ht => (h1 t ht).ge) hL
  · rw [discMet, weylMet_len hX hw hpos P a b hP hL, arcIntegral]
    have h2 : ∀ᵐ t ∂(curveArclengthMeasure (X.pt ∘ P) hP.1 hP.2 hL), ENNReal.ofReal (Real.exp (-ξ * f (P t))) = 1 := by
      have h3 : ∀ᵐ t ∂(curveArclengthMeasure (X.pt ∘ P) hP.1 hP.2 hL), t ∈ Ioc a b := by
        exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [h3] with t ht
      rw [h1 t ⟨ht.1.le, ht.2⟩, ENNReal.ofReal_one]
    rw [lintegral_congr_ae h2, lintegral_one]
    exact curveArclengthMeasure_univ (X.pt ∘ P) hP.1 hP.2 hL

/-- A part of an admissible path with `6.5 ≤ |P|_∞ ≤ 8` is an `X`-path, and the parameter is the `X`-length. -/
theorem admissible_segment {ξ : ℝ} {f : Space d → ℝ} (hf : IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X)
    {P : ℝ → Space d} {T : ℝ} (hP : IsAdmissible ξ f X P T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (h : ∀ s ∈ Icc a b, 6.5 ≤ supN (P s) ∧ supN (P s) ≤ 8) :
    X.IsCurve P a b ∧ X.len P a b = ENNReal.ofReal (b - a) ∧ MapsTo P (Icc a b) annA := by
  obtain ⟨h1, h2⟩ := hP.param a b ha hab hb fun s hs => (mem_shell (by norm_num) (by norm_num)).2
    ⟨by linarith [(h s hs).1], by linarith [(h s hs).2]⟩
  refine ⟨h1, ?_, fun s hs => (mem_shell (by norm_num) (by norm_num)).2 ⟨by linarith [(h s hs).1], by linarith [(h s hs).2]⟩⟩
  rw [← h2, discMet_len_eq hf hX h1 fun s hs => hf.zero_off _ fun h' => ?_]
  have h3 := (mem_obox_zero (by norm_num)).1 h'.2
  linarith [(h s hs).1]

end NonposCharge.Proofs
