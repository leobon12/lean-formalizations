import NonposCharge.Proofs.S09CertB
import NonposCharge.Proofs.S09LocB
import NonposCharge.Checks.S09
import NonposCharge.Defs.S11Con

/-!
# Lemma 11.10 (`lem:finite`), first part: tools

Changes of coordinates (`affMet`): lengths, internal distances, local regularity. The function `supD z x = |x - z|_∞`.
Existence of the first points `x(τ)` of a path (`exists_isLevelPath`). The functions `g_ℓ` for different `ℓ` and at sub-labels.
A connected bounded set is covered by a connected union of mesh cubes close to it (`exists_cubeCover`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-! ### Changes of coordinates -/

/-- `x ↦ z + r x`. -/
def affE (r : PosReal) (z : Space d) : Space d ≃ Space d where
  toFun x := z + (r : ℝ) • x
  invFun y := (r : ℝ)⁻¹ • (y - z)
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ r.2.ne']
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ r.2.ne']

theorem affE_apply (r : PosReal) (z x : Space d) : affE r z x = z + (r : ℝ) • x := rfl

theorem affE_coord (r : PosReal) (z x : Space d) (i : Fin d) : affE r z x i = z i + (r : ℝ) * x i := rfl

theorem affMet_len (c r : PosReal) (z : Space d) (D : ExtMetric (Space d)) (P : ℝ → Space d) (a b : ℝ) :
    (affMet c r z D).len P a b = ENNReal.ofReal c * D.len (affE r z ∘ P) a b := by
  change eVariationOn _ _ = _ * eVariationOn _ _
  simp only [eVariationOn, ENNReal.mul_iSup, Finset.mul_sum]
  rfl

theorem affMet_intDist (c r : PosReal) (z : Space d) (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) :
    intDist (affMet c r z D) U x y = ENNReal.ofReal c * intDist D (affE r z '' U) (affE r z x) (affE r z y) := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  let e : (affMet c r z D).Space ≃ D.Space := affE r z
  have h := internalEDist_image_of_edist_eq e (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 hc)
    (fun a b => by
      change D (affE r z a, affE r z b) = _ * (ENNReal.ofReal c * D (affE r z a, affE r z b))
      rw [ENNReal.inv_mul_cancel_left hc ENNReal.ofReal_ne_top]) ((affMet c r z D).pt '' U) ((affMet c r z D).pt x)
    ((affMet c r z D).pt y)
  have h1 : e '' ((affMet c r z D).pt '' U) = D.pt '' (affE r z '' U) := by
    rw [image_image, image_image]; rfl
  rw [h1] at h
  have h2 : intDist D (affE r z '' U) (affE r z x) (affE r z y) = (ENNReal.ofReal c)⁻¹ * intDist (affMet c r z D) U x y := h
  rw [h2, ENNReal.mul_inv_cancel_left hc ENNReal.ofReal_ne_top]

theorem affMet_isCurve {c r : PosReal} {z : Space d} {D : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ}
    (h : D.IsCurve (affE r z ∘ P) a b) : (affMet c r z D).IsCurve P a b := by
  refine ⟨h.1, ?_⟩
  let e : D.Space → (affMet c r z D).Space := (affE r z).symm
  have he : LipschitzWith (c : ℝ).toNNReal e := fun x y => by
    have h1 : ∀ x y : Space d, ENNReal.ofReal c * D (affE r z ((affE r z).symm x), affE r z ((affE r z).symm y)) ≤
        ENNReal.ofReal c * D (x, y) := fun x y => by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h1 x y
  have h1 := he.continuous.comp_continuousOn h.2
  refine h1.congr fun t _ => ?_
  exact ((affE r z).symm_apply_apply (P t)).symm

theorem continuous_affE (r : PosReal) (z : Space d) : Continuous (affE r z : Space d → Space d) :=
  continuous_const.add (continuous_const_smul _)

theorem affMet_isLocallyRegular {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c r : PosReal) (z : Space d) :
    IsLocallyRegular (affMet c r z D) where
  isLength x y := by
    have h := affMet_intDist c r z D univ x y
    rw [image_univ, (affE r z).surjective.range_eq] at h
    have h1 : ∀ (D' : ExtMetric (Space d)) (x y : Space d), intDist D' univ x y = internalEDist univ (D'.pt x) (D'.pt y) :=
      fun D' x y => by
        have hi : D'.pt '' univ = univ := image_id _
        rw [intDist, hi]
    rw [h1, h1, hD.isLength] at h
    exact h
  escape_pos V hV ϱ hϱ := by
    have hc : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.2 c.2
    have h := hD.escape_pos (affE r z '' V) (hV.image (continuous_affE r z)) (r * ϱ) (mul_pos r.2 hϱ)
    refine (ENNReal.mul_pos hc.ne' h.ne').trans_le ?_
    refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => mul_le_mul' le_rfl ?_
    refine (iInf₂_le (affE r z x) (mem_image_of_mem _ hx)).trans (iInf₂_le (affE r z y) fun hmem => hy fun i => ?_)
    have h1 := hmem i
    rw [affE_coord, affE_coord, show z i + (r : ℝ) * y i - (z i + r * x i) = r * (y i - x i) by ring, abs_mul,
      abs_of_pos r.2] at h1
    exact lt_of_mul_lt_mul_left h1 r.2.le
  lsc_below V hV := by
    have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
    obtain ⟨ρ, hρ, h1⟩ := hD.lsc_below (affE r z '' V) (hV.image (continuous_affE r z))
    refine ⟨ENNReal.ofReal c * ρ, ENNReal.mul_pos hc hρ.ne', fun x y x₀ y₀ hx hy hx₀ hy₀ hxl hyl hlim => ?_⟩
    have h2 : liminf (fun n => affMet c r z D (x n, y n)) atTop =
        ENNReal.ofReal c * liminf (fun n => D (affE r z (x n), affE r z (y n))) atTop :=
      ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top
    rw [h2] at hlim ⊢
    refine mul_le_mul' le_rfl (h1 _ _ _ _ (fun n => mem_image_of_mem _ (hx n)) (fun n => mem_image_of_mem _ (hy n))
      (mem_image_of_mem _ hx₀) (mem_image_of_mem _ hy₀) (((continuous_affE r z).tendsto _).comp hxl)
      (((continuous_affE r z).tendsto _).comp hyl) ?_)
    exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).1 hlim

/-! ### The distance `|x - z|_∞` -/

/-- `|x - z|_∞`. -/
def supD (z x : Space d) : ℝ := ‖fun i => x i - z i‖

theorem supD_le_iff {z x : Space d} {r : ℝ} (hr : 0 ≤ r) : supD z x ≤ r ↔ x ∈ cbox z r := by
  rw [supD, pi_norm_le_iff_of_nonneg hr]; rfl

theorem supD_lt_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : supD z x < r ↔ x ∈ obox z r := by
  rw [supD, pi_norm_lt_iff hr]; rfl

theorem supD_nonneg (z x : Space d) : 0 ≤ supD z x := norm_nonneg _

theorem supD_self (z : Space d) : supD z z = 0 := by simp [supD, Pi.zero_def.symm]

theorem supD_pos {z x : Space d} (h : x ≠ z) : 0 < supD z x := by
  refine lt_of_le_of_ne (supD_nonneg _ _) fun h0 => h ?_
  have h1 := (supD_le_iff (z := z) (x := x) le_rfl).1 h0.symm.le
  ext i
  have h2 := h1 i
  linarith [abs_nonpos_iff.1 h2]

theorem supD_lip (hd : 0 < d) (c : Space d) (y z : Space d) (r : ℝ) (h : z ∈ cbox y r) : |supD c y - supD c z| ≤ r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (h ⟨0, hd⟩)
  refine (abs_norm_sub_norm_le _ _).trans ((pi_norm_le_iff_of_nonneg hr).2 fun i => ?_)
  have h1 := h i
  simp only [Pi.sub_apply, Real.norm_eq_abs, sub_sub_sub_cancel_right]
  rwa [abs_sub_comm]

/-! ### Level paths -/

theorem continuous_of_lip {φ : Space d → ℝ} (hφ : ∀ (y z : Space d) (r : ℝ), z ∈ cbox y r → |φ y - φ z| ≤ r) :
    Continuous φ := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun y z => ?_)
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  refine hφ y z _ fun i => ?_
  rw [dist_comm, dist_eq_norm]
  exact PiLp.norm_apply_le (z - y) i

theorem exists_isLevelPath {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {φ : Space d → ℝ}
    (hφ : ∀ (y z : Space d) (r : ℝ), z ∈ cbox y r → |φ y - φ z| ≤ r) {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b)
    (hm : MapsTo P (Icc a b) annA) (hL : X.len P a b ≠ ∞) {α β : ℝ} {l : ℕ} (hl : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ β - α) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (hα : φ (P t₁) ≤ α) (hβ : β ≤ φ (P t₂)) :
    ∃ x : ℝ → Space d, IsLevelPath X φ P a b α β x l := by
  have hc : ContinuousOn (fun t => φ (P t)) (Icc a b) :=
    (continuous_of_lip hφ).comp_continuousOn (continuousOn_of_isCurve hX hP)
  have hsub : Icc α β ⊆ (fun t => φ (P t)) '' Icc a b := (Icc_subset_Icc hα hβ).trans
    ((isPreconnected_Icc.image _ hc).ordConnected.out (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂))
  have key : ∀ τ ∈ Icc α β, ∃ s ∈ Icc a b, φ (P s) = τ ∧ ∀ s' ∈ Ico a s, φ (P s') ≠ τ := fun τ hτ => by
    have hK : IsCompact (Icc a b ∩ (fun t => φ (P t)) ⁻¹' {τ}) :=
      isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨s₀, hs₀, hs₀'⟩ := hsub hτ
    obtain ⟨s, hs, hmin⟩ := hK.exists_isLeast ⟨s₀, hs₀, hs₀'⟩
    exact ⟨s, hs.1, hs.2, fun s' hs' h' => absurd (hmin ⟨⟨hs'.1, hs'.2.le.trans hs.1.2⟩, h'⟩) (not_le.2 hs'.2)⟩
  choose! s hs using key
  refine ⟨fun τ => P (s τ), hφ, hP, hm, hL, fun τ hτ => ?_, hl, fun τ hτ => ⟨s τ, (hs τ hτ).1, (hs τ hτ).2.1, rfl, (hs τ hτ).2.2⟩⟩
  exact ⟨P (s τ), mem_image_of_mem _ (hs τ hτ).1, (hs τ hτ).2.1⟩

/-! ### The functions `g_ℓ` -/

theorem gFun_anti_S11Fin (ξ q : ℝ) (η : ℕ → Space d → ℝ) {l l' : ℕ} (h : l ≤ l') (x : Space d) :
    gFun ξ q η ⊤ l' x ≤ gFun ξ q η ⊤ l x := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases h1 : l' ≤ i
  · rw [ite_eq_left ⟨h1, le_top⟩, ite_eq_left ⟨h.trans h1, le_top⟩]
  · rw [ite_eq_right fun h2 => h1 h2.1]; exact zero_le

theorem isFinitePt_of_lt {ξ q : ℝ} {η : ℕ → Space d → ℝ} {l : ℕ} {x : Space d} (h : gFun ξ q η ⊤ l x < ∞) :
    IsFinitePt ξ q η x := by
  set A : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal ((2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (i : ℝ)) * Real.exp (ξ * η i x)) with hA
  have h1 : gFun ξ q η ⊤ 0 x ≤ ∑' i : ℕ, (if i < l then A i else 0) + gFun ξ q η ⊤ l x := by
    rw [gFun, gFun, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [ite_eq_left ⟨Nat.zero_le i, le_top⟩]
    by_cases h2 : i < l
    · rw [ite_eq_left h2]; exact le_self_add
    · rw [ite_eq_right h2, ite_eq_left ⟨not_lt.1 h2, le_top⟩, zero_add]
  refine h1.trans_lt (ENNReal.add_lt_top.2 ⟨?_, h⟩)
  rw [tsum_eq_sum (s := Finset.range l) fun i hi => ite_eq_right fun h2 => hi (Finset.mem_range.2 h2)]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  split_ifs
  exacts [ENNReal.ofReal_lt_top, ENNReal.zero_lt_top]

/-- A point with `g_ℓ < ∞` in the coordinates of a sub-label is a finite point. -/
theorem isFinitePt_of_label {ξ q : ℝ} {η : ℕ → Space d → ℝ} {z : Space d} {j l : ℕ} {x : Space d}
    (h : gFun ξ q (labelEta η z j) ⊤ l x < ∞) : IsFinitePt ξ q η (z + (2 : ℝ) ^ (-(j : ℝ)) • x) := by
  refine isFinitePt_of_lt (l := j + l) ?_
  set y := z + (2 : ℝ) ^ (-(j : ℝ)) • x with hy
  set c : ℝ := (2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (j : ℝ)) * Real.exp (ξ * η j z) with hc
  have hc0 : 0 ≤ c := mul_nonneg (tpos _).le (Real.exp_pos _).le
  have h1 : gFun ξ q η ⊤ (j + l) y = ENNReal.ofReal c * gFun ξ q (labelEta η z j) ⊤ l x := by
    rw [gFun, gFun, ← ENNReal.tsum_mul_left, ← (add_right_injective j).tsum_eq]
    · refine tsum_congr fun i => ?_
      by_cases h2 : l ≤ i
      · rw [ite_eq_left ⟨Nat.add_le_add_left h2 j, le_top⟩, ite_eq_left ⟨h2, le_top⟩, ← ENNReal.ofReal_mul hc0]
        congr 1
        rw [labelEta, ← hy, hc, Nat.cast_add, mul_add, Real.rpow_add (by norm_num), mul_sub, Real.exp_sub]
        have := (Real.exp_pos (ξ * η j z)).ne'
        field_simp
      · rw [ite_eq_right fun h3 => h2 (Nat.le_of_add_le_add_left h3.1), ite_eq_right fun h3 => h2 h3.1, mul_zero]
    · intro i hi
      by_contra h2
      refine hi (ite_eq_right fun h3 => h2 ⟨i - j, ?_⟩)
      have := h3.1
      simp only
      omega
  rw [h1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-! ### Covers by mesh cubes -/

theorem exists_cubeCover {K : Set (Space d)} (hK : IsConnected K) {M : ℝ} (hM : K ⊆ cbox 0 M) (l : ℕ) :
    ∃ T : Set (Space d), IsCubeUnion l T ∧ IsConnected T ∧ K ⊆ T ∧ ∀ p ∈ T, ∃ k ∈ K, p ∈ cbox k ((2 : ℝ) ^ (-(l : ℝ))) := by
  set s := (2 : ℝ) ^ (-(l : ℝ)) with hs
  have hs0 : 0 < s := tpos _
  have hfin : {v : Zd d | (gridCube (l : ℝ) v ∩ K).Nonempty}.Finite := by
    refine (Set.finite_Icc (fun _ => -⌈M / s + 1⌉ : Zd d) (fun _ => ⌈M / s + 1⌉)).subset ?_
    rintro v ⟨x, hx, hxK⟩
    have h0 := Int.le_ceil (M / s + 1)
    have h1 : ∀ i, |(v i : ℝ)| ≤ M / s + 1 := fun i => by
      have h2 := abs_le.1 (hM hxK i)
      have h3 := hx i
      rw [← hs] at h3
      simp only [PiLp.zero_apply, sub_zero] at h2
      rw [abs_le, ← sub_le_iff_le_add, le_div_iff₀ hs0, neg_add, ← sub_eq_add_neg, sub_le_iff_le_add, neg_le, le_div_iff₀ hs0]
      constructor <;> nlinarith
    constructor <;> intro i
    · have := (abs_le.1 (h1 i)).1
      have h4 : -((⌈M / s + 1⌉ : ℤ) : ℝ) ≤ v i := by linarith
      exact_mod_cast h4
    · have := (abs_le.1 (h1 i)).2
      have h4 : (v i : ℝ) ≤ (⌈M / s + 1⌉ : ℤ) := by linarith
      exact_mod_cast h4
  set F := hfin.toFinset with hF
  have hKT : K ⊆ ⋃ v ∈ F, gridCube (l : ℝ) v := fun x hx => by
    have hv : x ∈ gridCube (l : ℝ) (fun i => ⌊x i / s⌋ : Zd d) := fun i => by
      have h1 := Int.floor_le (x i / s)
      have h2 := Int.lt_floor_add_one (x i / s)
      rw [le_div_iff₀ hs0] at h1
      rw [div_lt_iff₀ hs0] at h2
      rw [← hs]
      constructor <;> linarith
    exact mem_iUnion₂.2 ⟨_, hfin.mem_toFinset.2 ⟨x, hv, hx⟩, hv⟩
  obtain ⟨k₀, hk₀⟩ := hK.nonempty
  refine ⟨_, ⟨F, rfl⟩, ⟨⟨k₀, hKT hk₀⟩, isPreconnected_of_forall k₀ fun y hy => ?_⟩, hKT, fun p hp => ?_⟩
  · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
    obtain ⟨x, hx, hxK⟩ := hfin.mem_toFinset.1 hv
    refine ⟨K ∪ gridCube (l : ℝ) v, union_subset hKT (subset_biUnion_of_mem (u := fun v => gridCube (l : ℝ) v) hv),
      Or.inl hk₀, Or.inr hyv, hK.isPreconnected.union x hxK hx (convex_gridCube _ _).isPreconnected⟩
  · obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.1 hp
    obtain ⟨x, hx, hxK⟩ := hfin.mem_toFinset.1 hv
    refine ⟨x, hxK, fun i => ?_⟩
    have h1 := hx i; have h2 := hpv i
    rw [← hs] at h1 h2
    rw [abs_le]
    constructor <;> linarith

end NonposCharge.Proofs
