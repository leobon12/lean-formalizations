import NonposCharge.Proofs.S11SolA

/-!
# Lemma 11.8 (`lem:solid`), second part: the pointwise bound from (C4) and the integrals over the levels

The level `j(τ)` of the text is any `i ∈ [ℓ,j]` such that `x(τ)` is in the slab `B_i` of width `h + 2^{5-i}`, and `i = j` or `x(τ) ∉ B_{i+1}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

private theorem tmono {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- The slab `|x_i - v_i| ≤ h + 2^{5-k}`, `i ≠ i₀`. -/
def slabB (v : Space d) (h : ℝ) (i₀ : Fin d) (k : ℕ) : Set (Space d) :=
  {x | ∀ i, i ≠ i₀ → |x i - v i| ≤ h + (2 : ℝ) ^ (5 - (k : ℝ))}

/-- The set `|x_i - v_i| ≥ h + 2^{-j}` for some `i ≠ i₀`. -/
def farV (v : Space d) (h : ℝ) (i₀ : Fin d) (j : ℕ) : Set (Space d) :=
  {x | ∃ i, i ≠ i₀ ∧ h + (2 : ℝ) ^ (-(j : ℝ)) ≤ |x i - v i|}

theorem continuous_absCoord (v : Space d) (i : Fin d) : Continuous fun x : Space d => |x i - v i| :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs

theorem isClosed_slabB (v : Space d) (h : ℝ) (i₀ : Fin d) (k : ℕ) : IsClosed (slabB v h i₀ k) := by
  simp only [slabB, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (continuous_absCoord v i) continuous_const

theorem isClosed_farV (v : Space d) (h : ℝ) (i₀ : Fin d) (j : ℕ) : IsClosed (farV v h i₀ j) := by
  have e : farV v h i₀ j = ⋃ i : Fin d, {x | i ≠ i₀ ∧ h + (2 : ℝ) ^ (-(j : ℝ)) ≤ |x i - v i|} := by
    ext x; simp [farV]
  rw [e]
  refine isClosed_iUnion_of_finite fun i => ?_
  by_cases hi : i = i₀
  · simp [hi]
  · simpa [hi] using isClosed_le continuous_const (continuous_absCoord v i)

theorem cbox_sub_farV {v : Space d} {h : ℝ} {i₀ : Fin d} {i j : ℕ} (hij : i < j) {x : Space d} (hx : x ∉ slabB v h i₀ (i + 1)) :
    cbox x ((2 : ℝ) ^ (2 - (i : ℝ))) ⊆ farV v h i₀ j := by
  simp only [slabB, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨k, hk, hx⟩ := hx
  intro y hy
  refine ⟨k, hk, ?_⟩
  have h1 := hy k
  have h2 := abs_sub_le (x k) (y k) (v k)
  rw [abs_sub_comm (x k) (y k)] at h2
  have e1 : (2 : ℝ) ^ (5 - ((i + 1 : ℕ) : ℝ)) = 16 * (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [show 5 - ((i + 1 : ℕ) : ℝ) = 4 + -(i : ℝ) by push_cast; ring, Real.rpow_add (by norm_num)]; norm_num
  have e2 : (2 : ℝ) ^ (2 - (i : ℝ)) = 4 * (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]; norm_num
  have e3 : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(i : ℝ)) := tmono (by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij.le
    linarith)
  have := tpos (-(i : ℝ))
  rw [e1] at hx; rw [e2] at h1
  linarith

/-- The choice of the level. -/
theorem exists_slab_level {v : Space d} {h : ℝ} {i₀ : Fin d} {l : ℕ} {x : Space d} (hx : x ∈ slabB v h i₀ l) {j : ℕ} (hlj : l ≤ j) :
    ∃ i, l ≤ i ∧ i ≤ j ∧ x ∈ slabB v h i₀ i ∧ (i = j ∨ i < j ∧ x ∉ slabB v h i₀ (i + 1)) := by
  induction j, hlj using Nat.le_induction with
  | base => exact ⟨l, le_rfl, le_rfl, hx, Or.inl rfl⟩
  | succ j hlj ih =>
    obtain ⟨i, h1, h2, h3, h4⟩ := ih
    rcases h4 with rfl | ⟨h4, h5⟩
    · by_cases h6 : x ∈ slabB v h i₀ (i + 1)
      · exact ⟨i + 1, h1.trans (Nat.le_succ i), le_rfl, h6, Or.inl rfl⟩
      · exact ⟨i, h1, Nat.le_succ i, h3, Or.inr ⟨Nat.lt_succ_self i, h6⟩⟩
    · exact ⟨i, h1, h2.trans (Nat.le_succ j), h3, Or.inr ⟨h4.trans (Nat.lt_succ_self j), h5⟩⟩

theorem ringR_sub_annA : (ringR : Set (Space d)) ⊆ annA := fun x hx =>
  ⟨fun i => (hx.1 i).trans (by norm_num), fun h => hx.2 fun i => (h i).trans (by norm_num)⟩

theorem width_le {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (1 / 8)) {l : ℕ} (hl : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32) :
    (2 : ℝ) ^ (5 - (l : ℝ)) ≤ h / 32 := by
  have e : (2 : ℝ) ^ (5 - (l : ℝ)) = 32 * ((2 : ℝ) ^ (-(l : ℝ) / 2) * (2 : ℝ) ^ (-(l : ℝ) / 2)) := by
    rw [← Real.rpow_add (by norm_num), show 5 - (l : ℝ) = 5 + (-(l : ℝ) / 2 + -(l : ℝ) / 2) by ring,
      Real.rpow_add (by norm_num)]
    norm_num
  rw [e]
  have h0 := tpos (-(l : ℝ) / 2)
  have h1 := hh.1; have h2 := hh.2
  have h3 : (2 : ℝ) ^ (-(l : ℝ) / 2) * (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32 * (1 / 32) := by gcongr; linarith
  linarith

/-- The bound for one point `x` of the slab `B_i`: (C4) for the cube of radius `h + 2^{5-i}`, with `i` in place of `j`. -/
theorem contact_bound {ξ q : ℝ} {L : ℕ} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)} (hE : IsLocallyRegular E)
    (hc : Certified ξ q L ⊤ η D E) {v : Space d} {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (1 / 8)) (hv : cbox v (4 * h) ⊆ ringR) {i₀ : Fin d}
    {l : ℕ} (hl : L ≤ l) (hlh : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32) {lam : ℝ} (hlam : 0 < lam) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) (hw1 : ∀ x, w x ≤ 1) (hwl : ∀ x ∈ cbox v h, w x ≤ lam) {i : ℕ} (hi : l ≤ i) {x y : Space d}
    (hx₀ : |x i₀ - v i₀| ≤ h / 2) (hx : x ∈ slabB v h i₀ i) (hy : y ∈ cbox v (h / 2)) :
    intDist (weylMet E w) (cbox v (2 * h)) x y ≤ L * gFun ξ q η ⊤ i x + ENNReal.ofReal lam * (L * gFun ξ q η ⊤ l x) +
      ENNReal.ofReal lam * (ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + 2 * L * gFun ξ q η ⊤ l y) := by
  have hh0 := hh.1
  have hil : (l : ℝ) ≤ i := by exact_mod_cast hi
  have hwi : (2 : ℝ) ^ (5 - (i : ℝ)) ≤ h / 32 := (tmono (by linarith)).trans (width_le hh hlh)
  have hei : (2 : ℝ) ^ (-(i : ℝ) / 2) ≤ h / 32 := (tmono (by linarith)).trans hlh
  have hp := tpos (5 - (i : ℝ))
  set r := h + (2 : ℝ) ^ (5 - (i : ℝ)) with hr
  have hxr : x ∈ cbox v r := fun k => by
    by_cases hk : k = i₀
    · subst hk; linarith
    · exact hx k hk
  have hyr : y ∈ cbox v r := fun k => (hy k).trans (by linarith)
  obtain ⟨x', hx', y', hy', h1, h2, h3⟩ := hc.cubes l i hl hi le_top r v (by linarith)
    (fun z hz => ringR_sub_annA (hv fun k => (hz k).trans (by linarith))) x hxr y hyr
  rw [hr, add_sub_cancel_right] at h3
  have hsub : (cbox v h : Set (Space d)) ⊆ cbox v (2 * h) := fun z hz k => (hz k).trans (by linarith)
  have hball : ∀ {p : Space d} {a b c : ℝ}, p ∈ cbox v a → b + a ≤ c → (cbox p b : Set (Space d)) ⊆ cbox v c :=
    fun {p a b c} hp hab z hz k => (abs_sub_le (z k) (p k) (v k)).trans ((add_le_add (hz k) (hp k)).trans hab)
  have a1 : intDist (weylMet E w) (cbox v (2 * h)) x x' ≤ L * gFun ξ q η ⊤ i x := by
    refine (intDist_anti _ (hball hxr (by linarith)) _ _).trans ((intDist_weylMet_le hE hw hpos one_pos (fun z _ => hw1 z) _ _).trans ?_)
    rwa [ENNReal.ofReal_one, one_mul]
  have a2 : intDist (weylMet E w) (cbox v (2 * h)) x' y' ≤ ENNReal.ofReal lam *
      (ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q η ⊤ l x + gFun ξ q η ⊤ l y)) :=
    (intDist_anti _ hsub _ _).trans ((intDist_weylMet_le hE hw hpos hlam hwl _ _).trans (mul_le_mul' le_rfl h3))
  have a3 : intDist (weylMet E w) (cbox v (2 * h)) y' y ≤ ENNReal.ofReal lam * (L * gFun ξ q η ⊤ l y) := by
    rw [intDist_symm]
    refine (intDist_anti _ hsub _ _).trans ((intDist_weylMet_le hE hw hpos hlam hwl _ _).trans (mul_le_mul' le_rfl ?_))
    exact (intDist_anti _ (hball hy (by linarith)) _ _).trans (h2.trans (mul_le_mul' le_rfl (gFun_anti _ _ _ hi _)))
  calc _ ≤ intDist (weylMet E w) (cbox v (2 * h)) x x' + (intDist (weylMet E w) (cbox v (2 * h)) x' y' +
        intDist (weylMet E w) (cbox v (2 * h)) y' y) := (intDist_tri _ _ _ x' _).trans (add_le_add le_rfl (intDist_tri _ _ _ y' _))
    _ ≤ _ := add_le_add a1 (add_le_add a2 a3)
    _ = _ := by ring

/-- `Σ_{ℓ ≤ i < j} 2^{-9i/10} ≤ 3 · 2^{-9ℓ/10}`. -/
theorem sum_geo_le (l j : ℕ) (hlj : l ≤ j) :
    ∑ i ∈ Finset.Ico l j, (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) ≤ 3 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) := by
  have hq : (2 : ℝ) ^ (-(9 / 10) : ℝ) ≤ 2 / 3 := by
    by_contra! hcon
    have h1 := pow_lt_pow_left₀ hcon (by norm_num) (n := 10) (by norm_num)
    have h2 : ((2 : ℝ) ^ (-(9 / 10) : ℝ)) ^ 10 = (2 : ℝ) ^ (-9 : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(9 / 10) : ℝ)), ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2, Real.rpow_neg (by norm_num)] at h1
    norm_num at h1
  suffices h : ∑ i ∈ Finset.Ico l j, (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) ≤
      3 * ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l) - (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) by
    have := tpos (-(9 / 10 : ℝ) * j); linarith
  induction j, hlj using Nat.le_induction with
  | base => simp
  | succ j hlj ih =>
    rw [Finset.sum_Ico_succ_top hlj]
    have e : (2 : ℝ) ^ (-(9 / 10 : ℝ) * ((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(9 / 10 : ℝ) * j) * (2 : ℝ) ^ (-(9 / 10) : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have := tpos (-(9 / 10 : ℝ) * j)
    rw [e]; nlinarith

end NonposCharge.Proofs
