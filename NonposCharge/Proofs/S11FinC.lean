import NonposCharge.Proofs.S11FinB
import NonposCharge.Proofs.S02PathArm
import HigherDimLQGMetric.Events.AnnulusGeometry

/-!
# Lemma 11.10 (`lem:finite`), third part: shells and the choice of the scale

`shell a b = {a ≤ |x|_∞ ≤ b}`; `ring j x = {2·2^{-j} ≤ |·-z_j(x)|_∞ ≤ 8·2^{-j}}` is the set `G_j` of the text.
`exists_good_scale`: among the certified scales in `[J,2J]` there is one for which `G_j` has at most the part `4/J` of a given measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt isClosed_cbox isOpen_obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-! ### Shells -/

/-- `{a ≤ |x|_∞ ≤ b}` -/
def shell (d : ℕ) (a b : ℝ) : Set (Space d) := cbox 0 b \ obox 0 a

theorem mem_shell_S11Fin {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {x : Space d} : x ∈ shell d a b ↔ a ≤ supD 0 x ∧ supD 0 x ≤ b := by
  rw [shell, Set.mem_sdiff, ← supD_le_iff hb, ← supD_lt_iff ha, not_lt, and_comm]

theorem supD_smul (t : ℝ) (x : Space d) : supD 0 (t • x) = |t| * supD 0 x := by
  have h : (fun i => (t • x) i - (0 : Space d) i) = t • fun i => x i - (0 : Space d) i := by
    ext i; simp
  rw [supD, h, norm_smul, Real.norm_eq_abs, supD]

theorem isConnected_shell_S11Fin (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IsConnected (shell d a b) := by
  have hne : ∀ u ∈ Metric.sphere (0 : Space d) 1, 0 < supD 0 u := fun u hu => supD_pos fun h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu
    exact zero_ne_one hu
  have himage : shell d a b = (fun p : ℝ × Space d => (p.1 / supD 0 p.2) • p.2) '' (Icc a b ×ˢ Metric.sphere 0 1) := by
    ext x
    rw [mem_shell_S11Fin ha (ha.le.trans hab)]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h => by
        rw [h, supD_self] at hx; linarith [hx.1]
      have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hs := supD_pos hx0
      refine ⟨(supD 0 x, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      · simp only [supD_smul, smul_smul, abs_of_pos (inv_pos.2 hn)]
        rw [show supD 0 x / (‖x‖⁻¹ * supD 0 x) * ‖x‖⁻¹ = 1 by field_simp, one_smul]
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have hs := hne u hu
      have ht0 : 0 < t := ha.trans_le ht.1
      simp only [supD_smul, abs_of_pos (div_pos ht0 hs), div_mul_cancel₀ _ hs.ne']
      exact ht
  rw [himage]
  refine ((isConnected_Icc hab).prod (isConnected_unit_sphere hd)).image _ ?_
  have hc : Continuous fun u : Space d => supD 0 u :=
    continuous_of_lip fun y z r h => supD_lip (by omega) 0 y z r h
  exact (continuousOn_fst.div (hc.comp_continuousOn continuousOn_snd) fun p hp => (hne p.2 hp.2).ne').smul continuousOn_snd

/-- Numerical bounds for the level `ℓ = Λ + 20`. -/
theorem level_bounds (L : ℕ) : (2 : ℝ) ^ (5 - ((L + 20 : ℕ) : ℝ)) ≤ 1 / 16 ∧
    (2 : ℝ) ^ (-((L + 20 : ℕ) : ℝ) / 2) ≤ 1 / 256 ∧ (2 : ℝ) ^ (-((L + 20 : ℕ) : ℝ)) ≤ 1 / 256 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have key : ∀ y : ℝ, y ≤ -8 → (2 : ℝ) ^ y ≤ 1 / 256 := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hy).trans (by
      rw [show (-8 : ℝ) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num)
  push_cast
  exact ⟨(key _ (by linarith)).trans (by norm_num), key _ (by linarith), key _ (by linarith)⟩

theorem exists_shellCover (hd : 2 ≤ d) (L : ℕ) : ∃ T : Set (Space d), IsCubeUnion (L + 20) T ∧ IsConnected T ∧
    shell d 3 7 ⊆ T ∧ supNhd T ((2 : ℝ) ^ (-((L + 20 : ℕ) : ℝ) / 2)) ⊆ shell d 2 8 := by
  obtain ⟨T, hT, hTc, hKT, h⟩ := exists_cubeCover (isConnected_shell_S11Fin hd (show (0 : ℝ) < 3 by norm_num) (by norm_num : (3 : ℝ) ≤ 7))
    (M := 7) (fun x hx => hx.1) (L + 20)
  obtain ⟨-, h1, h2⟩ := level_bounds L
  refine ⟨T, hT, hTc, hKT, fun p ⟨t, ht, hp⟩ => ?_⟩
  obtain ⟨k, hk, htk⟩ := h t ht
  have e1 := abs_le.1 (supD_lip (by omega) 0 _ _ _ hp)
  have e2 := abs_le.1 (supD_lip (by omega) 0 _ _ _ htk)
  rw [mem_shell_S11Fin (by norm_num) (by norm_num)] at hk ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hk.1, hk.2]

theorem shell_subset_annA : shell d 2 8 ⊆ annA := fun _ hx =>
  ⟨fun i => (hx.1 i).trans (by norm_num), fun h => hx.2 fun i => (h i).trans (by norm_num)⟩

/-! ### The choice of the scale -/

/-- `G_j = {2·2^{-j} ≤ |·-z_j(x)|_∞ ≤ 8·2^{-j}}` -/
def ring (j : ℕ) (x : Space d) : Set (Space d) :=
  cbox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) \ obox (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ)))

theorem measurableSet_ring (j : ℕ) (x : Space d) : MeasurableSet (ring j x) :=
  (isClosed_cbox _ _).measurableSet.diff (isOpen_obox _ _).measurableSet

theorem centerAt_near' (j : ℕ) (x : Space d) (i : Fin d) :
    |x i - centerAt j x i| ≤ 1 / 1024 * (2 : ℝ) ^ (-(j : ℝ)) := by
  have h := centerAt_near (j : ℤ) x i
  rw [Int.cast_natCast] at h
  refine h.trans_eq ?_
  congr 1
  rw [show (-10 : ℝ) = ((-10 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num

theorem ring_overlap {j j' : ℕ} {x p : Space d} (h : p ∈ ring j x) (h' : p ∈ ring j' x) : j' ≤ j + 2 := by
  by_contra hlt
  have h3 : (j : ℝ) + 3 ≤ j' := by exact_mod_cast (by omega : j + 3 ≤ j')
  have h4 : (2 : ℝ) ^ (-(j' : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ)) / 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show -(j' : ℝ) ≤ -(j : ℝ) - 3 by linarith)).trans_eq ?_
    rw [Real.rpow_sub (by norm_num)]; norm_num
  refine h.2 fun i => ?_
  have e1 := h'.1 i
  have e2 := centerAt_near' j x i
  have e3 := centerAt_near' j' x i
  have hp := tpos (-(j : ℝ))
  calc |p i - centerAt j x i| ≤ |p i - centerAt j' x i| + |centerAt j' x i - x i| + |x i - centerAt j x i| := by
        have := abs_add_three (p i - centerAt j' x i) (centerAt j' x i - x i) (x i - centerAt j x i)
        rwa [show p i - centerAt j' x i + (centerAt j' x i - x i) + (x i - centerAt j x i) = p i - centerAt j x i by ring] at this
    _ < 2 * (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [abs_sub_comm (centerAt j' x i)]; linarith

open Classical in
theorem sum_measure_ring_le (ν : Measure (Space d)) (F : Finset ℕ) (x : Space d) : ∑ j ∈ F, ν (ring j x) ≤ 3 * ν univ := by
  have h1 : ∀ p : Space d, ∑ j ∈ F, (ring j x).indicator (fun _ => (1 : ℝ≥0∞)) p ≤ 3 := fun p => by
    simp only [indicator_apply, Finset.sum_boole]
    have h2 : (F.filter fun j => p ∈ ring j x).card ≤ 3 := by
      rcases (F.filter fun j => p ∈ ring j x).eq_empty_or_nonempty with h | h
      · rw [h]; simp
      · refine (Finset.card_le_card (t := Finset.Icc (Finset.min' _ h) (Finset.min' _ h + 2)) fun j hj => ?_).trans
          (by rw [Nat.card_Icc]; omega)
        exact Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hj,
          ring_overlap (Finset.mem_filter.1 (Finset.min'_mem _ h)).2 (Finset.mem_filter.1 hj).2⟩
    exact_mod_cast h2
  calc ∑ j ∈ F, ν (ring j x) = ∑ j ∈ F, ∫⁻ p, (ring j x).indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν :=
        Finset.sum_congr rfl fun j _ => by rw [lintegral_indicator_const (measurableSet_ring j x), one_mul]
    _ = ∫⁻ p, ∑ j ∈ F, (ring j x).indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν :=
        (lintegral_finsetSum _ fun j _ => measurable_const.indicator (measurableSet_ring j x)).symm
    _ ≤ ∫⁻ _, 3 ∂ν := lintegral_mono h1
    _ = 3 * ν univ := lintegral_const _

theorem exists_good_scale (ν : Measure (Space d)) (x : Space d) {J : ℕ} (hJ : 1 ≤ J) {G : ℕ → Prop}
    (h : 3 / 4 * (J : ℝ) ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ G j}) :
    ∃ j : ℕ, J ≤ j ∧ j ≤ 2 * J ∧ G j ∧ ν (ring j x) ≤ ENNReal.ofReal (4 / J) * ν univ := by
  by_contra! hcon
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hfin : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ G j}.Finite := (Set.finite_Icc J (2 * J)).subset fun j hj => ⟨hj.1, hj.2.1⟩
  rw [Set.ncard_eq_toFinset_card _ hfin] at h
  set F := hfin.toFinset with hF
  have hne : F.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) h
    exact_mod_cast this
  have h1 : ∑ _j ∈ F, ENNReal.ofReal (4 / J) * ν univ < ∑ j ∈ F, ν (ring j x) :=
    ENNReal.sum_lt_sum_of_nonempty hne fun j hj => by
      have hj' := hfin.mem_toFinset.1 hj
      exact hcon j hj'.1 hj'.2.1 hj'.2.2
  refine absurd (h1.trans_le (sum_measure_ring_le ν F x)) (not_lt.2 ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_ofNat]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', le_div_iff₀ hJ0]
  linarith

end NonposCharge.Proofs
