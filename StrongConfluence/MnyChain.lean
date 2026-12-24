import StrongConfluence.NrmCubes
import PositiveQMetric.Field.AnnularCount

/-!
# Many scales at one point

`IsLocal P h U E`: the event `E` is almost surely equal to an event of the field on `U` modulo constants (`restrictionSigma h U`).

`chain`: let `E j` be local to the cubical shell `z j + 2^{-j}·A(a,b)`, with centers `|z j - x| ≤ c₀ 2^{-j}`, `c₀ < a`. If all `E j`, `n₁ ≤ j ≤ n₂`, have probability at least `1 - q`, then the probability that at least a fraction `δ` of them fails is at most
`C 2^{-A N}`, `N = n₂ - n₁ + 1`. Here `q` and `C` depend on `d, a, b, c₀, δ, A` only, and `j` runs through integers, so small and large scales are treated at once.

The shells of neighbouring scales overlap. The scales are divided into residue classes modulo a separation `L` of the library theorem `annular_bad_event_count`, each filled up to the same number `N/L + 1` of terms. The moving centers cost nothing: `z j + 2^{-j}A(a,b)` lies in a Euclidean annulus around `x`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric NonposCharge.Proofs
open HigherDimLQGMetric (IsWholeSpaceLGF DistRd ann)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace StrongConfluence.Mny

open Nrm

variable {d : ℕ}

/-- `2^{-j}` -/
def rad (j : ℤ) : ℝ := (2 : ℝ) ^ (-j)

theorem rad_pos (j : ℤ) : 0 < rad j := zpow_pos two_pos _

/-- `E` is almost surely equal to an event of the field on `U` modulo constants. -/
def IsLocal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d) (U : Set (Space d)) (E : Set Ω) : Prop :=
  ∃ F : Set Ω, MeasurableSet[restrictionSigma h U] F ∧ E =ᵐ[P] F

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {U V : Set (Space d)} {E : Set Ω}

theorem IsLocal.mono (hE : IsLocal P h U E) (hUV : U ⊆ V) : IsLocal P h V E := by
  obtain ⟨F, hF, e⟩ := hE
  exact ⟨F, restrictionSigma_mono h hUV F hF, e⟩

theorem IsLocal.compl (hE : IsLocal P h U E) : IsLocal P h U Eᶜ := by
  obtain ⟨F, hF, e⟩ := hE
  exact ⟨Fᶜ, @MeasurableSet.compl _ F (restrictionSigma h U) hF, e.compl⟩

theorem IsLocal.nullMeasurableSet (hh : Measurable h) (hE : IsLocal P h U E) : NullMeasurableSet E P := by
  obtain ⟨F, hF, e⟩ := hE
  exact NullMeasurableSet.congr (restrictionSigma_le_ambient hh U F hF).nullMeasurableSet e.symm

theorem isLocal_univ : IsLocal P h U univ := ⟨univ, @MeasurableSet.univ _ (restrictionSigma h U), EventuallyEq.rfl⟩
theorem isLocal_empty : IsLocal P h U ∅ := ⟨∅, @MeasurableSet.empty _ (restrictionSigma h U), EventuallyEq.rfl⟩
end

theorem supD_le_norm (z x : Space d) : supD z x ≤ ‖x - z‖ := by
  rw [supD, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  simpa using PiLp.norm_apply_le (x - z) i

theorem norm_le_supD (z x : Space d) : ‖x - z‖ ≤ √d * supD z x := by
  have h := cbox_subset_closedBall z (supD_nonneg z x) ((supD_le_iff (supD_nonneg z x)).1 le_rfl)
  rwa [Metric.mem_closedBall, dist_eq_norm] at h

theorem supD_comm (z x : Space d) : supD z x = supD x z := by
  rw [supD, supD, ← norm_neg]
  congr 1; funext i; simp

theorem supD_triangle (z x y : Space d) : supD z y ≤ supD z x + supD x y := by
  have e : (fun i => y i - z i) = (fun i => x i - z i) + fun i => y i - x i := by funext i; simp
  rw [supD, e]; exact norm_add_le _ _

/-- A cubical shell with a center near `x` lies in a Euclidean annulus around `x`. -/
theorem shl_subset_ann {a b c₀ r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 < b) (hc₀ : 0 ≤ c₀) {z x : Space d} (hz : supD z x ≤ c₀ * r) :
    shl z r a b ⊆ ann x ((a - c₀) * r) ((√d + 1) * (b + c₀) * r) := fun y hy => by
  rw [mem_shl hr ha hb] at hy
  have h1 := supD_triangle z x y
  have h2 := supD_triangle x z y
  rw [supD_comm x z] at h2
  have h3 := supD_le_norm x y
  have h4 := norm_le_supD x y
  refine ⟨by nlinarith, h4.trans_lt ?_⟩
  have h5 : supD x y ≤ (b + c₀) * r := by nlinarith
  have h6 : 0 < (b + c₀) * r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg d)]

/-- The covering of `{n₁, …, n₂}` by the residue classes modulo `L`, each with `N/L + 1` terms. -/
theorem card_le_classes {n₁ n₂ : ℤ} {L N : ℕ} (hL : 0 < L) (hN : (N : ℤ) = n₂ - n₁ + 1) (p : ℤ → Prop) [DecidablePred p] :
    ((Finset.Icc n₁ n₂).filter p).card ≤ ∑ i : Fin L, ((Finset.univ : Finset (Fin (N / L + 1))).filter fun t => (n₁ + i.val + L * t.val ≤ n₂ ∧ p (n₁ + i.val + L * t.val))).card := by
  classical
  rw [← Finset.card_sigma]
  refine le_trans (Finset.card_le_card fun j hj => ?_) (Finset.card_image_le (f := fun u : (_ : Fin L) × Fin (N / L + 1) => n₁ + (u.1.val : ℤ) + L * u.2.val))
  obtain ⟨hj, hp⟩ := Finset.mem_filter.1 hj
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
  have e : n₁ + ((k % L : ℕ) : ℤ) + L * ((k / L : ℕ) : ℤ) = j := by
    have := Nat.mod_add_div k L
    have h3 : ((k % L : ℕ) : ℤ) + L * ((k / L : ℕ) : ℤ) = k := by exact_mod_cast this
    rw [add_assoc, h3]; omega
  have hkN : k < N := by omega
  refine Finset.mem_image.2 ⟨⟨⟨k % L, Nat.mod_lt _ hL⟩, ⟨k / L, Nat.lt_succ_of_le (Nat.div_le_div_right hkN.le)⟩⟩, ?_, e⟩
  refine Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  dsimp only
  rw [e]; exact ⟨h2, hp⟩

open Classical in
/-- **Many scales at one point.** -/
theorem chain (hd : 1 ≤ d) {a b c₀ δ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀) (hc : c₀ < a) (hδ : 0 < δ) (A : ℝ) :
    ∃ q C : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (x : Space d) (n₁ n₂ : ℤ) (z : ℤ → Space d) (E : ℤ → Set Ω), n₁ ≤ n₂ → (∀ j ∈ Finset.Icc n₁ n₂, supD (z j) x ≤ c₀ * rad j) →
      (∀ j ∈ Finset.Icc n₁ n₂, IsLocal P h (shl (z j) (rad j) a b) (E j)) → (∀ j ∈ Finset.Icc n₁ n₂, P (E j)ᶜ ≤ ENNReal.ofReal q) →
      P {ω | δ * ((n₂ - n₁ + 1 : ℤ) : ℝ) ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∉ E j).card : ℝ)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * ((n₂ - n₁ + 1 : ℤ) : ℝ)))) := by
  have ha : 0 < a := hc₀.trans_lt hc
  have hb : 0 < b := ha.trans hab
  have hsd := Real.sqrt_nonneg (d : ℝ)
  obtain ⟨κ, hκ, L₀, hcount⟩ := annular_bad_event_count hd (a := a - c₀) (b := (√d + 1) * (b + c₀)) (p := 2) (sub_pos.2 hc) (by nlinarith) (by norm_num)
  set L := L₀ + 1 with hLdef
  have hL : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set A' := max A 0 with hA'
  have hA0 : 0 ≤ A' := le_max_right _ _
  set θ : ℝ := (2 : ℝ) ^ (-(A' * L)) / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    have : (2 : ℝ) ^ (-(A' * L)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (by positivity))
    linarith
  set δ' : ℝ := δ / (2 * L) with hδ'
  have hδ0 : 0 < δ' := by positivity
  refine ⟨θ ^ (2 / δ'), L, Real.rpow_pos_of_pos hθ0 _, Real.rpow_le_one hθ0.le hθ1 (by positivity), hLr.le, ?_⟩
  intro Ω _ P _ h hh x n₁ n₂ z E hn hz hE hq
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n₂ - n₁ + 1 by omega)
  have hN1 : 1 ≤ N := by omega
  rw [hN, Int.cast_natCast]
  set n := N / L + 1 with hndef
  choose! F hFm hFE using hE
  let S : Fin L → ℕ → ℤ := fun i t => n₁ + i.val + L * t
  let G : Fin L → Fin n → Set Ω := fun i t => if S i t ≤ n₂ then (F (S i t))ᶜ else ∅
  have hmem : ∀ i t, S i t ≤ n₂ → S i t ∈ Finset.Icc n₁ n₂ := fun i t ht => Finset.mem_Icc.2 ⟨by
    have h0 : (0 : ℤ) ≤ L * t := by positivity
    simp only [S]; omega, ht⟩
  let T : Fin L → Set Ω := fun i => {ω | δ' * n ≤ (((Finset.univ : Finset (Fin n)).filter fun t => ω ∈ G i t).card : ℝ)}
  have hT : ∀ i, P (T i) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(A * N))) := fun i => by
    have h1 := hcount P h hh x (fun _ => x) (fun t => rad (S i t)) (fun t => rad_pos _) (fun t => ?_) (fun t => by simpa using mul_nonneg hκ.le (rad_pos _).le) n
      (fun t => ann x ((a - c₀) * rad (S i t)) ((√d + 1) * (b + c₀) * rad (S i t))) (G i) (fun t => subset_rfl) (fun t => ?_) (θ ^ (2 / δ')) δ' (Real.rpow_nonneg hθ0.le _)
      (Real.rpow_le_one hθ0.le hθ1 (by positivity)) hδ0.le (fun t => ?_)
    · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have e1 : (θ ^ (2 / δ')) ^ (δ' * n / 2) = θ ^ n := by
        rw [← Real.rpow_mul hθ0.le, ← Real.rpow_natCast]; congr 1; field_simp
      rw [e1, ← mul_pow, hθ, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h2 : N ≤ L * n := (Nat.lt_mul_div_succ N hL).le
      have h3 : (N : ℝ) ≤ L * n := by exact_mod_cast h2
      have h4 : A * N ≤ A' * (L * n) := (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N)).trans (mul_le_mul_of_nonneg_left h3 hA0)
      linarith
    · have e : rad (S i (t + 1)) = (1 / 2 : ℝ) ^ L * rad (S i t) := by
        rw [rad, rad, one_div, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ two_ne_zero]
        congr 1; simp only [S]; push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (rad_pos _).le
    · by_cases ht : S i t ≤ n₂
      · simp only [G, ite_eq_left ht]
        exact (restrictionSigma_mono h (shl_subset_ann (rad_pos _) ha.le hb hc₀ (hz _ (hmem i t ht))) _ (hFm _ (hmem i t ht))).compl
      · simp only [G, ite_eq_right ht]; exact @MeasurableSet.empty _ (restrictionSigma h _)
    · by_cases ht : S i t ≤ n₂
      · simp only [G, ite_eq_left ht]
        refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hθ0.le _) ?_
        rw [← measure_congr (hFE _ (hmem i t ht)).compl]
        exact hq _ (hmem i t ht)
      · simp only [G, ite_eq_right ht, measureReal_empty]; exact Real.rpow_nonneg hθ0.le _
  have hsub : {ω | δ * (N : ℝ) ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∉ E j).card : ℝ)} ≤ᵐ[P] ⋃ i, T i := by
    have hae : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc n₁ n₂, (ω ∈ E j ↔ ω ∈ F j) := by
      refine (ae_ball_iff (Finset.countable_toSet _)).2 fun j hj => ?_
      filter_upwards [hFE j hj] with ω hω
      exact Iff.of_eq hω
    filter_upwards [hae] with ω hω hbad
    have h1 := card_le_classes hL hN.symm (fun j => ω ∉ E j)
    have h2 : (δ * N : ℝ) ≤ ∑ i : Fin L, (((Finset.univ : Finset (Fin n)).filter fun t => ω ∈ G i t).card : ℝ) := by
      refine (show δ * (N : ℝ) ≤ _ from hbad).trans ?_
      rw [← Nat.cast_sum]
      refine Nat.cast_le.2 (h1.trans (Finset.sum_le_sum fun i _ => Finset.card_le_card fun t ht => ?_))
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have h3' : S i t ≤ n₂ := h3
      simp only [G, ite_eq_left h3']
      exact fun h5 => h4 ((hω _ (hmem i t h3')).2 h5)
    have h3 : ∑ i : Fin L, δ' * n ≤ ∑ i : Fin L, (((Finset.univ : Finset (Fin n)).filter fun t => ω ∈ G i t).card : ℝ) := by
      refine le_trans ?_ h2
      have h4 : (n : ℝ) ≤ 2 * N := by
        have : n ≤ 2 * N := by have := Nat.div_le_self N L; omega
        exact_mod_cast this
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ']
      have e : (L : ℝ) * (δ / (2 * L) * n) = δ * (n / 2) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h3
    exact mem_iUnion.2 ⟨i, hi⟩
  calc _ ≤ P (⋃ i, T i) := measure_mono_ae hsub
    _ ≤ ∑ i, P (T i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin L, ENNReal.ofReal ((2 : ℝ) ^ (-(A * N))) := Finset.sum_le_sum fun i _ => hT i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul hLr.le, ENNReal.ofReal_natCast]

end StrongConfluence.Mny
