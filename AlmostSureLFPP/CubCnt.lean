import AlmostSureLFPP.CubWin
import AlmostSureLFPP.CubTree

/-!
# Step CUb, part 10: the truncated fields of the noise and the count

`nD S l n t`: the field with the scales `> 2^{-(n-t+l)}`, which is taken away at the truncation `t` (nothing for `t > n`). `nG`: on this event the difference of two truncations is almost constant near `(y, 2^{s-n})`. `noi_count`: the hypothesis `count` of `Mdl`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem rs_rad {n s : ℕ} (h : s ≤ n) : rs (rad n : ℝ) s = rad (n - s) := by
  have h1 : (2 : ℝ) ^ n = 2 ^ s * 2 ^ (n - s) := by rw [← pow_add]; congr 1; omega
  rw [rs, Mnw.rad_eq_inv, Mnw.rad_eq_inv, h1]
  field_simp

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- what is taken away at the truncation `t` -/
def nD (S : Setup K P) (l n t : ℕ) (ω : Ω) : C(Space d, ℝ) := if t ≤ n then S.ht (n - t + l : ℕ) ω else 0

def nG (S : Setup K P) (l n : ℕ) (B : ℝ) (t : ℕ) (y : Space d) (s : ℕ) : Set Ω := {ω | nD S l n s ω - nD S l n t ω ∈ Lp (cbox y (20 * rs (rad n) s)) (2 * B / rs (rad n) s)}

/-- the increments of the coarse field at the level `s` are bounded -/
def nE (S : Setup K P) (l n : ℕ) (B : ℝ) (y : Space d) (s : ℕ) : Set Ω := {ω | S.ht (n - s + l : ℕ) ω ∈ Lp (cbox y (80 * rad (n - s))) (B / rad (n - s))}

theorem nD_lp (S : Setup K P) {l n s : ℕ} {B : ℝ} {y : Space d} {ω : Ω} (hs : s ≤ n) (h : ω ∈ nE S l n B y s) : nD S l n s ω ∈ Lp (cbox y (80 * rs (rad n) s)) (B / rs (rad n) s) := by
  rw [nD, ite_eq_left hs, rs_rad hs]; exact h

theorem nG_of (S : Setup K P) {l n s t : ℕ} {B : ℝ} (hB : 0 ≤ B) {y : Space d} {ω : Ω} (hst : s < t) (hs : s ≤ n) (h : ω ∈ nE S l n B y s) (ht : t ≤ n → ω ∈ nE S l n B y t) : ω ∈ nG S l n B t y s := by
  have he : (0 : ℝ) < rad n := (rad n).2
  have hr := rs_pos he s
  have h1 := nD_lp S hs h
  have hsub : cbox y (20 * rs (rad n) s) ⊆ cbox y (80 * rs (rad n) s) := fun x hx i => (hx i).trans (by linarith)
  by_cases htn : t ≤ n
  · have h2 := nD_lp S htn (ht htn)
    have h3 : rs (rad n) s ≤ rs (rad n) t := rs_mono he hst.le
    have hsub' : cbox y (20 * rs (rad n) s) ⊆ cbox y (80 * rs (rad n) t) := fun x hx i => (hx i).trans (by linarith)
    have h4 := Lp.sub (Lp.mono hsub le_rfl h1) (Lp.mono hsub' (div_le_div_of_nonneg_left hB hr h3) h2)
    exact Lp.mono Subset.rfl (le_of_eq (by ring)) h4
  · have e : nD S l n t ω = 0 := ite_eq_right htn
    have h5 : B / rs (rad n) s ≤ 2 * B / rs (rad n) s := by gcongr; linarith
    have h6 : nD S l n s ω - nD S l n t ω ∈ Lp (cbox y (20 * rs (rad n) s)) (2 * B / rs (rad n) s) := by
      rw [e, sub_zero]; exact Lp.mono hsub h5 h1
    exact h6

/-- the difference of the truncations `s < t ≤ n` depends on the scales `≤ 2^{-(n-t+l)}` -/
theorem meas_nG {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) {l n s t : ℕ} (B : ℝ) (y : Space d) (hst : s < t) (ht : t ≤ n) : MeasurableSet[noiseBlockSigma P S.W (Sm d ((n - t + l : ℕ) : ℝ))] (nG S l n B t y s) := by
  have hle : ((n - t + l : ℕ) : ℝ≥0) ≤ ((n - s + l : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : n - t + l ≤ n - s + l)
  have h1 : ∀ x, Measurable[noiseBlockSigma P S.W (Sm d ((n - t + l : ℕ) : ℝ))] fun ω => (nD S l n s ω - nD S l n t ω) x := fun x => by
    have := meas_small hR S hle x
    have e : (((n - t + l : ℕ) : ℝ≥0) : ℝ) = ((n - t + l : ℕ) : ℝ) := NNReal.coe_natCast _
    rw [e] at this
    simp only [nD, ite_eq_left ht, ite_eq_left (hst.le.trans ht), ContinuousMap.sub_apply]
    exact this
  exact meas_Lp (m := noiseBlockSigma P S.W (Sm d ((n - t + l : ℕ) : ℝ))) (isCompact_cbox y _) _ fun x _ x' _ => (h1 x).sub (h1 x')

end

theorem ncard_filter {J : Finset ℕ} (p : ℕ → Prop) [DecidablePred p] : {s | s ∈ J ∧ p s}.ncard = (J.filter p).card := by
  rw [← ncard_coe_finset]; congr 1; ext s; simp

open Classical in
theorem noi_count (hd : 3 ≤ d) (K : NoiseKernel d) {l : ℕ} (hl : 1 ≤ l) {A : ℝ} (hA : 0 ≤ A) : ∃ B₁ C₁ : ℝ, 0 < B₁ ∧ 0 ≤ C₁ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), HasJointSharpField S → ∀ B, B₁ ≤ B →
    (∀ (z : Space d) (s n : ℕ) (E : Set Ω), MeasurableSet[noiseBlockSigma P S.W (Sm d ((n - s + l : ℕ) : ℝ))] E → P E ≤ 2 * P (E ∩ nE S l n B z s)) ∧
    ∀ (n : ℕ) (y : Space d) (t a w : ℕ) (J : Finset ℕ) (F : ℕ → Set Ω), a + w < t → t ≤ n + 1 → 1 ≤ w → (∀ s ∈ J, a ≤ s ∧ s ≤ a + w) → w ≤ 8 * J.card →
      (∀ s ∈ J, MeasurableSet[noiseBlockSigma P S.W (nReg l y (n - s))] (F s) ∧ P (F s)ᶜ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(56 * (8 * A + 1))))) →
      P {ω | J.card < 4 * {s | s ∈ J ∧ ¬ (ω ∈ F s ∧ ω ∈ nG S l n B t y s)}.ncard} ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(A * w))) := by
  obtain ⟨B₀, hB₀, H₀⟩ := half_prob K l
  obtain ⟨B₁, C₁, hB₁, hC₁, H₁⟩ := win_count hd K l hA
  obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
  refine ⟨max B₀ B₁, 1 + 2 * C₁, lt_max_of_lt_left hB₀, by linarith, fun {Ω} _ {P} S hS B hB => ?_⟩
  have hBB₀ := (le_max_left _ _).trans hB
  have hBB₁ := (le_max_right _ _).trans hB
  have hB0 : 0 ≤ B := hB₀.le.trans hBB₀
  have half : ∀ (z : Space d) (s n : ℕ) (E : Set Ω), MeasurableSet[noiseBlockSigma P S.W (Sm d ((n - s + l : ℕ) : ℝ))] E → P E ≤ 2 * P (E ∩ nE S l n B z s) := fun z s n E hE =>
    half_ind hl hBB₀ S z (n - s) (H₀ S z (n - s)) hE
  refine ⟨half, fun n y t a w J F hat ht hw hJ hc hF => ?_⟩
  have := S.isProbabilityMeasure
  -- the events
  have hX : P {ω | 1 / 8 * (J.card : ℝ) < ({s | s ∈ J ∧ ω ∉ F s}.ncard : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(A * w))) := by
    have hinj : ∀ s ∈ J, ∀ s' ∈ J, n - s = n - s' → s = s' := fun s hs s' hs' h => by
      have := hJ s hs; have := hJ s' hs'; omega
    have hcard : (J.image (n - ·)).card = J.card := Finset.card_image_of_injOn fun s hs s' hs' h => hinj s hs s' hs' h
    have h1 := loc_count hA S l y (w := w) (J := J.image (n - ·)) (E := fun j => F (n - j)) (by rw [hcard]; exact hc) fun j hj => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
      have e : n - (n - s) = s := by have := hJ s hs; omega
      simp only [e]; exact hF s hs
    rw [hcard] at h1
    refine (measure_mono fun ω hω => ?_).trans h1
    refine lt_of_lt_of_le (show 1 / 8 * (J.card : ℝ) < _ from hω) (Nat.cast_le.2 ?_)
    rw [ncard_filter]
    refine Finset.card_le_card_of_injOn (n - ·) (fun s hs => ?_) fun s hs s' hs' h => hinj s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 h
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    have e : n - (n - s) = s := by have := hJ s hs1; omega
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hs1, by rw [e]; exact hs2⟩
  have hYY : P {ω | 1 / 8 * (J.card : ℝ) < ({s | s ∈ J ∧ ω ∉ nE S l n B y s}.ncard : ℝ)} ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(A * w))) := by
    have hinj : ∀ s ∈ J, ∀ s' ∈ J, a + w - s = a + w - s' → s = s' := fun s hs s' hs' h => by
      have := hJ s hs; have := hJ s' hs'; omega
    have hcard : (J.image (a + w - ·)).card = J.card := Finset.card_image_of_injOn fun s hs s' hs' h => hinj s hs s' hs' h
    have h1 := H₁ S hS y (n - (a + w)) w (J.image (a + w - ·)) hw (fun i hi => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      have := hJ s hs; omega) (by rw [hcard]; exact hc) B hBB₁
    rw [hcard] at h1
    refine (measure_mono fun ω hω => ?_).trans h1
    refine lt_of_lt_of_le (show 1 / 8 * (J.card : ℝ) < _ from hω) (Nat.cast_le.2 ?_)
    rw [ncard_filter]
    refine Finset.card_le_card_of_injOn (a + w - ·) (fun s hs => ?_) fun s hs s' hs' h => hinj s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 h
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    have e : n - (a + w) + (a + w - s) = n - s := by have := hJ s hs1; omega
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hs1, fun h => hs2 (wgt_lp S (by rw [← e]; exact h))⟩
  have hsub : ∀ ω, (t ≤ n → ω ∈ nE S l n B y t) → 1 / 8 * (J.card : ℝ) < ({s | s ∈ J ∧ ω ∉ nG S l n B t y s}.ncard : ℝ) → 1 / 8 * (J.card : ℝ) < ({s | s ∈ J ∧ ω ∉ nE S l n B y s}.ncard : ℝ) := fun ω ht h =>
    h.trans_le (Nat.cast_le.2 (ncard_le_ncard (fun s hs => ⟨hs.1, fun h' => hs.2 (nG_of S hB0 (by have := hJ s hs.1; omega) (by have := hJ s hs.1; omega) h' ht)⟩) (J.finite_toSet.subset fun s hs => hs.1)))
  have hY : P {ω | 1 / 8 * (J.card : ℝ) < ({s | s ∈ J ∧ ω ∉ nG S l n B t y s}.ncard : ℝ)} ≤ 2 * ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(A * w))) := by
    by_cases htn : t ≤ n
    · have hm := meas_card (m := noiseBlockSigma P S.W (Sm d ((n - t + l : ℕ) : ℝ))) J (E := fun s => (nG S l n B t y s)ᶜ) (fun s hs => (meas_nG hR S B y (by have := hJ s hs; omega) htn).compl) fun c => 1 / 8 * (J.card : ℝ) < (c : ℝ)
      refine (half y t n _ hm).trans (mul_le_mul_right ((measure_mono ?_).trans hYY) 2)
      rintro ω ⟨h1, h2⟩
      exact hsub ω (fun _ => h2) h1
    · refine (measure_mono fun ω hω => ?_).trans (hYY.trans (le_mul_of_one_le_left (by positivity) one_le_two))
      exact hsub ω (fun h => absurd h htn) hω
  have hr : (0 : ℝ) ≤ (2 : ℝ) ^ (-(A * w)) := by positivity
  refine (measure_mono (fun ω hω => ?_ : _ ⊆ {ω | 1 / 8 * (J.card : ℝ) < ({s | s ∈ J ∧ ω ∉ F s}.ncard : ℝ)} ∪ {ω | 1 / 8 * (J.card : ℝ) < ({s | s ∈ J ∧ ω ∉ nG S l n B t y s}.ncard : ℝ)})).trans ((measure_union_le _ _).trans ((add_le_add hX hY).trans (le_of_eq ?_)))
  · by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn
    have h1 : {s | s ∈ J ∧ ¬ (ω ∈ F s ∧ ω ∈ nG S l n B t y s)} ⊆ {s | s ∈ J ∧ ω ∉ F s} ∪ {s | s ∈ J ∧ ω ∉ nG S l n B t y s} := fun s ⟨hs, h⟩ => by
      by_cases hFs : ω ∈ F s
      · exact Or.inr ⟨hs, fun h' => h ⟨hFs, h'⟩⟩
      · exact Or.inl ⟨hs, hFs⟩
    have hfin : ∀ p : ℕ → Prop, {s | s ∈ J ∧ p s}.Finite := fun p => J.finite_toSet.subset fun s hs => hs.1
    have h2 : (({s | s ∈ J ∧ ¬ (ω ∈ F s ∧ ω ∈ nG S l n B t y s)}.ncard : ℕ) : ℝ) ≤ ({s | s ∈ J ∧ ω ∉ F s}.ncard : ℝ) + ({s | s ∈ J ∧ ω ∉ nG S l n B t y s}.ncard : ℝ) := by
      exact_mod_cast (ncard_le_ncard h1 ((hfin _).union (hfin _))).trans (ncard_union_le _ _)
    have h3 : (J.card : ℝ) < 4 * ({s | s ∈ J ∧ ¬ (ω ∈ F s ∧ ω ∈ nG S l n B t y s)}.ncard : ℝ) := by exact_mod_cast hω
    linarith [hn.1, hn.2]
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hr (by positivity)]
    congr 1; ring

end AlmostSureLFPP.Cub
