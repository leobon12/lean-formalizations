import SubcriticalLimit.A11Osc
import SubcriticalLimit.A11Round
import SubcriticalLimit.BrField

/-!
# Oscillation against the height (Lemma 3.3, (3.6) and (3.7))

* `osc_height`: almost surely, for all large `n`, all `z ∈ κ e^{-n} ℤ^d ∩ J`, `k ≤ n`, `|w - z|_∞ ≤ R e^{-n}`: `|H_k(w) - H_k(z)| ≤ V_n(z) ^ p`; `p > 1/2`.
* `height_all`: almost surely, for all `a < 1/(2q)`, for all large `n` and all mesh points `z ∈ J`: `a log n ≤ V_n(z)`.
* `oscBound_of_mesh`, `lowerBound_of_mesh`: for one `ω`, these give (3.6) and (3.7) for every choice of near points.
* `field_event`: all of it on one event, with the constants used later (`κ = 1`, `R = 6`, `p = 3/4`) and `near = rnd 1`.
* `tail_sum`: with Corollary 4.3, the sum over the scales.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Mx
open HigherDimLFPP.DGZ (cbox)
open SubcriticalLimit.Br (OscBound LowerBound)
open scoped ENNReal

namespace SubcriticalLimit.A11

universe u

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- `a log n ≤ V_n(z)` on the mesh, for every `a < 1/(2q)` on one event -/
theorem height_all (S : Setup K P) {κ : ℝ} (hκ : 0 < κ) {J : Set (Space d)} (hJ : Bornology.IsBounded J) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, a < 1 / (2 * qd d) → ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh κ n J, a * Real.log n ≤ V S n z ω := by
  have h : ∀ᵐ ω ∂P, ∀ r : ℚ, (r : ℝ) < 1 / (2 * qd d) → ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh κ n J, (r : ℝ) * Real.log n ≤ V S n z ω :=
    ae_all_iff.2 fun r => by
      by_cases hr : (r : ℝ) < 1 / (2 * qd d)
      · filter_upwards [height d K S κ hκ J hJ r hr] with ω hω _ using hω
      · exact Eventually.of_forall fun _ h => absurd h hr
  filter_upwards [h] with ω hω a ha
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn ha
  filter_upwards [hω r h2] with n hn z hz
  exact (mul_le_mul_of_nonneg_right h1.le (Real.log_natCast_nonneg n)).trans (hn z hz)

/-- **`A11Main`, first part**, for every `p > 1/2`, every mesh constant `κ` and every radius `R` -/
theorem osc_height (S : Setup K P) {p κ R : ℝ} (hp : 1 / 2 < p) (hκ : 0 < κ) (hR : 0 < R) {J : Set (Space d)} (hJ : Bornology.IsBounded J) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh κ n J, ∀ k ≤ n, ∀ w ∈ cbox z (R * Real.exp (-n)),
      |Ht S k w ω - Ht S k z ω| ≤ V S n z ω ^ p := by
  filter_upwards [osc_mesh S hp hκ hR hJ, height_all S hκ hJ] with ω h1 h2
  filter_upwards [h1, h2 0 (by have := qd_pos d; positivity)] with n h1 h2 z hz k hk w hw
  have hv : 0 ≤ V S n z ω := by simpa using h2 z hz
  have h3 : ENNReal.ofReal |Ht S k w ω - Ht S k z ω| ≤ osc S (times n) (R * Real.exp (-n)) z ω :=
    le_iSup₂_of_le (f := fun t (_ : t ∈ times n) => ⨆ w ∈ cbox z (R * Real.exp (-n)), ENNReal.ofReal |Ht S t w ω - Ht S t z ω|) (k : ℝ) ⟨k, hk, rfl⟩
      (le_iSup₂_of_le (f := fun w (_ : w ∈ cbox z (R * Real.exp (-n))) => ENNReal.ofReal |Ht S k w ω - Ht S k z ω|) w hw le_rfl)
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hv p)).1 (h3.trans (h1 z hz))

/-- (3.6) for one `ω` and every choice of near points -/
theorem oscBound_of_mesh {S : Setup K P} {ω : Ω} {p κ R : ℝ} {J J' : Set (Space d)} {near : ℕ → Space d → Space d}
    (h : ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh κ n J', ∀ k ≤ n, ∀ w ∈ cbox z (R * Real.exp (-n)), |Ht S k w ω - Ht S k z ω| ≤ V S n z ω ^ p)
    (hnear : ∀ᶠ n : ℕ in atTop, ∀ x ∈ J, near n x ∈ mesh κ n J' ∧ x ∈ cbox (near n x) (R * Real.exp (-n))) :
    OscBound (qd d) p J near fun k x => Ht S k x ω := by
  filter_upwards [h, hnear] with n h1 h2 x hx k hk
  exact h1 _ (h2 x hx).1 k hk x (h2 x hx).2

/-- (3.7) for one `ω`, every `a < 1/(2q)` -/
theorem lowerBound_of_mesh {S : Setup K P} {ω : Ω} {p κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {J J' : Set (Space d)} {near : ℕ → Space d → Space d}
    (h : ∀ a : ℝ, a < 1 / (2 * qd d) → ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh κ n J', a * Real.log n ≤ V S n z ω)
    (hnear : ∀ᶠ n : ℕ in atTop, ∀ x ∈ J, near n x ∈ mesh κ n J') (hosc : OscBound (qd d) p J near fun k x => Ht S k x ω)
    {a : ℝ} (ha : a < 1 / (2 * qd d)) : LowerBound (qd d) a J fun k x => Ht S k x ω := by
  have hq := qd_pos d
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt ha (by positivity : 0 < 1 / (2 * qd d)))
  obtain ⟨b', hb3, hb4⟩ := exists_between hb2
  have hb0 : 0 < b := (le_max_right _ _).trans_lt hb1
  filter_upwards [LowerBound.of_grid (G := fun n => mesh κ n J') hp0 hp1 hb0 hb3 hnear (h b' hb4) hosc] with n hn x hx
  exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb1.le) (Real.log_natCast_nonneg n)).trans (hn x hx)

/-- **`A11Main`**, everything on one event. The points `rnd 1 n x` lie in `nbhd 1 J`, so the bounds on the mesh are stated there; `J ⊆ nbhd 1 J`. -/
theorem field_event (S : Setup K P) {J : Set (Space d)} (hJ : Bornology.IsBounded J) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh 1 n (nbhd 1 J), ∀ k ≤ n, ∀ w ∈ cbox z (6 * Real.exp (-n)), |Ht S k w ω - Ht S k z ω| ≤ V S n z ω ^ (3 / 4 : ℝ)) ∧
      (∀ a : ℝ, a < 1 / (2 * qd d) → ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh 1 n (nbhd 1 J), a * Real.log n ≤ V S n z ω) ∧
      OscBound (qd d) (3 / 4) J (rnd 1) (fun k x => Ht S k x ω) ∧
      ∀ a : ℝ, a < 1 / (2 * qd d) → LowerBound (qd d) a J fun k x => Ht S k x ω := by
  have hJ' := isBounded_nbhd zero_le_one hJ
  filter_upwards [osc_height S (p := 3 / 4) (by norm_num) one_pos (by norm_num : (0 : ℝ) < 6) hJ', height_all S one_pos hJ'] with ω h1 h2
  have h3 : OscBound (qd d) (3 / 4) J (rnd 1) (fun k x => Ht S k x ω) :=
    oscBound_of_mesh h1 (Eventually.of_forall fun n x hx => ⟨rnd_mem_mesh one_pos n hx, mem_cbox_rnd one_pos (by norm_num) n x⟩)
  exact ⟨h1, h2, h3, fun a ha => lowerBound_of_mesh (by norm_num) (by norm_num) h2 (Eventually.of_forall fun n x hx => rnd_mem_mesh one_pos n hx) h3 ha⟩

/-- **Corollary 4.3 for the field, without hypotheses on `ω`**: this is what `StA12` needs. -/
theorem tail_sum (S : Setup K P) {J : Set (Space d)} (hJ : Bornology.IsBounded J) :
    ∀ᵐ ω ∂P, ∀ η θ : ℝ, 0 < η → 0 < θ → θ < η * (1 / (2 * qd d)) →
      ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ J,
        Summable (fun n : ℕ => Real.exp (-(η * V S (m + n : ℕ) x ω))) ∧
        ∑' n : ℕ, Real.exp (-(η * V S (m + n : ℕ) x ω)) ≤ C * (m : ℝ) ^ (-θ) := by
  obtain ⟨ρ, hρ, hJρ⟩ := exists_radius (isBounded_nbhd zero_le_one hJ)
  filter_upwards [field_event S hJ, Br.field_tail_sum S (p := 3 / 4) (by norm_num) (by norm_num) one_pos hρ (near := rnd 1)
    (Eventually.of_forall fun n x hx => mesh_subset one_pos hJρ n (rnd_mem_mesh one_pos n hx)) (1 / (2 * qd d))] with ω h1 h2
  exact h2 h1.2.2.1 fun a _ ha => h1.2.2.2 a ha

end SubcriticalLimit.A11
