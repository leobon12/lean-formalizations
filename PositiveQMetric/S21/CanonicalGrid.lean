import PositiveQMetric.S21.CanonicalEnvelope
import PositiveQMetric.S18.ContactMenus
import PositiveQMetric.S15.Density

/-!
# SV-21.3: the all-points canonical density from per-centre densities

Lemma 13.14's construction (SV-15.15, "finite-grid union bound with explicit
entropy … a chain rate larger by the grid entropy exponent pays for every
finest-grid chain"), for the canonical slack envelope of SV-21.3. The finest
grid at mesh `η²R/8` (an eighth of the smallest radius of `Win(η,R)`) has at most
`69^d η^{-2d} ≤ 69^d 64^{2d} e^{2d log 64 |Win|}` centres in `K_{0,R}`; every
point is within `η²R/16` of one, so the sites within `64^j/2` of the point are within
`9/16·64^j` of the centre (cubical distances; the cell `9/16·64^j` rather than the
blueprint's `64^j` keeps it inside the Euclidean ball of radius `64^j` for `d ≤ 3`, where the
unit-ratio decoupling then follows from Lemma 2.3 — `s21_unitWindowDecoupling_d3`). Hence (`s21_canonical_density_of_sites`) the canonical density
`S21CanonicalSlackDensity` follows from the **per-centre** density
`S21SiteChainDensity`: for one fixed centre, at a prescribed exponential rate, the
density over window levels of failure of the slack envelope at all sites within
`9/16·64^j` — the single-chain drift statement of Lemma 13.14 at coefficient `q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The per-centre slack-envelope density (single-chain drift of Lemma 13.14 at
coefficient `q`), at the exponential rate `1 + 2d log 64` that pays for the grid
entropy (the drift argument reaches any prescribed rate by the choice of `q`). -/
def S21SiteChainDensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ)
    (C α ε outerRatio AH : ℝ) : Prop :=
  ∀ A ρ : ℝ, 0 < A → 0 < ρ → ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
    η < 1 / 64 → ∀ c : Space d, cubicalRadius (c - 0) ≤ 6 * R →
    P {ω | ¬ 16 * {j ∈ HigherDimLQGMetric.scaleWin η R | ¬ ∀ z : Space d,
        cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
        S21SiteSlackEnvelope (E ω) (cappedConstraint (0 : Space d) R) (fun r z => s r z ω)
          C α ε outerRatio AH (A * S R ω) (ρ * R) z ((64 : ℝ) ^ j)}.ncard ≤
        (HigherDimLQGMetric.scaleWin η R).ncard}
      ≤ ENNReal.ofReal (Cc * Real.exp (-(1 + 2 * d * Real.log 64) *
          (HigherDimLQGMetric.scaleWin η R).ncard))

/-- Grid points of the finest grid of `K_{0,R}` are within `6R` of the origin. -/
theorem s21_gridPoint_bound {d : ℕ} {R η : ℝ} (hR : 0 < R) (hη : 0 < η) (hη1 : η < 1)
    {k : Fin d → ℤ} (hk : k ∈ gridIndex d (⌈4 * R / (R / 8 * η ^ (2 : ℝ))⌉₊ + 1)) :
    cubicalRadius (gridPoint (R / 8 * η ^ (2 : ℝ)) k - 0) ≤ 6 * R := by
  set u := R / 8 * η ^ (2 : ℝ) with hu
  have hu0 : 0 < u := mul_pos (by positivity) (Real.rpow_pos_of_pos hη _)
  have huR : u ≤ R := by
    have : η ^ (2 : ℝ) ≤ 1 := Real.rpow_le_one hη.le hη1.le (by norm_num)
    have h0 : 0 ≤ η ^ (2 : ℝ) := (Real.rpow_pos_of_pos hη _).le
    rw [hu]; nlinarith
  rw [sub_zero]
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  rw [gridIndex, Fintype.mem_piFinset] at hk
  have hki := Finset.mem_Icc.mp (hk i)
  simp only [gridPoint, Real.norm_eq_abs]
  change |(k i : ℝ) * u| ≤ 6 * R
  rw [abs_mul, abs_of_pos hu0]
  have hN : (((⌈4 * R / u⌉₊ + 1 : ℕ) : ℤ) : ℝ) ≤ 4 * R / u + 2 := by
    push_cast
    have := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ 4 * R) hu0.le)
    linarith
  have habs : |(k i : ℝ)| ≤ (((⌈4 * R / u⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by
    rw [abs_le]; constructor
    · exact_mod_cast hki.1
    · exact_mod_cast hki.2
  calc |(k i : ℝ)| * u ≤ (4 * R / u + 2) * u := mul_le_mul_of_nonneg_right (habs.trans hN) hu0.le
    _ = 4 * R + 2 * u := by field_simp
    _ ≤ 6 * R := by linarith

/-- **The all-points canonical density from per-centre densities** (finite-grid
union bound with entropy `2d log 64`). -/
theorem s21_canonical_density_of_sites {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ)
    {C α ε outerRatio AH : ℝ}
    (hsite : S21SiteChainDensity P E s S C α ε outerRatio AH) :
    S21CanonicalSlackDensity P E s S C α ε outerRatio AH := by
  intro A ρ hA hρ
  set ent : ℝ := 2 * d * Real.log 64 with hent
  have hent0 : 0 ≤ ent := by
    have : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
    positivity
  obtain ⟨Cc, hCc, hC⟩ := hsite A ρ hA hρ
  set Cg : ℝ := 69 ^ d * 64 ^ (2 * d) with hCg
  refine ⟨Cg * Cc * 1, 1, one_pos, fun R hR η hη0 hη1 => ?_⟩
  set W := HigherDimLQGMetric.scaleWin η R with hW
  set n := W.ncard with hn
  set u : ℝ := R / 8 * η ^ (2 : ℝ) with hu
  have hu0 : 0 < u := mul_pos (by positivity) (Real.rpow_pos_of_pos hη0 _)
  have hη1' : η < 1 := hη1.trans (by norm_num)
  set F := gridIndex d (⌈4 * R / (R / 8 * η ^ (2 : ℝ))⌉₊ + 1) with hF
  -- point events from centre events
  set GEv : Ω → (Fin d → ℤ) → ℤ → Prop := fun ω k j => ∀ z : Space d,
    cubicalRadius (z - gridPoint u k) < 9 / 16 * (64 : ℝ) ^ j →
    S21SiteSlackEnvelope (E ω) (cappedConstraint (0 : Space d) R) (fun r z => s r z ω)
      C α ε outerRatio AH (A * S R ω) (ρ * R) z ((64 : ℝ) ^ j) with hGEv
  have hsub : {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
      16 * {j ∈ W | ¬ S21PointSlackEnvelope (E ω) (cappedConstraint (0 : Space d) R)
        (fun r z => s r z ω) C α ε outerRatio AH (A * S R ω) (ρ * R) x ((64 : ℝ) ^ j)}.ncard ≤
          n} ⊆ {ω | ∃ k ∈ F, ω ∈ {ω | ¬ 16 * {j ∈ W | ¬ GEv ω k j}.ncard ≤ n}} := by
    intro ω hω
    simp only [mem_setOf_eq, not_forall] at hω
    obtain ⟨x, hxK, hx⟩ := hω
    have hxB : cubicalRadius x ≤ 4 * R := by simpa using hxK.2
    obtain ⟨k, hkF, hk⟩ := exists_gridPoint_near (B := 4 * R) hu0 hxB
    refine ⟨k, hkF, fun hok => hx ?_⟩
    have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
    have hsubj : {j ∈ W | ¬ S21PointSlackEnvelope (E ω) (cappedConstraint (0 : Space d) R)
        (fun r z => s r z ω) C α ε outerRatio AH (A * S R ω) (ρ * R) x ((64 : ℝ) ^ j)} ⊆
        {j ∈ W | ¬ GEv ω k j} := by
      rintro j ⟨hjW, hj⟩
      refine ⟨hjW, fun hG => hj fun z hz => hG z ?_⟩
      have hju : 8 * u ≤ (64 : ℝ) ^ j := by
        have := hjW.1
        rw [hu, Real.rpow_two]
        have h' : η ^ 2 * R ≤ (64 : ℝ) ^ j := by simpa [sq] using this
        nlinarith
      have h1 := cubicalRadius_sub_le z x (gridPoint u k)
      have h2 := cubicalRadius_sub_comm z x
      have h3 : cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 := hz
      linarith
    exact (Set.ncard_le_ncard hsubj (hWfin.subset fun j hj => hj.1)).trans' le_rfl |>
      fun h => le_trans (Nat.mul_le_mul_left 16 h) hok
  refine (measure_mono hsub).trans ?_
  have hcard : (F.card : ℝ) ≤ Cg * 1 * Real.exp (ent * n) := by
    have h1 := gridIndex_card_le (d := d) (B := 4 * R) (c := R / 8) (a := 2) (δ := η) (by positivity)
      (by positivity) (by norm_num) hη0 hη1'
    have h2 : (2 * (4 * R) / (R / 8) + 5) = 69 := by field_simp; ring
    rw [h2] at h1
    have hlog : Real.log η⁻¹ ≤ (n + 1) * Real.log 64 := by
      have h := HigherDimLQGMetric.s4c_scaleWin_count hη0 hη1 hR
      rw [Real.logb] at h
      have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
      have : Real.log η⁻¹ / Real.log 64 ≤ n + 1 := by linarith
      rwa [div_le_iff₀ hl64] at this
    have h3 : η ^ (-(2 * (d : ℝ))) ≤ 64 ^ (2 * d) * Real.exp (ent * n) := by
      rw [Real.rpow_def_of_pos hη0]
      have : Real.log η * -(2 * (d : ℝ)) = 2 * d * Real.log η⁻¹ := by
        rw [Real.log_inv]; ring
      rw [this]
      have h64 : (64 : ℝ) ^ (2 * d) = Real.exp (2 * d * Real.log 64) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 64), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
        push_cast; ring_nf
      rw [h64, ← Real.exp_add, hent]
      apply Real.exp_le_exp.mpr
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    calc (F.card : ℝ) ≤ 69 ^ d * η ^ (-(2 * (d : ℝ))) := by
          rw [hF]; simpa [hu] using h1
      _ ≤ 69 ^ d * (64 ^ (2 * d) * Real.exp (ent * n)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Cg * 1 * Real.exp (ent * n) := by rw [hCg]; ring
  have hchain : ∀ k ∈ F, P {ω | ¬ 16 * {j ∈ W | ¬ GEv ω k j}.ncard ≤ n} ≤
      ENNReal.ofReal (Cc * Real.exp (-(1 + ent) * n)) := fun k hk => hC R hR η hη0 hη1 _
        (s21_gridPoint_bound hR hη0 hη1' hk)
  have h := S15.finite_grid_density_failure (μ := P) F
    (fun k => {ω | ¬ 16 * {j ∈ W | ¬ GEv ω k j}.ncard ≤ n}) hCc (by positivity) n hchain hcard
  refine h.trans (le_of_eq ?_)
  congr 1

end PositiveQMetric

#print axioms PositiveQMetric.s21_gridPoint_bound
#print axioms PositiveQMetric.s21_canonical_density_of_sites
