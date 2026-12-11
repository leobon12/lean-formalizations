import PositiveQMetric.S20.B2_Inputs

/-!
# SV-20.9: the full-probability event (grid union bounds and Borel–Cantelli)

Paper p. 90–91, text lines 4800–4806; blueprint SV-20.9, first two paragraphs.

"At stage `n` take all common grid centers of mesh `2^{-2n}/16`, and radii `2^{-m}`,
`n ≤ m ≤ 2n`. Choose the marginal success probability in SV-20.8 high enough that the annular
block inequality makes failure of a positive density of successful radii at any one center at
most `exp(-A n)`, with `A > 2d log 2` plus a reserve. There are `O(2^{2dn})` centers, so the
grid union bound is summable. For each positive rational `η`, negative moments give
`ℙ[X_r(w) < r^η s_r(w)] ≤ C_p r^{ηp}`. Choose `p` with `ηp > 2d` plus a reserve. The union bound
over `O(n 2^{2dn})` center/radius pairs is summable. Borel–Cantelli, then countably many compact
cubes and `η`, gives the joint event."

Named inputs (in `B2_Inputs`-style, here as definitions with their producing steps):
* `S20AnnularBlockInput` — SV-20.8 (marginal success probability of the local marked-detour
  event, after scaling) combined with the annular block inequality of Lemma 2.3 / 12.1: at each
  center, the probability that no candidate radius `2^{-m}`, `n ≤ m ≤ 2n`, is successful is at
  most `C₀ q₀^n` with `4^d q₀ < 1` (i.e. `exp(-A n)` with `A > 2d log 2`). Only one successful
  radius per center is used later, which is weaker than the paper's positive density.
* `S20InverseCrossingMomentInput` — all inverse crossing moments (§13, consequence of Lemma 13.2;
  SV-13.12–.16) through Markov's inequality.
* `S20GeodesicOccupationInput` — Lemma 13.13 (SV-15.13) for all canonical geodesics.

`s20_09_ae_smallReplacements`: almost surely, `S20SmallReplacements` (the conclusion of SV-20.9).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

variable {d : ℕ}

/-- The finite grid in the cube `[-R, R]^d` at stage `n`. -/
def s20GridFin (n R : ℕ) : Finset (Space d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(⌈(R : ℝ) / s20mesh n⌉₊ : ℤ))
    (⌈(R : ℝ) / s20mesh n⌉₊ : ℤ)).image
    (fun k => (WithLp.toLp 2 (fun i => s20mesh n * (k i : ℝ)) : Space d))

theorem s20mesh_pos (n : ℕ) : 0 < s20mesh n := by rw [s20mesh]; positivity

theorem mem_s20GridFin {n R : ℕ} {w : Space d} (hw : w ∈ s20Grid (d := d) n)
    (hR : ∀ i, |w i| ≤ R) : w ∈ s20GridFin n R := by
  choose k hk using hw
  have hh := s20mesh_pos n
  refine Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
  · have h1 : |(k i : ℝ)| ≤ (R : ℝ) / s20mesh n := by
      rw [le_div_iff₀ hh]
      have := hR i
      rw [hk i, abs_mul, abs_of_pos hh] at this
      linarith
    have h2 : (R : ℝ) / s20mesh n ≤ (⌈(R : ℝ) / s20mesh n⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : |(k i : ℝ)| ≤ ((⌈(R : ℝ) / s20mesh n⌉₊ : ℤ) : ℝ) := by
      push_cast
      linarith
    have h4 : |k i| ≤ (⌈(R : ℝ) / s20mesh n⌉₊ : ℤ) := by exact_mod_cast h3
    rw [Finset.mem_Icc]
    exact abs_le.mp h4
  · ext i
    simp [hk i]

theorem card_s20GridFin_le (n R : ℕ) :
    ((s20GridFin (d := d) n R).card : ℝ) ≤ ((32 * R + 3 : ℝ)) ^ d * ((4 : ℝ) ^ d) ^ n := by
  set M := ⌈(R : ℝ) / s20mesh n⌉₊ with hM
  have hcard : (s20GridFin (d := d) n R).card ≤ (2 * M + 1) ^ d := by
    refine (Finset.card_image_le).trans ?_
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply le_of_eq
    congr 1
    omega
  have hM' : (M : ℝ) ≤ 16 * R * 4 ^ n + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ R / s20mesh n by
      exact div_nonneg (Nat.cast_nonneg _) (s20mesh_pos n).le)
    have h4 : (1 / 2 : ℝ) ^ (2 * n) * 4 ^ n = 1 := by rw [pow_mul, ← mul_pow]; norm_num
    have e : (R : ℝ) / s20mesh n = 16 * R * 4 ^ n := by
      rw [div_eq_iff (s20mesh_pos n).ne', s20mesh,
        show (16 : ℝ) * R * 4 ^ n * ((1 / 2) ^ (2 * n) / 16) = R * ((1 / 2) ^ (2 * n) * 4 ^ n) by
          ring, h4, mul_one]
    rw [hM]
    linarith
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  calc ((s20GridFin (d := d) n R).card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hcard
    _ ≤ ((32 * R + 3) * 4 ^ n) ^ d := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        nlinarith
    _ = (32 * R + 3 : ℝ) ^ d * ((4 : ℝ) ^ d) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul,
        mul_comm n d]

/-- Borel–Cantelli with a geometric bound. -/
theorem s20_ae_eventually_of_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℕ → Set Ω} {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hs : ∀ n, P (s n) ≤ ENNReal.ofReal (C * ρ ^ n)) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  apply ae_eventually_notMem
  have hsum : Summable fun n : ℕ => C * ρ ^ n := (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
  exact ENNReal.ofReal_ne_top

/-- (H1) holds almost surely. -/
theorem s20_ae_gridDetours {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E D : Ω → ExtMetric (Space d)} {c₀ K : ℝ} {sc : Ω → ℝ → Space d → ℝ}
    (hblock : S20AnnularBlockInput P E D c₀ K sc) :
    ∀ᵐ ω ∂P, S20GridDetours (E ω) (D ω) c₀ K (sc ω) := by
  obtain ⟨C₀, q₀, hC₀, hq₀, hq₁, hbd⟩ := hblock
  simp only [S20GridDetours]
  rw [ae_all_iff]
  intro R
  set A : ℕ → Space d → Set Ω := fun n w => {ω | ∀ m, n ≤ m → m ≤ 2 * n →
    ¬ S20LocalDetours (E ω) (D ω) c₀ K (sc ω (s20rad m) w) w (s20rad m)}
  set s : ℕ → Set Ω := fun n => ⋃ w ∈ s20GridFin (d := d) n R, A n w
  have hs : ∀ n, P (s n) ≤ ENNReal.ofReal (((32 * R + 3 : ℝ)) ^ d * C₀ * ((4 : ℝ) ^ d * q₀) ^ n) := by
    intro n
    calc P (s n) ≤ ∑ w ∈ s20GridFin (d := d) n R, P (A n w) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _w ∈ s20GridFin (d := d) n R, ENNReal.ofReal (C₀ * q₀ ^ n) :=
          Finset.sum_le_sum fun w _ => hbd n w
      _ = ENNReal.ofReal ((s20GridFin (d := d) n R).card * (C₀ * q₀ ^ n)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((32 * R + 3 : ℝ)) ^ d * C₀ * ((4 : ℝ) ^ d * q₀) ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          have := card_s20GridFin_le (d := d) n R
          have h0 : 0 ≤ C₀ * q₀ ^ n := by positivity
          calc ((s20GridFin (d := d) n R).card : ℝ) * (C₀ * q₀ ^ n)
              ≤ ((32 * R + 3 : ℝ) ^ d * ((4 : ℝ) ^ d) ^ n) * (C₀ * q₀ ^ n) :=
                mul_le_mul_of_nonneg_right this h0
            _ = ((32 * R + 3 : ℝ)) ^ d * C₀ * ((4 : ℝ) ^ d * q₀) ^ n := by rw [mul_pow]; ring
  filter_upwards [s20_ae_eventually_of_geometric (by positivity) (by positivity) hq₁ hs] with ω hω
  filter_upwards [hω] with n hn
  intro w hw hR
  by_contra hcon
  push Not at hcon
  exact hn (mem_iUnion₂.mpr ⟨w, mem_s20GridFin hw hR, fun m h1 h2 => hcon m h1 h2⟩)

/-- (H2) holds almost surely. -/
theorem s20_ae_gridCrossings {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ExtMetric (Space d)} {sc : Ω → ℝ → Space d → ℝ}
    (hmom : S20InverseCrossingMomentInput P E sc) :
    ∀ᵐ ω ∂P, S20GridCrossings (E ω) (sc ω) := by
  simp only [S20GridCrossings]
  rw [ae_all_iff]
  intro η
  by_cases hη : 0 < η
  swap
  · exact Eventually.of_forall fun ω h => absurd h hη
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  set τ : ℝ := (1 / 2 : ℝ) ^ (η : ℝ) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  have hτ1 : τ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hηR
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * 4 ^ d + 1) by positivity) hτ1
  obtain ⟨Cp, hCp, hbd⟩ := hmom p
  have hρ : 2 * (4 : ℝ) ^ d * τ ^ p < 1 := by
    have h1 : 2 * (4 : ℝ) ^ d * τ ^ p < 2 * 4 ^ d * (1 / (2 * 4 ^ d + 1)) :=
      mul_lt_mul_of_pos_left hp (by positivity)
    have h2 : 2 * (4 : ℝ) ^ d * (1 / (2 * 4 ^ d + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  have hradη : ∀ m, s20rad m ^ (η : ℝ) = τ ^ m := by
    intro m
    rw [s20rad, hτ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have key : ∀ R : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ w ∈ s20Grid (d := d) n, (∀ i, |w i| ≤ R) →
      ∀ m, n ≤ m → m ≤ 2 * n →
        S20ShellCrossing (E ω) (s20rad m ^ (η : ℝ) * sc ω (s20rad m) w) w (s20rad m) := by
    intro R
    set A : ℕ → Space d → ℕ → Set Ω := fun n w m =>
      {ω | ¬ S20ShellCrossing (E ω) (s20rad m ^ (η : ℝ) * sc ω (s20rad m) w) w (s20rad m)}
    set s : ℕ → Set Ω := fun n => ⋃ w ∈ s20GridFin (d := d) n R, ⋃ m ∈ Finset.Icc n (2 * n), A n w m
    have hs : ∀ n, P (s n) ≤ ENNReal.ofReal (((32 * R + 3 : ℝ)) ^ d * Cp *
        (2 * (4 : ℝ) ^ d * τ ^ p) ^ n) := by
      intro n
      have hm : ∀ w, ∀ m ∈ Finset.Icc n (2 * n), P (A n w m) ≤ ENNReal.ofReal (Cp * (τ ^ p) ^ n) := by
        intro w m hm
        refine (hbd w m η hηR).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hradη]
        have hτp1 : τ ^ p ≤ 1 := pow_le_one₀ hτ0.le hτ1.le
        have hle : (τ ^ p) ^ m ≤ (τ ^ p) ^ n :=
          pow_le_pow_of_le_one (by positivity) hτp1 (Finset.mem_Icc.mp hm).1
        calc Cp * (τ ^ m) ^ p = Cp * (τ ^ p) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm m p]
          _ ≤ Cp * (τ ^ p) ^ n := mul_le_mul_of_nonneg_left hle hCp
      have hcardm : ((Finset.Icc n (2 * n)).card : ℝ) ≤ 2 ^ n := by
        rw [Nat.card_Icc]
        have := Nat.lt_two_pow_self (n := n)
        have : 2 * n + 1 - n ≤ 2 ^ n := by omega
        exact_mod_cast this
      calc P (s n) ≤ ∑ w ∈ s20GridFin (d := d) n R, P (⋃ m ∈ Finset.Icc n (2 * n), A n w m) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ w ∈ s20GridFin (d := d) n R, ∑ m ∈ Finset.Icc n (2 * n), P (A n w m) :=
            Finset.sum_le_sum fun w _ => measure_biUnion_finset_le _ _
        _ ≤ ∑ _w ∈ s20GridFin (d := d) n R, ∑ _m ∈ Finset.Icc n (2 * n),
              ENNReal.ofReal (Cp * (τ ^ p) ^ n) :=
            Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun m hm' => hm w m hm'
        _ = ENNReal.ofReal ((s20GridFin (d := d) n R).card *
              ((Finset.Icc n (2 * n)).card * (Cp * (τ ^ p) ^ n))) := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (((32 * R + 3 : ℝ)) ^ d * Cp * (2 * (4 : ℝ) ^ d * τ ^ p) ^ n) := by
            apply ENNReal.ofReal_le_ofReal
            have h1 := card_s20GridFin_le (d := d) n R
            have h0 : 0 ≤ Cp * (τ ^ p) ^ n := by positivity
            calc ((s20GridFin (d := d) n R).card : ℝ) *
                  ((Finset.Icc n (2 * n)).card * (Cp * (τ ^ p) ^ n))
                ≤ ((32 * R + 3 : ℝ) ^ d * ((4 : ℝ) ^ d) ^ n) * (2 ^ n * (Cp * (τ ^ p) ^ n)) :=
                  mul_le_mul h1 (mul_le_mul_of_nonneg_right hcardm h0) (by positivity)
                    (by positivity)
              _ = ((32 * R + 3 : ℝ)) ^ d * Cp * (2 * (4 : ℝ) ^ d * τ ^ p) ^ n := by
                  rw [mul_pow, mul_pow]; ring
    filter_upwards [s20_ae_eventually_of_geometric (by positivity) (by positivity) hρ hs] with ω hω
    filter_upwards [hω] with n hn
    intro w hw hR m h1 h2
    by_contra hcon
    exact hn (mem_iUnion₂.mpr ⟨w, mem_s20GridFin hw hR,
      mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨h1, h2⟩, hcon⟩⟩)
  filter_upwards [ae_all_iff.mpr key] with ω hω _ using hω

/-- **SV-20.9.** On one full-probability event, every interior point of every finite canonical
geodesic has arbitrarily small protected replacements. -/
theorem s20_09_ae_smallReplacements {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E D : Ω → ExtMetric (Space d)} {c₀ K : ℝ} (hK : 0 ≤ K) {sc : Ω → ℝ → Space d → ℝ}
    (hblock : S20AnnularBlockInput P E D c₀ K sc) (hmom : S20InverseCrossingMomentInput P E sc)
    (hocc : S20GeodesicOccupationInput P E) :
    ∀ᵐ ω ∂P, S20SmallReplacements (E ω) (D ω) c₀ := by
  filter_upwards [s20_ae_gridDetours hblock, s20_ae_gridCrossings hmom, hocc] with ω h1 h2 h3
  exact s20_09_smallReplacements_of_grid hK h1 h2 h3

#print axioms s20_09_ae_smallReplacements

end PositiveQMetric
