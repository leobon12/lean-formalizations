import MinkowskiContent.Scale.FieldMoments

/-!
# Shrinking internal domains (blueprint B §2.4, D2; packet MB-1)

Source: [MC] §6 (the paragraph "when δ > 0" on shrinking descendants), blueprint `blueprint/B.md` §2.4, Proposition 2.4.
Stated for an arbitrary a.e.-measurable random length metric `G` with a full-cube moment (`FullCubeMoment G P p κ`,
`p > 0`, `κ > d`; for `G = D_X`, `κ = χ(p)`: packet MA-4), and then for `D_{X+g}`.

* **(i)** `ae_tendsto_iSup_cubeDiam`: for every cube `C` of side `≤ 1` and every `m ≥ 2`, a.s.
  `max_{C′ ∈ 𝒟_n(C)} diam(C′; G^{3C′}) → 0` as `n → ∞` (the moments `Σ_n Σ_{C′} E diam^p ≤ Σ_n m^{dn} C (s m^{-n})^κ` are
  summable, so a.s. the series converges and its terms tend to `0`; no Borel–Cantelli needed).
* **(ii)** `ae_shrink`: a.s., for every bounded `K` and `η > 0` there is `r₀ > 0` with `diam(C′; G^{3C′}) ≤ η` for every cube
  `C′ ⊆ K` of side `≤ r₀`; `ae_tendsto_shrinkSup`: `σ_K(r) = sup{diam(C′; G^{3C′}) : C′ ⊆ K, side ≤ r} → 0` as `r ↓ 0`.
  Deterministic reduction (`cubeDiam_le_of_grid`): a cube `C′` of side `s ∈ [2·2^{-n}, 4·2^{-n}]` is crossed by a chain of
  `5` dyadic cubes `G_j` of side `2^{-n}` (indices moving by at most one step per coordinate), with `3G_j ⊆ 3C′`, so
  `diam(C′; G^{3C′}) ≤ 5 max_j diam(G_j; G^{3G_j})` (`internal_le_sum_diamIn_chain`, `internal_anti`); each `G_j` is a
  generation-`n` subcube of a unit cube `z + [0,1]^d`, `z ∈ ℤ^d` (countably many roots, (i) with `m = 2`).
  **[CHANGED: blueprint's chain of length `5d` replaced by a diagonal chain of length `5`; `K` only bounded.]**
* **(iii)** `ae_shrink_addFun`: a.s., simultaneously for all `g ∈ C(ℝ^d)`, the same for `D_{X+g}`
  (`diam(C′; D_{X+g}^{3C′}) ≤ e^{b} diam(C′; D_X^{3C′})` with `b = sup ξ g` on a box around `K`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Scale

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun weylScale diamIn)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

/-! ## (i) Shrinking descendants of one cube -/

section Descendants

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ContMetric d}

/-- **Proposition 2.4 (i)**: for a cube of side `s ≤ 1` and `m ≥ 2`, a.s. the largest internal diameter of the
generation-`n` subcubes (each in its own triple) tends to `0`. -/
theorem ae_tendsto_iSup_cubeDiam (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p κ : ℝ}
    (hp : 0 < p) (hκ : (d : ℝ) < κ) (hfull : FullCubeMoment G P p κ) {m : ℕ} (hm : 2 ≤ m) (a : Fin d → ℝ)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ⨆ k ∈ gen d m n, cubeDiam (G ω) (subCorner a s m n k) (s / (m : ℝ) ^ n))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := hfull
  have hmR : (1 : ℝ) < m := by exact_mod_cast hm
  have hsub : ∀ n : ℕ, 0 < s / (m : ℝ) ^ n ∧ s / (m : ℝ) ^ n ≤ 1 := fun n =>
    ⟨div_pos hs (pow_pos (by linarith) n), (div_le_self hs.le (one_le_pow₀ hmR.le)).trans hs1⟩
  set T : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑ k ∈ gen d m n, cubeDiam (G ω) (subCorner a s m n k) (s / (m : ℝ) ^ n) ^ p
    with hT
  have hTm : ∀ n, AEMeasurable (T n) P := fun n =>
    Finset.aemeasurable_fun_sum _ fun k _ => (aemeasurable_cubeDiam hGm hGL _ (hsub n).1).pow_const p
  -- the expected series is finite
  have hfin : ∫⁻ ω, ∑' n, T n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hTm]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C *
      ENNReal.ofReal ((1 - (m : ℝ) ^ (d : ℝ) / (m : ℝ) ^ κ)⁻¹ * s ^ κ))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    calc ∑' n, ∫⁻ ω, T n ω ∂P
        ≤ ∑' n : ℕ, ((m : ℝ≥0∞) ^ n) ^ d * (ENNReal.ofReal C * ENNReal.ofReal ((s / (m : ℝ) ^ n) ^ κ)) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [hT, lintegral_finsetSum' _ fun k _ => (aemeasurable_cubeDiam hGm hGL _ (hsub n).1).pow_const p]
          calc ∑ k ∈ gen d m n, ∫⁻ ω, cubeDiam (G ω) (subCorner a s m n k) (s / (m : ℝ) ^ n) ^ p ∂P
              ≤ ∑ _k ∈ gen d m n, ENNReal.ofReal (C * (s / (m : ℝ) ^ n) ^ κ) :=
                Finset.sum_le_sum fun k _ => h _ _ (hsub n).1 (hsub n).2
            _ = _ := by
                rw [Finset.sum_const, card_gen, nsmul_eq_mul, ENNReal.ofReal_mul hC]
                push_cast
                ring
      _ = ENNReal.ofReal C * ∑' n : ℕ, ((m : ℝ≥0∞) ^ n) ^ d * ENNReal.ofReal ((s / (m : ℝ) ^ n) ^ κ) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n => ?_
          ring
      _ ≤ _ := by gcongr; exact tsum_gen_le_base hm hκ hs.le
  have hae := ae_lt_top' (AEMeasurable.tsum hTm) hfin
  filter_upwards [hae] with ω hω
  have hT0 : Tendsto (fun n => T n ω) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hT0' : Tendsto (fun n => T n ω ^ p⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hp)] at this
    exact this.comp hT0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT0' (fun n => zero_le) fun n => ?_
  refine iSup₂_le fun k hk => ?_
  have h1 : cubeDiam (G ω) (subCorner a s m n k) (s / (m : ℝ) ^ n) ^ p ≤ T n ω :=
    Finset.single_le_sum (f := fun k => cubeDiam (G ω) (subCorner a s m n k) (s / (m : ℝ) ^ n) ^ p)
      (fun _ _ => zero_le) hk
  calc cubeDiam (G ω) (subCorner a s m n k) (s / (m : ℝ) ^ n)
      = (cubeDiam (G ω) (subCorner a s m n k) (s / (m : ℝ) ^ n) ^ p) ^ p⁻¹ :=
        (ENNReal.rpow_rpow_inv hp.ne' _).symm
    _ ≤ T n ω ^ p⁻¹ := ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hp.le)

end Descendants

/-! ## Chains of sets and the dyadic grid -/

/-- A chain of sets `G 0, …, G L` with consecutive members intersecting: `D^U(x, y) ≤ Σ_j diam(G_j; D^U)`. -/
theorem internal_le_sum_diamIn_chain (D : ContMetric d) (U : Set (Rd d)) (G : ℕ → Set (Rd d)) :
    ∀ (L : ℕ) {x y : Rd d}, x ∈ G 0 → y ∈ G L → (∀ j < L, (G j ∩ G (j + 1)).Nonempty) →
      D.internal U x y ≤ ∑ j ∈ Finset.range (L + 1), diamIn D U (G j)
  | 0, x, y, hx, hy, _ => by simpa using internal_le_diamIn D U hx hy
  | L + 1, x, y, hx, hy, hG => by
    obtain ⟨w, hw1, hw2⟩ := hG L (Nat.lt_succ_self L)
    have ih := internal_le_sum_diamIn_chain D U G L hx hw1 (fun j hj => hG j (Nat.lt_succ_of_lt hj))
    calc D.internal U x y ≤ D.internal U x w + D.internal U w y := D.internal_triangle U x w y
      _ ≤ ∑ j ∈ Finset.range (L + 1), diamIn D U (G j) + diamIn D U (G (L + 1)) :=
          add_le_add ih (internal_le_diamIn D U hw2 hy)
      _ = _ := (Finset.sum_range_succ _ _).symm

/-- The corner `k / 2^n` of the dyadic cube of generation `n` with integer index `k`. -/
def gridCorner (n : ℕ) (k : Fin d → ℤ) : Fin d → ℝ := fun i => (k i : ℝ) / 2 ^ n

/-- Every dyadic cube of generation `n` is a generation-`n` dyadic subcube of the unit cube `z + [0,1]^d`,
`z = ⌊k / 2^n⌋`. -/
theorem gridCorner_eq_subCorner (n : ℕ) (k : Fin d → ℤ) :
    gridCorner n k = subCorner (fun i => ((k i / 2 ^ n : ℤ) : ℝ)) 1 2 n (fun i => (k i % 2 ^ n).toNat) := by
  funext i
  have h2 : (0 : ℤ) < 2 ^ n := pow_pos two_pos n
  have hmod : 0 ≤ k i % 2 ^ n := Int.emod_nonneg _ h2.ne'
  have hk : (k i : ℝ) = (2 : ℝ) ^ n * ((k i / 2 ^ n : ℤ) : ℝ) + ((k i % 2 ^ n : ℤ) : ℝ) := by
    have := Int.mul_ediv_add_emod (k i) (2 ^ n)
    exact_mod_cast this.symm
  have hcast : (((k i % 2 ^ n).toNat : ℕ) : ℝ) = ((k i % 2 ^ n : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod]
  simp only [gridCorner, subCorner, Nat.cast_ofNat, hcast]
  rw [hk]
  field_simp

theorem toNat_emod_mem_gen (n : ℕ) (k : Fin d → ℤ) : (fun i => (k i % 2 ^ n).toNat) ∈ gen d 2 n := by
  rw [mem_gen]
  intro i
  have h2 : (0 : ℤ) < 2 ^ n := pow_pos two_pos n
  have h1 := Int.emod_lt_of_pos (k i) h2
  have h0 := Int.emod_nonneg (k i) h2.ne'
  have h3 : ((k i % 2 ^ n).toNat : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg h0]; push_cast; exact h1
  exact_mod_cast h3

/-- The clamped diagonal steps `c_j = max(−j, min(Δ, j))`. -/
theorem clamp_facts (Δ : ℤ) (j : ℕ) :
    max (-(j : ℤ)) (min Δ j) - max (-((j + 1 : ℕ) : ℤ)) (min Δ ((j + 1 : ℕ) : ℤ)) ≤ 1 ∧
      max (-((j + 1 : ℕ) : ℤ)) (min Δ ((j + 1 : ℕ) : ℤ)) - max (-(j : ℤ)) (min Δ j) ≤ 1 ∧
      min 0 Δ ≤ max (-(j : ℤ)) (min Δ j) ∧ max (-(j : ℤ)) (min Δ j) ≤ max 0 Δ := by
  push_cast
  omega

/-- **Deterministic grid reduction (Proposition 2.4 (ii))**: if `2·2^{-n} ≤ s ≤ 4·2^{-n}` and every dyadic cube `G` of
generation `n` with corner in `[a − 2^{-n}, a + s]` has `diam(G; D^{3G}) ≤ B`, then `diam(C′; D^{3C′}) ≤ 5B` for
`C′ = cube a s`. -/
theorem cubeDiam_le_of_grid (D : ContMetric d) {n : ℕ} {a : Fin d → ℝ} {s : ℝ} (hs1 : 2 / (2 : ℝ) ^ n ≤ s)
    (hs2 : s ≤ 4 / (2 : ℝ) ^ n) {B : ℝ≥0∞}
    (hB : ∀ k : Fin d → ℤ, (∀ i, a i - 1 / (2 : ℝ) ^ n ≤ gridCorner n k i ∧ gridCorner n k i ≤ a i + s) →
      cubeDiam D (gridCorner n k) (1 / (2 : ℝ) ^ n) ≤ B) :
    cubeDiam D a s ≤ 5 * B := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
  set e : ℝ := 1 / (2 : ℝ) ^ n with he
  have he0 : 0 < e := by rw [he]; positivity
  have hs1' : 2 * e ≤ s := by rw [he]; linarith [show 2 / (2 : ℝ) ^ n = 2 * (1 / 2 ^ n) by ring]
  have hs2' : s ≤ 4 * e := by rw [he]; linarith [show 4 / (2 : ℝ) ^ n = 4 * (1 / 2 ^ n) by ring]
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  -- integer coordinates of `x`, `y` and the diagonal path between them
  set kx : Fin d → ℤ := fun i => ⌊(2 : ℝ) ^ n * x i⌋ with hkx
  set ky : Fin d → ℤ := fun i => ⌊(2 : ℝ) ^ n * y i⌋ with hky
  set path : ℕ → Fin d → ℤ := fun j i => kx i + max (-(j : ℤ)) (min (ky i - kx i) j) with hpath
  set Gs : ℕ → Set (Rd d) := fun j => cube (gridCorner n (path j)) e with hGs
  -- coordinates: `k/2^n ≤ x < (k+1)/2^n`
  have hfl : ∀ (u : ℝ), ((⌊(2 : ℝ) ^ n * u⌋ : ℤ) : ℝ) * e ≤ u ∧ u < (((⌊(2 : ℝ) ^ n * u⌋ : ℤ) : ℝ) + 1) * e := by
    intro u
    have h1 := Int.floor_le ((2 : ℝ) ^ n * u)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * u)
    have hu : u = (2 : ℝ) ^ n * u * e := by rw [he]; field_simp
    constructor
    · calc ((⌊(2 : ℝ) ^ n * u⌋ : ℤ) : ℝ) * e ≤ (2 : ℝ) ^ n * u * e := mul_le_mul_of_nonneg_right h1 he0.le
        _ = u := hu.symm
    · calc u = (2 : ℝ) ^ n * u * e := hu
        _ < _ := mul_lt_mul_of_pos_right h2 he0
  have hcorner : ∀ (k : Fin d → ℤ) i, gridCorner n k i = (k i : ℝ) * e := by
    intro k i; simp only [gridCorner, he]; ring
  -- bounds on the path
  have hdiff : ∀ i, |ky i - kx i| ≤ 4 := by
    intro i
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hy1, hy2⟩ := hy i
    obtain ⟨fx1, fx2⟩ := hfl (x i)
    obtain ⟨fy1, fy2⟩ := hfl (y i)
    have h5 : ((ky i - kx i : ℤ) : ℝ) < 5 ∧ ((kx i - ky i : ℤ) : ℝ) < 5 := by
      push_cast
      constructor
      · have : ((ky i : ℝ) - kx i) * e < 5 * e := by nlinarith
        exact lt_of_mul_lt_mul_right this he0.le
      · have : ((kx i : ℝ) - ky i) * e < 5 * e := by nlinarith
        exact lt_of_mul_lt_mul_right this he0.le
    have h5' : ky i - kx i < 5 ∧ kx i - ky i < 5 := ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
    rw [abs_le]; constructor <;> omega
  have hpath0 : path 0 = kx := by
    funext i; simp only [hpath, Nat.cast_zero, neg_zero]; omega
  have hpath4 : path 4 = ky := by
    funext i; have := hdiff i; rw [abs_le] at this; simp only [hpath]; push_cast; omega
  have hrange : ∀ j i, min (kx i) (ky i) ≤ path j i ∧ path j i ≤ max (kx i) (ky i) := by
    intro j i
    have := (clamp_facts (ky i - kx i) j).2.2
    simp only [hpath]
    omega
  have hstep : ∀ j i, |path (j + 1) i - path j i| ≤ 1 := by
    intro j i
    have := clamp_facts (ky i - kx i) j
    simp only [hpath]
    rw [abs_le]; push_cast at this ⊢; constructor <;> omega
  -- corners of the chain lie in `[a − e, a + s]`
  have hcorner_mem : ∀ j i, a i - e ≤ gridCorner n (path j) i ∧ gridCorner n (path j) i ≤ a i + s := by
    intro j i
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hy1, hy2⟩ := hy i
    obtain ⟨fx1, fx2⟩ := hfl (x i)
    obtain ⟨fy1, fy2⟩ := hfl (y i)
    obtain ⟨hr1, hr2⟩ := hrange j i
    have hr1' : ((min (kx i) (ky i) : ℤ) : ℝ) ≤ (path j i : ℝ) := by exact_mod_cast hr1
    have hr2' : (path j i : ℝ) ≤ ((max (kx i) (ky i) : ℤ) : ℝ) := by exact_mod_cast hr2
    rw [hcorner]
    push_cast at hr1' hr2'
    constructor
    · rcases min_choice (kx i : ℝ) (ky i) with h | h <;> rw [h] at hr1' <;> nlinarith
    · rcases max_choice (kx i : ℝ) (ky i) with h | h <;> rw [h] at hr2' <;> nlinarith
  -- the triples of the chain lie in `3C′`
  have htriple : ∀ j, tripleCube (gridCorner n (path j)) e ⊆ tripleCube a s := by
    intro j z hz i
    obtain ⟨c1, c2⟩ := hcorner_mem j i
    obtain ⟨hz1, hz2⟩ := hz i
    show a i - s < z i ∧ z i < a i - s + 3 * s
    constructor <;> linarith
  -- the chain
  have hx0 : x ∈ Gs 0 := by
    intro i
    rw [hpath0, hcorner]
    obtain ⟨f1, f2⟩ := hfl (x i)
    constructor <;> nlinarith
  have hy4 : y ∈ Gs 4 := by
    intro i
    rw [hpath4, hcorner]
    obtain ⟨f1, f2⟩ := hfl (y i)
    constructor <;> nlinarith
  have hinter : ∀ j < 4, (Gs j ∩ Gs (j + 1)).Nonempty := by
    intro j _
    refine ⟨WithLp.toLp 2 fun i => (max (path j i) (path (j + 1) i) : ℝ) * e, fun i => ?_, fun i => ?_⟩
    all_goals
      have hst := hstep j i
      rw [abs_le] at hst
      have h1 : (path (j + 1) i : ℝ) - path j i ≤ 1 := by exact_mod_cast hst.2
      have h2 : -1 ≤ (path (j + 1) i : ℝ) - path j i := by exact_mod_cast hst.1
      rw [hcorner, WithLp.ofLp_toLp]
      have hm1 : (path j i : ℝ) ≤ max (path j i : ℝ) (path (j + 1) i) := le_max_left _ _
      have hm2 : (path (j + 1) i : ℝ) ≤ max (path j i : ℝ) (path (j + 1) i) := le_max_right _ _
      have hm3 : max (path j i : ℝ) (path (j + 1) i) ≤ path j i + 1 := max_le (by linarith) (by linarith)
      have hm4 : max (path j i : ℝ) (path (j + 1) i) ≤ path (j + 1) i + 1 := max_le (by linarith) (by linarith)
      constructor <;> nlinarith
  calc D.internal (tripleCube a s) x y ≤ ∑ j ∈ Finset.range 5, diamIn D (tripleCube a s) (Gs j) :=
        internal_le_sum_diamIn_chain D _ Gs 4 hx0 hy4 hinter
    _ ≤ ∑ _j ∈ Finset.range 5, B := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (diamIn_anti_domain D (htriple j) _).trans (hB _ (fun i => hcorner_mem j i))
    _ = 5 * B := by simp

/-! ## (ii) Uniform shrinking on bounded sets -/

/-- A continuous function is bounded above on a bounded set. -/
theorem exists_ge_of_isBounded {S : Set (Rd d)} (hS : Bornology.IsBounded S) (f : C(Rd d, ℝ)) :
    ∃ b : ℝ, ∀ x ∈ S, f x ≤ b := by
  obtain ⟨b, hb⟩ := hS.isCompact_closure.bddAbove_image f.continuous.continuousOn
  exact ⟨b, fun x hx => hb (mem_image_of_mem _ (subset_closure hx))⟩

/-- Coordinates of the corner of a cube inside `closedBall 0 R` are bounded by `R`. -/
theorem abs_corner_le {a : Fin d → ℝ} {s R : ℝ} (hs : 0 ≤ s) (hK : cube a s ⊆ closedBall 0 R) (i : Fin d) :
    |a i| ≤ R := by
  have h := hK (cornerPt_mem (a := a) hs)
  rw [mem_closedBall, dist_zero_right] at h
  have h2 := PiLp.norm_apply_le (cornerPt a) i
  rw [Real.norm_eq_abs] at h2
  exact h2.trans h

/-- **Deterministic form of Proposition 2.4 (ii)**: if, for every unit cube `z + [0,1]^d` (`z ∈ ℤ^d`), the largest
`diam(G; D^{3G})` over its dyadic subcubes of generation `n` tends to `0`, then for every bounded `K` and `η > 0` there is
`r₀ > 0` with `diam(C′; D^{3C′}) ≤ η` for all cubes `C′ ⊆ K` of side `≤ r₀`. -/
theorem shrink_of_roots {D : ContMetric d}
    (hroots : ∀ z : Fin d → ℤ, Tendsto (fun n : ℕ => ⨆ k ∈ gen d 2 n,
      cubeDiam D (subCorner (fun i => (z i : ℝ)) 1 2 n k) (1 / ((2 : ℕ) : ℝ) ^ n)) atTop (𝓝 0))
    {K : Set (Rd d)} (hK : Bornology.IsBounded K) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ r₀ → cube a s ⊆ K →
      cubeDiam D a s ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨R₀, hR₀⟩ := hK.subset_closedBall 0
  set R : ℝ := max R₀ 0 with hR
  have hKR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 ≤ R := le_max_right _ _
  set M : ℤ := ⌈R⌉ + 2 with hM
  set Z : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M with hZ
  have hη5 : 0 < η / 5 := by positivity
  have hev : ∀ᶠ n in atTop, ∀ z ∈ Z, (⨆ k ∈ gen d 2 n,
      cubeDiam D (subCorner (fun i => (z i : ℝ)) 1 2 n k) (1 / ((2 : ℕ) : ℝ) ^ n)) < ENNReal.ofReal (η / 5) :=
    (Filter.eventually_all_finset Z).2 fun z _ => (hroots z).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη5))
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  refine ⟨1 / 2 ^ N, by positivity, fun a s hs hsr hsub => ?_⟩
  have h2N : (0 : ℝ) < 2 ^ N := pow_pos two_pos N
  have hs1 : s ≤ 1 := hsr.trans (by rw [div_le_one h2N]; exact one_le_pow₀ one_le_two)
  -- the generation `n`: least with `2 / 2^n ≤ s`
  have hex : ∃ n : ℕ, 2 / (2 : ℝ) ^ n ≤ s := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / s) one_lt_two
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ (pow_pos two_pos n)]
    rw [div_lt_iff₀ hs] at hn
    linarith
  set n := Nat.find hex with hn_def
  have hn : 2 / (2 : ℝ) ^ n ≤ s := Nat.find_spec hex
  have hNn : N < n := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : (2 : ℝ) ^ n ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hle
    have h2 : 2 / (2 : ℝ) ^ N ≤ 2 / (2 : ℝ) ^ n := div_le_div_of_nonneg_left zero_le_two (pow_pos two_pos n) h1
    have h3 : 1 / (2 : ℝ) ^ N < 2 / (2 : ℝ) ^ N := div_lt_div_of_pos_right one_lt_two h2N
    linarith
  have hn1 : 1 ≤ n := by omega
  have hs4 : s ≤ 4 / (2 : ℝ) ^ n := by
    have hmin := Nat.find_min hex (show n - 1 < n by omega)
    rw [not_le] at hmin
    have he : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [he]
    have : 2 / (2 : ℝ) ^ (n - 1) = 4 / (2 * 2 ^ (n - 1)) := by field_simp; ring
    linarith
  have hKsub : cube a s ⊆ closedBall 0 R := hsub.trans hKR
  have hB : ∀ k : Fin d → ℤ, (∀ i, a i - 1 / (2 : ℝ) ^ n ≤ gridCorner n k i ∧ gridCorner n k i ≤ a i + s) →
      cubeDiam D (gridCorner n k) (1 / (2 : ℝ) ^ n) ≤ ENNReal.ofReal (η / 5) := by
    intro k hk
    set z : Fin d → ℤ := fun i => k i / 2 ^ n with hz
    set l : Fin d → ℕ := fun i => (k i % 2 ^ n).toNat with hl
    have hl_mem : l ∈ gen d 2 n := toNat_emod_mem_gen n k
    have hcz : gridCorner n k = subCorner (fun i => (z i : ℝ)) 1 2 n l := gridCorner_eq_subCorner n k
    -- the root `z` is in `Z`
    have hzZ : z ∈ Z := by
      rw [hZ, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hai := abs_corner_le hs.le hKsub i
      have hci := hk i
      have hsub_i : gridCorner n k i = (z i : ℝ) + 1 / ((2 : ℕ) : ℝ) ^ n * (l i : ℝ) := by
        rw [hcz]; rfl
      have hl_lt : (l i : ℝ) < ((2 : ℕ) : ℝ) ^ n := by
        have := mem_gen.1 hl_mem i
        exact_mod_cast this
      have hfrac0 : 0 ≤ 1 / ((2 : ℕ) : ℝ) ^ n * (l i : ℝ) := by positivity
      have hfrac1 : 1 / ((2 : ℕ) : ℝ) ^ n * (l i : ℝ) < 1 := by
        rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_one]; exact hl_lt
      have hpow : 1 / (2 : ℝ) ^ n ≤ 1 := by rw [div_le_one (pow_pos two_pos n)]; exact one_le_pow₀ one_le_two
      have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
      rw [abs_le] at hai
      have hup : (z i : ℝ) < (M : ℝ) := by rw [hM]; push_cast; linarith
      have hlo : ((-M : ℤ) : ℝ) - 1 < (z i : ℝ) := by rw [hM]; push_cast; linarith
      constructor
      · have : -M - 1 < z i := by exact_mod_cast hlo
        omega
      · have : z i < M := by exact_mod_cast hup
        omega
    have hside : (1 : ℝ) / (2 : ℝ) ^ n = 1 / ((2 : ℕ) : ℝ) ^ n := by norm_num
    rw [hcz, hside]
    refine le_trans ?_ (hN n hNn.le z hzZ).le
    exact le_iSup₂_of_le (f := fun k (_ : k ∈ gen d 2 n) =>
      cubeDiam D (subCorner (fun i => (z i : ℝ)) 1 2 n k) (1 / ((2 : ℕ) : ℝ) ^ n)) l hl_mem le_rfl
  calc cubeDiam D a s ≤ 5 * ENNReal.ofReal (η / 5) := cubeDiam_le_of_grid D hn hs4 hB
    _ = ENNReal.ofReal η := by
        rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

section Uniform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ContMetric d}

/-- Proposition 2.4 (i) on one event for all unit cubes `z + [0,1]^d`, `z ∈ ℤ^d` (`m = 2`). -/
theorem ae_forall_root (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p κ : ℝ} (hp : 0 < p)
    (hκ : (d : ℝ) < κ) (hfull : FullCubeMoment G P p κ) :
    ∀ᵐ ω ∂P, ∀ z : Fin d → ℤ, Tendsto (fun n : ℕ => ⨆ k ∈ gen d 2 n,
      cubeDiam (G ω) (subCorner (fun i => (z i : ℝ)) 1 2 n k) (1 / ((2 : ℕ) : ℝ) ^ n)) atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro z
  exact ae_tendsto_iSup_cubeDiam hGm hGL hp hκ hfull le_rfl _ one_pos le_rfl

/-- **Proposition 2.4 (ii)**: a.s., for every bounded `K` and `η > 0` there is `r₀ > 0` such that
`diam(C′; G^{3C′}) ≤ η` for every cube `C′ ⊆ K` of side `≤ r₀`. -/
theorem ae_shrink (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p κ : ℝ} (hp : 0 < p)
    (hκ : (d : ℝ) < κ) (hfull : FullCubeMoment G P p κ) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), Bornology.IsBounded K → ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ r₀ → cube a s ⊆ K → cubeDiam (G ω) a s ≤ ENNReal.ofReal η := by
  filter_upwards [ae_forall_root hGm hGL hp hκ hfull] with ω hω K hK η hη
  exact shrink_of_roots hω hK hη

/-- `σ_K(r) = sup{diam(C′; D^{3C′}) : C′ ⊆ K a cube of side ≤ r}` (blueprint B §2.4 (ii)). -/
def shrinkSup (D : ContMetric d) (K : Set (Rd d)) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (a : Fin d → ℝ) (s : ℝ) (_ : 0 < s ∧ s ≤ r ∧ cube a s ⊆ K), cubeDiam D a s

theorem tendsto_shrinkSup_of {D : ContMetric d} {K : Set (Rd d)}
    (h : ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ r₀ → cube a s ⊆ K →
      cubeDiam D a s ≤ ENNReal.ofReal η) :
    Tendsto (shrinkSup D K) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη0, hηpos, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨r₀, hr₀, hr⟩ := h η (ENNReal.ofReal_pos.1 hηpos)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr'
  refine iSup_le fun a => iSup_le fun s => iSup_le fun hs => ?_
  exact (hr a s hs.1 (hs.2.1.trans hr'.2.le) hs.2.2).trans hηε.le

/-- **Proposition 2.4 (ii), limit form (D2)**: a.s., for every bounded `K`, `σ_K(r) → 0` as `r ↓ 0`. -/
theorem ae_tendsto_shrinkSup (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p κ : ℝ} (hp : 0 < p)
    (hκ : (d : ℝ) < κ) (hfull : FullCubeMoment G P p κ) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), Bornology.IsBounded K → Tendsto (shrinkSup (G ω) K) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_shrink hGm hGL hp hκ hfull] with ω hω K hK
  exact tendsto_shrinkSup_of (hω K hK)

end Uniform

/-! ## (iii) Weyl perturbations -/

/-- Comparison of internal diameters: `D₁^U ≤ c D₂^U` on `A` gives `diam(A; D₁^U) ≤ c diam(A; D₂^U)`. -/
theorem diamIn_le_mul_of_internal_le {D₁ D₂ : ContMetric d} {U A : Set (Rd d)} {c : ℝ≥0∞}
    (h : ∀ x ∈ A, ∀ y ∈ A, D₁.internal U x y ≤ c * D₂.internal U x y) : diamIn D₁ U A ≤ c * diamIn D₂ U A :=
  iSup₂_le fun x hx => iSup₂_le fun y hy => (h x hx y hy).trans (mul_le_mul_right (internal_le_diamIn D₂ U hx hy) c)

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Proposition 2.4 (iii)**: a.s., simultaneously for every `g ∈ C(ℝ^d)`, every bounded `K` and `η > 0`, there is
`r₀ > 0` with `diam(C′; D_{X+g}^{3C′}) ≤ η` for every cube `C′ ⊆ K` of side `≤ r₀`. -/
theorem ae_shrink_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {p : ℝ}
    (hp : 0 < p) (hχ : (d : ℝ) < chi ξ Q p) (hfull : FullCubeMoment (fun ω => D (fieldX P W ω)) P p (chi ξ Q p)) :
    ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (K : Set (Rd d)), Bornology.IsBounded K → ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ r₀ → cube a s ⊆ K →
        cubeDiam (D (addFun (fieldX P W ω) g)) a s ≤ ENNReal.ofReal η := by
  filter_upwards [ae_shrink (aemeasurable_D_fieldX hD hW) (MinkowskiContent.Field.ae_isLength_fieldX hD hW) hp hχ
    hfull, MinkowskiContent.Field.ae_weylScale_fieldX hD hW] with ω hω hweyl g K hK η hη
  obtain ⟨R₀, hR₀⟩ := hK.subset_closedBall 0
  set R : ℝ := max R₀ 0 with hR
  have hKR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  -- `ξ g ≤ b` on the box `[-R-2, R+2]^d`, which contains `3C′` for `C′ ⊆ K` of side `≤ 1`
  obtain ⟨b, hb⟩ := exists_ge_of_isBounded (isCompact_cube (fun _ => -R - 2) (2 * R + 4)).isBounded
    (ContinuousMap.const (Rd d) ξ * g)
  obtain ⟨r₁, hr₁, hr⟩ := hω K hK (η * Real.exp (-b)) (mul_pos hη (Real.exp_pos _))
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, fun a s hs hsr hsub => ?_⟩
  have hs1 : s ≤ 1 := hsr.trans (min_le_right _ _)
  have hbox : tripleCube a s ⊆ cube (fun _ => -R - 2) (2 * R + 4) := by
    intro x hx i
    have hai := abs_corner_le hs.le (hsub.trans hKR) i
    rw [abs_le] at hai
    obtain ⟨h1, h2⟩ := hx i
    show -R - 2 ≤ x i ∧ x i ≤ -R - 2 + (2 * R + 4)
    constructor <;> linarith
  obtain ⟨m₀, hm₀⟩ := exists_le_on_tripleCube (ContinuousMap.const (Rd d) ξ * g) a s
  have hcmp : ∀ x ∈ cube a s, ∀ y ∈ cube a s, (D (addFun (fieldX P W ω) g)).internal (tripleCube a s) x y ≤
      ENNReal.ofReal (Real.exp b) * (D (fieldX P W ω)).internal (tripleCube a s) x y := fun x _ y _ =>
    (HigherDimLQGMetric.internal_mem_Icc_of_le (D (addFun (fieldX P W ω) g)) (fun x y => (hweyl g x y).symm)
      (isOpen_tripleCube a s) (fun x hx => hm₀ x hx) (fun x hx => hb x (hbox hx)) x y).2
  calc cubeDiam (D (addFun (fieldX P W ω) g)) a s
      ≤ ENNReal.ofReal (Real.exp b) * cubeDiam (D (fieldX P W ω)) a s := diamIn_le_mul_of_internal_le hcmp
    _ ≤ ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (η * Real.exp (-b)) :=
        mul_le_mul_right (hr a s hs (hsr.trans (min_le_left _ _)) hsub) _
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end Field

end MinkowskiContent.Scale
