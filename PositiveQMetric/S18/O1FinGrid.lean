import PositiveQMetric.S18.O1CertSSplit

/-!
# O1-Fin, part 1: grid, outward rounding of sets, smooth profile approximant

Tools for (A2) `O1FinInput` (`S18/O1CertSSplit.lean`), the deterministic discretization of Lemma 13.28's templates
(paper 4157–4158: "Approximate the resulting profile by the countable family of Lemma 13.26, using only part of the
strict reserves"; here a finite family for each bound `Λ` and tolerance `κ`):

* the cubical radius is a continuous norm-like function, bounded sets are compact (`o1fin_isCompact_le`);
* `o1finGrid d μ M`: the grid of mesh `μ` in `[-μM, μM]^d`; every point of `{ρ ≤ μM}` is within `μ/2`
  (`o1finGrid_near`);
* the **outward rounding** `R ↦ o1finBalls δ (o1finSel G δ R)` (union of the open cubical `δ`-balls around the grid
  points `δ`-close to `R`): open, monotone, finitely valued, contains `R` and every `t`-neighbourhood point of `R`
  when `t + μ/2 < δ`, and lies in the `2δ`-neighbourhood of `R`;
* the **profile approximant** `Σ_g ε⌊f(g)/ε⌋ ψ_g` for a smooth partition of unity `ψ` subordinate to the cubical
  `δψ`-balls of the grid: smooth, within `ε + Λδψ` of a `Λ`-Lipschitz `f`, nonzero (resp. positive) only within
  `δψ` of a point where `f` is nonzero (resp. positive).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Manifold ContDiff

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The cubical radius -/

theorem o1fin_cr_nonneg {d : ℕ} (x : Space d) : 0 ≤ cubicalRadius x := norm_nonneg _

theorem o1fin_cr_triangle {d : ℕ} (a b c : Space d) :
    cubicalRadius (a - c) ≤ cubicalRadius (a - b) + cubicalRadius (b - c) := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a - c) i) =
      (fun i : Fin d => (a - b) i) + (fun i : Fin d => (b - c) i) := by
    funext i; simp only [PiLp.sub_apply, Pi.add_apply]; ring
  rw [this]; exact norm_add_le _ _

theorem o1fin_cr_comm {d : ℕ} (a b : Space d) : cubicalRadius (a - b) = cubicalRadius (b - a) := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a - b) i) = -(fun i : Fin d => (b - a) i) := by
    funext i; simp only [PiLp.sub_apply, Pi.neg_apply]; ring
  rw [this, norm_neg]

theorem o1fin_cr_zero {d : ℕ} : cubicalRadius (0 : Space d) = 0 := by
  unfold cubicalRadius
  have : (fun i : Fin d => (0 : Space d) i) = 0 := by funext i; simp
  rw [this, norm_zero]

theorem o1fin_cr_le_add {d : ℕ} (a b : Space d) :
    cubicalRadius a ≤ cubicalRadius (a - b) + cubicalRadius b := by
  have h := o1fin_cr_triangle a b 0
  simpa only [sub_zero] using h

theorem o1fin_abs_cr_sub {d : ℕ} (a b : Space d) :
    |cubicalRadius a - cubicalRadius b| ≤ cubicalRadius (a - b) := by
  rw [abs_le]; constructor
  · have h := o1fin_cr_le_add b a; rw [o1fin_cr_comm] at h; linarith
  · have h := o1fin_cr_le_add a b; linarith

theorem o1fin_cr_le_norm {d : ℕ} (v : Space d) : cubicalRadius v ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => PiLp.norm_apply_le v i

theorem o1fin_continuous_cr {d : ℕ} : Continuous (fun x : Space d => cubicalRadius x) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  exact (o1fin_abs_cr_sub x y).trans (o1fin_cr_le_norm _)

theorem o1fin_norm_le {d : ℕ} (v : Space d) : ‖v‖ ≤ Real.sqrt d * cubicalRadius v := by
  rw [EuclideanSpace.norm_eq]
  have h : ∀ i, ‖v i‖ ≤ cubicalRadius v := fun i => norm_le_pi_norm (fun i => v i) i
  calc Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, cubicalRadius v ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = Real.sqrt d * cubicalRadius v := by
        have hρ0 : 0 ≤ cubicalRadius v := norm_nonneg _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ0]

theorem o1fin_isOpen_ball {d : ℕ} (g : Space d) (δ : ℝ) :
    IsOpen {x : Space d | cubicalRadius (x - g) < δ} :=
  isOpen_lt (o1fin_continuous_cr.comp (continuous_id.sub continuous_const)) continuous_const

theorem o1fin_isClosed_cball {d : ℕ} (g : Space d) (δ : ℝ) :
    IsClosed {x : Space d | cubicalRadius (x - g) ≤ δ} :=
  isClosed_le (o1fin_continuous_cr.comp (continuous_id.sub continuous_const)) continuous_const

theorem o1fin_isCompact_le {d : ℕ} (a b : ℝ) :
    IsCompact {x : Space d | a ≤ cubicalRadius x ∧ cubicalRadius x ≤ b} := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const o1fin_continuous_cr).inter
      (isClosed_le o1fin_continuous_cr continuous_const)) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt d * |b|, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (o1fin_norm_le x).trans (mul_le_mul_of_nonneg_left (hx.2.trans (le_abs_self b))
    (Real.sqrt_nonneg _))

/-! ## §2. The grid and the outward rounding of sets -/

/-- The grid of mesh `μ` with integer coordinates in `[-M, M]`. -/
def o1finGrid (d : ℕ) (μ : ℝ) (M : ℕ) : Finset (Space d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(M : ℤ)) M).image
    fun n => WithLp.toLp 2 (fun i => μ * (n i : ℝ))

theorem o1finGrid_cr {d : ℕ} {μ : ℝ} (hμ : 0 < μ) {M : ℕ} {g : Space d}
    (hg : g ∈ o1finGrid d μ M) : cubicalRadius g ≤ μ * M := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hg
  rw [Fintype.mem_piFinset] at hn
  unfold cubicalRadius
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi := Finset.mem_Icc.mp (hn i)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hμ]
  refine mul_le_mul_of_nonneg_left ?_ hμ.le
  rw [abs_le]; constructor <;> [exact_mod_cast hi.1; exact_mod_cast hi.2]

theorem o1finGrid_near {d : ℕ} {μ : ℝ} (hμ : 0 < μ) {M : ℕ} {x : Space d}
    (hx : cubicalRadius x ≤ μ * M) : ∃ g ∈ o1finGrid d μ M, cubicalRadius (x - g) ≤ μ / 2 := by
  refine ⟨WithLp.toLp 2 (fun i => μ * (round (x i / μ) : ℝ)), ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨fun i => round (x i / μ), ?_, rfl⟩
    rw [Fintype.mem_piFinset]; intro i
    rw [Finset.mem_Icc]
    have hxi : |x i| ≤ μ * M := by
      have := norm_le_pi_norm (fun i => x i) i
      rw [Real.norm_eq_abs] at this
      exact this.trans hx
    have h1 : |x i / μ| ≤ M := by
      rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]; linarith
    have hr := abs_sub_round (x i / μ)
    rw [abs_le] at h1 hr
    constructor
    · have : (-(M : ℤ) : ℝ) - 1 < (round (x i / μ) : ℝ) := by push_cast; linarith
      have h2 : -(M : ℤ) - 1 < round (x i / μ) := by exact_mod_cast this
      omega
    · have : (round (x i / μ) : ℝ) < (M : ℝ) + 1 := by linarith
      have h2 : round (x i / μ) < (M : ℤ) + 1 := by exact_mod_cast this
      omega
  · unfold cubicalRadius
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    have hr := abs_sub_round (x i / μ)
    have : x i - μ * (round (x i / μ) : ℝ) = μ * (x i / μ - round (x i / μ)) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hμ]
    calc μ * |x i / μ - round (x i / μ)| ≤ μ * (1 / 2) := mul_le_mul_of_nonneg_left hr hμ.le
      _ = μ / 2 := by ring

/-- The grid points of `G` at cubical distance `< δ` from `R`. -/
def o1finSel {d : ℕ} (G : Finset (Space d)) (δ : ℝ) (R : Set (Space d)) : Set (Space d) :=
  {g | g ∈ G ∧ ∃ y ∈ R, cubicalRadius (y - g) < δ}

/-- The union of the open cubical balls of radius `δ` around the points of `S`. -/
def o1finBalls {d : ℕ} (δ : ℝ) (S : Set (Space d)) : Set (Space d) :=
  {x | ∃ g ∈ S, cubicalRadius (x - g) < δ}

theorem o1finSel_sub {d : ℕ} (G : Finset (Space d)) (δ : ℝ) (R : Set (Space d)) :
    o1finSel G δ R ⊆ (G : Set (Space d)) := fun _ hg => hg.1

theorem o1finBalls_open {d : ℕ} (δ : ℝ) (S : Set (Space d)) : IsOpen (o1finBalls δ S) := by
  have : o1finBalls δ S = ⋃ g ∈ S, {x | cubicalRadius (x - g) < δ} := by
    ext x; simp only [o1finBalls, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [this]
  exact isOpen_biUnion fun g _ => o1fin_isOpen_ball g δ

theorem o1fin_round_mono {d : ℕ} (G : Finset (Space d)) (δ : ℝ) {R R' : Set (Space d)}
    (h : R ⊆ R') : o1finBalls δ (o1finSel G δ R) ⊆ o1finBalls δ (o1finSel G δ R') := by
  rintro x ⟨g, ⟨hgG, y, hy, hyg⟩, hxg⟩
  exact ⟨g, ⟨hgG, y, h hy, hyg⟩, hxg⟩

theorem o1fin_round_empty {d : ℕ} (G : Finset (Space d)) (δ : ℝ) :
    o1finBalls δ (o1finSel G δ (∅ : Set (Space d))) = ∅ := by
  ext x; simp [o1finBalls, o1finSel]

theorem o1fin_round_nbhd {d : ℕ} {μ : ℝ} (hμ : 0 < μ) {M : ℕ} {δ t : ℝ} (htδ : t + μ / 2 < δ)
    {R : Set (Space d)} {x y : Space d} (hy : y ∈ R) (hxy : cubicalRadius (x - y) ≤ t)
    (hx : cubicalRadius x ≤ μ * M) :
    x ∈ o1finBalls δ (o1finSel (o1finGrid d μ M) δ R) := by
  obtain ⟨g, hg, hxg⟩ := o1finGrid_near hμ hx
  refine ⟨g, ⟨hg, y, hy, ?_⟩, by linarith [o1fin_cr_nonneg (x - y)]⟩
  calc cubicalRadius (y - g) ≤ cubicalRadius (y - x) + cubicalRadius (x - g) :=
        o1fin_cr_triangle y x g
    _ < δ := by rw [o1fin_cr_comm]; linarith

theorem o1fin_round_sub {d : ℕ} {μ : ℝ} (hμ : 0 < μ) {M : ℕ} {δ : ℝ} (hδ : μ / 2 < δ)
    {R : Set (Space d)} (hR : ∀ x ∈ R, cubicalRadius x ≤ μ * M) :
    R ⊆ o1finBalls δ (o1finSel (o1finGrid d μ M) δ R) := fun x hx =>
  o1fin_round_nbhd hμ (t := 0) (by linarith) hx (by rw [sub_self, o1fin_cr_zero]) (hR x hx)

theorem o1fin_round_near {d : ℕ} {G : Finset (Space d)} {δ : ℝ} {R : Set (Space d)} {x : Space d}
    (hx : x ∈ o1finBalls δ (o1finSel G δ R)) : ∃ y ∈ R, cubicalRadius (x - y) < 2 * δ := by
  obtain ⟨g, ⟨-, y, hy, hyg⟩, hxg⟩ := hx
  refine ⟨y, hy, ?_⟩
  calc cubicalRadius (x - y) ≤ cubicalRadius (x - g) + cubicalRadius (g - y) :=
        o1fin_cr_triangle x g y
    _ < 2 * δ := by rw [o1fin_cr_comm g y]; linarith

/-! ## §3. The smooth profile approximant -/

theorem o1fin_exists_pou {d : ℕ} (G : Finset (Space d)) (δψ R : ℝ)
    (hcov : ∀ x : Space d, cubicalRadius x ≤ R → ∃ g ∈ G, cubicalRadius (x - g) < δψ) :
    ∃ ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) {x | cubicalRadius x ≤ R},
      ψ.IsSubordinate (fun g => {x | cubicalRadius (x - (g : Space d)) < δψ}) := by
  refine SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space d)
    (isClosed_le o1fin_continuous_cr continuous_const) _ (fun g => o1fin_isOpen_ball _ _) ?_
  intro x hx
  obtain ⟨g, hg, hxg⟩ := hcov x hx
  exact mem_iUnion.mpr ⟨⟨g, hg⟩, hxg⟩

/-- The approximant `Σ_g ε n_g ψ_g`. -/
def o1finProf {d : ℕ} {G : Finset (Space d)} {s : Set (Space d)}
    (ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s) (ε : ℝ) (n : G → ℤ) :
    Space d → ℝ :=
  fun x => ∑ g : G, (ε * n g) * ψ g x

theorem o1finProf_contDiff {d : ℕ} {G : Finset (Space d)} {s : Set (Space d)}
    (ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s) (ε : ℝ) (n : G → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (o1finProf ψ ε n) := by
  unfold o1finProf
  exact ContDiff.sum fun g _ => contDiff_const.mul (contMDiff_iff_contDiff.mp (ψ g).contMDiff)

theorem o1finProf_continuous {d : ℕ} {G : Finset (Space d)} {s : Set (Space d)}
    (ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s) (ε : ℝ) (n : G → ℤ) :
    Continuous (o1finProf ψ ε n) :=
  (o1finProf_contDiff ψ ε n).continuous

theorem o1fin_pou_sum {d : ℕ} {G : Finset (Space d)} {s : Set (Space d)}
    (ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s) (x : Space d) :
    (∑ g : G, ψ g x) ≤ 1 ∧ (x ∈ s → (∑ g : G, ψ g x) = 1) := by
  refine ⟨?_, fun hx => ?_⟩
  · have := ψ.sum_le_one x
    rwa [finsum_eq_sum_of_fintype] at this
  · have := ψ.sum_eq_one hx
    rwa [finsum_eq_sum_of_fintype] at this

theorem o1fin_pou_ne {d : ℕ} {G : Finset (Space d)} {s : Set (Space d)} {δψ : ℝ}
    {ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s}
    (hψ : ψ.IsSubordinate (fun g => {x | cubicalRadius (x - (g : Space d)) < δψ}))
    {g : G} {x : Space d} (h : ψ g x ≠ 0) : cubicalRadius (x - (g : Space d)) < δψ :=
  hψ g (subset_tsupport _ h)

theorem o1finProf_err {d : ℕ} {G : Finset (Space d)} {R δψ : ℝ}
    {ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) {x | cubicalRadius x ≤ R}}
    (hψ : ψ.IsSubordinate (fun g => {x | cubicalRadius (x - (g : Space d)) < δψ}))
    {f : Space d → ℝ} {Λ ε : ℝ} (hε : 0 < ε) (hΛ : 0 ≤ Λ) (hδψ : 0 ≤ δψ)
    (hlip : ∀ x y, |f x - f y| ≤ Λ * cubicalRadius (x - y))
    (hout : ∀ x, R < cubicalRadius x → f x = 0) (x : Space d) :
    |o1finProf ψ ε (fun g => ⌊f g / ε⌋) x - f x| ≤ ε + Λ * δψ := by
  obtain ⟨hle, heq⟩ := o1fin_pou_sum ψ x
  have hsplit : o1finProf ψ ε (fun g => ⌊f g / ε⌋) x - f x =
      ∑ g : G, ψ g x * (ε * ⌊f g / ε⌋ - f x) := by
    unfold o1finProf
    have hfx : f x = ∑ g : G, ψ g x * f x := by
      by_cases hx : cubicalRadius x ≤ R
      · rw [← Finset.sum_mul, heq hx, one_mul]
      · rw [hout x (lt_of_not_ge hx)]; simp
    conv_lhs => rw [hfx]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hsplit]
  have hterm : ∀ g : G, |ψ g x * (ε * ⌊f g / ε⌋ - f x)| ≤ ψ g x * (ε + Λ * δψ) := by
    intro g
    rw [abs_mul, abs_of_nonneg (ψ.nonneg g x)]
    by_cases h0 : ψ g x = 0
    · rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (ψ.nonneg g x)
    have hgx := o1fin_pou_ne hψ h0
    have hfl1 : ε * ⌊f g / ε⌋ ≤ f g := by
      have := Int.floor_le (f g / ε)
      calc ε * ⌊f g / ε⌋ ≤ ε * (f g / ε) := mul_le_mul_of_nonneg_left this hε.le
        _ = f g := by field_simp
    have hfl2 : f g < ε * ⌊f g / ε⌋ + ε := by
      have := Int.lt_floor_add_one (f g / ε)
      calc f g = ε * (f g / ε) := by field_simp
        _ < ε * (⌊f g / ε⌋ + 1) := mul_lt_mul_of_pos_left this hε
        _ = ε * ⌊f g / ε⌋ + ε := by ring
    have hl := hlip (g : Space d) x
    rw [o1fin_cr_comm] at hl
    have hl' : Λ * cubicalRadius (x - (g : Space d)) ≤ Λ * δψ :=
      mul_le_mul_of_nonneg_left hgx.le hΛ
    rw [abs_le] at hl ⊢
    constructor <;> linarith
  calc |∑ g : G, ψ g x * (ε * ⌊f g / ε⌋ - f x)|
      ≤ ∑ g : G, |ψ g x * (ε * ⌊f g / ε⌋ - f x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : G, ψ g x * (ε + Λ * δψ) := Finset.sum_le_sum fun g _ => hterm g
    _ = (∑ g : G, ψ g x) * (ε + Λ * δψ) := by rw [Finset.sum_mul]
    _ ≤ 1 * (ε + Λ * δψ) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ε + Λ * δψ := one_mul _

theorem o1finProf_ne {d : ℕ} {G : Finset (Space d)} {s : Set (Space d)} {δψ : ℝ}
    {ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s}
    (hψ : ψ.IsSubordinate (fun g => {x | cubicalRadius (x - (g : Space d)) < δψ}))
    {f : Space d → ℝ} {ε : ℝ} {x : Space d}
    (h : o1finProf ψ ε (fun g => ⌊f g / ε⌋) x ≠ 0) :
    ∃ g : G, cubicalRadius (x - (g : Space d)) < δψ ∧ f g ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  unfold o1finProf
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases h0 : ψ g x = 0
  · rw [h0, mul_zero]
  · have hz := hno g (o1fin_pou_ne hψ h0)
    simp [hz]

theorem o1finProf_pos {d : ℕ} {G : Finset (Space d)} {s : Set (Space d)} {δψ : ℝ}
    {ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s}
    (hψ : ψ.IsSubordinate (fun g => {x | cubicalRadius (x - (g : Space d)) < δψ}))
    {f : Space d → ℝ} {ε : ℝ} (hε : 0 < ε) {x : Space d}
    (h : 0 < o1finProf ψ ε (fun g => ⌊f g / ε⌋) x) :
    ∃ g : G, cubicalRadius (x - (g : Space d)) < δψ ∧ 0 < f g := by
  by_contra hno
  push Not at hno
  refine absurd h (not_lt.mpr ?_)
  unfold o1finProf
  refine Finset.sum_nonpos fun g _ => ?_
  by_cases h0 : ψ g x = 0
  · rw [h0, mul_zero]
  · have hfg := hno g (o1fin_pou_ne hψ h0)
    have hfl : (⌊f g / ε⌋ : ℝ) ≤ 0 := by
      have : ⌊f g / ε⌋ ≤ 0 := Int.floor_nonpos (div_nonpos_of_nonpos_of_nonneg hfg hε.le)
      exact_mod_cast this
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε.le hfl) (ψ.nonneg g x)

end PositiveQMetric

#print axioms PositiveQMetric.o1fin_cr_nonneg
#print axioms PositiveQMetric.o1fin_cr_triangle
#print axioms PositiveQMetric.o1fin_cr_comm
#print axioms PositiveQMetric.o1fin_cr_zero
#print axioms PositiveQMetric.o1fin_cr_le_add
#print axioms PositiveQMetric.o1fin_abs_cr_sub
#print axioms PositiveQMetric.o1fin_cr_le_norm
#print axioms PositiveQMetric.o1fin_continuous_cr
#print axioms PositiveQMetric.o1fin_norm_le
#print axioms PositiveQMetric.o1fin_isOpen_ball
#print axioms PositiveQMetric.o1fin_isClosed_cball
#print axioms PositiveQMetric.o1fin_isCompact_le
#print axioms PositiveQMetric.o1finGrid_cr
#print axioms PositiveQMetric.o1finGrid_near
#print axioms PositiveQMetric.o1finSel_sub
#print axioms PositiveQMetric.o1finBalls_open
#print axioms PositiveQMetric.o1fin_round_mono
#print axioms PositiveQMetric.o1fin_round_empty
#print axioms PositiveQMetric.o1fin_round_nbhd
#print axioms PositiveQMetric.o1fin_round_sub
#print axioms PositiveQMetric.o1fin_round_near
#print axioms PositiveQMetric.o1fin_exists_pou
#print axioms PositiveQMetric.o1finProf_contDiff
#print axioms PositiveQMetric.o1finProf_continuous
#print axioms PositiveQMetric.o1fin_pou_sum
#print axioms PositiveQMetric.o1fin_pou_ne
#print axioms PositiveQMetric.o1finProf_err
#print axioms PositiveQMetric.o1finProf_ne
#print axioms PositiveQMetric.o1finProf_pos
