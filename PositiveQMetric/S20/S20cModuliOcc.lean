import PositiveQMetric.S20.S20cModuliOccDet

/-!
# S20c-Moduli: the occupation shells on a local event (probabilistic half of clause (iv))

T08-GA's local vertex shells (`S08GALocalVertexShellInput`, proved from `0 < Q` by
`t08ga_localVertexShell`) are taken only at the points of a rounding lattice of mesh
`64^j / (d + 1)` at level `j`. The window event at window `M` then depends on finitely many of
these local failure events, so it is measurable for the field on the fixed annulus
`ann 0 (1/4) (8d)` (`s20mod_measurableSet_finite_dep`). E-24's concentration bound
(`e24_dense_label_concentration`) bounds its failure by `Cc e^{-M}`. Every window `M ≥ M₀` then
holds outside probability `≤ ε`, and almost surely on that event every point of the shell
`{9/8 ≤ r ≤ 23/8}` has the shell counts `S20modShells` used by `s20mod_occ_clause`.

Main result: `s20mod_occEvent`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox cbox latPt)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {d : ℕ}

/-! ### Finite dependence -/

/-- An event that depends on finitely many measurable events is measurable. -/
theorem s20mod_measurableSet_finite_dep {Ω ι : Type*} {m : MeasurableSpace Ω}
    (B : ι → Set Ω) (hB : ∀ i, MeasurableSet[m] (B i)) (I : Finset ι)
    (Φ : Set ι → Prop) (hΦ : ∀ T : Set ι, Φ T ↔ Φ (T ∩ ↑I)) :
    MeasurableSet[m] {ω | Φ {i | ω ∈ B i}} := by
  classical
  have heq : {ω | Φ {i | ω ∈ B i}} =
      ⋃ T ∈ I.powerset.filter (fun T : Finset ι => Φ (↑T : Set ι)),
        ⋂ i ∈ I, {ω | ω ∈ B i ↔ i ∈ T} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_filter, Finset.mem_powerset,
      exists_prop]
    constructor
    · intro h
      refine ⟨I.filter (fun i => ω ∈ B i), ⟨Finset.filter_subset _ _, ?_⟩, fun i hi => ?_⟩
      · have hset : (↑(I.filter (fun i => ω ∈ B i)) : Set ι) = {i | ω ∈ B i} ∩ ↑I := by
          ext i
          simp [and_comm]
        rw [hset]
        exact (hΦ _).mp h
      · simp [hi]
    · rintro ⟨T, ⟨hTI, hT⟩, hiff⟩
      rw [hΦ]
      have hset : {i | ω ∈ B i} ∩ ↑I = ↑T := by
        ext i
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_coe]
        constructor
        · rintro ⟨h1, h2⟩
          exact (hiff i h2).mp h1
        · intro hi
          exact ⟨(hiff i (hTI hi)).mpr hi, hTI hi⟩
      rw [hset]
      exact hT
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun T _ => ?_
  refine Finset.measurableSet_biInter _ fun i _ => ?_
  by_cases hi : i ∈ T
  · convert hB i using 1
    ext ω
    simp [hi]
  · convert (hB i).compl using 1
    ext ω
    simp [hi]

/-! ### The rounding lattice -/

/-- Mesh of the rounding lattice at level `j`. -/
def s20modMesh (d : ℕ) (j : ℤ) : ℝ := (64 : ℝ) ^ j / ((d : ℝ) + 1)

/-- The lattice index nearest to `z` at level `j`. -/
def s20modRnd (d : ℕ) (j : ℤ) (z : Space d) : Fin d → ℤ :=
  fun i => round (z i / s20modMesh d j)

/-- The lattice point with index `k` at level `j`. -/
def s20modPt (d : ℕ) (j : ℤ) (k : Fin d → ℤ) : Space d := latPt (s20modMesh d j) k

/-- Lattice sites: T08-GA's sites at radius one whose local annulus lies in the fixed annulus. -/
def s20modSiteL (d : ℕ) (j : ℤ) (k : Fin d → ℤ) : Prop :=
  s08gaSite 1 (s20modPt d j k) j ∧ (64 * (Real.sqrt d + 1)) * (64 : ℝ) ^ j ≤ 1 / 4

theorem s20modMesh_pos (j : ℤ) : 0 < s20modMesh d j := by
  unfold s20modMesh
  positivity

theorem s20modMesh_le (j : ℤ) : s20modMesh d j ≤ (64 : ℝ) ^ j := by
  unfold s20modMesh
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  exact div_le_self (by positivity) h1

theorem s20mod_cr_le_of {v : Space d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |v i| ≤ r) :
    cubicalRadius v ≤ r := by
  unfold cubicalRadius
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact h i

theorem s20mod_rnd_close (j : ℤ) (z : Space d) :
    cubicalRadius (z - s20modPt d j (s20modRnd d j z)) ≤ s20modMesh d j / 2 := by
  have hs := s20modMesh_pos (d := d) j
  refine s20mod_cr_le_of (by positivity) fun i => ?_
  show |z i - s20modMesh d j * (round (z i / s20modMesh d j) : ℝ)| ≤ _
  have h := abs_sub_round (z i / s20modMesh d j)
  have heq : z i - s20modMesh d j * (round (z i / s20modMesh d j) : ℝ) =
      s20modMesh d j * (z i / s20modMesh d j - round (z i / s20modMesh d j)) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hs]
  nlinarith

theorem s20mod_sqrt_le_succ : Real.sqrt d ≤ (d : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- The local annulus about the rounded point lies in the annulus about `z` used by the
concentration bound. -/
theorem s20mod_ann_sub_ann (j : ℤ) (z : Space d) :
    ann (s20modPt d j (s20modRnd d j z)) (1 * (64 : ℝ) ^ j)
        ((64 * (Real.sqrt d + 1)) * (64 : ℝ) ^ j) ⊆
      ann z ((1 / 2) * (64 : ℝ) ^ j) ((64 * (Real.sqrt d + 1) + 1) * (64 : ℝ) ^ j) := by
  set y := s20modPt d j (s20modRnd d j z) with hy
  have hcr := s20mod_rnd_close (d := d) j z
  have hnorm : ‖z - y‖ ≤ Real.sqrt d * s20Rad (z - y) := s20mod_norm_le_rad _
  have hsq := s20mod_sqrt_le_succ (d := d)
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have h64 : (0 : ℝ) < 64 ^ j := zpow_pos (by norm_num) _
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hzy : ‖z - y‖ ≤ (64 : ℝ) ^ j / 2 := by
    have h1 : s20Rad (z - y) ≤ s20modMesh d j / 2 := hcr
    have h2 : Real.sqrt d * s20modMesh d j ≤ (64 : ℝ) ^ j := by
      unfold s20modMesh
      rw [mul_div_assoc', div_le_iff₀ hd1]
      nlinarith
    nlinarith
  intro w hw
  obtain ⟨hw1, hw2⟩ := hw
  have t1 := norm_sub_le_norm_sub_add_norm_sub w y z
  have t2 := norm_sub_le_norm_sub_add_norm_sub w z y
  have t3 : ‖y - z‖ = ‖z - y‖ := norm_sub_rev _ _
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- The local annulus of a lattice site lies in the fixed annulus `ann 0 (1/4) (8d)`. -/
theorem s20mod_ann_sub_V (hd : 1 ≤ d) {j : ℤ} {k : Fin d → ℤ} (hs : s20modSiteL d j k) :
    ann (s20modPt d j k) (1 * (64 : ℝ) ^ j) ((64 * (Real.sqrt d + 1)) * (64 : ℝ) ^ j) ⊆
      ann 0 (1 / 4) (8 * d) := by
  set y := s20modPt d j k with hy
  obtain ⟨⟨h1, h2, -⟩, hsmall⟩ := hs
  have hr1 : 3 / 4 ≤ s20Rad y := by
    have : cubicalRadius (y - 0) = s20Rad y := by rw [sub_zero]; rfl
    linarith
  have hr2 : s20Rad y ≤ 3 := by
    have : cubicalRadius (y - 0) = s20Rad y := by rw [sub_zero]; rfl
    linarith
  have hn1 := s20mod_rad_le_norm y
  have hn2 := s20mod_norm_le_rad y
  have hsq := s20mod_sqrt_le hd
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  intro w hw
  obtain ⟨-, hw2⟩ := hw
  have t1 := norm_sub_norm_le w y
  have t2 := norm_sub_norm_le y w
  have t3 : ‖y - w‖ = ‖w - y‖ := norm_sub_rev _ _
  change 1 / 4 < ‖w - 0‖ ∧ ‖w - 0‖ < 8 * d
  rw [sub_zero]
  refine ⟨?_, ?_⟩ <;> nlinarith

/-! ### The window event -/

/-- The window predicate at window `M` for a set `T` of failed lattice events: every point of
the shell `{9/8 ≤ r ≤ 23/8}` sees, at half of the levels of the window, a point within
`64^j/2` whose rounded lattice event did not fail. -/
def S20modWin (d : ℕ) (M : ℕ) (T : Set (ℤ × (Fin d → ℤ))) : Prop :=
  ∀ x ∈ s20cKocc d, M ≤ 2 * {j ∈ s08gaWin 1 M | ∃ z : Space d,
    cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ (j, s20modRnd d j z) ∉ T}.ncard

/-- The index bound of the lattice points used at window `M`. -/
def s20modK (d M : ℕ) : ℤ := (⌈4 * ((d : ℝ) + 1) * (64 : ℝ) ^ (2 * M + 1)⌉₊ : ℤ) + 1

/-- The finitely many lattice events used at window `M`. -/
def s20modI (d M : ℕ) : Finset (ℤ × (Fin d → ℤ)) :=
  ((Finset.range M).image fun i : ℕ => s08gaTop 1 M - (i : ℤ)) ×ˢ
    Fintype.piFinset fun _ => Finset.Icc (-s20modK d M) (s20modK d M)

theorem s20mod_kocc_rad {x : Space d} (hx : x ∈ s20cKocc d) :
    9 / 8 ≤ cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) ≤ 23 / 8 := by
  have h : cubicalRadius (x - 0) = s20Rad x := by rw [sub_zero]; rfl
  rw [h]
  exact hx

theorem s20mod_win_level {M : ℕ} {j : ℤ} (hj : j ∈ s08gaWin 1 M) :
    -(2 * (M : ℤ) + 1) ≤ j ∧ j ≤ -(M : ℤ) - 2 := by
  simp only [s08gaWin, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_range] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  rw [t08ga_top_one]
  constructor <;> omega

theorem s20mod_rnd_mem {M : ℕ} {x z : Space d} (hx : x ∈ s20cKocc d) {j : ℤ}
    (hj : j ∈ s08gaWin 1 M) (hz : cubicalRadius (x - z) < (64 : ℝ) ^ j / 2) :
    (j, s20modRnd d j z) ∈ s20modI d M := by
  obtain ⟨hj1, hj2⟩ := s20mod_win_level hj
  have hx2 := (s20mod_kocc_rad hx).2
  have h64 : (0 : ℝ) < 64 ^ j := zpow_pos (by norm_num) _
  have h64le : (64 : ℝ) ^ j ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hzr : cubicalRadius (z - 0) ≤ 4 := by
    have t1 := S15.cubicalRadius_sub_le z x 0
    have t2 := S15.cubicalRadius_sub_comm x z
    linarith
  have hprod : 1 ≤ (64 : ℝ) ^ (2 * M + 1) * (64 : ℝ) ^ j := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by push_cast; omega)
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · exact hj
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    set t : ℝ := z i / s20modMesh d j with ht
    have hzi : |z i| ≤ 4 := by
      have := abs_apply_le_cubicalRadius (z - 0) i
      simp only [sub_zero] at this
      exact this.trans (by simpa using hzr)
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have htb : |t| ≤ 4 * ((d : ℝ) + 1) * (64 : ℝ) ^ (2 * M + 1) := by
      rw [ht, abs_div, abs_of_pos (s20modMesh_pos j), s20modMesh, div_div_eq_mul_div,
        div_le_iff₀ h64]
      have h4 : |z i| * ((d : ℝ) + 1) ≤ 4 * ((d : ℝ) + 1) := by nlinarith [abs_nonneg (z i)]
      nlinarith
    have hround : |(round t : ℝ)| ≤ |t| + 1 / 2 := by
      have := abs_sub_round t
      have t1 := abs_sub_abs_le_abs_sub (round t : ℝ) t
      have t2 : |(round t : ℝ) - t| = |t - round t| := abs_sub_comm _ _
      linarith
    have hK : |(round t : ℝ)| ≤ (s20modK d M : ℝ) := by
      unfold s20modK
      push_cast
      have := Nat.le_ceil (4 * ((d : ℝ) + 1) * (64 : ℝ) ^ (2 * M + 1))
      linarith
    rw [abs_le] at hK
    constructor
    · exact_mod_cast hK.1
    · exact_mod_cast hK.2

theorem s20mod_win_iff (M : ℕ) (T : Set (ℤ × (Fin d → ℤ))) :
    S20modWin d M T ↔ S20modWin d M (T ∩ ↑(s20modI d M)) := by
  unfold S20modWin
  refine forall₂_congr fun x hx => ?_
  have hset : {j ∈ s08gaWin 1 M | ∃ z : Space d,
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ (j, s20modRnd d j z) ∉ T} =
      {j ∈ s08gaWin 1 M | ∃ z : Space d,
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (j, s20modRnd d j z) ∉ T ∩ ↑(s20modI d M)} := by
    ext j
    constructor
    · rintro ⟨hj, z, hz, hT⟩
      exact ⟨hj, z, hz, fun h => hT h.1⟩
    · rintro ⟨hj, z, hz, hT⟩
      exact ⟨hj, z, hz, fun h => hT ⟨h, Finset.mem_coe.mpr (s20mod_rnd_mem hx hj hz)⟩⟩
  rw [hset]

/-! ### The deterministic transfer -/

theorem s20mod_cbox_sub {x y : Space d} {r : ℝ} (h : cubicalRadius (x - y) ≤ r) :
    cbox x r ⊆ cbox y (2 * r) := by
  intro w hw i
  have h1 := abs_apply_le_cubicalRadius (x - y) i
  simp only [PiLp.sub_apply] at h1
  have h2 := hw i
  have h3 := abs_sub_le (w i) (x i) (y i)
  linarith

theorem s20mod_obox_sub {x y : Space d} {r : ℝ} (h : cubicalRadius (x - y) ≤ 32 * r) :
    obox y (32 * r) ⊆ obox x (64 * r) := by
  intro w hw i
  have h1 := abs_apply_le_cubicalRadius (x - y) i
  simp only [PiLp.sub_apply] at h1
  have h2 := hw i
  have h3 := abs_sub_le (w i) (y i) (x i)
  have h4 : |y i - x i| = |x i - y i| := abs_sub_comm _ _
  linarith

theorem s20mod_cbox_sub_capped {x : Space d} (hx : x ∈ s20cKocc d) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ 1 / 8) : cbox x R ⊆ cappedConstraint (0 : Space d) 1 := by
  obtain ⟨hx1, hx2⟩ := s20mod_kocc_rad hx
  intro y hy
  have hyx : cubicalRadius (y - x) ≤ R := by
    rw [s20go_cubicalRadius_eq]; exact (s20_mem_cbox_iff hR0).mp hy
  have h1 := S15.cubicalRadius_sub_le x y 0
  have h2 := S15.cubicalRadius_sub_le y x 0
  have h3 := S15.cubicalRadius_sub_comm x y
  refine ⟨?_, ?_⟩ <;> linarith

/-- `M + 1 ≤ 64^M`. -/
theorem s20mod_succ_le_pow (M : ℕ) : (M : ℝ) + 1 ≤ (64 : ℝ) ^ M := by
  have h := one_add_mul_le_pow (a := (63 : ℝ)) (by norm_num) M
  norm_num at h
  nlinarith [h, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

/-- Large windows give lattice sites in the fixed annulus. -/
theorem s20mod_small {M : ℕ} (hM : Real.sqrt d + 1 ≤ M) :
    (64 * (Real.sqrt d + 1)) * (1 / (64 : ℝ) ^ (M + 2)) ≤ 1 / 4 := by
  have h := s20mod_succ_le_pow M
  have hp : (64 : ℝ) ^ (M + 2) = 64 ^ M * 4096 := by rw [pow_add]; norm_num
  rw [hp, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  nlinarith

open Classical in
/-- **The window count bounds the count of unconstrained annuli about `x`.** A counted level
`j = -(M+2+i)` gives a lattice site within `64^j` of `x` whose vertex shell succeeds; the
all-arm annulus moves to `x` (`s20mod_cbox_sub`, `s20mod_obox_sub`) and its constraint is
dropped (`s20go_allArm_univ`). -/
theorem s20mod_window_le (A : ExtMetric (Space d)) {C : ℝ} {x : Space d}
    (hx : x ∈ s20cKocc d) {M : ℕ} (T : Set (ℤ × (Fin d → ℤ)))
    (hsmall : (64 * (Real.sqrt d + 1)) * (1 / (64 : ℝ) ^ (M + 2)) ≤ 1 / 4)
    (hsh : ∀ j k, s20modSiteL d j k → (j, k) ∉ T →
      S08GAVertexShell A C 1 (s20modPt d j k) j) :
    {j ∈ s08gaWin 1 M | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (j, s20modRnd d j z) ∉ T}.ncard ≤
      ((Finset.range M).filter (fun i =>
        S15.AllArmAnnulus A (cbox x (1 / 64 ^ (M + 2 + i)))
          (obox x (64 * (1 / 64 ^ (M + 2 + i)))) univ univ C)).card := by
  obtain ⟨hx1, hx2⟩ := s20mod_kocc_rad hx
  set Pj : ℤ → Prop := fun j => ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
    (j, s20modRnd d j z) ∉ T with hPj
  have hset : {j ∈ s08gaWin 1 M | Pj j} =
      ↑(((Finset.range M).image fun i : ℕ => s08gaTop 1 M - (i : ℤ)).filter Pj) := by
    ext j
    simp only [s08gaWin, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [hset, Set.ncard_coe_finset, Finset.filter_image]
  refine Finset.card_image_le.trans (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  obtain ⟨z, hz, hT⟩ := hi.2
  set j : ℤ := s08gaTop 1 M - (i : ℤ) with hj
  have hreq : (64 : ℝ) ^ j = 1 / 64 ^ (M + 2 + i) := by
    rw [hj, t08ga_top_one, show -(M : ℤ) - 2 - (i : ℤ) = -((M + 2 + i : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div]
  set r : ℝ := 1 / 64 ^ (M + 2 + i) with hr
  have hrpos : (0 : ℝ) < r := by positivity
  have hrsmall : r ≤ 1 / 4096 := by
    have : (4096 : ℝ) ≤ 64 ^ (M + 2 + i) := by
      calc (4096 : ℝ) = 64 ^ 2 := by norm_num
        _ ≤ 64 ^ (M + 2 + i) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) this
  have hrM : r ≤ 1 / (64 : ℝ) ^ (M + 2) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [hreq] at hz
  set k := s20modRnd d j z with hk
  set y := s20modPt d j k with hy
  have hzy : cubicalRadius (z - y) ≤ r / 2 := by
    have h1 := s20mod_rnd_close (d := d) j z
    have h2 := s20modMesh_le (d := d) j
    rw [hreq] at h2
    linarith
  have hxy : cubicalRadius (x - y) ≤ r := by
    have := S15.cubicalRadius_sub_le x z y
    linarith
  have hsite : s20modSiteL d j k := by
    have h1 := S15.cubicalRadius_sub_le x y 0
    have h2 := S15.cubicalRadius_sub_le y x 0
    have h3 := S15.cubicalRadius_sub_comm x y
    refine ⟨⟨by linarith, by linarith, by rw [hreq]; linarith⟩, ?_⟩
    rw [hreq]
    have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    calc (64 * (Real.sqrt d + 1)) * r ≤ (64 * (Real.sqrt d + 1)) * (1 / (64 : ℝ) ^ (M + 2)) :=
          mul_le_mul_of_nonneg_left hrM (by positivity)
      _ ≤ 1 / 4 := hsmall
  have hshell := (hsh j k hsite hT).1
  rw [hreq] at hshell
  have hA := S15.AllArmAnnulus.mono hshell (s20mod_cbox_sub hxy)
    (s20mod_obox_sub (by linarith)) le_rfl
  refine s20go_allArm_univ hA (HigherDimLFPP.DGZ.isOpen_obox x _)
    (s20mod_cbox_sub_capped hx hrpos.le (by linarith)) ?_
  refine (closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x _)
    (HigherDimLFPP.DGZ.isClosed_cbox x _)).trans ?_
  exact s20mod_cbox_sub_capped hx (by positivity) (by linarith)

/-! ### The local lattice events and their window bound -/

/-- **The lattice failure events.** For every canonical PreStrong rule: events `bad j k`
measurable for the field on `ann 0 (1/4) (8d)`, outside which the vertex shell at every lattice
site succeeds almost surely, and whose window predicate fails with probability `≤ Cc e^{-M}`.
The constants `C, Cc` are fixed first. -/
theorem s20mod_winEvent (p : Parameters) (hL : S08GALocalVertexShellInput p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Cc : ℝ, 0 < Cc ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
      ∃ bad : ℤ → (Fin p.d → ℤ) → Set (Distribution p.d),
        (∀ j k, MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (ann 0 (1 / 4) (8 * p.d))] (bad j k)) ∧
        (∀ M : ℕ, 2 ≤ M → i11Law p {h | ¬ S20modWin p.d M {i | h ∈ bad i.1 i.2}} ≤
          ENNReal.ofReal (Cc * Real.exp (-(M : ℝ)))) ∧
        ∀ᵐ h ∂(i11Law p), ∀ (j : ℤ) (k : Fin p.d → ℤ), s20modSiteL p.d j k → h ∉ bad j k →
          S08GAVertexShell (i11Metric E' h) C 1 (s20modPt p.d j k) j := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have hd : 1 ≤ p.d := by omega
  have hs0 : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  have hab : (1 / 2 : ℝ) < 64 * (Real.sqrt p.d + 1) + 1 := by nlinarith
  obtain ⟨q₀, hq₀, -, Cc, hCc, hconc⟩ :=
    e24_dense_label_concentration hd (a := 1 / 2) (b := 64 * (Real.sqrt p.d + 1) + 1)
      (by norm_num) hab
  obtain ⟨C, hC, hloc⟩ := hL q₀ hq₀
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  refine ⟨C, hC, Cc, hCc, fun E' hE' hE'pre => ?_⟩
  have hex : ∀ (j : ℤ) (k : Fin p.d → ℤ), ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann (s20modPt p.d j k) ((1 : ℝ) * (64 : ℝ) ^ j)
          ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
      i11Law p F ≤ ENNReal.ofReal q₀ ∧
      (s20modSiteL p.d j k → ∀ᵐ h ∂(i11Law p), h ∉ F →
        S08GAVertexShell (i11Metric E' h) C 1 (s20modPt p.d j k) j) := by
    intro j k
    by_cases hs : s20modSiteL p.d j k
    · obtain ⟨F, h1, h2, h3⟩ := hloc E' hE' hE'pre _ j hs.1
      exact ⟨F, h1, h2, fun _ => h3⟩
    · exact ⟨∅, MeasurableSpace.measurableSet_empty _, by simp, fun h => (hs h).elim⟩
  choose F hFm hFP hFae using hex
  classical
  set bad : ℤ → (Fin p.d → ℤ) → Set (Distribution p.d) := fun j k =>
    if s20modSiteL p.d j k then F j k else ∅ with hbad
  -- measurability on the fixed annulus
  have hbadV : ∀ j k, MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (ann 0 (1 / 4) (8 * p.d))] (bad j k) := by
    intro j k
    by_cases hs : s20modSiteL p.d j k
    · rw [hbad]
      simp only [hs, ↓reduceIte]
      exact restrictionSigma_mono _ (s20mod_ann_sub_V hd hs) _ (hFm j k)
    · rw [hbad]
      simp only [hs, ↓reduceIte]
      exact MeasurableSpace.measurableSet_empty _
  -- marginals
  have hmarg0 : ∀ j k, i11Law p (bad j k) ≤ ENNReal.ofReal q₀ := by
    intro j k
    by_cases hs : s20modSiteL p.d j k
    · rw [hbad]
      simp only [hs, ↓reduceIte]
      exact hFP j k
    · rw [hbad]
      simp only [hs, ↓reduceIte, measure_empty]
      exact bot_le
  refine ⟨bad, hbadV, fun M hM => ?_, ?_⟩
  · -- the window bound, as in `t08ga_density`
    set m : ℕ := M + 2 with hm
    have h64 : (1 : ℝ) < 64 := by norm_num
    set ε : ℝ := (64 : ℝ) ^ (-(m : ℤ)) with hε
    have hεpos : 0 < ε := zpow_pos (by norm_num) _
    have hε64 : ε < 1 / 64 := by
      rw [hε, show (1 / 64 : ℝ) = (64 : ℝ) ^ (-(1 : ℤ)) by rw [zpow_neg, zpow_one]; norm_num]
      exact zpow_lt_zpow_right₀ h64 (by omega)
    have hWeq : HigherDimLQGMetric.scaleWin ε 1 = Icc (-(2 * (m : ℤ))) (-(m : ℤ)) := by
      ext j
      simp only [HigherDimLQGMetric.scaleWin, mem_Icc, mul_one, mem_ofPred_eq]
      have hε2 : ε ^ 2 = (64 : ℝ) ^ (-(2 * (m : ℤ))) := by
        rw [hε, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      rw [hε2, hε, zpow_le_zpow_iff_right₀ h64, zpow_le_zpow_iff_right₀ h64]
    have hWcard : ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) = m + 1 := by
      rw [hWeq, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
      have : (-(m : ℤ) + 1 - -(2 * (m : ℤ))).toNat = m + 1 := by omega
      rw [this]
      push_cast
      ring
    have hJsub : s08gaWin 1 M ⊆ HigherDimLQGMetric.scaleWin ε 1 := by
      intro j hj
      simp only [s08gaWin, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_range] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [hWeq, t08ga_top_one]
      constructor <;> omega
    have hJcard : (s08gaWin 1 M).ncard = M := t08ga_win_ncard 1 M
    have hJ4 : (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) <
        ((s08gaWin 1 M).ncard : ℝ) := by
      rw [hWcard, hJcard, hm]
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast
      linarith
    have hbadloc : ∀ (z : Space p.d) (j : ℤ), ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (ann z ((1 / 2) * (64 : ℝ) ^ j) ((64 * (Real.sqrt p.d + 1) + 1) * (64 : ℝ) ^ j))] E ∧
        bad j (s20modRnd p.d j z) =ᵐ[i11Law p] E := by
      intro z j
      refine ⟨bad j (s20modRnd p.d j z), ?_, Filter.EventuallyEq.rfl⟩
      by_cases hs : s20modSiteL p.d j (s20modRnd p.d j z)
      · rw [hbad]
        simp only [hs, ↓reduceIte]
        exact restrictionSigma_mono _ (s20mod_ann_sub_ann j z) _ (hFm _ _)
      · rw [hbad]
        simp only [hs, ↓reduceIte]
        exact MeasurableSpace.measurableSet_empty _
    have hmain := hconc (i11Law p) id hh (fun z j => bad j (s20modRnd p.d j z)) hbadloc 1
      one_pos ε hεpos hε64 (s08gaWin 1 M) hJsub hJ4 (fun z j _ => hmarg0 _ _)
    rw [hJcard] at hmain
    refine (measure_mono ?_).trans hmain
    intro h hW hall
    apply hW
    intro x hx
    have hxK : x ∈ cappedConstraint (0 : Space p.d) 1 := by
      obtain ⟨h1, h2⟩ := s20mod_kocc_rad hx
      exact ⟨by linarith, by linarith⟩
    exact hall x hxK
  · -- the vertex shells, almost surely
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro k
    by_cases hs : s20modSiteL p.d j k
    · filter_upwards [hFae j k hs] with h hh' _ hnb
      refine hh' fun hF => hnb ?_
      rw [hbad]
      simp only [hs, ↓reduceIte]
      exact hF
    · exact Filter.Eventually.of_forall fun h hs' => (hs hs').elim

/-! ### Every window at once -/

theorem s20mod_exp_neg_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  rw [show -(k : ℝ) = (k : ℝ) * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le t08ga_exp_neg_one_lt.le k

/-- **The occupation shells on a local event (clause (iv), probabilistic half).** For a
canonical strong rule there is a constant `C ≥ 0` such that for every `ε > 0` some window
`M₀` and some event `F`, measurable for the field on `ann 0 (1/4) (8d)`, of failure probability
`≤ ε`, carry almost surely the shell counts `S20modShells` at every point of the shell
`{9/8 ≤ r ≤ 23/8}`. -/
theorem s20mod_occEvent (p : Parameters) {E : Rule p} (hcan : Canonical p E)
    (hE : Strong p E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann 0 (1 / 4) (8 * p.d))] F ∧
      normLGFLaw p.d Fᶜ ≤ ENNReal.ofReal ε ∧
      ∀ᵐ h ∂normLGFLaw p.d, h ∈ F → ∀ x ∈ s20cKocc p.d,
        S20modShells (E h).toExtMetric C M₀ x := by
  obtain ⟨C, hC, Cc, hCc, hwin⟩ := s20mod_winEvent p (t08ga_localVertexShell p hE.1)
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨bad, hbm, hbP, hbae⟩ := hwin E hcan hE.2.1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * Cc) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨M₀, hM₀n, hM₀s, hM₀2⟩ : ∃ M₀ : ℕ, n ≤ M₀ ∧ Real.sqrt p.d + 1 ≤ M₀ ∧ 2 ≤ M₀ :=
    ⟨n + ⌈Real.sqrt p.d + 1⌉₊ + 2, by omega,
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.sqrt p.d + 1⌉₊ ≤
        n + ⌈Real.sqrt p.d + 1⌉₊ + 2)), by omega⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Set (Distribution p.d),
      W = fun M => {h | S20modWin p.d M {i | h ∈ bad i.1 i.2}} := ⟨_, rfl⟩
  have hWm : ∀ M, MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (ann 0 (1 / 4) (8 * p.d))] (W M) := fun M => by
    rw [hW]
    show MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (ann 0 (1 / 4) (8 * p.d))] {h | S20modWin p.d M {i | h ∈ bad i.1 i.2}}
    exact s20mod_measurableSet_finite_dep (Ω := Distribution p.d) (ι := ℤ × (Fin p.d → ℤ))
      (m := restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann 0 (1 / 4) (8 * p.d)))
      (fun i : ℤ × (Fin p.d → ℤ) => bad i.1 i.2) (fun i => hbm i.1 i.2)
      (s20modI p.d M) (S20modWin p.d M) (s20mod_win_iff M)
  obtain ⟨F, hF⟩ : ∃ F : Set (Distribution p.d), F = ⋂ n : ℕ, W (M₀ + n) := ⟨_, rfl⟩
  refine ⟨M₀, F, by rw [hF]; exact MeasurableSet.iInter fun n => hWm _, ?_, ?_⟩
  · -- the failure probability
    have hsub : Fᶜ ⊆ ⋃ n : ℕ, {h | ¬ S20modWin p.d (M₀ + n) {i | h ∈ bad i.1 i.2}} := by
      intro h hh
      rw [hF, compl_iInter] at hh
      obtain ⟨n, hn⟩ := mem_iUnion.mp hh
      refine mem_iUnion.mpr ⟨n, ?_⟩
      rw [hW] at hn
      exact hn
    have hterm : ∀ n : ℕ, i11Law p {h | ¬ S20modWin p.d (M₀ + n) {i | h ∈ bad i.1 i.2}} ≤
        ENNReal.ofReal (Cc * (1 / 2) ^ M₀ * (1 / 2) ^ n) := by
      intro n
      refine (hbP (M₀ + n) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc, ← pow_add]
      refine mul_le_mul_of_nonneg_left ?_ hCc.le
      exact_mod_cast s20mod_exp_neg_le (M₀ + n)
    have hsum : Summable fun n : ℕ => Cc * (1 / 2 : ℝ) ^ M₀ * (1 / 2) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hpow : (1 / 2 : ℝ) ^ M₀ ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hM₀n
    calc normLGFLaw p.d Fᶜ
        ≤ i11Law p (⋃ n : ℕ, {h | ¬ S20modWin p.d (M₀ + n) {i | h ∈ bad i.1 i.2}}) :=
          measure_mono hsub
      _ ≤ ∑' n, i11Law p {h | ¬ S20modWin p.d (M₀ + n) {i | h ∈ bad i.1 i.2}} :=
          measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal (Cc * (1 / 2) ^ M₀ * (1 / 2) ^ n) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' n, Cc * (1 / 2 : ℝ) ^ M₀ * (1 / 2) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          have h1 : Cc * (1 / 2 : ℝ) ^ M₀ * (1 - 1 / 2)⁻¹ = 2 * Cc * (1 / 2) ^ M₀ := by ring
          rw [h1]
          have h2 : 2 * Cc * (1 / 2 : ℝ) ^ n < ε := by
            rw [lt_div_iff₀ (by positivity)] at hn
            linarith
          nlinarith
  · -- the shell counts, almost surely
    filter_upwards [hbae] with h hh hF' x hx M hM
    obtain ⟨n, rfl⟩ : ∃ n, M = M₀ + n := ⟨M - M₀, by omega⟩
    have hWn : h ∈ W (M₀ + n) := by rw [hF] at hF'; exact mem_iInter.mp hF' n
    rw [hW] at hWn
    have hsmall := s20mod_small (d := p.d) (M := M₀ + n)
      (hM₀s.trans (by exact_mod_cast Nat.le_add_right M₀ n))
    exact (hWn x hx).trans (Nat.mul_le_mul_left 2
      (s20mod_window_le (E h).toExtMetric hx {i | h ∈ bad i.1 i.2} hsmall
        (fun j k hs hT => hh j k hs hT)))

end PositiveQMetric
