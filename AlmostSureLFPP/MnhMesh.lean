import AlmostSureLFPP.MnhCount
import HigherDimLQGMetric.Shell.Defs
import HigherDimLFPP.Exist.Discretize

/-!
# Step J6 (many good scales, field model), part 2: all points of a mesh

* `many_scales`: levels in `ℤ`, any unit `s`, any cube; `p₀` depends on `(δ, A, c, a, b, d)` only, the constant is `201^d`.
* `many_scales_points`: the same for all points `p` of the cube, with the mesh point `near t p` next to `p`.
* `many_scales_nat`: levels in `ℕ`. `J6`: the statement for shells around mesh points in a cube.
* `isLoc_many`, `nullMeasurableSet_many`: the event is local, null-measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (IsWholeSpaceLGF IsNormalizedLGF DistRd gridPts)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Mnh

variable {d : ℕ}

theorem mem_gridPts {t : ℝ} {z : Space d} : z ∈ gridPts t ↔ ∀ i, ∃ k : ℤ, z i = t * k := by
  constructor
  · rintro ⟨k, rfl⟩ i; exact ⟨k i, rfl⟩
  · intro h1; choose k hk using h1; exact ⟨k, by ext i; exact hk i⟩

/-- the mesh points of a cube -/
theorem exists_finset {t ρ : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (w : Space d) : ∃ G : Finset (Space d), (G : Set (Space d)) = gridPts t ∩ cbox w ρ ∧ (G.card : ℝ) ≤ (2 * (ρ / t) + 1) ^ d := by
  classical
  let I : Fin d → Finset ℤ := fun i => Finset.Icc ⌈(w i - ρ) / t⌉ ⌊(w i + ρ) / t⌋
  let f : (Fin d → ℤ) → Space d := fun k => WithLp.toLp 2 fun i => t * (k i : ℝ)
  have hI : ∀ (i : Fin d) (k : ℤ), k ∈ I i ↔ |t * k - w i| ≤ ρ := fun i k => by
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ ht, le_div_iff₀ ht, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨(Fintype.piFinset I).image f, ?_, ?_⟩
  · ext z
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Fintype.mem_piFinset]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, fun i => (hI i _).1 (hk i)⟩
    · rintro ⟨h1, h2⟩
      choose k hk using mem_gridPts.1 h1
      refine ⟨k, fun i => (hI i _).2 (by rw [← hk]; exact h2 i), ?_⟩
      ext i; exact (hk i).symm
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc ∏ i, ((I i).card : ℝ) ≤ ∏ _i : Fin d, (2 * (ρ / t) + 1) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
          have h0 : 0 ≤ ρ / t := div_nonneg hρ ht.le
          rw [Int.card_Icc]
          have h1 := Int.le_ceil ((w i - ρ) / t)
          have h2 := Int.floor_le ((w i + ρ) / t)
          have e : (w i + ρ) / t - (w i - ρ) / t = 2 * (ρ / t) := by ring
          rcases le_total 0 (⌊(w i + ρ) / t⌋ + 1 - ⌈(w i - ρ) / t⌉) with h3 | h3
          · rw [← Int.cast_natCast, Int.toNat_of_nonneg h3]; push_cast; linarith
          · rw [Int.toNat_of_nonpos h3]; push_cast; linarith
      _ = _ := by simp

open Classical in
/-- **J6, general form.** Events `E z j`, `z` in the mesh `s 2^{-m}/100·ℤ^d` of the cube `Q_{sR}(w)`, `j` in a finite set `𝒥 ⊂ ℤ` with `|𝒥| ≥ c m`, local in the shell `{a s2^{-j} < |x-z| < b s2^{-j}}`, each of probability `≥ p₀`.
Then the probability that around some mesh point more than `δ|𝒥|` of them fail is `≤ 201^d (1+R)^d 2^{-Am}`. `p₀` depends on `(d, a, b, δ, A, c)` only. -/
theorem many_scales (hd : 1 ≤ d) {a b δ c : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (hc : 0 < c) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (w : Space d) (s R m : ℝ), 0 < s → 0 ≤ R → 0 ≤ m → ∀ 𝒥 : Finset ℤ, c * m ≤ 𝒥.card → ∀ E : Space d → ℤ → Set Ω,
      (∀ z ∈ gridPts (s * (2 : ℝ) ^ (-m) / 100) ∩ cbox w (s * R), ∀ j ∈ 𝒥, IsLoc P h (lshl z (a * rad s j) (b * rad s j)) (E z j) ∧ ENNReal.ofReal p₀ ≤ P (E z j)) →
      P {ω | ∃ z ∈ gridPts (s * (2 : ℝ) ^ (-m) / 100) ∩ cbox w (s * R), δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E z j).card : ℝ)} ≤
        ENNReal.ofReal (201 ^ d * (1 + R) ^ d * (2 : ℝ) ^ (-(A * m))) := by
  obtain ⟨p₀, h0, h1, H⟩ := count_bound hd ha hab hδ ((max A 0 + d) / c)
  refine ⟨p₀, h0, h1, ?_⟩
  intro Ω _ P _ h hh w s R m hs hR hm 𝒥 h𝒥 E hE
  have h2m : (0 : ℝ) < 2 ^ m := Real.rpow_pos_of_pos two_pos _
  obtain ⟨G, hG, hcard⟩ := exists_finset (t := s * (2 : ℝ) ^ (-m) / 100) (ρ := s * R) (by positivity) (by positivity) w
  have hcard' : (G.card : ℝ) ≤ 201 ^ d * (1 + R) ^ d * (2 : ℝ) ^ ((d : ℝ) * m) := by
    refine hcard.trans ?_
    rw [mul_comm (d : ℝ) m, Real.rpow_mul zero_le_two, Real.rpow_natCast, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have e : s * R / (s * (2 : ℝ) ^ (-m) / 100) = 100 * R * 2 ^ m := by rw [Real.rpow_neg zero_le_two]; field_simp
    have h3 : (1 : ℝ) ≤ 2 ^ m := Real.one_le_rpow one_le_two hm
    rw [e]; nlinarith [mul_nonneg hR h2m.le]
  have hone : ∀ z ∈ G, P {ω | δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E z j).card : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((A + d) * m))) := fun z hz => by
    have hz' : z ∈ gridPts (s * (2 : ℝ) ^ (-m) / 100) ∩ cbox w (s * R) := by rw [← hG]; exact hz
    refine (H P h hh z s hs 𝒥 (E z) (fun j hj => (hE z hz' j hj).1) fun j hj => (hE z hz' j hj).2).trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
    have h3 : 0 ≤ (max A 0 + d) / c := by positivity
    calc (A + d) * m ≤ (max A 0 + d) * m := by gcongr; exact le_max_left _ _
      _ = (max A 0 + d) / c * (c * m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h𝒥 h3
  calc _ ≤ P (⋃ z ∈ G, {ω | δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E z j).card : ℝ)}) := measure_mono fun ω hω => by
        obtain ⟨z, hz, h3⟩ := hω
        rw [← hG] at hz; exact mem_iUnion₂.2 ⟨z, hz, h3⟩
    _ ≤ ∑ z ∈ G, P {ω | δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E z j).card : ℝ)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-((A + d) * m))) := Finset.sum_le_sum hone
    _ = ENNReal.ofReal (G.card * (2 : ℝ) ^ (-((A + d) * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal <| by
        calc (G.card : ℝ) * (2 : ℝ) ^ (-((A + d) * m)) ≤ 201 ^ d * (1 + R) ^ d * (2 : ℝ) ^ ((d : ℝ) * m) * (2 : ℝ) ^ (-((A + d) * m)) := by gcongr
          _ = _ := by rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring

/-! ### All points -/

/-- the point of the mesh `tℤ^d` nearest to `p` -/
def near (t : ℝ) (p : Space d) : Space d := WithLp.toLp 2 fun i => t * (round (p i / t) : ℝ)

theorem near_mem (t : ℝ) (p : Space d) : near t p ∈ gridPts t := ⟨fun i => round (p i / t), rfl⟩

theorem abs_near_sub_le {t : ℝ} (ht : 0 < t) (p : Space d) (i : Fin d) : |near t p i - p i| ≤ t / 2 := by
  have h := abs_sub_round (p i / t)
  have e : p i - near t p i = t * (p i / t - round (p i / t)) := by simp only [near]; field_simp
  rw [abs_sub_comm, e, abs_mul, abs_of_pos ht]
  linarith [mul_le_mul_of_nonneg_left h ht.le]

theorem near_mem_cbox {t : ℝ} (ht : 0 < t) (p : Space d) : near t p ∈ cbox p (t / 2) := abs_near_sub_le ht p

theorem near_mem_mesh {s R m : ℝ} (hs : 0 < s) (hm : 0 ≤ m) {w p : Space d} (hp : p ∈ cbox w (s * R)) :
    near (s * (2 : ℝ) ^ (-m) / 100) p ∈ gridPts (s * (2 : ℝ) ^ (-m) / 100) ∩ cbox w (s * (R + 1)) := by
  refine ⟨near_mem _ _, fun i => ?_⟩
  have h1 := abs_near_sub_le (t := s * (2 : ℝ) ^ (-m) / 100) (by positivity) p i
  have h2 : (2 : ℝ) ^ (-m) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hs.le
  have h4 := abs_sub_le (near (s * (2 : ℝ) ^ (-m) / 100) p i) (p i) (w i)
  have h5 := hp i
  linarith

open Classical in
/-- **J6 around every point** `p` of the cube `Q_{sR}(w)`: the mesh point `z = near (s2^{-m}/100) p` has `|z-p| ≤ s2^{-m}/200` (`near_mem_cbox`), and off probability `201^d (2+R)^d 2^{-Am}` at most `δ|𝒥|` of the events `E z j` fail, for all `p` at once. -/
theorem many_scales_points (hd : 1 ≤ d) {a b δ c : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (hc : 0 < c) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (w : Space d) (s R m : ℝ), 0 < s → 0 ≤ R → 0 ≤ m → ∀ 𝒥 : Finset ℤ, c * m ≤ 𝒥.card → ∀ E : Space d → ℤ → Set Ω,
      (∀ z ∈ gridPts (s * (2 : ℝ) ^ (-m) / 100) ∩ cbox w (s * (R + 1)), ∀ j ∈ 𝒥, IsLoc P h (lshl z (a * rad s j) (b * rad s j)) (E z j) ∧ ENNReal.ofReal p₀ ≤ P (E z j)) →
      P {ω | ¬ ∀ p ∈ cbox w (s * R), ((𝒥.filter fun j => ω ∉ E (near (s * (2 : ℝ) ^ (-m) / 100) p) j).card : ℝ) ≤ δ * 𝒥.card} ≤
        ENNReal.ofReal (201 ^ d * (2 + R) ^ d * (2 : ℝ) ^ (-(A * m))) := by
  obtain ⟨p₀, h0, h1, H⟩ := many_scales hd ha hab hδ hc A
  refine ⟨p₀, h0, h1, fun {Ω _} P _ h hh w s R m hs hR hm 𝒥 h𝒥 E hE => ?_⟩
  have h2 := H P h hh w s (R + 1) m hs (by linarith) hm 𝒥 h𝒥 E hE
  rw [show 1 + (R + 1) = 2 + R by ring] at h2
  refine (measure_mono fun ω hω => ?_).trans h2
  simp only [mem_ofPred_eq, not_forall, not_le] at hω
  obtain ⟨p, hp, hlt⟩ := hω
  exact ⟨_, near_mem_mesh hs hm hp, hlt⟩

/-! ### The event is local -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {U : Set (Space d)}

open Classical in
/-- the good event of `many_scales` is local in every set which contains the shells used -/
theorem isLoc_many {t ρ δ : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (w : Space d) (𝒥 : Finset ℤ) {E : Space d → ℤ → Set Ω} (hE : ∀ z ∈ gridPts t ∩ cbox w ρ, ∀ j ∈ 𝒥, IsLoc P h U (E z j)) :
    IsLoc P h U {ω | ∀ z ∈ gridPts t ∩ cbox w ρ, ((𝒥.filter fun j => ω ∉ E z j).card : ℝ) ≤ δ * 𝒥.card} := by
  obtain ⟨G, hG, -⟩ := exists_finset ht hρ w
  have e : {ω | ∀ z ∈ gridPts t ∩ cbox w ρ, ((𝒥.filter fun j => ω ∉ E z j).card : ℝ) ≤ δ * 𝒥.card} = ⋂ z : {z // z ∈ G}, {ω | ((𝒥.filter fun j => ω ∉ E z j).card : ℝ) ≤ δ * 𝒥.card} := by
    ext ω; rw [← hG]; simp
  rw [e]
  exact isLoc_iInter fun z => isLoc_count 𝒥 (hE z (by rw [← hG]; exact z.2)) fun S => (S.card : ℝ) ≤ δ * 𝒥.card

open Classical in
/-- the bad event of `many_scales` is null-measurable -/
theorem nullMeasurableSet_many (hh : Measurable h) {t ρ δ : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (w : Space d) (𝒥 : Finset ℤ) {V : Space d → ℤ → Set (Space d)} {E : Space d → ℤ → Set Ω}
    (hE : ∀ z ∈ gridPts t ∩ cbox w ρ, ∀ j ∈ 𝒥, IsLoc P h (V z j) (E z j)) : NullMeasurableSet {ω | ∃ z ∈ gridPts t ∩ cbox w ρ, δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E z j).card : ℝ)} P := by
  have h1 := (isLoc_many (δ := δ) ht hρ w 𝒥 fun z hz j hj => (hE z hz j hj).mono (subset_univ _)).compl.nullMeasurableSet hh
  have e : {ω | ∃ z ∈ gridPts t ∩ cbox w ρ, δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E z j).card : ℝ)} = {ω | ∀ z ∈ gridPts t ∩ cbox w ρ, ((𝒥.filter fun j => ω ∉ E z j).card : ℝ) ≤ δ * 𝒥.card}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_le, exists_prop]
  rwa [e]
end

/-! ### Levels in `ℕ`, and the statement J6 -/

theorem rad_natCast (s : ℝ) (j : ℕ) : rad s (j : ℤ) = s * (2⁻¹ : ℝ) ^ j := by rw [rad, zpow_neg, zpow_natCast, inv_pow]
theorem rad_neg_natCast (s : ℝ) (j : ℕ) : rad s (-(j : ℤ)) = s * (2 : ℝ) ^ j := by rw [rad, neg_neg, zpow_natCast]

open Classical in
theorem card_filter_map {Ω : Type*} (𝒥 : Finset ℕ) (E : ℕ → Set Ω) (ω : Ω) :
    ((𝒥.map Nat.castEmbedding : Finset ℤ).filter fun j => ω ∉ E j.toNat).card = (𝒥.filter fun j => ω ∉ E j).card := by
  rw [Finset.filter_map, Finset.card_map]; congr 1

open Classical in
/-- `many_scales` for small scales `s2^{-j}`, `j ∈ 𝒥 ⊂ ℕ` -/
theorem many_scales_nat (hd : 1 ≤ d) {a b δ c : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (hc : 0 < c) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (w : Space d) (s R m : ℝ), 0 < s → 0 ≤ R → 0 ≤ m → ∀ 𝒥 : Finset ℕ, c * m ≤ 𝒥.card → ∀ E : Space d → ℕ → Set Ω,
      (∀ z ∈ gridPts (s * (2 : ℝ) ^ (-m) / 100) ∩ cbox w (s * R), ∀ j ∈ 𝒥,
        IsLoc P h (lshl z (a * (s * (2⁻¹ : ℝ) ^ j)) (b * (s * (2⁻¹ : ℝ) ^ j))) (E z j) ∧ ENNReal.ofReal p₀ ≤ P (E z j)) →
      P {ω | ∃ z ∈ gridPts (s * (2 : ℝ) ^ (-m) / 100) ∩ cbox w (s * R), δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E z j).card : ℝ)} ≤
        ENNReal.ofReal (201 ^ d * (1 + R) ^ d * (2 : ℝ) ^ (-(A * m))) := by
  obtain ⟨p₀, h0, h1, H⟩ := many_scales hd ha hab hδ hc A
  refine ⟨p₀, h0, h1, fun {Ω _} P _ h hh w s R m hs hR hm 𝒥 h𝒥 E hE => ?_⟩
  have h2 := H P h hh w s R m hs hR hm (𝒥.map Nat.castEmbedding) (by rwa [Finset.card_map]) (fun z j => E z j.toNat) fun z hz j hj => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
    have := hE z hz k hk
    simpa only [Nat.castEmbedding_apply, rad_natCast, Int.toNat_natCast] using this
  simpa only [card_filter_map, Finset.card_map] using h2

open Classical in
/-- **J6 (many good scales)**: `h` pinned, shells `{2^{-j}/8 < |x-z| < 8·2^{-j}}`, `𝒥 ⊂ [βn/4, βn] ∩ J₀ℕ`, `|𝒥| ≥ c_*βn`, mesh `2^{-βn}/100·ℤ^d` in `Q_R`, `R ≥ 1`. The conditions `𝒥 ⊂ [βn/4,βn]` and `J₀ ∣ j` are not used (see `many_scales_nat`). -/
theorem J6 (hd : 2 ≤ d) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsNormalizedLGF h P →
      ∀ (β R : ℝ) (J₀ n : ℕ), 0 < β → 1 ≤ R → ∀ 𝒥 : Finset ℕ, (∀ j ∈ 𝒥, β * n / 4 ≤ j ∧ (j : ℝ) ≤ β * n ∧ J₀ ∣ j) → c * (β * n) ≤ 𝒥.card → ∀ E : Space d → ℕ → Set Ω,
      (∀ z ∈ gridPts ((2 : ℝ) ^ (-(β * n)) / 100) ∩ cbox 0 R, ∀ j ∈ 𝒥, IsLoc P h (lshl z ((2⁻¹ : ℝ) ^ j / 8) (8 * (2⁻¹ : ℝ) ^ j)) (E z j) ∧ ENNReal.ofReal p₀ ≤ P (E z j)) →
      P {ω | ∃ z ∈ gridPts ((2 : ℝ) ^ (-(β * n)) / 100) ∩ cbox 0 R, δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E z j).card : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * (β * n)))) := by
  obtain ⟨p₀, h0, h1, H⟩ := many_scales_nat (d := d) (by omega) (a := 1 / 8) (b := 8) (by norm_num) (by norm_num) hδ hc A
  refine ⟨p₀, h0, h1, 402 ^ d, by positivity, fun {Ω _} P _ h hh β R J₀ n hβ hR 𝒥 _ h𝒥 E hE => ?_⟩
  have h2 := H P h hh.1 0 1 R (β * n) one_pos (by linarith) (by positivity) 𝒥 h𝒥 E
  simp only [one_mul] at h2
  refine (h2 fun z hz j hj => by rw [one_div_mul_eq_div]; exact hE z hz j hj).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_pow, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)

end AlmostSureLFPP.Mnh
