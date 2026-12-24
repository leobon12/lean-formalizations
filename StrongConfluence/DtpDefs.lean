import StrongConfluence.SpnTkt
import StrongConfluence.AttShell

/-!
# Template paths: the definitions

The template is `z + r ·`, any center `z`, any scale `r > 0`; `D` is in the class `Tkt.Reg`, `U` is the
domain, and the metric is `E = D_U = Tkt.inMet D U` (`U = univ`: `E = D`; for `w·D` take
`D := weylMet D₀ w`, which is again in `Tkt.Reg`).

* `Witness D U C z r P L`: a `C`-quasigeodesic of `D_U`, parametrized by length, both ends off `B_{4r}(z)`;
* `trace D U C z r`: the set `𝒯` of points on quasigeodesics;
* `VisitBound D U C z r s A V`: a bound for the visits of quasigeodesics;
* `Nested D r K c m x`: around `x` there are at least `c m` nested successful shells
  `g_j + r 2^{-j} A(1,2)`, `m ≤ j ≤ 2m`, with constant `K` and `|g_j - x| ≤ r 2^{-j} / 100`.
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric NonposCharge HigherDimLFPP.DGZ
open NonposCharge.Proofs (supD supD_le_iff supD_lt_iff supD_nonneg)
open scoped ENNReal

namespace StrongConfluence.Dtp

variable {d : ℕ}

/-- A `C`-quasigeodesic of `D_U`, parametrized by length, with both ends outside `B_{4r}(z)`. -/
structure Witness (D : ExtMetric (Space d)) (U : Set (Space d)) (C : ℝ) (z : Space d) (r : ℝ)
    (P : ℝ → Space d) (L : ℝ) : Prop where
  arc : Tkt.IsArc D U P L
  quasi : Tkt.IsQuasi (Tkt.inMet D U) C P 0 L
  left : P 0 ∉ obox z (r * 4)
  right : P L ∉ obox z (r * 4)

/-- The set `𝒯`: the points of `B̄_r(z)` on such quasigeodesics. -/
def trace (D : ExtMetric (Space d)) (U : Set (Space d)) (C : ℝ) (z : Space d) (r : ℝ) :
    Set (Space d) :=
  {x | x ∈ cbox z r ∧ ∃ (P : ℝ → Space d) (L : ℝ), Witness D U C z r P L ∧ ∃ t ∈ Icc 0 L, P t = x}

/-- **The visit bound** in the template `z + r ·` with the unit `s`:
`span_P (B̄_{3r}(z)) ≤ s A` for all witnesses, and `diam_E 𝒯 ≤ s V`. -/
structure VisitBound (D : ExtMetric (Space d)) (U : Set (Space d)) (C : ℝ) (z : Space d)
    (r s A V : ℝ) : Prop where
  span : ∀ (P : ℝ → Space d) (L : ℝ), Witness D U C z r P L →
    S15.visitSpan P L (cbox z (r * 3)) ≤ s * A
  diam : ∀ x ∈ trace D U C z r, ∀ y ∈ trace D U C z r,
    Tkt.inMet D U (x, y) ≤ ENNReal.ofReal (s * V)

/-- At stage `m` the point `x` has at least `c m` nested successful shells of radii
`r 2^{-j}, r 2^{1-j}`, `m ≤ j ≤ 2m`, constant `K`, centers within `r 2^{-j} / 100` of `x`. -/
def Nested (D : ExtMetric (Space d)) (r K c : ℝ) (m : ℕ) (x : Space d) : Prop :=
  ∃ (J : Finset ℕ) (g : ℕ → Space d), J ⊆ Finset.Icc m (2 * m) ∧ c * m ≤ J.card ∧
    (∀ j ∈ J, supD (g j) x ≤ r * (1 / 2) ^ j / 100 ∧ Tkt.ShSucc D (g j) (r * (1 / 2) ^ j) 1 2 K) ∧
    ∀ i ∈ J, ∀ j ∈ J, i < j →
      cbox (g j) (r * (1 / 2) ^ j * 2) ⊆ cbox (g i) (r * (1 / 2) ^ i * 1)

/-! ### Cubes with different centers -/

lemma abs_sub_le_supD (z x : Space d) (i : Fin d) : |x i - z i| ≤ supD z x :=
  norm_le_pi_norm (fun i => x i - z i) i

lemma supD_comm (z x : Space d) : supD z x = supD x z := by
  rw [supD, supD, ← norm_neg]
  congr 1; funext i; simp

lemma cbox_subset_cbox {z x : Space d} {ρ ρ' : ℝ} (h : supD z x + ρ ≤ ρ') :
    cbox x ρ ⊆ cbox z ρ' := fun y hy i => by
  have h1 := abs_sub_le_supD z x i
  have h2 := abs_sub_le (y i) (x i) (z i)
  have h3 : |y i - x i| ≤ ρ := hy i
  show |y i - z i| ≤ ρ'
  linarith

lemma obox_subset_obox {z x : Space d} {ρ ρ' : ℝ} (h : supD z x + ρ ≤ ρ') :
    obox x ρ ⊆ obox z ρ' := fun y hy i => by
  have h1 := abs_sub_le_supD z x i
  have h2 := abs_sub_le (y i) (x i) (z i)
  have h3 : |y i - x i| < ρ := hy i
  show |y i - z i| < ρ'
  linarith

/-! ### Where the nested shells come from -/

lemma pow_half_le {i j : ℕ} (h : i ≤ j) : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma pow_half_lt {i j : ℕ} (h : i < j) : (1 / 2 : ℝ) ^ j * 2 ≤ (1 / 2) ^ i := by
  have := pow_half_le (Nat.succ_le_of_lt h)
  rw [pow_succ] at this
  linarith

lemma Nested.mono {D : ExtMetric (Space d)} {r K K' c c' : ℝ} {m : ℕ} {x : Space d}
    (h : Nested D r K c m x) (hK : K ≤ K') (hc : c' ≤ c) : Nested D r K' c' m x := by
  obtain ⟨J, g, h1, h2, h3, h4⟩ := h
  exact ⟨J, g, h1, (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)).trans h2,
    fun j hj => ⟨(h3 j hj).1, Tkt.Succ.mono (h3 j hj).2 hK⟩, h4⟩

/-- Shells with one center `g` near `x` are nested. -/
theorem nested_of_center {D : ExtMetric (Space d)} {r K c : ℝ} (hr : 0 ≤ r) {m : ℕ}
    {x g : Space d} (hg : supD g x ≤ r * (1 / 2) ^ (2 * m) / 100) {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc m (2 * m)) (hc : c * m ≤ J.card)
    (hS : ∀ j ∈ J, Tkt.ShSucc D g (r * (1 / 2) ^ j) 1 2 K) : Nested D r K c m x := by
  refine ⟨J, fun _ => g, hJ, hc, fun j hj => ⟨hg.trans ?_, hS j hj⟩, fun i _ j _ hij => ?_⟩
  · have := mul_le_mul_of_nonneg_left (pow_half_le (Finset.mem_Icc.1 (hJ hj)).2) hr
    linarith
  · refine Nrm.cbox_mono g ?_
    have := mul_le_mul_of_nonneg_left (pow_half_lt hij) hr
    linarith

/-- **The grid form.**  Every point `z + r 2^{-2m}/100 · k`, `k ∈ ℤ^d`, of `B_{2r}(z)` has
at least `c m` successful shells of radii `r 2^{-j}, r 2^{1-j}`, `m ≤ j ≤ 2m`.  Then every `x` in
`B_{3r/2}(z)` has them, around a nearest grid point. -/
theorem nested_of_grid {D : ExtMetric (Space d)} {z : Space d} {r K c : ℝ} (hr : 0 < r) {m : ℕ}
    (h : ∀ k : Fin d → ℤ, ∀ g : Space d, (∀ i, g i = z i + r * (1 / 2) ^ (2 * m) / 100 * k i) →
      g ∈ obox z (r * 2) → ∃ J : Finset ℕ, J ⊆ Finset.Icc m (2 * m) ∧ c * m ≤ J.card ∧
        ∀ j ∈ J, Tkt.ShSucc D g (r * (1 / 2) ^ j) 1 2 K)
    {x : Space d} (hx : x ∈ obox z (r * (3 / 2))) : Nested D r K c m x := by
  set ε : ℝ := r * (1 / 2) ^ (2 * m) / 100
  have hε : 0 < ε := by positivity
  have hεr : ε ≤ r / 100 := by
    have := mul_le_mul_of_nonneg_left (pow_half_le (Nat.zero_le (2 * m))) hr.le
    rw [pow_zero] at this
    show r * (1 / 2) ^ (2 * m) / 100 ≤ r / 100
    linarith
  set k : Fin d → ℤ := fun i => round ((x i - z i) / ε)
  set g : Space d := WithLp.toLp 2 fun i => z i + ε * k i
  have hgx : ∀ i, |x i - g i| ≤ ε := fun i => by
    have h1 := abs_sub_round ((x i - z i) / ε)
    have h2 : x i - g i = ε * ((x i - z i) / ε - round ((x i - z i) / ε)) := by
      show x i - (z i + ε * (round ((x i - z i) / ε) : ℝ)) = _
      field_simp; ring
    rw [h2, abs_mul, abs_of_pos hε]
    have := mul_le_mul_of_nonneg_left h1 hε.le
    linarith
  obtain ⟨J, hJ, hc, hS⟩ := h k g (fun i => rfl) fun i => by
    have h1 : |x i - z i| < r * (3 / 2) := hx i
    have h2 := abs_sub_le (g i) (x i) (z i)
    rw [abs_sub_comm (g i) (x i)] at h2
    show |g i - z i| < r * 2
    linarith [hgx i]
  exact nested_of_center hr.le ((supD_le_iff hε.le).2 hgx) hJ hc hS

/-- **The form of the successful shells, part (c)**: the centers depend on the scale.  Shells of neighbouring scales are then not
nested; the even or the odd scales are, and one of the two classes has half of the shells. -/
theorem nested_of_scales {D : ExtMetric (Space d)} {r K c : ℝ} (hr : 0 ≤ r) {m : ℕ} {x : Space d}
    {J : Finset ℕ} {g : ℕ → Space d} (hJ : J ⊆ Finset.Icc m (2 * m)) (hc : c * m ≤ J.card)
    (hS : ∀ j ∈ J, supD (g j) x ≤ r * (1 / 2) ^ j / 100 ∧
      Tkt.ShSucc D (g j) (r * (1 / 2) ^ j) 1 2 K) : Nested D r K (c / 2) m x := by
  have key : ∀ I ⊆ J, (∀ i ∈ I, ∀ j ∈ I, i < j → i + 2 ≤ j) → (J.card : ℝ) / 2 ≤ I.card →
      Nested D r K (c / 2) m x := fun I hI hsep hcard => by
    refine ⟨I, g, hI.trans hJ, by linarith, fun j hj => hS j (hI hj), fun i hi j hj hij => ?_⟩
    refine cbox_subset_cbox ?_
    have h1 := (hS i (hI hi)).1
    have h2 := (hS j (hI hj)).1
    have h3 := Att.supD_triangle (g i) x (g j)
    rw [supD_comm x (g j)] at h3
    have h4 := mul_le_mul_of_nonneg_left (pow_half_le (hsep i hi j hj hij)) hr
    rw [pow_add] at h4
    have h5 : 0 ≤ r * (1 / 2) ^ i := by positivity
    linarith
  have hsum := Finset.card_filter_add_card_filter_not (s := J) (fun j => Even j)
  have hsum' : ((J.filter fun j => Even j).card : ℝ) + (J.filter fun j => ¬ Even j).card = J.card := by
    exact_mod_cast hsum
  rcases le_total ((J.filter fun j => ¬ Even j).card : ℝ) (J.filter fun j => Even j).card with h | h
  · refine key (J.filter fun j => Even j) (Finset.filter_subset _ _) (fun i hi j hj hij => ?_)
      (by linarith)
    obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hj).2
    omega
  · refine key (J.filter fun j => ¬ Even j) (Finset.filter_subset _ _) (fun i hi j hj hij => ?_)
      (by linarith)
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hi).2
    obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hj).2
    omega

end StrongConfluence.Dtp
