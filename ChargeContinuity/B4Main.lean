import ChargeContinuity.B4Det
import ChargeContinuity.B4Tail

/-!
# Routes around bad clusters (paper, pages 8, 9)

* **`routes`**: `O k`, `E k` random sets of sites of level `k` (open, eligible) of finite range `r`, every site fails to be eligible with probability `≤ thr d r`. At each level `k`, off a measurable event of probability `≤ C exp(d(n+3)k - k²)`, the conclusion `Routed` holds for the region `{|x|_∞ ≤ B(k+1)^n}`. `C`, `Λ` depend on `d`, `ℓ`, `a`, `A`, `B`, `n` only, not on the range `r`, the labelings, the probability space or `k`.
* The representatives of `x` are ALL main sites `mainSites (E k ω) (side … k)` near `x`. An eligible site near `x` which is not a main site can be enclosed by a bad cluster, and then no route leads to it (`no_route_of_enclosed`).
* `nullMeasurableSet_mainSites`: "`v` is a main site" is null-measurable.
-/

set_option autoImplicit false
open MeasureTheory Relation HigherDimLFPP.Perc StrongConfluence
open PositiveQMetric (Space)
open scoped ENNReal

namespace ChargeContinuity.B4

variable {d : ℕ}

/-- the bound `|a_i| ≤ siz a` -/
def siz (a : Zd d) : ℝ := ∑ i, |(a i : ℝ)|

theorem le_siz (a : Zd d) (i : Fin d) : |(a i : ℝ)| ≤ siz a := Finset.single_le_sum (f := fun i => |(a i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem siz_nonneg (a : Zd d) : 0 ≤ siz a := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **the testing box** of level `j` has the sites `|i|_∞ ≤ side ℓ a A B n j` -/
noncomputable def side (ℓ : ℝ) (a : Zd d) (A B : ℝ) (n j : ℕ) : ℕ := ⌈2 ^ j / ℓ * (B * ((j : ℝ) + 1) ^ n + Rad ℓ (siz a) A * ((j : ℝ) + 1) ^ 2)⌉₊

/-- **the region** of level `k`: the cube `|x|_∞ ≤ B (k+1)^n`; a fixed cube is the case `n = 0` -/
def reg (d : ℕ) (B : ℝ) (n k : ℕ) : Set (Space d) := {x | ∀ i, |x i| ≤ B * ((k : ℝ) + 1) ^ n}

theorem rad_nonneg {ℓ α A : ℝ} (hℓ : 0 < ℓ) (hα : 0 ≤ α) (hA : 0 ≤ A) : 0 ≤ Rad ℓ α A := by unfold Rad; positivity

theorem le_side {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Zd d) (A B : ℝ) (n j : ℕ) : B * ((j : ℝ) + 1) ^ n + Rad ℓ (siz a) A * ((j : ℝ) + 1) ^ 2 ≤ ℓ * 2⁻¹ ^ j * side ℓ a A B n j := by
  have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 ^ j / ℓ * (B * ((j : ℝ) + 1) ^ n + Rad ℓ (siz a) A * ((j : ℝ) + 1) ^ 2))) (by positivity : 0 ≤ ℓ * (2⁻¹ : ℝ) ^ j)
  refine le_trans (le_of_eq ?_) h1
  have h2 : (2⁻¹ : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  have h3 : ℓ * 2⁻¹ ^ j * (2 ^ j / ℓ) = 1 := by rw [mul_div_assoc', div_eq_one_iff_eq hℓ.ne', mul_assoc, h2, mul_one]
  rw [← mul_assoc, h3, one_mul]

theorem card_box_le {ℓ A B : ℝ} (hℓ : 0 < ℓ) (a : Zd d) (hA : 0 ≤ A) (hB : 0 ≤ B) (n j : ℕ) :
    ((boxF (0 : Zd d) (side ℓ a A B n j)).card : ℝ) ≤ (2 * (B + Rad ℓ (siz a) A) / ℓ + 3) ^ d * Real.exp (d * (n + 3) * j) := by
  have hR := rad_nonneg hℓ (siz_nonneg a) hA
  set R := Rad ℓ (siz a) A
  have hj := Nat.cast_nonneg (α := ℝ) j
  have h1 : (j : ℝ) + 1 ≤ Real.exp j := Real.add_one_le_exp _
  have h2 : (2 : ℝ) ^ j ≤ Real.exp j := by
    rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) j
  have h3 : ((j : ℝ) + 1) ^ n ≤ Real.exp ((n + 2) * j) := (pow_le_pow_left₀ (by positivity) h1 n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by nlinarith))
  have h4 : ((j : ℝ) + 1) ^ 2 ≤ Real.exp ((n + 2) * j) := (pow_le_pow_left₀ (by positivity) h1 2).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hj]))
  have h5 : Real.exp ((n + 3) * j) = Real.exp j * Real.exp ((n + 2) * j) := by rw [← Real.exp_add]; congr 1; ring
  have h6 : 1 ≤ Real.exp ((n + 3) * j) := Real.one_le_exp (by positivity)
  have h7 : 2 ^ j / ℓ * (B * ((j : ℝ) + 1) ^ n + R * ((j : ℝ) + 1) ^ 2) ≤ (B + R) / ℓ * Real.exp ((n + 3) * j) := by
    calc 2 ^ j / ℓ * (B * ((j : ℝ) + 1) ^ n + R * ((j : ℝ) + 1) ^ 2) ≤ Real.exp j / ℓ * (B * Real.exp ((n + 2) * j) + R * Real.exp ((n + 2) * j)) := by gcongr
      _ = (B + R) / ℓ * Real.exp ((n + 3) * j) := by rw [h5]; ring
  have h8 : (side ℓ a A B n j : ℝ) ≤ (B + R) / ℓ * Real.exp ((n + 3) * j) + 1 := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have h9 : 2 * (side ℓ a A B n j : ℝ) + 1 ≤ (2 * (B + R) / ℓ + 3) * Real.exp ((n + 3) * j) := by
    have : (2 * (B + R) / ℓ + 3) * Real.exp ((n + 3) * j) = 2 * ((B + R) / ℓ * Real.exp ((n + 3) * j)) + 3 * Real.exp ((n + 3) * j) := by ring
    linarith
  rw [card_boxF]; push_cast
  refine (pow_le_pow_left₀ (by positivity) h9 d).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- the constant of the probability -/
noncomputable def Cpr (ℓ : ℝ) (a : Zd d) (A B : ℝ) (n : ℕ) : ℝ := (2 * (B + Rad ℓ (siz a) A) / ℓ + 3) ^ d * (2 + Real.exp (d * (n + 3)))

theorem prob_arith (d n k : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    Q * Real.exp (d * (n + 3) * k) * Real.exp (-(((k ^ 2 : ℕ) : ℝ) + 1)) + Q * Real.exp (d * (n + 3) * k) * Real.exp (-(((k ^ 2 : ℕ) : ℝ) + 1)) + Q * Real.exp (d * (n + 3) * (k + 1 : ℕ)) * Real.exp (-((((k + 1) ^ 2 : ℕ) : ℝ) + 1)) ≤
      Q * (2 + Real.exp (d * (n + 3))) * Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2) := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have h1 : Real.exp (d * (n + 3) * k) * Real.exp (-(((k ^ 2 : ℕ) : ℝ) + 1)) ≤ Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h2 : Real.exp (d * (n + 3) * (k + 1 : ℕ)) * Real.exp (-((((k + 1) ^ 2 : ℕ) : ℝ) + 1)) ≤ Real.exp (d * (n + 3)) * Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h1 hQ
  have h4 := mul_le_mul_of_nonneg_left h2 hQ
  linarith

/-- **`StB4` (routes around bad clusters).** -/
theorem routes (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Zd d) {A B : ℝ} (hA : d * ℓ ≤ A) (hB : 0 ≤ B) (n : ℕ) : ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {O E : ℕ → Ω → Set (Zd d)}, (∀ k ω, E k ω ⊆ O k ω) →
      (∀ k ω, ∀ z ∈ E k ω, child a z ∈ O (k + 1) ω ∧ ∀ w, LAdj (child a z) w → w ∈ O (k + 1) ω) →
      (∀ k, ProductBound P (fun z => {ω | z ∉ O k ω}) r) → (∀ k, ProductBound P (fun z => {ω | z ∉ E k ω}) r) → (∀ k z, P {ω | z ∉ E k ω} ≤ thr d r) →
      ∀ k : ℕ, ∃ N, MeasurableSet N ∧ P N ≤ ENNReal.ofReal (C * Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2)) ∧
        ∀ ω ∉ N, Routed ℓ a (fun j => O j ω) (fun j => E j ω) (fun j => mainSites (E j ω) (side ℓ a A B n j)) (reg d B n k) A Λ k := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hα := siz_nonneg a
  have hR := rad_nonneg hℓ hα hA0.le
  refine ⟨Cpr ℓ a A B n, Lam d ℓ (siz a) A, by unfold Cpr; positivity, by unfold Lam; positivity, ?_⟩
  intro Ω _ P _ r O E hEO hch iO iE hp k
  have hpO : ∀ k z, P {ω | z ∉ O k ω} ≤ thr d r := fun k z => (measure_mono fun ω (h : z ∉ O k ω) h' => h (hEO k ω h')).trans (hp k z)
  set M := side ℓ a A B n
  set Q := (2 * (B + Rad ℓ (siz a) A) / ℓ + 3) ^ d with hQ
  have hQ0 : 0 ≤ Q := by positivity
  let T : ∀ (F : ℕ → Ω → Set (Zd d)) (j m : ℕ), Set Ω := fun F j m => {ω | ¬ Lat.ClusterBound (ext (F j ω) (M j)) m}
  have hT : ∀ {F : ℕ → Ω → Set (Zd d)}, (∀ k, ProductBound P (fun z => {ω | z ∉ F k ω}) r) → (∀ k z, P {ω | z ∉ F k ω} ≤ thr d r) → ∀ j m, P (T F j m) ≤ ENNReal.ofReal (Q * Real.exp (d * (n + 3) * j) * Real.exp (-((m : ℝ) + 1))) := fun hF hpF j m =>
    (clusterBound_tail (hF j) (hpF j) (boxF 0 (M j)) m).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_box_le hℓ a hA0.le hB n j) (Real.exp_pos _).le))
  refine ⟨toMeasurable P (T E k (k ^ 2) ∪ T O k (k ^ 2) ∪ T O (k + 1) ((k + 1) ^ 2)), measurableSet_toMeasurable _ _, ?_, fun ω hω => ?_⟩
  · rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add (hT iE hp k _) (hT iO hpO k _))) (hT iO hpO (k + 1) _)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (prob_arith d n k hQ0)
  · have h1 : ω ∉ T E k (k ^ 2) ∪ T O k (k ^ 2) ∪ T O (k + 1) ((k + 1) ^ 2) := fun h => hω (subset_toMeasurable P _ h)
    simp only [Set.mem_union, not_or, T, Set.mem_ofPred_eq, not_not] at h1
    have hh : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hK : 0 ≤ Rad ℓ (siz a) A * ((k : ℝ) + 1) ^ 2 := by positivity
    have h2 : B * ((k : ℝ) + 1) ^ n + Rad ℓ (siz a) A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k ≤ B * ((k : ℝ) + 1) ^ n + Rad ℓ (siz a) A * ((k : ℝ) + 1) ^ 2 := by linarith [mul_le_of_le_one_right hK hh]
    refine routed_of_clusterBound (M := M) hd hℓ hA (le_siz a) (fun j => hEO j ω) (hch k ω) (fun x hx => hx) (h2.trans (le_side hℓ a A B n k)) (h2.trans (le_trans ?_ (le_side hℓ a A B n (k + 1)))) h1.1.1 h1.1.2 h1.2
    have hk : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    gcongr

/-! ### Main sites -/

/-- `mainSites F M` depends only on the labels in the box -/
theorem mainSites_inter (F : Set (Zd d)) (M : ℕ) : mainSites (F ∩ (boxF (0 : Zd d) M : Set (Zd d))) M = mainSites F M := by
  have h : ext (F ∩ (boxF (0 : Zd d) M : Set (Zd d))) M = ext F M := by
    ext z; simp only [ext, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  rw [mainSites, h, mainSites]

/-- **"`v` is a main site" is null-measurable.** -/
theorem nullMeasurableSet_mainSites {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Set (Zd d)} (hF : ∀ z, NullMeasurableSet {ω | z ∈ F ω} P) (M : ℕ) (v : Zd d) : NullMeasurableSet {ω | v ∈ mainSites (F ω) M} P :=
  nullMeasurableSet_of_inter hF (boxF 0 M) (fun S => v ∈ mainSites S M) fun S => by rw [mainSites_inter]

/-- **Why representatives must be main sites**: from a site whose nearest neighbours are all closed no open path leads to another site. -/
theorem no_route_of_enclosed {O : Set (Zd d)} {v w : Zd d} (hv : ∀ z, LAdj v z → z ∉ O) (hvw : v ≠ w) {γ : List (Zd d)} : ¬ OpenPath O v w γ := by
  rintro ⟨h1, h2, h3, -, h5⟩
  match γ, h1, h2, h3, h5 with
  | [], _, h2, _, _ => simp at h2
  | [y], _, h2, h3, _ =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h2 h3
    exact hvw (h2.symm.trans h3)
  | y :: z :: l, h1, h2, _, h5 =>
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst h2
    exact hv z (List.isChain_cons_cons.1 h1).1 (h5 z (by simp))

end ChargeContinuity.B4
