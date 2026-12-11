import PositiveQMetric.S10.B2_Vanishing
import PositiveQMetric.S10.B2_Lemma54
import PositiveQMetric.S06.BridgedArms

/-!
# SV-10.4's localized menus: the deterministic geometry

Packet PR-SV-10-B2, round 2. The menu of SV-10.4 (Lemma 5.3 applied to "the fixed slab geometry
covering the two shells of radii `δ/4, δ/2`", text lines 1998–2018) at depth `m`, built from the
meshes of Lemma 5.4 at the finer depth `m + k₀`, `k₀ = 16d` (`s10b2K0`): a datum is a pair of
arms, one near `0` and one near `e₁`, each given by a slab index, a mesh point, a coordinate and
an offset of the grid interval of spacing `2^{-(m+k₀)}/(100d)`. Its network geometry has ambient
the reference cube, centers in `cbox(0,δ/2)` resp. `cbox(e₁,δ/2)` and target boxes of half side
`12·2^{-(m+k₀)}`, hence of Euclidean radius `≤ 2^{-m}` (`C_W = 1`).

The finer depth is what makes `C_W = 1` possible: the arms of Lemma 5.4 at depth `m'` lie within
`2·2^{-m'}` of their mesh point, while §7's tame attachment (Lemma 5.5 in §7 units) handles points
within `2^{-m}` of a center.

* `s10b2MkGeom`, `s10b2MkGeom_spec`, `s10b2MkGeom_isSome`: the geometry of one datum;
* `s10b2Menu`, `s10b2Menu_card`, `s10b2Menu_targetMenuInput`: the menu and §5's
  `S05TargetMenuInput` for it.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The depth shift between the menu and the mesh of Lemma 5.4. -/
def s10b2K0 (d : ℕ) : ℕ := 16 * d

theorem s10b2_K0_bound (hd : 0 < d) : 12 * (d : ℝ) * (2 : ℝ) ^ (-(s10b2K0 d : ℝ)) ≤ 1 := by
  have h1 : 12 * d < 2 ^ (16 * d) := by
    have := Nat.lt_two_pow_self (n := 16 * d)
    omega
  have h2 : (12 * (d : ℝ)) < (2 : ℝ) ^ (s10b2K0 d) := by
    unfold s10b2K0; exact_mod_cast h1
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact h2.le

theorem s10b2_abs_coord_le {x c : Space d} {r : ℝ} (hx : x ∈ cbox c r) (i : Fin d) :
    |x i| ≤ |c i| + r := by
  have h := hx i
  calc |x i| = |(x i - c i) + c i| := by ring_nf
    _ ≤ |x i - c i| + |c i| := abs_add_le _ _
    _ ≤ r + |c i| := by linarith
    _ = |c i| + r := by ring

theorem s10b2_abs_e₁ (hd : 0 < d) (i : Fin d) : |HigherDimLFPP.e₁ d i| ≤ 1 :=
  s10b2_abs_e₁_le hd i

/-- **The network geometry of one localized datum** at mesh scale `r`, if admissible. -/
def s10b2MkGeom (d : ℕ) (δ r : ℝ) (c : Fin 2 → Space d) (j : Fin 2 → Fin d)
    (l rr : Fin 2 → ℝ) : Option (NetworkGeometry d) := by
  classical
  exact if h : 0 < d ∧ 0 < r ∧ 12 * r < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      c 0 ∈ cbox (0 : Space d) (δ / 2) ∧ c 1 ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2) ∧
      (∀ i, l i < rr i) ∧ (∀ i, |l i - c i (j i)| ≤ 3 * r) ∧ (∀ i, |rr i - c i (j i)| ≤ 3 * r) then
    some
      { ambient := HigherDimLFPP.cube d
        ambient_open := HigherDimLFPP.isOpen_cube d
        ambient_convex := HigherDimLFPP.convex_cube d
        ambient_bounded := by rw [HigherDimLFPP.DGZ.cube_eq_obox]; exact isBounded_obox 0 2
        center := c
        halfSide := fun _ => 12 * r
        halfSide_pos := fun _ => by linarith [h.2.1]
        target_subset := fun i z hz => by
          rw [HigherDimLFPP.DGZ.cube_eq_obox]
          intro k
          have h1 := hz k
          have hci : |c i k| ≤ 1 + δ / 2 := by
            fin_cases i
            · have := s10b2_abs_coord_le h.2.2.2.2.2.1 k
              simp only [PiLp.zero_apply, abs_zero, zero_add] at this
              simpa using (this.trans (by linarith [h.2.2.2.1]))
            · have := s10b2_abs_coord_le h.2.2.2.2.2.2.1 k
              have he := s10b2_abs_e₁ h.1 k
              simpa using this.trans (by linarith)
          simp only [PiLp.zero_apply, sub_zero]
          calc |z k| = |(z k - c i k) + c i k| := by ring_nf
            _ ≤ |z k - c i k| + |c i k| := abs_add_le _ _
            _ < 2 := by linarith [h.2.2.1, h.2.2.2.2.1]
        coordinate := j
        left := l
        right := rr
        interval_pos := h.2.2.2.2.2.2.2.1
        left_buffer := fun i => by have := h.2.2.2.2.2.2.2.2.1 i; linarith
        right_buffer := fun i => by have := h.2.2.2.2.2.2.2.2.2 i; linarith }
  else none

theorem s10b2MkGeom_spec {δ r : ℝ} {c : Fin 2 → Space d} {j : Fin 2 → Fin d}
    {l rr : Fin 2 → ℝ} {T : NetworkGeometry d} (hT : s10b2MkGeom d δ r c j l rr = some T) :
    T.ambient = HigherDimLFPP.cube d ∧ T.center = c ∧ (∀ i, T.halfSide i = 12 * r) ∧
      T.coordinate = j ∧ T.left = l ∧ T.right = rr ∧ 0 < r ∧
      c 0 ∈ cbox (0 : Space d) (δ / 2) ∧ c 1 ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2) := by
  classical
  unfold s10b2MkGeom at hT
  split_ifs at hT with h
  cases hT
  exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem s10b2MkGeom_isSome {δ r : ℝ} {c : Fin 2 → Space d} {j : Fin 2 → Fin d}
    {l rr : Fin 2 → ℝ}
    (h : 0 < d ∧ 0 < r ∧ 12 * r < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      c 0 ∈ cbox (0 : Space d) (δ / 2) ∧ c 1 ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2) ∧
      (∀ i, l i < rr i) ∧ (∀ i, |l i - c i (j i)| ≤ 3 * r) ∧ (∀ i, |rr i - c i (j i)| ≤ 3 * r)) :
    ∃ T, s10b2MkGeom d δ r c j l rr = some T := by
  classical
  unfold s10b2MkGeom
  rw [dif_pos h]
  exact ⟨_, rfl⟩

/-! ### The menu -/

/-- Slab indices: side (`false`: about `0`, `true`: about `e₁`), coordinate, sign. -/
abbrev S10b2Slab (d : ℕ) := Bool × Fin d × Bool

/-- The localized menu data: the two slab directions, two mesh points, two coordinates, two
grid offsets. -/
abbrev S10b2Data (d : ℕ) := (Fin d × Bool) × (Fin d × Bool) × Zd d × Zd d × (Fin d × Fin d) × (ℤ × ℤ)

/-- The data set at depth `m` (meshes at depth `m + k₀`). -/
def s10b2DataSet (N : S10b2Slab d → ℕ → ℕ) (m : ℕ) : Finset (S10b2Data d) :=
  (Finset.univ : Finset (Fin d × Bool)) ×ˢ (Finset.univ : Finset (Fin d × Bool)) ×ˢ
    boxF (0 : Zd d) ((Finset.univ : Finset (S10b2Slab d)).sup fun l => N l (m + s10b2K0 d)) ×ˢ
    boxF (0 : Zd d) ((Finset.univ : Finset (S10b2Slab d)).sup fun l => N l (m + s10b2K0 d)) ×ˢ
    (Finset.univ : Finset (Fin d × Fin d)) ×ˢ
    (Finset.Icc (-s06GridW d) (s06GridW d) ×ˢ Finset.Icc (-s06GridW d) (s06GridW d))

/-- The arm centers of a datum. -/
def s10b2Center0 (σ : S10b2Slab d → ℕ → ℝ) (m : ℕ) (e : S10b2Data d) : Space d :=
  latPt (σ (false, e.1.1, e.1.2) (m + s10b2K0 d)) e.2.2.1

def s10b2Center1 (σ : S10b2Slab d → ℕ → ℝ) (m : ℕ) (e : S10b2Data d) : Space d :=
  latPt (σ (true, e.2.1.1, e.2.1.2) (m + s10b2K0 d)) e.2.2.2.1

/-- The network geometry of a datum at depth `m`. -/
def s10b2GeomOf (δ : ℝ) (σ : S10b2Slab d → ℕ → ℝ) (m : ℕ) (e : S10b2Data d) :
    Option (NetworkGeometry d) :=
  let m' := m + s10b2K0 d
  let c0 := s10b2Center0 σ m e
  let c1 := s10b2Center1 σ m e
  let g0 := s06GridIndex m' c0 e.2.2.2.2.1.1 e.2.2.2.2.2.1
  let g1 := s06GridIndex m' c1 e.2.2.2.2.1.2 e.2.2.2.2.2.2
  s10b2MkGeom d δ (rscale m') ![c0, c1] ![e.2.2.2.2.1.1, e.2.2.2.2.1.2]
    ![(g0 : ℝ) * s06GridStep d m', (g1 : ℝ) * s06GridStep d m']
    ![((g0 : ℝ) + 1) * s06GridStep d m', ((g1 : ℝ) + 1) * s06GridStep d m']

/-- **The localized menu of SV-10.4 at depth `m`.** -/
def s10b2Menu (δ : ℝ) (σ : S10b2Slab d → ℕ → ℝ) (N : S10b2Slab d → ℕ → ℕ) (m : ℕ) :
    Finset (NetworkGeometry d) := by
  classical
  exact (s10b2DataSet N m).biUnion fun e => (s10b2GeomOf δ σ m e).toFinset

theorem s10b2Menu_spec {δ : ℝ} {σ : S10b2Slab d → ℕ → ℝ} {N : S10b2Slab d → ℕ → ℕ} {m : ℕ}
    {T : NetworkGeometry d} (hT : T ∈ s10b2Menu δ σ N m) :
    T.ambient = HigherDimLFPP.cube d ∧ (∀ i, T.halfSide i = 12 * rscale (m + s10b2K0 d)) ∧
      T.center 0 ∈ cbox (0 : Space d) (δ / 2) ∧
      T.center 1 ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2) ∧
      T.right 0 - T.left 0 = s06GridStep d (m + s10b2K0 d) ∧
      T.right 1 - T.left 1 = s06GridStep d (m + s10b2K0 d) := by
  classical
  unfold s10b2Menu at hT
  obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp hT
  rw [Option.mem_toFinset] at he
  obtain ⟨hamb, hc, hhalf, -, hl, hr, -, hc0, hc1⟩ := s10b2MkGeom_spec he
  refine ⟨hamb, hhalf, by rw [hc]; exact hc0, by rw [hc]; exact hc1, ?_, ?_⟩
  · rw [hl, hr]; simp; ring
  · rw [hl, hr]; simp; ring

/-- The menu's size bound, `card ≤ A 2^{2dm}`. -/
theorem s10b2Menu_card (hd : 0 < d) {δ : ℝ} {σ : S10b2Slab d → ℕ → ℝ}
    {N : S10b2Slab d → ℕ → ℕ} {Cmesh : S10b2Slab d → ℝ}
    (hC : ∀ l m, ((boxF (0 : Zd d) (N l m)).card : ℝ) ≤ Cmesh l * (2 : ℝ) ^ (d * m))
    (hCpos : ∀ l, 0 < Cmesh l) (m : ℕ) :
    ((s10b2Menu δ σ N m).card : ℝ) ≤
      ((2 * d) ^ 2 * ((∑ l, Cmesh l) * (2 : ℝ) ^ (d * s10b2K0 d)) ^ 2 * d ^ 2 *
        (2 * s06GridW d + 1) ^ 2 : ℝ) * (2 : ℝ) ^ (2 * d * m) := by
  classical
  haveI : Nonempty (S10b2Slab d) := ⟨(true, ⟨0, hd⟩, true)⟩
  have h1 : (s10b2Menu δ σ N m).card ≤ (s10b2DataSet N m).card := by
    unfold s10b2Menu
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ e ∈ s10b2DataSet N m, (s10b2GeomOf δ σ m e).toFinset.card
        ≤ ∑ _e ∈ s10b2DataSet N m, 1 := Finset.sum_le_sum fun e _ => by
          cases (s10b2GeomOf δ σ m e) <;> simp
      _ = _ := by simp
  obtain ⟨lstar, -, hlstar⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (S10b2Slab d))
    Finset.univ_nonempty (fun l => N l (m + s10b2K0 d))
  have hbox : ((boxF (0 : Zd d) ((Finset.univ : Finset (S10b2Slab d)).sup
      fun l => N l (m + s10b2K0 d))).card : ℝ) ≤
      ((∑ l, Cmesh l) * (2 : ℝ) ^ (d * s10b2K0 d)) * (2 : ℝ) ^ (d * m) := by
    rw [hlstar]
    refine (hC lstar _).trans ?_
    have hs : Cmesh lstar ≤ ∑ l, Cmesh l :=
      Finset.single_le_sum (fun l _ => (hCpos l).le) (Finset.mem_univ lstar)
    have he : (2 : ℝ) ^ (d * (m + s10b2K0 d)) = (2 : ℝ) ^ (d * s10b2K0 d) * (2 : ℝ) ^ (d * m) := by
      rw [← pow_add]; ring_nf
    rw [he, ← mul_assoc]
    gcongr
  have hW : (0 : ℤ) ≤ 2 * s06GridW d + 1 := by unfold s06GridW; positivity
  have hIcc : ((Finset.Icc (-s06GridW d) (s06GridW d)).card : ℝ) = 2 * s06GridW d + 1 := by
    rw [Int.card_Icc]
    have : (s06GridW d + 1 - -s06GridW d) = 2 * s06GridW d + 1 := by ring
    rw [this]
    have h := Int.toNat_of_nonneg hW
    exact_mod_cast h
  have hdata : ((s10b2DataSet N m).card : ℝ) =
      (2 * d) ^ 2 * ((boxF (0 : Zd d) ((Finset.univ : Finset (S10b2Slab d)).sup
        fun l => N l (m + s10b2K0 d))).card : ℝ) ^ 2 * (d ^ 2 * (2 * s06GridW d + 1) ^ 2) := by
    unfold s10b2DataSet
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    rw [hIcc]
    ring
  rw [← Nat.cast_le (α := ℝ)] at h1
  refine h1.trans ?_
  rw [hdata]
  have hb0 : (0 : ℝ) ≤ ((boxF (0 : Zd d) ((Finset.univ : Finset (S10b2Slab d)).sup
      fun l => N l (m + s10b2K0 d))).card : ℝ) := Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ hb0 hbox 2
  have hpow : ((2 : ℝ) ^ (d * m)) ^ 2 = (2 : ℝ) ^ (2 * d * m) := by
    rw [← pow_mul]; ring_nf
  have hW' : (0 : ℝ) ≤ (2 * s06GridW d + 1 : ℤ) := by exact_mod_cast hW
  calc (2 * d) ^ 2 * ((boxF (0 : Zd d) ((Finset.univ : Finset (S10b2Slab d)).sup
        fun l => N l (m + s10b2K0 d))).card : ℝ) ^ 2 * (d ^ 2 * (2 * s06GridW d + 1) ^ 2)
      ≤ (2 * d) ^ 2 * (((∑ l, Cmesh l) * (2 : ℝ) ^ (d * s10b2K0 d)) * (2 : ℝ) ^ (d * m)) ^ 2 *
          (d ^ 2 * (2 * s06GridW d + 1) ^ 2) := by gcongr
    _ = _ := by rw [mul_pow _ ((2 : ℝ) ^ (d * m)), hpow]; push_cast; ring

/-- **`S05TargetMenuInput` for the localized menu**: ambient the reference cube, working region
`cbox(0,δ/2) ∪ cbox(e₁,δ/2)`, target radius `2^{-m}` (`C_W = 1`), intervals
`2^{-k₀}/(100d) · 2^{-m}`. -/
theorem s10b2Menu_targetMenuInput (hd : 0 < d) {δ : ℝ} {σ : S10b2Slab d → ℕ → ℝ}
    {N : S10b2Slab d → ℕ → ℕ} {Cmesh : S10b2Slab d → ℝ}
    (hC : ∀ l m, ((boxF (0 : Zd d) (N l m)).card : ℝ) ≤ Cmesh l * (2 : ℝ) ^ (d * m))
    (hCpos : ∀ l, 0 < Cmesh l) :
    S05TargetMenuInput (HigherDimLFPP.cube d)
      (cbox (0 : Space d) (δ / 2) ∪ cbox (HigherDimLFPP.e₁ d) (δ / 2)) (s10b2Menu δ σ N)
      ((2 * d) ^ 2 * ((∑ l, Cmesh l) * (2 : ℝ) ^ (d * s10b2K0 d)) ^ 2 * d ^ 2 *
        (2 * s06GridW d + 1) ^ 2) 1
      ((2 : ℝ) ^ (-(s10b2K0 d : ℝ)) / (100 * d)) := by
  haveI : Nonempty (S10b2Slab d) := ⟨(true, ⟨0, hd⟩, true)⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hW : (0 : ℝ) < (2 * s06GridW d + 1 : ℤ) := by
    have : (0 : ℤ) < 2 * s06GridW d + 1 := by unfold s06GridW; positivity
    exact_mod_cast this
  have hCs : 0 < ∑ l, Cmesh l := Finset.sum_pos (fun l _ => hCpos l) Finset.univ_nonempty
  refine ⟨by push_cast at hW ⊢; positivity, fun m => ⟨s10b2Menu_card hd hC hCpos m, ?_⟩⟩
  intro T hT
  obtain ⟨hamb, hhalf, hc0, hc1, hw0, hw1⟩ := s10b2Menu_spec hT
  have hrm : rscale (m + s10b2K0 d) = (2 : ℝ) ^ (-(s10b2K0 d : ℝ)) * (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [s06_rscale_eq, ← Real.rpow_add (by norm_num)]
    push_cast; ring_nf
  have hK := s10b2_K0_bound hd
  refine ⟨hamb, fun i => ?_, fun i x hx => ?_, fun i => ?_⟩
  · fin_cases i
    · exact Or.inl hc0
    · exact Or.inr hc1
  · have hx' : x ∈ HigherDimLFPP.Osc.box (T.center i) (12 * rscale (m + s10b2K0 d)) := by
      rw [← hhalf i]; exact hx
    refine (s06_norm_sub_le_of_box (by have := rscale_pos (m + s10b2K0 d); positivity) hx').trans ?_
    rw [hrm, one_mul]
    have h2m : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
    calc (d : ℝ) * (12 * ((2 : ℝ) ^ (-(s10b2K0 d : ℝ)) * (2 : ℝ) ^ (-(m : ℝ))))
        = (12 * (d : ℝ) * (2 : ℝ) ^ (-(s10b2K0 d : ℝ))) * (2 : ℝ) ^ (-(m : ℝ)) := by ring
      _ ≤ 1 * (2 : ℝ) ^ (-(m : ℝ)) := by gcongr
      _ = _ := one_mul _
  · have hstep : s06GridStep d (m + s10b2K0 d) =
        (2 : ℝ) ^ (-(s10b2K0 d : ℝ)) / (100 * d) * (2 : ℝ) ^ (-(m : ℝ)) := by
      unfold s06GridStep; rw [hrm]; ring
    fin_cases i
    · simp only [Fin.zero_eta]; rw [hw0, hstep]
    · simp only [Fin.mk_one]; rw [hw1, hstep]

end PositiveQMetric
