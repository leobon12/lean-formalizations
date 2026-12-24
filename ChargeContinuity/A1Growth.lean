import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The growth class `𝒯` (paper, page 17)

`Tow j` is the paper's `E_j`: `E_0(x) = x`, `E_{j+1}(x) = exp(E_j(x))`.
`InT Φ` says that `Φ` belongs to `𝒯`: on `[1,∞)` it is nondecreasing, has values `≥ 1`, and
`Φ(x) ≤ E_j(C x^C)` for some `j` and some `C ≥ 1`. Nothing is said about `Φ` on `(-∞,1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter

namespace ChargeContinuity.A1

/-- `E_j`: `E_0(x) = x`, `E_{j+1}(x) = exp(E_j(x))`. -/
def Tow : ℕ → ℝ → ℝ
  | 0, x => x
  | j + 1, x => Real.exp (Tow j x)

/-- The growth class `𝒯`: nondecreasing `Φ : [1,∞) → [1,∞)`, bounded by a fixed number of exponentials of a power. -/
structure InT (Φ : ℝ → ℝ) : Prop where
  mono : MonotoneOn Φ (Ici 1)
  one_le : ∀ x, 1 ≤ x → 1 ≤ Φ x
  bound : ∃ (j : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ x, 1 ≤ x → Φ x ≤ Tow j (C * x ^ C)

/-! ### The functions `E_j` -/

@[simp] theorem tow_zero (x : ℝ) : Tow 0 x = x := rfl

theorem tow_succ (j : ℕ) (x : ℝ) : Tow (j + 1) x = Real.exp (Tow j x) := rfl

theorem tow_add (j k : ℕ) (x : ℝ) : Tow (j + k) x = Tow j (Tow k x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_add, tow_succ, tow_succ, ih]

theorem tow_strictMono (j : ℕ) : StrictMono (Tow j) := by
  induction j with
  | zero => exact strictMono_id
  | succ j ih => exact Real.exp_strictMono.comp ih

theorem tow_mono (j : ℕ) : Monotone (Tow j) := (tow_strictMono j).monotone

theorem tow_le_succ (j : ℕ) (x : ℝ) : Tow j x ≤ Tow (j + 1) x := by
  rw [tow_succ]; linarith [Real.add_one_le_exp (Tow j x)]

theorem tow_mono_height {j k : ℕ} (h : j ≤ k) (x : ℝ) : Tow j x ≤ Tow k x :=
  monotone_nat_of_le_succ (f := fun n => Tow n x) (fun n => tow_le_succ n x) h

theorem le_tow (j : ℕ) (x : ℝ) : x ≤ Tow j x := tow_mono_height (Nat.zero_le j) x

/-- `E_j` expands distances on `[0,∞)`. -/
theorem tow_expand (j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Tow j x + (y - x) ≤ Tow j y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 : 0 ≤ Tow j x := hx.trans (le_tow j x)
    have h1 : 1 ≤ Real.exp (Tow j x) := Real.one_le_exp h0
    have h2 : Real.exp (Tow j y) = Real.exp (Tow j x) * Real.exp (Tow j y - Tow j x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (Tow j y - Tow j x)
    rw [tow_succ, tow_succ, h2]
    nlinarith

/-- Sums stay at the same height. -/
theorem two_mul_tow_le (j : ℕ) {y : ℝ} (hy : 1 ≤ y) : 2 * Tow j y ≤ Tow j (2 * y) := by
  cases j with
  | zero => simp
  | succ j =>
    have h := tow_expand j (x := y) (y := 2 * y) (by linarith) (by linarith)
    rw [tow_succ, tow_succ]
    calc 2 * Real.exp (Tow j y) ≤ Real.exp 1 * Real.exp (Tow j y) := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (1 + Tow j y) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- Products stay at the same height. -/
theorem tow_mul_self_le (j : ℕ) {y : ℝ} (hy : 1 ≤ y) : Tow j y * Tow j y ≤ Tow j (2 * (y * y)) := by
  cases j with
  | zero => simp only [tow_zero]; nlinarith
  | succ j =>
    rw [tow_succ, tow_succ, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    calc Tow j y + Tow j y = 2 * Tow j y := by ring
      _ ≤ Tow j (2 * y) := two_mul_tow_le j hy
      _ ≤ _ := tow_mono j (by nlinarith)

/-! ### Powers -/

theorem one_le_pow_arg {C x : ℝ} (hC : 1 ≤ C) (hx : 1 ≤ x) : 1 ≤ C * x ^ C :=
  one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hx (by linarith))

theorem pow_arg_mono {C C' x x' : ℝ} (hC : 1 ≤ C) (hCC : C ≤ C') (hx : 1 ≤ x) (hxx : x ≤ x') :
    C * x ^ C ≤ C' * x' ^ C' := by
  have h1 : x ^ C ≤ x' ^ C := Real.rpow_le_rpow (by linarith) hxx (by linarith)
  have h2 : x' ^ C ≤ x' ^ C' := Real.rpow_le_rpow_of_exponent_le (hx.trans hxx) hCC
  exact mul_le_mul hCC (h1.trans h2) (Real.rpow_nonneg (by linarith) _) (by linarith)

/-- The standard members of `𝒯`. -/
theorem inT_tow (j : ℕ) {C : ℝ} (hC : 1 ≤ C) : InT fun x => Tow j (C * x ^ C) where
  mono _ hx _ _ hxy := tow_mono j (pow_arg_mono hC le_rfl hx hxy)
  one_le _ hx := (one_le_pow_arg hC hx).trans (le_tow j _)
  bound := ⟨j, C, hC, fun _ _ => le_rfl⟩

/-! ### Closure -/

namespace InT

variable {Φ Ψ : ℝ → ℝ}

theorem pos (h : InT Φ) {x : ℝ} (hx : 1 ≤ x) : 0 < Φ x := zero_lt_one.trans_le (h.one_le x hx)

theorem le_of_le (h : InT Φ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : Φ x ≤ Φ y :=
  h.mono hx (hx.trans hxy) hxy

/-- Membership from a bound by another member. -/
theorem of_le (h : InT Φ) (hm : MonotoneOn Ψ (Ici 1)) (h1 : ∀ x, 1 ≤ x → 1 ≤ Ψ x)
    (hle : ∀ x, 1 ≤ x → Ψ x ≤ Φ x) : InT Ψ where
  mono := hm
  one_le := h1
  bound := by
    obtain ⟨j, C, hC, hb⟩ := h.bound
    exact ⟨j, C, hC, fun x hx => (hle x hx).trans (hb x hx)⟩

/-- One height and one constant for two members. -/
theorem common (hΦ : InT Φ) (hΨ : InT Ψ) : ∃ (j : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ x, 1 ≤ x → Φ x ≤ Tow j (C * x ^ C) ∧ Ψ x ≤ Tow j (C * x ^ C) := by
  obtain ⟨j, C, hC, hb⟩ := hΦ.bound
  obtain ⟨k, D, hD, hb'⟩ := hΨ.bound
  refine ⟨max j k, max C D, hC.trans (le_max_left _ _), fun x hx => ⟨?_, ?_⟩⟩
  · exact (hb x hx).trans ((tow_mono_height (le_max_left j k) _).trans
      (tow_mono _ (pow_arg_mono hC (le_max_left _ _) hx le_rfl)))
  · exact (hb' x hx).trans ((tow_mono_height (le_max_right j k) _).trans
      (tow_mono _ (pow_arg_mono hD (le_max_right _ _) hx le_rfl)))

theorem const {c : ℝ} (hc : 1 ≤ c) : InT fun _ => c where
  mono _ _ _ _ _ := le_rfl
  one_le _ _ := hc
  bound := ⟨0, c, hc, fun x hx => by
    simpa using le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ c) (Real.one_le_rpow hx (by linarith))⟩

theorem id : InT fun x => x where
  mono _ _ _ _ h := h
  one_le _ hx := hx
  bound := ⟨0, 1, le_rfl, fun x _ => by simp⟩

theorem mul (hΦ : InT Φ) (hΨ : InT Ψ) : InT fun x => Φ x * Ψ x where
  mono x hx y hy hxy := mul_le_mul (hΦ.mono hx hy hxy) (hΨ.mono hx hy hxy) (hΨ.pos hx).le (hΦ.pos hy).le
  one_le x hx := one_le_mul_of_one_le_of_one_le (hΦ.one_le x hx) (hΨ.one_le x hx)
  bound := by
    obtain ⟨j, C, hC, hb⟩ := common hΦ hΨ
    refine ⟨j, 2 * (C * C), by nlinarith, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hy := one_le_pow_arg hC hx
    refine (mul_le_mul (hb x hx).1 (hb x hx).2 (hΨ.pos hx).le
      (by linarith [le_tow j (C * x ^ C)])).trans ((tow_mul_self_le j hy).trans (tow_mono j ?_))
    have h2 : x ^ (C + C) ≤ x ^ (2 * (C * C)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
    calc 2 * (C * x ^ C * (C * x ^ C)) = 2 * (C * C) * x ^ (C + C) := by
          rw [Real.rpow_add hx0]; ring
      _ ≤ _ := by gcongr

theorem const_mul (hΦ : InT Φ) {c : ℝ} (hc : 1 ≤ c) : InT fun x => c * Φ x := (const hc).mul hΦ

theorem add (hΦ : InT Φ) (hΨ : InT Ψ) : InT fun x => Φ x + Ψ x :=
  ((hΦ.mul hΨ).const_mul (c := 2) (by norm_num)).of_le
    (fun _ hx _ hy hxy => add_le_add (hΦ.mono hx hy hxy) (hΨ.mono hx hy hxy))
    (fun x hx => by linarith [hΦ.one_le x hx, hΨ.one_le x hx])
    (fun x hx => by nlinarith [hΦ.one_le x hx, hΨ.one_le x hx])

theorem max (hΦ : InT Φ) (hΨ : InT Ψ) : InT fun x => max (Φ x) (Ψ x) :=
  (hΦ.add hΨ).of_le (fun _ hx _ hy hxy => max_le_max (hΦ.mono hx hy hxy) (hΨ.mono hx hy hxy))
    (fun x hx => (hΦ.one_le x hx).trans (le_max_left _ _))
    (fun x hx => max_le (by linarith [hΨ.one_le x hx]) (by linarith [hΦ.one_le x hx]))

theorem exp (hΦ : InT Φ) : InT fun x => Real.exp (Φ x) where
  mono _ hx _ hy hxy := Real.exp_le_exp.2 (hΦ.mono hx hy hxy)
  one_le x hx := Real.one_le_exp (hΦ.pos hx).le
  bound := by
    obtain ⟨j, C, hC, hb⟩ := hΦ.bound
    exact ⟨j + 1, C, hC, fun x hx => Real.exp_le_exp.2 (hb x hx)⟩

theorem pow (hΦ : InT Φ) (n : ℕ) : InT fun x => Φ x ^ n := by
  induction n with
  | zero => simpa using const le_rfl
  | succ n ih => simpa [pow_succ] using ih.mul hΦ

/-- Real powers with exponent `≥ 0`. -/
theorem rpow (hΦ : InT Φ) {a : ℝ} (ha : 0 ≤ a) : InT fun x => Φ x ^ a :=
  (hΦ.pow ⌈a⌉₊).of_le (fun _ hx _ hy hxy => Real.rpow_le_rpow (hΦ.pos hx).le (hΦ.mono hx hy hxy) ha)
    (fun x hx => Real.one_le_rpow (hΦ.one_le x hx) ha)
    (fun x hx => by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hΦ.one_le x hx) (Nat.le_ceil a))

/-- Composition `Φ ∘ Ψ`. -/
theorem comp (hΦ : InT Φ) (hΨ : InT Ψ) : InT fun x => Φ (Ψ x) where
  mono x hx y hy hxy := hΦ.mono (hΨ.one_le x hx) (hΨ.one_le y hy) (hΨ.mono hx hy hxy)
  one_le x hx := hΦ.one_le _ (hΨ.one_le x hx)
  bound := by
    obtain ⟨j, C, hC, hb⟩ := hΦ.bound
    obtain ⟨k, D, hD, hb'⟩ := ((hΨ.rpow (a := C) (by linarith)).const_mul hC).bound
    refine ⟨j + k, D, hD, fun x hx => (hb _ (hΨ.one_le x hx)).trans ?_⟩
    rw [tow_add]
    exact tow_mono j (hb' x hx)

/-- `x ↦ Φ(C x^C)`. -/
theorem comp_pow (hΦ : InT Φ) {C : ℝ} (hC : 1 ≤ C) : InT fun x => Φ (C * x ^ C) :=
  hΦ.comp (inT_tow 0 hC)

/-- `x ↦ Φ(C (1 + x)^C)`, the form in the text of the paper. -/
theorem comp_one_add (hΦ : InT Φ) {C : ℝ} (hC : 1 ≤ C) : InT fun x => Φ (C * (1 + x) ^ C) :=
  hΦ.comp ((inT_tow 0 hC).comp ((const le_rfl).add id))

/-- Finitely many members have one common bound in `𝒯`. -/
theorem exists_common {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, InT (F i)) :
    ∃ Θ, InT Θ ∧ ∀ i ∈ s, ∀ x, 1 ≤ x → F i x ≤ Θ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, id, by simp⟩
  | insert a s _ ih =>
    obtain ⟨Θ, hΘ, hle⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨_, (h a (Finset.mem_insert_self a s)).max hΘ, fun i hi x hx => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_max_left _ _
    · exact (hle i hi x hx).trans (le_max_right _ _)

end InT

end ChargeContinuity.A1
