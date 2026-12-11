import PositiveQMetric.S18.AssemblyHybrid

/-!
# Gluing a hybrid code (S17's `FiniteHybridCode` with its exact slot incidences)

`exists_hybridCode`: given an original code `O`, retained times `start ≤ stop` (`start 0 = 0`,
`stop n = 1`, ordered), and inserted curves whose endpoints are the original points at the gap
ends, there is an assembled path with **S17's literal incidences** (`HybridIncidences`): original
slot `[2i/N, (2i+1)/N]` is `O` on `[start i, stop i]` affinely, inserted slot
`[(2i+1)/N, (2i+2)/N]` is the `i`-th inserted curve (`N = 2n+1`). The assembled path is glued slot
by slot (`ContinuousOn.union_of_isClosed`); at a slot boundary the two pieces agree by the
endpoint incidences.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

open S17

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- Original-slot piece `i` as a function of the assembled time. -/
def hybOrigPiece (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ) (i : ℕ) (τ : ℝ) : X :=
  if h : i < n + 1 then
    IccExtend zero_le_one O (st ⟨i, h⟩ + ((2 * n + 1) * τ - 2 * (i : ℝ)) * (sp ⟨i, h⟩ - st ⟨i, h⟩))
  else IccExtend zero_le_one O 0

/-- Inserted-slot piece `i` as a function of the assembled time. -/
def hybInsPiece (O : C(unitInterval, X)) (Ins : Fin n → C(unitInterval, X)) (i : ℕ) (τ : ℝ) : X :=
  if h : i < n then IccExtend zero_le_one (Ins ⟨i, h⟩) ((2 * n + 1) * τ - (2 * (i : ℝ) + 1))
  else IccExtend zero_le_one O 0

/-- The piece of slot `k`. -/
def hybPiece (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ) (Ins : Fin n → C(unitInterval, X))
    (k : ℕ) (τ : ℝ) : X :=
  if k % 2 = 0 then hybOrigPiece O st sp (k / 2) τ else hybInsPiece O Ins (k / 2) τ

theorem hybPiece_even (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X)) (i : ℕ) (τ : ℝ) :
    hybPiece O st sp Ins (2 * i) τ = hybOrigPiece O st sp i τ := by
  unfold hybPiece
  rw [if_pos (by omega), show 2 * i / 2 = i by omega]

theorem hybPiece_odd (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X)) (i : ℕ) (τ : ℝ) :
    hybPiece O st sp Ins (2 * i + 1) τ = hybInsPiece O Ins i τ := by
  unfold hybPiece
  rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]

theorem continuous_hybPiece (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X)) (k : ℕ) : Continuous (hybPiece O st sp Ins k) := by
  have hO : Continuous (IccExtend (zero_le_one' ℝ) O) := (ContinuousMap.IccExtendCM O).continuous
  unfold hybPiece hybOrigPiece hybInsPiece
  split_ifs with h1 h2 h3
  · exact hO.comp (by fun_prop)
  · exact continuous_const
  · exact (ContinuousMap.IccExtendCM (Ins ⟨k / 2, h3⟩)).continuous.comp (by fun_prop)
  · exact continuous_const

/-- The slot of an assembled time: the least `k` with `τ ≤ (k+1)/N`. -/
def hybSlotOf (n : ℕ) (τ : ℝ) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, τ ≤ ((k : ℝ) + 1) / (2 * n + 1) by
    obtain ⟨k, hk⟩ := exists_nat_ge ((2 * n + 1) * τ)
    refine ⟨k, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    linarith)

theorem hybSlotOf_spec (n : ℕ) {k : ℕ} {τ : ℝ}
    (h1 : (k : ℝ) / (2 * n + 1) ≤ τ) (h2 : τ ≤ ((k : ℝ) + 1) / (2 * n + 1)) :
    hybSlotOf n τ = k ∨ (1 ≤ k ∧ hybSlotOf n τ + 1 = k ∧ τ = (k : ℝ) / (2 * n + 1)) := by
  classical
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hex : ∃ k : ℕ, τ ≤ ((k : ℝ) + 1) / (2 * n + 1) := ⟨k, h2⟩
  have hdef : hybSlotOf n τ = Nat.find hex := rfl
  have hle : Nat.find hex ≤ k := Nat.find_min' hex h2
  have hspec := Nat.find_spec hex
  rcases hle.lt_or_eq with hlt | heq
  · right
    have hm : ((Nat.find hex : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    have h3 : ((Nat.find hex : ℝ) + 1) / (2 * n + 1) ≤ (k : ℝ) / (2 * n + 1) :=
      div_le_div_of_nonneg_right hm hN.le
    have hτ : τ = (k : ℝ) / (2 * n + 1) := le_antisymm (hspec.trans h3) h1
    have hk : ((Nat.find hex : ℝ) + 1) = k := by
      have : (k : ℝ) / (2 * n + 1) ≤ ((Nat.find hex : ℝ) + 1) / (2 * n + 1) := hτ ▸ hspec
      have := (div_le_div_iff_of_pos_right hN).mp this
      linarith
    refine ⟨by omega, ?_, hτ⟩
    rw [hdef]; exact_mod_cast hk
  · left; rw [hdef, heq]

/-- The assembled path as a function of the assembled time. -/
def hybAssembledFun (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X)) (τ : ℝ) : X :=
  hybPiece O st sp Ins (hybSlotOf n τ) τ

/-- At a slot boundary the two adjacent pieces agree (the endpoint incidences). -/
theorem hybPiece_match (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X))
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    (m : ℕ) (hm : m + 1 ≤ 2 * n) :
    hybPiece O st sp Ins m (((m + 1 : ℕ) : ℝ) / (2 * n + 1)) =
      hybPiece O st sp Ins (m + 1) (((m + 1 : ℕ) : ℝ) / (2 * n + 1)) := by
  have hN : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hNτ : (2 * (n : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) / (2 * n + 1)) = (m : ℝ) + 1 := by
    rw [mul_div_cancel₀ _ hN]; push_cast; ring
  obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' m
  · -- `m = 2i`: original slot `i` ends where inserted slot `i` starts
    subst hi
    have hin : i < n := by omega
    have hin1 : i < n + 1 := by omega
    rw [hybPiece_even, hybPiece_odd]
    unfold hybOrigPiece hybInsPiece
    rw [dif_pos hin1, dif_pos hin, hNτ]
    have e1 : (st ⟨i, hin1⟩ + ((2 * (i : ℝ)) + 1 - 2 * (i : ℝ)) * (sp ⟨i, hin1⟩ - st ⟨i, hin1⟩)) =
        sp ⟨i, hin1⟩ := by push_cast; ring
    have e2 : ((2 * (i : ℝ)) + 1 - (2 * (i : ℝ) + 1)) = 0 := by ring
    push_cast at e1 ⊢
    rw [e1, e2, IccExtend_of_mem zero_le_one _ (left_mem_Icc.mpr zero_le_one)]
    have := (h5 ⟨i, hin⟩).1
    rw [show ((⟨i, hin⟩ : Fin n).castSucc : Fin (n + 1)) = ⟨i, hin1⟩ from rfl] at this
    exact this.symm.trans (congrArg _ rfl)
  · -- `m = 2i + 1`: inserted slot `i` ends where original slot `i + 1` starts
    subst hi
    have hin : i < n := by omega
    have hin1 : i + 1 < n + 1 := by omega
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hybPiece_odd, hybPiece_even]
    unfold hybOrigPiece hybInsPiece
    rw [dif_pos hin1, dif_pos hin]
    have hNτ' : (2 * (n : ℝ) + 1) * (((2 * (i + 1) : ℕ) : ℝ) / (2 * n + 1)) = 2 * (i : ℝ) + 2 := by
      rw [mul_div_cancel₀ _ hN]; push_cast; ring
    rw [hNτ']
    have e1 : (2 * (i : ℝ) + 2 - (2 * (i : ℝ) + 1)) = 1 := by ring
    have e2 : st ⟨i + 1, hin1⟩ + (2 * (i : ℝ) + 2 - 2 * ((i + 1 : ℕ) : ℝ)) *
        (sp ⟨i + 1, hin1⟩ - st ⟨i + 1, hin1⟩) = st ⟨i + 1, hin1⟩ := by push_cast; ring
    rw [e1, e2, IccExtend_of_mem zero_le_one _ (right_mem_Icc.mpr zero_le_one)]
    have := (h5 ⟨i, hin⟩).2
    rw [show ((⟨i, hin⟩ : Fin n).succ : Fin (n + 1)) = ⟨i + 1, hin1⟩ from rfl] at this
    exact this

/-- On slot `k` the assembled path is the slot's piece. -/
theorem hybAssembled_eq_piece (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X))
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    {k : ℕ} (hk : k ≤ 2 * n) {τ : ℝ} (h1 : (k : ℝ) / (2 * n + 1) ≤ τ)
    (h2 : τ ≤ ((k : ℝ) + 1) / (2 * n + 1)) :
    hybAssembledFun O st sp Ins τ = hybPiece O st sp Ins k τ := by
  unfold hybAssembledFun
  rcases hybSlotOf_spec n h1 h2 with h | ⟨hk1, hm, hτ⟩
  · rw [h]
  · set m := hybSlotOf n τ with hmdef
    have hkm : k = m + 1 := hm.symm
    subst hkm
    rw [hτ]
    have := hybPiece_match O st sp Ins h5 m hk
    push_cast at this ⊢
    exact this

/-- The assembled path is continuous on `[0, 1]`. -/
theorem continuousOn_hybAssembled (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X))
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ)) :
    ContinuousOn (hybAssembledFun O st sp Ins) (Icc 0 1) := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hslot : ∀ k, k ≤ 2 * n → ContinuousOn (hybAssembledFun O st sp Ins)
      (Icc ((k : ℝ) / (2 * n + 1)) (((k : ℝ) + 1) / (2 * n + 1))) := by
    intro k hk
    exact (continuous_hybPiece O st sp Ins k).continuousOn.congr
      (fun τ hτ => hybAssembled_eq_piece O st sp Ins h5 hk hτ.1 hτ.2)
  have hind : ∀ m, m ≤ 2 * n → ContinuousOn (hybAssembledFun O st sp Ins)
      (Icc 0 (((m : ℝ) + 1) / (2 * n + 1))) := by
    intro m
    induction m with
    | zero =>
      intro h
      have := hslot 0 h
      simpa using this
    | succ m ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hslot (m + 1) h
      have hab : (0 : ℝ) ≤ ((m : ℝ) + 1) / (2 * n + 1) := by positivity
      have hbc : ((m : ℝ) + 1) / (2 * n + 1) ≤ (((m + 1 : ℕ) : ℝ) + 1) / (2 * n + 1) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hN.le
      have hu := h1.union_of_isClosed (by push_cast at h2 ⊢; exact h2) isClosed_Icc isClosed_Icc
      rw [Icc_union_Icc_eq_Icc hab (by push_cast at hbc ⊢; exact hbc)] at hu
      have e : ((m : ℝ) + 1 + 1) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e] at hu
      exact hu
  have := hind (2 * n) le_rfl
  have e : ((((2 * n : ℕ) : ℝ) + 1) / (2 * n + 1)) = 1 := by
    push_cast; exact div_self hN.ne'
  rwa [e] at this

/-- **Continuity of the assembled path in another topology** (e.g. the `E`-metric topology,
`g = E.pt`): if the original and the inserted curves are `g`-continuous on `[0, 1]`, so is the
assembled path. -/
theorem continuousOn_comp_hybAssembled {Y : Type*} [TopologicalSpace Y] (g : X → Y)
    (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ) (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    (hO : ContinuousOn (g ∘ IccExtend zero_le_one O) (Icc 0 1))
    (hI : ∀ i, ContinuousOn (g ∘ IccExtend zero_le_one (Ins i)) (Icc 0 1)) :
    ContinuousOn (g ∘ hybAssembledFun O st sp Ins) (Icc 0 1) := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  -- each piece is `g`-continuous on its slot
  have hpiece : ∀ k, k ≤ 2 * n → ContinuousOn (g ∘ hybPiece O st sp Ins k)
      (Icc ((k : ℝ) / (2 * n + 1)) (((k : ℝ) + 1) / (2 * n + 1))) := by
    intro k hk
    obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' k
    · subst hi
      have hin1 : i < n + 1 := by omega
      have heq : EqOn (g ∘ hybPiece O st sp Ins (2 * i))
          ((g ∘ IccExtend zero_le_one O) ∘ fun τ => st ⟨i, hin1⟩ +
            ((2 * n + 1) * τ - 2 * (i : ℝ)) * (sp ⟨i, hin1⟩ - st ⟨i, hin1⟩)) univ := by
        intro τ _
        simp only [Function.comp_apply, hybPiece_even, hybOrigPiece, dif_pos hin1]
      refine (hO.comp (by fun_prop) ?_).congr (fun τ _ => heq (mem_univ τ))
      intro τ hτ
      obtain ⟨hs0, hss, hs1⟩ := h1 ⟨i, hin1⟩
      have hu0 : 0 ≤ (2 * n + 1) * τ - 2 * (i : ℝ) := by
        have := hτ.1; push_cast at this; rw [div_le_iff₀ hN] at this; linarith
      have hu1 : (2 * n + 1) * τ - 2 * (i : ℝ) ≤ 1 := by
        have := hτ.2; push_cast at this; rw [le_div_iff₀ hN] at this; linarith
      have hd : 0 ≤ sp ⟨i, hin1⟩ - st ⟨i, hin1⟩ := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
    · subst hi
      have hin : i < n := by omega
      have heq : EqOn (g ∘ hybPiece O st sp Ins (2 * i + 1))
          ((g ∘ IccExtend zero_le_one (Ins ⟨i, hin⟩)) ∘ fun τ =>
            (2 * n + 1) * τ - (2 * (i : ℝ) + 1)) univ := by
        intro τ _
        simp only [Function.comp_apply, hybPiece_odd, hybInsPiece, dif_pos hin]
      refine ((hI ⟨i, hin⟩).comp (by fun_prop) ?_).congr (fun τ _ => heq (mem_univ τ))
      intro τ hτ
      have hu0 : 0 ≤ (2 * n + 1) * τ - (2 * (i : ℝ) + 1) := by
        have := hτ.1; push_cast at this; rw [div_le_iff₀ hN] at this; linarith
      have hu1 : (2 * n + 1) * τ - (2 * (i : ℝ) + 1) ≤ 1 := by
        have := hτ.2; push_cast at this; rw [le_div_iff₀ hN] at this; linarith
      exact ⟨hu0, hu1⟩
  have hslot : ∀ k, k ≤ 2 * n → ContinuousOn (g ∘ hybAssembledFun O st sp Ins)
      (Icc ((k : ℝ) / (2 * n + 1)) (((k : ℝ) + 1) / (2 * n + 1))) := by
    intro k hk
    exact (hpiece k hk).congr (fun τ hτ => by
      simp only [Function.comp_apply]
      rw [hybAssembled_eq_piece O st sp Ins h5 hk hτ.1 hτ.2])
  have hind : ∀ m, m ≤ 2 * n → ContinuousOn (g ∘ hybAssembledFun O st sp Ins)
      (Icc 0 (((m : ℝ) + 1) / (2 * n + 1))) := by
    intro m
    induction m with
    | zero =>
      intro h
      have := hslot 0 h
      simpa using this
    | succ m ih =>
      intro h
      have h1' := ih (by omega)
      have h2 := hslot (m + 1) h
      have hab : (0 : ℝ) ≤ ((m : ℝ) + 1) / (2 * n + 1) := by positivity
      have hbc : ((m : ℝ) + 1) / (2 * n + 1) ≤ (((m + 1 : ℕ) : ℝ) + 1) / (2 * n + 1) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hN.le
      have hu := h1'.union_of_isClosed (by push_cast at h2 ⊢; exact h2) isClosed_Icc isClosed_Icc
      rw [Icc_union_Icc_eq_Icc hab (by push_cast at hbc ⊢; exact hbc)] at hu
      have e : ((m : ℝ) + 1 + 1) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e] at hu
      exact hu
  have := hind (2 * n) le_rfl
  have e : ((((2 * n : ℕ) : ℝ) + 1) / (2 * n + 1)) = 1 := by
    push_cast; exact div_self hN.ne'
  rwa [e] at this

/-- The glued assembled path as a continuous map on `[0, 1]`. -/
def hybAssembledCM (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X))
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ)) : C(unitInterval, X) :=
  ⟨fun σ => hybAssembledFun O st sp Ins σ,
    (continuousOn_hybAssembled O st sp Ins h5).comp_continuous continuous_subtype_val
      (fun σ => σ.2)⟩

/-- **Gluing a hybrid code** with S17's literal incidences. -/
theorem hybridIncidences_glued (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1) (h2 : st 0 = 0) (h3 : sp (Fin.last n) = 1)
    (h4 : ∀ i : Fin n, sp i.castSucc ≤ st i.succ)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ)) :
    HybridIncidences ((hybAssembledCM O st sp Ins h5, O, st, sp, Ins) : FiniteHybridCode X n) := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  set A := hybAssembledCM O st sp Ins h5 with hAdef
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · intro i u
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
    have hiR : (i : ℝ) ≤ n := by exact_mod_cast hi
    set τ : ℝ := (2 * (i : ℝ) + u) / (2 * n + 1) with hτ
    have hτI : τ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [u.2.1, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]) hN.le, ?_⟩
      rw [hτ, div_le_one hN]; linarith [u.2.2]
    have hs1 : (((2 * (i : ℕ) : ℕ) : ℝ)) / (2 * n + 1) ≤ τ := by
      rw [hτ]; exact div_le_div_of_nonneg_right (by push_cast; linarith [u.2.1]) hN.le
    have hs2 : τ ≤ ((((2 * (i : ℕ) : ℕ) : ℝ)) + 1) / (2 * n + 1) := by
      rw [hτ]; exact div_le_div_of_nonneg_right (by push_cast; linarith [u.2.2]) hN.le
    show IccExtend zero_le_one A τ = _
    rw [IccExtend_of_mem zero_le_one _ hτI]
    change hybAssembledFun O st sp Ins τ = _
    rw [hybAssembled_eq_piece O st sp Ins h5 (by omega) hs1 hs2, hybPiece_even]
    unfold hybOrigPiece
    rw [dif_pos i.2]
    have e : (2 * (n : ℝ) + 1) * τ - 2 * ((i : ℕ) : ℝ) = u := by
      rw [hτ, mul_div_cancel₀ _ hN.ne']; ring
    rw [e]
  · intro i u
    have hi : (i : ℕ) < n := i.2
    have hiR : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    set τ : ℝ := (2 * (i : ℝ) + 1 + u) / (2 * n + 1) with hτ
    have hτI : τ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [u.2.1, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]) hN.le, ?_⟩
      rw [hτ, div_le_one hN]; linarith [u.2.2]
    have hs1 : (((2 * (i : ℕ) + 1 : ℕ) : ℝ)) / (2 * n + 1) ≤ τ := by
      rw [hτ]; exact div_le_div_of_nonneg_right (by push_cast; linarith [u.2.1]) hN.le
    have hs2 : τ ≤ ((((2 * (i : ℕ) + 1 : ℕ) : ℝ)) + 1) / (2 * n + 1) := by
      rw [hτ]; exact div_le_div_of_nonneg_right (by push_cast; linarith [u.2.2]) hN.le
    show IccExtend zero_le_one A τ = _
    rw [IccExtend_of_mem zero_le_one _ hτI]
    change hybAssembledFun O st sp Ins τ = _
    rw [hybAssembled_eq_piece O st sp Ins h5 (by omega) hs1 hs2, hybPiece_odd]
    unfold hybInsPiece
    rw [dif_pos hi]
    have e : (2 * (n : ℝ) + 1) * τ - (2 * ((i : ℕ) : ℝ) + 1) = u := by
      rw [hτ, mul_div_cancel₀ _ hN.ne']; ring
    rw [e, IccExtend_val]


/-- Existence form. -/
theorem exists_hybridCode (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1) (h2 : st 0 = 0) (h3 : sp (Fin.last n) = 1)
    (h4 : ∀ i : Fin n, sp i.castSucc ≤ st i.succ)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ)) :
    ∃ A : C(unitInterval, X),
      HybridIncidences ((A, O, st, sp, Ins) : FiniteHybridCode X n) :=
  ⟨_, hybridIncidences_glued O st sp Ins h1 h2 h3 h4 h5⟩

/-- Every point of the glued path is a point of the original or of an inserted curve. -/
theorem hybAssembled_mem (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ)
    (Ins : Fin n → C(unitInterval, X))
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ)) (S : Set X)
    (hO : ∀ u, O u ∈ S) (hI : ∀ i u, Ins i u ∈ S) (σ : unitInterval) :
    hybAssembledCM O st sp Ins h5 σ ∈ S := by
  change hybPiece O st sp Ins (hybSlotOf n σ) σ ∈ S
  unfold hybPiece hybOrigPiece hybInsPiece
  split_ifs <;> simp only [IccExtend_apply] <;> first | exact hO _ | exact hI _ _

/-- **The glued path is an `E`-curve** when the original and the inserted curves are. -/
theorem hybAssembled_isCurve (E : ExtMetric X) (O : C(unitInterval, X))
    (st sp : Fin (n + 1) → ℝ) (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    (hO : ContinuousOn (E.pt ∘ IccExtend zero_le_one O) (Icc 0 1))
    (hI : ∀ i, ContinuousOn (E.pt ∘ IccExtend zero_le_one (Ins i)) (Icc 0 1)) :
    E.IsCurve (IccExtend zero_le_one (hybAssembledCM O st sp Ins h5)) 0 1 := by
  refine ⟨zero_le_one, ?_⟩
  refine (continuousOn_comp_hybAssembled E.pt O st sp Ins h1 h5 hO hI).congr fun τ hτ => ?_
  simp only [Function.comp_apply]
  rw [IccExtend_of_mem zero_le_one _ hτ]
  rfl


end PositiveQMetric

#print axioms PositiveQMetric.hybPiece_match
#print axioms PositiveQMetric.hybAssembled_eq_piece
#print axioms PositiveQMetric.continuousOn_hybAssembled
#print axioms PositiveQMetric.hybridIncidences_glued
#print axioms PositiveQMetric.exists_hybridCode
#print axioms PositiveQMetric.hybAssembled_mem
#print axioms PositiveQMetric.hybAssembled_isCurve
#print axioms PositiveQMetric.continuousOn_comp_hybAssembled
