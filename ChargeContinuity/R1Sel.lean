import ChargeContinuity.A2Main

/-!
# `StR1`, part 1: a Borel choice of a point of a random compact set

`Z(g) = {x ∈ K₀ | ∀ k, F_k(g,x) ≤ 0}` with `F_k` continuous in `x` and measurable in `g`, `K₀` compact.
* `measurableSet_nonempty`: `{g | Z(g) ≠ ∅}` is measurable (no completion).
* `sel Z`: the first point of `Z` in the lexicographic order, a function of the SET `Z` only; `sel_mem`, `measurable_sel`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence

namespace ChargeContinuity.R1

variable {d : ℕ}

/-- the points of `K₀` at which all the functions `F k` are `≤ 0` -/
def zer (K₀ : Set (Space d)) (F : ℕ → Space d → ℝ) : Set (Space d) := {x | x ∈ K₀ ∧ ∀ k, F k x ≤ 0}

theorem isCompact_zer {K₀ : Set (Space d)} (hK : IsCompact K₀) {F : ℕ → Space d → ℝ} (hF : ∀ k, Continuous (F k)) : IsCompact (zer K₀ F) := by
  have : zer K₀ F = K₀ ∩ ⋂ k, {x | F k x ≤ 0} := by ext x; simp [zer]
  rw [this]
  exact hK.inter_right (isClosed_iInter fun k => isClosed_le (hF k) continuous_const)

section Meas
variable {α : Type*} [MeasurableSpace α] {K₀ : Set (Space d)} {F : ℕ → α → Space d → ℝ}

theorem measurableSet_nonempty (hK : IsCompact K₀) (hF : ∀ k g, Continuous (F k g)) (hm : ∀ k x, Measurable fun g => F k g x) : MeasurableSet {g | (zer K₀ fun k => F k g).Nonempty} := by
  let G : ℕ → α → Space d → ℝ := fun n g x => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => F k g x
  have hG : ∀ n g, Continuous (G n g) := fun n g => Continuous.finset_sup'_apply _ fun k _ => hF k g
  have hGm : ∀ n x, Measurable fun g => G n g x := fun n x => by
    have := Finset.measurable_sup' (s := Finset.range (n + 1)) Finset.nonempty_range_add_one (f := fun k g => F k g x) fun k _ => hm k x
    convert this using 2 with g
    simp [G, Finset.sup'_apply]
  have key : {g | (zer K₀ fun k => F k g).Nonempty} = ⋂ n : ℕ, {g | ∃ x ∈ K₀, -(1 / ((n : ℝ) + 1)) < -(G n g x)} := by
    ext g
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hx'⟩ n
      refine ⟨x, hx, neg_lt_neg (lt_of_le_of_lt (Finset.sup'_le _ _ fun k _ => hx' k) (by positivity))⟩
    · intro h
      choose x hx hx' using h
      obtain ⟨y, hy, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
      refine ⟨y, hy, fun k => ?_⟩
      have h1 : Tendsto (fun n => F k g (x (φ n))) atTop (𝓝 (F k g y)) := ((hF k g).tendsto y).comp hlim
      have h2 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      have h3 : F k g (x (φ n)) ≤ G (φ n) g (x (φ n)) := Finset.le_sup' (fun k => F k g (x (φ n))) (Finset.mem_range.2 (by have := hφ.id_le n; simp only [id] at this; omega))
      linarith [neg_lt_neg_iff.1 (hx' (φ n))]
  rw [key]
  exact MeasurableSet.iInter fun n => A2.measurableSet_exists_lt K₀ (f := fun g x => -(G n g x)) (fun g => (hG n g).neg) (fun x => (hGm n x).neg) _

end Meas

/-! ### The first point -/

/-- the coordinate `i`; `0` for `i ≥ d` -/
def crd (i : ℕ) (x : Space d) : ℝ := if h : i < d then x ⟨i, h⟩ else 0

theorem continuous_crd (i : ℕ) : Continuous (crd (d := d) i) := by
  unfold crd
  split_ifs with h
  · fun_prop
  · exact continuous_const

/-- the points of `Z` whose first `i` coordinates are minimal, one after the other -/
def stp (Z : Set (Space d)) : ℕ → Set (Space d)
  | 0 => Z
  | i + 1 => {x | x ∈ stp Z i ∧ crd i x ≤ sInf (crd i '' stp Z i)}

/-- the minimal value of the coordinate `i` -/
def val (Z : Set (Space d)) (i : ℕ) : ℝ := sInf (crd i '' stp Z i)

theorem stp_succ (Z : Set (Space d)) (i : ℕ) : stp Z (i + 1) = {x | x ∈ stp Z i ∧ crd i x ≤ val Z i} := rfl

theorem stp_anti (Z : Set (Space d)) {i j : ℕ} (h : i ≤ j) : stp Z j ⊆ stp Z i := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact fun x hx => ih hx.1

open Classical in
/-- **the first point of `Z`** in the lexicographic order; `x₀` if there is none -/
def sel (x₀ : Space d) (Z : Set (Space d)) : Space d := if (stp Z d).Nonempty then WithLp.toLp 2 fun i : Fin d => val Z i else x₀

theorem stp_compact {Z : Set (Space d)} (hZ : IsCompact Z) (i : ℕ) : IsCompact (stp Z i) := by
  induction i with
  | zero => exact hZ
  | succ i ih => exact ih.inter_right (isClosed_le (continuous_crd i) continuous_const)

theorem stp_nonempty {Z : Set (Space d)} (hZ : IsCompact Z) (hne : Z.Nonempty) (i : ℕ) : (stp Z i).Nonempty := by
  induction i with
  | zero => exact hne
  | succ i ih =>
    obtain ⟨x, hx, h⟩ := ((stp_compact hZ i).image (continuous_crd i)).sInf_mem (ih.image _)
    exact ⟨x, hx, h.le⟩

theorem sel_mem' {x₀ : Space d} {Z : Set (Space d)} (hZ : IsCompact Z) (h : (stp Z d).Nonempty) : sel x₀ Z ∈ Z := by
  rw [sel, ite_eq_left h]
  obtain ⟨x, hx⟩ := h
  have : (WithLp.toLp 2 fun i : Fin d => val Z i) = x := by
    ext i
    have h1 : x ∈ stp Z (i + 1) := stp_anti Z i.2 hx
    have h2 : crd i x = x i := by simp [crd]
    rw [← h2]
    exact le_antisymm (csInf_le ((stp_compact hZ i).image (continuous_crd _)).bddBelow ⟨x, h1.1, rfl⟩) h1.2
  rw [this]
  exact stp_anti Z (Nat.zero_le d) hx

theorem sel_mem {x₀ : Space d} {Z : Set (Space d)} (hZ : IsCompact Z) (hne : Z.Nonempty) : sel x₀ Z ∈ Z := sel_mem' hZ (stp_nonempty hZ hne d)

theorem sel_mem_of {x₀ : Space d} {Z K₀ : Set (Space d)} (hZ : IsCompact Z) (hK : Z ⊆ K₀) (h0 : x₀ ∈ K₀) : sel x₀ Z ∈ K₀ := by
  by_cases h : (stp Z d).Nonempty
  · exact hK (sel_mem' hZ h)
  · rwa [sel, ite_eq_right h]

section Meas
variable {α : Type*} [MeasurableSpace α] {K₀ : Set (Space d)} {F : ℕ → α → Space d → ℝ}

/-- the minimum of a coordinate is measurable -/
theorem measurable_min (hK : IsCompact K₀) (hF : ∀ k g, Continuous (F k g)) (hm : ∀ k x, Measurable fun g => F k g x) (i : ℕ) : Measurable fun g => sInf (crd i '' zer K₀ fun k => F k g) := by
  refine measurable_of_Iic fun c => ?_
  have h1 := measurableSet_nonempty hK hF hm
  have h2 : MeasurableSet {g | (zer K₀ fun k => (fun k g x => Nat.casesOn k (crd i x - c) fun k => F k g x : ℕ → α → Space d → ℝ) k g).Nonempty} := by
    refine measurableSet_nonempty hK (fun k g => ?_) fun k x => ?_
    · cases k with
      | zero => exact (continuous_crd i).sub continuous_const
      | succ k => exact hF k g
    · cases k with
      | zero => exact measurable_const
      | succ k => exact hm k x
  have e : (fun g => sInf (crd i '' zer K₀ fun k => F k g)) ⁻¹' Iic c =
      {g | (zer K₀ fun k => (fun k g x => Nat.casesOn k (crd i x - c) fun k => F k g x : ℕ → α → Space d → ℝ) k g).Nonempty} ∪ ({g | (zer K₀ fun k => F k g).Nonempty}ᶜ ∩ {g | (0 : ℝ) ≤ c}) := by
    ext g
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    have hc := (isCompact_zer hK fun k => hF k g).image (continuous_crd i)
    by_cases hne : (zer K₀ fun k => F k g).Nonempty
    · simp only [hne, not_true_eq_false, false_and, or_false]
      constructor
      · intro h
        obtain ⟨x, hx, h'⟩ := hc.sInf_mem (hne.image _)
        refine ⟨x, hx.1, fun k => ?_⟩
        cases k with
        | zero => exact sub_nonpos.2 (h'.trans_le h)
        | succ k => exact hx.2 k
      · rintro ⟨x, hx, h'⟩
        exact (csInf_le hc.bddBelow ⟨x, ⟨hx, fun k => h' (k + 1)⟩, rfl⟩).trans (sub_nonpos.1 (h' 0))
    · have h0 : ¬ (zer K₀ fun k => (Nat.casesOn k (fun x => crd i x - c) fun k x => F k g x : Space d → ℝ)).Nonempty := fun ⟨x, hx, h'⟩ => hne ⟨x, hx, fun k => h' (k + 1)⟩
      rw [not_nonempty_iff_eq_empty.1 hne]
      simp only [image_empty, Real.sInf_empty, Set.not_nonempty_empty, not_false_eq_true, true_and]
      refine ⟨Or.inr, fun h => h.resolve_left ?_⟩
      rintro ⟨x, hx, h'⟩
      exact hne ⟨x, hx, fun k => h' (k + 1)⟩
  rw [e]
  exact h2.union (h1.compl.inter (MeasurableSet.const _))

theorem exists_family (hK : IsCompact K₀) (hF : ∀ k g, Continuous (F k g)) (hm : ∀ k x, Measurable fun g => F k g x) (i : ℕ) :
    ∃ F' : ℕ → α → Space d → ℝ, (∀ k g, Continuous (F' k g)) ∧ (∀ k x, Measurable fun g => F' k g x) ∧ ∀ g, stp (zer K₀ fun k => F k g) i = zer K₀ fun k => F' k g := by
  induction i with
  | zero => exact ⟨F, hF, hm, fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨F', h1, h2, h3⟩ := ih
    refine ⟨fun k g x => Nat.casesOn k (crd i x - sInf (crd i '' zer K₀ fun k => F' k g)) fun k => F' k g x, fun k g => ?_, fun k x => ?_, fun g => ?_⟩
    · cases k with
      | zero => exact (continuous_crd i).sub continuous_const
      | succ k => exact h1 k g
    · cases k with
      | zero => exact measurable_const.sub (measurable_min hK h1 h2 i)
      | succ k => exact h2 k x
    · rw [stp_succ, val, h3 g]
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        refine ⟨hx.1, fun k => ?_⟩
        cases k with
        | zero => exact sub_nonpos.2 hx'
        | succ k => exact hx.2 k
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨hx, fun k => hx' (k + 1)⟩, sub_nonpos.1 (hx' 0)⟩

/-- **the first point is a measurable function** (Borel, no completion, no null sets) -/
theorem measurable_sel (hK : IsCompact K₀) (hF : ∀ k g, Continuous (F k g)) (hm : ∀ k x, Measurable fun g => F k g x) (x₀ : Space d) : Measurable fun g => sel x₀ (zer K₀ fun k => F k g) := by
  classical
  unfold sel
  refine Measurable.ite ?_ ?_ measurable_const
  · obtain ⟨F', h1, h2, h3⟩ := exists_family hK hF hm d
    simp only [h3]
    exact measurableSet_nonempty hK h1 h2
  · refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
    obtain ⟨F', h1, h2, h3⟩ := exists_family hK hF hm i
    simp only [val, h3]
    exact measurable_min hK h1 h2 i

end Meas

end ChargeContinuity.R1
