import MinkowskiContent.Boundary.Cubes
import MinkowskiContent.Coarse.CoverAPI
import MinkowskiContent.Scale.Cubes

/-!
# Cube assembly (packet MA-6): definitions and deterministic counting facts

Blueprint A §A13.0 (definitions), the deterministic half of §A13.1 (telescoping) and the elementary facts used in
§A13.5–A13.9. For a closed cube `C = cube a s` (corner `a`, side `s`) and its open triple `3C = tripleCube a s`:

* `tcount D a s ε = N_ε(C; D^{3C})` (internal closed balls, centres in `3C`);
* `scount ρ D a s ε = ∫ ρ(v) N_{vε}(C; D^{3C}) dv` (`ℝ≥0∞`), the smoothed count `N̄_ε(C)`;
* `vbar ρ D a s ε = N̄_ε(C) − 1` (real), `chiBar ρ m D a s ε = V̄_ε(C) − Σ_{children C'} V̄_ε(C')` (the `m`-adic children
  `descCorner a s m 1 κ`, side `s / m ^ 1`);
* `IsRadDensity ρ vl vu`: a smooth probability density on `ℝ` supported in `[vl, vu] ⊂ (0, ∞)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

namespace MinkowskiContent.Cube

open HigherDimLQGMetric (ContMetric diamIn)
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Scale (cube_nonempty cube_subset_tripleCube isOpen_tripleCube isCompact_cube)
open MinkowskiContent.Boundary (descIdx descCorner)

variable {d : ℕ}

/-! ## Radius densities -/

/-- A smooth probability density on `ℝ` with support in `[vl, vu] ⊂ (0, ∞)` (blueprint A §A13.0). -/
structure IsRadDensity (ρ : ℝ → ℝ) (vl vu : ℝ) : Prop where
  pos : 0 < vl
  le : vl ≤ vu
  smooth : ContDiff ℝ ∞ ρ
  nonneg : ∀ v, 0 ≤ ρ v
  support : ∀ v, ρ v ≠ 0 → v ∈ Icc vl vu
  integral : ∫ v, ρ v = 1

namespace IsRadDensity

variable {ρ : ℝ → ℝ} {vl vu : ℝ}

theorem continuous (hρ : IsRadDensity ρ vl vu) : Continuous ρ := hρ.smooth.continuous

theorem measurable (hρ : IsRadDensity ρ vl vu) : Measurable ρ := hρ.continuous.measurable

theorem eq_zero_of_notMem (hρ : IsRadDensity ρ vl vu) {v : ℝ} (hv : v ∉ Icc vl vu) : ρ v = 0 := by
  by_contra h; exact hv (hρ.support v h)

theorem integrable (hρ : IsRadDensity ρ vl vu) : Integrable ρ := by
  by_contra h
  have := integral_undef h
  rw [hρ.integral] at this
  exact one_ne_zero this

theorem lintegral_eq_one (hρ : IsRadDensity ρ vl vu) : ∫⁻ v, ENNReal.ofReal (ρ v) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hρ.integrable (Eventually.of_forall hρ.nonneg), hρ.integral,
    ENNReal.ofReal_one]

/-- `∫ ρ(v) F(v) dv` for `F` constant on the support. -/
theorem lintegral_mul_const_on (hρ : IsRadDensity ρ vl vu) {F : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hF : ∀ v ∈ Icc vl vu, F v = c) : ∫⁻ v, ENNReal.ofReal (ρ v) * F v = c := by
  calc ∫⁻ v, ENNReal.ofReal (ρ v) * F v = ∫⁻ v, ENNReal.ofReal (ρ v) * c := by
        refine lintegral_congr fun v => ?_
        by_cases hv : v ∈ Icc vl vu
        · rw [hF v hv]
        · rw [hρ.eq_zero_of_notMem hv, ENNReal.ofReal_zero, zero_mul, zero_mul]
    _ = c := by rw [lintegral_mul_const _ hρ.measurable.ennreal_ofReal, hρ.lintegral_eq_one, one_mul]

/-- Monotone comparison: `F ≤ G` on the support gives `∫ ρ F ≤ ∫ ρ G`. -/
theorem lintegral_mono_on (hρ : IsRadDensity ρ vl vu) {F G : ℝ → ℝ≥0∞}
    (hFG : ∀ v ∈ Icc vl vu, F v ≤ G v) :
    ∫⁻ v, ENNReal.ofReal (ρ v) * F v ≤ ∫⁻ v, ENNReal.ofReal (ρ v) * G v := by
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ Icc vl vu
  · exact mul_le_mul_right (hFG v hv) _
  · rw [hρ.eq_zero_of_notMem hv, ENNReal.ofReal_zero, zero_mul, zero_mul]

end IsRadDensity

/-! ## Counts -/

/-- `N_ε(C; D^{3C})` for `C = cube a s`. -/
def tcount (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) : ℕ∞ :=
  internalCoverNum D (tripleCube a s) ε (cube a s)

/-- The smoothed count `N̄_ε(C) = ∫ ρ(v) N_{vε}(C; D^{3C}) dv`. -/
def scount (ρ : ℝ → ℝ) (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (ρ v) * (tcount D a s (v * ε) : ℝ≥0∞)

/-- `V̄_ε(C) = N̄_ε(C) − 1`. -/
def vbar (ρ : ℝ → ℝ) (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) : ℝ := (scount ρ D a s ε).toReal - 1

/-- The smoothed characteristic `χ̄_ε(C) = V̄_ε(C) − Σ_{children} V̄_ε(C')`. -/
def chiBar (ρ : ℝ → ℝ) (m : ℕ) (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) : ℝ :=
  vbar ρ D a s ε - ∑ κ ∈ descIdx d m 1, vbar ρ D (descCorner a s m 1 κ) (s / m ^ 1) ε

theorem one_le_internalCoverNum {D : ContMetric d} {U C : Set (Rd d)} (hC : C.Nonempty) (ε : ℝ) :
    1 ≤ internalCoverNum D U ε C := by
  obtain ⟨x, hx⟩ := hC
  refine le_iInf₂ fun S _ => le_iInf fun hS => ?_
  obtain ⟨c, hc, -⟩ := hS x hx
  exact Set.one_le_encard_iff_nonempty.2 ⟨c, hc⟩

theorem one_le_tcount (D : ContMetric d) (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) (ε : ℝ) : 1 ≤ tcount D a s ε :=
  one_le_internalCoverNum (cube_nonempty hs) ε

theorem tcount_lt_top {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    tcount D a s ε < ⊤ :=
  Coarse.internalCoverNum_lt_top hD (isOpen_tripleCube a s) (isCompact_cube a s)
    (cube_subset_tripleCube hs) hε

theorem tcount_anti (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) {ε ε' : ℝ} (h : ε ≤ ε') :
    tcount D a s ε' ≤ tcount D a s ε :=
  Coarse.internalCoverNum_anti_radius D _ _ h

theorem tcount_eq_one {D : ContMetric d} (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s)
    (h : diamIn D (tripleCube a s) (cube a s) ≤ ENNReal.ofReal ε) : tcount D a s ε = 1 :=
  le_antisymm (Coarse.internalCoverNum_le_one_of_diamIn_le (cube_subset_tripleCube hs) h)
    (one_le_tcount D a hs.le ε)

section Smoothed

variable {ρ : ℝ → ℝ} {vl vu : ℝ}

theorem one_le_scount (hρ : IsRadDensity ρ vl vu) (D : ContMetric d) (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (ε : ℝ) : 1 ≤ scount ρ D a s ε := by
  calc (1 : ℝ≥0∞) = ∫⁻ v, ENNReal.ofReal (ρ v) * 1 := (hρ.lintegral_mul_const_on fun _ _ => rfl).symm
    _ ≤ scount ρ D a s ε := lintegral_mono fun v => mul_le_mul_right (by
        have := one_le_tcount D a hs (v * ε)
        rw [← ENat.toENNReal_one]; exact ENat.toENNReal_le.2 this) _

theorem scount_le_tcount (hρ : IsRadDensity ρ vl vu) (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) : scount ρ D a s ε ≤ tcount D a s (vl * ε) := by
  calc scount ρ D a s ε ≤ ∫⁻ v, ENNReal.ofReal (ρ v) * (tcount D a s (vl * ε) : ℝ≥0∞) :=
        hρ.lintegral_mono_on fun v hv => by
          exact_mod_cast tcount_anti D a s (mul_le_mul_of_nonneg_right hv.1 hε)
    _ = tcount D a s (vl * ε) := hρ.lintegral_mul_const_on fun _ _ => rfl

theorem scount_lt_top (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) : scount ρ D a s ε < ⊤ := by
  refine (scount_le_tcount hρ D a s hε.le).trans_lt ?_
  have := tcount_lt_top hD a hs (mul_pos hρ.pos hε)
  exact_mod_cast this

theorem scount_eq_one (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 ≤ ε) (h : diamIn D (tripleCube a s) (cube a s) ≤ ENNReal.ofReal (vl * ε)) : scount ρ D a s ε = 1 :=
  hρ.lintegral_mul_const_on fun v hv => by
    rw [tcount_eq_one a hs (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hv.1 hε)))]
    simp

theorem vbar_eq_zero (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 ≤ ε) (h : diamIn D (tripleCube a s) (cube a s) ≤ ENNReal.ofReal (vl * ε)) : vbar ρ D a s ε = 0 := by
  rw [vbar, scount_eq_one hρ a hs hε h, ENNReal.toReal_one, sub_self]

theorem scount_anti (hρ : IsRadDensity ρ vl vu) (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) {ε ε' : ℝ}
    (h : ε ≤ ε') : scount ρ D a s ε' ≤ scount ρ D a s ε :=
  hρ.lintegral_mono_on fun v hv => by
    exact_mod_cast tcount_anti D a s (mul_le_mul_of_nonneg_left h (hρ.pos.le.trans hv.1))

end Smoothed

/-! ## Descendants and the telescope -/

theorem mem_descIdx {m n : ℕ} {κ : Fin d → ℕ} : κ ∈ descIdx d m n ↔ ∀ i, κ i < m ^ n := by
  simp [descIdx, Fintype.mem_piFinset]

/-- Level-`(n+1)` descendants are the children of level-`n` descendants:
`Σ_{κ' ∈ D_{n+1}} f(κ') = Σ_{κ ∈ D_n} Σ_{λ ∈ D_1} f(m κ + λ)`. -/
theorem sum_descIdx_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 0 < m) (n : ℕ) (f : (Fin d → ℕ) → M) :
    ∑ κ' ∈ descIdx d m (n + 1), f κ' =
      ∑ κ ∈ descIdx d m n, ∑ l ∈ descIdx d m 1, f (fun i => m * κ i + l i) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => fun i => m * p.1 i + p.2 i) (fun κ' => (fun i => κ' i / m, fun i => κ' i % m))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, mem_descIdx, pow_one] at hp ⊢
    intro i
    have h1 := hp.1 i; have h2 := hp.2 i
    calc m * p.1 i + p.2 i < m * p.1 i + m := by omega
      _ = m * (p.1 i + 1) := by ring
      _ ≤ m * m ^ n := Nat.mul_le_mul_left _ h1
      _ = m ^ (n + 1) := by ring
  · intro κ' hκ'
    simp only [Finset.mem_product, mem_descIdx, pow_one] at hκ' ⊢
    refine ⟨fun i => ?_, fun i => Nat.mod_lt _ hm⟩
    have := hκ' i
    rw [pow_succ] at this
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)
  · intro p hp
    simp only [Finset.mem_product, mem_descIdx, pow_one] at hp
    ext i
    · simp only; rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (hp.2 i), zero_add]
    · simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp.2 i)]
  · intro κ' _
    funext i
    exact Nat.div_add_mod (κ' i) m
  · intro _ _; rfl

theorem descCorner_succ (a : Fin d → ℝ) (s : ℝ) {m : ℕ} (hm : 0 < m) (n : ℕ) (κ l : Fin d → ℕ) :
    descCorner (descCorner a s m n κ) (s / m ^ n) m 1 l = descCorner a s m (n + 1) (fun i => m * κ i + l i) := by
  funext i
  simp only [descCorner, pow_succ]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp
  ring

theorem div_pow_succ (s : ℝ) (m n : ℕ) : s / m ^ n / m ^ 1 = s / m ^ (n + 1) := by
  rw [pow_one, pow_succ, div_div]

/-- **The finite telescope (13.1)**: `Σ_{n<N} Σ_{C' ∈ 𝒟_n} χ̄(C') = V̄(C) − Σ_{C'' ∈ 𝒟_N} V̄(C'')`. -/
theorem sum_chiBar_desc (ρ : ℝ → ℝ) {m : ℕ} (hm : 0 < m) (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ κ ∈ descIdx d m n, chiBar ρ m D (descCorner a s m n κ) (s / m ^ n) ε =
      vbar ρ D a s ε - ∑ κ ∈ descIdx d m N, vbar ρ D (descCorner a s m N κ) (s / m ^ N) ε := by
  induction N with
  | zero =>
    have h0 : descIdx d m 0 = {fun _ => 0} := by
      ext κ; simp only [mem_descIdx, pow_zero, Nat.lt_one_iff, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => by rw [h]⟩
    rw [h0, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty]
    have : descCorner a s m 0 (fun _ => 0) = a := by funext i; simp [descCorner]
    rw [this, pow_zero, div_one, sub_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, sum_descIdx_succ hm N]
    simp only [chiBar, Finset.sum_sub_distrib, descCorner_succ a s hm, div_pow_succ]
    ring

end MinkowskiContent.Cube
