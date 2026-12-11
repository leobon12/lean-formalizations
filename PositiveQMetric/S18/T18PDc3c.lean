import PositiveQMetric.S18.Assembly
import PositiveQMetric.S18.AssemblyCover
import PositiveQMetric.S18.PathInsertCoresD
import PositiveQMetric.S21.LabelColor
import PositiveQMetric.S18.T18PDc3a

/-!
# D3c-HeavyBin: the heavy-bin count (13.26) (finishing plan D3c, field 4)

Target: the counting part of `hlabCR` in `S18PairPredecessorDataRPdC` (`S18/PathInsertFieldDC.lean`):
`∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L, L.S0 ⊆ grid ε R e b ∧ v₀/(log ε⁻¹)² ≤ |L.S0| · assemblyQ b`,
Proposition 13.31, display (13.26), text lines 4413–4422 (PDF p. 83):
"Its outer visit intervals have lengths at most `A s_i`. Summing and binning by radius, disjoint
spatial color, profile, and dyadic unit gives `N` visited labels with
`ε^{B₀}/2 ≤ q ≤ ε^{θ₀}`, `s_i ∈ [qS, 2qS]`, `N q ≥ v_ε := c(log ε⁻¹)^{-2}`."

Everything here is **deterministic, at one realization**. The per-time cover (D3a's output), the
unit range of the covering labels and the grid membership are hypotheses; the binning is
constructed:

* `t18pdc3cRadIdx`: the radius index of a level of the window `Win(ε,R)` (offset from its bottom
  level), `< ⌊log₆₄ ε⁻¹⌋₊ + 1` and injective on the window (`t18pdc3c_radIdx_lt`, `_inj`);
* `t18pdc3cUnitIdx`: the dyadic unit index `⌈log₂(S/s)⌉₊`, so `q S ≤ s ≤ 2 q S` for
  `q = 2^{-n} = assemblyQ` (`t18pdc3c_unitIdx_spec`);
* `t18pdc3cKey`: the bin (radius index, colour, profile, unit index); `t18pdc3c_key_mem`: for a
  window level and `ε^{B₀} S ≤ s ≤ ε^{θ₀} S` the key lies in `assemblyBins nc J B₀ θ₀ ε` and the unit
  is dyadic in it; `t18pdc3c_key_eq`: equal keys have equal level, colour and profile;
* `t18pdc3c_bins_card_le`: `|assemblyBins| ≤ (C_B + 1)(log ε⁻¹)²` for `ε < e⁻¹`;
* **`t18pdc3c_heavyBin`**: the heavy bin (13.26) on any crossing portion `[u, v]` of length
  `≥ ℓ₀ S`: a bin `b ∈ assemblyBins`, labels `S0 ⊆ grid b` with `v₀/(log ε⁻¹)² ≤ |S0| q_b`, one key,
  pairwise disjoint visit intervals, units in `[q_b S, 2 q_b S]`, whenever
  `v₀ ≤ ℓ₀/(12 A (C_B + 1))`;
* the core's count fields from the heavy bin: `t18pdc3c_hNk` (`2k ≤ |S0|`), `t18pdc3c_hN`
  (the mesoscopic separation count `2⌊Λ/(aqS)⌋k(k−1)+1 ≤ |S0|`), `t18pdc3c_herror`
  (`δ/q ≤ C(a/2)/4`), `t18pdc3c_hθL` (`(a/2)kqS ≤ Lc`), `t18pdc3c_hmLB` (`a q S ≤ m`).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-! ## Bin keys -/

/-- The radius index of a level `j` of the window `Win(ε,R)`: its offset from the bottom level
`⌈log₆₄(ε²R)⌉`. -/
def t18pdc3cRadIdx (ε R : ℝ) (j : ℤ) : ℕ := (j - ⌈Real.logb 64 (ε ^ 2 * R)⌉).toNat

/-- The dyadic unit index `n = ⌈log₂(S/s)⌉₊`: `2^{-n} S ≤ s ≤ 2·2^{-n} S` when `0 < s ≤ S`. -/
def t18pdc3cUnitIdx (S s : ℝ) : ℕ := ⌈Real.logb 2 (S / s)⌉₊

/-- The bin of a label: radius index, colour, profile and dyadic unit index. -/
def t18pdc3cKey {nc J : ℕ} (ε R S : ℝ) (lev : ℤ) (col : Fin nc) (prof : Fin J) (s : ℝ) :
    ℕ × Fin nc × Fin J × ℕ :=
  (t18pdc3cRadIdx ε R lev, col, prof, t18pdc3cUnitIdx S s)

/-- The bin-count constant `C_B + 1`, with `C_B` the constant of `assemblyBins_cardinality`. -/
def t18pdc3cCB (nc J : ℕ) (B₀ : ℝ) : ℝ :=
  nc * J * (1 / Real.log 64 + 1) * (B₀ / Real.log 2 + 2) + 1

theorem t18pdc3cCB_pos (nc J : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) : 0 < t18pdc3cCB nc J B₀ := by
  unfold t18pdc3cCB
  have h64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- The window's width in base-64 logarithms. -/
theorem t18pdc3c_logb_diff {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    Real.logb 64 (ε * R) - Real.logb 64 (ε ^ 2 * R) = Real.logb 64 ε⁻¹ := by
  rw [Real.logb_mul hε.ne' hR.ne', Real.logb_mul (pow_ne_zero 2 hε.ne') hR.ne', Real.logb_pow,
    Real.logb_inv]
  push_cast
  ring

/-- The radius index of a window level is `< ⌊log₆₄ ε⁻¹⌋₊ + 1`. -/
theorem t18pdc3c_radIdx_lt {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {j : ℤ} (hj : j ∈ scaleWin ε R) :
    t18pdc3cRadIdx ε R j < ⌊Real.logb 64 ε⁻¹⌋₊ + 1 := by
  unfold t18pdc3cRadIdx
  rw [s4c_scaleWin_eq_Icc hε hR] at hj
  obtain ⟨h1, h2⟩ := hj
  have hd := t18pdc3c_logb_diff hε hR
  set x := Real.logb 64 (ε ^ 2 * R) with hx
  set y := Real.logb 64 (ε * R) with hy
  have hnn : 0 ≤ j - ⌈x⌉ := by omega
  have hreal : (((j - ⌈x⌉ : ℤ)) : ℝ) ≤ Real.logb 64 ε⁻¹ := by
    have a1 : ((j : ℤ) : ℝ) ≤ y := le_trans (by exact_mod_cast h2) (Int.floor_le y)
    have a2 : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
    push_cast
    linarith
  have hle : (j - ⌈x⌉).toNat ≤ ⌊Real.logb 64 ε⁻¹⌋₊ := by
    apply Nat.le_floor
    have e : (((j - ⌈x⌉).toNat : ℕ) : ℝ) = (((j - ⌈x⌉ : ℤ)) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    rw [e]
    exact hreal
  omega

/-- The radius index is injective on the window. -/
theorem t18pdc3c_radIdx_inj {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {j j' : ℤ}
    (hj : j ∈ scaleWin ε R) (hj' : j' ∈ scaleWin ε R)
    (h : t18pdc3cRadIdx ε R j = t18pdc3cRadIdx ε R j') : j = j' := by
  rw [s4c_scaleWin_eq_Icc hε hR] at hj hj'
  unfold t18pdc3cRadIdx at h
  have := hj.1
  have := hj'.1
  omega

/-- **The dyadic unit index** puts `s` in `[q S, 2 q S]`, `q = 2^{-n}`. -/
theorem t18pdc3c_unitIdx_spec {S s : ℝ} (hs : 0 < s) (hsS : s ≤ S) :
    (2 : ℝ) ^ (-(t18pdc3cUnitIdx S s : ℝ)) * S ≤ s ∧
      s ≤ 2 * (2 : ℝ) ^ (-(t18pdc3cUnitIdx S s : ℝ)) * S := by
  have hS : 0 < S := hs.trans_le hsS
  have hx0 : 0 ≤ Real.logb 2 (S / s) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hs).2 hsS)
  have hn1 : Real.logb 2 (S / s) ≤ (t18pdc3cUnitIdx S s : ℝ) := Nat.le_ceil _
  have hn2 : (t18pdc3cUnitIdx S s : ℝ) < Real.logb 2 (S / s) + 1 := Nat.ceil_lt_add_one hx0
  set n := t18pdc3cUnitIdx S s with hn
  have h2x : (2 : ℝ) ^ (Real.logb 2 (S / s)) = S / s :=
    Real.rpow_logb (by norm_num) (by norm_num) (div_pos hS hs)
  have hpos : (0 : ℝ) < 2 ^ (n : ℝ) := by positivity
  have hinv : (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ (n : ℝ))⁻¹ := Real.rpow_neg (by norm_num) _
  constructor
  · have h1 : S / s ≤ 2 ^ (n : ℝ) := by
      rw [← h2x]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn1
    rw [div_le_iff₀ hs] at h1
    rw [hinv, inv_mul_eq_div, div_le_iff₀ hpos]
    linarith
  · have h1 : (2 : ℝ) ^ (n : ℝ) < 2 ^ (Real.logb 2 (S / s) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn2
    rw [Real.rpow_add (by norm_num), Real.rpow_one, h2x] at h1
    have h3 : s * 2 ^ (n : ℝ) ≤ 2 * S := by
      have := mul_lt_mul_of_pos_left h1 hs
      have e : s * (S / s * 2) = 2 * S := by field_simp
      linarith
    have e2 : 2 * ((2 : ℝ) ^ (n : ℝ))⁻¹ * S = 2 * S / 2 ^ (n : ℝ) := by ring
    rw [hinv, e2, le_div_iff₀ hpos]
    exact h3

/-- **The key of a covering label lies in the bins.** For a window level and a unit with
`ε^{B₀} S ≤ s ≤ ε^{θ₀} S`, the key is in `assemblyBins nc J B₀ θ₀ ε` and `s ∈ [q S, 2 q S]`. -/
theorem t18pdc3c_key_mem {nc J : ℕ} {B₀ θ₀ ε R S : ℝ} (hθ₀ : 0 ≤ θ₀) (hε : 0 < ε) (hε1 : ε < 1)
    (hR : 0 < R) (hS : 0 < S) {lev : ℤ} (hlev : lev ∈ scaleWin ε R) (col : Fin nc)
    (prof : Fin J) {s : ℝ} (hlo : ε ^ B₀ * S ≤ s) (hhi : s ≤ ε ^ θ₀ * S) :
    t18pdc3cKey ε R S lev col prof s ∈ assemblyBins nc J B₀ θ₀ ε ∧
      assemblyQ (t18pdc3cKey ε R S lev col prof s) * S ≤ s ∧
      s ≤ 2 * assemblyQ (t18pdc3cKey ε R S lev col prof s) * S := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hlo
  have hθ1 : ε ^ θ₀ ≤ 1 := Real.rpow_le_one hε.le hε1.le hθ₀
  have hsS : s ≤ S := hhi.trans (by nlinarith)
  obtain ⟨hq1, hq2⟩ := t18pdc3c_unitIdx_spec hs hsS
  have hQ : assemblyQ (t18pdc3cKey ε R S lev col prof s) =
      (2 : ℝ) ^ (-(t18pdc3cUnitIdx S s : ℝ)) := rfl
  refine ⟨?_, by rw [hQ]; exact hq1, by rw [hQ]; exact hq2⟩
  -- the unit index range
  have hεB : 0 < ε ^ B₀ := Real.rpow_pos_of_pos hε _
  have hSs : S / s ≤ ε⁻¹ ^ B₀ := by
    rw [Real.inv_rpow hε.le, div_le_iff₀ hs]
    calc S = (ε ^ B₀)⁻¹ * (ε ^ B₀ * S) := by field_simp
      _ ≤ (ε ^ B₀)⁻¹ * s := mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hεB.le)
  have hlogle : Real.logb 2 (S / s) ≤ B₀ * Real.logb 2 ε⁻¹ := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.2 hε)]
    exact Real.logb_le_logb_of_le (by norm_num) (div_pos hS hs) hSs
  have hy0 : 0 ≤ B₀ * Real.logb 2 ε⁻¹ := le_trans
    (Real.logb_nonneg (by norm_num) ((one_le_div hs).2 hsS)) hlogle
  have hidx : t18pdc3cUnitIdx S s < ⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2 := by
    have h1 : t18pdc3cUnitIdx S s ≤ ⌈B₀ * Real.logb 2 ε⁻¹⌉₊ := Nat.ceil_mono hlogle
    have h2 : ⌈B₀ * Real.logb 2 ε⁻¹⌉₊ ≤ ⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 1 :=
      Nat.ceil_le_floor_add_one _
    omega
  have hqle : assemblyQ (t18pdc3cKey ε R S lev col prof s) ≤ ε ^ θ₀ := by
    rw [hQ]
    have := hq1.trans hhi
    exact le_of_mul_le_mul_right this hS
  simp only [assemblyBins, s18b2Bins, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, true_and]
  refine ⟨⟨t18pdc3c_radIdx_lt hε hR hlev, hidx⟩, hqle⟩

/-- Equal keys of window levels have equal level, colour and profile. -/
theorem t18pdc3c_key_eq {nc J : ℕ} {ε R S : ℝ} (hε : 0 < ε) (hR : 0 < R) {l l' : ℤ}
    (hl : l ∈ scaleWin ε R) (hl' : l' ∈ scaleWin ε R) {c c' : Fin nc} {k k' : Fin J} {s s' : ℝ}
    (h : t18pdc3cKey ε R S l c k s = t18pdc3cKey ε R S l' c' k' s') :
    l = l' ∧ c = c' ∧ k = k' := by
  simp only [t18pdc3cKey, Prod.mk.injEq] at h
  exact ⟨t18pdc3c_radIdx_inj hε hR hl hl' h.1, h.2.1, h.2.2.1⟩

/-! ## The number of bins -/

/-- `1 < log ε⁻¹` for `0 < ε < e⁻¹`. -/
theorem t18pdc3c_one_lt_log {ε : ℝ} (hε : 0 < ε) (hεe : ε < Real.exp (-1)) :
    1 < Real.log ε⁻¹ := by
  rw [Real.log_inv]
  have := (Real.log_lt_iff_lt_exp hε).2 hεe
  linarith

/-- **The bins number at most `(C_B + 1)(log ε⁻¹)²`** for `0 < ε < e⁻¹`. -/
theorem t18pdc3c_bins_card_le (nc J : ℕ) {B₀ θ₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε)
    (hεe : ε < Real.exp (-1)) :
    ((assemblyBins nc J B₀ θ₀ ε).card : ℝ) ≤ t18pdc3cCB nc J B₀ * (Real.log ε⁻¹) ^ 2 := by
  have h := assemblyBins_cardinality nc J (θ₀ := θ₀) hB₀ ε ⟨hε, hεe⟩
  have hl : 0 ≤ (Real.log ε⁻¹) ^ 2 := sq_nonneg _
  have e : t18pdc3cCB nc J B₀ * (Real.log ε⁻¹) ^ 2 =
      nc * J * (1 / Real.log 64 + 1) * (B₀ / Real.log 2 + 2) * (Real.log ε⁻¹) ^ 2 +
        (Real.log ε⁻¹) ^ 2 := by
    unfold t18pdc3cCB; ring
  rw [e]
  linarith

/-! ## The heavy bin (13.26) -/

/-- **The heavy-bin count (13.26)** at one realization. Let the central half of a crossing portion
`[u, v]` (length `≥ ℓ₀ S`) be covered by the open outer visit intervals `(α i, β i)` of labels `i`,
with `β i − α i ≤ A s i`; let every covering label have a window level `lev i`, a colour, a
profile, a unit `ε^{B₀} S ≤ s i ≤ ε^{θ₀} S`, and lie in the deterministic grid of its key. Then for
`v₀ ≤ ℓ₀/(12 A (C_B + 1))` there are a bin `b ∈ assemblyBins nc J B₀ θ₀ ε` and labels `S0 ⊆ grid b`
with `v₀/(log ε⁻¹)² ≤ |S0| q_b`, all of key `b` (one radius, colour, profile and dyadic unit), with
pairwise disjoint visit intervals and units in `[q_b S, 2 q_b S]`. -/
theorem t18pdc3c_heavyBin {ι Lab : Type*} [DecidableEq Lab] (lab : ι → Lab)
    (hlab : Function.Injective lab) (nc J : ℕ) {B₀ θ₀ ε R : ℝ} (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀)
    (hε : 0 < ε) (hεe : ε < Real.exp (-1)) (hR : 0 < R)
    (lev : ι → ℤ) (col : ι → Fin nc) (prof : ι → Fin J) (α β s : ι → ℝ)
    (grid : ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    {u v A S ℓ₀ v₀ : ℝ} (hA : 0 < A) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (huv : ℓ₀ * S ≤ v - u)
    (hcover : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      ∃ i, α i < t ∧ t < β i ∧ β i - α i ≤ A * s i)
    (hlev : ∀ i, lev i ∈ scaleWin ε R) (hlo : ∀ i, ε ^ B₀ * S ≤ s i)
    (hhi : ∀ i, s i ≤ ε ^ θ₀ * S)
    (hgrid : ∀ i, lab i ∈ grid (t18pdc3cKey ε R S (lev i) (col i) (prof i) (s i)))
    (hv₀ : v₀ ≤ ℓ₀ / (12 * A * t18pdc3cCB nc J B₀)) :
    ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid b ∧
      v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
      ∃ Λ : Finset ι, S0 = Λ.map ⟨lab, hlab⟩ ∧
        (∀ i ∈ Λ, t18pdc3cKey ε R S (lev i) (col i) (prof i) (s i) = b) ∧
        (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → Disjoint (Icc (α i) (β i)) (Icc (α j) (β j))) ∧
        (∀ i ∈ Λ, assemblyQ b * S ≤ s i ∧ s i ≤ 2 * assemblyQ b * S) := by
  have hε1 : ε < 1 := hεe.trans (by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this)
  have hlog := t18pdc3c_one_lt_log hε hεe
  have hCB := t18pdc3cCB_pos nc J hB₀
  have hK : 0 < t18pdc3cCB nc J B₀ * (Real.log ε⁻¹) ^ 2 := by positivity
  have hkey := fun i => t18pdc3c_key_mem (nc := nc) (J := J) (B₀ := B₀) hθ₀ hε hε1 hR hS (hlev i)
    (col i) (prof i) (hlo i) (hhi i)
  have hcov' : ∀ t ∈ Icc ((v - u) / 4) (3 * (v - u) / 4),
      ∃ i, α i - u < t ∧ t < β i - u ∧ (β i - u) - (α i - u) ≤ A * s i := by
    intro t ht
    obtain ⟨i, h1, h2, h3⟩ := hcover (t + u) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨i, by linarith, by linarith, by linarith⟩
  have hv : v₀ / (Real.log ε⁻¹) ^ 2 ≤
      ℓ₀ / (12 * A * (t18pdc3cCB nc J B₀ * (Real.log ε⁻¹) ^ 2)) := by
    have e : ℓ₀ / (12 * A * (t18pdc3cCB nc J B₀ * (Real.log ε⁻¹) ^ 2)) =
        ℓ₀ / (12 * A * t18pdc3cCB nc J B₀) / (Real.log ε⁻¹) ^ 2 := by
      rw [div_div]; ring_nf
    rw [e]
    exact div_le_div_of_nonneg_right hv₀ (sq_nonneg _)
  obtain ⟨b, hb, S0, hS0, hcount, Λ, hΛ, hkeyb, hdisj, hunit⟩ := heavy_bin_of_cover lab hlab
    (fun i => α i - u) (fun i => β i - u) s
    (fun i => t18pdc3cKey ε R S (lev i) (col i) (prof i) (s i))
    (assemblyBins nc J B₀ θ₀ ε) assemblyQ grid hA hS hℓ₀ hK huv hcov' (fun i => (hkey i).1)
    (t18pdc3c_bins_card_le nc J hB₀ hε hεe) (fun i => ⟨(hkey i).2.1, (hkey i).2.2⟩) hgrid hv
  refine ⟨b, hb, S0, hS0, hcount, Λ, hΛ, hkeyb, ?_, hunit⟩
  intro i hi j hj hij
  have h := hdisj i hi j hj hij
  rw [Set.disjoint_left] at h ⊢
  intro x hx hx'
  exact h (a := x - u) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- In the heavy bin, any two labels have the same level, colour and profile. -/
theorem t18pdc3c_heavyBin_same {ι : Type*} {nc J : ℕ} {ε R S : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (lev : ι → ℤ) (col : ι → Fin nc) (prof : ι → Fin J) (s : ι → ℝ)
    (hlev : ∀ i, lev i ∈ scaleWin ε R) {Λ : Finset ι} {b : ℕ × Fin nc × Fin J × ℕ}
    (hkeyb : ∀ i ∈ Λ, t18pdc3cKey ε R S (lev i) (col i) (prof i) (s i) = b) :
    ∀ i ∈ Λ, ∀ j ∈ Λ, lev i = lev j ∧ col i = col j ∧ prof i = prof j := fun i hi j hj =>
  t18pdc3c_key_eq hε hR (hlev i) (hlev j) ((hkeyb i hi).trans (hkeyb j hj).symm)


/-! ## The unit range of a bin -/

/-- Every bin's unit is `≤ ε^{θ₀}`. -/
theorem t18pdc3c_assemblyQ_le {nc J : ℕ} {B₀ θ₀ ε : ℝ} {b : ℕ × Fin nc × Fin J × ℕ}
    (hb : b ∈ assemblyBins nc J B₀ θ₀ ε) : assemblyQ b ≤ ε ^ θ₀ :=
  (Finset.mem_filter.mp hb).2

/-- Every bin's unit is `≥ ε^{B₀}/2` (`0 < ε < 1`, `B₀ ≥ 0`). -/
theorem t18pdc3c_assemblyQ_ge {nc J : ℕ} {B₀ θ₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε) (hε1 : ε < 1)
    {b : ℕ × Fin nc × Fin J × ℕ} (hb : b ∈ assemblyBins nc J B₀ θ₀ ε) :
    ε ^ B₀ / 2 ≤ assemblyQ b := by
  have h := assemblyBin_ratio hB₀ hε hε1 hb
  have hq := assemblyQ_pos b
  rw [div_le_iff₀ hq, Real.rpow_add hε, Real.rpow_one] at h
  have h2 : ε ^ B₀ ≤ 2 * assemblyQ b := by
    have h3 : ε * ε ^ B₀ ≤ ε * (2 * assemblyQ b) := by linarith
    exact le_of_mul_le_mul_left h3 hε
  linarith

/-! ## The upper unit bound from occupation and the crossing charge -/

/-- **The upper unit bound** (text 4420–4421, "occupation and an untouched local crossing
charge"): a visited label pays its crossing charge `aH s` within a crossing of time `T` (unit-speed
path), occupation bounds `T ≤ C_occ ε^{θ₁} S`, and `C_occ ε^{θ₁} ≤ aH ε^{θ₀}` (small `ε`, `θ₀ < θ₁`)
give `s ≤ ε^{θ₀} S`. -/
theorem t18pdc3c_unitHi_of_charge {aH s T Cocc ε θ₀ θ₁ S : ℝ} (haH : 0 < aH) (hS : 0 ≤ S)
    (hcharge : aH * s ≤ T) (hocc : T ≤ Cocc * ε ^ θ₁ * S)
    (hsmall : Cocc * ε ^ θ₁ ≤ aH * ε ^ θ₀) : s ≤ ε ^ θ₀ * S := by
  have h1 : aH * s ≤ aH * (ε ^ θ₀ * S) := by
    calc aH * s ≤ Cocc * ε ^ θ₁ * S := hcharge.trans hocc
      _ ≤ aH * ε ^ θ₀ * S := mul_le_mul_of_nonneg_right hsmall hS
      _ = aH * (ε ^ θ₀ * S) := by ring
  exact le_of_mul_le_mul_left h1 haH

/-! ## The survivor core's count fields from the heavy bin -/

/-- **`hNk` from (13.26)**: `v₀/L ≤ N q`, `q ≤ e` and `2k e L ≤ v₀` give `2k ≤ N`
(`L = (log ε⁻¹)²`, `e = ε^{θ₀}`). -/
theorem t18pdc3c_hNk {N k : ℕ} {q v₀ L e : ℝ} (hq : 0 < q) (hqe : q ≤ e) (hL : 0 < L)
    (hcount : v₀ / L ≤ N * q) (hsmall : 2 * k * e * L ≤ v₀) : 2 * k ≤ N := by
  have h1 : v₀ ≤ N * q * L := by rwa [div_le_iff₀ hL] at hcount
  have hqL : 0 < q * L := mul_pos hq hL
  have a1 : (2 * (k : ℝ)) * (q * L) ≤ 2 * k * e * L := by
    have e1 : (2 * (k : ℝ)) * (q * L) = 2 * k * q * L := by ring
    rw [e1]
    gcongr
  have a2 : (2 * (k : ℝ)) * (q * L) ≤ (N : ℝ) * (q * L) := by
    have e2 : (N : ℝ) * (q * L) = N * q * L := by ring
    rw [e2]
    linarith
  have := le_of_mul_le_mul_right a2 hqL
  exact_mod_cast this

/-- **`hN`, the mesoscopic separation count, from (13.26)** (text 4423–4426: "one label excludes
at most `C(ε^{νβ} + δ)/q` others, whereas `N q ≥ v_ε`"): with the span `Λ ≤ λ S`, `v₀/L ≤ N q`,
`q ≤ e` and `(2λ/a · k(k−1) + e) L ≤ v₀`, the core's `2⌊Λ/(aqS)⌋k(k−1) + 1 ≤ N` holds. -/
theorem t18pdc3c_hN {N k : ℕ} {q v₀ L Λ a S lsp e : ℝ} (hq : 0 < q) (ha : 0 < a) (hS : 0 < S)
    (hL : 0 < L) (hΛ0 : 0 ≤ Λ) (hqe : q ≤ e) (hcount : v₀ / L ≤ N * q) (hΛ : Λ ≤ lsp * S)
    (hsmall : (2 * lsp / a * ((k * (k - 1) : ℕ) : ℝ) + e) * L ≤ v₀) :
    2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ N := by
  set m : ℕ := k * (k - 1) with hm
  have hqS : 0 < a * q * S := by positivity
  have haq : 0 < a * q := mul_pos ha hq
  have hfl : (⌊Λ / (a * q * S)⌋₊ : ℝ) ≤ lsp / (a * q) := by
    refine (Nat.floor_le (div_nonneg hΛ0 hqS.le)).trans ?_
    rw [div_le_div_iff₀ hqS haq]
    have := mul_le_mul_of_nonneg_right hΛ haq.le
    nlinarith
  have h1 : v₀ ≤ N * q * L := by rwa [div_le_iff₀ hL] at hcount
  have h2 : 2 * lsp / a * m + q ≤ N * q := by
    have h3 : (2 * lsp / a * m + q) * L ≤ N * q * L := by
      have : (2 * lsp / a * m + q) * L ≤ (2 * lsp / a * m + e) * L := by gcongr
      linarith
    exact le_of_mul_le_mul_right h3 hL
  have h4 : (2 * (⌊Λ / (a * q * S)⌋₊ : ℝ) * m + 1 : ℝ) ≤ N := by
    have h5 : (2 * (⌊Λ / (a * q * S)⌋₊ : ℝ) * m + 1 : ℝ) ≤ 2 * (lsp / (a * q)) * m + 1 := by
      gcongr
    have e2 : 2 * (lsp / (a * q)) * m + 1 = (2 * lsp / a * m + q) / q := by
      field_simp
    rw [e2] at h5
    have h6 : (2 * lsp / a * m + q) / q ≤ N := by rw [div_le_iff₀ hq]; linarith
    linarith
  exact_mod_cast h4

/-- **`herror` from the bin**: `δ/q ≤ 2ε ≤ C(a/2)/4` (`δ = ε^{B₀+1}`, `q ≥ ε^{B₀}/2`). -/
theorem t18pdc3c_herror {nc J : ℕ} {B₀ θ₀ ε C a : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε) (hε1 : ε < 1)
    {b : ℕ × Fin nc × Fin J × ℕ} (hb : b ∈ assemblyBins nc J B₀ θ₀ ε)
    (hsmall : 2 * ε ≤ C * (a / 2) / 4) : ε ^ (B₀ + 1) / assemblyQ b ≤ C * (a / 2) / 4 :=
  (assemblyBin_ratio hB₀ hε hε1 hb).trans hsmall

/-- **`hθL` from the bin**: `θ = (a/2) k q`, `q ≤ e`, `(a/2) k e ≤ ℓ₀` and `ℓ₀ S ≤ Lc` give
`θ S ≤ Lc`. -/
theorem t18pdc3c_hθL {k : ℕ} {a q e S ℓ₀ Lc : ℝ} (ha : 0 ≤ a) (hS : 0 ≤ S) (hqe : q ≤ e)
    (hsmall : a / 2 * k * e ≤ ℓ₀) (hLc : ℓ₀ * S ≤ Lc) : a / 2 * k * q * S ≤ Lc := by
  have h1 : a / 2 * k * q ≤ a / 2 * k * e := by gcongr
  calc a / 2 * k * q * S ≤ a / 2 * k * e * S := mul_le_mul_of_nonneg_right h1 hS
    _ ≤ ℓ₀ * S := mul_le_mul_of_nonneg_right hsmall hS
    _ ≤ Lc := hLc

/-- **`hmLB` from the bin**: `q S ≤ s` and the crossing charge `m ≥ a s` give `a q S ≤ m`. -/
theorem t18pdc3c_hmLB {a q S s m : ℝ} (ha : 0 ≤ a) (hqs : q * S ≤ s) (hm : a * s ≤ m) :
    a * q * S ≤ m := by
  calc a * q * S = a * (q * S) := by ring
    _ ≤ a * s := mul_le_mul_of_nonneg_left hqs ha
    _ ≤ m := hm


/-! ## The heavy bin with the survivor core's count fields -/

/-- **D3c, assembled**: the heavy bin of `t18pdc3c_heavyBin` together with the survivor core's
count fields at `q = q_b`: `2k ≤ |S0|` (`hNk`), the separation count
`2⌊Λsp/(a q S)⌋k(k−1) + 1 ≤ |S0|` (`hN`, for a span `Λsp ≤ λ S`), `δ/q ≤ C(a/2)/4` (`herror`,
`δ = ε^{B₀+1}`) and `(a/2) k q S ≤ Lc` (`hθL`), under the smallness conditions on `ε` that the
record's `εMax₀` provides; any two labels of `S0` have the same level, colour and profile. -/
theorem t18pdc3c_heavyBinFields {ι Lab : Type*} [DecidableEq Lab] (lab : ι → Lab)
    (hlab : Function.Injective lab) (nc J : ℕ) {B₀ θ₀ ε R : ℝ} (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀)
    (hε : 0 < ε) (hεe : ε < Real.exp (-1)) (hR : 0 < R)
    (lev : ι → ℤ) (col : ι → Fin nc) (prof : ι → Fin J) (α β s : ι → ℝ)
    (grid : ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    {u v A S ℓ₀ v₀ : ℝ} (hA : 0 < A) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (huv : ℓ₀ * S ≤ v - u)
    (hcover : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      ∃ i, α i < t ∧ t < β i ∧ β i - α i ≤ A * s i)
    (hlev : ∀ i, lev i ∈ scaleWin ε R) (hlo : ∀ i, ε ^ B₀ * S ≤ s i)
    (hhi : ∀ i, s i ≤ ε ^ θ₀ * S)
    (hgrid : ∀ i, lab i ∈ grid (t18pdc3cKey ε R S (lev i) (col i) (prof i) (s i)))
    (hv₀ : v₀ ≤ ℓ₀ / (12 * A * t18pdc3cCB nc J B₀))
    {k : ℕ} {a C Λsp lsp Lc : ℝ} (ha : 0 < a) (hΛ0 : 0 ≤ Λsp) (hΛ : Λsp ≤ lsp * S)
    (hLc : ℓ₀ * S ≤ Lc)
    (hsmallk : 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : (2 * lsp / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : 2 * ε ≤ C * (a / 2) / 4) (hsmallθ : a / 2 * k * ε ^ θ₀ ≤ ℓ₀) :
    ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid b ∧
      v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
      2 * k ≤ S0.card ∧
      2 * ⌊Λsp / (a * assemblyQ b * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card ∧
      ε ^ (B₀ + 1) / assemblyQ b ≤ C * (a / 2) / 4 ∧
      a / 2 * k * assemblyQ b * S ≤ Lc ∧
      ∃ Λ : Finset ι, S0 = Λ.map ⟨lab, hlab⟩ ∧
        (∀ i ∈ Λ, t18pdc3cKey ε R S (lev i) (col i) (prof i) (s i) = b) ∧
        (∀ i ∈ Λ, ∀ j ∈ Λ, lev i = lev j ∧ col i = col j ∧ prof i = prof j) ∧
        (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → Disjoint (Icc (α i) (β i)) (Icc (α j) (β j))) ∧
        (∀ i ∈ Λ, assemblyQ b * S ≤ s i ∧ s i ≤ 2 * assemblyQ b * S) := by
  have hε1 : ε < 1 := hεe.trans (by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this)
  have hL : 0 < (Real.log ε⁻¹) ^ 2 := by
    have := t18pdc3c_one_lt_log hε hεe
    positivity
  obtain ⟨b, hb, S0, hS0, hcount, Λ, hΛS, hkeyb, hdisj, hunit⟩ :=
    t18pdc3c_heavyBin lab hlab nc J hB₀ hθ₀ hε hεe hR lev col prof α β s grid hA hS hℓ₀ huv
      hcover hlev hlo hhi hgrid hv₀
  have hq := assemblyQ_pos b
  have hqe := t18pdc3c_assemblyQ_le hb
  refine ⟨b, hb, S0, hS0, hcount, t18pdc3c_hNk hq hqe hL hcount hsmallk,
    t18pdc3c_hN hq ha hS hL hΛ0 hqe hcount hΛ hsmallN, t18pdc3c_herror hB₀ hε hε1 hb hsmallE,
    t18pdc3c_hθL ha.le hS.le hqe hsmallθ hLc, Λ, hΛS, hkeyb,
    t18pdc3c_heavyBin_same hε hR lev col prof s hlev hkeyb, hdisj, hunit⟩

/-! ## Probes (finishing plan §C.2) on the count -/

/-- *Degenerate instance*: with no colour (`nc = 0`) there are no bins, so `hlabCR`'s
`∃ b ∈ assemblyBins …` is false: the record's `nc` must be positive. -/
theorem t18pdc3c_assemblyBins_nc_zero (J : ℕ) (B₀ θ₀ ε : ℝ) : assemblyBins 0 J B₀ θ₀ ε = ∅ := by
  ext b
  exact b.2.1.elim0

/-- *Degenerate instance*: with no profile (`J = 0`) there are no bins. -/
theorem t18pdc3c_assemblyBins_J_zero (nc : ℕ) (B₀ θ₀ ε : ℝ) : assemblyBins nc 0 B₀ θ₀ ε = ∅ := by
  ext b
  exact b.2.2.1.elim0

/-- *Degenerate instance*: if `ε^{θ₀} < ε^{B₀}/2` (e.g. `θ₀ > B₀` and `ε` small) the bins are
empty; the record's exponents must satisfy `θ₀ ≤ B₀` (in the paper `B₀` is the raw-unit
exponent, chosen large, and `θ₀` the small occupation exponent). -/
theorem t18pdc3c_assemblyBins_empty_of_lt {nc J : ℕ} {B₀ θ₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε)
    (hε1 : ε < 1) (h : ε ^ θ₀ < ε ^ B₀ / 2) : assemblyBins nc J B₀ θ₀ ε = ∅ := by
  ext b
  simp only [Finset.notMem_empty, iff_false]
  intro hb
  have h1 := t18pdc3c_assemblyQ_ge hB₀ hε hε1 hb
  have h2 := t18pdc3c_assemblyQ_le hb
  linarith

/-- *Vacuity by trivial data*: the count is never met by an empty label set (`v₀ > 0`). -/
theorem t18pdc3c_S0_nonempty {Lab : Type*} {S0 : Finset Lab} {v₀ L q : ℝ} (hv₀ : 0 < v₀)
    (hL : 0 < L) (hcount : v₀ / L ≤ (S0.card : ℝ) * q) : S0.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at hcount
  have : 0 < v₀ / L := div_pos hv₀ hL
  linarith

/-- *Degenerate instance near `ε = 1`* (a necessary condition): with the record's grid bound
`|grid b| ≤ H ε^{-2d}` the count forces `v₀/(log ε⁻¹)² ≤ H ε^{-2d} ε^{θ₀}`, which fails as
`ε → 1` (`log ε⁻¹ → 0`); the record's `εMax₀` must be small (`ε < e⁻¹` is used here). -/
theorem t18pdc3c_count_le_grid {Lab : Type*} {nc J : ℕ} {B₀ θ₀ ε H v₀ : ℝ} {dd : ℝ}
    {b : ℕ × Fin nc × Fin J × ℕ} (hb : b ∈ assemblyBins nc J B₀ θ₀ ε) {S0 G : Finset Lab}
    (hS0 : S0 ⊆ G) (hG : (G.card : ℝ) ≤ H * ε ^ (-2 * dd))
    (hcount : v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b) :
    v₀ / (Real.log ε⁻¹) ^ 2 ≤ H * ε ^ (-2 * dd) * ε ^ θ₀ := by
  have h1 : (S0.card : ℝ) ≤ G.card := by exact_mod_cast Finset.card_le_card hS0
  have hq := assemblyQ_pos b
  have hqe := t18pdc3c_assemblyQ_le hb
  calc v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b := hcount
    _ ≤ (H * ε ^ (-2 * dd)) * assemblyQ b := mul_le_mul_of_nonneg_right (h1.trans hG) hq.le
    _ ≤ H * ε ^ (-2 * dd) * ε ^ θ₀ := by
        have h0 : 0 ≤ H * ε ^ (-2 * dd) := le_trans (Nat.cast_nonneg _) (h1.trans hG)
        exact mul_le_mul_of_nonneg_left hqe h0


/-! ## The shape of `hlabCR`'s conclusion -/

/-- **From a heavy bin to `hlabCR`'s conclusion.** If some bin `b ∈ Bins` carries labels
`S0 ⊆ grid b` with `v ≤ |S0| q_b` and a property `P b S0` (the heavy-bin facts of
`t18pdc3c_heavyBinFields`), and every such label set is the label set of a survivor core at
`q = q_b` (the core builder: D3a's geometry and D3b's profiles), then `∃ b ∈ Bins, ∃ L, L.S0 ⊆ grid b
∧ v ≤ |L.S0| q_b` — the conclusion of `S18PairPredecessorDataRPdC.hlabCR` with
`Fb b = fun Z => F ε R e b Z.card Z`, `Bins = assemblyBins nc J B₀ θ₀ ε`, `grid = grid ε R e`,
`v = v₀/(log ε⁻¹)²`. -/
theorem t18pdc3c_hlabCR_of_build (p : Parameters) {D E : Rule p} {Lab : Type} [DecidableEq Lab]
    {nc J : ℕ} (ω : Distribution p.d) (R : ℝ) (k r : ℕ) (f : Lab → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R)
    (Fb : ℕ × Fin nc × Fin J × ℕ → Finset Lab → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (U : Lab → Set (Space p.d)) (c₁ κ C δ : ℝ)
    (Bins : Finset (ℕ × Fin nc × Fin J × ℕ)) (grid : ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    {v : ℝ} (P : ℕ × Fin nc × Fin J × ℕ → Finset Lab → Prop)
    (hbin : ∃ b ∈ Bins, ∃ S0 : Finset Lab, S0 ⊆ grid b ∧ v ≤ (S0.card : ℝ) * assemblyQ b ∧ P b S0)
    (hbuild : ∀ b ∈ Bins, ∀ S0 : Finset Lab, S0 ⊆ grid b → v ≤ (S0.card : ℝ) * assemblyQ b →
      P b S0 → ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f Sel x y (Fb b) c
        (θb b) U (bA b) c₁ κ C δ, L.S0 = S0) :
    ∃ b ∈ Bins, ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f Sel x y (Fb b) c
        (θb b) U (bA b) c₁ κ C δ,
      L.S0 ⊆ grid b ∧ v ≤ (L.S0.card : ℝ) * assemblyQ b := by
  obtain ⟨b, hb, S0, hS0, hv, hP⟩ := hbin
  obtain ⟨L, hL⟩ := hbuild b hb S0 hS0 hv hP
  exact ⟨b, hb, L, hL ▸ hS0, hL ▸ hv⟩


/-! ## The smallness conditions hold for small `ε` (non-vacuity of `t18pdc3c_heavyBinFields`) -/

/-- `(log ε⁻¹)² ≤ (4/γ)² ε^{-γ/2}` for `0 < ε ≤ 1`, `γ > 0`. -/
theorem t18pdc3c_log_sq_le {ε γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) :
    (Real.log ε⁻¹) ^ 2 ≤ (4 / γ) ^ 2 * ε ^ (-(γ / 2)) := by
  have h0 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hε, hε1⟩)
  have h1 : Real.log ε⁻¹ ≤ ε⁻¹ ^ (γ / 4) / (γ / 4) :=
    Real.log_le_rpow_div (inv_nonneg.2 hε.le) (by positivity)
  have h2 : ε⁻¹ ^ (γ / 4) / (γ / 4) = 4 / γ * ε ^ (-(γ / 4)) := by
    rw [Real.inv_rpow hε.le, Real.rpow_neg hε.le]
    field_simp
  have h3 : (ε ^ (-(γ / 4))) ^ 2 = ε ^ (-(γ / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    congr 1
    push_cast
    ring
  calc (Real.log ε⁻¹) ^ 2 ≤ (4 / γ * ε ^ (-(γ / 4))) ^ 2 := by
        rw [← h2]; exact pow_le_pow_left₀ h0 h1 2
    _ = (4 / γ) ^ 2 * ε ^ (-(γ / 2)) := by rw [mul_pow, h3]

/-- A positive power beats `(log ε⁻¹)²`: `K ε^γ (log ε⁻¹)² ≤ w` for all small `ε`. -/
theorem t18pdc3c_power_log_small {K γ w : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ) (hw : 0 < w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      K * ε ^ γ * (Real.log ε⁻¹) ^ 2 ≤ w := by
  set τ := w / ((4 / γ) ^ 2 * K + 1) with hτ
  have hden : 0 < (4 / γ) ^ 2 * K + 1 := by positivity
  have hτ0 : 0 < τ := div_pos hw hden
  refine ⟨min 1 (τ ^ (2 / γ)), lt_min one_pos (Real.rpow_pos_of_pos hτ0 _), min_le_left _ _, ?_⟩
  intro ε hε hεε
  have hε1 : ε ≤ 1 := (hεε.trans_le (min_le_left _ _)).le
  have hlt : ε < τ ^ (2 / γ) := hεε.trans_le (min_le_right _ _)
  have hpow : ε ^ (γ / 2) < τ := by
    have := Real.rpow_lt_rpow hε.le hlt (by positivity : 0 < γ / 2)
    rwa [← Real.rpow_mul hτ0.le, show 2 / γ * (γ / 2) = 1 by field_simp, Real.rpow_one] at this
  have hlog := t18pdc3c_log_sq_le hε hε1 hγ
  have hεγ : ε ^ γ * ε ^ (-(γ / 2)) = ε ^ (γ / 2) := by
    rw [← Real.rpow_add hε]; congr 1; ring
  have hK' : 0 ≤ (4 / γ) ^ 2 * K := by positivity
  have hpos : 0 ≤ ε ^ (γ / 2) := Real.rpow_nonneg hε.le _
  calc K * ε ^ γ * (Real.log ε⁻¹) ^ 2 ≤ K * ε ^ γ * ((4 / γ) ^ 2 * ε ^ (-(γ / 2))) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hK (Real.rpow_nonneg hε.le _))
    _ = (4 / γ) ^ 2 * K * ε ^ (γ / 2) := by rw [← hεγ]; ring
    _ ≤ ((4 / γ) ^ 2 * K + 1) * τ := by nlinarith
    _ = w := by rw [hτ]; field_simp

/-- **The smallness conditions of `t18pdc3c_heavyBinFields` hold for all small `ε`** when the
mesoscopic span ratio is a positive power, `λ = C_λ ε^γ` (Lemma 13.13 iterated to the mesoscopic
scale `ε^ν R`), and `θ₀ > 0`. -/
theorem t18pdc3c_smallness (k : ℕ) {a C ℓ₀ v₀ θ₀ Cl γ : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hℓ₀ : 0 < ℓ₀) (hv₀ : 0 < v₀) (hθ₀ : 0 < θ₀) (hCl : 0 ≤ Cl) (hγ : 0 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Real.exp (-1) ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀ ∧
      (2 * (Cl * ε ^ γ) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) * (Real.log ε⁻¹) ^ 2 ≤ v₀ ∧
      2 * ε ≤ C * (a / 2) / 4 ∧ a / 2 * k * ε ^ θ₀ ≤ ℓ₀ := by
  set m : ℝ := ((k * (k - 1) : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨e1, he1, -, h1⟩ := t18pdc3c_power_log_small (K := 2 * k) (by positivity) hθ₀ hv₀
  obtain ⟨e2, he2, -, h2⟩ := t18pdc3c_power_log_small (K := 2 * Cl / a * m) (by positivity) hγ
    (half_pos hv₀)
  obtain ⟨e3, he3, -, h3⟩ := t18pdc3c_power_log_small (K := 1) zero_le_one hθ₀ (half_pos hv₀)
  obtain ⟨e4, he4, -, h4⟩ := t18pdc3c_power_log_small (K := a / 2 * k) (by positivity) hθ₀ hℓ₀
  have hE : 0 < C * (a / 2) / 8 := by positivity
  refine ⟨min (min (min e1 e2) (min e3 e4)) (min (C * (a / 2) / 8) (Real.exp (-1))), ?_, ?_, ?_⟩
  · exact lt_min (lt_min (lt_min he1 he2) (lt_min he3 he4)) (lt_min hE (Real.exp_pos _))
  · exact (min_le_right _ _).trans (min_le_right _ _)
  intro ε hε hεε
  have hε1 : ε < e1 := hεε.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hε2 : ε < e2 := hεε.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hε3 : ε < e3 := hεε.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hε4 : ε < e4 := hεε.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hεE : ε < C * (a / 2) / 8 := hεε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεe : ε < Real.exp (-1) := hεε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlog1 : 1 ≤ (Real.log ε⁻¹) ^ 2 := by
    have := t18pdc3c_one_lt_log hε hεe
    nlinarith
  refine ⟨h1 ε hε hε1, ?_, by linarith, ?_⟩
  · have a2 := h2 ε hε hε2
    have a3 := h3 ε hε hε3
    have e : (2 * (Cl * ε ^ γ) / a * m + ε ^ θ₀) * (Real.log ε⁻¹) ^ 2 =
        2 * Cl / a * m * ε ^ γ * (Real.log ε⁻¹) ^ 2 + 1 * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 := by ring
    rw [e]
    linarith
  · have a4 := h4 ε hε hε4
    have hp : 0 ≤ a / 2 * k * ε ^ θ₀ := by positivity
    nlinarith


/-! ## From per-time labels with ball spans (D3a's output form) to the interval cover -/

/-- The visit times of the cube `{ρ(· − z) ≤ ρ₀}` by `P` during `[u, v]`. -/
def t18pdc3cVisits {d : ℕ} (P : ℝ → Space d) (u v : ℝ) (z : Space d) (ρ₀ : ℝ) : Set ℝ :=
  {τ | τ ∈ Icc u v ∧ cubicalRadius (P τ - z) ≤ ρ₀}

/-- First visit of the cube `{ρ(· − z) ≤ ρ₀}` by `P` during `[u, v]`. -/
def t18pdc3cFirst {d : ℕ} (P : ℝ → Space d) (u v : ℝ) (z : Space d) (ρ₀ : ℝ) : ℝ :=
  sInf (t18pdc3cVisits P u v z ρ₀)

/-- Last visit of the cube `{ρ(· − z) ≤ ρ₀}` by `P` during `[u, v]`. -/
def t18pdc3cLast {d : ℕ} (P : ℝ → Space d) (u v : ℝ) (z : Space d) (ρ₀ : ℝ) : ℝ :=
  sSup (t18pdc3cVisits P u v z ρ₀)

/-- **The visit interval of a deeply visited cube**: if `P` is continuous on `[u, v]` and at an
interior time `t` lies strictly inside the cube, the first and last visits are visit times and
`first < t < last`. -/
theorem t18pdc3c_visit_interval {d : ℕ} {P : ℝ → Space d} {u v t ρ₀ : ℝ} {z : Space d}
    (hP : ContinuousOn P (Icc u v)) (ht : t ∈ Ioo u v) (hvis : cubicalRadius (P t - z) < ρ₀) :
    t18pdc3cFirst P u v z ρ₀ < t ∧ t < t18pdc3cLast P u v z ρ₀ ∧
      t18pdc3cFirst P u v z ρ₀ ∈ t18pdc3cVisits P u v z ρ₀ ∧
      t18pdc3cLast P u v z ρ₀ ∈ t18pdc3cVisits P u v z ρ₀ := by
  have hVcl : IsClosed (t18pdc3cVisits P u v z ρ₀) := by
    have e : t18pdc3cVisits P u v z ρ₀ =
        Icc u v ∩ ((fun x : Space d => cubicalRadius (x - z)) ∘ P) ⁻¹' Iic ρ₀ := by
      ext τ
      simp only [t18pdc3cVisits, mem_ofPred_eq, mem_inter_iff, mem_preimage, Function.comp,
        mem_Iic]
    rw [e]
    exact ((s18_continuous_cubicalRadius_sub z).comp_continuousOn hP).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hbb : BddBelow (t18pdc3cVisits P u v z ρ₀) := ⟨u, fun τ hτ => hτ.1.1⟩
  have hba : BddAbove (t18pdc3cVisits P u v z ρ₀) := ⟨v, fun τ hτ => hτ.1.2⟩
  have htV : t ∈ t18pdc3cVisits P u v z ρ₀ := ⟨Ioo_subset_Icc_self ht, hvis.le⟩
  have hne : (t18pdc3cVisits P u v z ρ₀).Nonempty := ⟨t, htV⟩
  have hcont : ContinuousAt (fun τ => cubicalRadius (P τ - z)) t :=
    ((s18_continuous_cubicalRadius_sub z).continuousAt).comp (f := P)
      (hP.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hev : ∀ᶠ τ in nhds t, τ ∈ Icc u v ∧ cubicalRadius (P τ - z) < ρ₀ :=
    (show ∀ᶠ τ in nhds t, τ ∈ Icc u v from Icc_mem_nhds ht.1 ht.2).and
      (hcont.eventually_lt continuousAt_const hvis)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h1 : t - δ / 2 ∈ t18pdc3cVisits P u v z ρ₀ := by
    have := hball (y := t - δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨this.1, this.2.le⟩
  have h2 : t + δ / 2 ∈ t18pdc3cVisits P u v z ρ₀ := by
    have := hball (y := t + δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨this.1, this.2.le⟩
  refine ⟨lt_of_le_of_lt (csInf_le hbb h1) (by linarith),
    lt_of_lt_of_le (by linarith) (le_csSup hba h2), hVcl.csInf_mem hne hbb,
    hVcl.csSup_mem hne hba⟩

/-- **The interval cover from per-time labels with ball spans.** If at a central time `t` of
`[u, v]` the label `i` is visited strictly inside its cube `{ρ(· − g i) ≤ 3 r i}` and all visits of
that cube during `[u, v]` span `≤ A s i` (Lemma 13.14's envelope, D3a's label), then the first and
last visits `α i, β i` satisfy `α i < t < β i` and `β i − α i ≤ A s i`. -/
theorem t18pdc3c_cover_of_ballSpan {d : ℕ} (P : ℝ → Space d) {u v A t : ℝ} (huv : u < v)
    (hP : ContinuousOn P (Icc u v)) (g : Space d) (r s : ℝ)
    (ht : t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4))
    (hvisit : cubicalRadius (P t - g) < 3 * r)
    (hspan : ∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v, cubicalRadius (P t₁ - g) ≤ 3 * r →
      cubicalRadius (P t₂ - g) ≤ 3 * r → t₂ - t₁ ≤ A * s) :
    t18pdc3cFirst P u v g (3 * r) < t ∧ t < t18pdc3cLast P u v g (3 * r) ∧
      t18pdc3cLast P u v g (3 * r) - t18pdc3cFirst P u v g (3 * r) ≤ A * s := by
  have ht' : t ∈ Ioo u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h1, h2, h3, h4⟩ := t18pdc3c_visit_interval hP ht' hvisit
  exact ⟨h1, h2, hspan _ h3.1 _ h4.1 h3.2 h4.2⟩

/-- **The heavy bin (13.26) from per-time labels** (D3a's output form): at every central time
of the crossing portion `[u, v]` some label `i` with `Good t i` is visited strictly inside its cube
of radius `3 r i`, whose visits during `[u, v]` span `≤ A s i`; every such label has a window level,
a unit in `[ε^{B₀} S, ε^{θ₀} S]` and lies in the grid of its key. Then the heavy bin of
`t18pdc3c_heavyBin` exists, over the labels that occur (`{i // ∃ t, Good t i}`), with disjoint
first-to-last visit intervals. -/
theorem t18pdc3c_heavyBin_of_ballSpans {d : ℕ} {I Lab : Type*} [DecidableEq Lab] (lab : I → Lab)
    (hlab : Function.Injective lab) (nc J : ℕ) {B₀ θ₀ ε R : ℝ} (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀)
    (hε : 0 < ε) (hεe : ε < Real.exp (-1)) (hR : 0 < R) (P : ℝ → Space d)
    {u v A S ℓ₀ v₀ : ℝ} (huv' : u < v) (hP : ContinuousOn P (Icc u v))
    (g : I → Space d) (r s : I → ℝ) (lev : I → ℤ) (col : I → Fin nc) (prof : I → Fin J)
    (grid : ℕ × Fin nc × Fin J × ℕ → Finset Lab) (Good : ℝ → I → Prop)
    (hgood : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ i, Good t i)
    (hvisit : ∀ t i, Good t i → cubicalRadius (P t - g i) < 3 * r i)
    (hspan : ∀ t i, Good t i → ∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v,
      cubicalRadius (P t₁ - g i) ≤ 3 * r i → cubicalRadius (P t₂ - g i) ≤ 3 * r i →
      t₂ - t₁ ≤ A * s i)
    (hlev : ∀ t i, Good t i → lev i ∈ scaleWin ε R)
    (hlo : ∀ t i, Good t i → ε ^ B₀ * S ≤ s i) (hhi : ∀ t i, Good t i → s i ≤ ε ^ θ₀ * S)
    (hgrid : ∀ t i, Good t i → lab i ∈ grid (t18pdc3cKey ε R S (lev i) (col i) (prof i) (s i)))
    (hA : 0 < A) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (huv : ℓ₀ * S ≤ v - u)
    (hv₀ : v₀ ≤ ℓ₀ / (12 * A * t18pdc3cCB nc J B₀)) :
    ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid b ∧
      v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
      ∃ Λ : Finset {i : I // ∃ t, Good t i},
        S0 = Λ.map ⟨fun i => lab i.1, fun _ _ h => Subtype.ext (hlab h)⟩ ∧
        (∀ i ∈ Λ, t18pdc3cKey ε R S (lev i.1) (col i.1) (prof i.1) (s i.1) = b) ∧
        (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j →
          Disjoint (Icc (t18pdc3cFirst P u v (g i.1) (3 * r i.1))
              (t18pdc3cLast P u v (g i.1) (3 * r i.1)))
            (Icc (t18pdc3cFirst P u v (g j.1) (3 * r j.1))
              (t18pdc3cLast P u v (g j.1) (3 * r j.1)))) ∧
        (∀ i ∈ Λ, assemblyQ b * S ≤ s i.1 ∧ s i.1 ≤ 2 * assemblyQ b * S) := by
  have hcover : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      ∃ i : {i : I // ∃ t, Good t i},
        t18pdc3cFirst P u v (g i.1) (3 * r i.1) < t ∧ t < t18pdc3cLast P u v (g i.1) (3 * r i.1) ∧
        t18pdc3cLast P u v (g i.1) (3 * r i.1) - t18pdc3cFirst P u v (g i.1) (3 * r i.1) ≤
          A * s i.1 := by
    intro t ht
    obtain ⟨i, hi⟩ := hgood t ht
    exact ⟨⟨i, t, hi⟩, t18pdc3c_cover_of_ballSpan P huv' hP (g i) (r i) (s i) ht (hvisit t i hi)
      (hspan t i hi)⟩
  exact t18pdc3c_heavyBin (fun i : {i : I // ∃ t, Good t i} => lab i.1)
    (fun _ _ h => Subtype.ext (hlab h)) nc J hB₀ hθ₀ hε hεe hR (fun i => lev i.1)
    (fun i => col i.1) (fun i => prof i.1)
    (fun i => t18pdc3cFirst P u v (g i.1) (3 * r i.1))
    (fun i => t18pdc3cLast P u v (g i.1) (3 * r i.1)) (fun i => s i.1) grid hA hS hℓ₀ huv hcover
    (fun i => hlev i.2.choose i.1 i.2.choose_spec) (fun i => hlo i.2.choose i.1 i.2.choose_spec)
    (fun i => hhi i.2.choose i.1 i.2.choose_spec) (fun i => hgrid i.2.choose i.1 i.2.choose_spec)
    hv₀


/-! ## The upper unit bound from D3a's label (lower crossing + mesoscopic window) -/

/-- **The crossing charge is paid inside the mesoscopic window.** Let `P` be continuous on
`[0, L]` with `A(P a, P b) ≤ b − a` for `a ≤ b` (unit speed), start outside the cube of radius `2r`
about `g` and visit the open cube of radius `r` at time `t`. If every pair at cubical distances
`r`, `2r` from `g` is `A`-separated by `m` (`MiddleShellLowerCrossing`) and all visits of the cube of
radius `ρw ≥ 2r` lie in `[t₁, t₂]`, then `m ≤ t₂ − t₁`. -/
theorem t18pdc3c_charge_le_window {d : ℕ} (A : ExtMetric (Space d)) (P : ℝ → Space d)
    {L t r m ρw t₁ t₂ : ℝ} (g : Space d) (hP : ContinuousOn P (Icc 0 L)) (ht : t ∈ Icc 0 L)
    (hr : 0 < r) (h0 : 2 * r ≤ cubicalRadius (P 0 - g)) (hvis : cubicalRadius (P t - g) < r)
    (hlen : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b → A (P a, P b) ≤ ENNReal.ofReal (b - a))
    (hlow : MiddleShellLowerCrossing A g r m) (hρw : 2 * r ≤ ρw)
    (hwin : ∀ τ ∈ Icc 0 L, cubicalRadius (P τ - g) ≤ ρw → τ ∈ Icc t₁ t₂) :
    m ≤ t₂ - t₁ := by
  set f : ℝ → ℝ := fun τ => cubicalRadius (P τ - g) with hf
  have hfc : ContinuousOn f (Icc 0 L) :=
    (s18_continuous_cubicalRadius_sub g).comp_continuousOn hP
  have hsub0 : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc le_rfl ht.2
  -- a time `a ≤ t` at cubical distance `2r`
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Icc 0 t, f a = 2 * r :=
    intermediate_value_Icc' ht.1 (hfc.mono hsub0) ⟨by linarith, h0⟩
  have haL : a ∈ Icc 0 L := hsub0 ha
  have hsubA : Icc a t ⊆ Icc 0 L := Icc_subset_Icc haL.1 ht.2
  -- a later time `b ∈ [a, t]` at cubical distance `r`
  obtain ⟨b, hb, hfb⟩ : ∃ b ∈ Icc a t, f b = r :=
    intermediate_value_Icc' ha.2 (hfc.mono hsubA) ⟨hvis.le, by linarith⟩
  have hbL : b ∈ Icc 0 L := hsubA hb
  have hcharge : ENNReal.ofReal m ≤ A (P a, P b) := by
    rw [A.comm]
    exact hlow (P b) (P a) hfb hfa
  have hAab := hlen a haL b hbL hb.1
  have hm : m ≤ b - a := by
    have h := hcharge.trans hAab
    by_cases hm0 : m ≤ 0
    · linarith [hb.1]
    · exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hb.1])).1 h
  have hfa' : cubicalRadius (P a - g) = 2 * r := hfa
  have hfb' : cubicalRadius (P b - g) = r := hfb
  have hwa := hwin a haL (by rw [hfa']; exact hρw)
  have hwb := hwin b hbL (by rw [hfb']; linarith)
  linarith [hwa.1, hwb.2]

/-- **The upper unit bound, general form**: the crossing charge `aH s ≤ T`, a window bound
`T ≤ W S` and `W ≤ aH ε^{θ₀}` give `s ≤ ε^{θ₀} S`. With D3a's mesoscopic window
`W = (C/(1+C))^n · Lcap` (Lemma 13.13 iterated, `L ≤ Lcap S`) this is the paper's "occupation and
an untouched local crossing charge" (text 4420–4421). -/
theorem t18pdc3c_unitHi_of_window {aH s T W ε θ₀ S : ℝ} (haH : 0 < aH) (hS : 0 ≤ S)
    (hcharge : aH * s ≤ T) (hT : T ≤ W * S) (hW : W ≤ aH * ε ^ θ₀) : s ≤ ε ^ θ₀ * S := by
  have h1 : aH * s ≤ aH * (ε ^ θ₀ * S) := by
    calc aH * s ≤ W * S := hcharge.trans hT
      _ ≤ aH * ε ^ θ₀ * S := mul_le_mul_of_nonneg_right hW hS
      _ = aH * (ε ^ θ₀ * S) := by ring
  exact le_of_mul_le_mul_left h1 haH


/-! ## Lattice colours: residues modulo `M` -/

/-- The colour of a lattice index `k`: its residues modulo `M`, enumerated in
`Fin (card (Fin d → ZMod M))` (`= M^d` colours). -/
def t18pdc3cColor {d : ℕ} (M : ℕ) [NeZero M] (k : Fin d → ℤ) :
    Fin (Fintype.card (Fin d → ZMod M)) :=
  Fintype.equivFin (Fin d → ZMod M) (fun i => (k i : ZMod M))

/-- **Same-coloured distinct lattice sites are `M u` apart** (`s21_gridColor_sep`). -/
theorem t18pdc3c_color_sep {d : ℕ} {M : ℕ} [NeZero M] {u : ℝ} (hu : 0 < u) {k k' : Fin d → ℤ}
    (hcol : t18pdc3cColor M k = t18pdc3cColor M k') (hne : k ≠ k') :
    (M : ℝ) * u ≤ cubicalRadius (gridPoint u k - gridPoint u k') := by
  have h1 : (fun i => (k i : ZMod M)) = (fun i => (k' i : ZMod M)) :=
    (Fintype.equivFin _).injective hcol
  refine s21_gridColor_sep hu ?_ hne
  funext i
  exact (ZMod.intCast_eq_intCast_iff' (k i) (k' i) M).1 (congrFun h1 i)

/-! ## The separated, coloured heavy bin with the count `hN` (independent of `Work`) -/

/-- **D3c: the separated, coloured heavy bin (13.26) with the survivor core's count fields.**
Abstract per-time labels `i : I` (the `Work`-independent part of D3a's output): at every central
time `t` of the crossing portion `[u, v]` (length `≥ ℓ₀ S`) some label with `Good t i` is visited
strictly inside its cube of radius `3·64^{lev i}`, whose visits during `[u, v]` span `≤ A s i`
(Lemma 13.14); the label's site is the lattice point `gridPoint (mesh (lev i)) (idx i)`, distinct
occurring labels have distinct (level, site), the level is in the window and the unit in
`[ε^{B₀} S, ε^{θ₀} S]`; the label lies in the grid of its key (colour = residues of `idx i` mod `M`).
If `2 wm 64^j < M mesh j` at every level, then there are a bin `b` and labels `S0 ⊆ grid b` with:
* the count `v₀/(log ε⁻¹)² ≤ |S0| q_b` (13.26) and `2k ≤ |S0|` (`hNk`);
* the separation count `2⌊Λsp/(a q_b S)⌋ k(k−1) + 1 ≤ |S0|` (`hN`, for a span `Λsp ≤ λ S`),
  `δ/q_b ≤ C(a/2)/4` (`herror`), `(a/2) k q_b S ≤ Lc` (`hθL`);
* one level, colour, profile and dyadic unit (`s i ∈ [q_b S, 2 q_b S]`), disjoint visit intervals,
  and the colour separation `wm (64^{lev i} + 64^{lev i'}) < ρ(g i − g i')` (`hcolor`). -/
theorem t18pdc3c_separatedHeavyBin {d : ℕ} {I Lab : Type*} [DecidableEq Lab] (lab : I → Lab)
    (hlab : Function.Injective lab) (M : ℕ) [NeZero M] (J : ℕ) {B₀ θ₀ ε R : ℝ} (hB₀ : 0 ≤ B₀)
    (hθ₀ : 0 ≤ θ₀) (hε : 0 < ε) (hεe : ε < Real.exp (-1)) (hR : 0 < R) (P : ℝ → Space d)
    {u v A S ℓ₀ v₀ : ℝ} (huv' : u < v) (hP : ContinuousOn P (Icc u v))
    (g : I → Space d) (lev : I → ℤ) (s : I → ℝ) (idx : I → Fin d → ℤ) (mesh : ℤ → ℝ)
    (prof : I → Fin J)
    (grid : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ → Finset Lab)
    (Good : ℝ → I → Prop)
    (hgood : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ i, Good t i)
    (hvisit : ∀ t i, Good t i → cubicalRadius (P t - g i) < 3 * (64 : ℝ) ^ lev i)
    (hspan : ∀ t i, Good t i → ∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v,
      cubicalRadius (P t₁ - g i) ≤ 3 * (64 : ℝ) ^ lev i →
      cubicalRadius (P t₂ - g i) ≤ 3 * (64 : ℝ) ^ lev i → t₂ - t₁ ≤ A * s i)
    (hlev : ∀ t i, Good t i → lev i ∈ scaleWin ε R)
    (hlo : ∀ t i, Good t i → ε ^ B₀ * S ≤ s i) (hhi : ∀ t i, Good t i → s i ≤ ε ^ θ₀ * S)
    (hsite : ∀ t i, Good t i → g i = gridPoint (mesh (lev i)) (idx i))
    (hinj : ∀ t t' i i', Good t i → Good t' i' → lev i = lev i' → g i = g i' → i = i')
    (hgrid : ∀ t i, Good t i →
      lab i ∈ grid (t18pdc3cKey ε R S (lev i) (t18pdc3cColor M (idx i)) (prof i) (s i)))
    (hA : 0 < A) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (huv : ℓ₀ * S ≤ v - u)
    (hv₀ : v₀ ≤ ℓ₀ / (12 * A * t18pdc3cCB (Fintype.card (Fin d → ZMod M)) J B₀))
    {wm : ℝ} (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j)
    {k : ℕ} {a C Λsp lsp Lc : ℝ} (ha : 0 < a) (hΛ0 : 0 ≤ Λsp) (hΛ : Λsp ≤ lsp * S)
    (hLc : ℓ₀ * S ≤ Lc)
    (hsmallk : 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : (2 * lsp / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : 2 * ε ≤ C * (a / 2) / 4) (hsmallθ : a / 2 * k * ε ^ θ₀ ≤ ℓ₀) :
    ∃ b ∈ assemblyBins (Fintype.card (Fin d → ZMod M)) J B₀ θ₀ ε, ∃ S0 : Finset Lab,
      S0 ⊆ grid b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
      2 * k ≤ S0.card ∧
      2 * ⌊Λsp / (a * assemblyQ b * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card ∧
      ε ^ (B₀ + 1) / assemblyQ b ≤ C * (a / 2) / 4 ∧
      a / 2 * k * assemblyQ b * S ≤ Lc ∧
      ∃ Λ : Finset {i : I // ∃ t, Good t i},
        S0 = Λ.map ⟨fun i => lab i.1, fun _ _ h => Subtype.ext (hlab h)⟩ ∧
        (∀ i ∈ Λ, t18pdc3cKey ε R S (lev i.1) (t18pdc3cColor M (idx i.1)) (prof i.1) (s i.1) = b) ∧
        (∀ i ∈ Λ, ∀ i' ∈ Λ, lev i.1 = lev i'.1 ∧ prof i.1 = prof i'.1) ∧
        (∀ i ∈ Λ, ∀ i' ∈ Λ, i ≠ i' →
          wm * ((64 : ℝ) ^ lev i.1 + (64 : ℝ) ^ lev i'.1) < cubicalRadius (g i.1 - g i'.1)) ∧
        (∀ i ∈ Λ, ∀ i' ∈ Λ, i ≠ i' →
          Disjoint (Icc (t18pdc3cFirst P u v (g i.1) (3 * (64 : ℝ) ^ lev i.1))
              (t18pdc3cLast P u v (g i.1) (3 * (64 : ℝ) ^ lev i.1)))
            (Icc (t18pdc3cFirst P u v (g i'.1) (3 * (64 : ℝ) ^ lev i'.1))
              (t18pdc3cLast P u v (g i'.1) (3 * (64 : ℝ) ^ lev i'.1)))) ∧
        (∀ i ∈ Λ, assemblyQ b * S ≤ s i.1 ∧ s i.1 ≤ 2 * assemblyQ b * S) := by
  have hε1 : ε < 1 := hεe.trans (by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this)
  have hL : 0 < (Real.log ε⁻¹) ^ 2 := by
    have := t18pdc3c_one_lt_log hε hεe
    positivity
  obtain ⟨b, hb, S0, hS0, hcount, Λ, hΛS, hkeyb, hdisj, hunit⟩ :=
    t18pdc3c_heavyBin_of_ballSpans lab hlab (Fintype.card (Fin d → ZMod M)) J hB₀ hθ₀ hε hεe hR P
      huv' hP g (fun i => (64 : ℝ) ^ lev i) s lev (fun i => t18pdc3cColor M (idx i)) prof grid Good
      hgood hvisit hspan hlev hlo hhi hgrid hA hS hℓ₀ huv hv₀
  have hq := assemblyQ_pos b
  have hqe := t18pdc3c_assemblyQ_le hb
  have hsame : ∀ i ∈ Λ, ∀ i' ∈ Λ, lev i.1 = lev i'.1 ∧
      t18pdc3cColor M (idx i.1) = t18pdc3cColor M (idx i'.1) ∧ prof i.1 = prof i'.1 :=
    fun i hi i' hi' => t18pdc3c_key_eq hε hR (hlev _ _ i.2.choose_spec)
      (hlev _ _ i'.2.choose_spec) ((hkeyb i hi).trans (hkeyb i' hi').symm)
  refine ⟨b, hb, S0, hS0, hcount, t18pdc3c_hNk hq hqe hL hcount hsmallk,
    t18pdc3c_hN hq ha hS hL hΛ0 hqe hcount hΛ hsmallN, t18pdc3c_herror hB₀ hε hε1 hb hsmallE,
    t18pdc3c_hθL ha.le hS.le hqe hsmallθ hLc, Λ, hΛS, hkeyb,
    fun i hi i' hi' => ⟨(hsame i hi i' hi').1, (hsame i hi i' hi').2.2⟩, ?_, hdisj, hunit⟩
  intro i hi i' hi' hne
  obtain ⟨hlv, hcl, -⟩ := hsame i hi i' hi'
  have hgi := hsite _ _ i.2.choose_spec
  have hgi' := hsite _ _ i'.2.choose_spec
  have hidx : idx i.1 ≠ idx i'.1 := by
    intro hk
    apply hne
    apply Subtype.ext
    refine hinj _ _ _ _ i.2.choose_spec i'.2.choose_spec hlv ?_
    rw [hgi, hgi', hlv, hk]
  have hsepij := t18pdc3c_color_sep (hmesh (lev i.1)) hcl hidx
  rw [← hgi, show mesh (lev i.1) = mesh (lev i'.1) by rw [hlv]] at hsepij
  rw [← hgi'] at hsepij
  have h2 := hsep (lev i.1)
  rw [← hlv]
  have e : wm * ((64 : ℝ) ^ lev i.1 + (64 : ℝ) ^ lev i.1) = 2 * wm * (64 : ℝ) ^ lev i.1 := by ring
  rw [e]
  rw [hlv] at h2 ⊢
  linarith


/-! ## Instantiation from D3a's labels (`T18PDc3aLabelAt`, 85e2604e7) -/

/-- **D3c from D3a's per-time labels.** Feed `t18pdc3a_labelGeometry`'s conclusion — at every
central time `t` of `[u, v]` a label `(j, g)` with `T18PDc3aLabelAt … t j g` — into
`t18pdc3c_separatedHeavyBin`, with label level `j + 1` (radius `64^{j+1}`), site `g`, unit
`s_{64^{j+1}}(g)` and span constant `AH`. The **upper unit bound is derived** from the label's own
lower crossing and mesoscopic window (`t18pdc3c_charge_le_window`): `aH s ≤ (C/(1+C))^n L ≤
(C/(1+C))^n Lcap S ≤ aH ε^{θ₀} S`. Remaining per-realization inputs: the lower unit range `hlo`
(Gaussian maxima, (13.2)), unit speed `hlen`, lattice sites `hsite` and the grid membership
`hgrid` (design of the record's `grid`). The conclusion adds the core's `hmLB` in the form
`aH q_b S ≤ aH s_{64^{j+1}}(g)`; the core's `Λ` is D3a's window length `(C/(1+C))^n L`. -/
theorem t18pdc3c_separatedHeavyBin_of_d3a {d : ℕ} {Lab : Type*} [DecidableEq Lab]
    (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    (gOf : ℤ → Space d → Space d) (G : Set ℤ) {aH AH ε R Cw bw r₀ L u v : ℝ} {N n : ℕ}
    (P : ℝ → Space d) (lab : ℤ × Space d → Lab) (hlab : Function.Injective lab) (M : ℕ)
    [NeZero M] (J : ℕ) {B₀ θ₀ : ℝ} (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀) (hε : 0 < ε)
    (hεe : ε < Real.exp (-1)) (hε32 : 32 * ε ≤ 1) (hR : 0 < R)
    {S ℓ₀ v₀ Lcap : ℝ} (hu0 : 0 ≤ u) (huv' : u < v) (hvL : v ≤ L)
    (hP : ContinuousOn P (Icc 0 L))
    (hlabels : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space d,
      T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N n P L u v t j g)
    (idx : ℤ × Space d → Fin d → ℤ) (mesh : ℤ → ℝ) (prof : ℤ × Space d → Fin J)
    (grid : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ → Finset Lab)
    (hsite : ∀ t j g, T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N n P L u v t j g →
      g = gridPoint (mesh (j + 1)) (idx (j, g)))
    (hgrid : ∀ t j g, T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N n P L u v t j g →
      lab (j, g) ∈ grid (t18pdc3cKey ε R S (j + 1) (t18pdc3cColor M (idx (j, g))) (prof (j, g))
        (s ((64 : ℝ) ^ (j + 1)) g)))
    (hlo : ∀ t j g, T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N n P L u v t j g →
      ε ^ B₀ * S ≤ s ((64 : ℝ) ^ (j + 1)) g)
    (hlen : ∀ a ∈ Icc 0 L, ∀ c ∈ Icc 0 L, a ≤ c → A (P a, P c) ≤ ENNReal.ofReal (c - a))
    (haH : 0 < aH) (hCw : 0 ≤ Cw) (hLcap : L ≤ Lcap * S)
    (hwinr : 2 * (ε * R) ≤ r₀ / bw ^ N) (hwin : (Cw / (1 + Cw)) ^ n * Lcap ≤ aH * ε ^ θ₀)
    (hAH : 0 < AH) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (huv : ℓ₀ * S ≤ v - u)
    (hv₀ : v₀ ≤ ℓ₀ / (12 * AH * t18pdc3cCB (Fintype.card (Fin d → ZMod M)) J B₀))
    {wm : ℝ} (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j)
    {k : ℕ} {a Ccmp Lc : ℝ} (ha : 0 < a) (hLc : ℓ₀ * S ≤ Lc)
    (hsmallk : 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : (2 * ((Cw / (1 + Cw)) ^ n * Lcap) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) *
      (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : 2 * ε ≤ Ccmp * (a / 2) / 4) (hsmallθ : a / 2 * k * ε ^ θ₀ ≤ ℓ₀) :
    ∃ b ∈ assemblyBins (Fintype.card (Fin d → ZMod M)) J B₀ θ₀ ε, ∃ S0 : Finset Lab,
      S0 ⊆ grid b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
      2 * k ≤ S0.card ∧
      2 * ⌊(Cw / (1 + Cw)) ^ n * L / (a * assemblyQ b * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card ∧
      ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 ∧
      a / 2 * k * assemblyQ b * S ≤ Lc ∧
      ∃ Λ : Finset {jg : ℤ × Space d // ∃ t, t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4) ∧
          T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N n P L u v t jg.1 jg.2},
        S0 = Λ.map ⟨fun i => lab i.1, fun _ _ h => Subtype.ext (hlab h)⟩ ∧
        (∀ i ∈ Λ, ∀ i' ∈ Λ, i.1.1 = i'.1.1 ∧ prof i.1 = prof i'.1) ∧
        (∀ i ∈ Λ, ∀ i' ∈ Λ, i ≠ i' → wm * ((64 : ℝ) ^ (i.1.1 + 1) + (64 : ℝ) ^ (i'.1.1 + 1)) <
          cubicalRadius (i.1.2 - i'.1.2)) ∧
        (∀ i ∈ Λ, assemblyQ b * S ≤ s ((64 : ℝ) ^ (i.1.1 + 1)) i.1.2 ∧
          s ((64 : ℝ) ^ (i.1.1 + 1)) i.1.2 ≤ 2 * assemblyQ b * S) ∧
        (∀ i ∈ Λ, aH * assemblyQ b * S ≤ aH * s ((64 : ℝ) ^ (i.1.1 + 1)) i.1.2) := by
  set Good : ℝ → ℤ × Space d → Prop := fun t jg =>
    t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4) ∧
      T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N n P L u v t jg.1 jg.2 with hGood
  have hPuv : ContinuousOn P (Icc u v) := hP.mono (Icc_subset_Icc hu0 hvL)
  have hpos : ∀ j : ℤ, (0 : ℝ) < (64 : ℝ) ^ (j + 1) := fun j => zpow_pos (by norm_num) _
  have hεR : 32 * (ε * R) ≤ R := by nlinarith
  have hfac : 0 ≤ (Cw / (1 + Cw)) ^ n := pow_nonneg (div_nonneg hCw (by linarith)) n
  have hL0 : 0 ≤ L := by linarith
  -- the upper unit bound from the label's crossing and window
  have hhi : ∀ t (jg : ℤ × Space d), Good t jg →
      s ((64 : ℝ) ^ (jg.1 + 1)) jg.2 ≤ ε ^ θ₀ * S := by
    rintro t ⟨j, g⟩ ⟨ht, hG⟩
    obtain ⟨⟨-, hj1, -⟩, hvis, hlow, -, h0, -, -, -, t₁, t₂, -, hwl, hwinτ⟩ := hG
    have htL : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hr := hpos j
    have hrε : (64 : ℝ) ^ (j + 1) ≤ ε * R := hj1.2
    have hch := t18pdc3c_charge_le_window A P g hP htL hr (by linarith) (by linarith) hlen hlow
      (by linarith) hwinτ
    have hT : t₂ - t₁ ≤ (Cw / (1 + Cw)) ^ n * Lcap * S := by
      calc t₂ - t₁ ≤ (Cw / (1 + Cw)) ^ n * L := hwl
        _ ≤ (Cw / (1 + Cw)) ^ n * (Lcap * S) := mul_le_mul_of_nonneg_left hLcap hfac
        _ = (Cw / (1 + Cw)) ^ n * Lcap * S := by ring
    exact t18pdc3c_unitHi_of_window haH hS.le hch hT hwin
  have hΛ : (Cw / (1 + Cw)) ^ n * L ≤ (Cw / (1 + Cw)) ^ n * Lcap * S := by
    calc (Cw / (1 + Cw)) ^ n * L ≤ (Cw / (1 + Cw)) ^ n * (Lcap * S) :=
          mul_le_mul_of_nonneg_left hLcap hfac
      _ = (Cw / (1 + Cw)) ^ n * Lcap * S := by ring
  obtain ⟨b, hb, S0, hS0, hcount, hNk, hN, herr, hθL, Λ, hΛS, -, hsame, hsepΛ, -, hunit⟩ :=
    t18pdc3c_separatedHeavyBin lab hlab M J hB₀ hθ₀ hε hεe hR P huv' hPuv
      (fun jg => jg.2) (fun jg => jg.1 + 1) (fun jg => s ((64 : ℝ) ^ (jg.1 + 1)) jg.2)
      idx mesh prof grid Good
      (fun t ht => by
        obtain ⟨j, g, hG⟩ := hlabels t ht
        exact ⟨(j, g), ht, hG⟩)
      (fun t jg hG => by
        have h1 := hG.2.2.1
        have h2 := hpos jg.1
        show cubicalRadius (P t - jg.2) < 3 * (64 : ℝ) ^ (jg.1 + 1)
        linarith)
      (fun t jg hG => hG.2.2.2.2.1)
      (fun t jg hG => hG.2.1.2.1)
      (fun t jg hG => hlo t jg.1 jg.2 hG.2)
      hhi
      (fun t jg hG => hsite t jg.1 jg.2 hG.2)
      (fun t t' i i' _ _ hl hg => Prod.ext (add_right_cancel hl) hg)
      (fun t jg hG => hgrid t jg.1 jg.2 hG.2)
      hAH hS hℓ₀ huv hv₀ hmesh hsep (k := k) (C := Ccmp) ha
      (mul_nonneg hfac hL0) hΛ hLc hsmallk hsmallN hsmallE hsmallθ
  refine ⟨b, hb, S0, hS0, hcount, hNk, hN, herr, hθL, Λ, hΛS,
    fun i hi i' hi' => ⟨add_right_cancel (hsame i hi i' hi').1, (hsame i hi i' hi').2⟩,
    hsepΛ, hunit, fun i hi => t18pdc3c_hmLB haH.le (hunit i hi).1 le_rfl⟩

end PositiveQMetric

#print axioms PositiveQMetric.t18pdc3c_radIdx_lt
#print axioms PositiveQMetric.t18pdc3c_radIdx_inj
#print axioms PositiveQMetric.t18pdc3c_unitIdx_spec
#print axioms PositiveQMetric.t18pdc3c_key_mem
#print axioms PositiveQMetric.t18pdc3c_key_eq
#print axioms PositiveQMetric.t18pdc3c_bins_card_le
#print axioms PositiveQMetric.t18pdc3c_heavyBin
#print axioms PositiveQMetric.t18pdc3c_heavyBin_same
#print axioms PositiveQMetric.t18pdc3c_assemblyQ_le
#print axioms PositiveQMetric.t18pdc3c_assemblyQ_ge
#print axioms PositiveQMetric.t18pdc3c_unitHi_of_charge
#print axioms PositiveQMetric.t18pdc3c_hNk
#print axioms PositiveQMetric.t18pdc3c_hN
#print axioms PositiveQMetric.t18pdc3c_herror
#print axioms PositiveQMetric.t18pdc3c_hθL
#print axioms PositiveQMetric.t18pdc3c_hmLB
#print axioms PositiveQMetric.t18pdc3c_heavyBinFields
#print axioms PositiveQMetric.t18pdc3c_assemblyBins_nc_zero
#print axioms PositiveQMetric.t18pdc3c_assemblyBins_J_zero
#print axioms PositiveQMetric.t18pdc3c_assemblyBins_empty_of_lt
#print axioms PositiveQMetric.t18pdc3c_S0_nonempty
#print axioms PositiveQMetric.t18pdc3c_count_le_grid
#print axioms PositiveQMetric.t18pdc3c_hlabCR_of_build
#print axioms PositiveQMetric.t18pdc3c_log_sq_le
#print axioms PositiveQMetric.t18pdc3c_power_log_small
#print axioms PositiveQMetric.t18pdc3c_smallness
#print axioms PositiveQMetric.t18pdc3c_visit_interval
#print axioms PositiveQMetric.t18pdc3c_cover_of_ballSpan
#print axioms PositiveQMetric.t18pdc3c_heavyBin_of_ballSpans
#print axioms PositiveQMetric.t18pdc3c_charge_le_window
#print axioms PositiveQMetric.t18pdc3c_unitHi_of_window
#print axioms PositiveQMetric.t18pdc3c_color_sep
#print axioms PositiveQMetric.t18pdc3c_separatedHeavyBin
#print axioms PositiveQMetric.t18pdc3c_separatedHeavyBin_of_d3a
