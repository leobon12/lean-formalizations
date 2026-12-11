import MinkowskiContent.Boundary.Excess
import MinkowskiContent.Boundary.Skeleton

/-!
# Lemma 5.1, (5.2), (5.3) for cubes and skeletons; full-cube diameters and shrinking descendants
(blueprint A §A5.0, §A5.2–A5.4; packet MA-4; part B's interfaces I-A5, I-A6, B-SHRINK)

Source: [MC] §5 (choice of `q`, `α`, `P`; Lemma 5.1 "applies to cube boundaries, boundaries of nested cubes, and finite
partition skeletons"), §6 ("for `δ > 0` … `E[diam(C_v; D_X^{3C_v})^q] ≤ C r_v^{χ(q)}` … shrinking"); blueprint A §A5.0,
§A5.4; blueprint B §1.1 (I-A5, I-A6), §2.3–2.4.

Notation: `cube a s = a + [0, s]^d`, `tripleCube a s = 3C` (MA-5), `skeleton a s m` = the `m`-adic partition skeleton of
`cube a s` (`m = 1`: the union of the facets, containing `∂C`; `m = 2`: the union of the boundaries of the dyadic children).

* **A5.0** `exists_boundary_params`: for `d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0`, `Δ = γ/ξ > 1` (true whenever a strong metric
  exists, MA-3's `one_lt_gamma_div_xi`): there are `q, P, α` with `Δ < q < 2Q/ξ`, `χ(q) > d`,
  `χ(q) > (d−1)q/Δ`, `1 < P`, `P(d−1) < χ(q)`, `(d−1)q/χ(q) < α < Δ`, `Pα < q`, `q > 1`.
* **(5.2), full cubes** `exists_lintegral_diamIn_cube_le`: `E[diam(C; D_X^{3C})^q] ≤ C s^{χ(q)}` (`χ(q) > d`, side
  `s ≤ 1`, every position) — part B's I-A5 with `k = d`.
* **(5.2), skeletons** `exists_lintegral_diamIn_skeleton_le`: `E[diam(S_m(C); D_X^{3C})^q] ≤ C s^{χ(q)}`
  (`χ(q) > d − 1`) — I-A5 with `k = d − 1`, blueprint B's (6.1).
* **(5.3)** `exists_lintegral_coverExcess_skeleton_le`, `exists_lintegral_coverExcess_frontier_double_le`
  (`∂(2C)` in `3C`), with the scale factor, and the paper's form `…_le_min`:
  `E[(N_ε(S; D_X^{3C}) − 1)^p] ≤ C min(ε^{−pα}, ε^{−q})` for every exponent `p ∈ [1, P]` — part B's I-A6.
  Also in MA-3's centred convention (`cbox c (2h)` in `obox c (3h)`): `…_frontier_cbox_le_min`.
* the union of the boundaries of the `m`-adic children (blueprint B's partition skeleton `S_C`, contained in the `m`-adic
  skeleton): (5.2) `exists_lintegral_diamIn_children_le`, (5.3) `exists_lintegral_coverExcess_children_le_min`.
* **A5.4 / B-SHRINK** `exists_lintegral_iSup_diamIn_desc_le`: for the level-`n` `m`-adic descendants of a cube of side
  `s ≤ 1`, `E[(max_κ diam(C_κ; D_X^{3C_κ}))^q] ≤ C (m^d)^n (s m^{−n})^{χ(q)}`, uniformly in the position; and
  `ae_tendsto_iSup_diamIn_desc`: a.s. the maxima tend to `0` (`m ≥ 2`; summable moments).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric diamIn)
open MinkowskiContent.Endgame (internalCoverNum cube tripleCube)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Field (fieldX)

namespace MinkowskiContent.Boundary

variable {d : ℕ}

/-! ## A5.0: the exponents -/

/-- **A5.0** (the choice of `q`, `P`, `α` before Lemma 5.1). -/
theorem exists_boundary_params (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    (hΔ : 1 < γ / ξ) :
    ∃ q Pm α : ℝ, γ / ξ < q ∧ q < 2 * ((d : ℝ) / γ + γ / 2) / ξ ∧ (d : ℝ) < chi ξ ((d : ℝ) / γ + γ / 2) q ∧
      ((d : ℝ) - 1) * q / (γ / ξ) < chi ξ ((d : ℝ) / γ + γ / 2) q ∧ 1 < Pm ∧
      Pm * ((d : ℝ) - 1) < chi ξ ((d : ℝ) / γ + γ / 2) q ∧
      ((d : ℝ) - 1) * q / chi ξ ((d : ℝ) / γ + γ / 2) q < α ∧ α < γ / ξ ∧ Pm * α < q ∧ 1 < q := by
  set Q := (d : ℝ) / γ + γ / 2 with hQ
  set Δ := γ / ξ with hΔdef
  have hΔ0 : 0 < Δ := div_pos hγ hξ
  have hδ : 0 < Q - γ := MinkowskiContent.Moments.sub_gamma_pos hγ hγd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hΔqp : Δ < 2 * Q / ξ - Δ := by
    rw [hΔdef, lt_sub_iff_add_lt, ← add_div, div_lt_div_iff_of_pos_right hξ]
    linarith
  -- continuity at `Δ` of `χ(q) − (d − 1) q/Δ`
  have hf : ∀ᶠ q in 𝓝 Δ, ((d : ℝ) - 1) * q / Δ < chi ξ Q q := by
    have hc1 : ContinuousAt (fun q : ℝ => ((d : ℝ) - 1) * q / Δ) Δ := by fun_prop
    have hc2 : ContinuousAt (fun q : ℝ => chi ξ Q q) Δ := by unfold chi; fun_prop
    refine hc1.eventually_lt hc2 ?_
    rw [hQ, hΔdef, MinkowskiContent.Moments.chi_div_eq d hγ.ne' hξ.ne', mul_div_assoc,
      div_self (div_pos hγ hξ).ne', mul_one]
    linarith
  have hlt : ∀ᶠ q in 𝓝 Δ, q < 2 * Q / ξ - Δ := Iio_mem_nhds hΔqp
  have hev : ∀ᶠ q in 𝓝[>] Δ, Δ < q ∧ q < 2 * Q / ξ - Δ ∧ ((d : ℝ) - 1) * q / Δ < chi ξ Q q :=
    (eventually_nhdsWithin_of_forall fun q hq => hq).and
      ((hlt.filter_mono nhdsWithin_le_nhds).and (hf.filter_mono nhdsWithin_le_nhds))
  obtain ⟨q, hq1, hq2, hq3⟩ := hev.exists
  have hχd : (d : ℝ) < chi ξ Q q := MinkowskiContent.Moments.lt_chi_of_mem d hγ.ne' hξ.ne' hq1 hq2
  have hq0 : 0 < q := hΔ0.trans hq1
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hχ0 : 0 < chi ξ Q q := by linarith
  set Pm : ℝ := (1 + chi ξ Q q / ((d : ℝ) - 1)) / 2 with hPm
  have hr1 : 1 < chi ξ Q q / ((d : ℝ) - 1) := by rw [one_lt_div hd1]; linarith
  have hPm1 : 1 < Pm := by rw [hPm]; linarith
  have hPm2 : Pm < chi ξ Q q / ((d : ℝ) - 1) := by rw [hPm]; linarith
  have hPmχ : Pm * ((d : ℝ) - 1) < chi ξ Q q := (lt_div_iff₀ hd1).1 hPm2
  set lo := ((d : ℝ) - 1) * q / chi ξ Q q with hlo
  set hi := min Δ (q / Pm) with hhi
  have hlo1 : lo < Δ := by
    rw [hlo, div_lt_iff₀ hχ0]
    have := (div_lt_iff₀ hΔ0).1 hq3
    linarith
  have hlo2 : lo < q / Pm := by
    rw [hlo, div_lt_div_iff₀ hχ0 (by linarith)]
    nlinarith
  have hlohi : lo < hi := lt_min hlo1 hlo2
  refine ⟨q, Pm, (lo + hi) / 2, hq1, by linarith, hχd, hq3, hPm1, hPmχ, by linarith, ?_, ?_, by linarith⟩
  · have : hi ≤ Δ := min_le_left _ _
    linarith
  · have h1 : (lo + hi) / 2 < q / Pm := by have : hi ≤ q / Pm := min_le_right _ _; linarith
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < Pm)).1 h1
    linarith

/-- Two bounds `≤ C₁ x` and `≤ C₂ y` give `≤ max(C₁, C₂) min(x, y)`. -/
theorem le_ofReal_max_mul_min {I : ℝ≥0∞} {C₁ C₂ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : I ≤ ENNReal.ofReal (C₁ * x)) (h₂ : I ≤ ENNReal.ofReal (C₂ * y)) :
    I ≤ ENNReal.ofReal (max C₁ C₂ * min x y) := by
  have h₁' : I ≤ ENNReal.ofReal (max C₁ C₂ * x) :=
    h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
  have h₂' : I ≤ ENNReal.ofReal (max C₁ C₂ * y) :=
    h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hy))
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem natCast_sub_one (hd : 1 ≤ d) : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
  rw [Nat.cast_sub hd, Nat.cast_one]

theorem boxDim_skelSide_lt (hd : 2 ≤ d) {χ : ℝ} (hχ : (d : ℝ) - 1 < χ) (t : ℝ) (p : Fin d × ℕ) :
    (boxDim (skelSide t p) : ℝ) < χ :=
  calc (boxDim (skelSide t p) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.2 (boxDim_skelSide_le t p)
    _ = d - 1 := natCast_sub_one (by omega)
    _ < χ := hχ

theorem skelIdx_nonempty (hd : 1 ≤ d) (m : ℕ) : (skelIdx d m).Nonempty :=
  ⟨(⟨0, by omega⟩, 0), mem_skelIdx.2 (Nat.zero_le m)⟩

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## (5.2) for full cubes and skeletons -/

/-- **(5.2) for full cubes** (part B's I-A5, `k = d`): `E[diam(C; D_X^{3C})^q] ≤ C s^{χ(q)}` for every cube
`C = cube a s` with `0 < s ≤ 1`. -/
theorem exists_lintegral_diamIn_cube_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hχ : (d : ℝ) < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      ∫⁻ ω, diamIn (D (fieldX P W ω)) (tripleCube a s) (cube a s) ^ q ∂P ≤ ENNReal.ofReal (C * s ^ chi ξ Q q) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_diamIn_box_le hd hξ hD hW (ℓ := fun _ => (1 : ℝ))
    (fun _ => zero_le_one) one_pos hq hq' ((Nat.cast_le.2 (boxDim_le _)).trans_lt hχ)
  refine ⟨C, hC0, fun a s hs hs1 => ?_⟩
  have h1 : s • (fun _ : Fin d => (1 : ℝ)) = fun _ => s := by funext i; simp
  have h := hC a s hs hs1
  rwa [h1, mul_one, nbhd_cube_eq_tripleCube, box_const_eq_cube] at h

/-- **(5.2) for skeletons** (part B's I-A5, `k = d − 1`; blueprint B's (6.1)): `E[diam(S_m(C); D_X^{3C})^q] ≤ C s^{χ(q)}`
for the `m`-adic skeleton of every cube `C = cube a s`, `0 < s ≤ 1`. -/
theorem exists_lintegral_diamIn_skeleton_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hχ : (d : ℝ) - 1 < chi ξ Q q) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      ∫⁻ ω, diamIn (D (fieldX P W ω)) (tripleCube a s) (skeleton a s m) ^ q ∂P ≤
        ENNReal.ofReal (C * s ^ chi ξ Q q) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_diamIn_union_le hd hξ hD hW (skelIdx d m) (skelCorner 0 1 m)
    (skelSide 1) (fun p _ => skelSide_nonneg zero_le_one p) one_pos
    (isPreconnected_skeleton hd 0 zero_le_one hm) hq hq' fun p _ => boxDim_skelSide_lt hd hχ 1 p
  refine ⟨C, hC0, fun a s hs hs1 => ?_⟩
  have hU : ∀ p ∈ skelIdx d m, nbhd (a + s • skelCorner 0 1 m p) (s • skelSide 1 p) (s * 1) ⊆ tripleCube a s := by
    intro p hp
    rw [skel_scale_nbhd]
    refine (skelFace_nbhd_subset _ (by positivity) hm (mem_skelIdx.1 hp) _).trans ?_
    rw [smul_zero, add_zero, mul_one, nbhd_cube_eq_tripleCube]
  have h := hC a s hs hs1 (tripleCube a s) hU
  rwa [skeleton_scale, smul_zero, add_zero, mul_one] at h

/-! ## (5.3) -/

/-- **(5.3) for skeletons**, general exponent: `E[(N_ε(S_m(C); D_X^{3C}) − 1)^p] ≤ C ε^{−β} s^{χ(q)β/q}` whenever
`(d − 1) p q < χ(q) β`, `0 < β ≤ q`, `p ≥ 1`. -/
theorem exists_lintegral_coverExcess_skeleton_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) {q p β : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hp : 1 ≤ p)
    (hβ0 : 0 < β) (hβq : β ≤ q) (hkχ : ((d : ℝ) - 1) * p * q < chi ξ Q q * β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) (tripleCube a s) ε (skeleton a s m) : ℝ≥0∞) - 1) ^ p ∂P ≤
        ENNReal.ofReal (C * ε ^ (-β) * s ^ (chi ξ Q q * β / q)) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_coverExcess_le hd hξ hD hW (skelIdx d m) (skelIdx_nonempty (by omega) m)
    (skelCorner 0 1 m) (skelSide 1) (fun p _ => skelSide_nonneg zero_le_one p) one_pos
    (isPreconnected_skeleton hd 0 zero_le_one hm) (k := d - 1) (fun p _ => boxDim_skelSide_le 1 p) hq hq' hp hβ0
    hβq (by rw [natCast_sub_one (by omega)]; exact hkχ)
  refine ⟨C, hC0, fun a s hs hs1 ε hε => ?_⟩
  have hU : ∀ p ∈ skelIdx d m, nbhd (a + s • skelCorner 0 1 m p) (s • skelSide 1 p) (s * 1) ⊆ tripleCube a s := by
    intro p hp
    rw [skel_scale_nbhd]
    refine (skelFace_nbhd_subset _ (by positivity) hm (mem_skelIdx.1 hp) _).trans ?_
    rw [smul_zero, add_zero, mul_one, nbhd_cube_eq_tripleCube]
  have h := hC a s hs hs1 (tripleCube a s) hU ε hε
  rwa [skeleton_scale, smul_zero, add_zero, mul_one] at h

/-- **(5.3) for `∂(2C)` in `3C`**, general exponent (`2C = cube (a − s/2) (2s)` is the concentric double of
`C = cube a s`). -/
theorem exists_lintegral_coverExcess_frontier_double_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q p β : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hp : 1 ≤ p) (hβ0 : 0 < β)
    (hβq : β ≤ q) (hkχ : ((d : ℝ) - 1) * p * q < chi ξ Q q * β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) (tripleCube a s) ε
          (frontier (cube (fun i => a i - s / 2) (2 * s))) : ℝ≥0∞) - 1) ^ p ∂P ≤
        ENNReal.ofReal (C * ε ^ (-β) * s ^ (chi ξ Q q * β / q)) := by
  set o₂ : Fin d → ℝ := fun _ => -(1 / 2) with ho₂
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_coverExcess_le hd hξ hD hW (skelIdx d 1) (skelIdx_nonempty (by omega) 1)
    (skelCorner o₂ 2 1) (skelSide 2) (fun p _ => skelSide_nonneg zero_le_two p) one_half_pos
    (isPreconnected_skeleton hd o₂ zero_le_two le_rfl) (k := d - 1) (fun p _ => boxDim_skelSide_le 2 p) hq hq' hp
    hβ0 hβq (by rw [natCast_sub_one (by omega)]; exact hkχ)
  refine ⟨C, hC0, fun a s hs hs1 ε hε => ?_⟩
  have hcorner : a + s • o₂ = fun i => a i - s / 2 := by
    funext i; simp only [ho₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hU : ∀ p ∈ skelIdx d 1, nbhd (a + s • skelCorner o₂ 2 1 p) (s • skelSide 2 p) (s * (1 / 2)) ⊆
      tripleCube a s := by
    intro p hp
    rw [skel_scale_nbhd]
    refine (skelFace_nbhd_subset _ (by positivity) le_rfl (mem_skelIdx.1 hp) _).trans ?_
    rw [hcorner, show s * 2 = 2 * s by ring, show s * (1 / 2) = s / 2 by ring, nbhd_double_eq_tripleCube]
  have h := hC a s hs hs1 (tripleCube a s) hU ε hε
  rw [skeleton_scale, hcorner, show s * 2 = 2 * s by ring] at h
  refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (tsub_le_tsub_right ?_ 1) (by linarith)) h
  exact ENat.toENNReal_le.2 (MinkowskiContent.Coarse.internalCoverNum_mono_set _ _ _
    (frontier_cube_subset_skeleton _ _))

/-- **(5.3), the paper's form, for skeletons**: for `p ≥ 1`, `α > 0` with `(d−1)q < χ(q)α`, `pα ≤ q` and
`(d−1)p < χ(q)`: `E[(N_ε(S_m(C); D_X^{3C}) − 1)^p] ≤ C min(ε^{−pα}, ε^{−q})` for every cube of side `s ≤ 1`. -/
theorem exists_lintegral_coverExcess_skeleton_le_min (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) {q p α : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hp : 1 ≤ p)
    (hα0 : 0 < α) (hpα : p * α ≤ q) (hα : ((d : ℝ) - 1) * q < chi ξ Q q * α)
    (hpχ : ((d : ℝ) - 1) * p < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) (tripleCube a s) ε (skeleton a s m) : ℝ≥0∞) - 1) ^ p ∂P ≤
        ENNReal.ofReal (C * min (ε ^ (-(p * α))) (ε ^ (-q))) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hχ0 : 0 ≤ chi ξ Q q := le_trans (mul_nonneg hd1 hp0.le) hpχ.le
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_lintegral_coverExcess_skeleton_le hd hξ hD hW hm hq hq' hp
    (mul_pos hp0 hα0) hpα (by nlinarith)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_lintegral_coverExcess_skeleton_le hd hξ hD hW hm hq hq' hp hq le_rfl
    (by nlinarith)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun a s hs hs1 ε hε => ?_⟩
  have hs' : ∀ e : ℝ, 0 ≤ e → s ^ e ≤ 1 := fun e he => Real.rpow_le_one hs.le hs1 he
  refine le_ofReal_max_mul_min (by positivity) (by positivity) ((hC₁ a s hs hs1 ε hε).trans ?_)
    ((hC₂ a s hs hs1 ε hε).trans ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    have := hs' (chi ξ Q q * (p * α) / q) (by positivity)
    have h0 : 0 ≤ C₁ * ε ^ (-(p * α)) := by positivity
    nlinarith
  · refine ENNReal.ofReal_le_ofReal ?_
    have := hs' (chi ξ Q q * q / q) (by positivity)
    have h0 : 0 ≤ C₂ * ε ^ (-q) := by positivity
    nlinarith

/-- **(5.3), the paper's form, for `∂(2C)` in `3C`**. -/
theorem exists_lintegral_coverExcess_frontier_double_le_min (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {q p α : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ)
    (hp : 1 ≤ p) (hα0 : 0 < α) (hpα : p * α ≤ q) (hα : ((d : ℝ) - 1) * q < chi ξ Q q * α)
    (hpχ : ((d : ℝ) - 1) * p < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) (tripleCube a s) ε
          (frontier (cube (fun i => a i - s / 2) (2 * s))) : ℝ≥0∞) - 1) ^ p ∂P ≤
        ENNReal.ofReal (C * min (ε ^ (-(p * α))) (ε ^ (-q))) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hχ0 : 0 ≤ chi ξ Q q := le_trans (mul_nonneg hd1 hp0.le) hpχ.le
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_lintegral_coverExcess_frontier_double_le hd hξ hD hW hq hq' hp
    (mul_pos hp0 hα0) hpα (by nlinarith)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_lintegral_coverExcess_frontier_double_le hd hξ hD hW hq hq' hp hq le_rfl
    (by nlinarith)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun a s hs hs1 ε hε => ?_⟩
  have hs' : ∀ e : ℝ, 0 ≤ e → s ^ e ≤ 1 := fun e he => Real.rpow_le_one hs.le hs1 he
  refine le_ofReal_max_mul_min (by positivity) (by positivity) ((hC₁ a s hs hs1 ε hε).trans ?_)
    ((hC₂ a s hs hs1 ε hε).trans ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    have := hs' (chi ξ Q q * (p * α) / q) (by positivity)
    have h0 : 0 ≤ C₁ * ε ^ (-(p * α)) := by positivity
    nlinarith
  · refine ENNReal.ofReal_le_ofReal ?_
    have := hs' (chi ξ Q q * q / q) (by positivity)
    have h0 : 0 ≤ C₂ * ε ^ (-q) := by positivity
    nlinarith

/-- **(5.3) for `∂(2C)` in `3C` in MA-3's centred convention**: `C = cbox c h` (side `2h ≤ 1`), `2C = cbox c (2h)`,
`3C = obox c (3h)`. -/
theorem exists_lintegral_coverExcess_frontier_cbox_le_min (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {q p α : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ)
    (hp : 1 ≤ p) (hα0 : 0 < α) (hpα : p * α ≤ q) (hα : ((d : ℝ) - 1) * q < chi ξ Q q * α)
    (hpχ : ((d : ℝ) - 1) * p < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Rd d) (h : ℝ), 0 < h → 2 * h ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) (HigherDimLFPP.DGZ.obox c (3 * h)) ε
          (frontier (HigherDimLFPP.DGZ.cbox c (2 * h))) : ℝ≥0∞) - 1) ^ p ∂P ≤
        ENNReal.ofReal (C * min (ε ^ (-(p * α))) (ε ^ (-q))) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_coverExcess_frontier_double_le_min hd hξ hD hW hq hq' hp hα0 hpα hα hpχ
  refine ⟨C, hC0, fun c h hh hh1 ε hε => ?_⟩
  have h1 : HigherDimLFPP.DGZ.cbox c (2 * h) = cube (fun i => (c i - h) - 2 * h / 2) (2 * (2 * h)) := by
    rw [cbox_eq_cube]
    congr 1
    funext i; ring
  have h2 : HigherDimLFPP.DGZ.obox c (3 * h) = tripleCube (fun i => c i - h) (2 * h) := by
    rw [show 3 * h = h + 2 * h by ring, obox_eq_nbhd, nbhd_cube_eq_tripleCube]
  rw [h1, h2]
  exact hC (fun i => c i - h) (2 * h) (by positivity) hh1 ε hε

/-! ## A5.4: full-cube diameters of descendants and shrinking (B-SHRINK) -/

/-- Indices of the level-`n` `m`-adic descendants of a cube. -/
def descIdx (d m n : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.range (m ^ n)

/-- The corner of the descendant `κ` of `cube a s` at level `n` (side `s / m^n`). -/
def descCorner (a : Fin d → ℝ) (s : ℝ) (m n : ℕ) (κ : Fin d → ℕ) : Fin d → ℝ := fun i => a i + s / m ^ n * κ i

theorem card_descIdx (d m n : ℕ) : (descIdx d m n).card = (m ^ d) ^ n := by
  rw [descIdx, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← pow_mul, mul_comm]

/-- **A5.4 (moments)**: `E[(max_κ diam(C_κ; D_X^{3C_κ}))^q] ≤ C (m^d)^n (s/m^n)^{χ(q)}` for the level-`n` `m`-adic
descendants of every cube of side `s ∈ (0, 1]`, uniformly in its position (`χ(q) > d`). -/
theorem exists_lintegral_iSup_diamIn_desc_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hχ : (d : ℝ) < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 → ∀ m n : ℕ, 1 ≤ m →
      ∫⁻ ω, (⨆ κ : descIdx d m n, diamIn (D (fieldX P W ω)) (tripleCube (descCorner a s m n κ) (s / m ^ n))
          (cube (descCorner a s m n κ) (s / m ^ n))) ^ q ∂P ≤
        ENNReal.ofReal (C * ((m : ℝ) ^ d) ^ n * (s / m ^ n) ^ chi ξ Q q) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_diamIn_cube_le hd hξ hD hW hq hq' hχ
  refine ⟨C, hC0, fun a s hs hs1 m n hm => ?_⟩
  have hmn : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  have hs' : 0 < s / m ^ n := div_pos hs (by positivity)
  have hs1' : s / m ^ n ≤ 1 := (div_le_self hs.le hmn).trans hs1
  have hmeas : ∀ κ : descIdx d m n, AEMeasurable (fun ω => diamIn (D (fieldX P W ω))
      (tripleCube (descCorner a s m n κ) (s / m ^ n)) (cube (descCorner a s m n κ) (s / m ^ n))) P := by
    intro κ
    refine aemeasurable_diamIn_fieldX hD hW ?_ ?_
    · rw [← nbhd_cube_eq_tripleCube]; exact isOpen_nbhd _ _ _
    · rw [← nbhd_cube_eq_tripleCube, ← box_const_eq_cube]; exact box_subset_nbhd _ _ hs'
  calc ∫⁻ ω, (⨆ κ : descIdx d m n, diamIn (D (fieldX P W ω)) (tripleCube (descCorner a s m n κ) (s / m ^ n))
          (cube (descCorner a s m n κ) (s / m ^ n))) ^ q ∂P
      ≤ ∑ κ : descIdx d m n, ∫⁻ ω, diamIn (D (fieldX P W ω)) (tripleCube (descCorner a s m n κ) (s / m ^ n))
          (cube (descCorner a s m n κ) (s / m ^ n)) ^ q ∂P := lintegral_iSup_rpow_le_sum hmeas hq
    _ ≤ ∑ _κ : descIdx d m n, ENNReal.ofReal (C * (s / m ^ n) ^ chi ξ Q q) :=
        Finset.sum_le_sum fun κ _ => hC _ _ hs' hs1'
    _ = ENNReal.ofReal (C * ((m : ℝ) ^ d) ^ n * (s / m ^ n) ^ chi ξ Q q) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_descIdx, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring

/-- **A5.4 (shrinking, B-SHRINK)**: for every cube of side `s ∈ (0, 1]` and `m ≥ 2`, almost surely
`max_{κ} diam(C_κ; D_X^{3C_κ}) → 0` over the level-`n` `m`-adic descendants as `n → ∞`. -/
theorem ae_tendsto_iSup_diamIn_desc (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hχ : (d : ℝ) < chi ξ Q q)
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ κ : descIdx d m n, diamIn (D (fieldX P W ω))
      (tripleCube (descCorner a s m n κ) (s / m ^ n)) (cube (descCorner a s m n κ) (s / m ^ n))) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_iSup_diamIn_desc_le hd hξ hD hW hq hq' hχ
  set M : ℕ → Ω → ℝ≥0∞ := fun n ω => ⨆ κ : descIdx d m n, diamIn (D (fieldX P W ω))
      (tripleCube (descCorner a s m n κ) (s / m ^ n)) (cube (descCorner a s m n κ) (s / m ^ n)) with hMdef
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hMm : ∀ n, AEMeasurable (M n) P := fun n => by
    refine AEMeasurable.iSup fun κ => aemeasurable_diamIn_fieldX hD hW ?_ ?_
    · rw [← nbhd_cube_eq_tripleCube]; exact isOpen_nbhd _ _ _
    · rw [← nbhd_cube_eq_tripleCube, ← box_const_eq_cube]
      exact box_subset_nbhd _ _ (div_pos hs (by positivity))
  set ρ : ℝ := (m : ℝ) ^ d * (((m : ℝ) ^ chi ξ Q q)⁻¹) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρdef, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos (by linarith) _), ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hm1 hχ
  have hbound : ∀ n, ∫⁻ ω, M n ω ^ q ∂P ≤ ENNReal.ofReal (C * s ^ chi ξ Q q * ρ ^ n) := by
    intro n
    refine (hC a s hs hs1 m n (by omega)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.div_rpow hs.le (by positivity), ← Real.rpow_pow_comm (by positivity), hρdef, mul_pow, inv_pow]
    field_simp
  have hsum : ∫⁻ ω, ∑' n, M n ω ^ q ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hMm n).pow_const q]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n => (hMm n).pow_const q) hsum] with ω hω
  have h0 : Tendsto (fun n => M n ω ^ q) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 := ((ENNReal.continuous_rpow_const (y := q⁻¹)).tendsto 0).comp h0
  rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  exact ENNReal.rpow_rpow_inv hq.ne' _

/-! ## The union of the boundaries of the children (blueprint B's partition skeleton `S_C`) -/

omit [NeZero d] in
/-- The union of the boundaries of the `m`-adic children of `cube a s` lies in the `m`-adic skeleton. -/
theorem iUnion_frontier_children_subset_skeleton (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) :
    (⋃ κ ∈ descIdx d m 1, frontier (cube (descCorner a s m 1 κ) (s / (m : ℝ) ^ 1))) ⊆ skeleton a s m := by
  refine iUnion₂_subset fun κ hκ => ?_
  have hκ' : ∀ i, κ i < m := fun i => by
    have := (Fintype.mem_piFinset.1 hκ) i
    rwa [Finset.mem_range, pow_one] at this
  have h := frontier_child_subset_skeleton a hs hm hκ'
  have e : descCorner a s m 1 κ = fun i => a i + s / m * κ i := by
    funext i; simp only [descCorner, pow_one]
  rw [e, pow_one]
  exact h

/-- **(5.2) for the union of the children's boundaries** (blueprint B's (6.1)). -/
theorem exists_lintegral_diamIn_children_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hχ : (d : ℝ) - 1 < chi ξ Q q) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      ∫⁻ ω, diamIn (D (fieldX P W ω)) (tripleCube a s)
          (⋃ κ ∈ descIdx d m 1, frontier (cube (descCorner a s m 1 κ) (s / (m : ℝ) ^ 1))) ^ q ∂P ≤
        ENNReal.ofReal (C * s ^ chi ξ Q q) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_diamIn_skeleton_le hd hξ hD hW hq hq' hχ hm
  refine ⟨C, hC0, fun a s hs hs1 => le_trans (lintegral_mono fun ω => ?_) (hC a s hs hs1)⟩
  exact ENNReal.rpow_le_rpow (diamIn_mono_set _ _ (iUnion_frontier_children_subset_skeleton a hs.le hm)) hq.le

/-- **(5.3), the paper's form, for the union of the children's boundaries** (part B's I-A6, first geometry with
`m = 2`). -/
theorem exists_lintegral_coverExcess_children_le_min (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) {q p α : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hp : 1 ≤ p)
    (hα0 : 0 < α) (hpα : p * α ≤ q) (hα : ((d : ℝ) - 1) * q < chi ξ Q q * α)
    (hpχ : ((d : ℝ) - 1) * p < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) (tripleCube a s) ε
          (⋃ κ ∈ descIdx d m 1, frontier (cube (descCorner a s m 1 κ) (s / (m : ℝ) ^ 1))) : ℝ≥0∞) - 1) ^ p ∂P ≤
        ENNReal.ofReal (C * min (ε ^ (-(p * α))) (ε ^ (-q))) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_coverExcess_skeleton_le_min hd hξ hD hW hm hq hq' hp hα0 hpα hα hpχ
  refine ⟨C, hC0, fun a s hs hs1 ε hε => le_trans (lintegral_mono fun ω => ?_) (hC a s hs hs1 ε hε)⟩
  refine ENNReal.rpow_le_rpow (tsub_le_tsub_right ?_ 1) (by linarith)
  exact ENat.toENNReal_le.2 (MinkowskiContent.Coarse.internalCoverNum_mono_set _ _ _
    (iUnion_frontier_children_subset_skeleton a hs.le hm))

end Field

end MinkowskiContent.Boundary
