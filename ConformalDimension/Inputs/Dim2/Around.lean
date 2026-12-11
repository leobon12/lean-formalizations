import ConformalDimension.Inputs.Dim2.SetDist
import HigherDimLQGMetric.Sharp.W2Around

/-!
# Relaxed copies, `3 ≤ d` → `2 ≤ d`: the upper tail of around distances ([2, Prop 4.10], upper half)

Ruling C5 (`planning/RULINGS.md`). Verbatim copies of declarations of the HigherDimLQGMetric library
(the released `HigherDimLQGMetric` sources, development checkout 945f42c64) in which ONLY the hypothesis
`hd : 3 ≤ d` was relaxed to `hd : 2 ≤ d`; statements and proofs are otherwise unchanged. The proofs use `hd` only
through `omega` (to get `1 < d`, for the connectedness of spheres) or by passing it to other relaxed copies, which
name resolution inside the namespace `ConformalDimension.Dim2` selects before the opened originals.

Originals (file:line of the `theorem` line):
* `w2_middle_sphere_paths` — `HigherDimLQGMetric/Sharp/W2AroundGeom.lean:85`;
* `w2_around_good_event` — `HigherDimLQGMetric/Sharp/W2Around.lean:21`;
* `around_upper_superpoly` — `HigherDimLQGMetric/Sharp/W2Around.lean:146`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension.Dim2

open MeasureTheory Set Metric
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open scoped ENNReal

variable {d : ℕ}

/-- Uniform Lipschitz connections between points of the middle sphere, with a
uniform Euclidean margin inside the annulus. -/
theorem w2_middle_sphere_paths (hd : 2 ≤ d) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) :
    ∃ Λ R δ : ℝ, 0 ≤ Λ ∧ 0 ≤ R ∧ 0 < δ ∧
      ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ z x y : Rd d,
        x ∈ sphere z (((r₁ + r₂) / 2) * 𝕣) →
        y ∈ sphere z (((r₁ + r₂) / 2) * 𝕣) →
        ∃ P : ℝ → Rd d,
          LipschitzOnWith (Real.toNNReal (𝕣 * Λ)) P (Icc 0 1) ∧
          P 0 = x ∧ P 1 = y ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ‖P t - z‖ ≤ R * 𝕣) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            ball (P t) (δ * 𝕣) ⊆ ann z (r₁ * 𝕣) (r₂ * 𝕣)) := by
  let Δ : ℝ := r₂ - r₁
  let m : ℝ := (r₁ + r₂) / 2
  let δ : ℝ := Δ / 8
  let U₀ : Set (Rd d) := ann 0 (r₁ + Δ / 4) (r₂ - Δ / 4)
  let K : Set (Rd d) := sphere 0 m
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith only [hr₂]
  have hm : 0 < m := by dsimp [m]; linarith only [hr₁, hr₂]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hKcompact : IsCompact K := isCompact_sphere 0 m
  have hrank : 1 < Module.rank ℝ (Rd d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < d by omega)
  have hKconn : IsConnected K := isConnected_sphere hrank 0 hm.le
  have hKU : K ⊆ U₀ := by
    intro v hv
    have hn : ‖v‖ = m := by simpa only [K, mem_sphere, dist_zero_right] using hv
    change r₁ + Δ / 4 < ‖v - 0‖ ∧ ‖v - 0‖ < r₂ - Δ / 4
    simp only [sub_zero, hn]
    dsimp [m, Δ]
    constructor <;> linarith only [hr₂]
  obtain ⟨Λ, hΛ, hpaths⟩ := w2_uniform_lipschitz_paths hKcompact hKconn
    hKconn.nonempty (isOpen_ann _ _ _) hKU
  let R : ℝ := r₂ + 1
  have hR : 0 ≤ R := by dsimp [R]; linarith only [hr₁, hr₂]
  refine ⟨Λ, R, δ, hΛ, hR, hδ, ?_⟩
  intro 𝕣 h𝕣 z x y hx hy
  let u : Rd d := 𝕣⁻¹ • (x - z)
  let v : Rd d := 𝕣⁻¹ • (y - z)
  have hu : u ∈ K := by
    have hxnorm : ‖x - z‖ = m * 𝕣 := by
      simpa only [mem_sphere, dist_eq_norm, norm_sub_rev] using hx
    change u ∈ sphere 0 m
    rw [mem_sphere, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h𝕣), hxnorm]
    field_simp
  have hv : v ∈ K := by
    have hynorm : ‖y - z‖ = m * 𝕣 := by
      simpa only [mem_sphere, dist_eq_norm, norm_sub_rev] using hy
    change v ∈ sphere 0 m
    rw [mem_sphere, dist_zero_right]
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h𝕣), hynorm]
    field_simp
  obtain ⟨Q, hQLip, hQ0, hQ1, hQU⟩ := hpaths u hu v hv
  let P : ℝ → Rd d := fun t => z + 𝕣 • Q t
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have h := (lipschitzOnWith_iff_dist_le_mul.mp hQLip) s hs t ht
    have hdist : dist (P s) (P t) = 𝕣 * dist (Q s) (Q t) := by
      dsimp [P]
      rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos h𝕣]
    rw [hdist, Real.coe_toNNReal _ (mul_nonneg h𝕣.le hΛ)]
    rw [Real.coe_toNNReal _ hΛ] at h
    nlinarith only [h, h𝕣]
  · dsimp [P]
    rw [hQ0]
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ h𝕣.ne', one_smul]
    abel
  · dsimp [P]
    rw [hQ1]
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ h𝕣.ne', one_smul]
    abel
  · intro t ht
    have hQt := hQU ht
    have hQhi : ‖Q t‖ < r₂ - Δ / 4 := by simpa only [sub_zero] using hQt.2
    have hscale : ‖P t - z‖ = 𝕣 * ‖Q t‖ := by
      dsimp [P]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h𝕣]
    rw [hscale]
    have hmul := mul_lt_mul_of_pos_left hQhi h𝕣
    dsimp [R]
    nlinarith only [hmul, hΔ, h𝕣]
  · intro t ht w hw
    have hQt := hQU ht
    have hQlo : r₁ + Δ / 4 < ‖Q t‖ := by simpa only [sub_zero] using hQt.1
    have hQhi : ‖Q t‖ < r₂ - Δ / 4 := by simpa only [sub_zero] using hQt.2
    have hscale : ‖P t - z‖ = 𝕣 * ‖Q t‖ := by
      dsimp [P]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h𝕣]
    have hlo := mul_lt_mul_of_pos_left hQlo h𝕣
    have hhi := mul_lt_mul_of_pos_left hQhi h𝕣
    have hwd : ‖w - P t‖ < δ * 𝕣 := by
      simpa only [mem_ball, dist_eq_norm] using hw
    have htri₁ : ‖P t - z‖ ≤ ‖w - z‖ + ‖w - P t‖ := by
      have he : P t - z = (P t - w) + (w - z) := by abel
      rw [he]
      have hh := norm_add_le (P t - w) (w - z)
      simpa only [norm_sub_rev, add_comm] using hh
    have htri₂ : ‖w - z‖ ≤ ‖P t - z‖ + ‖w - P t‖ := by
      have he : w - z = (w - P t) + (P t - z) := by abel
      rw [he]
      simpa only [add_comm] using norm_add_le (w - P t) (P t - z)
    change r₁ * 𝕣 < ‖w - z‖ ∧ ‖w - z‖ < r₂ * 𝕣
    dsimp [δ] at hwd
    rw [hscale] at htri₁ htri₂
    constructor <;> nlinarith only [hlo, hhi, hwd, htri₁, htri₂, hΔ, h𝕣]

/-- The uniform middle-sphere path gives a deterministic bound for every pair
of crossings on the same grid events. -/
theorem w2_around_good_event (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (D : DistRd d → ContMetric d) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) {C M : ℝ} (hC : 0 < C) :
    ∃ B ε₀ : ℝ, 1 ≤ B ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (g : DistRd d) (𝕣 : ℝ), 0 < 𝕣 → ∀ (z : Rd d) (ε : ℝ),
        ε ∈ Ioo (0 : ℝ) ε₀ →
        (∀ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩ ball (0 : Rd d) (𝕣 / ε),
          ∃ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
            w2GoodSphere ξ Q D g C (z + w) (𝕣 / 2 ^ k)) →
        (∀ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩ ball (0 : Rd d) (𝕣 / ε),
          ∀ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
            |sphereAvg g (𝕣 / 2 ^ k) (z + w) - sphereAvg g 𝕣 z| ≤
              Real.sqrt M * Real.log ε⁻¹) →
        aroundDist (D g) z (r₁ * 𝕣) (r₂ * 𝕣) ≤
          ENNReal.ofReal ((B * ε ^ (-(2 + ξ * Real.sqrt M))) *
            (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z))) := by
  classical
  obtain ⟨Λ, R, δ, hΛ, hR, hδ, hpath⟩ := w2_middle_sphere_paths hd hr₁ hr₂
  let ε₀ : ℝ := min (1 / 2) (min (1 / (R + 2)) (min (δ / 3) ((r₂ - r₁) / 4)))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let B : ℝ := max 1 ((2 * Λ + 2) * C)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, ε₀, hB, hε₀, hε₀1, ?_⟩
  intro g 𝕣 h𝕣 z ε hε hgrid hfield
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 hε₀1
  have hεR : ε < 1 / (R + 2) := lt_of_lt_of_le hε.2
    ((min_le_right _ _).trans (min_le_left _ _))
  have hεδ : 3 * ε * 𝕣 ≤ δ * 𝕣 := by
    have he : ε < δ / 3 := lt_of_lt_of_le hε.2
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [he, h𝕣]
  have hgap : 2 * (ε * 𝕣) < r₂ * 𝕣 - r₁ * 𝕣 := by
    have he : ε < (r₂ - r₁) / 4 := lt_of_lt_of_le hε.2
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hmul := mul_lt_mul_of_pos_right he h𝕣
    nlinarith only [hmul, h𝕣, hr₂]
  have hmid₁ : r₁ * 𝕣 < (r₁ + r₂) / 2 * 𝕣 := by
    have he : r₁ < (r₁ + r₂) / 2 := by linarith only [hr₂]
    exact mul_lt_mul_of_pos_right he h𝕣
  have hmid₂ : (r₁ + r₂) / 2 * 𝕣 < r₂ * 𝕣 := by
    have he : (r₁ + r₂) / 2 < r₂ := by linarith only [hr₂]
    exact mul_lt_mul_of_pos_right he h𝕣
  have hS : 0 ≤ 𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z) := by positivity
  have hfac : 0 ≤ 2 * (𝕣 * Λ) / (ε ^ 2 * 𝕣) + 2 := by positivity
  have hreal := w2_chain_coefficient hΛ hC.le h𝕣
    (show ε ∈ Ioo (0 : ℝ) 1 from ⟨hε0, hε1⟩) hS
    (u := ξ * Real.sqrt M)
  have hBreal : ((2 * Λ + 2) * C * ε ^ (-(2 + ξ * Real.sqrt M))) *
      (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z)) ≤
      (B * ε ^ (-(2 + ξ * Real.sqrt M))) *
      (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z)) := by
    have hbc : (2 * Λ + 2) * C ≤ B := le_max_right _ _
    gcongr
  let V : Set (Rd d) := ann z (r₁ * 𝕣) (r₂ * 𝕣)
  have hpair : ∀ P₁ P₂ : ℝ → Rd d,
      IsShellCrossing z (r₁ * 𝕣) (r₂ * 𝕣) P₁ →
      IsShellCrossing z (r₁ * 𝕣) (r₂ * 𝕣) P₂ →
      (⨅ (s ∈ Ioo (0 : ℝ) 1) (t ∈ Ioo (0 : ℝ) 1),
        (D g).internal V (P₁ s) (P₂ t)) ≤
      ENNReal.ofReal ((B * ε ^ (-(2 + ξ * Real.sqrt M))) *
        (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z))) := by
    intro P₁ P₂ hP₁ hP₂
    obtain ⟨s, hs, hxs⟩ := w2_crossing_hits_sphere hP₁ hmid₁ hmid₂
    obtain ⟨t, ht, hyt⟩ := w2_crossing_hits_sphere hP₂ hmid₁ hmid₂
    obtain ⟨Γ, hΓLip, hΓ0, hΓ1, hΓbound, hΓmargin⟩ :=
      hpath 𝕣 h𝕣 z (P₁ s) (P₂ t) hxs hyt
    let K₁ : Set (Rd d) := P₁ '' Ioo (0 : ℝ) 1
    let K₂ : Set (Rd d) := P₂ '' Ioo (0 : ℝ) 1
    have hK₁c : IsConnected K₁ := w2_crossing_interior_connected hP₁
    have hK₂c : IsConnected K₂ := w2_crossing_interior_connected hP₂
    have hK₁V : K₁ ⊆ V := by rintro x ⟨u, hu, rfl⟩; exact hP₁.inside hu
    have hK₁b : ∀ c : Rd d, ¬ K₁ ⊆ ball c (ε * 𝕣) := by
      intro c
      exact w2_crossing_interior_not_ball hP₁ hgap
    have hK₂b : ∀ c : Rd d, ¬ K₂ ⊆ ball c (ε * 𝕣) := by
      intro c
      exact w2_crossing_interior_not_ball hP₂ hgap
    have hdet := w2_setDist_det hd hξ hQ D g V K₁ K₂ z h𝕣 hR
      (show ε ∈ Ioo (0 : ℝ) 1 from ⟨hε0, hε1⟩) hεR
      (mul_nonneg h𝕣.le hΛ) hC.le (mul_pos hδ h𝕣) hεδ Γ hΓLip
      hΓbound hΓmargin hK₁c hK₂c
      (by exact ⟨s, hs, hΓ0.symm⟩) (by exact ⟨t, ht, hΓ1.symm⟩)
      hK₁V hK₁b hK₂b hgrid hfield
    have hrealbound : setDistIn (D g) V K₁ K₂ ≤
        ENNReal.ofReal ((B * ε ^ (-(2 + ξ * Real.sqrt M))) *
          (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z))) := by
      calc
        setDistIn (D g) V K₁ K₂ ≤
            ENNReal.ofReal (2 * (𝕣 * Λ) / (ε ^ 2 * 𝕣) + 2) *
              ENNReal.ofReal (C * 𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z) *
                ε ^ (-(ξ * Real.sqrt M))) := hdet
        _ = ENNReal.ofReal ((2 * (𝕣 * Λ) / (ε ^ 2 * 𝕣) + 2) *
            (C * (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z)) *
              ε ^ (-(ξ * Real.sqrt M)))) := by
                rw [ENNReal.ofReal_mul hfac]
                congr 1
                ring_nf
        _ ≤ ENNReal.ofReal (((2 * Λ + 2) * C * ε ^ (-(2 + ξ * Real.sqrt M))) *
            (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z))) :=
          ENNReal.ofReal_le_ofReal hreal
        _ ≤ _ := ENNReal.ofReal_le_ofReal hBreal
    have hInf : (⨅ (s ∈ Ioo (0 : ℝ) 1) (t ∈ Ioo (0 : ℝ) 1),
        (D g).internal V (P₁ s) (P₂ t)) ≤ setDistIn (D g) V K₁ K₂ := by
      unfold setDistIn
      refine le_iInf ?_
      intro x
      refine le_iInf ?_
      intro hx
      obtain ⟨u, hu, rfl⟩ := hx
      refine le_iInf ?_
      intro y
      refine le_iInf ?_
      intro hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact iInf_le_of_le u (iInf_le_of_le hu
        (iInf_le_of_le v (iInf_le_of_le hv le_rfl)))
    exact hInf.trans hrealbound
  unfold aroundDist
  refine iSup_le fun P₁ => iSup_le fun P₂ => iSup_le fun hP₁ => iSup_le fun hP₂ => ?_
  exact hpair P₁ P₂ hP₁ hP₂

/-- Proposition 4.10, upper half: a superpolynomial outer tail for distance
around an annulus. -/
theorem around_upper_superpoly (hA1 : ShellInputA1 d) (hd : 2 ≤ d)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsSharpWeakExpMetric d ξ Q D)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ z : Rd d, ∀ A : ℝ, 1 ≤ A →
      P {ω | ENNReal.ofReal (A * 𝕣 ^ (ξ * Q) *
        Real.exp (ξ * sphereAvg (h ω) 𝕣 z)) <
        aroundDist (D (h ω)) z (r₁ * 𝕣) (r₂ * 𝕣)} ≤
        ENNReal.ofReal (C * A ^ (-p)) := by
  classical
  obtain ⟨M, hM, hMb⟩ := w2_choose_gaussian_exponent d hξ hp
  let a : ℝ := 2 + ξ * Real.sqrt M
  let b : ℝ := M / 8 - (3 * d + 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 2 * a * p ≤ b := hMb
  have hbpos : 0 < b := lt_of_lt_of_le (mul_pos (mul_pos two_pos ha) hp) hb
  obtain ⟨Cg, Kg, hCg, hGood⟩ := w2_goodSphere_everywhere hA1 hd hD hbpos
  obtain ⟨Kv, hGauss⟩ := w2_lemma49_grid_shifted hd
  obtain ⟨B, ε₀, hB, hε₀, hε₀1, hDet⟩ :=
    w2_around_good_event hd hξ hQ D hr₁ h12 hCg (M := M)
  obtain ⟨A₀, hA₀, hChoice⟩ := w2_power_choice ha hb hB hε₀
  let Gc : ℝ := 4 * (25 * (d : ℝ)) ^ d * Real.exp (M * Kv / 32)
  have hGc : 0 ≤ Gc := by dsimp [Gc]; positivity
  let Kc : ℝ := max 0 Kg + Gc
  have hKc : 0 ≤ Kc := add_nonneg (le_max_left _ _) hGc
  let C : ℝ := max Kc (A₀ ^ p)
  have hCK : Kc ≤ C := le_max_left _ _
  have hCA : A₀ ^ p ≤ C := le_max_right _ _
  refine ⟨C, ?_⟩
  intro Ω _ P _ h hh 𝕣 h𝕣 z A hA
  let BadA : Set Ω := {ω | ENNReal.ofReal (A * 𝕣 ^ (ξ * Q) *
    Real.exp (ξ * sphereAvg (h ω) 𝕣 z)) <
    aroundDist (D (h ω)) z (r₁ * 𝕣) (r₂ * 𝕣)}
  change P BadA ≤ _
  by_cases hlarge : A₀ ≤ A
  · let ε : ℝ := A ^ (-(1 / (2 * a)))
    obtain ⟨hε, hBA, htail⟩ := hChoice A hlarge
    have hεone : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, lt_of_lt_of_le hε.2 hε₀1⟩
    let Gbad : Set Ω := {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
      ball (0 : Rd d) (𝕣 / ε),
      ∀ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
        ¬ w2GoodSphere ξ Q D (h ω) Cg (z + w) (𝕣 / 2 ^ k)}
    let Fbad : Set Ω := {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
      ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
        ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
        Real.sqrt M * Real.log ε⁻¹ <
          |sphereAvg (h ω) (𝕣 / 2 ^ k) (z + w) - sphereAvg (h ω) 𝕣 z|}
    have hsub : BadA ⊆ Gbad ∪ Fbad := by
      intro ω hω
      by_cases hgb : ω ∈ Gbad
      · exact Or.inl hgb
      by_cases hfb : ω ∈ Fbad
      · exact Or.inr hfb
      exfalso
      have hgrid : ∀ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
          ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
          ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
          w2GoodSphere ξ Q D (h ω) Cg (z + w) (𝕣 / 2 ^ k) := by
        intro w hw
        by_contra hnone
        apply hgb
        refine ⟨w, hw, ?_⟩
        intro k hklo hkhi hgood
        exact hnone ⟨k, hklo, hkhi, hgood⟩
      have hfield : ∀ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
          ball (0 : Rd d) (𝕣 / ε), ∀ k : ℕ,
          ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
          |sphereAvg (h ω) (𝕣 / 2 ^ k) (z + w) - sphereAvg (h ω) 𝕣 z| ≤
            Real.sqrt M * Real.log ε⁻¹ := by
        intro w hw k hklo hkhi
        exact le_of_not_gt (fun hb => hfb ⟨w, hw, k, hklo, hkhi, hb⟩)
      have hdω := hDet (h ω) 𝕣 h𝕣 z ε hε hgrid hfield
      have hS : 0 ≤ 𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) 𝕣 z) := by
        positivity
      have hreal : (B * ε ^ (-a)) *
          (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) 𝕣 z)) ≤
          A * (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) 𝕣 z)) :=
        mul_le_mul_of_nonneg_right hBA hS
      have hcontr : aroundDist (D (h ω)) z (r₁ * 𝕣) (r₂ * 𝕣) ≤
          ENNReal.ofReal (A * 𝕣 ^ (ξ * Q) *
            Real.exp (ξ * sphereAvg (h ω) 𝕣 z)) := by
        have h' := hdω.trans (ENNReal.ofReal_le_ofReal hreal)
        simpa only [a, mul_assoc] using h'
      exact (not_lt_of_ge hcontr) hω
    have hG : P Gbad ≤ ENNReal.ofReal (max 0 Kg * ε ^ b) := by
      have h := hGood P h hh 𝕣 h𝕣 z ε hεone
      have hcoef : Kg * ε ^ b ≤ max 0 Kg * ε ^ b :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact h.trans (ENNReal.ofReal_le_ofReal hcoef)
    have hF : P Fbad ≤ ENNReal.ofReal (Gc * ε ^ b) := by
      simpa only [Fbad, Gc, b] using hGauss P h hh h𝕣 hεone hM.le z
    have hbound : P BadA ≤ ENNReal.ofReal (Kc * ε ^ b) := by
      calc
        P BadA ≤ P (Gbad ∪ Fbad) := measure_mono hsub
        _ ≤ P Gbad + P Fbad := measure_union_le _ _
        _ ≤ ENNReal.ofReal (max 0 Kg * ε ^ b) +
            ENNReal.ofReal (Gc * ε ^ b) := add_le_add hG hF
        _ = ENNReal.ofReal (Kc * ε ^ b) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp [Kc]
          ring
    have htail' : Kc * ε ^ b ≤ C * A ^ (-p) := by
      calc
        Kc * ε ^ b ≤ Kc * A ^ (-p) := mul_le_mul_of_nonneg_left htail hKc
        _ ≤ C * A ^ (-p) := mul_le_mul_of_nonneg_right hCK (by positivity)
    exact hbound.trans (ENNReal.ofReal_le_ofReal htail')
  · have hsmall : A < A₀ := lt_of_not_ge hlarge
    have hA0 : 0 < A := by linarith only [hA]
    have hAp : A ^ p ≤ A₀ ^ p := Real.rpow_le_rpow hA0.le hsmall.le hp.le
    have hAinv : 0 ≤ A ^ (-p) := (Real.rpow_pos_of_pos hA0 _).le
    have hprod : 1 ≤ A₀ ^ p * A ^ (-p) := by
      have hmul := mul_le_mul_of_nonneg_right hAp hAinv
      rw [Real.rpow_neg hA0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hA0 p).ne'] at hmul
      rw [Real.rpow_neg hA0.le]
      exact hmul
    have hCprod : 1 ≤ C * A ^ (-p) := hprod.trans
      (mul_le_mul_of_nonneg_right hCA hAinv)
    calc
      P BadA ≤ 1 := by simpa only [measure_univ] using (measure_mono (subset_univ BadA) : P BadA ≤ P univ)
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C * A ^ (-p)) := ENNReal.ofReal_le_ofReal hCprod

end ConformalDimension.Dim2
