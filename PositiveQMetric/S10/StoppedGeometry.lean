import PositiveQMetric.S07.LargeGap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import HigherDimLFPP.Lower.Frames

/-!
# SV-10.2: the deterministic stopping and transport geometry

Paper, proof of Lemma 10.1, text lines 1976–1981 (PDF pp. 36–37): "From a cheap
source crossing at cutoff `n − k₀`, stop the initial segment at its first
Euclidean displacement `ℓ`. Cover its starting boundary point and displacement
direction by patches … The patch centers can be chosen at separation exactly `ℓ`,
and the stopped path stays in a fixed containing ball. Translation, rotation, and
scaling by `ℓ^{-1}` map this geometry to small balls about `0, e₁` inside `B₂`."

* `s10_first_displacement`: a piecewise `C¹` path from `y` reaching Euclidean
  distance `≥ ℓ` from `y` has a first time `τ` with `‖γ τ - y‖ = ℓ`; the subpath
  on `[0,τ]` stays in the closed ball `B̄(y,ℓ)`, so
  `D(y, γ τ; B̄(y,ℓ)) ≤ len(γ)` and `y, γ τ` are joined in that ball.
* `s10_transport_cubes`: with `S(w) = a + ℓ O⁻¹ w`, a start patch `‖y-a‖ < ℓδ/16`
  and a direction patch `‖ℓ⁻¹(z-y) - v‖ < δ/16` with `O v = e₁`, the distance of
  the pulled-back field between the cubes `B_{δ/8}(0)` and `B_{δ/8}(e₁)` inside
  `B₂ = (-2,2)^d` is at most `ℓ^{-1}` times the ball distance (exact similarity
  covariance `HigherDimLFPP.lfppDistOn_sim_image` and domain monotonicity).
* `s10_shell_cover`: a cheap crossing of the shell `B_{2R} \ B_R` (`R ≥ ℓ`) lands,
  after stopping and transport, in one of the finitely many patch pairs.
The cubes are the open coordinate cubes `obox`, as in the blueprint's
`B_r(z) = z + (-r,r)^d`; the ball and the rotation are Euclidean.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **First Euclidean displacement** (deterministic stopping). -/
theorem s10_first_displacement {ξ : ℝ} {φ : Rd d → ℝ} (hφ : Continuous φ)
    {γ : ℝ → Rd d} {y x : Rd d} (hγ : IsPcwC1Path γ y x) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hfar : ℓ ≤ ‖x - y‖) :
    ∃ τ ∈ Icc (0 : ℝ) 1, ‖γ τ - y‖ = ℓ ∧ PcwJoined (closedBall y ℓ) y (γ τ) ∧
      lfppDistOn ξ φ (closedBall y ℓ) y (γ τ) ≤ lfppLength ξ φ γ := by
  set S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' {p | ℓ ≤ ‖p - y‖} with hS
  have hSc : IsClosed S := hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simp [hγ.target, hfar]⟩
  have hSne : S.Nonempty := ⟨1, h1⟩
  have hSbdd : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem hSne hSbdd
  have hτ1 : τ ≤ 1 := csInf_le hSbdd h1
  have hτ0 : 0 ≤ τ := hτS.1.1
  have hbefore : ∀ u ∈ Ico (0 : ℝ) τ, ‖γ u - y‖ < ℓ := by
    intro u hu
    by_contra hcon
    push Not at hcon
    have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hτ1⟩, hcon⟩
    exact absurd (csInf_le hSbdd huS) (not_le.mpr hu.2)
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hτS.2
      simp only [mem_preimage, mem_ofPred_eq, ← h, hγ.source, sub_self, norm_zero] at this
      linarith
  -- the whole initial segment lies in the closed ball
  set T : Set ℝ := Icc 0 1 ∩ γ ⁻¹' closedBall y ℓ with hT
  have hTc : IsClosed T :=
    hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall
  have hIco : Ico (0 : ℝ) τ ⊆ T := fun u hu =>
    ⟨⟨hu.1, hu.2.le.trans hτ1⟩, mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hbefore u hu).le)⟩
  have hIcc : Icc (0 : ℝ) τ ⊆ T := by
    rw [← closure_Ico hτpos.ne]
    exact hTc.closure_subset_iff.mpr hIco
  have hτT := hIcc ⟨hτ0, le_rfl⟩
  have hτnorm : ‖γ τ - y‖ = ℓ := by
    apply le_antisymm
    · have := hτT.2; rw [mem_preimage, mem_closedBall, dist_eq_norm] at this; exact this
    · exact hτS.2
  -- the subpath
  have hsub := hγ.subPath le_rfl hτ0 hτ1
  rw [hγ.source] at hsub
  have hmaps : MapsTo (subPath γ 0 τ) (Icc 0 1) (closedBall y ℓ) := by
    intro u hu
    have := affine_mem_Icc hτ0 hu
    exact (hIcc this).2
  refine ⟨τ, ⟨hτ0, hτ1⟩, hτnorm, ⟨_, hsub, hmaps⟩, ?_⟩
  calc lfppDistOn ξ φ (closedBall y ℓ) y (γ τ) ≤ lfppLength ξ φ (subPath γ 0 τ) :=
        lfppDistOn_le_lfppLength hsub hmaps
    _ = ∫ u in (0 : ℝ)..τ, lfppIntegrand ξ φ γ u := lfppLength_subPath ξ φ γ hτ0
    _ ≤ ∫ u in (0 : ℝ)..1, lfppIntegrand ξ φ γ u :=
        intervalIntegral.integral_mono_interval le_rfl hτ0 hτ1
          (ae_of_all _ fun u => lfppIntegrand_nonneg ξ φ γ u)
          (hγ.intervalIntegrable_lfppIntegrand hφ ξ)
    _ = lfppLength ξ φ γ := (lfppLength_eq_integral ξ φ γ).symm

/-- **Transport of a stopped segment to the unit geometry.** -/
theorem s10_transport_cubes {ξ : ℝ} {φ : Rd d → ℝ} {δ ℓ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hℓ : 0 < ℓ)
    {y z a v : Rd d} (O : Rd d ≃ₗᵢ[ℝ] Rd d) (hOv : O v = e₁ d)
    (hya : ‖y - a‖ < ℓ * δ / 16) (hdir : ‖ℓ⁻¹ • (z - y) - v‖ < δ / 16)
    (hjoin : PcwJoined (closedBall y ℓ) y z) {L : ℝ}
    (hL : lfppDistOn ξ φ (closedBall y ℓ) y z < L) :
    lfppSetDist ξ (fun w => φ (a + ℓ • O.symm w)) (obox 0 2) (obox 0 (δ / 8))
      (obox (e₁ d) (δ / 8)) < L / ℓ := by
  set x' := O (ℓ⁻¹ • (y - a)) with hx'def
  set y' := O (ℓ⁻¹ • (z - a)) with hy'def
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  have hSx : a + ℓ • O.symm x' = y := by
    rw [hx'def, LinearIsometryEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hℓne, one_smul]
    abel
  have hSy : a + ℓ • O.symm y' = z := by
    rw [hy'def, LinearIsometryEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hℓne, one_smul]
    abel
  have hsim := lfppDistOn_sim_image O.symm a hℓ ξ φ (obox 0 2) x' y'
  rw [hSx, hSy] at hsim
  have hball : closedBall y ℓ ⊆ (fun w => a + ℓ • O.symm w) '' obox 0 2 := by
    intro p hp
    refine ⟨O (ℓ⁻¹ • (p - a)), ?_, ?_⟩
    · intro i
      have hn : ‖O (ℓ⁻¹ • (p - a))‖ < 2 := by
        rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ]
        have h1 : ‖p - a‖ ≤ ‖p - y‖ + ‖y - a‖ := norm_sub_le_norm_sub_add_norm_sub p y a
        have hp' : ‖p - y‖ ≤ ℓ := by rwa [mem_closedBall, dist_eq_norm] at hp
        rw [inv_mul_lt_iff₀ hℓ]
        have h2 : ℓ * δ / 16 ≤ ℓ / 16 := by nlinarith
        linarith
      have := HigherDimLFPP.DGZ.abs_apply_le_norm (O (ℓ⁻¹ • (p - a))) i
      simp only [PiLp.zero_apply, sub_zero]
      linarith
    · simp only
      rw [LinearIsometryEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hℓne, one_smul]
      abel
  have hmono : lfppDistOn ξ φ ((fun w => a + ℓ • O.symm w) '' obox 0 2) y z ≤
      lfppDistOn ξ φ (closedBall y ℓ) y z := lfppDistOn_mono hball hjoin
  have hlt : lfppDistOn ξ (fun w => φ (a + ℓ • O.symm w)) (obox 0 2) x' y' < L / ℓ := by
    rw [lt_div_iff₀ hℓ, mul_comm]
    linarith
  have hx' : x' ∈ obox (0 : Rd d) (δ / 8) := by
    intro i
    have hn : ‖x'‖ < δ / 16 := by
      rw [hx'def, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hℓ, inv_mul_lt_iff₀ hℓ]
      linarith
    have := HigherDimLFPP.DGZ.abs_apply_le_norm x' i
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  have hy' : y' ∈ obox (e₁ d) (δ / 8) := by
    intro i
    have hdiff : y' - e₁ d = O (ℓ⁻¹ • (z - y) - v + ℓ⁻¹ • (y - a)) := by
      rw [hy'def, ← hOv, ← LinearIsometryEquiv.map_sub]
      congr 1
      rw [smul_sub, smul_sub, smul_sub]
      abel
    have hn : ‖y' - e₁ d‖ < δ / 8 := by
      rw [hdiff, LinearIsometryEquiv.norm_map]
      have h1 := norm_add_le (ℓ⁻¹ • (z - y) - v) (ℓ⁻¹ • (y - a))
      have h2 : ‖ℓ⁻¹ • (y - a)‖ < δ / 16 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ, inv_mul_lt_iff₀ hℓ]
        linarith
      linarith
    have := HigherDimLFPP.DGZ.abs_apply_le_norm (y' - e₁ d) i
    rw [PiLp.sub_apply] at this
    linarith
  calc lfppSetDist ξ (fun w => φ (a + ℓ • O.symm w)) (obox 0 2) (obox 0 (δ / 8))
        (obox (e₁ d) (δ / 8))
      ≤ lfppDistOn ξ (fun w => φ (a + ℓ • O.symm w)) (obox 0 2) x' y' :=
        csInf_le (bddBelow_lfppSetDist _ _ _ _ _) ⟨(x', y'), ⟨hx', hy'⟩, rfl⟩
    _ < L / ℓ := hlt

/-- A rotation (a reflection) taking a unit vector to `e₁`. -/
theorem s10_exists_rotation (hd : 0 < d) (v : Rd d) (hv : ‖v‖ = 1) :
    ∃ O : Rd d ≃ₗᵢ[ℝ] Rd d, O v = e₁ d :=
  ⟨Submodule.reflection (ℝ ∙ (v - e₁ d))ᗮ,
    Submodule.reflection_sub (by rw [hv, HigherDimLFPP.Lower.norm_e₁ hd])⟩

/-- **The patch cover of a cheap shell crossing.** If the crossing of the shell
`B_{2R} \ B_R` (radii `R ≥ ℓ`) costs at most `c`, then after stopping at the first
Euclidean displacement `ℓ` and transporting by the similarity of the start/direction
patch pair, the pulled-back field connects the two cubes `B_{δ/8}(0)`,
`B_{δ/8}(e₁)` inside `B₂` at cost `< 2c/ℓ`, for one of the finitely many patch
pairs `(a,v)`. -/
theorem s10_shell_cover (hd : 0 < d) {ξ : ℝ} {f : Rd d → ℝ} (hf : Continuous f)
    {R ℓ δ c : ℝ} (hℓ : 0 < ℓ) (hRℓ : ℓ ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c)
    (A : Finset (Rd d)) (hA : lsph (0 : Rd d) R ⊆ ⋃ a ∈ A, ball a (ℓ * δ / 16))
    (Vs : Finset (Rd d)) (hV : sphere (0 : Rd d) 1 ⊆ ⋃ v ∈ Vs, ball v (δ / 16))
    (O : Rd d → (Rd d ≃ₗᵢ[ℝ] Rd d)) (hO : ∀ v ∈ Vs, O v v = e₁ d)
    (hcross : acrossDist ξ f 0 (2 * R) R ≤ c) :
    ∃ a ∈ A, ∃ v ∈ Vs, lfppSetDist ξ (fun w => f (a + ℓ • (O v).symm w)) (obox 0 2)
      (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8)) < 2 * c / ℓ := by
  have hR : 0 < R := hℓ.trans_le hRℓ
  -- a pair of boundary points at distance `< 2c` (inner point `y`, outer point `x`)
  have hne : ((fun p : Rd d × Rd d => lfppDistOn ξ f univ p.1 p.2) ''
      (lsph 0 R ×ˢ lsph 0 (2 * R))).Nonempty :=
    ((lsph_nonempty hd 0 hR.le).prod (lsph_nonempty hd 0 (by linarith))).image _
  obtain ⟨_, ⟨⟨y, x⟩, ⟨hy, hx⟩, rfl⟩, hxy⟩ := exists_lt_of_csInf_lt hne
    (show lfppSetDist ξ f univ (lsph 0 R) (lsph 0 (2 * R)) < 2 * c by
      have : acrossDist ξ f 0 (2 * R) R = lfppSetDist ξ f univ (lsph 0 R) (lsph 0 (2 * R)) := by
        unfold acrossDist; rfl
      linarith)
  -- a path of length `< 2c`
  obtain ⟨γ0, hγ0, hγ0V⟩ := pcwJoined_univ (d := d) y x
  have hne' : Nonempty {γ : ℝ → Rd d // IsPcwC1Path γ y x ∧ MapsTo γ (Icc 0 1) univ} :=
    ⟨⟨γ0, hγ0, hγ0V⟩⟩
  have hxy' : (⨅ γ : {γ : ℝ → Rd d // IsPcwC1Path γ y x ∧ MapsTo γ (Icc 0 1) univ},
      lfppLength ξ f γ.1) < 2 * c := hxy
  obtain ⟨γs, hγlen⟩ := exists_lt_of_ciInf_lt hxy'
  have hγ : IsPcwC1Path γs.1 y x := γs.2.1
  set γ := γs.1 with hγdef
  -- distance between the two boundary points
  have hfar : ℓ ≤ ‖x - y‖ := by
    have hxo : x ∉ obox (0 : Rd d) (2 * R) := hx.2
    simp only [obox, mem_ofPred_eq, not_forall, not_lt, PiLp.zero_apply, sub_zero] at hxo
    obtain ⟨i, hi⟩ := hxo
    have hyi : |y i| ≤ R := by have := hy.1 i; simpa using this
    have h1 := HigherDimLFPP.DGZ.abs_apply_le_norm (x - y) i
    rw [PiLp.sub_apply] at h1
    have h2 : |x i| - |y i| ≤ |x i - y i| := abs_sub_abs_le_abs_sub _ _
    linarith
  -- stop the path at the first displacement `ℓ` from `y`
  obtain ⟨τ, -, hτnorm, hjoin, hτlen⟩ := s10_first_displacement (ξ := ξ) hf hγ hℓ hfar
  have hlen : lfppDistOn ξ f (closedBall y ℓ) y (γ τ) < 2 * c :=
    lt_of_le_of_lt hτlen hγlen
  -- the start patch
  obtain ⟨a, haA, hya⟩ : ∃ a ∈ A, y ∈ ball a (ℓ * δ / 16) := by
    simpa only [mem_iUnion, exists_prop] using hA hy
  rw [mem_ball, dist_eq_norm] at hya
  -- the direction patch
  set u := ℓ⁻¹ • (γ τ - y) with hu
  have hun : u ∈ sphere (0 : Rd d) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ, hτnorm,
      inv_mul_cancel₀ hℓ.ne']
  obtain ⟨v, hvV, huv⟩ : ∃ v ∈ Vs, u ∈ ball v (δ / 16) := by
    simpa only [mem_iUnion, exists_prop] using hV hun
  rw [mem_ball, dist_eq_norm] at huv
  exact ⟨a, haA, v, hvV, s10_transport_cubes hδ hδ1 hℓ (O v) (hO v hvV) hya huv hjoin hlen⟩

end PositiveQMetric

#print axioms PositiveQMetric.s10_first_displacement
#print axioms PositiveQMetric.s10_transport_cubes
#print axioms PositiveQMetric.s10_exists_rotation
#print axioms PositiveQMetric.s10_shell_cover
