import BouRabeeGwynne.Section3PlanarEstimate

/-! The planar qualitative PDE limit from the actual upstream energy estimate. -/

open scoped Classical Topology ENNReal

namespace BouRabeeGwynne

/-- The planar Section 3 convergence argument for actual finite tiling regions.
The energy bound is the Proposition 2.6 input and the mass bound is the dual
volume input. Both are explicit; the theorem derives the uniform PDE error.
The common set `Q` supplies one continuity modulus for all boundary samples. -/
theorem planar_dirichlet_converges_of_energy
    (G : TilingSequence 2) (R : (n : ℕ) → Set (G.tiling n).V)
    [∀ n, Fintype (R n)] (A : (n : ℕ) → Set (R n))
    (hC : Euc 2 → ℝ) (Q : Set (Euc 2)) (huc : UniformContinuousOn hC Q)
    {C K : ℝ} (hC0 : 0 ≤ C) (hK : 0 ≤ K)
    (hmeshlim : Filter.Tendsto (fun n => (G.tiling n).mesh.toReal)
      Filter.atTop (𝓝 0))
    (haccess : ∀ᶠ n in Filter.atTop,
      ((G.tiling n).finiteNetwork (R n)).BoundaryAccessible (A n))
    (hneighbors : ∀ᶠ n in Filter.atTop, ∀ v ∈ A n, ∀ w,
      (G.tiling n).adj v w → w ∈ R n)
    (hcellD : ∀ᶠ n in Filter.atTop, ∀ v ∈ A n,
      ((G.tiling n).cell v).carrier ⊆ interior (G.tiling n).domain)
    (hmesh : ∀ᶠ n in Filter.atTop, (G.tiling n).mesh ≠ ∞)
    (hposQ : ∀ᶠ n in Filter.atTop, ∀ v : R n, (G.tiling n).pos v ∈ Q)
    (hmass : ∀ᶠ n in Filter.atTop, (G.tiling n).incidentMass (R n) (A n) ≤ K)
    (henergy : ∀ᶠ n in Filter.atTop, ∀ h : (G.tiling n).V → ℝ,
      ((G.tiling n).finiteNetwork (R n)).SolvesDirichlet (A n)
        (fun v => hC ((G.tiling n).pos v)) (fun v => h v) →
      (G.tiling n).incidentEnergy (R n) (A n) (h - fun v => hC ((G.tiling n).pos v)) ≤
        (C * (G.tiling n).mesh.toReal) ^ 2 *
          (G.tiling n).incidentMass (R n) (A n)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in Filter.atTop, ∀ h : (G.tiling n).V → ℝ,
      ((G.tiling n).finiteNetwork (R n)).SolvesDirichlet (A n)
        (fun v => hC ((G.tiling n).pos v)) (fun v => h v) →
      ∀ v ∈ A n, |h v - hC ((G.tiling n).pos v)| ≤ η := by
  intro η hη
  have hhalf : 0 < η / 2 := half_pos hη
  obtain ⟨ρ, hρ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) hhalf
  let r := ρ / 16
  have hr : 0 < r := div_pos hρ (by norm_num)
  have hsmallmesh : ∀ᶠ n in Filter.atTop, (G.tiling n).mesh.toReal < ρ / 2 :=
    (tendsto_order.mp hmeshlim).2 _ (half_pos hρ)
  have hratio : Filter.Tendsto
      (fun n => (C * (G.tiling n).mesh.toReal) * K / (η / 2))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using
      ((hmeshlim.const_mul C).mul_const K).div_const (η / 2)
  have hsmallcolumn : ∀ᶠ n in Filter.atTop,
      (C * (G.tiling n).mesh.toReal) * K / (η / 2) < r :=
    (tendsto_order.mp hratio).2 _ hr
  filter_upwards [haccess, hneighbors, hcellD, hmesh, hposQ, hmass, henergy,
    hsmallmesh, hsmallcolumn] with n ha hn hd hm hp hM hE hs hc
  intro h hh v hv
  have hmod : ∀ v w : R n,
      dist ((G.tiling n).pos w) ((G.tiling n).pos v) ≤
        (G.tiling n).mesh.toReal + 8 * r →
      |hC ((G.tiling n).pos w) - hC ((G.tiling n).pos v)| ≤ η / 2 := by
    intro v w hwv
    have hdist : dist ((G.tiling n).pos w) ((G.tiling n).pos v) < ρ := by
      dsimp [r] at hwv
      linarith
    simpa only [Real.dist_eq] using
      (hcontrol _ (hp w) _ (hp v) hdist).le
  have hbound := (G.tiling n).planar_error_le_of_energy_bound (R n) (A n)
    ha hn hd h (fun v => hC ((G.tiling n).pos v)) hh
    (mul_nonneg hC0 ENNReal.toReal_nonneg) hK hhalf hhalf.le
    (hE h hh) hM hc hm hmod v hv
  linarith

end BouRabeeGwynne
