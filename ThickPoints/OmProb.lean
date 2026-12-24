import ThickPoints.OmGeom
import ThickPoints.GbMain

/-! # G10, part 4: a long chain of high points with probability at least `1/4` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open ThickPoints.RT2
open scoped ENNReal

namespace ThickPoints.Om

variable {d n : ℕ} {J : Type} [Fintype J]
variable {C κ A : ℝ} {N₁ M : ℕ} {c : Fin n → J → Space d} {χ : Fin n → J → Space d → ℝ} {D : Fin n → (Fin n → J → ℝ) → Space d → ℝ}
  {pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d}

/-- **The chain with probability `1/4`**, for one `n`. -/
theorem Surf.chain (hS : Surf C κ A N₁ M c χ D pos) (hd : 2 ≤ d) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hA : 0 < A) (hM : 1 ≤ M) {m : ℕ} (hm : 1 ≤ m) {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hball : ∀ c : ℝ, (gaussianReal 0 1).real {z | |rounded A m z - c| ≤ δ} ≤ p) {m₁ : ℕ} (hm₁ : 1 ≤ m₁)
    (hnet : 4 * N₁ * A * C * 2 ^ ((M + 1) * n) * (4 / m₁) ≤ 1) (hsmall : (m₁ + 1 : ℝ) ^ 2 * (2 * √p) ^ n ≤ 1 / 4)
    {K : Space d → ℝ} (hK : AvgOK K) {L τ : ℝ} (hL : 2 ≤ L) (hτ : 0 < τ) {N : ℕ}
    (hcov : ∀ η : Fin n → J → ℝ, (∀ k j, |η k j| ≤ A) → ∀ (X : Finset (Space d)) (a : Space d → ℝ),
      ∑ k : Fin n, ∑ j, (∑ x ∈ X, a x * (τ * avgOp K ((2 : ℝ)⁻¹ ^ (M * k.1) / L) (fun y => χ k j y * D k η y) x)) ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ X, a x * a y * bandCov K 0 N x y)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ X : Finset (Space d), (Matrix.of fun x y : X => bandCov K 0 N x y).PosSemidef ∧
      ENNReal.ofReal (1 / 4) ≤ multivariateGaussian 0 (Matrix.of fun x y : X => bandCov K 0 N x y)
        {h | ∃ (r : ℕ) (γ : ℕ → X), (∀ i, |(γ 0 : Space d) i| ≤ 5 / 2) ∧ (∃ i, 7 / 2 ≤ |(γ r : Space d) i - (γ 0 : Space d) i|) ∧ (∀ i < r, ‖(γ (i + 1) : Space d) - γ i‖ ≤ ρ) ∧
          ∀ i ≤ r, τ * (κ / A * (δ ^ 2 * n / 2) - 1 - n * (N₁ * (A * (2 * C / L) + A / m * C))) ≤ h (γ i)} := by
  classical
  -- the finite set of the reveals
  have hfin : (range (rounded A m)).Finite := (Finset.finite_toSet _).subset (Gc.range_rounded_subset hA m)
  let S : Type := range (rounded A m)
  have : Finite S := hfin
  have : Fintype S := Fintype.ofFinite S
  let q : ℝ → S := fun z => ⟨rounded A m z, mem_range_self z⟩
  have hq : Measurable q := (Gc.measurable_rounded A m).subtype_mk
  have hqcut : ∀ z, q (cut A z) = q z := fun z => Subtype.ext (Gc.rounded_cut A m z)
  let e : (Fin n → J → S) → Fin n → J → ℝ := fun s k j => (s k j : ℝ)
  have he : ∀ s k j, |e s k j| ≤ A := by
    intro s k j
    obtain ⟨z, hz⟩ := (s k j).2
    simp only [e, ← hz]
    exact Gc.abs_rounded_le hA hm z
  -- the fine grid
  obtain ⟨m', hm', hstep⟩ : ∃ m' : ℕ, 1 ≤ m' ∧ 2 ^ (n + 1) * (4 / (m' : ℝ)) ≤ ρ := by
    obtain ⟨k, hk⟩ := exists_nat_ge (2 ^ (n + 1) * 4 / ρ)
    refine ⟨k + 1, by omega, ?_⟩
    have h1 : 2 ^ (n + 1) * 4 / ρ ≤ (k + 1 : ℕ) := by push_cast; linarith
    rw [div_le_iff₀ hρ] at h1
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  let X : Finset (Space d) := Finset.univ.image fun sv : (Fin n → J → S) × (Fin (m' + 1) × Fin (m' + 1)) => pos n (e sv.1) (gp m' sv.2)
  let pt : (Fin n → J → S) → Fin (m' + 1) × Fin (m' + 1) → X := fun s v => ⟨pos n (e s) (gp m' v), Finset.mem_image.2 ⟨(s, v), Finset.mem_univ _, rfl⟩⟩
  have hη0 : ∀ k j, |(0 : Fin n → J → ℝ) k j| ≤ A := fun k j => by simpa using hA.le
  have hPSD : (Matrix.of fun x y : X => bandCov K 0 N x y).PosSemidef :=
    posSemidef_cov X fun a => (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hcov 0 hη0 X a)
  refine ⟨X, hPSD, ?_⟩
  -- the directions
  let F : Fin n → J → (Fin n → J → S) → X → ℝ := fun k j s x => τ * avgOp K ((2 : ℝ)⁻¹ ^ (M * k.1) / L) (fun y => χ k j y * D k (e s) y) x
  have hG2 : StG2 := Gb.main_G2
  obtain ⟨Ω, _, P, Z, H, ι, hP, hZ, hH, hι, hZlaw, hHlaw, hcut, hsum⟩ := hG2 n J X S A q (Matrix.of fun x y : X => bandCov K 0 N x y) F hA.le hq
    (by ext x y; exact bandCov_symm _ _ _ _)
    (by
      intro k j s s' hss
      have h1 := (hS.adapted (e s) (he s) (e s') (he s') k fun i hi => by funext l; simp only [e, hss i hi]).1
      funext x; simp only [F, h1])
    (by
      intro s a
      have h1 := hcov (e s) (he s) X fun x => if hx : x ∈ X then a ⟨x, hx⟩ else 0
      rw [sum_ext_zero X fun x y b b' => b * b' * bandCov K 0 N x y] at h1
      refine le_trans (le_of_eq ?_) h1
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [sum_ext_zero' X])
  -- the history and the compensator
  let s : Ω → Fin n → J → S := fun ω k j => q (cut A (Z ω k j))
  have hs : Measurable s := measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun j =>
    hq.comp ((Gc.measurable_cut A).comp ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hZ)))
  let G : (Fin n → J → S) → (Fin n → J → ℝ) → Fin (m' + 1) × Fin (m' + 1) → ℝ := fun σ z v => ∑ k, ∑ j, cut A (z k j) * F k j σ (pt σ v)
  have hsι : ∀ ω, s (ι ω) = s ω := fun ω => by funext k j; simp only [s, hcut]
  have hGι : ∀ ω v, G (s (ι ω)) (Z (ι ω)) v = G (s ω) (Z ω) v := fun ω v => by simp only [G, hsι, hcut]
  have hes : ∀ ω, e (s ω) = reveal A m (Z ω) := fun ω => by
    funext k j; exact Gc.rounded_cut A m (Z ω k j)
  -- the two colours
  let T : Ω → Fin (m' + 1) × Fin (m' + 1) → Prop := fun ω v => H ω (pt (s ω) v) ≤ G (s ω) (Z ω) v
  let T' : Ω → Fin (m' + 1) × Fin (m' + 1) → Prop := fun ω v => G (s ω) (Z ω) v ≤ H ω (pt (s ω) v)
  have hT : Measurable T := by
    refine measurable_pi_iff.2 fun v => ?_
    refine measurable_to_prop ?_
    have h3 := measurable_colour hs hH hZ (fun σ => pt σ v) (G := fun σ z => G σ z v) fun σ =>
      Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ => ((Gc.measurable_cut A).comp ((measurable_pi_apply j).comp (measurable_pi_apply k))).mul_const _
    convert h3 using 1
    ext ω; simp [T]
  have hhalf := half_le_cross hι hT (T' := T') (fun ω v => le_total _ _) (fun ω v h => by
    have h1 := hsum ω (pt (s ω) v)
    have h2 : H (ι ω) (pt (s ω) v) ≤ G (s ω) (Z ω) v := by
      have h0 : H (ι ω) (pt (s (ι ω)) v) ≤ G (s (ι ω)) (Z (ι ω)) v := h
      rwa [hGι, hsι] at h0
    have h3 : H (ι ω) (pt (s ω) v) + H ω (pt (s ω) v) = 2 * G (s ω) (Z ω) v := h1
    change G (s ω) (Z ω) v ≤ _
    linarith)
  -- the exceptional event
  let bad : Set (Fin n → J → ℝ) := {z | ∃ u ∈ Sq, drift χ D pos (reveal A m z) u < κ / A * (δ ^ 2 * n / 2) - 1}
  have hbad : P.real (Z ⁻¹' bad) ≤ 1 / 4 := by
    have h1 : P.real (Z ⁻¹' bad) ≤ (P.map Z).real bad := by
      have : IsFiniteMeasure (P.map Z) := inferInstance
      exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hZ.aemeasurable _)
    rw [hZlaw] at h1
    exact h1.trans ((hS.net_gain hC hκ hA hM hm hδ hp hp1 hball hm₁ hnet).trans hsmall)
  set lev : ℝ := τ * (κ / A * (δ ^ 2 * n / 2) - 1 - n * (N₁ * (A * (2 * C / L) + A / m * C))) with hlev
  set good : Set (EuclideanSpace ℝ X) := {h | ∃ (r : ℕ) (γ : ℕ → X), (∀ i, |(γ 0 : Space d) i| ≤ 5 / 2) ∧ (∃ i, 7 / 2 ≤ |(γ r : Space d) i - (γ 0 : Space d) i|) ∧
    (∀ i < r, ‖(γ (i + 1) : Space d) - γ i‖ ≤ ρ) ∧ ∀ i ≤ r, lev ≤ h (γ i)} with hgood
  -- the compensator is large, and a crossing gives a chain
  have hsub : {ω | Cross m' (T' ω)} ⊆ (fun ω => (WithLp.toLp 2 (H ω) : EuclideanSpace ℝ X)) ⁻¹' good ∪ Z ⁻¹' bad := by
    intro ω hω
    by_cases hb : Z ω ∈ bad
    · exact Or.inr hb
    refine Or.inl ?_
    obtain ⟨r, γ, h0, h1, h2, h3⟩ := hS.geom hd (he (s ω)) hm' hstep hω
    refine ⟨r, fun i => pt (s ω) (γ i), h0, h1, h2, fun i hi => le_trans ?_ (h3 i hi)⟩
    have h4 := hS.comp_low hC hA hm hK hL hτ (Z ω) (gp m' (γ i)) (not_lt.1 fun h => hb ⟨_, gp_mem hm' _, h⟩)
    rw [← hes] at h4
    exact h4
  have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have h2 : 1 / 4 ≤ P.real ((fun ω => (WithLp.toLp 2 (H ω) : EuclideanSpace ℝ X)) ⁻¹' good) := by linarith
  have hHm : Measurable fun ω => (WithLp.toLp 2 (H ω) : EuclideanSpace ℝ X) := (WithLp.measurable_toLp 2 _).comp hH
  rw [← hHlaw]
  refine le_trans ?_ (Measure.le_map_apply hHm.aemeasurable _)
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 h2

end ThickPoints.Om
