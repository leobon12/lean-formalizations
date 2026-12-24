import AlmostSureLFPP.SkelJ2
import AlmostSureLFPP.MnhMesh

/-!
# Exact statements of the steps B0, B1; many good levels for both models (proved from J6, J7, B1)

**Remarks.**
* B0: for all real `r > 0`; in the noise model for cutoffs `ε ≤ 1`, `rε ≤ 1`. The zoomed objects are a new world on the same probability space, so the zoom of the noise does not have to be named. That the package has the same probability for the zoomed world is `StB0L`: the laws of `(h, W.cut o ε)` agree for two worlds with the same kernel.
* B1 is stated in the form in which J6 and J7 use it: if a test holds at the scale one and depth `v-j` with high probability, there is a LOCAL event `E` of at least this probability on which the test holds at `(z, 2^{-j})` at depth `v`. In the noise model the test holds on `E` as soon as the coarse field is in `Wgt d B`; the constants are then worse by `e^b`.
  Locality needs `v - j ≥ v₀ · vk ρ₀` : the package is asked only at these depths.
* `StMANY` is the form which B3 to B8 use. `δ`, `cs`, `A` are as in J6. The number of levels may be constant (B3, B4) or proportional to `v` (B5 to B8).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### B0 -/

/-- **B0 (exact self-similarity)**: for `z ∈ ℝ^d`, `r > 0` there are a world `W'` on the same probability space with the same kernel and a random number `c` such that almost surely `W.cut o (rε) (z + r x) = W'.cut o ε x + c` for all `x`, for each `ε > 0` (noise model: `ε ≤ 1`, `rε ≤ 1`), and `D(W.h)(z + r x, z + r y) = r^{ψq} e^{ψc} D(W'.h)(x,y)` for all `x, y`.
(`c` is the mean of `h` over the sphere of radius `r` about `z`.) -/
def StB0 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (z : Space d) (r : Scale),
  ∃ (W' : World (d := d) P) (c : Ω → ℝ), W'.ker = W.ker ∧ Measurable c ∧
    (∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ ε : Scale, (W.ker = none ∨ ε.1 ≤ 1 ∧ r.1 * ε.1 ≤ 1) → ∀ᵐ ω ∂P, ∀ x, W.cut o ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ ω (z + (r.1 : ℝ) • x) = W'.cut o ε ω x + c ω) ∧
    ∀ᵐ ω ∂P, ∀ x y, D (W.h ω) (z + (r.1 : ℝ) • x, z + (r.1 : ℝ) • y) = ENNReal.ofReal (r.1 ^ (ψ * q) * Real.exp (ψ * c ω)) * D (W'.h ω) (x, y)

/-- **B0, law**: two worlds with the same kernel, on any two probability spaces, give the same law to `(h, W.cut o ε)`. (Noise model: `ε ≤ 1`.) -/
def StB0L (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (W : World (d := d) P) (W' : World (d := d) P'), W.ker = W'.ker →
  ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ ε : Scale, (W.ker = none ∨ ε.1 ≤ 1) → AEMeasurable (fun ω => (W.h ω, W.cut o ε ω)) P ∧ P.map (fun ω => (W.h ω, W.cut o ε ω)) = P'.map fun ω => (W'.h ω, W'.cut o ε ω)

/-! ### B1 -/

/-- the set on which the hypothesis of a test fails at the scale one and depth `v` -/
def World.badHyp [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (D : Distribution d → LSCMetric (Space d)) (t : Tst) (B v : ℝ) : Set Ω :=
  {ω | ¬ t.Hyp ψ B v (W.M D ω) (W.φ o ψ a v ω)}

/-- **B1 (local events, field model)**: `E` is determined by `h` modulo constants in `{2^{-j}/8 < |x-z| < 80·2^{-j}}`, the test holds on `E` at `(z,2^{-j})`, and `E` fails with at most the probability with which the test fails at the scale one and depth `v-j`. (The test at a level is an event for `h` modulo constants, because the unit factor `c` is free.) -/
def StB1F (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ : ℝ) (t : Tst), 0 < ψ → t.Ok → ∃ v₀ : ℝ, 1 ≤ v₀ ∧ ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
  (o : Option (Mollifier d)) (ρ₀ : ℝ), (World.field h hh).Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ (v : ℝ) (j : ℕ) (z : Space d), v₀ * vk ρ₀ ≤ v - j →
    ∃ E : Set Ω, Mnh.IsLoc P h (Mnh.lshl z (1 / 8 * rad j) (80 * rad j)) E ∧ P Eᶜ ≤ P ((World.field h hh).badHyp o ψ a D t 0 (v - j)) ∧ ∀ ω ∈ E, t.At ψ q a v ((World.field h hh).M D ω) ((World.field h hh).T o ψ a v ω) z j

/-- **B1 (local events, noise model)**: `∃ l ∀ p, B ∃ B₁, b`: `E` is determined by the noise in `noiseReg (1/8) 80 l z j`; on `E`, if the coarse field of the level is in `Wgt d B`, the test with the constants loosened by `e^b` holds at `(z,2^{-j})`; `E` fails with probability at most that of `badHyp` at depth `v-j` for weights bounded by `B₁`, plus `p`. -/
def StB1N (d : ℕ) [NeZero d] : Prop := ∀ (hd : 3 ≤ d) (K : NoiseKernel d), ∃ l : ℕ, ∀ ψ p B : ℝ, 0 < ψ → 0 < p → 0 ≤ B → ∃ B₁ b : ℝ, 0 ≤ B₁ ∧ 0 ≤ b ∧ ∀ t : Tst, t.Ok → ∃ v₀ : ℝ, 1 ≤ v₀ ∧ ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (o : Option (Mollifier d)) (ρ₀ : ℝ), (World.noise hd K S hS).Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ (v : ℝ) (j : ℕ) (z : Space d), v₀ * vk ρ₀ ≤ v - j →
    ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ P ((World.noise hd K S hS).badHyp o ψ a D t B₁ (v - j)) + ENNReal.ofReal p ∧
      ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → (t.loose b).At ψ q a v ((World.noise hd K S hS).M D ω) ((World.noise hd K S hS).T o ψ a v ω) z j

/-! ### Many good levels, both models -/

/-- **MANY**: `∀ δ, cs, A ∃ p₀ ∀ ψ ∃ B, b ∀ t ∃ v₀, C`: `𝒥 ⊆ {0,…,m}` with `|𝒥| ≥ cs·m`, `v - j ≥ v₀ vk ρ₀` on `𝒥`, and at every depth `v-j`, `j ∈ 𝒥`, the test `t` fails at the scale one (for weights bounded by `B`) with probability `≤ p₀`. Then off probability `C R^d 2^{-Am}`, at every point `z` of the mesh `(2^{-m}/100)ℤ^d` in `Q_R`,
the loosened test holds at `(z, 2^{-j})` for all but `δ|𝒥|` levels `j ∈ 𝒥`. `B, b` depend on `δ, cs, A, ψ` and the kernel only (field model: `B = b = 0`). -/
def StMANY (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (k : Option (NoiseKernel d)) (δ cs A : ℝ), 0 < δ → 0 < cs → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ : ℝ, 0 < ψ → ∃ B b : ℝ, 0 ≤ B ∧ 0 ≤ b ∧ ∀ t : Tst, t.Ok → ∃ v₀ C : ℝ, 1 ≤ v₀ ∧ 0 < C ∧
  ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ (v R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ R → (∀ j ∈ J, j ≤ m ∧ v₀ * vk ρ₀ ≤ v - j ∧ P (W.badHyp o ψ a D t B (v - j)) ≤ ENNReal.ofReal p₀) → cs * m ≤ J.card →
    P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ (t.loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * m)))

theorem LocalMatch.loose_zero {F G : ExtMetric (Space d)} {cap η ζ : ℝ} (hc : 0 < cap) (hζ : 0 < ζ) (h : LocalMatch F G 1 1 0 1 cap η ζ) : LocalMatch F G 1 1 0 1 (cap / 2) η (2 * ζ) :=
  h.mono one_pos one_pos zero_le_one (by linarith) le_rfl (by linarith)

theorem Tst.On.loose_zero : ∀ {t : Tst} {v : ℝ} {D T : ExtMetric (Space d)}, t.Ok → t.On v D T → (t.loose 0).On v D T
  | .pkg _, _, _, _, _, h => by simpa [Tst.loose] using h
  | .tau _ _, _, _, _, _, h => by simpa [Tst.loose] using h
  | .root _ _, _, _, _, _, h => by simpa [Tst.loose] using h
  | .junc _ _ _, _, _, _, _, h => by simpa [Tst.loose] using h
  | .lm _ _ _, _, _, _, ho, h => ⟨h.1.loose_zero ho.1 ho.2.2, h.2.loose_zero ho.1 ho.2.2⟩
  | .and _ _, _, _, _, ho, h => ⟨Tst.On.loose_zero ho.1 h.1, Tst.On.loose_zero ho.2 h.2⟩

theorem mesh_eq (m : ℕ) : mesh d m = HigherDimLQGMetric.gridPts ((1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) / 100) := by
  ext z
  rw [Mnh.mem_gridPts, mesh, Set.mem_ofPred_eq, one_mul]
  constructor
  · rintro ⟨k, hk⟩ i
    exact ⟨k i, by rw [hk i, mul_comm]⟩
  · intro h
    choose k hk using h
    exact ⟨k, fun i => by rw [hk i, mul_comm]⟩

theorem rad_eq (j : ℕ) : (rad j : ℝ) = 1 * (2⁻¹ : ℝ) ^ j := by
  change (2 : ℝ) ^ (-(j : ℝ)) = _
  rw [one_mul, inv_pow, Real.rpow_neg two_pos.le, Real.rpow_natCast]

/-- **J6, J7, B1 ⇒ MANY.** -/
theorem many_of [NeZero d] (h7 : StJ7 d) (hF : StB1F d) (hN : StB1N d) : StMANY d := by
  classical
  intro hd k δ cs A hδ hcs
  have hcount : ∀ {J : Finset ℕ} {p q : ℕ → Prop}, (∀ j ∈ J, p j → q j) → ({j | j ∈ J ∧ p j}.ncard : ℝ) ≤ ({j | j ∈ J ∧ q j}.ncard : ℝ) := fun {J p q} h =>
    Nat.cast_le.2 (ncard_le_ncard (fun j hj => ⟨hj.1, h j hj.1 hj.2⟩) (J.finite_toSet.subset fun j hj => hj.1))
  cases k with
  | none =>
    obtain ⟨p₀, h0, h1, H⟩ := Mnh.many_scales_nat (d := d) (by omega) (a := 1 / 8) (b := 80) (by norm_num) (by norm_num) hδ hcs A
    refine ⟨1 - p₀, by linarith, fun ψ hψ => ⟨0, 0, le_rfl, le_rfl, fun t ht => ?_⟩⟩
    obtain ⟨v₀, hv₀, HF⟩ := hF hd ψ t hψ ht
    refine ⟨v₀, 201 ^ d * 2 ^ d, hv₀, by positivity, ?_⟩
    intro q D hD Ω _ P _ W hW o ρ₀ ho a ha v R m J hR hJ hc
    match W, hW, ho with
    | .field h hh, _, ho =>
      have key : ∀ (z : Space d) (j : ℕ), ∃ E : Set Ω, j ∈ J → Mnh.IsLoc P h (Mnh.lshl z (1 / 8 * rad j) (80 * rad j)) E ∧ P Eᶜ ≤ ENNReal.ofReal (1 - p₀) ∧
          ∀ ω ∈ E, t.At ψ q a v ((World.field h hh).M D ω) ((World.field h hh).T o ψ a v ω) z j := fun z j => by
        by_cases hj : j ∈ J
        · obtain ⟨E, h1, h2, h3⟩ := HF q D hD P h hh o ρ₀ ho a ha v j z (hJ j hj).2.1
          exact ⟨E, fun _ => ⟨h1, h2.trans (hJ j hj).2.2, h3⟩⟩
        · exact ⟨∅, fun h => absurd h hj⟩
      choose E hE using key
      refine (measure_mono ?_).trans ((H P h hh.1 0 1 R m one_pos (by linarith) (Nat.cast_nonneg m) J hc E fun z _ j hj => ⟨?_, ?_⟩).trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro ω ⟨z, hz, h⟩
        rw [mesh_eq] at hz
        refine ⟨z, by simpa using hz, h.trans_le ?_⟩
        rw [← ncard_coe_finset, Finset.coe_filter]
        exact hcount fun j hj h' hω => h' (by obtain ⟨c, hc⟩ := (hE z j hj).2.2 ω hω; exact ⟨c, hc.loose_zero ht⟩)
      · rw [← rad_eq]; exact (hE z j hj).1
      · have h3 : 1 ≤ P (E z j) + P (E z j)ᶜ := by rw [← measure_univ (μ := P), ← union_compl_self (E z j)]; exact measure_union_le _ _
        have h4 : ENNReal.ofReal p₀ + ENNReal.ofReal (1 - p₀) = 1 := by rw [← ENNReal.ofReal_add h0 (by linarith)]; norm_num
        have h5 := h3.trans (add_le_add_right (hE z j hj).2.1 _)
        rw [← h4] at h5
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h5
      · have h6 : (1 + R) ^ d ≤ (2 : ℝ) ^ d * R ^ d := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) d
        have h7 : (0 : ℝ) ≤ 2 ^ (-(A * (m : ℝ))) := Real.rpow_nonneg two_pos.le _
        have h8 : (201 : ℝ) ^ d * (1 + R) ^ d ≤ 201 ^ d * 2 ^ d * R ^ d := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
        exact mul_le_mul_of_nonneg_right h8 h7
  | some K =>
    obtain ⟨p₀, h0, H⟩ := h7 hd K (1 / 8) 80 δ cs A (by norm_num) (by norm_num) hδ hcs
    refine ⟨p₀ / 2, by linarith, fun ψ hψ => ?_⟩
    by_cases hd3 : 3 ≤ d
    swap
    · refine ⟨0, 0, le_rfl, le_rfl, fun t ht => ⟨1, 1, le_rfl, one_pos, ?_⟩⟩
      intro q D hD Ω _ P _ W hW
      match W, hW with
      | .noise h3 _ _ _, _ => exact absurd h3 hd3
    obtain ⟨l, HN⟩ := hN hd3 K
    obtain ⟨B, C, hB, hC, H⟩ := H l
    obtain ⟨B₁, b, hB₁, hb, HN⟩ := HN ψ (p₀ / 2) B hψ (by linarith) hB.le
    refine ⟨B₁, b, hB₁, hb, fun t ht => ?_⟩
    obtain ⟨v₀, hv₀, HN⟩ := HN t ht
    refine ⟨v₀, C, hv₀, hC, ?_⟩
    intro q D hD Ω _ P _ W hW o ρ₀ ho a ha v R m J hR hJ hc
    match W, hW, ho with
    | .noise _ K' S hS, hW, ho =>
      obtain rfl : K' = K := Option.some.inj hW
      have key : ∀ (z : Space d) (j : ℕ), ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ ENNReal.ofReal p₀ ∧
          (j ∈ J → ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → (t.loose b).At ψ q a v ((World.noise hd3 K' S hS).M D ω) ((World.noise hd3 K' S hS).T o ψ a v ω) z j) := fun z j => by
        by_cases hj : j ∈ J
        · obtain ⟨E, h1, h2, h3⟩ := HN q D hD P S hS o ρ₀ ho a ha v j z (hJ j hj).2.1
          refine ⟨E, h1, h2.trans ((add_le_add_left (hJ j hj).2.2 _).trans ?_), fun _ => h3⟩
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · exact ⟨univ, ⟨univ, MeasurableSet.univ, ae_eq_refl _⟩, by simp, fun h => absurd h hj⟩
      choose E hE using key
      refine (measure_mono ?_).trans (H P S R m J E hR (fun j hj => (hJ j hj).1) hc fun z j _ => ⟨(hE z j).1, (hE z j).2.1⟩)
      rintro ω ⟨z, hz, h⟩
      exact ⟨z, hz, h.trans_le (hcount fun j hj h' hω => h' ((hE z j).2.2 hj ω hω.1 hω.2))⟩

end AlmostSureLFPP.Skel
