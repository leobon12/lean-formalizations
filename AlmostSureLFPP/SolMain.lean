import AlmostSureLFPP.SolUnit

/-!
# Step B4a (solid sets): assembly

`main : Skel.StMANY d → Skel.StB4a d`; `core` is the same with a side condition on `(ψ, q)`. Levels `[k₁,2k₁]` and `[k₂,2k₂]`, `k₂ = 2k₁+3`; off three events of probability `p/3` (no good level in the first group, in the second group, a ball distance `> X`) the construction of `SolStep` works for `D` and for `T`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Sol
variable {d : ℕ}

theorem finite_mesh (m : ℕ) (R : ℝ) : (mesh d m ∩ cbox 0 (max R 0)).Finite := by
  rw [mesh_eq]
  obtain ⟨G, hG, -⟩ := Mnh.exists_finset (d := d) (t := (1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) / 100) (by positivity) (le_max_right R 0) 0
  rw [← hG]; exact G.finite_toSet

theorem tendsto_two_rpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

theorem Ch.start {U : Set (Space d)} {δ : ℝ} {x : Space d} : ∀ {n : ℕ} {y : Space d}, Ch U δ x n y → Ch U δ x 0 x
  | 0, _, h => ⟨rfl, h.2⟩
  | _ + 1, _, ⟨_, h, _⟩ => h.start

/-- the shells of the group `k` -/
def shells (d k : ℕ) (R : ℝ) : Set (Space d × ℝ) := (mesh d (2 * k) ∩ cbox 0 R) ×ˢ ((fun j : ℕ => (rad j : ℝ)) '' Iic (2 * k))

/-- `StMANY` with a side condition on `(ψ, q)` -/
def ManyP (d : ℕ) [NeZero d] (Q : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ (k : Option (NoiseKernel d)) (δ cs A : ℝ), 0 < δ → 0 < cs → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ : ℝ, 0 < ψ → ∃ B b : ℝ, 0 ≤ B ∧ 0 ≤ b ∧ ∀ t : Tst, t.Ok → ∃ v₀ C : ℝ, 1 ≤ v₀ ∧ 0 < C ∧
  ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), Q ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ (v R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ R → (∀ j ∈ J, j ≤ m ∧ v₀ * vk ρ₀ ≤ v - j ∧ P (W.badHyp o ψ a D t B (v - j)) ≤ ENNReal.ofReal p₀) → cs * m ≤ J.card →
    P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ (t.loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * m)))

/-- `StB4a` with a side condition on `(ψ, q)` -/
def SolP (d : ℕ) [NeZero d] (Q : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Q ψ q → IsLQGMetric ψ q D → ∀ (Λ η p : ℝ) (m₀ : ℕ) (U K₀ : Set (Space d)), 1 ≤ Λ → 0 < η → 0 < p → IsOpen U → IsConnected U → IsCompact K₀ → K₀ ⊆ U →
  ∃ (n : ℕ) (H v₁ : ℝ), m₀ ≤ n ∧ 0 < H ∧ 1 ≤ v₁ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    P {ω | ¬ ∀ x ∈ K₀, ∀ y ∈ K₀, intSetDist (W.M D ω) U (cbox x η) (cbox y η) ≤ ENNReal.ofReal H ∧ intSetDist (W.T o ψ a v ω) U (cbox x η) (cbox y η) ≤ ENNReal.ofReal (H * ∑ j ∈ Finset.Icc m₀ n, sT a v j)} ≤ ENNReal.ofReal p

/-- **Solid sets** from MANY, for every side condition. -/
theorem core (d : ℕ) [NeZero d] {Q : ℝ → ℝ → Prop} (hMany : ManyP d Q) : SolP d Q := by
  intro hd k
  obtain ⟨p₀, h0, HM⟩ := hMany hd k (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num)
  refine ⟨p₀, h0, fun ψ q D hQ hD Λ η p m₀ U K₀ hΛ hη hp hU hUc hK hKU => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hψ : 0 < ψ := by
    cases hD with
    | plane h _ => exact h
    | higher h _ _ => exact h
  obtain ⟨B, b, hB, hb, HM⟩ := HM ψ hψ
  obtain ⟨v₀, C, hv₀, hC, HM⟩ := HM (.pkg Λ) hΛ
  set Λ' := Λ * Real.exp b with hΛ'
  have hΛ1 : 1 ≤ Λ' := one_le_mul_of_one_le_of_one_le hΛ (Real.one_le_exp hb)
  obtain ⟨δ, M, hδ, hδ1, hch⟩ := exists_chain hU hUc hK hKU
  set R := δ⁻¹ + 1 with hR
  have hR1 : 1 ≤ R := by have := inv_pos.2 hδ; linarith
  -- the first level
  have hev : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (-(k : ℝ)) < min η δ / 6 ∧ C * R ^ d * (2 : ℝ) ^ (-(1 * ((2 * k : ℕ) : ℝ))) < p / 3 ∧ m₀ ≤ k := by
    refine (tendsto_two_rpow.eventually (Iio_mem_nhds (by have := lt_min hη hδ; linarith))).and (Eventually.and ?_ (eventually_ge_atTop m₀))
    have h1 : Tendsto (fun k : ℕ => C * R ^ d * (2 : ℝ) ^ (-((2 * k : ℕ) : ℝ))) atTop (𝓝 (C * R ^ d * 0)) :=
      (tendsto_two_rpow.comp (tendsto_id.const_mul_atTop' two_pos)).const_mul _
    rw [mul_zero] at h1
    simp only [one_mul]
    exact h1.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hev
  obtain ⟨hr1, hp1, hm1⟩ := hk₁ k₁ le_rfl
  set k₂ := 2 * k₁ + 3 with hk₂
  obtain ⟨-, hp2, hm2⟩ := hk₁ k₂ (by omega)
  have hr1 : (rad k₁ : ℝ) < min η δ / 6 := hr1
  set n := 2 * k₂ with hn
  have hfin : ∀ k, (shells d k R).Finite := fun k => by
    have h := finite_mesh (d := d) (2 * k) R
    rw [max_eq_left (by linarith)] at h
    exact h.prod ((finite_Iic _).image _)
  obtain ⟨X, hX, HX⟩ := exists_bound hd hD (shells d k₁ R ∪ shells d k₂ R) ((hfin _).union (hfin _))
    (by rintro ⟨z, _⟩ (⟨-, j, -, rfl⟩ | ⟨-, j, -, rfl⟩) <;> exact (rad j).2) (show 0 < p / 3 by linarith)
  set N := ⌈2 / (rad n : ℝ)⌉₊ with hN
  have hN2 : 2 ≤ N * (rad n : ℝ) := (div_le_iff₀ (rad n).2).1 (Nat.le_ceil _)
  have hf := one_le_fac hΛ1
  have hu := one_le_ubd ψ q n
  set G := fac Λ' ^ (N * (M + 1)) * (2 * Λ') with hG
  have hG0 : 0 < G := by positivity
  refine ⟨n, G * (Λ' * X * ubd ψ q n), v₀ + n, by omega, by positivity, by linarith [n.cast_nonneg (α := ℝ)], ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF hv
  have h4 := four_le_vk ρ₀
  have hlev : ∀ k, 2 * k ≤ n → ∀ j ∈ grp k, j ≤ 2 * k ∧ v₀ * vk ρ₀ ≤ v - j ∧ P (W.badHyp o ψ a D (.pkg Λ) B (v - j)) ≤ ENNReal.ofReal p₀ := fun k hk j hj => by
    have hj2 := (Finset.mem_Icc.1 hj).2
    have h5 : (j : ℝ) ≤ n := by exact_mod_cast hj2.trans hk
    have h6 : (n : ℝ) ≤ n * vk ρ₀ := le_mul_of_one_le_right n.cast_nonneg (by linarith)
    have h7 : v₀ * vk ρ₀ ≤ v - j := by rw [add_mul] at hv; linarith
    have h8 : vk ρ₀ ≤ v₀ * vk ρ₀ := le_mul_of_one_le_left (by linarith) hv₀
    exact ⟨hj2, h7, hF.pkg _ ⟨h8.trans h7, by linarith [j.cast_nonneg (α := ℝ)]⟩⟩
  have hgood : ∀ k, 2 * k ≤ n → C * R ^ d * (2 : ℝ) ^ (-(1 * ((2 * k : ℕ) : ℝ))) < p / 3 →
      P {ω | ∃ z ∈ mesh d (2 * k) ∩ cbox 0 R, 1 / 2 * ((grp k).card : ℝ) < ({j | j ∈ grp k ∧ ¬ (Tst.pkg Λ').At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (p / 3) := fun k hk hpk =>
    (HM q D hQ hD P W hW o ρ₀ hF.adm a hF.nrm v R (2 * k) (grp k) hR1 (hlev k hk) (by rw [card_grp]; push_cast; linarith)).trans (ENNReal.ofReal_le_ofReal hpk.le)
  have hreg : ∀ᵐ ω ∂P, (D (W.h ω)).toExtMetric.IsLength ∧ EucCont (D (W.h ω)).toExtMetric := by
    filter_upwards [ST.ae_isLength hD P W.h W.isNormalizedLGF, Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF] with ω h1 h2
    exact ⟨h1, fun _ _ _ hP _ => h2.comp_continuousOn hP.2⟩
  have hsub : {ω | ¬ ∀ x ∈ K₀, ∀ y ∈ K₀, intSetDist (W.M D ω) U (cbox x η) (cbox y η) ≤ ENNReal.ofReal (G * (Λ' * X * ubd ψ q n)) ∧
        intSetDist (W.T o ψ a v ω) U (cbox x η) (cbox y η) ≤ ENNReal.ofReal (G * (Λ' * X * ubd ψ q n) * ∑ j ∈ Finset.Icc m₀ n, sT a v j)} ⊆
      {ω | ¬ ((D (W.h ω)).toExtMetric.IsLength ∧ EucCont (D (W.h ω)).toExtMetric)} ∪
      ({ω | ∃ z ∈ mesh d (2 * k₁) ∩ cbox 0 R, 1 / 2 * ((grp k₁).card : ℝ) < ({j | j ∈ grp k₁ ∧ ¬ (Tst.pkg Λ').At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ∪
      ({ω | ∃ z ∈ mesh d (2 * k₂) ∩ cbox 0 R, 1 / 2 * ((grp k₂).card : ℝ) < ({j | j ∈ grp k₂ ∧ ¬ (Tst.pkg Λ').At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ∪
      {ω | ∃ s ∈ shells d k₁ R ∪ shells d k₂ R, ENNReal.ofReal X < bd D s.1 s.2 (W.h ω)})) := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨g1, g2, g3, g4⟩ := hcon
    refine hω ?_
    obtain ⟨hl, hc⟩ := not_not.1 g1
    have hbd : ∀ s ∈ shells d k₁ R ∪ shells d k₂ R, bd D s.1 s.2 (W.h ω) ≤ ENNReal.ofReal X := fun s hs => not_lt.1 fun h => g4 ⟨s, hs, h⟩
    have hcT : EucCont (W.T o ψ a v ω) := fun _ _ _ hP _ => (pathMet_isLocallyRegular ψ _).continuous_val.comp_continuousOn hP.2
    have hS1 : 0 < Λ' * X := by positivity
    have hsum : 0 < ∑ j ∈ Finset.Icc m₀ n, sT a v j := Finset.sum_pos (fun j _ => sT_pos hF.nrm v j) ⟨n, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩⟩
    have hS2 : 0 < Λ' * X * ubd ψ q n * ∑ j ∈ Finset.Icc m₀ n, sT a v j := by positivity
    obtain ⟨MD, MT⟩ := many_of_good (T := W.T o ψ a v ω) (R' := δ⁻¹) hd1 hl hc hF.nrm hΛ1 hX le_rfl hm1 (by omega : 2 * k₁ ≤ n) g2 fun z hz j hj => hbd (z, rad j) (Or.inl ⟨hz, j, hj, rfl⟩)
    obtain ⟨MD', MT'⟩ := many_of_good (T := W.T o ψ a v ω) (R' := δ⁻¹) hd1 hl hc hF.nrm hΛ1 hX le_rfl hm2 le_rfl g3 fun z hz j hj => hbd (z, rad j) (Or.inr ⟨hz, j, hj, rfl⟩)
    have hpos : ∀ j, (0 : ℝ) < rad j := fun j => (rad j).2
    have hr2 : 6 * (rad k₂ : ℝ) ≤ rad (2 * k₁) := by
      have h : (rad k₂ : ℝ) = rad (2 * k₁) * (1 / 8) := by
        rw [rad_eq, rad_eq, hk₂, pow_add]; norm_num
      rw [h]; linarith [hpos (2 * k₁)]
    have hmη := min_le_left η δ
    have hmδ := min_le_right η δ
    intro x hx y hy
    obtain ⟨m, hm, hxy⟩ := hch x hx y hy
    constructor
    · refine (solid_join hd1 hc MD MD' hΛ1 (hpos _) (hpos _) hS1 hr2 (by linarith) (by linarith [hpos k₁]) (rad_anti (by omega)) hδ1 hN2 hm hxy hxy.start).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hS1.le hu) hG0.le
    · refine (solid_join hd1 hcT MT MT' hΛ1 (hpos _) (hpos _) hS2 hr2 (by linarith) (by linarith [hpos k₁]) (rad_anti (by omega)) hδ1 hN2 hm hxy hxy.start).trans (le_of_eq ?_)
      rw [hG]; congr 1; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.1 hreg, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add (hgood k₁ (by omega) hp1) ((measure_union_le _ _).trans (add_le_add (hgood k₂ le_rfl hp2) (HX P W.h W.isNormalizedLGF)))).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1; ring

/-- **B4a (solid sets)** from MANY. -/
theorem main (d : ℕ) [NeZero d] (hMany : Skel.StMANY d) : Skel.StB4a d := fun hd k =>
  have h : ManyP d fun _ _ => True := fun hd k δ cs A h1 h2 =>
    let ⟨p, hp, h⟩ := hMany hd k δ cs A h1 h2
    ⟨p, hp, fun ψ hψ => let ⟨B, b, hB, hb, h⟩ := h ψ hψ; ⟨B, b, hB, hb, fun t ht => let ⟨v, C, hv, hC, h⟩ := h t ht; ⟨v, C, hv, hC, fun q D _ hD => h q D hD⟩⟩⟩
  let ⟨p, hp, h⟩ := core d h hd k
  ⟨p, hp, fun ψ q D hD => h ψ q D trivial hD⟩

end AlmostSureLFPP.Sol
