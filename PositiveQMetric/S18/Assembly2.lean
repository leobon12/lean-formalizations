import PositiveQMetric.S18.Assembly

/-!
# The assembly with survivors required only off the common failure

`s18_suppressionPredecessors_assembled_off` is `s18_suppressionPredecessors_assembled`
(Assembly.lean, signature unchanged) with the survivor hypothesis weakened to the
near-maximal event **outside** the common failure: SV-18.15's working-label cover
(`working_cover_probability`) and the span envelopes hold only outside an event
of probability `≤ ζ`, which is one of the budgeted failure kinds `badk`. The
bundle's near-maximal event becomes `near \ (⋃ badk ∪ N0)`; the transfer and the
failure bound are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open Classical in
/-- **SV-18.23's predecessors, assembled, survivors off the common failure.**
As `s18_suppressionPredecessors_assembled`, but the survivor structure `hsurv` is
only required on the near-maximal event **outside** the common failure
`⋃_{i∈Fk} badk i ε R` (which may now contain SV-18.15's working-cover and span
failures); the near-maximal event of the bundle is `near \ (⋃ badk ∪ N0)`. -/
theorem s18_suppressionPredecessors_assembled_off {d : ℕ} (hd : 2 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (hhm : Measurable h)
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ) (hs : ∀ R ω, 0 ≤ s R ω)
    {C AUp pUp ARev pRev b₂ : ℝ} (hC : 0 < C) (hAUp : 0 < AUp)
    -- SV-18.3: menus at accuracy δ, their size, and the collars
    {G₁ G₂ : Type} (W₁ : ℝ → Finset G₁) (W₂ : ℝ → Finset G₂)
    (pt₁ : ℝ → G₁ → Space d) (pt₂ : ℝ → G₂ → Space d) (U₁ U₂ : ℝ → Set (Space d))
    (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space d) R)
    {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀) (hB₀ : 0 ≤ B₀)
    (hW₁ : ∀ δ ∈ Ioo 0 δ₀, ((W₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hW₂ : ∀ δ ∈ Ioo 0 δ₀, ((W₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    -- SV-18.14: accuracy and access cost of the transfer
    (δacc η : ℝ → ℝ) (hη : ∀ ε, 0 ≤ η ε) {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hδacc : ∀ ε ∈ Ioo 0 εMax₀, 0 < δacc ε ∧ δacc ε ≤ C * AUp ∧ 4 * C * η ε ≤ δacc ε / 2)
    -- SV-18.3/.14/.15 common failures with fixed budgets
    {κF : Type} (Fk : Finset κF) (badk : κF → ℝ → ℝ → Set Ω) (ζ : κF → ℝ)
    (hbadk : ∀ i ∈ Fk, ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → P.real (badk i ε R) ≤ ζ i)
    (hζ : ∑ i ∈ Fk, ζ i ≤ pUp / 8)
    (hgood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ ω, ω ∉ ⋃ i ∈ Fk, badk i ε R →
      (∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) ∧
      (∀ x, cubicalRadius (x - 0) = R → (D ω).Nonsingular x →
        ∃ q ∈ W₁ (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω)) ∧
      (∀ x, cubicalRadius (x - 0) = 2 * R → (D ω).Nonsingular x →
        ∃ q ∈ W₂ (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω)))
    -- SV-18.15: bins and label grids
    (nc J : ℕ) {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) {Lab : Type} [DecidableEq Lab]
    (grid : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → Finset Lab) {H : ℝ} (hH : 1 ≤ H)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (d : ℝ)))
    -- SV-18.19: completed output events and their null-measurability (13.26/A.2/A.9)
    (A : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → Set (Distribution d))
    (hA : ∀ ε R e b m Z, NullMeasurableSet (A ε R e b m Z) (P.map h))
    -- SV-18.22: summed profiles and their CM bound
    (F : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space d, ℝ))
    {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    (hinv : ∀ ε R e b m Z, ∀ᵐ ω ∂P, ∀ c : ℝ,
      addConst (addFun (h ω) (F ε R e b m Z)) c ∈ A ε R e b m Z ↔
        addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z)
    -- constants
    {Gprof : Set ℤ} {σ : ℤ} {r k : ℕ} (hk : 1 ≤ k) {θ v₀ cCount α κ : ℝ}
    (hθ : θ < 3 / 4) (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hcCount : 0 < cCount) (hα0 : 0 < α) (hα1 : α < 1)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ α * κ * θ₀ - 2 * (d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- SV-18.10–.12 at the trial radius (XR-F04; `capped_levels_transport`)
    (htransport : ∀ j ∈ S18CappedGoodLevels P E D s ARev pRev b₂, j + σ ∈ Gprof)
    -- SV-18.15–.18: survivor structure on the near-maximal event
    (hsurv : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent D E s C AUp (fun ε => W₁ (ε ^ (B₀ + 1)))
          (fun ε => W₂ (ε ^ (B₀ + 1))) pt₁ pt₂ δacc η ε R, ω ∉ ⋃ i ∈ Fk, badk i ε R →
        ∃ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ (S0 : Finset Lab) (I : Finset (Finset Lab)) (out : Finset Lab → Finset Lab),
          S0 ⊆ grid ε R e b ∧ I ⊆ S0.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧
          (∀ t ∈ I, r ≤ (out t).card) ∧
          (∀ t ∈ I, h ω ∈ A ε R e b (out t).card (out t)) ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧ 0 < S0.card ∧
          cCount * (S0.card : ℝ) ^ k ≤ I.card)
    -- SV-18.20–.21: ledgers at the shifted fields
    {H₀ Cl c₁ bl Arest : ℝ} (hCc : c₁ < Cl) (hbl : 0 < bl)
    (hgeom : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
      ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
        ∃ (visited : Finset Lab) (activeOf : Finset Lab → Finset Lab) (S : ℝ), 0 < S ∧
          (visited.card : ℝ) ≤ H₀ / assemblyQ b ∧
          ∀ Z ∈ ((grid ε R e b).powersetCard m).filter (fun Z =>
              addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z),
            Z ⊆ visited ∧ activeOf Z ⊆ Z ∧ ⌈κ * (m : ℝ)⌉₊ ≤ (activeOf Z).card ∧
            (Cl - c₁) * bl * (((((grid ε R e b).powersetCard m).filter (fun Z =>
                addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z)).biUnion activeOf \
                  Z).card : ℝ) * assemblyQ b * S ≤
              2 * Arest * k * assemblyQ b * S + ε ^ (B₀ + 1) * S) :
    S18SuppressionPredecessors (G₁ × G₂) (ℕ × Fin nc × Fin J × ℕ) (Finset Lab) P h D E s
      C AUp pUp ARev pRev b₂ := by
  -- Borel representatives of all completed events
  obtain ⟨Ev, Nrep, hEvN⟩ := s18b2_exists_borel_representatives (P := P) hhm
    (fun i : ℝ × ℝ × (G₁ × G₂) × (ℕ × Fin nc × Fin J × ℕ) × ℕ × Finset Lab =>
      A i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2)
    (fun i => hA _ _ _ _ _ _)
  let Ev' : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → Set (Distribution d) :=
    fun ε R e b m Z => Ev (ε, R, e, b, m, Z)
  let N' : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → Set (Distribution d) :=
    fun ε R e b m Z => Nrep (ε, R, e, b, m, Z)
  -- the cutoff
  set εMax := min (min 1 (δ₀ ^ (1 / (B₀ + 1)))) (min (Real.exp (-1)) εMax₀) with hεMaxdef
  have hεMaxpos : 0 < εMax :=
    lt_min (lt_min one_pos (Real.rpow_pos_of_pos hδ₀ _)) (lt_min (Real.exp_pos _) hεMax₀)
  have hεMax₀ : εMax ≤ εMax₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hεMax1 : εMax ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hres : ∀ ε ∈ Ioo 0 εMax, ε ∈ Ioo 0 εMax₀ := fun ε hε => ⟨hε.1, hε.2.trans_le hεMax₀⟩
  -- the menus, label universes and the null set of each (ε, R)
  let menu : ℝ → Finset (G₁ × G₂) := fun ε => W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1))
  let bins : ℝ → Finset (ℕ × Fin nc × Fin J × ℕ) := assemblyBins nc J B₀ θ₀
  let U : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset (Finset Lab) :=
    fun ε R e b m => (grid ε R e b).powersetCard m
  let N0 : ℝ → ℝ → Set Ω := fun ε R =>
    ⋃ e ∈ menu ε, ⋃ b ∈ bins ε, ⋃ m ∈ Finset.Icc r k, ⋃ Z ∈ U ε R e b m,
      {ω | h ω ∈ N' ε R e b m Z}
  have hN0 : ∀ ε R, P (N0 ε R) = 0 := by
    intro ε R
    apply le_antisymm _ bot_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun e _ => le_antisymm ?_ bot_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun b _ => le_antisymm ?_ bot_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun m _ => le_antisymm ?_ bot_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_eq_zero fun Z _ => (hEvN (ε, R, e, b, m, Z)).2.2.2
  let near : ℝ → ℝ → Set Ω := fun ε R =>
    menuNearMaxEvent D E s C AUp (fun ε => W₁ (ε ^ (B₀ + 1))) (fun ε => W₂ (ε ^ (B₀ + 1)))
      pt₁ pt₂ δacc η ε R
  let bad : ℝ → ℝ → Set Ω := fun ε R => (⋃ i ∈ Fk, badk i ε R) ∪ N0 ε R
  let event : ℝ → ℝ → Set Ω := fun ε R => near ε R \ bad ε R
  -- the pinned-count constant
  set K := 2 ^ ⌈(1 + (2 * Arest + 2) / ((Cl - c₁) * bl)) * k⌉₊ * max 1 H₀ ^ k with hKdef
  refine ⟨menu, bins, event, bad, U, Ev', F, fun ε R b => assemblyQ b,
    fun m => ⌈κ * (m : ℝ)⌉₊, Gprof, σ, r, k, 2, εMax, θ, v₀, cCount, Cm ^ 2,
    nc * J * (1 / Real.log 64 + 1) * (B₀ / Real.log 2 + 2), 2 * K₀ * (B₀ + 1), M, α, H, K, κ,
    θ₀, hεMaxpos, hθ, hv₀, hcCount, sq_nonneg _, by positivity, hα0, hα1, hH, by positivity,
    hκ, hθ₀, fun m => Nat.le_ceil _, hγ, hdecay, ?_, hF, ?_, htransport, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- Borel representatives are measurable
    intro ε R e b m Z
    exact (hEvN (ε, R, e, b, m, Z)).1
  · -- dyadic units
    intro ε _ R _ b hb
    exact ⟨assemblyQ_pos b, assemblyQ_le_one b, (Finset.mem_filter.mp hb).2⟩
  · -- SV-18.14 menu cardinality
    exact menuCard_mono (s18b2_endpoint_menu_cardinality W₁ W₂ hCm hδ₀ hB₀ hW₁ hW₂)
      ((min_le_left _ _))
  · -- SV-18.15 bins
    exact binCard_mono (assemblyBins_cardinality nc J hB₀)
      ((min_le_right _ _).trans (min_le_left _ _))
  · -- SV-18.15 label universes
    intro ε hε R hR
    exact s18b2_label_universe_card d (menu ε) (bins ε) r k (grid ε R)
      (fun e he b hb => hgrid ε (hres ε hε) R hR e he b hb)
  · -- SV-18.19 weighted count on the near-maximal event (null set removed)
    intro ε hε R hR hdens
    have hlogpos : 0 < Real.log ε⁻¹ :=
      Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε.1, hε.2.trans_le hεMax1⟩)
    have hvpos : 0 < v₀ / (Real.log ε⁻¹) ^ 2 := by positivity
    refine s18b2_weighted_output_count_input h (event ε R) (menu ε) (bins ε) (U ε R)
      (Ev' ε R) (fun b => assemblyQ b) r k hvpos ?_ ?_
    · -- v ≤ 1
      have hε1 : ε < 1 := hε.2.trans_le hεMax1
      have hlog : 1 ≤ Real.log ε⁻¹ := by
        have h1 : ε < Real.exp (-1) := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        rw [Real.log_inv, le_neg]
        have := Real.log_lt_log hε.1 h1
        rw [Real.log_exp] at this
        linarith
      have hsq : 1 ≤ (Real.log ε⁻¹) ^ 2 := one_le_pow₀ hlog
      calc v₀ / (Real.log ε⁻¹) ^ 2 ≤ v₀ / 1 :=
            div_le_div_of_nonneg_left hv₀.le one_pos hsq
        _ = v₀ := div_one _
        _ ≤ 1 := hv₀1
    · intro ω hω
      obtain ⟨hωnear, hωbad⟩ := hω
      have hωN0 : ω ∉ N0 ε R := fun h => hωbad (Or.inr h)
      have hωU : ω ∉ ⋃ i ∈ Fk, badk i ε R := fun h => hωbad (Or.inl h)
      obtain ⟨e, he, b, hb, S0, I, out, hS0, hI, hout, hmin, hA', hunit, hpos, hlarge⟩ :=
        hsurv ε (hres ε hε) R hR hdens ω hωnear hωU
      refine ⟨e, he, b, hb, (assemblyQ_pos b).le, S0, I, out,
        hI, hout, hmin, ?_, ?_, hunit, hpos, hlarge⟩
      · intro t ht
        have htS := Finset.mem_powersetCard.mp (hI ht)
        exact Finset.mem_powersetCard.mpr ⟨(hout t ht).trans (htS.1.trans hS0), rfl⟩
      · intro t ht
        have htS := Finset.mem_powersetCard.mp (hI ht)
        have hcardle : (out t).card ≤ k := (Finset.card_le_card (hout t ht)).trans htS.2.le
        have hU : out t ∈ U ε R e b (out t).card :=
          Finset.mem_powersetCard.mpr ⟨(hout t ht).trans (htS.1.trans hS0), rfl⟩
        have hnotN : h ω ∉ N' ε R e b (out t).card (out t) := by
          intro hN
          apply hωN0
          exact mem_iUnion₂.mpr ⟨e, he, mem_iUnion₂.mpr ⟨b, hb, mem_iUnion₂.mpr
            ⟨(out t).card, Finset.mem_Icc.mpr ⟨hmin t ht, hcardle⟩,
              mem_iUnion₂.mpr ⟨out t, hU, hN⟩⟩⟩⟩
        by_contra hnotEv
        exact hnotN ((hEvN (ε, R, e, b, (out t).card, out t)).2.2.1
          (Or.inl ⟨hA' t ht, hnotEv⟩))
  · -- SV-18.21/.22 pinned shifted count, B2's route
    intro ε hε R hR hdens
    have hε1 : ε < 1 := hε.2.trans_le hεMax1
    exact pinnedShiftedCount_of_ledgers_completed hd P h hh (menu ε) (bins ε) r k hk
      (U ε R) (A ε R) (Ev' ε R) (N' ε R) (fun e b m Z => (hEvN (ε, R, e, b, m, Z)).2.1)
      (fun e b m Z => (hEvN (ε, R, e, b, m, Z)).2.2.1)
      (fun e b m Z => (hEvN (ε, R, e, b, m, Z)).2.2.2) (F ε R) (hF ε R)
      (hinv ε R) (fun b => assemblyQ b) (fun m => ⌈κ * (m : ℝ)⌉₊) (δ := ε ^ (B₀ + 1))
      hCc hbl hε1.le
      (fun b hb => ⟨assemblyQ_pos b, assemblyBin_ratio hB₀ hε.1 hε1 hb⟩)
      (fun e b m Z hZ => (Finset.mem_powersetCard.mp hZ).2) hrk
      (hgeom ε (hres ε hε) R hR hdens)
  · -- common failure
    intro ε hε R hR
    have h1 := s18b2_common_environment_failure P Fk badk ζ
      (fun i hi ε' hε' R' hR' => hbadk i hi ε' ⟨hε'.1, hε'.2.trans_le hεMax₀⟩ R' hR') hζ
      ε hε R hR
    calc P.real (bad ε R) ≤ P.real (⋃ i ∈ Fk, badk i ε R) + P.real (N0 ε R) :=
          measureReal_union_le _ _
      _ = P.real (⋃ i ∈ Fk, badk i ε R) := by
          rw [measureReal_def (s := N0 ε R), hN0, ENNReal.toReal_zero, add_zero]
      _ ≤ pUp / 8 := h1
  · -- SV-18.14 capped-to-menu transfer
    have htr := upper_capped_menu_transfer P D E s hC hAUp hs (fun ε => W₁ (ε ^ (B₀ + 1)))
      (fun ε => W₂ (ε ^ (B₀ + 1))) pt₁ pt₂ U₁ U₂ hU₁ hU₂ δacc η hδacc hη
      (fun ε R => ⋃ i ∈ Fk, badk i ε R) hgood
    intro ε hε
    obtain ⟨u, hu1, hu2, hincl⟩ := htr ε (hres ε hε)
    refine ⟨u, hu1, hu2, fun R hR ω hω => ?_⟩
    rcases hincl R hR hω with hb | hn
    · exact Or.inl (Or.inl hb)
    · by_cases hN : ω ∈ bad ε R
      · exact Or.inl hN
      · exact Or.inr ⟨hn, hN⟩


end PositiveQMetric

#print axioms PositiveQMetric.s18_suppressionPredecessors_assembled_off
