import ParameterizedWalkGMC.S8GMCPoisson
import ParameterizedWalkGMC.S8GMCVoronoi

/-!
# The failure events of Proposition 8.10 and their Poisson probabilities (packet PW2-G)

For the intensity `m µ` (`m ∈ ℕ`) on a bounded open `D ⊆ B̄(0, R₀)`, with `K = V̄` and `ρ > 0` such that the `4ρ`-neighbourhood
of `K` lies in `D`, the event `bad K ρ R₀ p ζ m` of configurations is the union of

* `badPair`: two distinct atoms in `B̄(0, R₀)` at distance `< s_m = (m + 1)^{−p}` (through the measurable pair count);
* `badVoid`: an empty ball `B(z, ε_m)`, `ε_m = (m + 1)^{−ζ}`, for a point `z` of a fixed `ε_m`-net of `B̄(0, R₀)` within `3ρ` of
  `K` (`coverNet`);
* `badAtoms`: the restriction to `B̄(0, R₀)` is not a finite point measure; `badOutside`: an atom off `B̄(0, R₀)`.

`measurableSet_bad`: these events are measurable. `pppLaw_bad_le`: under the Poisson law with intensity `m µ|_D`, where `µ`
has the upper bound `µ(B(x, r)) ≤ C r^a` and the lower bound `µ(B(z, r)) ≥ c r^ℓ` on `B̄(0, R₀)` for `r ≤ 1`, the probability
of `bad m` is at most `m² C s_m^a µ(D) + #net · e^{−m c ε_m^ℓ}` ([BRG25] Proposition 1.1 / Lemma 5.1 style estimates; GMCTilings'
`measure_void_le` and the two-point Mecke formula). `localSepCover_of_notMem_bad`: off `bad m` the nuclei are finite and
separated and covering near `K` (`LocalSepCover`) at scales `s_m`, `2ε_m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalkGMC

open BouRabeeGwynne GMCTilings GMCTilings.Poisson GMCTilings.Voronoi

variable {d : ℕ}

/-! ### Scales -/

/-- The scale `(m + 1)^{−q}`. -/
noncomputable def scale (q : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (-q)

theorem scale_pos (q : ℝ) (m : ℕ) : 0 < scale q m := Real.rpow_pos_of_pos (by positivity) _

theorem scale_le_one {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : scale q m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_left (Nat.cast_nonneg m)) (by linarith)

theorem scale_rpow (q κ : ℝ) (m : ℕ) : scale q m ^ κ = scale (q * κ) m := by
  unfold scale
  rw [← Real.rpow_mul (by positivity)]
  ring_nf

theorem tendsto_scale {q : ℝ} (hq : 0 < q) : Tendsto (scale q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hq).comp h1

/-! ### Nets -/

/-- A finite `ε`-net of `B̄(0, R)` with at most `(2(R + 1)/ε)^d` points (GMCTilings' `exists_net`), `∅` for bad parameters. -/
noncomputable def gridNet (R ε : ℝ) : Finset (Euc d) := by
  classical
  exact if h : 0 ≤ R ∧ 0 < ε ∧ ε ≤ 1 then (exists_net (d := d) h.1 h.2.1 h.2.2).choose else ∅

theorem gridNet_spec {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((gridNet (d := d) R ε : Set (Euc d)) ⊆ closedBall 0 R) ∧ ((gridNet (d := d) R ε).card : ℝ) ≤ (2 * (R + 1) / ε) ^ d ∧
      ∀ y ∈ closedBall (0 : Euc d) R, ∃ z ∈ gridNet (d := d) R ε, dist y z ≤ ε := by
  have h : 0 ≤ R ∧ 0 < ε ∧ ε ≤ 1 := ⟨hR, hε, hε1⟩
  unfold gridNet
  split_ifs
  exact (exists_net (d := d) h.1 h.2.1 h.2.2).choose_spec

/-! ### The failure events -/

section Events

variable (K : Set (Euc d)) (ρ R₀ p ζ : ℝ)

/-- The net points within `3ρ` of `K` at scale `ε_m = (m + 1)^{−ζ}`. -/
noncomputable def coverNet (m : ℕ) : Finset (Euc d) := by
  classical
  exact (gridNet (d := d) R₀ (scale ζ m)).filter (· ∈ nbhd K (3 * ρ))

/-- Two distinct atoms in `B̄(0, R₀)` at distance `< (m + 1)^{−p}`. -/
def badPair (m : ℕ) : Set (Config (Euc d)) :=
  {N | 1 ≤ pairCount (scale p m) (N.restrict (closedBall (0 : Euc d) R₀))}

/-- An empty ball `B(z, ε_m)` at a net point `z` within `3ρ` of `K`. -/
def badVoid (m : ℕ) : Set (Config (Euc d)) :=
  {N | ∃ z ∈ coverNet K ρ R₀ ζ m, N (ball z (scale ζ m)) = 0}

/-- The restriction to `B̄(0, R₀)` is not a finite point measure (natural-valued counts). -/
def badAtoms : Set (Config (Euc d)) := {N | ¬ NatGood (N.restrict (closedBall (0 : Euc d) R₀))}

/-- Some mass off `B̄(0, R₀)`. -/
def badOutside : Set (Config (Euc d)) := {N | N (closedBall (0 : Euc d) R₀)ᶜ ≠ 0}

/-- **The failure event at intensity `m`.** -/
def bad (m : ℕ) : Set (Config (Euc d)) :=
  badPair R₀ p m ∪ badVoid K ρ R₀ ζ m ∪ badAtoms R₀ ∪ badOutside R₀

theorem measurableSet_bad (m : ℕ) : MeasurableSet (bad K ρ R₀ p ζ m) := by
  have hB := measurableSet_closedBall (x := (0 : Euc d)) (ε := R₀)
  refine (((?_ : MeasurableSet (badPair R₀ p m)).union ?_).union ?_).union ?_
  · exact ((measurable_pairCount _).comp (measurable_config_restrict hB)) measurableSet_Ici
  · have : badVoid K ρ R₀ ζ m = ⋃ z ∈ coverNet K ρ R₀ ζ m, {N : Config (Euc d) | N (ball z (scale ζ m)) = 0} := by
      ext N
      simp [badVoid]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun z _ =>
      (Measure.measurable_coe measurableSet_ball) (measurableSet_singleton 0)
  · exact ((measurable_config_restrict hB) measurableSet_natGood).compl
  · exact ((Measure.measurable_coe hB.compl) (measurableSet_singleton 0)).compl

end Events

/-! ### The Poisson probability of the failure event -/

theorem coverNet_subset {K : Set (Euc d)} {ρ R₀ ζ : ℝ} (hR₀ : 0 ≤ R₀) (hζ : 0 ≤ ζ) (m : ℕ) :
    (coverNet K ρ R₀ ζ m : Set (Euc d)) ⊆ closedBall 0 R₀ ∩ nbhd K (3 * ρ) := by
  intro z hz
  classical
  simp only [coverNet, Finset.coe_filter, mem_ofPred_eq] at hz
  exact ⟨(gridNet_spec hR₀ (scale_pos ζ m) (scale_le_one hζ m)).1 hz.1, hz.2⟩

theorem card_coverNet_le {K : Set (Euc d)} {ρ R₀ ζ : ℝ} (hR₀ : 0 ≤ R₀) (hζ : 0 ≤ ζ) (m : ℕ) :
    ((coverNet K ρ R₀ ζ m).card : ℝ) ≤ (2 * (R₀ + 1)) ^ d * ((m : ℝ) + 1) ^ (ζ * d) := by
  classical
  have h1 : ((coverNet K ρ R₀ ζ m).card : ℝ) ≤ (gridNet (d := d) R₀ (scale ζ m)).card := by
    exact_mod_cast Finset.card_filter_le _ _
  refine h1.trans (((gridNet_spec hR₀ (scale_pos ζ m) (scale_le_one hζ m)).2.1).trans (le_of_eq ?_))
  unfold scale
  rw [div_eq_mul_inv, mul_pow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (((m : ℝ) + 1) ^ (-ζ * -1)), ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-- **The probability of the failure event at intensity `m`.** -/
theorem pppLaw_bad_le {K : Set (Euc d)} {ρ R₀ p ζ : ℝ} (hR₀ : 0 ≤ R₀) (hp : 0 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Euc d)} [IsLocallyFiniteMeasure μ] {D : Set (Euc d)}
    (hDB : D ⊆ closedBall 0 R₀) (hKD : nbhd K (4 * ρ) ⊆ D) {m : ℕ} (hscale : scale ζ m ≤ ρ) {a Cu : ℝ}
    (hup : ∀ x ∈ closedBall (0 : Euc d) R₀, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (ball x r) ≤ ENNReal.ofReal (Cu * r ^ a))
    {ℓ cℓ : ℝ}
    (hlow : ∀ z ∈ closedBall (0 : Euc d) R₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ENNReal.ofReal (cℓ * r ^ ℓ) ≤ μ (ball z r)) :
    pppLaw ((m : ℝ≥0∞) • μ.restrict D) (bad K ρ R₀ p ζ m) ≤
      ENNReal.ofReal ((m : ℝ) ^ 2 * (Cu * scale p m ^ a)) * μ D +
        ((coverNet K ρ R₀ ζ m).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((m : ℝ) * (cℓ * scale ζ m ^ ℓ)))) := by
  set B₀ : Set (Euc d) := closedBall 0 R₀ with hB₀
  have hB₀m : MeasurableSet B₀ := measurableSet_closedBall
  set M : Measure (Euc d) := (m : ℝ≥0∞) • μ.restrict D with hM
  have hμD : μ D ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall (0 : Euc d) R₀).measure_lt_top.ne
    (measure_mono hDB)
  have hMfin : IsFiniteMeasure M := by
    refine ⟨?_⟩
    rw [hM, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) hμD.lt_top
  have hL : IsPoissonLaw M (pppLaw M) := isPoissonLaw_pppLaw M
  set L := pppLaw M with hLdef
  have hMB : M B₀ ≠ ⊤ := measure_ne_top M B₀
  have hMapp : ∀ s, M s = (m : ℝ≥0∞) * μ.restrict D s := fun s => by rw [hM, Measure.smul_apply, smul_eq_mul]
  -- the four parts
  have h1 : L (badPair R₀ p m) ≤ ENNReal.ofReal ((m : ℝ) ^ 2 * (Cu * scale p m ^ a)) * μ D := by
    refine (measure_one_le_pairCount_le hL hB₀m hMB (scale p m)).trans ?_
    have hinner : ∀ x ∈ B₀, ∫⁻ y in B₀, pairInd (scale p m) (x, y) ∂M ≤
        (m : ℝ≥0∞) * ENNReal.ofReal (Cu * scale p m ^ a) := by
      intro x hx
      calc ∫⁻ y in B₀, pairInd (scale p m) (x, y) ∂M ≤ ∫⁻ y, (ball x (scale p m)).indicator 1 y ∂M := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
            by_cases hy : y ∈ ball x (scale p m)
            · rw [indicator_of_mem hy]
              unfold pairInd
              exact indicator_le_self' (fun _ _ => zero_le) _ |>.trans (by simp)
            · have : (x, y) ∉ {q : Euc d × Euc d | dist q.1 q.2 < scale p m} \ diagonal (Euc d) := by
                rintro ⟨h1, -⟩
                apply hy
                rw [mem_ball, dist_comm]
                exact h1
              unfold pairInd
              rw [indicator_of_notMem this]
              exact bot_le
        _ = M (ball x (scale p m)) := lintegral_indicator_one measurableSet_ball
        _ = (m : ℝ≥0∞) * μ.restrict D (ball x (scale p m)) := hMapp _
        _ ≤ (m : ℝ≥0∞) * μ (ball x (scale p m)) := by gcongr; exact Measure.restrict_le_self
        _ ≤ _ := by gcongr; exact hup x hx _ (scale_pos p m) (scale_le_one hp m)
    calc ∫⁻ x in B₀, ∫⁻ y in B₀, pairInd (scale p m) (x, y) ∂M ∂M
        ≤ ∫⁻ _ in B₀, (m : ℝ≥0∞) * ENNReal.ofReal (Cu * scale p m ^ a) ∂M := setLIntegral_mono' hB₀m hinner
      _ = (m : ℝ≥0∞) * ENNReal.ofReal (Cu * scale p m ^ a) * M B₀ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal (Cu * scale p m ^ a) * ((m : ℝ≥0∞) * μ D) := by
          refine mul_le_mul' le_rfl ?_
          rw [hMapp]
          refine mul_le_mul' le_rfl ?_
          calc μ.restrict D B₀ ≤ μ.restrict D univ := measure_mono (subset_univ _)
            _ = μ D := Measure.restrict_apply_univ D
      _ = ENNReal.ofReal ((m : ℝ) ^ 2 * (Cu * scale p m ^ a)) * μ D := by
          rcases le_or_gt 0 (Cu * scale p m ^ a) with hC | hC
          · rw [ENNReal.ofReal_mul (p := (m : ℝ) ^ 2) (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg m),
              ENNReal.ofReal_natCast]
            ring
          · rw [ENNReal.ofReal_of_nonpos hC.le,
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (m : ℝ)) hC.le)]
            simp
  have h2 : L (badVoid K ρ R₀ ζ m) ≤ ((coverNet K ρ R₀ ζ m).card : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-((m : ℝ) * (cℓ * scale ζ m ^ ℓ)))) := by
    have hL' : IsPoissonLaw (ENNReal.ofReal (m : ℝ) • μ.restrict D) L := by
      rw [ENNReal.ofReal_natCast]
      exact hL
    have hlow' : ∀ z ∈ coverNet K ρ R₀ ζ m, ENNReal.ofReal (cℓ * scale ζ m ^ ℓ) ≤ μ.restrict D (ball z (scale ζ m)) := by
      intro z hz
      have hz' := coverNet_subset (K := K) (ρ := ρ) hR₀ hζ m hz
      have hsub : ball z (scale ζ m) ⊆ D := by
        intro y hy
        refine hKD (nbhd_mono (show 3 * ρ + scale ζ m ≤ 4 * ρ by linarith) (mem_nbhd_of_dist_le hz'.2 ?_))
        exact (mem_ball.1 hy).le
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hsub]
      exact hlow z hz'.1 _ (scale_pos ζ m) (scale_le_one hζ m)
    exact measure_void_le (M := μ.restrict D) (by positivity) hL' _ hlow'
  have h3 : L (badAtoms (d := d) R₀) = 0 := by
    have hF : IsFiniteMeasure (M.restrict B₀) := inferInstance
    have hlaw := (hL.restrict hB₀m).eq_finiteLaw
    have hmr := measurable_config_restrict (X := Euc d) hB₀m
    have hg := ae_finiteLaw_natGood (M.restrict B₀)
    rw [← hlaw] at hg
    have := ae_of_ae_map hmr.aemeasurable hg
    exact measure_eq_zero_iff_ae_notMem.2 (this.mono fun N hN hbad => hbad hN)
  have h4 : L (badOutside (d := d) R₀) = 0 := by
    have hM0 : M B₀ᶜ = 0 := by
      rw [hMapp, Measure.restrict_apply hB₀m.compl]
      have : B₀ᶜ ∩ D = ∅ := Set.disjoint_iff_inter_eq_empty.1 (disjoint_compl_left.mono_right hDB)
      rw [this, measure_empty, mul_zero]
    have hv := hL.void hB₀m.compl (by rw [hM0]; exact ENNReal.zero_ne_top)
    rw [hM0, ENNReal.toReal_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at hv
    have hprob : IsProbabilityMeasure L := hL.prob
    have hmeas : MeasurableSet {N : Config (Euc d) | N B₀ᶜ = 0} :=
      (Measure.measurable_coe hB₀m.compl) (measurableSet_singleton 0)
    have hc := prob_compl_eq_zero_iff hmeas |>.2 hv
    have heq : badOutside (d := d) R₀ = {N : Config (Euc d) | N B₀ᶜ = 0}ᶜ := by
      ext N
      simp [badOutside, hB₀]
    rw [heq]
    exact hc
  calc L (bad K ρ R₀ p ζ m)
      ≤ L (badPair R₀ p m) + L (badVoid K ρ R₀ ζ m) + L (badAtoms R₀) + L (badOutside R₀) := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
        rw [h3, h4, add_zero, add_zero]
        exact add_le_add h1 h2

/-! ### Off the failure event -/

/-- **Off the failure event the nuclei are finite, separated and covering near `K`.** -/
theorem localSepCover_of_notMem_bad {K : Set (Euc d)} {ρ R₀ p ζ : ℝ} (hR₀ : 0 ≤ R₀) (hζ : 0 ≤ ζ) (hρ : 0 < ρ)
    (hKB : nbhd K (4 * ρ) ⊆ closedBall 0 R₀) {m : ℕ} (hc : 2 * scale ζ m ≤ ρ / 4) (hs : scale p m ≤ ρ)
    {N : Config (Euc d)} (hN : N ∉ bad K ρ R₀ p ζ m) :
    LocFin (nuclei N) ∧ LocalSepCover (nuclei N) K ρ (scale p m) (2 * scale ζ m) := by
  set B₀ : Set (Euc d) := closedBall 0 R₀ with hB₀
  simp only [bad, mem_union, not_or] at hN
  obtain ⟨⟨⟨hpair, hvoid⟩, hatoms⟩, hout⟩ := hN
  simp only [badAtoms, mem_ofPred_eq, not_not] at hatoms
  simp only [badOutside, mem_ofPred_eq, not_not] at hout
  have hpt : IsPointMeasure (N.restrict B₀ : Config (Euc d)) := isPointMeasure_of_natGood hatoms
  -- all atoms lie in `B₀`
  have hnucB : nuclei N ⊆ B₀ := by
    intro x hx
    by_contra hxB
    apply hx
    exact measure_mono_null (singleton_subset_iff.2 hxB) hout
  have hfin : (nuclei N).Finite := (finite_nuclei_inter hpt).subset fun x hx => ⟨hx, hnucB hx⟩
  have hres : ∀ x ∈ B₀, (N.restrict B₀ : Config (Euc d)) {x} = N {x} := fun x hx => by
    rw [Measure.restrict_apply (measurableSet_singleton x), inter_eq_left.2 (singleton_subset_iff.2 hx)]
  have hc0 : 0 < 2 * scale ζ m := by have := scale_pos ζ m; positivity
  refine ⟨fun R => hfin.subset inter_subset_left, ⟨hρ, hc0, hc, scale_pos p m, hs, ?_, ?_⟩⟩
  · -- separation
    intro v hv w hw hvK hwK hvw
    by_contra hlt
    rw [not_le] at hlt
    have hvB : v ∈ B₀ := hKB (nbhd_mono (by linarith) hvK)
    have hwB : w ∈ B₀ := hKB (nbhd_mono (by linarith) hwK)
    have hvN : (N.restrict B₀ : Config (Euc d)) {v} ≠ 0 := by rw [hres v hvB]; exact hv
    have hwN : (N.restrict B₀ : Config (Euc d)) {w} ≠ 0 := by rw [hres w hwB]; exact hw
    exact hpair (one_le_pairCount hpt hvw (by rwa [dist_eq_norm]) hvN hwN)
  · -- covering
    intro y hy
    have hyB : y ∈ B₀ := hKB (nbhd_mono (by linarith) hy)
    obtain ⟨z, hz, hyz⟩ := (gridNet_spec hR₀ (scale_pos ζ m) (scale_le_one hζ m)).2.2 y hyB
    have hzK : z ∈ nbhd K (3 * ρ) := by
      have := mem_nbhd_of_dist_le hy (show dist z y ≤ ρ by rw [dist_comm]; linarith [scale_pos ζ m])
      exact nbhd_mono (by linarith) this
    have hzc : z ∈ coverNet K ρ R₀ ζ m := by
      classical
      simp only [coverNet, Finset.mem_filter]
      exact ⟨hz, hzK⟩
    have hne : N (ball z (scale ζ m)) ≠ 0 := fun h0 => hvoid ⟨z, hzc, h0⟩
    have hballB : ball z (scale ζ m) ⊆ B₀ := by
      intro u hu
      refine hKB (nbhd_mono (show 3 * ρ + scale ζ m ≤ 4 * ρ by linarith [scale_pos ζ m])
        (mem_nbhd_of_dist_le hzK (mem_ball.1 hu).le))
    obtain ⟨u, hu, huN⟩ := exists_atom_of_ne_zero hpt hballB measurableSet_ball hne
    refine ⟨u, huN, ?_⟩
    have h1 : dist u z < scale ζ m := mem_ball.1 hu
    have h2 : ‖y - u‖ ≤ dist y z + dist u z := by
      rw [← dist_eq_norm, dist_comm u z]
      exact dist_triangle _ _ _
    linarith

end ParameterizedWalkGMC
