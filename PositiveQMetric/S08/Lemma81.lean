import PositiveQMetric.S08.Cells
import PositiveQMetric.S08.CoordinateSection
import PositiveQMetric.S08.Averaging
import PositiveQMetric.S08.ShellCharging

/-!
# Lemma 8.1 (coordinate averaging), assembled

SV-08.1–SV-08.3; Lemma 8.1 and (8.1), paper text lines 1652–1672 (PDF p. 31).

This file puts together the Borel first-hit section (`CoordinateSection`), the half-open
cells and their level fibers (`Cells`), the completed-shell charging with the actual arclength
measure of the arm (`Arclength`, `Charging`, `ShellCharging`) and the extended-nonnegative
averaging over countably many scales (`Averaging`). The statement is the source assertion for
the actual internal set-to-set distance of §1: the arm is any continuous parametrization on
`[0,1]` of finite metric length (no smoothness), the signed coordinate crosses the buffered
interval `[a,b]`, the scale set `S ⊆ ℕ` is arbitrary (the cutoff form takes `S = Icc M N`, the
infinite form `S = Ici M`), sums are `ℝ≥0∞`-valued (an infinite right side is allowed), and
there is no integrability or field hypothesis.

Every visited cell is charged once (one witnessing first-hit contact and one completed shell
crossing per cell), so repeated visits cause no extra charge; repeated traversals of the arm
are counted by the arclength measure on the curve parameter.
-/

noncomputable section
open Set MeasureTheory
open HigherDimLFPP.DGZ HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- SV-08.2, fiber bound for a signed coordinate: the levels assigned to one half-open cell
lie in that cell's coordinate interval (reflected when `σ = -1`), of length `2^{-ℓ}`. -/
theorem armDyadicCell_signedLevelFiber_measure_le {d : ℕ} (i : Fin d) (ℓ : ℕ)
    (z : Fin d → ℤ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (I : Set ℝ) (x : ℝ → Space d)
    (hcoord : ∀ t ∈ I, σ * (x t).ofLp i = t) :
    volume {t ∈ I | x t ∈ armDyadicCell ℓ z} ≤ ENNReal.ofReal (rscale ℓ) := by
  rcases hσ with rfl | rfl
  · exact armDyadicCell_levelFiber_measure_le i ℓ z I x
      (fun t ht => by simpa using hcoord t ht)
  · calc
      volume {t ∈ I | x t ∈ armDyadicCell ℓ z} ≤
          volume (Ioc (-(rscale ℓ * ((z i : ℝ) + 1))) (-(rscale ℓ * (z i : ℝ)))) := by
        apply measure_mono
        rintro t ⟨ht, hx⟩
        have h1 := (hx i).1
        have h2 := (hx i).2
        have hc := hcoord t ht
        constructor <;> linarith
      _ = ENNReal.ofReal (rscale ℓ) := by
        rw [Real.volume_Ioc]
        congr 1
        ring

/-- A compact set of `Space d` has all coordinates bounded by a natural number. -/
theorem exists_nat_coord_bound_of_isCompact {d : ℕ} {U : Set (Space d)} (hU : IsCompact U) :
    ∃ R : ℕ, ∀ y ∈ U, ∀ i, |y.ofLp i| ≤ R := by
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hU.isBounded
  refine ⟨⌈C⌉₊, fun y hy i => ?_⟩
  have h1 : ‖y.ofLp i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((hC y hy).trans (Nat.le_ceil C))

/-- **Lemma 8.1** (coordinate averaging), the corrected statement SV-08.3, (8.1).

`P` is a continuous arm on `[0,1]` with finite `D`-length, inside `V`. Its signed coordinate
`σ x_i` starts below `a-γ` and ends above `b+γ`. At each scale `ℓ ∈ S` the half-open cell
`Q_{ℓ,z}` lies in the inner cube of a shell about `center ℓ z`; the outer radius is below `γ/2`
(so every visited cell's shell is completed by the arm); every completed crossing of that shell
by a subarc of `P` has length at least `l ℓ z`; the closed outer cubes have multiplicity at most
`J ℓ`; `U ℓ z ≤ A ℓ · l ℓ z`; and every arm point at a level `t ∈ [a,b]` has internal distance to
the core `K` at most `∑_ℓ U_ℓ(z_ℓ(·))`. Then the internal set distance from the arm to `K` is at
most `len_D(P)/(b-a) · ∑_{ℓ∈S} 2^{-ℓ} A_ℓ J_ℓ`. -/
theorem coordinate_averaging_lemma {d : ℕ} (D : ExtMetric (Space d)) (V : Set (Space d))
    (K : Set V) (P : ℝ → Space d) (hcurve : D.IsCurve P 0 1) (hlen : D.len P 0 1 ≠ ⊤)
    (hcont : ContinuousOn P (Icc 0 1)) (hPV : MapsTo P (Icc 0 1) V)
    (i : Fin d) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b γ : ℝ} (hab : a < b) (hγ : 0 < γ)
    (hstart : σ * (P 0).ofLp i < a - γ) (hend : b + γ < σ * (P 1).ofLp i)
    (S : Set ℕ) (center : ℕ → (Fin d → ℤ) → Space d) (inner outer : ℕ → ℝ)
    (hcell : ∀ ℓ ∈ S, ∀ z, armDyadicCell ℓ z ⊆ cbox (center ℓ z) (inner ℓ))
    (hio : ∀ ℓ ∈ S, inner ℓ < outer ℓ) (hbuf : ∀ ℓ ∈ S, outer ℓ < γ / 2)
    (U l : ℕ → (Fin d → ℤ) → ℝ≥0∞) (A : ℕ → ℝ≥0∞) (J : ℕ → ℕ)
    (hlower : ∀ ℓ ∈ S, ∀ z s t, 0 ≤ s → s < t → t ≤ 1 →
      P s ∈ cbox (center ℓ z) (inner ℓ) \ obox (center ℓ z) (inner ℓ) →
      P t ∈ cbox (center ℓ z) (outer ℓ) \ obox (center ℓ z) (outer ℓ) →
      (∀ u ∈ Icc s t, P u ∈ cbox (center ℓ z) (outer ℓ) \ obox (center ℓ z) (inner ℓ)) →
      l ℓ z ≤ D.len P s t)
    (hmult : ∀ ℓ ∈ S, ∀ (F : Finset (Fin d → ℤ)) (y : Space d),
      (∑ z ∈ F, (cbox (center ℓ z) (outer ℓ)).indicator (fun _ => (1 : ℝ≥0∞)) y) ≤ J ℓ)
    (hupper : ∀ ℓ ∈ S, ∀ z, U ℓ z ≤ A ℓ * l ℓ z)
    (hattach : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), σ * (P s).ofLp i ∈ Icc a b →
      D.internalSetDist V {(⟨P s, hPV hs⟩ : V)} K ≤
        ∑' ℓ : S, U ℓ (armCellIndex ℓ (P s))) :
    D.internalSetDist V {y : V | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = P s} K ≤
      D.len P 0 1 / ENNReal.ofReal (b - a) *
        ∑' ℓ : S, ENNReal.ofReal (rscale ℓ) * A ℓ * (J ℓ : ℝ≥0∞) := by
  classical
  -- the arm as a continuous map on the unit interval
  let Pc : C(unitInterval, Space d) :=
    ⟨fun s => P s, hcont.comp_continuous continuous_subtype_val (fun s => s.2)⟩
  obtain ⟨x, hxmeas, hx⟩ := exists_signedCoordinateSection Pc i σ a b γ hab hγ
    (by simpa [Pc] using hstart) (by simpa [Pc] using hend)
  -- the section extended to all levels
  let xt : ℝ → Space d := fun t => x (projIcc a b hab.le t)
  have hxt_meas : Measurable xt := hxmeas.comp continuous_projIcc.measurable
  have hxt_eq : ∀ t (ht : t ∈ Icc a b), xt t = x ⟨t, ht⟩ := by
    intro t ht
    simp only [xt, projIcc_of_mem hab.le ht]
  have hxt_coord : ∀ t ∈ Icc a b, σ * (xt t).ofLp i = t := by
    intro t ht
    rw [hxt_eq t ht]
    exact (hx ⟨t, ht⟩).2
  -- every section point is an arm point with parameter in [0,1]
  have hxt_arm : ∀ t ∈ Icc a b, ∃ s ∈ Icc (0 : ℝ) 1, xt t = P s := by
    intro t ht
    obtain ⟨s, hs⟩ := (hx ⟨t, ht⟩).1
    exact ⟨s, s.2, by rw [hxt_eq t ht, ← hs]; rfl⟩
  -- cells along the section
  let cell : ℕ → ℝ → (Fin d → ℤ) := fun ℓ t => armCellIndex ℓ (xt t)
  have hcellset : ∀ ℓ z, {t | cell ℓ t = z} = xt ⁻¹' armDyadicCell ℓ z := by
    intro ℓ z
    ext t
    simp only [cell, mem_ofPred_eq, mem_preimage]
    exact (mem_armDyadicCell_iff ℓ (xt t) z).symm
  have hcellmeas : ∀ ℓ z, MeasurableSet {t | cell ℓ t = z} := by
    intro ℓ z
    rw [hcellset]
    exact hxt_meas (measurableSet_armDyadicCell ℓ z)
  -- the arm image is compact, so only finitely many cells are visited
  have himg : IsCompact (P '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨R, hR⟩ := exists_nat_coord_bound_of_isCompact himg
  have hvisfin : ∀ ℓ, {z | ∃ t ∈ Icc a b, cell ℓ t = z}.Finite := by
    intro ℓ
    obtain ⟨F, hF, -⟩ := cells_meeting_bounded_region ℓ R (P '' Icc 0 1) hR
    apply F.finite_toSet.subset
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hst⟩ := hxt_arm t ht
    exact (hF _).mpr ⟨xt t, ⟨s, hs, hst.symm⟩, mem_armDyadicCell_index ℓ (xt t)⟩
  let Sf : ℕ → Finset (Fin d → ℤ) := fun ℓ => (hvisfin ℓ).toFinset
  have hmemSf : ∀ ℓ, ∀ t ∈ Icc a b, cell ℓ t ∈ Sf ℓ := by
    intro ℓ t ht
    exact (hvisfin ℓ).mem_toFinset.mpr ⟨t, ht, rfl⟩
  -- fiber widths
  have hwidth : ∀ (k : S) z, z ∈ Sf k →
      (volume.restrict (Icc a b)) {t | cell k t = z} ≤ ENNReal.ofReal (rscale k) := by
    intro k z _
    rw [Measure.restrict_apply (hcellmeas k z)]
    have heq : {t | cell k t = z} ∩ Icc a b = {t ∈ Icc a b | xt t ∈ armDyadicCell k z} := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, cell]
      rw [mem_armDyadicCell_iff]
      exact and_comm
    rw [heq]
    exact armDyadicCell_signedLevelFiber_measure_le i k z hσ (Icc a b) xt hxt_coord
  -- the visited-cell charges
  have hcharge : ∀ k : S, ∑ z ∈ Sf k, l k z ≤ (J k : ℝ≥0∞) * D.len P 0 1 := by
    intro k
    have hk := k.2
    -- one witnessing level per visited cell
    have hwit : ∀ z : Sf k, ∃ t ∈ Icc a b, cell k t = z := fun z =>
      (hvisfin k).mem_toFinset.mp z.2
    choose tz htz hcz using hwit
    have hpar : ∀ z : Sf k, ∃ s ∈ Icc (0 : ℝ) 1, xt (tz z) = P s := fun z =>
      hxt_arm (tz z) (htz z)
    choose sz hsz hxsz using hpar
    have hin : ∀ z : Sf k, P (sz z) ∈ cbox (center k z) (inner k) := by
      intro z
      rw [← hxsz z]
      apply hcell k hk
      rw [mem_armDyadicCell_iff]
      exact hcz z
    have hout : ∀ z : Sf k, P 1 ∉ obox (center k z) (outer k) := by
      intro z hP1
      have h1 := hin z i
      have h2 := hP1 i
      have hc := hxt_coord (tz z) (htz z)
      rw [hxsz z] at hc
      have htb := (htz z).2
      have hbuf' := hbuf k hk
      have hio' := hio k hk
      have hd : |(P 1).ofLp i - (P (sz z)).ofLp i| < γ := by
        have := abs_sub_le ((P 1).ofLp i) ((center k z).ofLp i) ((P (sz z)).ofLp i)
        rw [abs_sub_comm ((center k z).ofLp i)] at this
        change |(P (sz z)).ofLp i - (center k z).ofLp i| ≤ inner k at h1
        change |(P 1).ofLp i - (center k z).ofLp i| < outer k at h2
        linarith
      rcases hσ with rfl | rfl
      · rw [abs_lt] at hd
        simp only [one_mul] at hend hc
        linarith [hd.2]
      · rw [abs_lt] at hd
        simp only [neg_one_mul] at hend hc
        linarith [hd.1]
    have hmain := sum_shellCharges_of_contacts_le (ι := Sf k) D P hcurve hlen hcont
      (fun z => center k z) (fun _ => inner k) (fun _ => outer k) sz
      (fun _ => hio k hk) hsz hin hout (fun z => l k z)
      (fun z s t hs hst ht h1 h2 h3 => hlower k hk z s t hs hst ht h1 h2 h3) (J k)
      (fun y => by
        have := hmult k hk (Sf k) y
        rwa [← Finset.sum_coe_sort (Sf k)] at this)
    rw [← Finset.sum_coe_sort (Sf k)]
    exact hmain
  -- the averaging statement for the internal set distance
  let xV : Icc a b → V := fun t => ⟨xt t, by
    obtain ⟨s, hs, hst⟩ := hxt_arm t t.2
    rw [hst]
    exact hPV hs⟩
  have hsection : ∀ t, xV t ∈ {y : V | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = P s} := by
    intro t
    exact hxt_arm t t.2
  refine coordinate_averaging D V {y : V | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = P s} K hab
    xV hsection (fun k : S => Sf k) (fun k : S => cell k) (fun k : S => U k)
    (fun k : S => l k) (fun k : S => ENNReal.ofReal (rscale k)) (fun k : S => A k)
    (fun k : S => (J k : ℝ≥0∞)) (D.len P 0 1) (fun k z _ => hcellmeas k z) hwidth
    (fun k z _ => hupper k k.2 z) hcharge ?_
  intro t
  obtain ⟨s, hs, hst⟩ := hxt_arm t t.2
  have hlev : σ * (P s).ofLp i ∈ Icc a b := by
    rw [← hst, hxt_coord t t.2]
    exact t.2
  have hpt : xV t = ⟨P s, hPV hs⟩ := Subtype.ext hst
  rw [hpt]
  refine (hattach s hs hlev).trans (le_of_eq ?_)
  apply tsum_congr
  intro k
  rw [armCellBudget_eq (hmemSf k t t.2)]
  simp only [cell, hst]


/-- **Lemma 8.1, point form.** Under the hypotheses of `coordinate_averaging_lemma` (without the
attachment), some point of the arm at a coordinate level in `[a,b]` has cell budget at most the
averaged bound. Any attachment estimate in terms of the cell budget then applies at that point. -/
theorem coordinate_averaging_point {d : ℕ} (D : ExtMetric (Space d)) (V : Set (Space d))
    (P : ℝ → Space d) (hcurve : D.IsCurve P 0 1) (hlen : D.len P 0 1 ≠ ⊤)
    (hcont : ContinuousOn P (Icc 0 1)) (hPV : MapsTo P (Icc 0 1) V)
    (i : Fin d) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b γ : ℝ} (hab : a < b) (hγ : 0 < γ)
    (hstart : σ * (P 0).ofLp i < a - γ) (hend : b + γ < σ * (P 1).ofLp i)
    (S : Set ℕ) (center : ℕ → (Fin d → ℤ) → Space d) (inner outer : ℕ → ℝ)
    (hcell : ∀ ℓ ∈ S, ∀ z, armDyadicCell ℓ z ⊆ cbox (center ℓ z) (inner ℓ))
    (hio : ∀ ℓ ∈ S, inner ℓ < outer ℓ) (hbuf : ∀ ℓ ∈ S, outer ℓ < γ / 2)
    (U l : ℕ → (Fin d → ℤ) → ℝ≥0∞) (A : ℕ → ℝ≥0∞) (J : ℕ → ℕ)
    (hlower : ∀ ℓ ∈ S, ∀ z s t, 0 ≤ s → s < t → t ≤ 1 →
      P s ∈ cbox (center ℓ z) (inner ℓ) \ obox (center ℓ z) (inner ℓ) →
      P t ∈ cbox (center ℓ z) (outer ℓ) \ obox (center ℓ z) (outer ℓ) →
      (∀ u ∈ Icc s t, P u ∈ cbox (center ℓ z) (outer ℓ) \ obox (center ℓ z) (inner ℓ)) →
      l ℓ z ≤ D.len P s t)
    (hmult : ∀ ℓ ∈ S, ∀ (F : Finset (Fin d → ℤ)) (y : Space d),
      (∑ z ∈ F, (cbox (center ℓ z) (outer ℓ)).indicator (fun _ => (1 : ℝ≥0∞)) y) ≤ J ℓ)
    (hupper : ∀ ℓ ∈ S, ∀ z, U ℓ z ≤ A ℓ * l ℓ z)
    :
    ∃ s ∈ Icc (0 : ℝ) 1, σ * (P s).ofLp i ∈ Icc a b ∧
      ∑' ℓ : S, U ℓ (armCellIndex ℓ (P s)) ≤
        D.len P 0 1 / ENNReal.ofReal (b - a) *
          ∑' ℓ : S, ENNReal.ofReal (rscale ℓ) * A ℓ * (J ℓ : ℝ≥0∞) := by
  classical
  -- the arm as a continuous map on the unit interval
  let Pc : C(unitInterval, Space d) :=
    ⟨fun s => P s, hcont.comp_continuous continuous_subtype_val (fun s => s.2)⟩
  obtain ⟨x, hxmeas, hx⟩ := exists_signedCoordinateSection Pc i σ a b γ hab hγ
    (by simpa [Pc] using hstart) (by simpa [Pc] using hend)
  -- the section extended to all levels
  let xt : ℝ → Space d := fun t => x (projIcc a b hab.le t)
  have hxt_meas : Measurable xt := hxmeas.comp continuous_projIcc.measurable
  have hxt_eq : ∀ t (ht : t ∈ Icc a b), xt t = x ⟨t, ht⟩ := by
    intro t ht
    simp only [xt, projIcc_of_mem hab.le ht]
  have hxt_coord : ∀ t ∈ Icc a b, σ * (xt t).ofLp i = t := by
    intro t ht
    rw [hxt_eq t ht]
    exact (hx ⟨t, ht⟩).2
  -- every section point is an arm point with parameter in [0,1]
  have hxt_arm : ∀ t ∈ Icc a b, ∃ s ∈ Icc (0 : ℝ) 1, xt t = P s := by
    intro t ht
    obtain ⟨s, hs⟩ := (hx ⟨t, ht⟩).1
    exact ⟨s, s.2, by rw [hxt_eq t ht, ← hs]; rfl⟩
  -- cells along the section
  let cell : ℕ → ℝ → (Fin d → ℤ) := fun ℓ t => armCellIndex ℓ (xt t)
  have hcellset : ∀ ℓ z, {t | cell ℓ t = z} = xt ⁻¹' armDyadicCell ℓ z := by
    intro ℓ z
    ext t
    simp only [cell, mem_ofPred_eq, mem_preimage]
    exact (mem_armDyadicCell_iff ℓ (xt t) z).symm
  have hcellmeas : ∀ ℓ z, MeasurableSet {t | cell ℓ t = z} := by
    intro ℓ z
    rw [hcellset]
    exact hxt_meas (measurableSet_armDyadicCell ℓ z)
  -- the arm image is compact, so only finitely many cells are visited
  have himg : IsCompact (P '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨R, hR⟩ := exists_nat_coord_bound_of_isCompact himg
  have hvisfin : ∀ ℓ, {z | ∃ t ∈ Icc a b, cell ℓ t = z}.Finite := by
    intro ℓ
    obtain ⟨F, hF, -⟩ := cells_meeting_bounded_region ℓ R (P '' Icc 0 1) hR
    apply F.finite_toSet.subset
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hst⟩ := hxt_arm t ht
    exact (hF _).mpr ⟨xt t, ⟨s, hs, hst.symm⟩, mem_armDyadicCell_index ℓ (xt t)⟩
  let Sf : ℕ → Finset (Fin d → ℤ) := fun ℓ => (hvisfin ℓ).toFinset
  have hmemSf : ∀ ℓ, ∀ t ∈ Icc a b, cell ℓ t ∈ Sf ℓ := by
    intro ℓ t ht
    exact (hvisfin ℓ).mem_toFinset.mpr ⟨t, ht, rfl⟩
  -- fiber widths
  have hwidth : ∀ (k : S) z, z ∈ Sf k →
      (volume.restrict (Icc a b)) {t | cell k t = z} ≤ ENNReal.ofReal (rscale k) := by
    intro k z _
    rw [Measure.restrict_apply (hcellmeas k z)]
    have heq : {t | cell k t = z} ∩ Icc a b = {t ∈ Icc a b | xt t ∈ armDyadicCell k z} := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, cell]
      rw [mem_armDyadicCell_iff]
      exact and_comm
    rw [heq]
    exact armDyadicCell_signedLevelFiber_measure_le i k z hσ (Icc a b) xt hxt_coord
  -- the visited-cell charges
  have hcharge : ∀ k : S, ∑ z ∈ Sf k, l k z ≤ (J k : ℝ≥0∞) * D.len P 0 1 := by
    intro k
    have hk := k.2
    -- one witnessing level per visited cell
    have hwit : ∀ z : Sf k, ∃ t ∈ Icc a b, cell k t = z := fun z =>
      (hvisfin k).mem_toFinset.mp z.2
    choose tz htz hcz using hwit
    have hpar : ∀ z : Sf k, ∃ s ∈ Icc (0 : ℝ) 1, xt (tz z) = P s := fun z =>
      hxt_arm (tz z) (htz z)
    choose sz hsz hxsz using hpar
    have hin : ∀ z : Sf k, P (sz z) ∈ cbox (center k z) (inner k) := by
      intro z
      rw [← hxsz z]
      apply hcell k hk
      rw [mem_armDyadicCell_iff]
      exact hcz z
    have hout : ∀ z : Sf k, P 1 ∉ obox (center k z) (outer k) := by
      intro z hP1
      have h1 := hin z i
      have h2 := hP1 i
      have hc := hxt_coord (tz z) (htz z)
      rw [hxsz z] at hc
      have htb := (htz z).2
      have hbuf' := hbuf k hk
      have hio' := hio k hk
      have hd : |(P 1).ofLp i - (P (sz z)).ofLp i| < γ := by
        have := abs_sub_le ((P 1).ofLp i) ((center k z).ofLp i) ((P (sz z)).ofLp i)
        rw [abs_sub_comm ((center k z).ofLp i)] at this
        change |(P (sz z)).ofLp i - (center k z).ofLp i| ≤ inner k at h1
        change |(P 1).ofLp i - (center k z).ofLp i| < outer k at h2
        linarith
      rcases hσ with rfl | rfl
      · rw [abs_lt] at hd
        simp only [one_mul] at hend hc
        linarith [hd.2]
      · rw [abs_lt] at hd
        simp only [neg_one_mul] at hend hc
        linarith [hd.1]
    have hmain := sum_shellCharges_of_contacts_le (ι := Sf k) D P hcurve hlen hcont
      (fun z => center k z) (fun _ => inner k) (fun _ => outer k) sz
      (fun _ => hio k hk) hsz hin hout (fun z => l k z)
      (fun z s t hs hst ht h1 h2 h3 => hlower k hk z s t hs hst ht h1 h2 h3) (J k)
      (fun y => by
        have := hmult k hk (Sf k) y
        rwa [← Finset.sum_coe_sort (Sf k)] at this)
    rw [← Finset.sum_coe_sort (Sf k)]
    exact hmain
  -- the averaging selects a level whose section point has at most the average budget
  obtain ⟨t, ht, hbudget⟩ := coordinate_budget_averaging hab (fun k : S => Sf k)
    (fun k : S => cell k) (fun k : S => U k) (fun k : S => l k)
    (fun k : S => ENNReal.ofReal (rscale k)) (fun k : S => A k) (fun k : S => (J k : ℝ≥0∞))
    (D.len P 0 1) (fun k z _ => hcellmeas k z) hwidth (fun k z _ => hupper k k.2 z) hcharge
  obtain ⟨s, hs, hst⟩ := hxt_arm t ht
  refine ⟨s, hs, by rw [← hst, hxt_coord t ht]; exact ht, le_trans (le_of_eq ?_) hbudget⟩
  apply tsum_congr
  intro k
  rw [armCellBudget_eq (hmemSf k t ht)]
  simp only [cell, hst]

end PositiveQMetric

#print axioms PositiveQMetric.coordinate_averaging_lemma
#print axioms PositiveQMetric.coordinate_averaging_point
