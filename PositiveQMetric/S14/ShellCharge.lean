import PositiveQMetric.S14.Geometry
import PositiveQMetric.S14.FirstHit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # SV-14.7: literal bounded-overlap shell charging

Lemma 13.5, display (13.4), paper text lines 2956–2969 (pp. 55–56).
Shell visits are intervals in the original arclength parameter. Their spatial
images need not be disjoint. The lower-charge assumption concerns every actual
rectifiable crossing of the closed shell.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
attribute [local instance] Measure.Subtype.measureSpace

namespace PositiveQMetric.S14

/-- A spacing-`ρ` mesh has at most `5^d` centers within sup distance `2ρ`
of any point, even when the centers under consideration form an arbitrary
finite subfamily. This includes boundary contacts. -/
theorem card_centers_near_le {d : ℕ} (z x : Fin d → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (s : Finset (Fin d → ℤ)) :
    (s.filter (fun k => ‖x - meshCenter z ρ k‖ ≤ 2 * ρ)).card ≤ 5 ^ d := by
  classical
  let q : Fin d → ℝ := fun i => (x i - z i) / ρ - 1 / 2
  let box := Fintype.piFinset (fun i => Finset.Icc (⌊q i⌋ - 2) (⌊q i⌋ + 2))
  have hsub : s.filter (fun k => ‖x - meshCenter z ρ k‖ ≤ 2 * ρ) ⊆ box := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := (norm_le_pi_norm (x - meshCenter z ρ k) i).trans
      (Finset.mem_filter.mp hk).2
    simp only [Pi.sub_apply, meshCenter, Real.norm_eq_abs, abs_le] at hi
    have hdivlo : q i - 2 ≤ (k i : ℝ) := by
      dsimp [q]
      have hx : x i - z i ≤ ((k i : ℝ) + 5 / 2) * ρ := by nlinarith [hi.2]
      have hx' := (div_le_iff₀ hρ).mpr hx
      linarith
    have hdivhi : (k i : ℝ) ≤ q i + 2 := by
      dsimp [q]
      have hx : ((k i : ℝ) - 3 / 2) * ρ ≤ x i - z i := by nlinarith [hi.1]
      have hx' := (le_div_iff₀ hρ).mpr hx
      linarith
    have hlo : (⌊q i⌋ : ℝ) - 2 ≤ (k i : ℝ) :=
      (sub_le_sub_right (Int.floor_le (q i)) 2).trans hdivlo
    have hhi : (k i : ℝ) < (⌊q i⌋ : ℝ) + 3 := by
      linarith [Int.lt_floor_add_one (q i)]
    simp only [Finset.mem_Icc]
    constructor
    · exact_mod_cast hlo
    · have : k i < ⌊q i⌋ + 3 := by exact_mod_cast hhi
      omega
  have hcard : box.card = 5 ^ d := by
    dsimp [box]
    rw [Fintype.card_piFinset]
    have hfive (i : Fin d) : (Finset.Icc (⌊q i⌋ - 2) (⌊q i⌋ + 2)).card = 5 := by
      rw [Int.card_Icc]
      have he : ⌊q i⌋ + 2 + 1 - (⌊q i⌋ - 2) = 5 := by omega
      rw [he]
      rfl
    simp only [hfive, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- A continuous path from inside the inner cube to outside the outer cube
has a genuine first outer hit followed backwards by a last inner hit. -/
theorem exists_shell_visit {f : ℝ → ℝ} {s T ρ : ℝ}
    (hsT : s ≤ T) (hρ : 0 < ρ) (hf : ContinuousOn f (Icc s T))
    (hs : f s ≤ ρ / 2) (hT : 2 * ρ < f T) :
    ∃ β α : ℝ, s ≤ β ∧ β < α ∧ α ≤ T ∧ f β = ρ ∧ f α = 2 * ρ ∧
      ∀ t ∈ Icc β α, ρ ≤ f t ∧ f t ≤ 2 * ρ := by
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc hsT hf
    (show 2 * ρ ∈ Icc (f s) (f T) by constructor <;> linarith)
  obtain ⟨α, hα, hfα, hfirst⟩ := LQGMetric.MetricGeometry.exists_first_hit hf
    (isClosed_singleton (x := 2 * ρ)) ⟨a, ha, hfa⟩
  simp only [mem_singleton_iff] at hfα hfirst
  have hupper : ∀ t ∈ Icc s α, f t ≤ 2 * ρ := by
    intro t ht
    by_contra hn
    have hft : 2 * ρ < f t := lt_of_not_ge hn
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.1
      (hf.mono (Icc_subset_Icc le_rfl (ht.2.trans hα.2)))
      (show 2 * ρ ∈ Icc (f s) (f t) by constructor <;> linarith)
    have htne : t ≠ α := by intro he; subst t; linarith
    exact hfirst u ⟨hu.1, hu.2.trans_lt (lt_of_le_of_ne ht.2 htne)⟩ hfu
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc hα.1
    (hf.mono (Icc_subset_Icc le_rfl hα.2))
    (show ρ ∈ Icc (f s) (f α) by constructor <;> linarith)
  let K := Icc s α ∩ f ⁻¹' {ρ}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((hf.mono (Icc_subset_Icc le_rfl hα.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left
  have hKne : K.Nonempty := ⟨b, hb, hfb⟩
  obtain ⟨hβ, hfβ⟩ := hK.sSup_mem hKne
  simp only [mem_preimage, mem_singleton_iff] at hfβ
  have hβα : sSup K < α := by
    refine lt_of_le_of_ne hβ.2 ?_
    intro he
    rw [he, hfα] at hfβ
    linarith
  refine ⟨sSup K, α, hβ.1, hβα, hα.2, hfβ, hfα, ?_⟩
  intro t ht
  refine ⟨?_, hupper t ⟨hβ.1.trans ht.1, ht.2⟩⟩
  by_contra hn
  have hft : f t < ρ := lt_of_not_ge hn
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.2
    (hf.mono (Icc_subset_Icc (hβ.1.trans ht.1) hα.2))
    (show ρ ∈ Icc (f t) (f α) by constructor <;> linarith)
  have hut : t < u := by
    refine lt_of_le_of_ne hu.1 ?_
    intro he
    rw [← he] at hfu
    linarith
  have huK : u ∈ K := ⟨⟨(hβ.1.trans ht.1).trans hu.1, hu.2⟩, hfu⟩
  exact (not_lt_of_ge (le_csSup hK.bddAbove huK)) (ht.1.trans_lt hut)

/-- A finite collection of time intervals in `[0,T]` with overlap at most
`J` has sum of durations at most `J*T`. -/
theorem sum_interval_lengths_le {ι : Type*} (s : Finset ι) (β α : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (J : ℕ)
    (hinterval : ∀ k ∈ s, 0 ≤ β k ∧ β k ≤ α k ∧ α k ≤ T)
    (hoverlap : ∀ t, (s.filter (fun k => t ∈ Icc (β k) (α k))).card ≤ J) :
    ∑ k ∈ s, (α k - β k) ≤ (J : ℝ) * T := by
  classical
  have hm (k : ι) : Measurable ((Icc (β k) (α k)).indicator
      (fun _ : ℝ => (1 : ℝ≥0∞))) := measurable_const.indicator measurableSet_Icc
  have hpoint (t : ℝ) :
      (∑ k ∈ s, (Icc (β k) (α k)).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t) ≤
        (Icc 0 T).indicator (fun _ : ℝ => (J : ℝ≥0∞)) t := by
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · rw [indicator_of_mem ht]
      simpa only [indicator, mem_Icc, Pi.one_apply, Finset.sum_boole] using
        (show ((s.filter (fun k => t ∈ Icc (β k) (α k))).card : ℝ≥0∞) ≤ J by
          exact_mod_cast hoverlap t)
    · rw [indicator_of_notMem ht]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro k hk
      apply indicator_of_notMem
      intro hk'
      exact ht ⟨(hinterval k hk).1.trans hk'.1,
        hk'.2.trans (hinterval k hk).2.2⟩
  have hbound := lintegral_mono (μ := volume) hpoint
  rw [lintegral_finsetSum s (fun k _ => hm k)] at hbound
  simp only [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    sub_zero, one_mul] at hbound
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => sub_nonneg.mpr (hinterval k hk).2.1),
    ← ENNReal.ofReal_natCast J, ← ENNReal.ofReal_mul (Nat.cast_nonneg J)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg J) hT)).mp hbound

/-- Finite mesh support for contacts in a bounded cube. -/
theorem cellIndex_mem_cube_box {d : ℕ} (z x : Fin d → ℝ) {ρ R : ℝ}
    (hρ : 0 < ρ) (hx : ‖x - z‖ ≤ R) :
    cellIndex z ρ x ∈ Fintype.piFinset
      (fun _ : Fin d => Finset.Icc ⌊-R / ρ⌋ ⌊R / ρ⌋) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (norm_le_pi_norm (x - z) i).trans hx
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hi
  simp only [Finset.mem_Icc, cellIndex]
  exact ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hρ).mpr hi.1),
    Int.floor_mono ((div_le_div_iff_of_pos_right hρ).mpr hi.2)⟩

/-- The half-open cell fiber of a measurable signed-coordinate section is
Borel and has level measure at most `ρ`. -/
theorem cellIndex_section {d : ℕ} {l u e ρ : ℝ} {j : Fin d}
    {x : Icc l u → Fin d → ℝ} (hx : Measurable x) (z : Fin d → ℝ)
    (hρ : 0 < ρ) (he : e = 1 ∨ e = -1)
    (hcoord : ∀ a, e * (x a j - z j) = a) (k : Fin d → ℤ) :
    MeasurableSet {a | cellIndex z ρ (x a) = k} ∧
      volume {a | cellIndex z ρ (x a) = k} ≤ ENNReal.ofReal ρ := by
  have hset : {a | cellIndex z ρ (x a) = k} = {a | ∀ i,
      z i + ρ * (k i : ℝ) ≤ x a i ∧ x a i < z i + ρ * ((k i : ℝ) + 1)} := by
    ext a
    constructor
    · intro ha
      change cellIndex z ρ (x a) = k at ha
      change ∀ i, _
      rw [← ha]
      exact cellIndex_spec z hρ (x a)
    · exact fun ha => cellIndex_unique z hρ (x a) k ha
  rw [hset]
  exact coordinate_cell_section hx z he hcoord ρ k

/-- Finite fiber integration used by (13.4). The lower-charge sum `C` is
supplied by time-overlap counting in the geometric theorem below. -/
theorem lintegral_finite_fibers_le {A ι : Type*} [MeasurableSpace A]
    (μ : Measure A) (s : Finset ι) (k : A → ι) (U L : ι → ℝ)
    {ρ B C : ℝ} (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hs : ∀ a, k a ∈ s)
    (hfiber : ∀ i ∈ s, MeasurableSet {a | k a = i} ∧ μ {a | k a = i} ≤ ENNReal.ofReal ρ)
    (hU : ∀ i ∈ s, 0 ≤ U i) (hcharge : ∀ i ∈ s, U i ≤ B * L i)
    (hsum : ∑ i ∈ s, L i ≤ C) :
    ∫⁻ a, ENNReal.ofReal (U (k a)) ∂μ ≤ ENNReal.ofReal (ρ * B * C) := by
  classical
  have hrepr (a : A) : ENNReal.ofReal (U (k a)) =
      ∑ i ∈ s, {a | k a = i}.indicator (fun _ => ENNReal.ofReal (U i)) a := by
    rw [Finset.sum_eq_single (k a)]
    · simp
    · intro i hi hne
      simp only [indicator, mem_ofPred_eq, ite_eq_right (Ne.symm hne)]
    · exact fun hn => (hn (hs a)).elim
  simp_rw [hrepr]
  rw [lintegral_finsetSum s (fun i hi => measurable_const.indicator (hfiber i hi).1)]
  have hsumU : ∑ i ∈ s, U i ≤ B * C := by
    calc
      _ ≤ ∑ i ∈ s, B * L i := Finset.sum_le_sum hcharge
      _ = B * ∑ i ∈ s, L i := (Finset.mul_sum s (fun i => L i) B).symm
      _ ≤ B * C := mul_le_mul_of_nonneg_left hsum hB
  calc
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (U i) * ENNReal.ofReal ρ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [lintegral_indicator_const (hfiber i hi).1]
      gcongr
      exact (hfiber i hi).2
    _ = ENNReal.ofReal ρ * ENNReal.ofReal (∑ i ∈ s, U i) := by
      rw [ENNReal.ofReal_sum_of_nonneg hU, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _
    _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (B * C) :=
      by gcongr
    _ = ENNReal.ofReal (ρ * B * C) := by
      rw [← ENNReal.ofReal_mul hρ, mul_assoc]

/-- SV-14.7 / (13.4): the charge integral along any actual signed-coordinate
section of an arclength-parametrized arm is bounded by `5^d ρ B T`.

The hypotheses give the literal curve, its own arclength, and the universal
lower bound for rectifiable shell crossings. The proof constructs all shell
visits and proves their bounded overlap; neither is an input hypothesis.
The subtype integral is Lebesgue integration on `[5r/4,7r/4]`. -/
theorem integral_cell_charge_le_of_section {d : ℕ}
    (D : ExtMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r ρ B : ℝ}
    (arm : RectArm D z r) (_hr : 0 < r) (hρ : 0 < ρ) (hsmall : ρ ≤ r / 32)
    (hB : 0 ≤ B) (U L : (Fin d → ℝ) → ℝ)
    (hU : ∀ k, 0 ≤ U (meshCenter z ρ k))
    (hcharge : ∀ k, U (meshCenter z ρ k) ≤ B * L (meshCenter z ρ k))
    (hlower : ∀ (k : Fin d → ℤ) (P : ℝ → Fin d → ℝ) (a b : ℝ),
      D.IsCurve P a b → ContinuousOn P (Icc a b) →
      D.len P a b < ∞ → ‖P a - meshCenter z ρ k‖ = ρ →
      ‖P b - meshCenter z ρ k‖ = 2 * ρ →
      MapsTo P (Icc a b) (testBand (meshCenter z ρ k) ρ) →
      ENNReal.ofReal (L (meshCenter z ρ k)) ≤ D.len P a b)
    (harc : ∀ a ∈ Icc (0 : ℝ) arm.duration, ∀ b ∈ Icc (0 : ℝ) arm.duration,
      a ≤ b → D.len arm.curve a b = ENNReal.ofReal (b - a))
    (j : Fin d) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hend : e * (arm.curve arm.duration j - z j) = 2 * r)
    (τ : Icc (5*r/4) (7*r/4) → ℝ)
    (hτ : ∀ a, τ a ∈ Icc 0 arm.duration ∧ e * (arm.curve (τ a) j - z j) = a)
    (hx : Measurable (fun a => arm.curve (τ a))) :
    ∫⁻ a : Icc (5*r/4) (7*r/4),
      ENNReal.ofReal (U (cellCenter z ρ (arm.curve (τ a)))) ≤
        ENNReal.ofReal ((5 : ℝ)^d * ρ * B * arm.duration) := by
  classical
  let k : Icc (5*r/4) (7*r/4) → Fin d → ℤ :=
    fun a => cellIndex z ρ (arm.curve (τ a))
  let box := Fintype.piFinset
    (fun _ : Fin d => Finset.Icc ⌊-(2*r) / ρ⌋ ⌊(2*r) / ρ⌋)
  let s := box.filter (fun i => ∃ a, k a = i)
  have hks (a : Icc (5*r/4) (7*r/4)) : k a ∈ s := by
    apply Finset.mem_filter.mpr
    exact ⟨cellIndex_mem_cube_box z (arm.curve (τ a)) hρ
      (arm.contained (hτ a).1).2, a, rfl⟩
  have hex (i : Fin d → ℤ) : ∃ β α : ℝ, i ∈ s →
      0 ≤ β ∧ β < α ∧ α ≤ arm.duration ∧
      ‖arm.curve β - meshCenter z ρ i‖ = ρ ∧
      ‖arm.curve α - meshCenter z ρ i‖ = 2 * ρ ∧
      ∀ t ∈ Icc β α, ρ ≤ ‖arm.curve t - meshCenter z ρ i‖ ∧
        ‖arm.curve t - meshCenter z ρ i‖ ≤ 2 * ρ := by
    by_cases hi : i ∈ s
    · obtain ⟨a, hai⟩ := (Finset.mem_filter.mp hi).2
      have hcenter : ‖arm.curve (τ a) - meshCenter z ρ i‖ ≤ ρ / 2 := by
        rw [← hai]
        exact cellCenter_dist_le z hρ _
      have hgap : r / 4 ≤ ‖arm.curve arm.duration - arm.curve (τ a)‖ := by
        have hc := (hτ a).2
        have hlevel := a.property.2
        have habs : e * (arm.curve arm.duration j - arm.curve (τ a) j) ≤
            |arm.curve arm.duration j - arm.curve (τ a) j| := by
          rcases he with rfl | rfl
          · simpa using le_abs_self (arm.curve arm.duration j - arm.curve (τ a) j)
          · simpa using neg_le_abs (arm.curve arm.duration j - arm.curve (τ a) j)
        have hnorm := norm_le_pi_norm (arm.curve arm.duration - arm.curve (τ a)) j
        simp only [Pi.sub_apply, Real.norm_eq_abs] at hnorm
        nlinarith
      have hout : 2 * ρ < ‖arm.curve arm.duration - meshCenter z ρ i‖ := by
        have htri := dist_triangle (arm.curve arm.duration) (meshCenter z ρ i)
          (arm.curve (τ a))
        simp only [dist_eq_norm] at htri
        rw [norm_sub_rev (meshCenter z ρ i)] at htri
        linarith
      have hcont : ContinuousOn (fun t => ‖arm.curve t - meshCenter z ρ i‖)
          (Icc (τ a) arm.duration) :=
        (arm.euclidean_continuous.mono
          (Icc_subset_Icc (hτ a).1.1 le_rfl)).sub continuousOn_const |>.norm
      obtain ⟨β, α, hβ, hβα, hα, hfβ, hfα, hstay⟩ :=
        exists_shell_visit (hτ a).1.2 hρ hcont hcenter hout
      exact ⟨β, α, fun _ => ⟨(hτ a).1.1.trans hβ, hβα, hα, hfβ, hfα, hstay⟩⟩
    · exact ⟨0, 0, fun h => (hi h).elim⟩
  choose β α hvisit using hex
  have hinterval (i) (hi : i ∈ s) :
      0 ≤ β i ∧ β i ≤ α i ∧ α i ≤ arm.duration :=
    ⟨(hvisit i hi).1, (hvisit i hi).2.1.le, (hvisit i hi).2.2.1⟩
  have hoverlap (t : ℝ) :
      (s.filter (fun i => t ∈ Icc (β i) (α i))).card ≤ 5 ^ d := by
    apply (Finset.card_le_card (show
      s.filter (fun i => t ∈ Icc (β i) (α i)) ⊆
      s.filter (fun i => ‖arm.curve t - meshCenter z ρ i‖ ≤ 2 * ρ) from ?_)).trans
      (card_centers_near_le z (arm.curve t) hρ s)
    intro i hi
    obtain ⟨his, hit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨his, ((hvisit i his).2.2.2.2.2 t hit).2⟩
  have htime := sum_interval_lengths_le s β α arm.duration_pos.le (5 ^ d)
    hinterval hoverlap
  have hsumL : ∑ i ∈ s, L (meshCenter z ρ i) ≤ (5 : ℝ)^d * arm.duration := by
    calc
      _ ≤ ∑ i ∈ s, (α i - β i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hv := hvisit i hi
        have hβ := hinterval i hi
        have hsub : Icc (β i) (α i) ⊆ Icc (0 : ℝ) arm.duration :=
          Icc_subset_Icc hβ.1 hβ.2.2
        have hlen := harc (β i) ⟨hβ.1, hβ.2.1.trans hβ.2.2⟩
          (α i) ⟨hβ.1.trans hβ.2.1, hβ.2.2⟩ hβ.2.1
        have hlow := hlower i arm.curve (β i) (α i)
          ⟨hβ.2.1, arm.metric_curve.2.mono hsub⟩
          (arm.euclidean_continuous.mono hsub)
          (by rw [hlen]; exact ENNReal.ofReal_lt_top)
          hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2
        rw [hlen] at hlow
        exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hβ.2.1)).mp hlow
      _ ≤ _ := by exact_mod_cast htime
  have hfinal := lintegral_finite_fibers_le
    (volume : Measure (Icc (5*r/4) (7*r/4))) s k
    (fun i => U (meshCenter z ρ i)) (fun i => L (meshCenter z ρ i))
    hρ.le hB hks
    (fun i _ => cellIndex_section hx z hρ he (fun a => (hτ a).2) i)
    (fun i _ => hU i) (fun i _ => hcharge i) hsumL
  convert hfinal using 1
  · rfl
  · congr 1
    ring

/-- Arbitrary numerical charges of the selected mesh cells are measurable.
The charge function itself need not satisfy a regularity assumption. -/
theorem measurable_cell_charge_of_section {d : ℕ} {l u e ρ : ℝ} {j : Fin d}
    {x : Icc l u → Fin d → ℝ} (hx : Measurable x) (z : Fin d → ℝ)
    (hρ : 0 < ρ) (he : e = 1 ∨ e = -1)
    (hcoord : ∀ a, e * (x a j - z j) = a) (U : (Fin d → ℝ) → ℝ) :
    Measurable (fun a => U (cellCenter z ρ (x a))) := by
  have hk : Measurable (fun a => cellIndex z ρ (x a)) :=
    measurable_to_countable' (fun k => (cellIndex_section hx z hρ he hcoord k).1)
  exact (measurable_of_countable (fun k => U (meshCenter z ρ k))).comp hk

/-- SV-14.6–7, Lemma 13.5 / (13.4), with the first-hit section selected
inside the theorem. It consists of actual contacts, is monotone and Borel,
and satisfies the bounded-overlap estimate. All constants are explicit. -/
theorem exists_firstHit_cell_charge_bound {d : ℕ} (hd : 0 < d)
    (D : ExtMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r ρ B : ℝ}
    (arm : RectArm D z r) (hr : 0 < r) (hρ : 0 < ρ) (hsmall : ρ ≤ r / 32)
    (hB : 0 ≤ B) (U L : (Fin d → ℝ) → ℝ)
    (hU : ∀ k, 0 ≤ U (meshCenter z ρ k))
    (hcharge : ∀ k, U (meshCenter z ρ k) ≤ B * L (meshCenter z ρ k))
    (hlower : ∀ (k : Fin d → ℤ) (P : ℝ → Fin d → ℝ) (a b : ℝ),
      D.IsCurve P a b → ContinuousOn P (Icc a b) →
      D.len P a b < ∞ → ‖P a - meshCenter z ρ k‖ = ρ →
      ‖P b - meshCenter z ρ k‖ = 2 * ρ →
      MapsTo P (Icc a b) (testBand (meshCenter z ρ k) ρ) →
      ENNReal.ofReal (L (meshCenter z ρ k)) ≤ D.len P a b)
    (harc : ∀ a ∈ Icc (0 : ℝ) arm.duration, ∀ b ∈ Icc (0 : ℝ) arm.duration,
      a ≤ b → D.len arm.curve a b = ENNReal.ofReal (b - a)) :
    ∃ j : Fin d, ∃ e : ℝ, ∃ τ : Icc (5*r/4) (7*r/4) → ℝ,
      (e = 1 ∨ e = -1) ∧ Monotone τ ∧ Measurable τ ∧
      (∀ a, τ a ∈ Icc 0 arm.duration ∧ e * (arm.curve (τ a) j - z j) = a ∧
        ∀ t ∈ Ico 0 (τ a), e * (arm.curve t j - z j) ≠ a) ∧
      Measurable (fun a => U (cellCenter z ρ (arm.curve (τ a)))) ∧
      (∫⁻ a : Icc (5*r/4) (7*r/4),
        ENNReal.ofReal (U (cellCenter z ρ (arm.curve (τ a))))) ≤
        ENNReal.ofReal ((5 : ℝ)^d * ρ * B * arm.duration) := by
  obtain ⟨j, e, τ, he, hstart, hend, hmono, hmeas, hτ, hx, _⟩ :=
    exists_coordinate_firstHit_section hd hr arm.duration_pos arm.euclidean_continuous
      arm.inner arm.outer
  have hend' : e * (arm.curve arm.duration j - z j) = 2 * r := by
    have hnorm := norm_le_pi_norm (arm.curve arm.duration - z) j
    simp only [Pi.sub_apply, Real.norm_eq_abs, arm.outer] at hnorm
    have hsign : e * (arm.curve arm.duration j - z j) ≤
        |arm.curve arm.duration j - z j| := by
      rcases he with rfl | rfl
      · simpa using le_abs_self (arm.curve arm.duration j - z j)
      · simpa using neg_le_abs (arm.curve arm.duration j - z j)
    linarith
  refine ⟨j, e, τ, he, hmono, hmeas, hτ, ?_, ?_⟩
  · exact measurable_cell_charge_of_section hx z hρ he (fun a => (hτ a).2.1) U
  · exact integral_cell_charge_le_of_section D arm hr hρ hsmall hB U L hU hcharge
      hlower harc j e he hend' τ (fun a => ⟨(hτ a).1, (hτ a).2.1⟩) hx

#print axioms card_centers_near_le
#print axioms exists_shell_visit
#print axioms sum_interval_lengths_le
#print axioms integral_cell_charge_le_of_section
#print axioms measurable_cell_charge_of_section
#print axioms exists_firstHit_cell_charge_bound

end PositiveQMetric.S14
