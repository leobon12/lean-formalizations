import PositiveQMetric.S05.ShellCharging
import PositiveQMetric.S05.InitialScales

/-!
# Integrating the level-set tail: the averaged barrier

SV-05.13, Lemma 5.4 and (5.10), paper text lines 1301–1333 (PDF pp. 24–25),
deterministic part. On the good-shell event (premise `ShellChargeBound` at
every late relative depth) and the initial-scale event of SV-05.12, every
buffered cheap arm (cost bound (5.7)) has, for every measurable section `s`
of its buffered coordinate interval `I`,
`|I|⁻¹ ∫_I Z_(m,n,z)(s(t)) dt ≤ ε m` for all large `m`.

The integration is a discretized layer cake: `f ≤ u₀ + ξ⁻¹ Σ_k 1{f > u₀+k/ξ}`
pointwise, so only finitely many level sets of finite measure are
integrated, and integrability is established first (bounded measurable
function on a finite interval). No typical-center or independence assertion
is used; the factor `exp(ξH_m(z))` cancels between charge and cheap cost.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- Pointwise discretization of a nonnegative value through level indicators. -/
theorem le_level_count {y u₀ xi : ℝ} (hxi : 0 < xi) {K : ℕ} (hK : y ≤ u₀ + K / xi) :
    y ≤ u₀ + (1 / xi) * ∑ k ∈ Finset.range K, (if u₀ + k / xi < y then (1 : ℝ) else 0) := by
  rcases le_or_gt y u₀ with h | h
  · have : 0 ≤ (1 / xi) * ∑ k ∈ Finset.range K, (if u₀ + k / xi < y then (1 : ℝ) else 0) := by
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
    linarith
  · set N := ⌈xi * (y - u₀)⌉₊ with hN
    have hNK : N ≤ K := by
      apply Nat.ceil_le.mpr
      have := (le_div_iff₀ hxi).mp (show y - u₀ ≤ K / xi by linarith)
      linarith
    have hsub : Finset.range N ⊆ (Finset.range K).filter fun k => u₀ + k / xi < y := by
      intro k hk
      have hk' : (k : ℝ) < xi * (y - u₀) := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hNK), ?_⟩
      have : (k : ℝ) / xi < y - u₀ := by rw [div_lt_iff₀ hxi]; linarith
      linarith
    have hcount : (N : ℝ) ≤ ∑ k ∈ Finset.range K, (if u₀ + k / xi < y then (1 : ℝ) else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast (Finset.card_range N) ▸ Finset.card_le_card hsub
    have hN' : xi * (y - u₀) ≤ N := Nat.le_ceil _
    have : y - u₀ ≤ (1 / xi) * N := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hxi]; linarith
    have h2 : (1 / xi) * (N : ℝ) ≤ (1 / xi) * ∑ k ∈ Finset.range K,
        (if u₀ + k / xi < y then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    linarith

/-- Discretized layer cake on an interval: if every level set satisfies
`|{t ∈ I : u < f t}| ≤ |I| A e^{β - ξu}` with `A ≥ 1`, `β ≥ 0`, then
`∫_I f ≤ |I| (β + log A + 2)/ξ`. -/
theorem integral_le_of_level_bounds {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t) {Bd : ℝ} (hfB : ∀ t ∈ Icc t₀ t₁, f t ≤ Bd)
    {xi A β : ℝ} (hxi : 0 < xi) (hA : 1 ≤ A) (hβ : 0 ≤ β)
    (hlevel : ∀ u : ℝ, 0 ≤ u →
      volume.real {t ∈ Icc t₀ t₁ | u < f t} ≤ (t₁ - t₀) * (A * Real.exp (β - xi * u))) :
    ∫ t in Icc t₀ t₁, f t ≤ (t₁ - t₀) * ((β + Real.log A + 2) / xi) := by
  set I := Icc t₀ t₁ with hI
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  set u₀ := (β + Real.log A) / xi with hu₀
  have hu₀0 : 0 ≤ u₀ := by positivity
  set K : ℕ := ⌈xi * (Bd - u₀)⌉₊ with hK
  set S : ℕ → Set ℝ := fun k => {t | u₀ + k / xi < f t} with hS
  have hSm : ∀ k, MeasurableSet (S k) := fun k => measurableSet_lt measurable_const hf
  set g : ℝ → ℝ := fun t => u₀ + (1 / xi) * ∑ k ∈ Finset.range K, (S k).indicator 1 t with hg
  have hpt : ∀ t ∈ I, f t ≤ g t := by
    intro t htI
    have hKb : f t ≤ u₀ + K / xi := by
      have h1 : xi * (Bd - u₀) ≤ K := Nat.le_ceil _
      have h2 : Bd - u₀ ≤ K / xi := by rw [le_div_iff₀ hxi]; linarith
      linarith [hfB t htI]
    have := le_level_count hxi hKb
    convert this using 3
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hS, Set.indicator, mem_ofPred_eq, Pi.one_apply]
  have hIfin : volume I ≠ ∞ := by rw [hI]; exact measure_Icc_lt_top.ne
  have hfint : IntegrableOn f I := by
    refine Measure.integrableOn_of_bounded hIfin hf.aestronglyMeasurable (M := max Bd 0) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]
    exact (hfB t ht).trans (le_max_left _ _)
  have hindint : ∀ k, IntegrableOn ((S k).indicator (1 : ℝ → ℝ)) I := fun k =>
    ((integrableOn_const (C := (1 : ℝ)) hIfin).indicator (hSm k))
  have hgint : IntegrableOn g I := by
    refine (integrableOn_const (C := u₀) hIfin).add ?_
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun k _ => hindint k
  have hmono := setIntegral_mono_on hfint hgint measurableSet_Icc hpt
  have hgval : ∫ t in I, g t = u₀ * (t₁ - t₀) +
      (1 / xi) * ∑ k ∈ Finset.range K, volume.real (S k ∩ I) := by
    have hc : Integrable (fun _ : ℝ => u₀) (volume.restrict I) :=
      integrableOn_const (C := u₀) hIfin
    have hs : Integrable (fun t => (1 / xi) * ∑ k ∈ Finset.range K, (S k).indicator 1 t)
        (volume.restrict I) :=
      (integrable_finsetSum _ fun k _ => hindint k).const_mul _
    rw [hg, integral_add hc hs, setIntegral_const, integral_const_mul,
      integral_finsetSum _ fun k _ => hindint k]
    congr 1
    · rw [smul_eq_mul, Real.volume_real_Icc_of_le ht, mul_comm]
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_indicator_one (hSm k), measureReal_restrict_apply (hSm k)]
  have hlev : ∀ k, volume.real (S k ∩ I) ≤ (t₁ - t₀) * Real.exp (-(k : ℝ)) := by
    intro k
    have hsets : S k ∩ I = {t ∈ Icc t₀ t₁ | u₀ + k / xi < f t} := by
      ext t; simp only [hS, mem_inter_iff, mem_ofPred_eq, hI]; tauto
    rw [hsets]
    refine (hlevel _ (by positivity)).trans (le_of_eq ?_)
    congr 1
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hA), ← Real.exp_add, hu₀]
    congr 1
    field_simp
    ring
  have hgeom : ∑ k ∈ Finset.range K, Real.exp (-(k : ℝ)) ≤ 2 := by
    have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hsum : ∑ k ∈ Finset.range K, Real.exp (-(k : ℝ)) =
        ∑ k ∈ Finset.range K, Real.exp (-1) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hsum]
    have hle : ∑ k ∈ Finset.range K, Real.exp (-1) ^ k ≤ (1 - Real.exp (-1))⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)
    refine hle.trans ?_
    have he : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc ∫ t in I, f t ≤ ∫ t in I, g t := hmono
    _ = u₀ * (t₁ - t₀) + (1 / xi) * ∑ k ∈ Finset.range K, volume.real (S k ∩ I) := hgval
    _ ≤ u₀ * (t₁ - t₀) + (1 / xi) * ((t₁ - t₀) * 2) := by
        gcongr
        calc ∑ k ∈ Finset.range K, volume.real (S k ∩ I)
            ≤ ∑ k ∈ Finset.range K, (t₁ - t₀) * Real.exp (-(k : ℝ)) :=
              Finset.sum_le_sum fun k _ => hlev k
          _ = (t₁ - t₀) * ∑ k ∈ Finset.range K, Real.exp (-(k : ℝ)) := by rw [Finset.mul_sum]
          _ ≤ (t₁ - t₀) * 2 := mul_le_mul_of_nonneg_left hgeom (by linarith)
    _ = (t₁ - t₀) * ((β + Real.log A + 2) / xi) := by
        rw [hu₀]; field_simp

/-- The discretized layer cake for an a.e.-measurable (Lebesgue-measurable)
function on the interval: it is replaced by a Borel modification clipped to
`[0, Bd]`, which has the same integral and the same level-set measures. -/
theorem integral_le_of_level_bounds_ae {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc t₀ t₁)))
    (hf0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ f t) {Bd : ℝ} (hfB : ∀ t ∈ Icc t₀ t₁, f t ≤ Bd)
    {xi A β : ℝ} (hxi : 0 < xi) (hA : 1 ≤ A) (hβ : 0 ≤ β)
    (hlevel : ∀ u : ℝ, 0 ≤ u →
      volume.real {t ∈ Icc t₀ t₁ | u < f t} ≤ (t₁ - t₀) * (A * Real.exp (β - xi * u))) :
    ∫ t in Icc t₀ t₁, f t ≤ (t₁ - t₀) * ((β + Real.log A + 2) / xi) := by
  set g : ℝ → ℝ := fun t => max 0 (min Bd (hf.mk f t)) with hg
  have hgm : Measurable g := measurable_const.max (measurable_const.min hf.measurable_mk)
  have hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g := by
    filter_upwards [hf.ae_eq_mk, ae_restrict_mem measurableSet_Icc] with t ht' htI
    simp only [hg, ← ht', min_eq_right (hfB t htI), max_eq_right (hf0 t htI)]
  have hfg' : ∀ᵐ t ∂volume, t ∈ Icc t₀ t₁ → f t = g t :=
    (ae_restrict_iff' measurableSet_Icc).mp hfg
  have hlevel_g : ∀ u : ℝ, 0 ≤ u →
      volume.real {t ∈ Icc t₀ t₁ | u < g t} ≤ (t₁ - t₀) * (A * Real.exp (β - xi * u)) := by
    intro u hu
    have hcongr : {t ∈ Icc t₀ t₁ | u < g t} =ᵐ[volume] {t ∈ Icc t₀ t₁ | u < f t} := by
      filter_upwards [hfg'] with t htt
      apply propext
      constructor
      · rintro ⟨htI, hlt⟩; exact ⟨htI, by rw [htt htI]; exact hlt⟩
      · rintro ⟨htI, hlt⟩; exact ⟨htI, by rw [← htt htI]; exact hlt⟩
    rw [measureReal_congr hcongr]
    exact hlevel u hu
  have hgB : ∀ t ∈ Icc t₀ t₁, g t ≤ max Bd 0 := fun t _ =>
    max_le (le_max_right _ _) ((min_le_left _ _).trans (le_max_left _ _))
  rw [integral_congr_ae hfg]
  exact integral_le_of_level_bounds ht hgm (fun t => le_max_left _ _) hgB hxi hA hβ hlevel_g

/-- The cheap-arm constant `A_L = max(1, C_* L/(1 - 2^{-(β₀-δ)}))`. -/
def cheapArmConst (Ncol cI L beta0 delta : ℝ) : ℝ :=
  max 1 (Ncol / cI * L / (1 - Real.exp (-(beta0 - delta) * Real.log 2)))

/-- **SV-05.13, deterministic per-arm bound.** On the good-shell premise at
every late relative depth `C₀ ≤ j ≤ n-m` and the initial-scale premise
(`|H_(m+j)(x) - H_m(z)| ≤ εm/4` for `j < C₀`), a buffered arm with the cheap
cost bound (5.7) satisfies, for every measurable section `s`,
`|I|⁻¹ ∫_I Z_(m,n,z)(s t) dt ≤ εm/4 + ((ζ + δ log 2) m + log A_L + 2)/ξ`. -/
theorem averaged_barrier_arm_bound {d : ℕ} (D : Space d → Space d → ℝ≥0∞)
    (Kc : Set (Space d)) {P : ℝ → Space d} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hPK : MapsTo P (Icc a b) Kc)
    (hfin : HigherDimLQGMetric.curveLengthWith D P a b ≠ ⊤) (i : Fin d)
    {m n C0 : ℕ} {t₀ t₁ cI bI : ℝ} (hcI : 0 < cI) (hI : cI * rscale m ≤ t₁ - t₀)
    (hbuf₁ : ∃ τ ∈ Icc a b, P τ i ≤ t₀ - bI * rscale m)
    (hbuf₂ : ∃ τ ∈ Icc a b, t₁ + bI * rscale m ≤ P τ i)
    (s : ℝ → Space d) (hsm : AEMeasurable s (volume.restrict (Icc t₀ t₁)))
    (hs : ∀ t ∈ Icc t₀ t₁, s t ∈ P '' Icc a b ∧ s t i = t)
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂)
    (hbuf : ∀ j : ℕ, C0 ≤ j → a₂ * rscale (m + j) < bI * rscale m)
    (H : ℕ → Space d → ℝ) (hHc : ∀ k, Continuous (H k)) (z : Space d)
    {xi Qa delta alpha Cn L zeta eps : ℝ} (hxi : 0 < xi) (halpha : 0 ≤ alpha)
    (hCn : 0 < Cn) (hL : 0 ≤ L) (hzeta : 0 ≤ zeta) (hdelta : 0 ≤ delta) (heps : 0 ≤ eps)
    (hdβ : delta < 1 + xi * alpha - xi * Qa)
    (hshell : ∀ j : ℕ, C0 ≤ j → j ≤ n - m → ShellChargeBound D Kc a₁ a₂ (m + j)
      (fun x => Cn * Real.exp (-(xi * Qa + delta) * ((m + j : ℕ) : ℝ) * Real.log 2) *
        Real.exp (xi * H (m + j) x)))
    (hinit : ∀ x ∈ P '' Icc a b, ∀ j < C0, |H (m + j) x - H m z| ≤ eps * m / 4)
    (hcheap : (HigherDimLQGMetric.curveLengthWith D P a b).toReal ≤
      L * Cn * Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m z) * Real.exp (zeta * m)) :
    (∫ t in Icc t₀ t₁, barrier alpha m n H z (s t)) / (t₁ - t₀) ≤
      eps * m / 4 + ((zeta + delta * Real.log 2) * m +
        Real.log (cheapArmConst (⌈2 * a₂⌉₊ + 2 : ℕ) cI L (1 + xi * alpha - xi * Qa) delta) + 2) / xi := by
  set beta0 := 1 + xi * alpha - xi * Qa with hbeta0
  set Ncol : ℕ := ⌈2 * a₂⌉₊ + 2 with hNcol
  set ρ := Real.exp (-(beta0 - delta) * Real.log 2) with hρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < (beta0 - delta) * Real.log 2 := mul_pos (by linarith) hlog2
    linarith)
  set AL := cheapArmConst Ncol cI L beta0 delta with hAL
  have hAL1 : 1 ≤ AL := le_max_left _ _
  set lenR := (HigherDimLQGMetric.curveLengthWith D P a b).toReal with hlenR
  have hIpos : 0 < t₁ - t₀ := lt_of_lt_of_le (by have := rscale_pos m; positivity) hI
  have ht : t₀ ≤ t₁ := by linarith
  -- the barrier along the section
  set Zs : ℝ → ℝ := fun t => barrier alpha m n H z (s t) with hZs
  have hZc : Continuous (fun x => barrier alpha m n H z x) := continuous_barrier alpha m n H hHc z
  have hZm : AEMeasurable Zs (volume.restrict (Icc t₀ t₁)) :=
    hZc.measurable.comp_aemeasurable hsm
  have hZ0 : ∀ t, 0 ≤ Zs t := fun t => barrier_nonneg alpha m n H z (s t)
  have hcomp : IsCompact (P '' Icc a b) := isCompact_Icc.image_of_continuousOn hP
  obtain ⟨Bd, hBd⟩ := (hcomp.image_of_continuousOn hZc.continuousOn).isBounded.bddAbove
  have hZB : ∀ t ∈ Icc t₀ t₁, Zs t ≤ Bd := fun t ht => hBd ⟨s t, (hs t ht).1, rfl⟩
  set f : ℝ → ℝ := fun t => max (Zs t - eps * m / 4) 0 with hf
  have hfm : AEMeasurable f (volume.restrict (Icc t₀ t₁)) :=
    (hZm.sub aemeasurable_const).max aemeasurable_const
  have hf0 : ∀ t, 0 ≤ f t := fun t => le_max_right _ _
  have hfB : ∀ t ∈ Icc t₀ t₁, f t ≤ max (Bd - eps * m / 4) 0 :=
    fun t ht => max_le_max (by linarith [hZB t ht]) le_rfl
  -- level sets
  have hlevel : ∀ u : ℝ, 0 ≤ u → volume.real {t ∈ Icc t₀ t₁ | u < f t} ≤
      (t₁ - t₀) * (AL * Real.exp ((zeta + delta * Real.log 2) * m - xi * u)) := by
    intro u hu
    set Ej : ℕ → Set ℝ := fun j =>
      {t ∈ Icc t₀ t₁ | alpha * j * Real.log 2 + u < H (m + j) (s t) - H m z} with hEj
    have hsub : {t ∈ Icc t₀ t₁ | u < f t} ⊆ ⋃ j ∈ Finset.Icc C0 (n - m), Ej j := by
      intro t ⟨htI, hft⟩
      have hft' : u + eps * m / 4 < Zs t := by
        have : 0 < f t := lt_of_le_of_lt hu hft
        have hfeq : f t = Zs t - eps * m / 4 := by
          rw [hf]; exact max_eq_left (by
            by_contra hneg; push Not at hneg
            have : f t = 0 := max_eq_right hneg.le
            linarith)
        linarith
      obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
        (fun j => max 0 (H (m + j) (s t) - H m z - alpha * j * Real.log 2))
      have hjeq' : Zs t = max 0 (H (m + j) (s t) - H m z - alpha * j * Real.log 2) := hjeq
      have hjn : j ≤ n - m := by have := Finset.mem_range.mp hj; omega
      have hterm : u + eps * m / 4 < H (m + j) (s t) - H m z - alpha * j * Real.log 2 := by
        rw [hjeq'] at hft'
        have hpos : 0 ≤ u + eps * m / 4 := by positivity
        exact (lt_max_iff.mp hft').resolve_left (not_lt.mpr hpos)
      have hjC : C0 ≤ j := by
        by_contra hlt
        push Not at hlt
        have h1 := hinit (s t) (hs t htI).1 j hlt
        have h2 : 0 ≤ alpha * j * Real.log 2 := by positivity
        have h3 := le_abs_self (H (m + j) (s t) - H m z)
        linarith
      simp only [mem_iUnion]
      have hem : 0 ≤ eps * m / 4 := by positivity
      exact ⟨j, Finset.mem_Icc.mpr ⟨hjC, hjn⟩, htI, by linarith⟩
    have hEbound : ∀ j ∈ Finset.Icc C0 (n - m), volume.real (Ej j) ≤
        (t₁ - t₀) * ((Ncol / cI) * (lenR / (Cn * Real.exp (-(xi * Qa) * m * Real.log 2 +
          xi * H m z))) * Real.exp (delta * m * Real.log 2 -
            (1 + xi * alpha - xi * Qa - delta) * j * Real.log 2 - xi * u)) := by
      intro j hj
      obtain ⟨hjC, hjn⟩ := Finset.mem_Icc.mp hj
      have hb := coordinate_high_set_bound D Kc hP hPK hfin i hcI hI hbuf₁ hbuf₂ s hs ha₁ ha₂
        (hbuf j hjC) H z (alpha := alpha) hxi.le hCn hu (hshell j hjC hjn)
      rw [div_le_iff₀ hIpos] at hb
      rw [mul_comm (t₁ - t₀)]
      exact hb
    have hΛ : lenR / (Cn * Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m z)) ≤
        L * Real.exp (zeta * m) := by
      rw [div_le_iff₀ (by positivity)]
      calc lenR ≤ L * Cn * Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m z) *
            Real.exp (zeta * m) := hcheap
        _ = L * Real.exp (zeta * m) *
            (Cn * Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m z)) := by ring
    have hgeo : ∑ j ∈ Finset.Icc C0 (n - m), ρ ^ j ≤ 1 / (1 - ρ) := by
      have hsubset : Finset.Icc C0 (n - m) ⊆ Finset.range (n - m + 1) := by
        intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun j _ _ => pow_nonneg hρ0.le j).trans ?_
      rw [one_div, ← tsum_geometric_of_lt_one hρ0.le hρ1]
      exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ (fun j _ => pow_nonneg hρ0.le j)
    calc volume.real {t ∈ Icc t₀ t₁ | u < f t}
        ≤ volume.real (⋃ j ∈ Finset.Icc C0 (n - m), Ej j) :=
          measureReal_mono hsub (ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _)
            (ENNReal.sum_lt_top.mpr fun j _ => lt_of_le_of_lt (measure_mono
              (fun t ht => ht.1)) measure_Icc_lt_top)))
      _ ≤ ∑ j ∈ Finset.Icc C0 (n - m), volume.real (Ej j) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.Icc C0 (n - m), (t₁ - t₀) * ((Ncol / cI) * (L * Real.exp (zeta * m)) *
            Real.exp (delta * m * Real.log 2 - xi * u) * ρ ^ j) := by
          refine Finset.sum_le_sum fun j hj => (hEbound j hj).trans ?_
          apply mul_le_mul_of_nonneg_left _ hIpos.le
          have hexp : Real.exp (delta * m * Real.log 2 -
              (1 + xi * alpha - xi * Qa - delta) * j * Real.log 2 - xi * u) =
              Real.exp (delta * m * Real.log 2 - xi * u) * ρ ^ j := by
            rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add, hbeta0]; congr 1; ring
          rw [hexp, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hΛ (by positivity)
      _ = (t₁ - t₀) * ((Ncol / cI) * L * Real.exp (zeta * m) *
            Real.exp (delta * m * Real.log 2 - xi * u)) * ∑ j ∈ Finset.Icc C0 (n - m), ρ ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ ≤ (t₁ - t₀) * ((Ncol / cI) * L * Real.exp (zeta * m) *
            Real.exp (delta * m * Real.log 2 - xi * u)) * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = (t₁ - t₀) * ((Ncol / cI * L / (1 - ρ)) *
            Real.exp ((zeta + delta * Real.log 2) * m - xi * u)) := by
          rw [show (zeta + delta * Real.log 2) * m - xi * u =
            zeta * m + (delta * m * Real.log 2 - xi * u) by ring, Real.exp_add]
          field_simp
      _ ≤ (t₁ - t₀) * (AL * Real.exp ((zeta + delta * Real.log 2) * m - xi * u)) := by
          apply mul_le_mul_of_nonneg_left _ hIpos.le
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hβ : 0 ≤ (zeta + delta * Real.log 2) * m := by positivity
  have hint := integral_le_of_level_bounds_ae ht hfm (fun t _ => hf0 t) hfB hxi hAL1 hβ hlevel
  -- integrate `Z ≤ εm/4 + f`
  have hIfin : volume (Icc t₀ t₁) ≠ ∞ := measure_Icc_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict (Icc t₀ t₁)) := isFiniteMeasure_restrict.mpr hIfin
  have hZint : IntegrableOn Zs (Icc t₀ t₁) := by
    refine Integrable.of_bound hZm.aestronglyMeasurable (max Bd 0) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 t)]
    exact (hZB t ht).trans (le_max_left _ _)
  have hfint : IntegrableOn f (Icc t₀ t₁) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (max (Bd - eps * m / 4) 0) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]
    exact hfB t ht
  have hcint : IntegrableOn (fun _ : ℝ => eps * m / 4) (Icc t₀ t₁) := integrableOn_const hIfin
  have hmono : ∫ t in Icc t₀ t₁, Zs t ≤ ∫ t in Icc t₀ t₁, (eps * m / 4 + f t) :=
    setIntegral_mono_on hZint (hcint.add hfint) measurableSet_Icc fun t _ => by
      have := le_max_left (Zs t - eps * m / 4) 0
      simp only [hf]; linarith
  rw [integral_add hcint hfint, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le ht] at hmono
  rw [div_le_iff₀ hIpos]
  change ∫ t in Icc t₀ t₁, Zs t ≤ _
  calc ∫ t in Icc t₀ t₁, Zs t
      ≤ (t₁ - t₀) * (eps * m / 4) + ∫ t in Icc t₀ t₁, f t := hmono
    _ ≤ (t₁ - t₀) * (eps * m / 4) + (t₁ - t₀) *
          (((zeta + delta * Real.log 2) * m + Real.log AL + 2) / xi) := by linarith [hint]
    _ = _ := by ring

/-- **SV-05.13, choice of slacks.** If `δ log 2 ≤ ξε/8` and `ζ ≤ ξε/8`, the
bound of `averaged_barrier_arm_bound` is at most `εm` for all `m ≥ M`, where
`M` depends only on the fixed constants (not on the cutoff, the arm, the
section or the sample). -/
theorem averaged_barrier_slack_le {xi eps delta zeta AL : ℝ} (hxi : 0 < xi) (heps : 0 < eps)
    (hδ : delta * Real.log 2 ≤ xi * eps / 8) (hζ : zeta ≤ xi * eps / 8) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      eps * m / 4 + ((zeta + delta * Real.log 2) * m + Real.log AL + 2) / xi ≤ eps * m := by
  refine ⟨⌈4 * (|Real.log AL| + 2) / (xi * eps)⌉₊, fun m hm => ?_⟩
  have hm' : 4 * (|Real.log AL| + 2) / (xi * eps) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have h1 : 4 * (|Real.log AL| + 2) ≤ xi * eps * m := by
    rw [div_le_iff₀ (by positivity)] at hm'; linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : (zeta + delta * Real.log 2) * m ≤ xi * eps / 4 * m := by nlinarith
  have h3 := le_abs_self (Real.log AL)
  have h4 : 0 ≤ xi * eps * m := by positivity
  have key : ((zeta + delta * Real.log 2) * m + Real.log AL + 2) / xi ≤ 3 * eps * m / 4 := by
    rw [div_le_iff₀ hxi]; linarith
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.le_level_count
#print axioms PositiveQMetric.integral_le_of_level_bounds
#print axioms PositiveQMetric.averaged_barrier_arm_bound
#print axioms PositiveQMetric.averaged_barrier_slack_le
#print axioms PositiveQMetric.integral_le_of_level_bounds_ae
