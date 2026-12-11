import PositiveQMetric.S05.ShellCharging
import PositiveQMetric.S06.GraphPath
import PositiveQMetric.S06.LFPPPathBridge
import PositiveQMetric.S05.PathCosts
import PositiveQMetric.S05.B_Discharges
import PositiveQMetric.S09.BarrierTail

/-!
# T09-2ii (3): the per-depth level charge along a crossing of the core (SV-09.3, second half)

* `t092ii_high_set_count`: §5's counting estimate `coordinate_high_set_count` (`S05/ShellCharging.lean`,
  same proof) with the two-sided buffer `t₀ - buf`, `t₁ + buf` replaced by the one-sided
  `∀ t ∈ [t₀,t₁], ∃ τ, buf ≤ |P τ i - t|`. A core whose projection is exactly the window has no
  two-sided buffer; a path between its two extreme points has the one-sided one with `buf = r`.
* `t092ii_level_fraction`: at a depth `k` with the shell charge `C 2^{-(ξQ+δ)k} e^{ξH_k(x)}` for the
  `D`-metric, the section's level set `{t : v < H_k(s t) - αk log 2}` has measure at most
  `N_col (len/C) 2^{-γk} e^{-ξv}`, `γ = 1 + ξα - ξQ - δ`.
* `t092ii_core_path`: a section of the window `Ioo (c-r) (c+r)` along one path inside a connected
  polygonal core whose projection covers the window, whose `D_N`-length is at most the core's mass.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- **The one-sided-buffer counting estimate.** -/
theorem t092ii_high_set_count {d : ℕ} (D : Space d → Space d → ℝ≥0∞)
    {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) (i : Fin d)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {buf : ℝ}
    (hfar : ∀ t ∈ Icc t₀ t₁, ∃ τ ∈ Icc a b, buf ≤ |P τ i - t|)
    (s : ℝ → Space d) (hs : ∀ t ∈ Icc t₀ t₁, s t ∈ P '' Icc a b ∧ s t i = t)
    {a₁ a₂ h : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂) (hh : 0 < h) (hbuf : a₂ * h < buf)
    (f : Space d → ℝ) (thr q : ℝ) (hq : 0 ≤ q)
    (hcharge : ∀ x ∈ P '' Icc a b, thr < f x → ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      MapsTo P (Icc u v) (cbox x (a₂ * h)) →
      ((P u ∈ cbox x (a₁ * h) ∧ P v ∉ obox x (a₂ * h)) ∨
        (P v ∈ cbox x (a₁ * h) ∧ P u ∉ obox x (a₂ * h))) →
      ENNReal.ofReal q ≤ HigherDimLQGMetric.curveLengthWith D P u v) :
    ENNReal.ofReal (volume.real {t ∈ Icc t₀ t₁ | thr < f (s t)} * q) ≤
      ENNReal.ofReal (((⌈2 * a₂⌉₊ + 2 : ℕ) : ℝ) * h) *
        HigherDimLQGMetric.curveLengthWith D P a b := by
  classical
  set Ncol : ℕ := ⌈2 * a₂⌉₊ + 2 with hNcol
  have hNcol0 : 0 < Ncol := by omega
  set E := {t ∈ Icc t₀ t₁ | thr < f (s t)} with hE
  set Q : ℕ := ⌈(t₁ - t₀) / h⌉₊ with hQ
  let bin : ℕ → Set ℝ := fun k => Icc (t₀ + k * h) (t₀ + (k + 1) * h)
  let Occ : Finset ℕ := (Finset.range (Q + 1)).filter fun k => (E ∩ bin k).Nonempty
  -- E is covered by the occupied bins
  have hcover : E ⊆ ⋃ k ∈ Occ, bin k := by
    intro t htE
    have ht0 : 0 ≤ (t - t₀) / h := div_nonneg (by linarith [htE.1.1]) hh.le
    set k := ⌊(t - t₀) / h⌋₊ with hk
    have hk1 := Nat.floor_le ht0
    have hk2 := Nat.lt_floor_add_one ((t - t₀) / h)
    have htk : t ∈ bin k := by
      constructor
      · have := (le_div_iff₀ hh).mp hk1; linarith
      · have := (div_lt_iff₀ hh).mp hk2; push_cast; linarith
    have hkQ : k < Q + 1 := by
      have h1 : (t - t₀) / h ≤ (t₁ - t₀) / h :=
        div_le_div_of_nonneg_right (by linarith [htE.1.2]) hh.le
      have h2 : (k : ℝ) ≤ Q := hk1.trans (h1.trans (Nat.le_ceil _))
      exact Nat.lt_succ_of_le (by exact_mod_cast h2)
    simp only [mem_iUnion]
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkQ, ⟨t, htE, htk⟩⟩, htk⟩
  have hvol : volume.real E ≤ Occ.card * h := by
    calc volume.real E ≤ volume.real (⋃ k ∈ Occ, bin k) :=
          measureReal_mono hcover (ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le Occ bin)
            (ENNReal.sum_lt_top.mpr fun k _ => measure_Icc_lt_top)))
      _ ≤ ∑ k ∈ Occ, volume.real (bin k) := measureReal_biUnion_finset_le _ _
      _ = ∑ k ∈ Occ, h := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [bin]
          rw [Real.volume_real_Icc_of_le (by nlinarith)]
          ring
      _ = Occ.card * h := by rw [Finset.sum_const, nsmul_eq_mul]
  -- representatives and their charged intervals
  have hrep : ∀ k ∈ Occ, ∃ t ∈ E, t ∈ bin k := by
    intro k hk
    obtain ⟨t, htE, htk⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨t, htE, htk⟩
  choose! tb htbE htbk using hrep
  have hJ : ∀ k ∈ Occ, ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
      MapsTo P (Icc u v) (cbox (s (tb k)) (a₂ * h)) ∧
      ENNReal.ofReal q ≤ HigherDimLQGMetric.curveLengthWith D P u v := by
    intro k hk
    have htE := htbE k hk
    obtain ⟨hsI, hsi⟩ := hs (tb k) htE.1
    obtain ⟨τ, hτ, hτx⟩ := hsI
    obtain ⟨τp, hτp, hτpi⟩ := hfar (tb k) htE.1
    have hout : P τp ∉ obox (s (tb k)) (a₂ * h) := by
      intro hin
      have := hin i
      rw [hsi] at this
      linarith
    obtain ⟨u, v, hau, huv, hvb, hmaps, hcase⟩ :=
      exists_exit_interval hP (mul_pos ha₂ hh) hτ hτp hτx hout
    have hinner : P τ ∈ cbox (s (tb k)) (a₁ * h) := by
      rw [hτx]; intro j; simp only [sub_self, abs_zero]; positivity
    refine ⟨u, v, hau, huv, hvb, hmaps, hcharge _ ⟨τ, hτ, hτx⟩ htE.2 u v hau huv hvb hmaps ?_⟩
    rcases hcase with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ⟨hu ▸ hinner, hv⟩
    · exact Or.inr ⟨hv ▸ hinner, hu⟩
  choose! uJ vJ hauJ huvJ hvbJ hmapsJ hchJ using hJ
  -- one color class
  have hcolor : ∀ κ : ℕ, ((Occ.filter fun k => k % Ncol = κ).card : ℝ≥0∞) * ENNReal.ofReal q ≤
      HigherDimLQGMetric.curveLengthWith D P a b := by
    intro κ
    set S := Occ.filter fun k => k % Ncol = κ
    have hdisj : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' →
        Disjoint (Icc (uJ k) (vJ k)) (Icc (uJ k') (vJ k')) := by
      intro k hk k' hk' hne
      have hkO := (Finset.mem_filter.mp hk).1
      have hk'O := (Finset.mem_filter.mp hk').1
      have hmod : k % Ncol = k' % Ncol :=
        (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hk').2.symm
      -- the representatives are far apart in coordinate `i`
      have hfar : 2 * (a₂ * h) < |tb k - tb k'| := by
        have hdiff : Ncol ≤ k - k' ∨ Ncol ≤ k' - k := by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · right
            have := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
            have hpos : 0 < k' - k := by omega
            exact Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero this)
          · left
            have := Nat.sub_mod_eq_zero_of_mod_eq hmod
            have hpos : 0 < k - k' := by omega
            exact Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero this)
        have hb1 := htbk k hkO
        have hb2 := htbk k' hk'O
        simp only [bin, mem_Icc] at hb1 hb2
        have hceil : 2 * a₂ ≤ (⌈2 * a₂⌉₊ : ℝ) := Nat.le_ceil _
        have hN : (2 * a₂ + 2) ≤ (Ncol : ℝ) := by rw [hNcol]; push_cast; linarith
        rcases hdiff with hd | hd
        · have hd' : (Ncol : ℝ) ≤ (k : ℝ) - k' := by
            have : k' ≤ k := by omega
            have := (Nat.cast_le (α := ℝ)).mpr hd
            rwa [Nat.cast_sub (by omega)] at this
          have : (Ncol - 1) * h ≤ tb k - tb k' := by nlinarith
          rw [abs_of_nonneg (by nlinarith)]
          nlinarith
        · have hd' : (Ncol : ℝ) ≤ (k' : ℝ) - k := by
            have : k ≤ k' := by omega
            have := (Nat.cast_le (α := ℝ)).mpr hd
            rwa [Nat.cast_sub (by omega)] at this
          have : (Ncol - 1) * h ≤ tb k' - tb k := by nlinarith
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
          nlinarith
      apply Set.disjoint_left.mpr
      intro τ hτ hτ'
      have h1 := hmapsJ k hkO hτ i
      have h2 := hmapsJ k' hk'O hτ' i
      rw [(hs (tb k) (htbE k hkO).1).2] at h1
      rw [(hs (tb k') (htbE k' hk'O).1).2] at h2
      have := abs_sub_le (tb k) (P τ i) (tb k')
      rw [abs_sub_comm (tb k) (P τ i)] at this
      linarith
    have hsum := sum_curveLengthWith_disjoint_le D P S uJ vJ
      (fun k hk => ⟨hauJ k (Finset.mem_filter.mp hk).1, huvJ k (Finset.mem_filter.mp hk).1⟩)
      hdisj b (fun k hk => hvbJ k (Finset.mem_filter.mp hk).1)
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal q = ∑ k ∈ S, ENNReal.ofReal q := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, HigherDimLQGMetric.curveLengthWith D P (uJ k) (vJ k) :=
          Finset.sum_le_sum fun k hk => hchJ k (Finset.mem_filter.mp hk).1
      _ ≤ _ := hsum
  -- sum over colors
  have hcard : Occ.card = ∑ κ ∈ Finset.range Ncol, (Occ.filter fun k => k % Ncol = κ).card :=
    Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ hNcol0))
  have htotal : (Occ.card : ℝ≥0∞) * ENNReal.ofReal q ≤
      Ncol * HigherDimLQGMetric.curveLengthWith D P a b := by
    rw [hcard, Nat.cast_sum, Finset.sum_mul]
    calc ∑ κ ∈ Finset.range Ncol, ((Occ.filter fun k => k % Ncol = κ).card : ℝ≥0∞) *
          ENNReal.ofReal q
        ≤ ∑ κ ∈ Finset.range Ncol, HigherDimLQGMetric.curveLengthWith D P a b :=
          Finset.sum_le_sum fun κ _ => hcolor κ
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ENNReal.ofReal (volume.real E * q)
      ≤ ENNReal.ofReal ((Occ.card * h) * q) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hvol hq)
    _ = ENNReal.ofReal h * ((Occ.card : ℝ≥0∞) * ENNReal.ofReal q) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal h * (Ncol * HigherDimLQGMetric.curveLengthWith D P a b) :=
        mul_le_mul_right htotal _
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        ring

/-- **Per-depth level fraction (Lemma 9.1's shell charge along one path).** At a depth `k` on whose
good event every completed depth-`k` shell about a point `x ∈ Kc` costs `C 2^{-(ξQ+δ)k} e^{ξH_k(x)}`,
a section along a path in `Kc` with a one-sided buffer `buf > a₂ 2^{-k}` has
`|{t : v < H_k(s t) - αk log 2}| ≤ N_col (len/C) 2^{-γk} e^{-ξv}`, `γ = 1 + ξα - ξQ - δ`. -/
theorem t092ii_level_fraction {d : ℕ} (D : Space d → Space d → ℝ≥0∞) (Kc : Set (Space d))
    {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) (hPK : MapsTo P (Icc a b) Kc)
    (hfin : HigherDimLQGMetric.curveLengthWith D P a b ≠ ⊤) (i : Fin d)
    {t₀ t₁ buf : ℝ} (ht : t₀ ≤ t₁)
    (hfar : ∀ t ∈ Icc t₀ t₁, ∃ τ ∈ Icc a b, buf ≤ |P τ i - t|)
    (s : ℝ → Space d) (hs : ∀ t ∈ Icc t₀ t₁, s t ∈ P '' Icc a b ∧ s t i = t)
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂) {k : ℕ} (hbuf : a₂ * rscale k < buf)
    (Hk : Space d → ℝ) {xi Qa delta alpha Cn v : ℝ} (hxi : 0 ≤ xi) (hCn : 0 < Cn)
    (hshell : ShellChargeBound D Kc a₁ a₂ k
      (fun x => Cn * Real.exp (-(xi * Qa + delta) * k * Real.log 2) * Real.exp (xi * Hk x))) :
    volume.real {t ∈ Icc t₀ t₁ | v < Hk (s t) - alpha * k * Real.log 2} ≤
      ((⌈2 * a₂⌉₊ + 2 : ℕ) : ℝ) * ((HigherDimLQGMetric.curveLengthWith D P a b).toReal / Cn) *
        Real.exp (-(1 + xi * alpha - xi * Qa - delta) * k * Real.log 2) * Real.exp (-xi * v) := by
  set E1 : ℝ := Real.exp (-(xi * Qa + delta) * k * Real.log 2) with hE1
  set E2 : ℝ := Real.exp (xi * (v + alpha * k * Real.log 2)) with hE2
  set q : ℝ := Cn * E1 * E2 with hq
  have hE1p : 0 < E1 := Real.exp_pos _
  have hE2p : 0 < E2 := Real.exp_pos _
  have hqp : 0 < q := by positivity
  have hcount := t092ii_high_set_count D hP i ht hfar s hs ha₁ ha₂ (rscale_pos k) hbuf
    (fun x => Hk x - alpha * k * Real.log 2) v q hqp.le (by
      intro x hx hvx u w hau huw hwb hmaps hcase
      have hxK : x ∈ Kc := by
        obtain ⟨τ, hτ, rfl⟩ := hx
        exact hPK hτ
      have hch := hshell x hxK P u w huw (hP.mono (Icc_subset_Icc hau hwb)) hmaps hcase
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hch
      have hle : E2 ≤ Real.exp (xi * Hk x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hxi)
      rw [hq]
      exact mul_le_mul_of_nonneg_left hle (by positivity))
  set L := HigherDimLQGMetric.curveLengthWith D P a b with hL
  set Nc : ℝ := ((⌈2 * a₂⌉₊ + 2 : ℕ) : ℝ) with hNc
  have hNc0 : 0 ≤ Nc := Nat.cast_nonneg _
  have hne : ENNReal.ofReal (Nc * rscale k) * L ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hreal : volume.real {t ∈ Icc t₀ t₁ | v < Hk (s t) - alpha * k * Real.log 2} * q ≤
      Nc * rscale k * L.toReal := by
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hne).mp hcount
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hNc0 (rscale_pos k).le)] at h1
  have hkey : rscale k = Real.exp (-(1 + xi * alpha - xi * Qa - delta) * k * Real.log 2) *
      Real.exp (-xi * v) * (E1 * E2) := by
    rw [rscale_eq_exp_aux, hE1, hE2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hdiv := (le_div_iff₀ hqp).mpr hreal
  refine hdiv.trans (le_of_eq ?_)
  rw [hkey, hq]
  field_simp

/-- **A section of the window along one path in a connected core.** If a connected polygonal core's
projection to coordinate `i` covers the window `Ioo (c-r) (c+r)`, there are a piecewise `C¹` path
`P : [0,1] → core` between two points of the core at coordinates `c ∓ r` and a section `s` of the closed
window along `P`, with the one-sided buffer `r` and `D_N`-length at most the core's mass for every
continuous field `φ` (density `e^{ξφ}`). -/
theorem t092ii_core_path {d : ℕ} (A : PolygonalTrace (Space d)) (hA : IsPreconnected A.trace)
    (ξ : ℝ) (φ : C(Space d, ℝ)) (i : Fin d) {c r : ℝ} (hr : 0 < r)
    (hcov : Ioo (c - r) (c + r) ⊆ (fun x : Space d => x i) '' A.trace) :
    ∃ (P : ℝ → Space d) (s : ℝ → Space d),
      ContinuousOn P (Icc 0 1) ∧ MapsTo P (Icc 0 1) A.trace ∧
      HigherDimLQGMetric.curveLengthWith (weightedDistanceIn ξ φ univ) P 0 1 ≤
        A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ∧
      (∀ t ∈ Icc (c - r) (c + r), ∃ τ ∈ Icc (0 : ℝ) 1, r ≤ |P τ i - t|) ∧
      (∀ t ∈ Icc (c - r) (c + r), s t ∈ P '' Icc 0 1 ∧ s t i = t) := by
  classical
  have hproj : IsClosed ((fun x : Space d => x i) '' A.trace) :=
    (A.isCompact_trace.image (PiLp.continuous_apply 2 _ i)).isClosed
  have hIcc : Icc (c - r) (c + r) ⊆ (fun x : Space d => x i) '' A.trace := by
    rw [← closure_Ioo (by linarith : c - r ≠ c + r)]
    exact hproj.closure_subset_iff.mpr hcov
  obtain ⟨x₀, hx₀, hx₀i⟩ := hIcc ⟨le_refl _, by linarith⟩
  obtain ⟨x₁, hx₁, hx₁i⟩ := hIcc ⟨by linarith, le_refl _⟩
  simp only at hx₀i hx₁i
  obtain ⟨P, hP, hPA, hPm⟩ := A.exists_lfppPath_le_mass hA ξ φ.continuous hx₀ hx₁
  have hPc : ContinuousOn P (Icc 0 1) := hP.continuousOn
  have hP0 : P 0 = x₀ := hP.source
  have hP1 : P 1 = x₁ := hP.target
  have hlen : HigherDimLQGMetric.curveLengthWith (weightedDistanceIn ξ φ univ) P 0 1 ≤
      A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
    rw [finiteCutoff_curveLength_eq (finiteCutoffDistanceInput_holds d) ξ φ hPc]
    exact (metricWeightedLength_le_lfppLen hP ξ φ).trans hPm
  let s : ℝ → Space d := fun t =>
    if h : ∃ τ ∈ Icc (0 : ℝ) 1, P τ i = t then P (Classical.choose h) else P 0
  refine ⟨P, s, hPc, hPA, hlen, ?_, ?_⟩
  · intro t ht
    by_cases hmid : t ≤ c
    · refine ⟨1, ⟨zero_le_one, le_refl _⟩, ?_⟩
      rw [hP1, hx₁i, abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      rw [hP0, hx₀i, abs_of_nonpos (by linarith)]
      linarith
  · intro t ht
    have hci : ContinuousOn (fun τ => P τ i) (Icc 0 1) :=
      (PiLp.continuous_apply 2 _ i).comp_continuousOn hPc
    have hivt := intermediate_value_Icc (zero_le_one' ℝ) hci
    have hex : ∃ τ ∈ Icc (0 : ℝ) 1, P τ i = t := by
      have : t ∈ Icc ((fun τ => P τ i) 0) ((fun τ => P τ i) 1) := by
        simp only [hP0, hP1, hx₀i, hx₁i]
        exact ht
      obtain ⟨τ, hτ, hτt⟩ := hivt this
      exact ⟨τ, hτ, hτt⟩
    have hs : s t = P (Classical.choose hex) := by simp only [s, dif_pos hex]
    obtain ⟨hτ, hτt⟩ := Classical.choose_spec hex
    rw [hs]
    exact ⟨⟨_, hτ, rfl⟩, hτt⟩

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_high_set_count
#print axioms PositiveQMetric.t092ii_level_fraction
#print axioms PositiveQMetric.t092ii_core_path
