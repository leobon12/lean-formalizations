import PositiveQMetric.S05.Barrier
import PositiveQMetric.S05.FineShellDetection

/-!
# Deterministic coordinate-bin shell charging

SV-05.11, equation (5.11), the main geometric step of Lemma 5.4, paper text
lines 1301–1333 (PDF pp. 24–25). The argument is deterministic (one sample):

* partition the buffered coordinate interval `I = [t₀,t₁]` into bins of width
  `h`; an occupied bin meets `E = {t ∈ I : thr < f(s(t))}`;
* for a representative `x_b = s(t_b)` of each occupied bin, the old arm,
  continued from a parameter hitting `x_b` towards a point outside the outer
  cube (it exists by the two-sided coordinate buffer), first leaves the outer
  cube `cbox x_b (a₂h)`: this gives a parameter interval `J_b` whose image lies in
  that cube and which crosses from the inner cube to outside the outer cube,
  so its cost is at least the charge `q`;
* bins of one color (index mod `N_col = ⌈2a₂⌉+2`) have disjoint supporting cubes,
  hence disjoint parameter intervals, whose costs add up to at most `len(A)`;
* summing over colors, `#occupied · q ≤ N_col · len(A)` and `|E| ≤ #occupied · h`.

Only finitely many representatives are chosen; they need not depend
measurably on the field. Lengths are `curveLengthWith D` for an arbitrary
distance function `D` (the `D_n` length in the application), valid for
self-intersecting paths and for infinite lengths.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- Costs of pairwise disjoint parameter subintervals add up to at most the
cost of the whole interval (superadditivity, no ordering assumption). -/
theorem sum_curveLengthWith_disjoint_le {X : Type*} (D : X → X → ℝ≥0∞) (P : ℝ → X)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (u v : ι → ℝ) {a : ℝ}
    (huv : ∀ i ∈ S, a ≤ u i ∧ u i ≤ v i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Icc (u i) (v i)) (Icc (u j) (v j))) :
    ∀ b : ℝ, (∀ i ∈ S, v i ≤ b) →
      ∑ i ∈ S, HigherDimLQGMetric.curveLengthWith D P (u i) (v i) ≤
        HigherDimLQGMetric.curveLengthWith D P a b := by
  induction S using Finset.induction_on_max_value (f := u) with
  | empty => intro b _; simp
  | insert i S hiS hmax ih =>
    intro b hb
    rw [Finset.sum_insert hiS]
    have hi := huv i (Finset.mem_insert_self _ _)
    have hrest : ∀ j ∈ S, v j ≤ u i := by
      intro j hj
      by_contra hlt
      push Not at hlt
      have hji : i ≠ j := fun h => hiS (h ▸ hj)
      have hd := hdisj i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hji
      exact Set.disjoint_left.mp hd ⟨le_rfl, hi.2⟩ ⟨hmax j hj, hlt.le⟩
    have ih' := ih (fun j hj => huv j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (u i) hrest
    calc HigherDimLQGMetric.curveLengthWith D P (u i) (v i) +
          ∑ j ∈ S, HigherDimLQGMetric.curveLengthWith D P (u j) (v j)
        ≤ HigherDimLQGMetric.curveLengthWith D P a (u i) +
            HigherDimLQGMetric.curveLengthWith D P (u i) (v i) := by
          rw [add_comm]; exact add_le_add_left ih' _
      _ ≤ HigherDimLQGMetric.curveLengthWith D P a (v i) :=
          HigherDimLQGMetric.curveLengthWith_add_le hi.1 hi.2
      _ ≤ HigherDimLQGMetric.curveLengthWith D P a b :=
          HigherDimLQGMetric.curveLengthWith_mono_interval le_rfl (hi.1.trans hi.2)
            (hb i (Finset.mem_insert_self _ _))

theorem closure_obox_subset_cbox {d : ℕ} (z : Space d) (ρ : ℝ) :
    closure (obox z ρ) ⊆ cbox z ρ :=
  closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox z ρ) (by
    simp only [cbox, ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _) |>.sub
        continuous_const |>.abs) continuous_const)

theorem not_mem_obox_of_frontier {d : ℕ} {z y : Space d} {ρ : ℝ}
    (hy : y ∈ frontier (obox z ρ)) : y ∉ obox z ρ := by
  have := hy.2
  rwa [(HigherDimLFPP.DGZ.isOpen_obox z ρ).interior_eq] at this

/-- From a parameter `τ` with `P τ = x` and a parameter `τ'` whose image lies
outside the open cube `obox x ρ` (`ρ > 0`), there is a parameter interval
between them whose image lies in `cbox x ρ`, containing `τ` as an endpoint and
ending (at the other endpoint) outside `obox x ρ`. -/
theorem exists_exit_interval {d : ℕ} {P : ℝ → Space d} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) {x : Space d} {ρ : ℝ} (hρ : 0 < ρ)
    {τ τ' : ℝ} (hτ : τ ∈ Icc a b) (hτ' : τ' ∈ Icc a b) (hx : P τ = x)
    (hout : P τ' ∉ obox x ρ) :
    ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ MapsTo P (Icc u v) (cbox x ρ) ∧
      ((u = τ ∧ P v ∉ obox x ρ) ∨ (v = τ ∧ P u ∉ obox x ρ)) := by
  have hxin : P τ ∈ obox x ρ := by
    rw [hx]; intro i; simp [hρ]
  rcases le_total τ τ' with hle | hle
  · have hc : ContinuousOn P (Icc τ τ') := hP.mono (Icc_subset_Icc hτ.1 hτ'.2)
    obtain ⟨v, hv, hfront, hbefore⟩ := HigherDimLQGMetric.S6a.exists_first_exit
      (HigherDimLFPP.DGZ.isOpen_obox x ρ) hc hxin ⟨hle, le_rfl⟩ hout
    refine ⟨τ, v, hτ.1, hv.1, hv.2.trans hτ'.2, ?_, Or.inl ⟨rfl, not_mem_obox_of_frontier hfront⟩⟩
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h]; exact closure_obox_subset_cbox x ρ hfront.1
    · exact HigherDimLFPP.DGZ.obox_subset_cbox x ρ (hbefore t ⟨ht.1, h⟩)
  · have hc : ContinuousOn P (Icc τ' τ) := hP.mono (Icc_subset_Icc hτ'.1 hτ.2)
    obtain ⟨u, hu, hfront, hafter⟩ := HigherDimLQGMetric.S6a.exists_last_entry
      (HigherDimLFPP.DGZ.isOpen_obox x ρ) hc hxin ⟨le_rfl, hle⟩ hout
    refine ⟨u, τ, hτ'.1.trans hu.1, hu.2, hτ.2, ?_, Or.inr ⟨rfl, not_mem_obox_of_frontier hfront⟩⟩
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact closure_obox_subset_cbox x ρ hfront.1
    · exact HigherDimLFPP.DGZ.obox_subset_cbox x ρ (hafter t ⟨h, ht.2⟩)

/-- **SV-05.11, core counting estimate.** Let the arm `P[a,b]` have a two-sided
coordinate buffer `bI r > a₂ h` around `I = [t₀,t₁]` in coordinate `i`, let `s`
be any section of `I` into the arm (`s t ∈ P[a,b]`, `(s t)_i = t`), and suppose
that every parameter interval whose image lies in the outer cube
`cbox x (a₂h)` about an arm point `x` with `thr < f x`, and which joins the
inner cube `cbox x (a₁h)` to the outside of `obox x (a₂h)`, costs at least `q`.
Then `|{t ∈ I : thr < f(s t)}| · q ≤ N_col · h · len(A)`. -/
theorem coordinate_high_set_count {d : ℕ} (D : Space d → Space d → ℝ≥0∞)
    {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) (i : Fin d)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {buf : ℝ}
    (hbuf₁ : ∃ τ ∈ Icc a b, P τ i ≤ t₀ - buf) (hbuf₂ : ∃ τ ∈ Icc a b, t₁ + buf ≤ P τ i)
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
  obtain ⟨τp, hτp, hτpi⟩ := hbuf₂
  have hJ : ∀ k ∈ Occ, ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
      MapsTo P (Icc u v) (cbox (s (tb k)) (a₂ * h)) ∧
      ENNReal.ofReal q ≤ HigherDimLQGMetric.curveLengthWith D P u v := by
    intro k hk
    have htE := htbE k hk
    obtain ⟨hsI, hsi⟩ := hs (tb k) htE.1
    obtain ⟨τ, hτ, hτx⟩ := hsI
    have hout : P τp ∉ obox (s (tb k)) (a₂ * h) := by
      intro hin
      have := hin i
      rw [hsi] at this
      have h1 : tb k ≤ t₁ := htE.1.2
      have := (abs_lt.mp this).2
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

theorem rscale_eq_exp_aux (n : ℕ) : rscale n = Real.exp (-(n : ℝ) * Real.log 2) := by
  rw [rscale, show -(n : ℝ) * Real.log 2 = n * (-Real.log 2) by ring, Real.exp_nat_mul,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The pathwise shell-charge conclusion at depth `k` on a center set `Kc`
(the form delivered by SV-05.7): every parameter interval of any continuous
path whose image lies in the outer cube `cbox x (a₂ 2^-k)` and which joins the
inner cube `cbox x (a₁ 2^-k)` to the outside of `obox x (a₂ 2^-k)` (in either
direction) costs at least `charge x`. This is a literal geometric/metric
statement, used as the explicit predecessor-event premise of SV-05.11. -/
def ShellChargeBound {d : ℕ} (D : Space d → Space d → ℝ≥0∞) (Kc : Set (Space d))
    (a₁ a₂ : ℝ) (k : ℕ) (charge : Space d → ℝ) : Prop :=
  ∀ x ∈ Kc, ∀ (P : ℝ → Space d) (u v : ℝ), u ≤ v → ContinuousOn P (Icc u v) →
    MapsTo P (Icc u v) (cbox x (a₂ * rscale k)) →
    ((P u ∈ cbox x (a₁ * rscale k) ∧ P v ∉ obox x (a₂ * rscale k)) ∨
      (P v ∈ cbox x (a₁ * rscale k) ∧ P u ∉ obox x (a₂ * rscale k))) →
    ENNReal.ofReal (charge x) ≤ HigherDimLQGMetric.curveLengthWith D P u v

/-- **SV-05.11, equation (5.11).** On the good-shell event at depth `m+j`
(premise `ShellChargeBound` with charge `C_n 2^{-(ξQ_a+δ)(m+j)} e^{ξH_(m+j)(x)}`),
for an arm `P[a,b]` inside the shell-center region, with a buffered coordinate
interval `I = [t₀,t₁]`, `|I| ≥ c_I r`, `r = 2^-m`, buffer `b_I r > a₂ 2^{-(m+j)}`,
and any section `s`, for every `u ≥ 0`:
`|E_(j,u)|/|I| ≤ C_* Λ 2^{δm} 2^{-(1+ξα-ξQ_a-δ)j} e^{-ξu}` with
`Λ = len_(D_n)(A)/(C_n r^{ξQ_a} e^{ξH_m(z)})` and `C_* = N_col/c_I`. -/
theorem coordinate_high_set_bound {d : ℕ} (D : Space d → Space d → ℝ≥0∞)
    (Kc : Set (Space d)) {P : ℝ → Space d} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hPK : MapsTo P (Icc a b) Kc)
    (hfin : HigherDimLQGMetric.curveLengthWith D P a b ≠ ⊤) (i : Fin d)
    {m j : ℕ} {t₀ t₁ cI bI : ℝ} (hcI : 0 < cI) (hI : cI * rscale m ≤ t₁ - t₀)
    (hbuf₁ : ∃ τ ∈ Icc a b, P τ i ≤ t₀ - bI * rscale m)
    (hbuf₂ : ∃ τ ∈ Icc a b, t₁ + bI * rscale m ≤ P τ i)
    (s : ℝ → Space d) (hs : ∀ t ∈ Icc t₀ t₁, s t ∈ P '' Icc a b ∧ s t i = t)
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂)
    (hbuf : a₂ * rscale (m + j) < bI * rscale m)
    (H : ℕ → Space d → ℝ) (z : Space d) {xi Qa delta alpha Cn u : ℝ} (hxi : 0 ≤ xi)
    (hCn : 0 < Cn) (hu : 0 ≤ u)
    (hshell : ShellChargeBound D Kc a₁ a₂ (m + j)
      (fun x => Cn * Real.exp (-(xi * Qa + delta) * ((m + j : ℕ) : ℝ) * Real.log 2) *
        Real.exp (xi * H (m + j) x))) :
    volume.real {t ∈ Icc t₀ t₁ | alpha * j * Real.log 2 + u < H (m + j) (s t) - H m z} /
        (t₁ - t₀) ≤
      ((⌈2 * a₂⌉₊ + 2 : ℕ) / cI) *
        ((HigherDimLQGMetric.curveLengthWith D P a b).toReal /
          (Cn * Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m z))) *
        Real.exp (delta * m * Real.log 2 -
          (1 + xi * alpha - xi * Qa - delta) * j * Real.log 2 - xi * u) := by
  set thr := H m z + alpha * j * Real.log 2 + u with hthr
  set q := Cn * Real.exp (-(xi * Qa + delta) * ((m + j : ℕ) : ℝ) * Real.log 2 + xi * thr)
    with hqdef
  have hq : 0 < q := by positivity
  set Ncol : ℕ := ⌈2 * a₂⌉₊ + 2
  set lenR := (HigherDimLQGMetric.curveLengthWith D P a b).toReal
  have hset : {t ∈ Icc t₀ t₁ | alpha * j * Real.log 2 + u < H (m + j) (s t) - H m z} =
      {t ∈ Icc t₀ t₁ | thr < H (m + j) (s t)} := by
    ext t; simp only [mem_ofPred_eq, hthr]; constructor <;> intro h <;> exact ⟨h.1, by linarith [h.2]⟩
  have hh := rscale_pos (m + j)
  have hcount := coordinate_high_set_count D hP i (by nlinarith [rscale_pos m]) hbuf₁ hbuf₂ s hs
    ha₁ ha₂ hh hbuf (H (m + j)) thr q hq.le (fun x hx hfx u' v' hau huv hvb hmaps hcross => by
      have hc := hshell x (hPK.image_subset hx) P u' v' huv
        (hP.mono (Icc_subset_Icc hau hvb)) hmaps hcross
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hc
      rw [hqdef, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hfx.le hxi)) (by positivity))
  rw [hset]
  have hreal : volume.real {t ∈ Icc t₀ t₁ | thr < H (m + j) (s t)} * q ≤
      Ncol * rscale (m + j) * lenR := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hcount
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h1
  have hIpos : 0 < t₁ - t₀ := lt_of_lt_of_le (by have := rscale_pos m; positivity) hI
  calc volume.real {t ∈ Icc t₀ t₁ | thr < H (m + j) (s t)} / (t₁ - t₀)
      ≤ (Ncol * rscale (m + j) * lenR / q) / (cI * rscale m) := by
        apply div_le_div₀ (by positivity) ((le_div_iff₀ hq).mpr hreal)
          (by have := rscale_pos m; positivity) hI
    _ = _ := by
        rw [rscale_eq_exp_aux, rscale_eq_exp_aux, hqdef, hthr]
        have hexp : Real.exp (-(((m + j : ℕ) : ℝ)) * Real.log 2) =
            Real.exp (delta * m * Real.log 2 -
              (1 + xi * alpha - xi * Qa - delta) * j * Real.log 2 - xi * u) *
            Real.exp (-(xi * Qa + delta) * ((m + j : ℕ) : ℝ) * Real.log 2 +
              xi * (H m z + alpha * j * Real.log 2 + u)) *
            Real.exp (-(m : ℝ) * Real.log 2) /
            Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m z) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
          congr 1
          push_cast
          ring
        rw [hexp]
        field_simp

end PositiveQMetric

#print axioms PositiveQMetric.sum_curveLengthWith_disjoint_le
#print axioms PositiveQMetric.exists_exit_interval
#print axioms PositiveQMetric.coordinate_high_set_count
#print axioms PositiveQMetric.coordinate_high_set_bound
