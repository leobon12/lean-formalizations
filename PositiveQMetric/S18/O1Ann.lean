import PositiveQMetric.S18.O1AnnLocal

/-!
# O1-Ann: Lemma 13.28's construction, uniformity part (B3) — `O1AnnularInput` PROVED

`o1ann_holds : O1AnnularInput p E c` for every canonical PreStrong rule `E` with a rescaling profile `c` and
`0 < Q p`.

Route. Fix the anchor pattern `E0`. Lemma 2.9's dense working-label concentration
(`t18pdb_denseWorking_of_locality` at `a = 1/2`, `b = 8(√d+1)`) gives a per-label budget `q₀`; the label event
(`o1annLab`: crossing lower bound + site all-arm codes + fixed-pair routes) fails with probability `≤ q₀` at
every label (`o1ann_lab_tail`, uniformly in scale and centre) and is local (`o1ann_locality`). This fixes
`(a, C₀, H)` (`o1ann_succ_of_lab`). Given `(N, Rw, r₁, q)`: a window level `κ` with `64^κ ≥ Rw` and a number
`n + 1` of levels with `n + 1 ≥ 2N`, radii `2·64^{κ-n} ≤ r₁` and `Cw e^{-aw(n+1)} ≤ q`; the menu lists every
relative level `u ∈ [κ - 2n, κ - n]` and every grid index `g` in a box (`o1annMenu`). At `(J, w)`: translate to
the centre `v₀ = 2·64^{J+κ}·(1, …, 1)` (`o1ann_dens_shift_le`), where the window lies in the capped annulus
`K_{0, 64^{J+κ}}`; on the concentration event every window point sees working labels at `≥ (n+1)/2 ≥ N`
distinct levels, whose rounded annuli are menu entries containing it in their inner holes, with pairwise
disjoint working sets (distinct levels, ratio `64`), and successful.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces T12LS HigherDimLQGMetric

variable {d : ℕ}

/-! ## §1. Small facts -/

theorem o1ann_eventually_exp {Cw aw q : ℝ} (haw : 0 < aw) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, Cw * Real.exp (-aw * ((n : ℝ) + 1)) ≤ q := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => -aw * ((n : ℝ) + 1)) atTop atBot :=
    h1.const_mul_atTop_of_neg (by linarith)
  have h3 : Tendsto (fun n : ℕ => Cw * Real.exp (-aw * ((n : ℝ) + 1))) atTop (𝓝 (Cw * 0)) :=
    (Real.tendsto_exp_atBot.comp h2).const_mul Cw
  rw [mul_zero] at h3
  exact h3.eventually (ge_mem_nhds hq)

theorem o1ann_eventually_small (κ : ℤ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∀ᶠ n : ℕ in atTop, 2 * (64 : ℝ) ^ (κ - n) ≤ r₁ := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 64)
    (by norm_num : (1 / 64 : ℝ) < 1)).const_mul (2 * (64 : ℝ) ^ κ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds hr₁)] with n hn
  have e : (64 : ℝ) ^ (κ - n) = (64 : ℝ) ^ κ * (1 / 64) ^ n := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, one_div_pow, div_eq_mul_one_div]
  rw [e, ← mul_assoc]
  exact hn

theorem o1ann_scaleWin (J : ℤ) (n : ℕ) :
    scaleWin ((64 : ℝ) ^ (-(n : ℤ))) ((64 : ℝ) ^ J) = ↑(Finset.Icc (J - 2 * n) (J - n)) := by
  ext j
  simp only [scaleWin, mem_ofPred_eq, Finset.coe_Icc, mem_Icc]
  have e1 : ((64 : ℝ) ^ (-(n : ℤ))) ^ 2 * (64 : ℝ) ^ J = (64 : ℝ) ^ (J - 2 * n) := by
    rw [sq, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  have e2 : (64 : ℝ) ^ (-(n : ℤ)) * (64 : ℝ) ^ J = (64 : ℝ) ^ (J - n) := by
    rw [← zpow_add₀ (by norm_num)]
    congr 1
    ring
  rw [e1, e2, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64),
    zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)]

theorem o1ann_ncard_Icc (J : ℤ) (n : ℕ) :
    ((↑(Finset.Icc (J - 2 * n) (J - n)) : Set ℤ)).ncard = n + 1 := by
  rw [Set.ncard_coe_finset, Int.card_Icc]
  omega

/-! ## §2. The menu -/

/-- The all-ones vector. -/
def o1annOne (d : ℕ) : Space d := HigherDimLFPP.ratPt (fun _ : Fin d => (1 : ℚ))

theorem o1ann_one_apply (i : Fin d) : o1annOne d i = 1 := by
  rw [o1annOne, o1ann_ratPt_apply]
  norm_num

theorem o1ann_cr_one (hd : 0 < d) : cubicalRadius (o1annOne d) = 1 := by
  apply le_antisymm
  · exact o1ann_cr_le zero_le_one fun i => by rw [o1ann_one_apply]; norm_num
  · have := abs_apply_le_cubicalRadius (o1annOne d) ⟨0, hd⟩
    rw [o1ann_one_apply] at this
    simpa using this

/-- The menu entry of a relative level `u` and a grid index `g` (window level `κ`). -/
def o1annMenuF (d : ℕ) (κ : ℤ) (ug : ℤ × (Fin d → ℤ)) : Space d × ℝ :=
  (((64 : ℝ) ^ ug.1 / (8 * d)) • HigherDimLFPP.ratPt (fun i => (ug.2 i : ℚ)) -
    (2 * (64 : ℝ) ^ κ) • o1annOne d, 2 * (64 : ℝ) ^ ug.1)

/-- The menu index set: relative levels `[lo, hi]`, grid indices in the box `[-B, B]^d`. -/
def o1annIdx (d : ℕ) (lo hi B : ℤ) : Finset (ℤ × (Fin d → ℤ)) :=
  Finset.Icc lo hi ×ˢ Fintype.piFinset fun _ : Fin d => Finset.Icc (-B) B

/-- **The menu.** -/
def o1annMenu (d : ℕ) (κ lo hi B : ℤ) : Fin (o1annIdx d lo hi B).card → Space d × ℝ :=
  fun i => o1annMenuF d κ ((o1annIdx d lo hi B).equivFin.symm i).1

/-- **The placed menu centre is the rounded label centre.** -/
theorem o1ann_menu_centre (κ J u : ℤ) (g : Fin d → ℤ) :
    t18o1Pt ((2 * (64 : ℝ) ^ (J + κ)) • o1annOne d) ((64 : ℝ) ^ J) (o1annMenuF d κ (u, g)).1 =
      HigherDimLFPP.ratPt (fun i => o1annDelta d (J + u) * (g i : ℚ)) := by
  ext i
  simp only [t18o1Pt, o1annMenuF, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    o1ann_ratPt_apply, o1ann_one_apply, o1annDelta]
  push_cast
  rw [zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
  ring

theorem o1ann_cr_place (v₀ : Space d) {R : ℝ} (hR : 0 < R) (x m : Space d) :
    cubicalRadius (t18o1Pt v₀ R x - t18o1Pt v₀ R m) = R * cubicalRadius (x - m) := by
  have e : t18o1Pt v₀ R x - t18o1Pt v₀ R m = R • (x - m) := by
    unfold t18o1Pt; rw [smul_sub]; abel
  rw [e, cubicalRadius_smul, abs_of_pos hR]

/-- Two holes at distinct levels have disjoint working sets. -/
theorem o1ann_disj_aux {x m m' : Space d} {u u' : ℤ} (huu : u < u')
    (hm : cubicalRadius (x - m) < 9 / 16 * (64 : ℝ) ^ u)
    (hm' : cubicalRadius (x - m') < 9 / 16 * (64 : ℝ) ^ u') :
    Disjoint (o1Work m (2 * (64 : ℝ) ^ u)) (o1Work m' (2 * (64 : ℝ) ^ u')) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, hy2⟩ ⟨hy1', -⟩
  have hp : 0 < (64 : ℝ) ^ u := zpow_pos (by norm_num) u
  have hstep : 64 * (64 : ℝ) ^ u ≤ (64 : ℝ) ^ u' := by
    have : (64 : ℝ) ^ (u + 1) ≤ (64 : ℝ) ^ u' :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rwa [zpow_add_one₀ (by norm_num), mul_comm] at this
  have t1 := cubicalRadius_sub_le y x m'
  have t2 := cubicalRadius_sub_le y m x
  have t3 := cubicalRadius_sub_comm m x
  linarith

/-! ## §3. The theorem -/

/-- **(B3) The annular event, uniformly in scale and centre** (`O1AnnularInput`, Lemma 13.23's annular
event; paper 3823–3846, used at 4144). -/
theorem o1ann_holds (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) : O1AnnularInput p E c := by
  intro E0 hE0
  have hd2 : 2 ≤ p.d := i11_two_le_dim p
  have hd0 : 0 < p.d := by omega
  have hdR : (1 : ℝ) ≤ p.d := by exact_mod_cast hd0
  have hp : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  -- bounded balls
  have hs : S11.S11StdCappedInput p := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  have hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA H E hE
  -- the per-label budget of Lemma 2.9
  have hab : (1 / 2 : ℝ) < o1annB p.d := by
    unfold o1annB; have := Real.sqrt_nonneg (p.d : ℝ); linarith
  obtain ⟨q₀, hq₀, hconcAll⟩ := t18pdb_denseWorking_of_locality p (by norm_num : (0 : ℝ) < 1 / 2) hab
  set L : ℝ := 1 + (o1annSites p.d).card + Fintype.card (O1AnnPairIdx p.d E0) with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨K, hK, a, C, M, ha, hC, hM, htail⟩ :=
    o1ann_lab_tail p hQ hE hc E0 hE0 (β := q₀ / L) (div_pos hq₀ hL0)
  set Work := o1annWork p E c E0 a C K M with hWork
  have hconc := hconcAll Work
    (o1ann_locality p hEpre hBE c E0 a C K M (fun l => (hK l).1) (fun l => (hK l).2))
  have hG : ∀ j : ℤ, j ∈ t18pdbGoodLevels p q₀ Work := by
    intro j z
    have := htail (o1annC0 z j) (o1annRho j)
    rwa [show L * (q₀ / L) = q₀ by field_simp] at this
  obtain ⟨Cw, aw, haw, hcw⟩ := hconc
  set Mt := ∑ l, M l with hMtdef
  have hMt : 0 ≤ Mt := Finset.sum_nonneg fun l _ => (hM l).le
  refine ⟨a, 2 * (C : ℝ) + 1, 2 * (C : ℝ) * (Mt + 1) + 2 * Mt + 2, ha, by positivity,
    by positivity, ?_⟩
  intro N Rw r₁ q hRw hr₁ hq
  -- the window level `κ`
  obtain ⟨κn, hκn⟩ := pow_unbounded_of_one_lt Rw (by norm_num : (1 : ℝ) < 64)
  set κ : ℤ := (κn : ℤ) with hκdef
  have hκ : Rw ≤ (64 : ℝ) ^ κ := by rw [hκdef, zpow_natCast]; exact hκn.le
  -- the number of levels
  obtain ⟨n, hn2, hnN, hnr, hnq⟩ : ∃ n : ℕ, 2 ≤ n ∧ 2 * N ≤ n + 1 ∧
      2 * (64 : ℝ) ^ (κ - n) ≤ r₁ ∧ Cw * Real.exp (-aw * ((n : ℝ) + 1)) ≤ q := by
    obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ := (((eventually_ge_atTop 2).and (eventually_ge_atTop (2 * N))).and
      ((o1ann_eventually_small κ hr₁).and (o1ann_eventually_exp (Cw := Cw) haw hq))).exists
    exact ⟨n, h1, by omega, h3, h4⟩
  set lo : ℤ := κ - 2 * n with hlo
  set hi : ℤ := κ - n with hhi
  set Tb : ℝ := (Rw + (64 : ℝ) ^ hi + 2 * (64 : ℝ) ^ κ) * (8 * p.d) / (64 : ℝ) ^ lo with hTb
  set B : ℤ := ⌈Tb⌉ with hB
  set Idx := o1annIdx p.d lo hi B with hIdx
  have hrad : ∀ i, 0 < (o1annMenu p.d κ lo hi B i).2 ∧ (o1annMenu p.d κ lo hi B i).2 ≤ r₁ := by
    intro i
    have hug := (Idx.equivFin.symm i).2
    have hu : (Idx.equivFin.symm i).1.1 ≤ hi :=
      (Finset.mem_Icc.1 (Finset.mem_product.1 hug).1).2
    refine ⟨by show 0 < 2 * (64 : ℝ) ^ _; have := hp (Idx.equivFin.symm i).1.1; positivity, ?_⟩
    show 2 * (64 : ℝ) ^ (Idx.equivFin.symm i).1.1 ≤ r₁
    calc 2 * (64 : ℝ) ^ (Idx.equivFin.symm i).1.1 ≤ 2 * (64 : ℝ) ^ hi :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hu) (by norm_num)
      _ ≤ r₁ := hnr
  refine ⟨Idx.card, o1annMenu p.d κ lo hi B, hrad, fun J w => ?_⟩
  set v₀ : Space p.d := (2 * (64 : ℝ) ^ (J + κ)) • o1annOne p.d with hv₀
  refine (o1ann_dens_shift_le p hE c a _ _ Idx.card (o1annMenu p.d κ lo hi B) (fun i => (hrad i).1)
    E0 N Rw J w (w - v₀)).trans ?_
  rw [sub_sub_cancel]
  -- Lemma 2.9 at `R = 64^{J+κ}`, `ε = 64^{-n}`
  set R : ℝ := (64 : ℝ) ^ (J + κ) with hR
  set ε : ℝ := (64 : ℝ) ^ (-(n : ℤ)) with hε
  have hJset : scaleWin ε R = ↑(Finset.Icc (J + κ - 2 * n) (J + κ - n)) := o1ann_scaleWin (J + κ) n
  have hcard : (scaleWin ε R).ncard = n + 1 := by rw [hJset]; exact o1ann_ncard_Icc (J + κ) n
  have hε0 : 0 < ε := hp _
  have hε64 : ε < 1 / 64 := by
    calc ε ≤ (64 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4096 := by norm_num
      _ < 1 / 64 := by norm_num
  have hbound := hcw R (hp _) ε hε0 hε64 (scaleWin ε R) subset_rfl (fun j _ => hG j)
    (by rw [hcard]; push_cast; linarith)
  rw [hcard] at hbound
  refine le_trans ?_ (hbound.trans (ENNReal.ofReal_le_ofReal (by push_cast; exact hnq)))
  refine measure_mono_ae ?_
  filter_upwards [hBE] with h hmbb
  intro hbad hgood
  apply hbad
  have hval : Continuous (E h).toExtMetric.val := t18wl_continuous_val_of_mbb (E h) hmbb
  -- every window point
  intro x hx
  set X := t18o1Pt v₀ ((64 : ℝ) ^ J) x with hXdef
  have hRJ : R = (64 : ℝ) ^ J * (64 : ℝ) ^ κ := by rw [hR, zpow_add₀ (by norm_num)]
  have hX : X ∈ cappedConstraint (0 : Space p.d) R := by
    have hv0 : cubicalRadius v₀ = 2 * R := by
      rw [hv₀, cubicalRadius_smul, o1ann_cr_one hd0, abs_of_pos (by have := hp (J + κ); positivity)]
      ring
    have hxs : cubicalRadius ((64 : ℝ) ^ J • x) ≤ R := by
      rw [cubicalRadius_smul, abs_of_pos (hp J), hRJ]
      exact mul_le_mul_of_nonneg_left (hx.trans hκ) (hp J).le
    have e : X - 0 = v₀ - (-((64 : ℝ) ^ J • x)) := by rw [hXdef, t18o1Pt]; abel
    have t1 := cubicalRadius_sub_le v₀ 0 (-((64 : ℝ) ^ J • x))
    have t2 := cubicalRadius_sub_le v₀ (-((64 : ℝ) ^ J • x)) 0
    have e2 : cubicalRadius (0 - -((64 : ℝ) ^ J • x)) = cubicalRadius ((64 : ℝ) ^ J • x) := by
      rw [zero_sub, neg_neg]
    have e3 : cubicalRadius (-((64 : ℝ) ^ J • x) - 0) = cubicalRadius ((64 : ℝ) ^ J • x) := by
      rw [sub_zero, s21_cubicalRadius_neg]
    rw [sub_zero] at t1 t2
    rw [e2] at t1
    rw [e3] at t2
    refine ⟨?_, ?_⟩ <;> rw [e] <;> nlinarith [hp (J + κ)]
  have hcnt := hgood X hX
  try rw [hcard] at hcnt
  classical
  set GF : Finset ℤ := (Finset.Icc (J + κ - 2 * n) (J + κ - n)).filter
    (fun j => ∃ z, cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work h z j) with hGF
  have hGFeq : {j ∈ scaleWin ε R | ∃ z, cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work h z j} =
      ↑GF := by
    ext j
    simp only [hJset, hGF, Finset.coe_filter, mem_ofPred_eq, Finset.mem_coe]
  rw [hGFeq, Set.ncard_coe_finset] at hcnt
  have hNle : N ≤ GF.card := by omega
  obtain ⟨T, hTGF, hTcard⟩ := Finset.exists_subset_card_eq hNle
  let e : Fin N ≃ T := (T.equivFin.trans (finCongr hTcard)).symm
  set jj : Fin N → ℤ := fun i => (e i).1 with hjj
  have hjjGF : ∀ i, jj i ∈ GF := fun i => hTGF (e i).2
  have hjj_inj : Function.Injective jj := fun i k hik => e.injective (Subtype.ext hik)
  have hjjI : ∀ i, jj i ∈ Finset.Icc (J + κ - 2 * n) (J + κ - n) :=
    fun i => (Finset.mem_filter.1 (hjjGF i)).1
  have hjjW : ∀ i, ∃ z, cubicalRadius (X - z) < (64 : ℝ) ^ jj i / 2 ∧ Work h z (jj i) :=
    fun i => (Finset.mem_filter.1 (hjjGF i)).2
  choose zz hzzX hzzW using hjjW
  set uu : Fin N → ℤ := fun i => jj i - J with huu
  set gg : Fin N → (Fin p.d → ℤ) := fun i k => round (zz i k / (o1annDelta p.d (jj i) : ℝ)) with hgg
  have hjJ : ∀ i, J + uu i = jj i := fun i => by simp only [huu]; ring
  have hpj : ∀ i, (64 : ℝ) ^ jj i = (64 : ℝ) ^ J * (64 : ℝ) ^ uu i := fun i => by
    rw [← zpow_add₀ (by norm_num), hjJ]
  -- the rounded centre is the placed menu centre
  have hcen : ∀ i, t18o1Pt v₀ ((64 : ℝ) ^ J) (o1annMenuF p.d κ (uu i, gg i)).1 =
      HigherDimLFPP.ratPt (o1annC0 (zz i) (jj i)) := by
    intro i
    rw [hv₀, o1ann_menu_centre, hjJ]
    rfl
  -- the hole bound
  have hhole : ∀ i, cubicalRadius (x - (o1annMenuF p.d κ (uu i, gg i)).1) <
      9 / 16 * (64 : ℝ) ^ uu i := by
    intro i
    have h1 := o1ann_cr_place v₀ (hp J) x (o1annMenuF p.d κ (uu i, gg i)).1
    rw [← hXdef, hcen] at h1
    have h2 := cubicalRadius_sub_le X (zz i) (HigherDimLFPP.ratPt (o1annC0 (zz i) (jj i)))
    have h3 := o1ann_round hd0 (zz i) (jj i)
    have h4 := hzzX i
    have h5 : (64 : ℝ) ^ jj i / (16 * p.d) ≤ (64 : ℝ) ^ jj i / 16 := by
      apply div_le_div_of_nonneg_left (hp _).le (by norm_num); linarith
    rw [hpj] at h3 h4 h5
    have h6 : (64 : ℝ) ^ J * cubicalRadius (x - (o1annMenuF p.d κ (uu i, gg i)).1) <
        (64 : ℝ) ^ J * (9 / 16 * (64 : ℝ) ^ uu i) := by
      rw [← h1]; linarith
    exact lt_of_mul_lt_mul_left h6 (hp J).le
  -- membership in the index set
  have hmem : ∀ i, (uu i, gg i) ∈ Idx := by
    intro i
    have hI := Finset.mem_Icc.1 (hjjI i)
    have hulo : lo ≤ uu i := by simp only [huu, hlo]; omega
    have huhi : uu i ≤ hi := by simp only [huu, hhi]; omega
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hulo, huhi⟩, Fintype.mem_piFinset.2 fun k => ?_⟩
    -- `|g_k| ≤ Tb`
    have hm := hhole i
    have hxk := abs_apply_le_cubicalRadius x k
    have hmk := abs_apply_le_cubicalRadius (x - (o1annMenuF p.d κ (uu i, gg i)).1) k
    have hu0 := hp (uu i)
    have hcoord : (o1annMenuF p.d κ (uu i, gg i)).1 k =
        (64 : ℝ) ^ uu i / (8 * p.d) * (gg i k : ℝ) - 2 * (64 : ℝ) ^ κ := by
      simp only [o1annMenuF, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, o1ann_ratPt_apply,
        o1ann_one_apply]
      push_cast
      ring
    simp only [PiLp.sub_apply] at hmk
    rw [hcoord] at hmk
    have hbd : |(gg i k : ℝ)| * ((64 : ℝ) ^ uu i / (8 * p.d)) ≤
        Rw + (64 : ℝ) ^ uu i + 2 * (64 : ℝ) ^ κ := by
      have e1 : |(gg i k : ℝ)| * ((64 : ℝ) ^ uu i / (8 * p.d)) =
          |(64 : ℝ) ^ uu i / (8 * p.d) * (gg i k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (64 : ℝ) ^ uu i / (8 * p.d)), mul_comm]
      rw [e1]
      have t1 := abs_sub_abs_le_abs_sub ((64 : ℝ) ^ uu i / (8 * p.d) * (gg i k : ℝ))
        (2 * (64 : ℝ) ^ κ)
      have t2 := abs_sub_abs_le_abs_sub (x k)
        ((64 : ℝ) ^ uu i / (8 * p.d) * (gg i k : ℝ) - 2 * (64 : ℝ) ^ κ)
      have t3 : |2 * (64 : ℝ) ^ κ| = 2 * (64 : ℝ) ^ κ := abs_of_pos (by have := hp κ; positivity)
      have t4 : |(64 : ℝ) ^ uu i / (8 * p.d) * (gg i k : ℝ) - 2 * (64 : ℝ) ^ κ| ≤
          |x k| + |x k - ((64 : ℝ) ^ uu i / (8 * p.d) * (gg i k : ℝ) - 2 * (64 : ℝ) ^ κ)| := by
        have := abs_sub_abs_le_abs_sub
          ((64 : ℝ) ^ uu i / (8 * p.d) * (gg i k : ℝ) - 2 * (64 : ℝ) ^ κ) (x k)
        rw [abs_sub_comm ((64 : ℝ) ^ uu i / (8 * p.d) * (gg i k : ℝ) - 2 * (64 : ℝ) ^ κ) (x k)] at this
        linarith
      have hxR : cubicalRadius x ≤ Rw := hx
      linarith
    have hTbg : |(gg i k : ℝ)| ≤ Tb := by
      have hlo' : (64 : ℝ) ^ lo ≤ (64 : ℝ) ^ uu i := zpow_le_zpow_right₀ (by norm_num) hulo
      have hhi' : (64 : ℝ) ^ uu i ≤ (64 : ℝ) ^ hi := zpow_le_zpow_right₀ (by norm_num) huhi
      have hpos : 0 < (64 : ℝ) ^ uu i / (8 * p.d) := by positivity
      have h1 : |(gg i k : ℝ)| ≤ (Rw + (64 : ℝ) ^ uu i + 2 * (64 : ℝ) ^ κ) /
          ((64 : ℝ) ^ uu i / (8 * p.d)) := (le_div_iff₀ hpos).2 hbd
      refine h1.trans ?_
      rw [hTb, div_div_eq_mul_div]
      have hhp := hp hi
      have hkp := hp κ
      have h8 : (0 : ℝ) ≤ 8 * p.d := by positivity
      exact div_le_div₀ (mul_nonneg (by linarith) h8)
        (mul_le_mul_of_nonneg_right (by linarith) h8) (hp lo) hlo'
    have hB1 : (gg i k : ℝ) ≤ B := (le_abs_self _).trans (hTbg.trans (Int.le_ceil Tb))
    have hB2 : -(B : ℝ) ≤ (gg i k : ℝ) := by
      have := (neg_abs_le (gg i k : ℝ))
      have h2 : -(B : ℝ) ≤ -Tb := neg_le_neg (Int.le_ceil Tb)
      linarith
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast hB2, by exact_mod_cast hB1⟩
  have hmenu : ∀ i, o1annMenu p.d κ lo hi B (Idx.equivFin ⟨(uu i, gg i), hmem i⟩) =
      o1annMenuF p.d κ (uu i, gg i) := by
    intro i
    show o1annMenuF p.d κ ((Idx.equivFin.symm (Idx.equivFin ⟨(uu i, gg i), hmem i⟩)).1) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨fun i => Idx.equivFin ⟨(uu i, gg i), hmem i⟩, fun i => ?_, fun i k hik => ?_, fun i => ?_⟩
  · -- inner holes
    simp only [hmenu]
    show cubicalRadius (x - (o1annMenuF p.d κ (uu i, gg i)).1) < 2 * (64 : ℝ) ^ uu i
    have := hhole i
    have := hp (uu i)
    linarith
  · -- disjoint working sets
    simp only [hmenu]
    show Disjoint (o1Work (o1annMenuF p.d κ (uu i, gg i)).1 (2 * (64 : ℝ) ^ uu i))
      (o1Work (o1annMenuF p.d κ (uu k, gg k)).1 (2 * (64 : ℝ) ^ uu k))
    have hne : uu i ≠ uu k := by
      intro heq
      apply hik
      apply hjj_inj
      simp only [huu] at heq
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact o1ann_disj_aux hlt (hhole i) (hhole k)
    · exact (o1ann_disj_aux hlt (hhole k) (hhole i)).symm
  · -- successful annuli
    simp only [hmenu]
    have hρ : (64 : ℝ) ^ J * (o1annMenuF p.d κ (uu i, gg i)).2 = ((o1annRho (jj i)).1 : ℝ) := by
      rw [o1ann_rho_cast, hpj]
      simp only [o1annMenuF]
      ring
    have hanc : (fun e => t18o1Pt v₀ ((64 : ℝ) ^ J) ((o1annMenuF p.d κ (uu i, gg i)).1 +
          (o1annMenuF p.d κ (uu i, gg i)).2 • e)) '' (E0 : Set (Space p.d)) =
        o1annPsi (o1annC0 (zz i) (jj i)) (o1annRho (jj i)) '' (E0 : Set (Space p.d)) := by
      refine Set.image_congr fun e _ => ?_
      have h1 : t18o1Pt v₀ ((64 : ℝ) ^ J) ((o1annMenuF p.d κ (uu i, gg i)).1 +
          (o1annMenuF p.d κ (uu i, gg i)).2 • e) =
          t18o1Pt v₀ ((64 : ℝ) ^ J) (o1annMenuF p.d κ (uu i, gg i)).1 +
            ((64 : ℝ) ^ J * (o1annMenuF p.d κ (uu i, gg i)).2) • e := by
        unfold t18o1Pt
        rw [smul_add, smul_smul]
        abel
      rw [h1, hcen, hρ]
      rfl
    rw [hcen, hρ, hanc]
    have hunit : 0 < i11RawUnit p c ((o1annRho (jj i)).1 : ℝ)
        (HigherDimLFPP.ratPt (o1annC0 (zz i) (jj i))) h := by
      have hr0 : (0 : ℝ) < ((o1annRho (jj i)).1 : ℝ) := by exact_mod_cast (o1annRho (jj i)).2
      exact mul_pos (hc _ hr0).1 (Real.exp_pos _)
    exact o1ann_succ_of_lab p hC (fun l => (hK l).2) (fun l => (hM l).le) hval hunit (hzzW i)

end PositiveQMetric

#print axioms PositiveQMetric.o1ann_holds
