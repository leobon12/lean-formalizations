import PositiveQMetric.S18.O1DensMenu

/-!
# O1-Dens, part 2: translation of the bits, and the window tail one level up

`o1dens_bit_shift`: for a canonical rule, almost surely every bit of the configuration at `(J, w − v)` of the
shifted field is a bit of the configuration at `(J, w)` (translation identity `tl_canonical_shift`, the sphere-average
shift `tl_ae_sphereAvg_shift`, the covariance `o1ann_succ_shift`); hence (`o1dens_win_shift_le`) the failure
probability of a good window at `w` is at most the one at `w − v`.

`o1dens_win_tail` (**Lemma 2.9 re-run one level up**): the labels of O1-Ann are read one level up
(`Work' h z j = o1annWork h z (j + 1)`: the annulus of radius `2·64^{j+1}` at the grid point of level `j + 1` nearest
`z`); they are local with constants `(1/2, 64·8(√d+1))` (`o1pers4_locality_shift`, `o1ann_locality`) and fail with
probability `≤ q₀` (`o1ann_lab_tail`). At the frame `v₀ = 2·64^{J+t}·(1, …, 1)` the window points lie in the capped
annulus of radius `64^{J+t}`; Lemma 2.9's concentration (`t18pdb_denseWorking_of_locality`) gives, outside probability
`C_w e^{-a_w (n+1)}`, at least `(n+1)/2` working levels `j` with `|X − z| < 64^j/2`. The rounded centre `c` is then
within `64^j/2 + 64^{j+1}/(16d) ≤ (5/2)·64^j < ρ/32` (`ρ = 2·64^{j+1}`) of `X`, the annulus is a menu cube of unit level
`u = j + 1 − J` (`o1dens_centre`), and its bit is `true` (`o1ann_succ_of_lab`, `o1cfgAt_bit_iff_placed`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. Translation -/

/-- **Bits move with the field**: almost surely, every bit at `(J, w − v)` of the shifted field `tlShift v h` is a bit
at `(J, w)` of `h`. -/
theorem o1dens_bit_shift (p : Parameters) (D : Rule p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (ann : ℕ → Space p.d × ℝ) (hann : ∀ i, 0 < (ann i).2)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) (J : ℤ) (w v : Space p.d) :
    ∀ᵐ h ∂i11Law p, ∀ i : ℕ,
      (o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ J) (w - v) (tlShift v h)).bit i = true →
        (o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ J) w h).bit i = true := by
  have hRJ : 0 < (64 : ℝ) ^ J := zpow_pos (by norm_num) J
  have hpos : ∀ (r : ℝ) (z : Space p.d) (g : Distribution p.d), 0 < r → 0 < i11RawUnit p c r z g :=
    fun r z g hr => mul_pos (hc r hr).1 (Real.exp_pos _)
  have hu : ∀ᵐ h ∂i11Law p, ∀ i : ℕ,
      HigherDimLQGMetric.sphereAvg h ((64 : ℝ) ^ J * (ann i).2) (t18o1Pt w ((64 : ℝ) ^ J) (ann i).1) =
        HigherDimLQGMetric.sphereAvg (tlShift v h) ((64 : ℝ) ^ J * (ann i).2)
          (t18o1Pt w ((64 : ℝ) ^ J) (ann i).1 - v) + HigherDimLQGMetric.sphereAvg h 1 v :=
    ae_all_iff.2 fun i => tl_ae_sphereAvg_shift p v _ (mul_pos hRJ (hann i))
  filter_upwards [tl_canonical_shift p hE v, hu] with h hEh hu
  intro i hi
  set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) with hl
  have hl0 : 0 < l := Real.exp_pos _
  rw [o1cfgAt_bit_iff_placed p D E c ann E0 a C₀ H hRJ (w - v) (tlShift v h) (hpos _ _ _ hRJ) i] at hi
  rw [o1cfgAt_bit_iff_placed p D E c ann E0 a C₀ H hRJ w h (hpos _ _ _ hRJ) i]
  have hs := o1ann_succ_shift (i11Metric E h) (i11Metric E (tlShift v h)) hl0 v
    (fun x y => hEh x y) hi
  have e1 : t18o1Pt (w - v) ((64 : ℝ) ^ J) (ann i).1 + v = t18o1Pt w ((64 : ℝ) ^ J) (ann i).1 := by
    unfold t18o1Pt; abel
  have e2 : (fun e => e + v) '' ((fun e => t18o1Pt (w - v) ((64 : ℝ) ^ J)
        ((ann i).1 + (ann i).2 • e)) '' (E0 : Set (Space p.d))) =
      (fun e => t18o1Pt w ((64 : ℝ) ^ J) ((ann i).1 + (ann i).2 • e)) '' (E0 : Set (Space p.d)) := by
    rw [Set.image_image]
    refine Set.image_congr fun e _ => ?_
    unfold t18o1Pt; abel
  have e3 : l * i11RawUnit p c ((64 : ℝ) ^ J * (ann i).2)
        (t18o1Pt (w - v) ((64 : ℝ) ^ J) (ann i).1) (tlShift v h) =
      i11RawUnit p c ((64 : ℝ) ^ J * (ann i).2) (t18o1Pt w ((64 : ℝ) ^ J) (ann i).1) h := by
    have hui := hu i
    have e4 : t18o1Pt w ((64 : ℝ) ^ J) (ann i).1 - v = t18o1Pt (w - v) ((64 : ℝ) ^ J) (ann i).1 := by
      unfold t18o1Pt; abel
    rw [e4] at hui
    unfold i11RawUnit
    rw [hui, hl, mul_add, Real.exp_add]
    ring
  rw [e1, e2, e3] at hs
  exact hs

/-- **Translation of a good window**: its failure probability at `w` is at most the one at `w − v`. -/
theorem o1dens_win_shift_le (p : Parameters) (D : Rule p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (m : ℕ → RationalCube p.d) (E0 : Finset (Space p.d)) (a C₀ H : ℝ)
    (t n : ℕ) (J : ℤ) (w v : Space p.d) :
    i11Law p {h | ¬ o1densWin m
        (o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit t n} ≤
      i11Law p {h | ¬ o1densWin m
        (o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ J) (w - v) h).bit t n} := by
  have hb := o1dens_bit_shift p D hE hc (o1persMenuAnn m) (fun i => o1pers3_rad_pos m i) E0 a C₀ H J w v
  have hsub : ∀ᵐ h ∂i11Law p,
      h ∈ {h | ¬ o1densWin m (o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit t n} →
      h ∈ tlShift v ⁻¹' {h | ¬ o1densWin m
        (o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ J) (w - v) h).bit t n} := by
    filter_upwards [hb] with h hb
    intro hbad hgood
    exact hbad (o1dens_win_mono m hb hgood)
  calc _ ≤ i11Law p (tlShift v ⁻¹' {h | ¬ o1densWin m
          (o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ J) (w - v) h).bit t n}) :=
        measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) {h | ¬ o1densWin m
          (o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ J) (w - v) h).bit t n} :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = _ := by rw [tl_map_shift p v]

/-! ## §2. The menu cube of a label -/

/-- **The placed menu cube is the rounded label centre**: at the frame `v₀ = 2·64^{J+t}·(1, …, 1)` and scale
`64^J`, the menu cube of unit level `u ≤ min(0, t)` with grid index `g − 16d·64^{t−u}·(1, …, 1)` is centred at
`δ_{J+u} g`. -/
theorem o1dens_centre {d : ℕ} (hd : 0 < d) (J : ℤ) (t : ℕ) {u : ℤ} (hu0 : u ≤ 0) (hut : u ≤ t)
    (g : Fin d → ℤ) :
    t18o1Pt ((2 * (64 : ℝ) ^ (J + t)) • o1annOne d) ((64 : ℝ) ^ J)
        (ratPt (o1densCube d ((-u).toNat,
          fun l => g l - 16 * (d : ℤ) * 64 ^ ((t : ℤ) - u).toNat)).1) =
      ratPt (fun l => o1annDelta d (J + u) * (g l : ℚ)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hk : -(((-u).toNat : ℕ) : ℤ) = u := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -u), neg_neg]
  have hn : ((((t : ℤ) - u).toNat : ℕ) : ℤ) = (t : ℤ) - u := Int.toNat_of_nonneg (by omega)
  have hpow : (64 : ℝ) ^ ((t : ℤ) - u).toNat = (64 : ℝ) ^ ((t : ℤ) - u) := by
    rw [← zpow_natCast, hn]
  have e1 : (64 : ℝ) ^ (J + (t : ℤ)) = (64 : ℝ) ^ J * (64 : ℝ) ^ u * (64 : ℝ) ^ ((t : ℤ) - u) := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  have e2 : (64 : ℝ) ^ (J + u) = (64 : ℝ) ^ J * (64 : ℝ) ^ u := zpow_add₀ (by norm_num) J u
  ext l
  simp only [t18o1Pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, o1ann_one_apply]
  rw [o1dens_cube_centre, o1ann_ratPt_apply]
  simp only [hk]
  push_cast
  rw [o1ann_delta_cast, hpow, e1, e2]
  field_simp
  ring

/-! ## §3. The window tail -/

/-- **Lemma 2.9 one level up: the window tail.** Constants `(a, C₀, H)` of the success event and `(C_w, a_w)` of the
concentration such that, for every window `(t, n)` with `n ≥ 2`, `n ≥ t + 1`, every scale `64^J` and centre `w`, the
window fails with probability `≤ C_w e^{-a_w (n+1)}`. -/
theorem o1dens_win_tail (p : Parameters) (hQ : 0 < Q p) (D : Rule p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) (E0 : Finset (Space p.d))
    (hE0 : ∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) :
    ∃ a C₀ H : ℝ, 0 < a ∧ 0 ≤ C₀ ∧ 0 ≤ H ∧ ∃ Cw aw : ℝ, 0 < aw ∧
      ∀ t n : ℕ, 2 ≤ n → t + 1 ≤ n → ∀ (J : ℤ) (w : Space p.d),
        i11Law p {h | ¬ o1densWin (o1densMenu p.d)
          (o1cfgAt p D E c (o1persMenuAnn (o1densMenu p.d)) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit t n} ≤
          ENNReal.ofReal (Cw * Real.exp (-aw * ((n : ℝ) + 1))) := by
  have hd2 : 2 ≤ p.d := i11_two_le_dim p
  have hd0 : 0 < p.d := by omega
  have hdR : (2 : ℝ) ≤ p.d := by exact_mod_cast hd2
  have hp : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  -- bounded balls
  have hs : S11.S11StdCappedInput p := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have HH := S01.s09_xferS11InputsA_holds p hQ hs
  have hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA HH E hE
  -- the per-label budget of Lemma 2.9 at the shifted locality constants
  have hab : (1 / 2 : ℝ) < 64 * o1annB p.d := by
    unfold o1annB; have := Real.sqrt_nonneg (p.d : ℝ); linarith
  obtain ⟨q₀, hq₀, hconcAll⟩ := t18pdb_denseWorking_of_locality p (by norm_num : (0 : ℝ) < 1 / 2) hab
  set L : ℝ := 1 + (o1annSites p.d).card + Fintype.card (O1AnnPairIdx p.d E0) with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨K, hK, a, C, M, ha, hC, hM, htail⟩ :=
    o1ann_lab_tail p hQ hE hc E0 hE0 (β := q₀ / L) (div_pos hq₀ hL0)
  set Work := o1annWork p E c E0 a C K M with hWork
  set Work' : Distribution p.d → Space p.d → ℤ → Prop := fun g z j => Work g z (j + 1) with hWork'
  have hloc : T18PDbWorkingLocality p (1 / 2) (64 * o1annB p.d) Work' :=
    o1pers4_locality_shift (by norm_num)
      (o1ann_locality p hEpre hBE c E0 a C K M (fun l => (hK l).1) (fun l => (hK l).2))
  have hG : ∀ j : ℤ, j ∈ t18pdbGoodLevels p q₀ Work' := by
    intro j z
    have := htail (o1annC0 z (j + 1)) (o1annRho (j + 1))
    rwa [show L * (q₀ / L) = q₀ by field_simp] at this
  obtain ⟨Cw, aw, haw, hcw⟩ := hconcAll Work' hloc
  set Mt := ∑ l, M l with hMtdef
  have hMt : 0 ≤ Mt := Finset.sum_nonneg fun l _ => (hM l).le
  refine ⟨a, 2 * (C : ℝ) + 1, 2 * (C : ℝ) * (Mt + 1) + 2 * Mt + 2, ha, by positivity,
    by positivity, Cw, aw, haw, ?_⟩
  intro t n hn2 htn J w
  set m := o1densMenu p.d with hm
  set v₀ : Space p.d := (2 * (64 : ℝ) ^ (J + t)) • o1annOne p.d with hv₀
  refine (o1dens_win_shift_le p D hE hc m E0 a _ _ t n J w (w - v₀)).trans ?_
  rw [sub_sub_cancel]
  -- Lemma 2.9 at `R = 64^{J+t}`, `ε = 64^{-n}`
  set R : ℝ := (64 : ℝ) ^ (J + t) with hR
  set ε : ℝ := (64 : ℝ) ^ (-(n : ℤ)) with hε
  have hJset : scaleWin ε R = ↑(Finset.Icc (J + t - 2 * n) (J + t - n)) := o1ann_scaleWin (J + t) n
  have hcard : (scaleWin ε R).ncard = n + 1 := by rw [hJset]; exact o1ann_ncard_Icc (J + t) n
  have hε0 : 0 < ε := hp _
  have hε64 : ε < 1 / 64 := by
    calc ε ≤ (64 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4096 := by norm_num
      _ < 1 / 64 := by norm_num
  have hbound := hcw R (hp _) ε hε0 hε64 (scaleWin ε R) subset_rfl (fun j _ => hG j)
    (by rw [hcard]; push_cast; linarith)
  rw [hcard] at hbound
  refine le_trans ?_ (hbound.trans (ENNReal.ofReal_le_ofReal (by push_cast; exact le_rfl)))
  refine measure_mono_ae ?_
  filter_upwards [hBE] with h hmbb
  intro hbad hgood
  apply hbad
  have hval : Continuous (E h).toExtMetric.val := t18wl_continuous_val_of_mbb (E h) hmbb
  have hs0 : 0 < i11RawUnit p c ((64 : ℝ) ^ J) v₀ h := mul_pos (hc _ (hp J)).1 (Real.exp_pos _)
  -- every window point
  intro x hx
  set X := t18o1Pt v₀ ((64 : ℝ) ^ J) x with hXdef
  have hRJ : R = (64 : ℝ) ^ J * (64 : ℝ) ^ (t : ℤ) := by rw [hR, zpow_add₀ (by norm_num)]
  have hX : X ∈ cappedConstraint (0 : Space p.d) R := by
    have hv0 : cubicalRadius v₀ = 2 * R := by
      rw [hv₀, cubicalRadius_smul, o1ann_cr_one hd0, abs_of_pos (by have := hp (J + t); positivity)]
      ring
    have hxs : cubicalRadius ((64 : ℝ) ^ J • x) ≤ R := by
      rw [cubicalRadius_smul, abs_of_pos (hp J), hRJ]
      exact mul_le_mul_of_nonneg_left hx (hp J).le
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
    refine ⟨?_, ?_⟩ <;> rw [e] <;> nlinarith [hp (J + t)]
  have hcnt := hgood X hX
  try rw [hcard] at hcnt
  classical
  set GF : Finset ℤ := (Finset.Icc (J + t - 2 * n) (J + t - n)).filter
    (fun j => ∃ z, cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work' h z j) with hGF
  have hGFeq : {j ∈ scaleWin ε R | ∃ z, cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work' h z j} =
      ↑GF := by
    ext j
    simp only [hJset, hGF, Finset.coe_filter, mem_ofPred_eq, Finset.mem_coe]
  rw [hGFeq, Set.ncard_coe_finset] at hcnt
  refine hcnt.trans (Nat.mul_le_mul_left 2 ?_)
  refine Finset.card_le_card_of_injOn (fun j => j + 1 - J) (fun j hj => ?_)
    (fun j _ k _ hjk => by simp only at hjk; omega)
  rw [Finset.mem_coe] at hj
  beta_reduce
  obtain ⟨hjI, z, hzX, hzW⟩ := Finset.mem_filter.1 hj
  have hjI' := Finset.mem_Icc.1 hjI
  set u : ℤ := j + 1 - J with hu
  have hu0 : u ≤ 0 := by omega
  have hut : u ≤ (t : ℤ) := by omega
  have hJu : J + u = j + 1 := by omega
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  -- the menu cube
  set g' : Fin p.d → ℤ := fun l => round (z l / (o1annDelta p.d (j + 1) : ℝ)) -
    16 * (p.d : ℤ) * 64 ^ ((t : ℤ) - u).toNat with hg'
  set i : ℕ := (o1densIdx p.d).symm ((-u).toNat, g') with hi
  have hmi : m i = o1densCube p.d ((-u).toNat, g') := o1dens_menu_symm _
  have hk : -(((-u).toNat : ℕ) : ℤ) = u := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -u), neg_neg]
  have hrad : (((m i).2.1 : ℚ) : ℝ) = 2 * (64 : ℝ) ^ u := by
    rw [hmi, o1dens_cube_rad, hk]
  have hcen : t18o1Pt v₀ ((64 : ℝ) ^ J) (o1persMenuAnn m i).1 =
      ratPt (o1annC0 z (j + 1)) := by
    show t18o1Pt v₀ ((64 : ℝ) ^ J) (ratPt (m i).1) = _
    rw [hmi, hv₀, o1dens_centre hd0 J t hu0 hut, hJu]
    rfl
  have hpj : (64 : ℝ) ^ (j + 1) = (64 : ℝ) ^ J * (64 : ℝ) ^ u := by
    rw [← hJu, zpow_add₀ (by norm_num)]
  have hρ : (64 : ℝ) ^ J * (o1persMenuAnn m i).2 = ((o1annRho (j + 1)).1 : ℝ) := by
    show (64 : ℝ) ^ J * (((m i).2.1 : ℚ) : ℝ) = _
    rw [hrad, o1ann_rho_cast, hpj]
    ring
  refine ⟨i, hrad, ?_, ?_⟩
  · -- the bit
    rw [o1cfgAt_bit_iff_placed p D E c (o1persMenuAnn m) E0 a _ _ (hp J) v₀ h hs0 i]
    have hanc : (fun e => t18o1Pt v₀ ((64 : ℝ) ^ J) ((o1persMenuAnn m i).1 +
          (o1persMenuAnn m i).2 • e)) '' (E0 : Set (Space p.d)) =
        o1annPsi (o1annC0 z (j + 1)) (o1annRho (j + 1)) '' (E0 : Set (Space p.d)) := by
      refine Set.image_congr fun e _ => ?_
      have h1 : t18o1Pt v₀ ((64 : ℝ) ^ J) ((o1persMenuAnn m i).1 + (o1persMenuAnn m i).2 • e) =
          t18o1Pt v₀ ((64 : ℝ) ^ J) (o1persMenuAnn m i).1 +
            ((64 : ℝ) ^ J * (o1persMenuAnn m i).2) • e := by
        unfold t18o1Pt
        rw [smul_add, smul_smul]
        abel
      rw [h1, hcen, hρ]
      rfl
    rw [hcen, hρ, hanc]
    have hunit : 0 < i11RawUnit p c ((o1annRho (j + 1)).1 : ℝ) (ratPt (o1annC0 z (j + 1))) h := by
      have hr0 : (0 : ℝ) < ((o1annRho (j + 1)).1 : ℝ) := by exact_mod_cast (o1annRho (j + 1)).2
      exact mul_pos (hc _ hr0).1 (Real.exp_pos _)
    exact o1ann_succ_of_lab p hC (fun l => (hK l).2) (fun l => (hM l).le) hval hunit hzW
  · -- the closeness `|x − c| ≤ ρ/32`
    rw [hrad]
    have h1 := o1ann_cr_place v₀ (hp J) x (ratPt (m i).1)
    have hc' : t18o1Pt v₀ ((64 : ℝ) ^ J) (ratPt (m i).1) = ratPt (o1annC0 z (j + 1)) := hcen
    rw [← hXdef, hc'] at h1
    have h2 := cubicalRadius_sub_le X z (ratPt (o1annC0 z (j + 1)))
    have h3 := o1ann_round hd0 z (j + 1)
    have h5 : (64 : ℝ) ^ (j + 1) / (16 * p.d) ≤ (64 : ℝ) ^ (j + 1) / 32 := by
      apply div_le_div_of_nonneg_left (hp _).le (by norm_num); linarith
    have hj1 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    have h6 : (64 : ℝ) ^ J * cubicalRadius (x - ratPt (m i).1) ≤
        (64 : ℝ) ^ J * (2 * (64 : ℝ) ^ u / 32) := by
      rw [← h1]
      have : (64 : ℝ) ^ J * (2 * (64 : ℝ) ^ u / 32) = (64 : ℝ) ^ (j + 1) / 16 := by
        rw [hpj]; ring
      rw [this]
      have := hp j
      linarith
    exact le_of_mul_le_mul_left h6 (hp J)

end PositiveQMetric

#print axioms PositiveQMetric.o1dens_bit_shift
#print axioms PositiveQMetric.o1dens_win_shift_le
#print axioms PositiveQMetric.o1dens_centre
#print axioms PositiveQMetric.o1dens_win_tail
