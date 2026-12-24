import AlmostSureLFPP.PrtRec
import AlmostSureLFPP.LimDet
import PositiveQMetric.S17.Comparison
import PositiveQMetric.S16.LocalContacts

/-!
# Step C11: limits of path metrics with true contact in small shells (one realization)

`T_n` is the path metric of `φ_n`, `T_n → L` in the lsc topology, `L` is comparable with a metric `D` whose finite curves are Euclidean continuous and which is infinite at infinity. For the cutoffs we know contact in many shells at every level `m`, for `n ≥ n(m)` (`Sh`).
* `Cfg.tri`: `L` satisfies the triangle inequality: the two almost shortest curves are joined at the point in the middle by the shells of `T_n` around it. Without shells of `T_n` this is false in general.
* `Cfg.met`: `L` as an element of `LSCMetric`; `Cfg.length`: it is a length metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (isCurve_sub len_mono cbox_trans cbox_le cbox_symm exists_exit)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal NNReal unitInterval

namespace AlmostSureLFPP.Bor
variable {d : ℕ}

/-- **contact in small shells**: for every level `m` (large, depending on the cube) the metrics `T_n`, `n ≥ n(m)`, have the shells of the level `m` -/
def Sh (T : ℕ → ExtMetric (Space d)) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, Prt.Shells (T n) m R C

structure Cfg (ψ : ℝ) (φ : ℕ → C(Space d, ℝ)) (L : LSC d) (D : LSCMetric (Space d)) : Prop where
  pos : 0 < ψ
  conv : Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 L)
  comp : ∃ K : ℝ, 0 < K ∧ ∀ p, D p ≤ ENNReal.ofReal K * L p ∧ L p ≤ ENNReal.ofReal K * D p
  cont : EucCont D.toExtMetric
  far : ∀ (x : Space d) (c : ℝ), ∃ R : ℝ, ∀ v, v ∉ obox 0 R → ENNReal.ofReal c < D (x, v)
  sh : Sh fun n => pathMet ψ (φ n)

variable {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {L : LSC d} {D : LSCMetric (Space d)}

theorem Cfg.sub (h : Cfg ψ φ L D) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Cfg ψ (fun n => φ (s n)) L D :=
  ⟨h.pos, h.conv.comp hs, h.comp, h.cont, h.far, let ⟨C, hC, H⟩ := h.sh; ⟨C, hC, fun R => (H R).mono fun _ hm => hs.eventually hm⟩⟩

theorem Cfg.le_of (h : Cfg ψ φ L D) {x y : ℕ → Space d} {x₀ y₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) {c : ℝ≥0∞}
    (hc : ∃ᶠ n in atTop, pathMet ψ (φ n) (x n, y n) ≤ c) : L (x₀, y₀) ≤ c :=
  (Appendix.EpigraphFun.le_liminf_of_tendsto h.conv (fun n => (x n, y n)) _ (hx.prodMk_nhds hy)).trans (liminf_le_of_frequently_le' hc)

theorem Cfg.recov (h : Cfg ψ φ L D) (x y : Space d) : ∃ p q : ℕ → Space d, Tendsto p atTop (𝓝 x) ∧ Tendsto q atTop (𝓝 y) ∧ Tendsto (fun n => pathMet ψ (φ n) (p n, q n)) atTop (𝓝 (L (x, y))) := by
  obtain ⟨z, hz, hT⟩ := ((lsc_tendsto_iff _ _).1 h.conv).2 (x, y)
  exact ⟨fun n => (z n).1, fun n => (z n).2, hz.fst_nhds, hz.snd_nhds, hT⟩

/-- **the triangle inequality** -/
theorem Cfg.tri (h : Cfg ψ φ L D) (x z y : Space d) : L (x, y) ≤ L (x, z) + L (z, y) := by
  by_cases hx : x = z
  · subst hx; exact le_add_self
  by_cases hy : y = z
  · subst hy; exact le_self_add
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨f1, f2⟩ := ENNReal.add_lt_top.1 hfin
  set A := (L (x, z)).toReal with hA
  set B := (L (z, y)).toReal with hB
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have eA : L (x, z) = ENNReal.ofReal A := (ENNReal.ofReal_toReal f1.ne).symm
  have eB : L (z, y) = ENNReal.ofReal B := (ENNReal.ofReal_toReal f2.ne).symm
  obtain ⟨p, q, hp, hq, h1⟩ := h.recov x z
  obtain ⟨q', r, hq', hr, h2⟩ := h.recov z y
  rw [eA] at h1
  rw [eB] at h2
  have h1' := h1.eventually (gt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith : A < A + ε / 3)))
  have h2' := h2.eventually (gt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith : B < B + ε / 3)))
  obtain ⟨C, hC, hS⟩ := h.sh
  obtain ⟨i, hi⟩ := Prt.exists_coord hx
  obtain ⟨i', hi'⟩ := Prt.exists_coord hy
  obtain ⟨R, hR⟩ := exists_nat_ge (‖z‖ + 1)
  have hlim : Tendsto (fun k : ℕ => (1 + 16 * C / k) * ((A + ε / 3) + (B + ε / 3))) atTop (𝓝 ((1 + 0) * ((A + ε / 3) + (B + ε / 3)))) := (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).mul_const _
  have hAB : (1 + 0) * ((A + ε / 3) + (B + ε / 3)) < A + B + ε := by rw [add_zero, one_mul]; linarith
  obtain ⟨m, hSh, hr1, hr2, hm, hm1⟩ := ((hS R).and ((Prt.eventually_rad (by linarith : 0 < |x i - z i| / 4)).and ((Prt.eventually_rad (by linarith : 0 < |y i' - z i'| / 4)).and
    ((hlim.eventually (Iio_mem_nhds hAB)).and (eventually_ge_atTop 1))))).exists
  obtain ⟨w, ⟨hw1, hw2⟩, hzw⟩ := Prt.exists_mesh m (Acv.mem_cbox_norm z)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have h5 := Prt.rad_pos m
  have hn : ∀ {x : Space d} {p : ℕ → Space d}, Tendsto p atTop (𝓝 x) → ∀ᶠ n in atTop, p n ∈ cbox x (rad m / 1000) := fun hp => hp.eventually (Acv.cbox_mem_nhds _ (by positivity))
  have key : ∀ᶠ n in atTop, pathMet ψ (φ n) (p n, r n) ≤ ENNReal.ofReal (A + B + ε) := by
    filter_upwards [h1', h2', hSh, hn hp, hn hq, hn hq', hn hr] with n k1 k2 k3 k4 k5 k6 k7
    obtain ⟨S, hcard, hSj⟩ := k3 w ⟨hw1, cbox_le hw2 hR⟩
    have hS0 : (0 : ℝ) < S.card := by linarith
    have hin : ∀ {q : Space d}, q ∈ cbox z (rad m / 1000) → ∀ j ∈ S, q ∈ cbox w (rad j) := fun hq j hj => cbox_le (cbox_trans hq hzw) (by linarith [Prt.rad_anti (hSj j hj).2.1])
    refine (Prt.join_near Jon.main_a (pathMet_isLength ψ (φ n)) (Acv.eucCont_pathMet ψ (φ n)) (Finset.card_pos.1 (by exact_mod_cast hS0)) hC (fun j hj => (hSj j hj).2.2) k1 k2 (hin k5) (hin k6)
      (fun j hj => Prt.far (hSj j hj).2.1 (hr1 j (hSj j hj).1) hzw k4) (fun j hj => Prt.far (hSj j hj).2.1 (hr2 j (hSj j hj).1) hzw k7)).trans ?_
    have hcS : 0 ≤ C / S.card := div_nonneg hC hS0.le
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_of_lt hm))
    have h7 : C / S.card ≤ 16 * C / m := by
      rw [div_le_div_iff₀ hS0 hm0]
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine (h.le_of hp hr key.frequently).trans (le_of_eq ?_)
  rw [eA, eB, ← ENNReal.ofReal_add hA0 hB0, ENNReal.ofReal_add (by linarith) hε'.le, ENNReal.ofReal_coe_nnreal]

/-- **`L` is a metric** -/
def Cfg.met (h : Cfg ψ φ L D) : LSCMetric (Space d) := ⟨fun p => L p, ⟨fun x => by
    obtain ⟨K, -, hK⟩ := h.comp
    have h1 := (hK (x, x)).2
    rw [show D (x, x) = 0 from D.toExtMetric.self x, mul_zero] at h1
    exact le_antisymm h1 bot_le, fun x y h0 => by
    obtain ⟨K, -, hK⟩ := h.comp
    have h1 := (hK (x, y)).1
    rw [show L (x, y) = 0 from h0, mul_zero] at h1
    exact (D.toExtMetric.eq_zero_iff x y).1 (le_antisymm h1 bot_le), fun x y => by
    have key : ∀ x y, L (x, y) ≤ L (y, x) := fun x y => by
      obtain ⟨p, q, hp, hq, h1⟩ := h.recov y x
      refine (Appendix.EpigraphFun.le_liminf_of_tendsto h.conv (fun n => (q n, p n)) _ (hq.prodMk_nhds hp)).trans (le_of_eq ?_)
      rw [← h1.liminf_eq]
      exact congrArg (fun u => liminf u atTop) (funext fun n => (pathMet ψ (φ n)).comm _ _)
    exact le_antisymm (key x y) (key y x), fun x z y => h.tri x z y⟩, L.2⟩

theorem Cfg.met_apply (h : Cfg ψ φ L D) (p : Space d × Space d) : h.met p = L p := rfl

/-- comparable metrics have the same finite curves -/
theorem curve_of_le {E F : ExtMetric (Space d)} {K : ℝ} (hK : 0 < K) (h : ∀ p, F p ≤ ENNReal.ofReal K * E p) {P : ℝ → Space d} {a b : ℝ} (hP : E.IsCurve P a b) (hL : E.len P a b ≠ ∞) :
    F.IsCurve P a b ∧ F.len P a b ≠ ∞ ∧ F.len P a b ≤ ENNReal.ofReal K * E.len P a b := by
  have h1 := ExtMetric.len_le_mul_of_dist_le (fun x y => h (x, y)) P a b
  exact ⟨s16_isCurve_of_le_mul E F hK (fun x y => h (x, y)) hP, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL) h1, h1⟩

theorem Cfg.eucCont (h : Cfg ψ φ L D) : EucCont h.met.toExtMetric := fun P a b hP hL => by
  obtain ⟨K, hK, H⟩ := h.comp
  obtain ⟨h1, h2, -⟩ := curve_of_le (E := h.met.toExtMetric) (F := D.toExtMetric) hK (fun p => (H p).1) hP hL
  exact h.cont P a b h1 h2

/-- **curves of bounded length which start near `x₀` stay in one cube** -/
theorem Cfg.stay (h : Cfg ψ φ L D) {x : ℕ → Space d} {x₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) (c : ℝ) : ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∀ (P : ℝ → Space d) (a b : ℝ),
    (pathMet ψ (φ n)).IsCurve P a b → P a = x n → (pathMet ψ (φ n)).len P a b ≤ ENNReal.ofReal c → MapsTo P (Icc a b) (cbox 0 R) := by
  obtain ⟨K, hK, H⟩ := h.comp
  obtain ⟨R₀, hR₀⟩ := h.far x₀ (K * max c 0)
  set R := max R₀ (‖x₀‖ + 1) with hRdef
  have hR1 : ‖x₀‖ + 1 ≤ R := le_max_right _ _
  refine ⟨R, by linarith [norm_nonneg x₀], ?_⟩
  by_contra hcon
  obtain ⟨s, hs, hP⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually (hx.eventually (Acv.cbox_mem_nhds x₀ one_pos)))
  have key : ∀ n, ∃ v ∈ lsph (0 : Space d) R, pathMet ψ (φ (s n)) (x (s n), v) ≤ ENNReal.ofReal c := fun n => by
    obtain ⟨h1, h2⟩ := hP n
    push Not at h1
    obtain ⟨P, a, b, hc, ha, hl, hm⟩ := h1
    obtain ⟨t, ht, hout⟩ : ∃ t ∈ Icc a b, P t ∉ cbox 0 R := by simpa only [MapsTo, not_forall, exists_prop] using hm
    have hin : P a ∈ cbox 0 R := by rw [ha]; exact cbox_le (cbox_trans h2 (Acv.mem_cbox_norm x₀)) (by linarith)
    obtain ⟨t', ht', -, h3⟩ := exists_exit ht.1 ((Acv.eucCont_pathMet ψ _ P a b hc (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl)).mono (Icc_subset_Icc le_rfl ht.2)) hin fun h' => hout (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h')
    exact ⟨P t', h3, ha ▸ (Acv.dist_le_len_sub ⟨ht'.1, ht'.2.trans ht.2⟩).trans hl⟩
  choose v hv hvc using key
  obtain ⟨v₀, hv₀, t, ht, htv⟩ := (isCompact_lsph (0 : Space d) R).tendsto_subseq hv
  have h1 := ((h.sub hs.tendsto_atTop).sub ht.tendsto_atTop).le_of ((hx.comp hs.tendsto_atTop).comp ht.tendsto_atTop) htv (Eventually.of_forall fun n => hvc (t n)).frequently
  have h2 := hR₀ v₀ fun h' => hv₀.2 fun i => (h' i).trans_le (le_max_left _ _)
  refine absurd h2 (not_lt.2 ((H _).1.trans ((mul_le_mul_right h1 _).trans ?_)))
  rw [← ENNReal.ofReal_mul hK.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hK.le)

theorem isLength_of_curves (E : ExtMetric (Space d)) (h : ∀ (x y : Space d) (c : ℝ≥0), E (x, y) < c → ∃ (P : ℝ → Space d) (a b : ℝ), E.IsCurve P a b ∧ P a = x ∧ P b = y ∧ E.len P a b ≤ c) : E.IsLength := by
  intro x y
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
    obtain ⟨c, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.2 hε).ne')
    obtain ⟨P, a, b, hP, rfl, rfl, hl⟩ := h x y c h1
    have h3 := NonposCharge.Proofs.intDist_le_len (D := E) (U := univ) hP (mapsTo_univ _ _)
    rw [NonposCharge.intDist, show E.pt '' univ = univ from image_univ_of_surjective fun z => ⟨E.val z, rfl⟩] at h3
    exact h3.trans (hl.trans h2.le)
  · have h3 := Acv.le_intDist E univ x y
    rwa [NonposCharge.intDist, show E.pt '' univ = univ from image_univ_of_surjective fun z => ⟨E.val z, rfl⟩] at h3

/-- **`L` is a length metric**: limits of almost shortest curves -/
theorem Cfg.length (h : Cfg ψ φ L D) : h.met.toExtMetric.IsLength := by
  refine isLength_of_curves _ fun x y c hxy => ?_
  obtain ⟨p, q, hp, hq, h1⟩ := h.recov x y
  obtain ⟨R, hR0, hR⟩ := h.stay hp c
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.and (h1.eventually (gt_mem_nhds hxy)))
  have hN' : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  have h' := h.sub hN'
  have key : ∀ n, ∃ P : C(I, Space d), P 0 = p (n + N) ∧ P 1 = q (n + N) ∧ (∀ s, P s ∈ cbox (0 : Space d) R) ∧ ∀ s t, pathMet ψ (φ (n + N)) (P s, P t) ≤ ENNReal.ofReal (c * dist s t) := fun n => by
    obtain ⟨h2, h3⟩ := hN (n + N) (Nat.le_add_left _ _)
    obtain ⟨P, a, b, hP, ha, hb, hl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt (pathMet_isLength ψ (φ (n + N))) h3
    have hm := h2 P a b hP ha (hl.le.trans (by rw [ENNReal.ofReal_coe_nnreal]))
    obtain ⟨Q, hQ, hQ0, hQ1, hQt, hQl⟩ := Loc.exists_unit_param _ hP hl.ne_top
    have hQc := Acv.eucCont_pathMet ψ (φ (n + N)) Q 0 1 hQ (by rw [hQl 0 1 le_rfl zero_le_one le_rfl]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl.ne_top)
    have hs : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → pathMet ψ (φ (n + N)) (Q s, Q t) ≤ ENNReal.ofReal (c * |s - t|) := fun s t h4 h5 h6 => by
      refine ((ExtMetric.le_len _ Q h5).trans_eq (hQl s t h4 h5 h6)).trans ((mul_le_mul_right hl.le _).trans_eq ?_)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h5), ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal, mul_comm]
    refine ⟨⟨fun s => Q s, hQc.domRestrict⟩, hQ0.trans ha, hQ1.trans hb, fun s => ?_, fun s t => ?_⟩
    · obtain ⟨u, hu, hu'⟩ : Q s ∈ tr P a b := hQt ▸ mem_image_of_mem _ s.2
      change Q s ∈ cbox 0 R
      rw [← hu']; exact hm hu
    · change pathMet ψ (φ (n + N)) (Q s, Q t) ≤ ENNReal.ofReal (c * |(s : ℝ) - t|)
      rcases le_total (s : ℝ) t with h4 | h4
      · exact hs s t s.2.1 h4 t.2.2
      · rw [ExtMetric.comm, abs_sub_comm]; exact hs t s t.2.1 h4 s.2.2
  choose F hF0 hF1 hFR hFl using key
  have hS := isCompact_cbox (0 : Space d) R
  have hsep : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, ε ≤ dist x y → ENNReal.ofReal b < pathMet ψ (φ (n + N)) (x, y) := fun ε hε => by
    obtain ⟨b, hb, hbE⟩ := h.met.compact_pair_separation hS hε
    have hA : IsCompact ((cbox (0 : Space d) R ×ˢ cbox (0 : Space d) R) ∩ {p : Space d × Space d | ε ≤ dist p.1 p.2}) := (hS.prod hS).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    exact ⟨b / 2, half_pos hb, (Loc.eventually_gt h'.conv hA (B := ENNReal.ofReal (b / 2)) fun p hp => ((ENNReal.ofReal_lt_ofReal_iff hb).2 (half_lt_self hb)).trans_le (hbE p.1 hp.1.1 p.2 hp.1.2 hp.2)).mono
      fun n hn x hx y hy hxy => hn (x, y) ⟨⟨hx, hy⟩, hxy⟩⟩
  obtain ⟨s, hs, Q, hQ⟩ := Loc.exists_unif_subseq hS F hFR (Loc.equicontinuous_of_sep (fun n => pathMet ψ (φ (n + N))) F hFR c.2 hsep hFl)
  let g : ℝ → Space d := fun t => Q (projIcc 0 1 zero_le_one t)
  have hst := hs.tendsto_atTop
  obtain ⟨h2, h3⟩ := NonposCharge.Proofs.S10Loc.len_le_of_lipschitz (E := h.met.toExtMetric) (R := g) (c := c) fun u hu v hv => by
    have h4 := (h'.sub hst).le_of (hQ.tendsto_at (projIcc 0 1 zero_le_one u)) (hQ.tendsto_at (projIcc 0 1 zero_le_one v)) (Eventually.of_forall fun n => hFl (s n) _ _).frequently
    refine h4.trans (le_of_eq ?_)
    rw [projIcc_of_mem _ hu, projIcc_of_mem _ hv, ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
    rfl
  refine ⟨g, 0, 1, h2, ?_, ?_, h3⟩
  · have e : g 0 = Q 0 := congrArg Q (projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩)
    rw [e]
    have h5 := hQ.tendsto_at 0
    simp only [hF0] at h5
    exact tendsto_nhds_unique h5 ((hp.comp hN').comp hst)
  · have e : g 1 = Q 1 := congrArg Q (projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩)
    rw [e]
    have h5 := hQ.tendsto_at 1
    simp only [hF1] at h5
    exact tendsto_nhds_unique h5 ((hq.comp hN').comp hst)

theorem Cfg.regular (h : Cfg ψ φ L D) : IsLocallyRegular h.met.toExtMetric := Lcz.regular_of_curves _ h.length h.eucCont

end AlmostSureLFPP.Bor
