import AlmostSureLFPP.NogDet
import AlmostSureLFPP.NzrMetric

/-!
# Step B9a: no gain for a known limit

`Near` with `C = 1` for ONE direction `g = f_i` with `|g| ≤ η` on `C_{2s}`, here `s = 1`, is enough: along a subsequence `e^{ψg}T_n → e^{ψg}·D` almost surely. Crossing costs are local, so with `c = e^{2ψη}`
* `D(C_a, ∂C_b) ≤ c m` if `T_n(C_a, ∂C_b) ≤ m` for large `n` (`lower_limit`);
* `limsup T_n(C_{a+ρ}, ∂C_{b-ρ}) ≤ c D(C_a, ∂C_b)` (`upper_limit`).
Partners with factor `k`, `k c < 1`, in either direction give `D(C_{1+2ρ}, ∂C_{2-2ρ}) ≤ k c D(C_1, ∂C_2)` for all small `ρ`, so `D(C_1, ∂C_2) ≤ k c D(C_1, ∂C_2)`; but this cost is in `(0,∞)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Nog
open Skel
variable {d : ℕ}

theorem pos_of_isLQGMetric {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : 0 < ψ := by
  cases hD with
  | plane hψ _ => exact hψ
  | higher hψ _ _ => exact hψ

/-! ### Limits of crossing costs, one realization -/

section Det
variable {D : LSCMetric (Space d)} {ψ η a b : ℝ} {g : C(Space d, ℝ)}

/-- the crossing cost of `ewLSC ψ g D` is that of `D` up to the factor `e^{ψη}`, in both cases of its definition -/
theorem cross_ewLSC (hD : IsLocallyRegular D.toExtMetric) (ha : 0 < a) (hab : a < b) (hψ : 0 ≤ ψ) (hη : 0 ≤ η) (hg : ∀ x ∈ cbox (0 : Space d) b, |g x| ≤ η) :
    crossT (ewLSC ψ g D) a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * crossT D a b ∧ crossT D a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * crossT (ewLSC ψ g D) a b := by
  by_cases h : LowerSemicontinuous (expWeight ψ g D)
  · have he : (ewLSC ψ g D : Space d × Space d → ℝ≥0∞) = W ψ D.toExtMetric g := by
      have h1 : ewLSC ψ g D = ⟨_, h⟩ := dite_eq_left h
      rw [h1]
      exact funext fun p => (weylMet_apply ((cont_w ψ g).comp hD.continuous_val) (fun _ => Real.exp_pos _) p).symm
    rw [he]
    exact ⟨cross_weyl_le hD ha hab hψ hg, le_cross_weyl hD ha hab hψ hg⟩
  · have he : (ewLSC ψ g D : Space d × Space d → ℝ≥0∞) = D := by
      have h1 : ewLSC ψ g D = D.toEpigraph := dite_eq_right h
      rw [h1]; rfl
    rw [he]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ψ * η)) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hψ hη))
    exact ⟨le_mul_of_one_le_left' h1, le_mul_of_one_le_left' h1⟩

theorem pLSC_add (φ g : C(Space d, ℝ)) : (pLSC ψ (φ + g) : Space d × Space d → ℝ≥0∞) = W ψ (pathMet ψ φ) g := by
  change (pathMet ψ (φ + g) : Space d × Space d → ℝ≥0∞) = _
  rw [NonposCharge.Proofs.pathMet_add]; rfl

variable {φ : ℕ → C(Space d, ℝ)}

theorem reg_path (ψ : ℝ) (φ : C(Space d, ℝ)) : IsLocallyRegular (pathMet ψ φ) := NonposCharge.Proofs.pathMet_isLocallyRegular ψ φ

theorem exp_sq (ψ η : ℝ) : ENNReal.ofReal (Real.exp (ψ * η)) * ENNReal.ofReal (Real.exp (ψ * η)) = ENNReal.ofReal (Real.exp (2 * (ψ * η))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, two_mul]

/-- lower bounds pass to the limit -/
theorem lower_limit (hD : IsLocallyRegular D.toExtMetric) (h : Tendsto (fun n => pLSC ψ (φ n + g)) atTop (𝓝 (ewLSC ψ g D))) (ha : 0 < a) (hab : a < b) (hψ : 0 ≤ ψ) (hη : 0 ≤ η)
    (hg : ∀ x ∈ cbox (0 : Space d) b, |g x| ≤ η) {m : ℝ≥0∞} (hm : ∀ᶠ n in atTop, crossT (pathMet ψ (φ n)) a b ≤ m) : crossT D a b ≤ ENNReal.ofReal (Real.exp (2 * (ψ * η))) * m := by
  have h1 : crossT (ewLSC ψ g D) a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * m := by
    refine (NonposCharge.Proofs.setDist_le_liminf h (isCompact_cbox (0 : Space d) a) (isCompact_lsph (0 : Space d) b)).trans (liminf_le_of_frequently_le' ?_)
    refine (hm.mono fun n hn => ?_).frequently
    rw [pLSC_add]
    exact (cross_weyl_le (reg_path ψ (φ n)) ha hab hψ hg).trans (mul_le_mul_right hn _)
  refine (cross_ewLSC hD ha hab hψ hη hg).2.trans ((mul_le_mul_right h1 _).trans_eq ?_)
  rw [← mul_assoc, exp_sq]

/-- upper bounds pass to the limit, with a loss `ρ` in the radii -/
theorem upper_limit (hd : 0 < d) (hD : IsLocallyRegular D.toExtMetric) (h : Tendsto (fun n => pLSC ψ (φ n + g)) atTop (𝓝 (ewLSC ψ g D))) (ha : 0 < a) (hψ : 0 ≤ ψ) (hη : 0 ≤ η)
    (hg : ∀ x ∈ cbox (0 : Space d) b, |g x| ≤ η) {ρ : ℝ} (hρ : 0 < ρ) (hab : a + ρ < b - ρ) :
    limsup (fun n => crossT (pathMet ψ (φ n)) (a + ρ) (b - ρ)) atTop ≤ ENNReal.ofReal (Real.exp (2 * (ψ * η))) * crossT D a b := by
  have hab' : a < b := by linarith
  have hbρ : 0 < b - ρ := by linarith
  have hg' : ∀ x ∈ cbox (0 : Space d) (b - ρ), |g x| ≤ η := fun x hx => hg x fun i => (hx i).trans (by linarith)
  have h1 : limsup (fun n => crossT (pLSC ψ (φ n + g)) (a + ρ) (b - ρ)) atTop ≤ crossT (ewLSC ψ g D) a b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_setDist_eq (ewLSC ψ g D).2 (isCompact_cbox (0 : Space d) a) (isCompact_lsph (0 : Space d) b) (cbox_nonempty ha.le) (lsph_nonempty hd (ha.trans hab').le)
    change _ ≤ setDist _ _ _
    rw [hxy]
    refine NonposCharge.Proofs.limsup_le_of_epigraph h (W := {x | ‖WithLp.ofLp x‖ < a + ρ} ×ˢ {y | b - ρ < ‖WithLp.ofLp y‖}) ?_ (fun n p hp => ?_) ⟨?_, ?_⟩
    · have hn : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
      exact (isOpen_lt hn continuous_const).prod (isOpen_lt continuous_const hn)
    · have hr := reg_path ψ (φ n + g)
      exact NonposCharge.Proofs.crossT_le_of_length hr.isLength hr.continuous_val (by linarith) hab ((NonposCharge.Proofs.mem_cbox_zero_iff (by linarith)).2 (le_of_lt hp.1)) fun hq =>
        not_le.2 (show b - ρ < _ from hp.2) ((NonposCharge.Proofs.mem_cbox_zero_iff hbρ.le).1 hq)
    · have := (NonposCharge.Proofs.mem_cbox_zero_iff ha.le).1 hx
      change ‖WithLp.ofLp x‖ < a + ρ
      linarith
    · have := (NonposCharge.Proofs.mem_lsph_zero_iff (ha.trans hab')).1 hy
      change b - ρ < ‖WithLp.ofLp y‖
      linarith
  have h2 : ∀ n, crossT (pathMet ψ (φ n)) (a + ρ) (b - ρ) ≤ ENNReal.ofReal (Real.exp (ψ * η)) * crossT (pLSC ψ (φ n + g)) (a + ρ) (b - ρ) := fun n => by
    rw [pLSC_add]; exact le_cross_weyl (reg_path ψ (φ n)) (by linarith) hab hψ hg'
  calc limsup (fun n => crossT (pathMet ψ (φ n)) (a + ρ) (b - ρ)) atTop
      ≤ limsup (fun n => ENNReal.ofReal (Real.exp (ψ * η)) * crossT (pLSC ψ (φ n + g)) (a + ρ) (b - ρ)) atTop := limsup_le_limsup (Eventually.of_forall h2)
    _ = ENNReal.ofReal (Real.exp (ψ * η)) * limsup (fun n => crossT (pLSC ψ (φ n + g)) (a + ρ) (b - ρ)) atTop := ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (ψ * η)) * (ENNReal.ofReal (Real.exp (ψ * η)) * crossT D a b) := mul_le_mul_right (h1.trans (cross_ewLSC hD ha hab' hψ hη hg).1) _
    _ = _ := by rw [← mul_assoc, exp_sq]

/-- `X ≤ v X`, `v < 1`, is impossible for `0 < X < ∞` -/
theorem no_gain {x v : ℝ≥0∞} (h0 : 0 < x) (h1 : x < ∞) (hv : v < 1) (h : x ≤ v * x) : False :=
  absurd h (not_le.2 (by simpa using ENNReal.mul_lt_mul_left h0.ne' h1.ne hv))

variable {k M : ℝ} {δ : ℕ → ℝ}

/-- the contradiction for partners of `D`-geodesics -/
theorem absurd_D (hd : 0 < d) (hD : IsLocallyRegular D.toExtMetric) (h : Tendsto (fun n => pLSC ψ (φ n + g)) atTop (𝓝 (ewLSC ψ g D))) (hψ : 0 ≤ ψ) (hη : 0 ≤ η) (hg : ∀ x ∈ cbox (0 : Space d) 2, |g x| ≤ η)
    (hk : ENNReal.ofReal k * ENNReal.ofReal (Real.exp (2 * (ψ * η))) < 1) (hδ : Tendsto δ atTop (𝓝 0)) (hP : ∀ᶠ n in atTop, GeoPart D.toExtMetric (pathMet ψ (φ n)) 2 M k (δ n))
    (h0 : 0 < crossT D 1 2) (hM : crossT D 1 2 ≤ ENNReal.ofReal M) : False := by
  refine no_gain h0 (hM.trans_lt ENNReal.ofReal_lt_top) hk (le_of_tendsto (tendsto_crossT_inner hd hD.isLength hD.continuous_val one_pos one_lt_two) ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ρ hρ
  refine (lower_limit (m := ENNReal.ofReal k * crossT D 1 2) hD h (by linarith [hρ.1]) (by linarith [hρ.2]) hψ hη (fun x hx => hg x fun i => (hx i).trans (by linarith [hρ.1])) ?_).trans_eq (by ring)
  filter_upwards [hP, hδ.eventually (gt_mem_nhds hρ.1)] with n h1 h2
  exact gain hD (reg_path ψ (φ n)) h1 one_pos le_rfl hM h2 hρ.1 (by linarith [hρ.2])

/-- the contradiction for partners of `T_n`-geodesics -/
theorem absurd_T (hd : 0 < d) (hD : IsLocallyRegular D.toExtMetric) (h : Tendsto (fun n => pLSC ψ (φ n + g)) atTop (𝓝 (ewLSC ψ g D))) (hψ : 0 ≤ ψ) (hη : 0 ≤ η) (hg : ∀ x ∈ cbox (0 : Space d) 2, |g x| ≤ η)
    (hk : ENNReal.ofReal k * ENNReal.ofReal (Real.exp (2 * (ψ * η))) < 1) (hδ : Tendsto δ atTop (𝓝 0)) (hP : ∀ᶠ n in atTop, GeoPart (pathMet ψ (φ n)) D.toExtMetric 2 M k (δ n))
    (h0 : 0 < crossT D 1 2) (hM : ENNReal.ofReal (Real.exp (2 * (ψ * η))) * crossT D 1 2 < ENNReal.ofReal M) : False := by
  have hfin : crossT D 1 2 < ∞ := lt_top_iff_ne_top.2 fun hx => by
    rw [hx, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at hM
    exact not_top_lt hM
  have hlim : Tendsto (fun ρ : ℝ => 2 * ρ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
    have h1 := ((by fun_prop : Continuous fun ρ : ℝ => 2 * ρ).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [mul_zero] at h1,
    by filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact mul_pos two_pos (show (0 : ℝ) < ρ from hρ)⟩
  refine no_gain h0 hfin hk (le_of_tendsto ((tendsto_crossT_inner hd hD.isLength hD.continuous_val one_pos one_lt_two).comp hlim) ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with ρ hρ
  have hu := upper_limit hd hD h one_pos hψ hη hg hρ.1 (by linarith [hρ.2])
  have h3 : ∀ᶠ n in atTop, crossT D (1 + 2 * ρ) (2 - 2 * ρ) ≤ ENNReal.ofReal k * crossT (pathMet ψ (φ n)) (1 + ρ) (2 - ρ) := by
    filter_upwards [hP, hδ.eventually (gt_mem_nhds hρ.1), eventually_lt_of_limsup_lt (hu.trans_lt hM)] with n h1 h2 h4
    have h5 := gain (reg_path ψ (φ n)) hD h1 (by linarith [hρ.1]) (by linarith [hρ.1]) h4.le h2 hρ.1 (by linarith [hρ.2])
    rwa [show 1 + ρ + ρ = 1 + 2 * ρ by ring, show 2 - ρ - ρ = 2 - 2 * ρ by ring] at h5
  have h4 := (le_limsup_of_frequently_le h3.frequently (by isBoundedDefault)).trans_eq (ENNReal.limsup_const_mul_of_ne_top (u := fun n => crossT (pathMet ψ (φ n)) (1 + ρ) (2 - ρ)) ENNReal.ofReal_ne_top)
  refine h4.trans ((mul_le_mul_right hu _).trans_eq ?_)
  rw [mul_assoc]

end Det

/-! ### Subsequences -/

/-- If `P(A_{m,n}) → 0` as `n → ∞` for every `m`, then along a subsequence almost surely `A_{m,t(m)}` fails for all large `m`. No measurability. -/
theorem exists_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → ℕ → Set Ω} (h : ∀ m, Tendsto (fun n => P (A m n)) atTop (𝓝 0)) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ A m (t m) := by
  obtain ⟨u, hu, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero ℕ
  obtain ⟨t, ht, hle⟩ := extraction_forall_of_eventually fun m => (h m).eventually (ge_mem_nhds (hu m))
  exact ⟨t, ht, ae_eventually_notMem ((ENNReal.tsum_le_tsum hle).trans_lt (hsum.trans ENNReal.one_lt_top)).ne⟩

/-- `Near` with `C = 1` and events of probability `→ 0`: along a subsequence, almost surely, convergence for the direction `f_i` and no bad event for large `n`. -/
theorem near_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℝ} {f : ℕ → C(Space d, ℝ)} {D : Ω → LSCMetric (Space d)} {φ : ℕ → Ω → C(Space d, ℝ)} (h : Near P ψ 1 f D φ) (i : ℕ) {bad : ℕ → Set Ω}
    (hb : Tendsto (fun n => P (bad n)) atTop (𝓝 0)) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ ω ∂P, Tendsto (fun n => pLSC ψ (φ (t n) ω + f i)) atTop (𝓝 (ewLSC ψ (f i) (D ω))) ∧ ∀ᶠ n in atTop, ω ∉ bad (t n) := by
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  let : MetricSpace (LSC d) := TopologicalSpace.metrizableSpaceMetric (LSC d)
  let U : ℕ → Set (ℕ → LSC d × LSC d) := fun m => {p | dist (p i).2 (p i).1 < 1 / (m + 1 : ℝ)}
  have hU : ∀ m, IsOpen (U m) := fun m => isOpen_lt (by fun_prop) continuous_const
  have hK : ∀ m, KComp d 1 ⊆ U m := fun m p hp => by
    have he : (p i).1 = (p i).2 := Subtype.ext <| funext fun x => by
      have h1 := hp i x
      simp only [inv_one, ENNReal.ofReal_one, one_mul] at h1
      exact le_antisymm h1.1 h1.2
    change dist (p i).2 (p i).1 < _
    rw [he, dist_self]; positivity
  obtain ⟨t, ht, H⟩ := exists_sub (P := P) (A := fun m n => {ω | (fun i => (ewLSC ψ (f i) (D ω), pLSC ψ (φ n ω + f i))) ∉ U m} ∪ bad n) fun m =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using (h.near (U m) (hU m) (hK m)).add hb) (fun _ => bot_le) fun _ => measure_union_le _ _
  refine ⟨t, ht, H.mono fun ω hω => ⟨?_, hω.mono fun n hn hb' => hn (Or.inr hb')⟩⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  filter_upwards [hω] with n hn
  by_contra hcon
  exact hn (Or.inl fun hin => hcon (le_of_lt hin))

/-- `η > 0` with `k e^{2ψη} < 1` -/
theorem exists_eta {k : ℝ} (hk : k < 1) (ψ : ℝ) : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal k * ENNReal.ofReal (Real.exp (2 * (ψ * η))) < 1 := by
  have h1 : Tendsto (fun η : ℝ => k * Real.exp (2 * (ψ * η))) (𝓝[>] 0) (𝓝 (k * Real.exp (2 * (ψ * 0)))) := ((by fun_prop : Continuous fun η : ℝ => k * Real.exp (2 * (ψ * η))).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, mul_zero, Real.exp_zero, mul_one] at h1
  obtain ⟨η, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hk)).and self_mem_nhdsWithin).exists
  exact ⟨η, h3, by rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le]; exact ENNReal.ofReal_lt_one.2 h2⟩

theorem cross_pos (D : LSCMetric (Space d)) : 0 < crossT D 1 2 :=
  NonposCharge.Proofs.setDist_pos_of_disjoint D (isCompact_cbox _ _) (isCompact_lsph _ _) (disjoint_left.2 fun _ h1 h2 => h2.2 fun i => (h1 i).trans_lt one_lt_two)

/-- **Step B9a.** -/
theorem main_a (d : ℕ) : StB9a d := by
  intro hd ψ q D hD f hf Ω _ P _ h hh φ hN k hk δ hδ s hs
  have hψ := pos_of_isLQGMetric hD
  obtain ⟨η, hη, hkη⟩ := exists_eta hk ψ
  obtain ⟨i, hi⟩ := hf 0 2 η hη
  have hg : ∀ x ∈ cbox (0 : Space d) 2, |f i x| ≤ η := fun x hx => by simpa using hi x hx
  have hN' := hN.comp hs.tendsto_atTop
  have hfin : ∀ᵐ ω ∂P, crossT (D (h ω)) 1 2 < ∞ := by
    filter_upwards [Nzr.ae_shell_lt_top P h hd hD hh one_pos, ST.ae_isLength hD P h hh] with ω h1 h2
    have e : shell 1 (AllChargeCovariance.intDist (D (h ω)).toExtMetric) = crossT (D (h ω)) 1 (2 * 1) := congrArg (fun F => crossT F 1 (2 * 1)) (funext fun p => ST.intDist_univ h2 p.1 p.2)
    rwa [e, mul_one] at h1
  have hne : NeZero P := inferInstance
  constructor
  · intro hb
    have key : ∀ M : ℕ, ∀ᵐ ω ∂P, ¬ crossT (D (h ω)) 1 2 ≤ ENNReal.ofReal M := fun M => by
      obtain ⟨t, ht, H⟩ := near_sub hN' i (hb 2 M)
      filter_upwards [H, ae_regular P hD hh] with ω h1 hr hM
      exact absurd_D (by omega) hr h1.1 hψ.le hη.le hg hkη (hδ.comp ht.tendsto_atTop) (h1.2.mono fun n hn => not_not.1 hn) (cross_pos _) hM
    obtain ⟨ω, h1, h2⟩ := ((ae_all_iff.2 key).and hfin).exists
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt h2.ne
    exact h1 M (by rw [ENNReal.ofReal_natCast]; exact hM.le)
  · intro hb
    have key : ∀ M : ℕ, ∀ᵐ ω ∂P, ¬ ENNReal.ofReal (Real.exp (2 * (ψ * η))) * crossT (D (h ω)) 1 2 < ENNReal.ofReal M := fun M => by
      obtain ⟨t, ht, H⟩ := near_sub hN' i (hb 2 M)
      filter_upwards [H, ae_regular P hD hh] with ω h1 hr hM
      exact absurd_T (by omega) hr h1.1 hψ.le hη.le hg hkη (hδ.comp ht.tendsto_atTop) (h1.2.mono fun n hn => not_not.1 hn) (cross_pos _) hM
    obtain ⟨ω, h1, h2⟩ := ((ae_all_iff.2 key).and hfin).exists
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.ne)
    exact h1 M (by rw [ENNReal.ofReal_natCast]; exact hM)

end AlmostSureLFPP.Nog
