import AlmostSureLFPP.LczRec
import AlmostSureLFPP.LocMain
import AlmostSureLFPP.JonMain
import AlmostSureLFPP.AtmLimit
import AlmostSureLFPP.PfaLoc
import AlmostSureLFPP.LimPkg

/-!
# Step C12, second part: internal distances of the limit from internal distances of the approximations

`obs T V p = sup_k liminf_n inf { T_n(q; V) : |q-p| < 1/(k+1) }`. In the setting `Lim ψ 1 dir E φ` of J19 and for fields `φ'_n` with `φ'_n - φ_n → f` locally uniformly, `f` any continuous function, `E_f = e^{ψf}·E`, `T_n` the path metric of `φ'_n`:
* `obs_le`: `obs T V ≤ E_f(·;V)` for open `V`;
* `le_obs`: `E_f(·;S) ≤ obs T V` for `V ⊆ S`, `S` compact;
* `iInf_obs`: so `inf_k obs T V_k = E_f(·;U)` for every exhaustion `V_k` of an open set `U`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Rul
open Skel Lcz
variable {d : ℕ} {ψ : ℝ}

/-- the lower limit of the internal distances -/
def obs (T : ℕ → ExtMetric (Space d)) (V : Set (Space d)) (p : Space d × Space d) : ℝ≥0∞ :=
  ⨆ k : ℕ, liminf (fun n => ⨅ q ∈ Metric.ball p (1 / ((k : ℝ) + 1)), intDist (T n) V q.1 q.2) atTop

/-- `φ'_n - φ_n → f` locally uniformly -/
def Pert (φ φ' : ℕ → C(Space d, ℝ)) (f : C(Space d, ℝ)) : Prop := ∀ K : Set (Space d), IsCompact K → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x ∈ K, |φ' n x - φ n x - f x| ≤ η

variable {dir : ℕ → C(Space d, ℝ)} {E : LSCMetric (Space d)} {φ φ' : ℕ → C(Space d, ℝ)} {f : C(Space d, ℝ)}

/-- a direction close to `f` on a compact set -/
theorem exists_dir (hL : Lim ψ 1 dir E φ) (f : C(Space d, ℝ)) {K : Set (Space d)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) : ∃ i, ∀ x ∈ K, |dir i x - f x| ≤ η := by
  obtain ⟨R, -, hR⟩ := subset_cbox hK
  obtain ⟨i, hi⟩ := hL.dir f R η hη
  exact ⟨i, fun x hx => hi x (hR hx)⟩

/-- the weighted path metrics converge, in the words of the compactness theorems -/
theorem epi_dir (hL : Lim ψ 1 dir E φ) (i : ℕ) : ∃ D' : LSCMetric (Space d), D'.toExtMetric = W ψ E.toExtMetric (dir i) ∧ Lim ψ 1 (fun j => dir j - dir i) D' (fun n => φ n + dir i) ∧
    EpigraphConvergenceInput (fun n => pathMet ψ (φ n + dir i)) D'.toExtMetric := by
  obtain ⟨D', h1, h2⟩ := shift hL i
  refine ⟨D', h1, h2, Atm.epi_input ?_⟩
  obtain ⟨A, hA, hA'⟩ := hL.lim
  have h3 := (lsc_tendsto_iff _ _).1 (hA i)
  have e : (A i : Space d × Space d → ℝ≥0∞) = D' := funext fun p => by
    have h4 := hA' i p
    rw [inv_one, ENNReal.ofReal_one, one_mul] at h4
    have h5 : D' p = W ψ E.toExtMetric (dir i) p := congrArg (fun X : ExtMetric (Space d) => X p) h1
    rw [h5, W_apply E (Lcz.reg hL)]
    exact le_antisymm h4.2 h4.1
  rw [e] at h3
  simp only [pLSC_apply] at h3
  exact h3

/-- **upper bound** -/
theorem obs_le (hd : 2 ≤ d) (hL : Lim ψ 1 dir E φ) (hP : Pert φ φ' f) {V : Set (Space d)} (hV : IsOpen V) (p : Space d × Space d) :
    obs (fun n => pathMet ψ (φ' n)) V p ≤ intDist (W ψ E.toExtMetric f) V p.1 p.2 := by
  have hψ := hL.pos
  have hE := Lcz.reg hL
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_or_ne c ∞ with rfl | hct
  · exact le_top
  obtain ⟨Q, s, t, hQ, hs, ht, hQV, hlen⟩ := Jon.exists_curve hc
  have hreg := W_reg (ψ := ψ) hE f
  have hK : IsCompact (tr Q s t) := isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hreg hQ)
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hQV
  have hK' : IsCompact (Metric.cthickening δ (tr Q s t)) := hK.cthickening
  have hfin : FinCurve (W ψ E.toExtMetric f) (tr Q s t) Q s t := ⟨hQ, hlen.ne_top, mapsTo_image _ _⟩
  -- the length as a real number
  set l := ((W ψ E.toExtMetric f).len Q s t).toReal with hl
  have hl' : (W ψ E.toExtMetric f).len Q s t = ENNReal.ofReal l := (ENNReal.ofReal_toReal hlen.ne_top).symm
  obtain ⟨η, hη, hηc⟩ := exists_eta (ψ := ψ) (show l < c.toReal from (ENNReal.toReal_lt_toReal hlen.ne_top hct).2 hlen)
  obtain ⟨i, hi⟩ := exists_dir hL f hK' hη
  obtain ⟨D', hD', hLi, -⟩ := epi_dir hL i
  have hsub : tr Q s t ⊆ Metric.cthickening δ (tr Q s t) := Metric.self_subset_cthickening _
  obtain ⟨h1, h2⟩ := len_change hψ hE f (dir i) hfin fun x hx => (abs_le.1 (hi x (hsub hx))).2
  rw [← hD'] at h1 h2
  refine iSup_le fun k => liminf_le_of_frequently_le' ?_
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨ρ₁, hρ₁, h3⟩ := exists_cbox_sub_ball (Q s) (lt_min hk hδ)
  obtain ⟨ρ₂, hρ₂, h4⟩ := exists_cbox_sub_ball (Q t) (lt_min hk hδ)
  obtain ⟨ρ₃, hρ₃, h5⟩ := exists_cbox_sub_ball (0 : Space d) hδ
  refine (Eventually.frequently ?_)
  filter_upwards [Loc.main_a d hd ψ 1 _ D' _ hLi Q s t (min (min ρ₁ ρ₂) ρ₃) η (by positivity) hη ⟨h1.1, h1.2, mapsTo_univ _ _⟩, hP _ hK' η hη] with n hn hφ
  obtain ⟨P', a', b', k1, k2, k3, k4, k5⟩ := hn
  have hnb : tr P' a' b' ⊆ Metric.cthickening δ (tr Q s t) := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := k4 hx
    refine Metric.mem_cthickening_of_dist_le x y δ _ hy ?_
    have h6 : x - y ∈ cbox (0 : Space d) ρ₃ := fun j => by
      have := (hxy j).trans (min_le_right _ _)
      simpa using this
    have h7 := h5 h6
    rw [mem_ball_zero_iff] at h7
    rw [dist_eq_norm]; exact h7.le
  have hball : (P' a', P' b') ∈ Metric.ball p (1 / ((k : ℝ) + 1)) := by
    have a1 : dist (P' a') p.1 < 1 / ((k : ℝ) + 1) := by rw [← hs]; exact (h3 fun j => (k2 j).trans ((min_le_left _ _).trans (min_le_left _ _))).trans_le (min_le_left _ _)
    have a2 : dist (P' b') p.2 < 1 / ((k : ℝ) + 1) := by rw [← ht]; exact (h4 fun j => (k3 j).trans ((min_le_left _ _).trans (min_le_right _ _))).trans_le (min_le_left _ _)
    exact max_lt a1 a2
  refine (iInf₂_le _ hball).trans ?_
  -- change of the weight
  have e : φ' n = φ n + dir i + (φ' n - (φ n + dir i)) := (add_sub_cancel _ _).symm
  have k6 : (pathMet ψ (φ' n)).len P' a' b' ≤ ENNReal.ofReal (Real.exp (ψ * (2 * η))) * (pathMet ψ (φ n + dir i)).len P' a' b' := by
    rw [e]
    refine Loc.len_add_le hψ.le _ _ k1 fun u hu => ?_
    have a1 := (abs_le.1 (hφ _ (hnb ⟨u, hu, rfl⟩))).2
    have a2 := (abs_le.1 (hi _ (hnb ⟨u, hu, rfl⟩))).1
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply]
    linarith
  refine (NonposCharge.Proofs.intDist_le_len (Loc.isCurve_congr k1) fun u hu => hδV (hnb ⟨u, hu, rfl⟩)).trans (k6.trans ?_)
  have k7 : (pathMet ψ (φ n + dir i)).len P' a' b' ≤ ENNReal.ofReal (Real.exp (ψ * η) * l + η) := by
    refine k5.trans ?_
    rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add (by positivity) hη.le, ENNReal.ofReal_mul (Real.exp_pos _).le, ← hl']
    gcongr
  refine (mul_le_mul' le_rfl k7).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (ENNReal.ofReal_le_ofReal hηc.le).trans_eq (ENNReal.ofReal_toReal hct)

/-- **lower bound** -/
theorem le_obs (hL : Lim ψ 1 dir E φ) (hP : Pert φ φ' f) {V S : Set (Space d)} (hS : IsCompact S) (hVS : V ⊆ S) (p : Space d × Space d) :
    intDist (W ψ E.toExtMetric f) S p.1 p.2 ≤ obs (fun n => pathMet ψ (φ' n)) V p := by
  have hψ := hL.pos
  have hE := Lcz.reg hL
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  -- close pairs with `T_n(q;S) < c`, for arbitrarily large `n`
  have hfr : ∀ k : ℕ, ∃ᶠ n in atTop, ∃ q ∈ Metric.ball p (1 / ((k : ℝ) + 1)), intDist (pathMet ψ (φ' n)) S q.1 q.2 < c := fun k => by
    refine (frequently_lt_of_liminf_lt (by isBoundedDefault) ((le_iSup _ k).trans_lt hc)).mono fun n hn => ?_
    simp only [iInf_lt_iff] at hn
    obtain ⟨q, hq, h⟩ := hn
    exact ⟨q, hq, (NonposCharge.Proofs.intDist_anti _ hVS _ _).trans_lt h⟩
  obtain ⟨s, hs, hs'⟩ := extraction_forall_of_frequently hfr
  choose q hq hqc using hs'
  have hqp : Tendsto q atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (Metric.mem_ball.1 (hq k)).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have key : ∀ η : ℝ, 0 < η → intDist (W ψ E.toExtMetric f) S p.1 p.2 ≤ ENNReal.ofReal (Real.exp (ψ * (3 * η))) * c := fun η hη => by
    obtain ⟨i, hi⟩ := exists_dir hL f hS hη
    obtain ⟨D', hD', -, hepi⟩ := epi_dir hL i
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.tendsto_atTop.eventually (hP S hS η hη))
    have hs2 : StrictMono fun k => s (k + N) := hs.comp fun a b h => Nat.add_lt_add_right h N
    have ht : Tendsto (fun k => q (k + N)) atTop (𝓝 p) := (tendsto_add_atTop_iff_nat N).2 hqp
    have h1 := Atm.intDist_le_of_epi (hepi.comp_strictMono hs2) hS ht.fst_nhds ht.snd_nhds (tendsto_const_nhds (x := ENNReal.ofReal (Real.exp (ψ * (2 * η))) * c)) fun k => by
      refine (Pfa.intDist_le (φ := φ' (s (k + N))) (b := ψ * (2 * η)) (fun x hx => ?_) _ _).trans (mul_le_mul' le_rfl (hqc _).le)
      have a1 := (abs_le.1 (hN (k + N) (Nat.le_add_left _ _) x hx)).1
      have a2 := (abs_le.1 (hi x hx)).2
      simp only [ContinuousMap.add_apply]
      nlinarith
    rw [hD'] at h1
    have h2 : intDist (W ψ E.toExtMetric f) S p.1 p.2 ≤ ENNReal.ofReal (Real.exp (ψ * η)) * intDist (W ψ E.toExtMetric (dir i)) S p.1 p.2 := by
      rw [W_change hE (dir i) f]
      exact NonposCharge.Proofs.intDist_weylMet_le (W_reg hE (dir i)) (continuous_expW ψ _) (expW_pos ψ _) (Real.exp_pos _) (fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by
        have := (abs_le.1 (hi x hx)).1
        simp only [ContinuousMap.sub_apply]; linarith) hψ.le)) _ _
    refine h2.trans ((mul_le_mul' le_rfl h1).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; ring
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (ψ * (3 * η))) * c) (𝓝[>] 0) (𝓝 (1 * c)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (ψ * (3 * η)))) (𝓝 0) (𝓝 (ENNReal.ofReal (Real.exp (ψ * (3 * 0))))) := (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη => key η hη)

/-- an exhaustion of `U` by open sets with compact closure in `U` -/
structure Exh (U : Set (Space d)) (V : ℕ → Set (Space d)) : Prop where
  op : ∀ k, IsOpen (V k)
  cpt : ∀ k, ∃ S, IsCompact S ∧ V k ⊆ S ∧ S ⊆ U
  exh : ∀ K, IsCompact K → K ⊆ U → ∃ k, K ⊆ V k

/-- **the internal metric of an open set** -/
theorem iInf_obs (hd : 2 ≤ d) (hL : Lim ψ 1 dir E φ) (hP : Pert φ φ' f) {U : Set (Space d)} {V : ℕ → Set (Space d)} (hV : Exh U V) (p : Space d × Space d) :
    ⨅ k, obs (fun n => pathMet ψ (φ' n)) (V k) p = intDist (W ψ E.toExtMetric f) U p.1 p.2 := by
  have hreg := W_reg (ψ := ψ) (Lcz.reg hL) f
  have hsub : ∀ k, V k ⊆ U := fun k => let ⟨_, _, h1, h2⟩ := hV.cpt k; h1.trans h2
  refine le_antisymm ?_ (le_iInf fun k => ?_)
  · rw [← Lim.intDist_open hsub hV.exh (D := W ψ E.toExtMetric f) (fun P a b hP _ => isCurve_continuousOn hreg hP)]
    exact iInf_mono fun k => obs_le hd hL hP (hV.op k) p
  · obtain ⟨S, h1, h2, h3⟩ := hV.cpt k
    exact (NonposCharge.Proofs.intDist_anti _ h3 _ _).trans (le_obs hL hP h1 h2 p)

end AlmostSureLFPP.Rul
