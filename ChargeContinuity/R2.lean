import ChargeContinuity.R2Det
import ChargeContinuity.D1All
import ChargeContinuity.D4All
import ChargeContinuity.D6

/-!
# Supply of sites, (7.4), (7.5)

`main`: the statement `Skel.StR2` from `StQ10` (Proposition 6.1), with `StD1`, `StD4`, `StD6`, `StB7`. The changes of the field at the sites vanish off the shell `1.2 < |x| < 1.8` (`Skel.OffShell`), so they do not touch the place where the field is pinned; see `R2Def`.

Order of the constants: `w, A` of `StD6` (`C₄ = K₁ = 1`) → `ps, Ms, C₅` → `bs` (list `{(1/2,1)}`) → `StQ10` with `p' = ps`: `g₀`, then `A₀ = max Ms 1`: `Φ`. `θ' = c₁ log A/(2 log 2)` with `c₁` of `StD4`, `B₁ = C₅/log 2`, `c₀` from `StD1` (`low`) at the confidence `p`. The tests of `StD6` are the events of `StQ10` at the sites; the constants of `StD6` do not depend on them, so nothing but `Φ` depends on `v`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist weylMet)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.R2
variable {d : ℕ}

theorem isBin_mono {A B₁ θ D₃ C C' : ℝ} {n i : ℕ} {u : ℝ} {cen : Finset (Space d)} (h : IsBin A B₁ θ D₃ C n i u cen) (hC : C ≤ C') : IsBin A B₁ θ D₃ C' n i u cen :=
  { h with card_le := h.card_le.trans (by gcongr) }

variable [NeZero d]

/-- **`StR2`**, from `StQ10` -/
theorem main (hd : 2 ≤ d) (hQ10 : ∀ K : NoiseKernel d, StQ10 K) : StR2 d := by
  intro K
  have h5 : StB5 d K := B5.main (B3.main K)
  have hB7 : StB7 d K := B7.main h5 (B6.main h5)
  obtain ⟨p6, p6', w, A, hp6, hp6', hw, hw', hA, h6⟩ := D6.main hd K
  obtain ⟨p1, p1', hp1, hp1', h1⟩ := D1.closed hd K
  obtain ⟨p4, p4', hp4, hp4', h4⟩ := D4.closed hd K
  obtain ⟨q0, q1, hq0, hq1, hQ⟩ := hQ10 K
  refine ⟨min (min p6 p1) (min p4 q0), min (min p6' p1') (min p4' q1), lt_min (lt_min hp6 hp1) (lt_min hp4 hq0), lt_min (lt_min hp6' hp1') (lt_min hp4' hq1), fun χ a b => ?_⟩
  obtain ⟨b₀, hQ⟩ := hQ χ a b
  refine ⟨b₀, fun D β θ R hW wB Pw pw η hc hC φ => ⟨0, fun w₀ pe _ hw₀ => ?_⟩⟩
  have hQ := hQ D β θ R (hW.mono ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))) wB Pw pw η hc hC
  obtain ⟨ps, Ms, C₅, hps, hMs, hC₅, h6⟩ := h6 w A hw le_rfl le_rfl χ D a b β θ R (hW.mono ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _))) 1 1 zero_le_one le_rfl
  obtain ⟨bs, c₆, hbs, hc₆, h6⟩ := h6 {(1 / 2, 1)} (by simp; norm_num)
  obtain ⟨C₆, hC₆, h6⟩ := h6 (.pin (pinA d)) 2 two_pos
  obtain ⟨c₄, hc₄, -, h4⟩ := h4 χ D a b β θ R (hW.mono ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨C₄, e₄, Φ₄, hC₄, he₄, -, h4⟩ := h4 (.pin (pinA d)) (pinA d) 2 two_pos
  have hΛ := DSeam.exists_bound hB7 hd hW
  set Λ : ℝ := |χ a| + √(2 * d) * (b - a) with hΛd
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ a (left_mem_Icc.2 hW.le))
  obtain ⟨b₁, κ₁, hb₁, -, -, h1⟩ := h1 a b Λ
  obtain ⟨C₁, e₁, Φ₁, hC₁, he₁, -, h1⟩ := h1 χ D β θ R (hW.mono ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _))) hΛ (.pin (pinA d)) (pinA d) 2 0 1 two_pos le_rfl one_pos
  intro U₀ p hU₀ hp
  obtain ⟨g₀, hg₀, hQ⟩ := hQ ps hps
  obtain ⟨Φ, hΦ, hQ⟩ := hQ (max Ms 1) (le_max_right _ _)
  have ha := hW.pos
  have hA0 : 0 < A := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 0 < Real.log A := Real.log_pos (by linarith)
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℝ, 1 ≤ N ∧ C₁ * Real.exp (-(e₁ * N)) ≤ p := by
    refine ⟨max 1 (Real.log (C₁ / p) / e₁), le_max_left _ _, ?_⟩
    have h7 : Real.log (C₁ / p) ≤ e₁ * max 1 (Real.log (C₁ / p) / e₁) := by
      rw [← div_le_iff₀' he₁]; exact le_max_right _ _
    calc C₁ * Real.exp (-(e₁ * max 1 (Real.log (C₁ / p) / e₁))) ≤ C₁ * Real.exp (-Real.log (C₁ / p)) := by gcongr
      _ = p := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  set c₀ : ℝ := Real.exp (-(C₁ * N)) * (1 / 5) ^ b₁ with hc₀d
  have hc₀ : 0 < c₀ := by positivity
  set δ : ℝ := Real.log A / (2 * C₄) with hδd
  have hδ : 0 < δ := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_threshold (c₁ := c₄) (a₀ := bs) (C := C₄) (δ := δ) hA hU₀ hc₄ hbs hδ (le_of_eq (by rw [hδd]; field_simp))
  set θ' : ℝ := c₄ * Real.log A / (2 * Real.log 2) with hθ'
  have hθ0 : 0 < θ' := by positivity
  set B₁ : ℝ := C₅ / Real.log 2 with hB₁
  have hB0 : 0 ≤ B₁ := by positivity
  obtain ⟨D₃, Cb, hD₃, hCb, hbins⟩ := exists_bins (d := d) (B₁ := B₁) (θ := θ') hw (by linarith : 1 < A) hB0 hθ0.le
  set lip := √(2 * (d : ℝ)) with hlip
  have hlip0 : 0 ≤ lip := Real.sqrt_nonneg _
  set C₇ : ℝ := 2 * lip * Real.log A + (C₅ + 2 * Λ * Real.log A) / a with hC₇
  have hC₇0 : 0 ≤ C₇ := by positivity
  set A₀ : ℝ := max Ms 1 with hA₀d
  have hA₀ : 1 ≤ A₀ := le_max_right _ _
  set c : ℝ := min (min c₆ (e₄ * δ)) (1 / (2 * (C₇ + 1))) with hcd
  have hc0 : 0 < c := lt_min (lt_min hc₆ (by positivity)) (by positivity)
  have hq : 0 < c₀ / (2 * A₀ * Cb) := by positivity
  refine ⟨A, B₁, θ', D₃, min 1 (c₀ / (2 * A₀ * Cb)), C₆ + C₄ + Cb, c, ⟨U₀, A₀, bs, g₀⟩, n₀, Φ, hA, hB0, hθ0, hD₃, lt_min one_pos hq, min_le_left _ _, by positivity, hc0, rfl, hA₀, hbs, hg₀, hΦ, fun n hn => ?_⟩
  obtain ⟨hn24, hUn, hδn, hthr⟩ := hn₀ n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCb' : Cb ≤ C₆ + C₄ + Cb := by linarith
  obtain ⟨nb, ib, u, cen, hnb, hbin, hcov⟩ := hbins n
  refine ⟨nb, ib, u, cen, hnb.trans (by gcongr), fun j => isBin_mono (hbin j).2 hCb', fun v hv hv1 t ht s hs hts htsn => ?_⟩
  rw [one_div v] at hts ⊢
  obtain ⟨𝓛q, hL0, hQ⟩ := hQ v hv hv1
  obtain ⟨𝓛, hcard, hList, h𝓛⟩ := exists_isList hL0
  refine ⟨𝓛, hcard, hList, fun {Ω _ μ} S => ?_⟩
  have := S.isProbabilityMeasure
  have ht0 := hW.pos_of_mem ht
  have hs0 := hW.pos_of_mem hs
  have hr : ∀ i, 0 < Skel.rad A i := Skel.rad_pos hA0
  choose E hE1 hE2 hE3 using fun (z : Space d) (i : ℕ) => hQ t ht s hs (by rwa [one_div] at hts) μ (nf S (.pin (pinA d))) (D6.isField_nf hd S _) z (Skel.rad A i) (hr i)
  have e6 := h6 S t ht n E (fun z i _ => by
    have h7 := hE1 z i
    rw [insp_eq_ann, D6.restrictionSigma_nf] at h7
    exact h7) fun z i _ => hE2 z i
  have e4 := h4 S t ht (δ * n) hδn
  have e1 := h1 S t ht N hN1
  refine (((e6.and e4 (by positivity) (by positivity)).and e1 (by positivity) (by positivity)).of_ae (B := _) ?_).le ?_
  swap
  · have k1 : c * n ≤ c₆ * n := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hn0
    have k2 : c * n ≤ e₄ * (δ * n) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hn0
    have k3 : C₆ * Real.exp (-(c₆ * n)) ≤ C₆ * Real.exp (-(c * n)) := by gcongr
    have k4 : C₄ * Real.exp (-(e₄ * (δ * n))) ≤ C₄ * Real.exp (-(c * n)) := by gcongr
    have k5 : 0 ≤ Cb * Real.exp (-(c * n)) := by positivity
    linarith [add_mul (C₆ + C₄) Cb (Real.exp (-(c * n))), add_mul C₆ C₄ (Real.exp (-(c * n)))]
  filter_upwards [ae_weyl hd hW.fam ht0 S, ae_weyl hd hW.fam hs0 S] with ω hwt hws ⟨⟨g6, g4⟩, g1⟩ P u₁ u₂ hP hcol hcost
  have e0 : ∀ t, dm D t (S.h ω) 0 = dz D t (S.h ω) := fun t => dm_zero D t _
  have hsh : ∀ t, (∀ f : C(Space d, ℝ), dm D t (S.h ω) f = weylMet (dz D t (S.h ω)) fun x => Real.exp (t * (f x - HigherDimLQGMetric.ofCont f (pinA d).toFun))) → ShellWeyl (dm D t (S.h ω)) t := fun t h F hF => by
    rw [h F, e0, hF.pin (by omega)]; simp only [sub_zero]
  have hv2 : C₇ * (|t - s| * n) ≤ v / 2 := by
    calc C₇ * (|t - s| * n) ≤ (C₇ + 1) * (1 / (2 * (C₇ + 1)) * v) := mul_le_mul (by linarith) (htsn.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le)) (by positivity) (by linarith)
      _ = v / 2 := by field_simp
  obtain ⟨j, 𝒩, r1, r2, r3⟩ := det (𝔇 := dm D t (S.h ω)) (𝔈 := dm D s (S.h ω)) (t := t) (s := s) (w := w) (A := A) (B₁ := B₁) (v := v) (bv := 1 / Φ v⁻¹) (𝓛q := 𝓛q) (F := ⟨U₀, A₀, bs, g₀⟩) (n := n) (c₀ := c₀) (c₁ := c₄) (θ := θ') (𝓛 := 𝓛)
    (by rw [e0]; exact hwt.1) (by rw [e0]; exact hws.1) (hsh t hwt.2) (hsh s hws.2) hw₀ hw hw' hA hn24 hU₀ hUn hA₀ hbs hg₀ hv hv1 (fun f hf => (hL0.shift f hf).smooth.continuous)
    (fun f hf x hx => by
      have h2 : 1 * (1 / 20) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * 1 := (hL0.shift f hf).supp (subset_tsupport _ hx)
      simpa using h2.2) h𝓛 hc₀
    (fun x hx y hy hxy => by
      rw [e0]
      refine (ENNReal.ofReal_le_ofReal ?_).trans (g1.low x hx y hy)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (le_min hxy (by norm_num)) hb₁.le) (Real.exp_pos _).le)
    (fun i hi => (hthr i hi).2.2)
    (fun x hx i hi γ ℓ s₀ s₁ hrun f1 f2 => by
      rw [e0] at hrun
      have h7 := (g4 1 le_rfl x hx (1 / 10) (by norm_num) (by norm_num) γ ℓ s₀ s₁ hrun f1 f2).1 (2 * Skel.rad A i) (1 / 10) (by have := hr i; positivity) (hthr i hi).1 (hthr i hi).2.1 le_rfl
      rwa [div_one] at h7)
    (fun x hx => by
      obtain ⟨I, hI, hIc, hg⟩ := g6 x hx
      obtain ⟨i, hi⟩ : I.Nonempty := Finset.card_pos.1 (by
        have h24 : (24 : ℝ) ≤ n := by exact_mod_cast hn24
        have : (0 : ℝ) < I.card := by linarith
        exact_mod_cast this)
      obtain ⟨t1, t2, t3, t4, t5⟩ := hg i hi
      obtain ⟨i1, i2⟩ := Finset.mem_Icc.1 (hI hi)
      have huM := (Real.exp_pos _).trans_le t2
      refine ⟨i, unitS (pinA d) χ t (nf S (.pin (pinA d)) ω) (ctr w A n i x) (Skel.rad A i), unitS (pinA d) χ s (nf S (.pin (pinA d)) ω) (ctr w A n i x) (Skel.rad A i), i1, i2, ?_, ?_, ?_, ?_, fun γ ℓ s₀ s₁ hrun => ?_⟩
      rotate_left 4
      · rw [e0] at hrun
        exact (t5 γ ℓ s₀ s₁ hrun).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) huM.le)
      · rw [e0, e0, one_div]
        exact hE3 _ i ω (t1 (by omega))
      · refine le_trans (le_of_eq ?_) t2
        rw [Real.rpow_def_of_pos two_pos, hB₁]; congr 1; field_simp
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_half_le hv hv1) huM.le)
        have q2 := t2
        have q3 := t3
        rw [P5.unitS_eq _ _ _ _ hA0, Real.exp_le_exp] at q2 q3
        rw [show Skel.rad A i = Lvl.rad A i from rfl, P5.unitS_eq _ _ _ _ hA0, P5.unitS_eq _ _ _ _ hA0, ← Real.exp_add]
        exact Real.exp_le_exp.2 (P5.num_unit ha ht.1 hL.le i2 hlip0 (hΛ t ht) ((hB7 hd χ D hW.fam).1 s t hs0 ht0) q2 q3 hv2)
      · rw [e0]; exact t4 (1 / 2, 1) (by simp))
    hnb (fun j => (hbin j).1) hcov (by rw [e0]; exact hP) hcol (by rw [e0]; exact hcost)
  refine ⟨j, 𝒩, r1, ?_, r3⟩
  have k1 : (0 : ℝ) < (1 + n) ^ 2 := by positivity
  calc min 1 (c₀ / (2 * A₀ * Cb)) / (1 + n) ^ 2 ≤ c₀ / (2 * A₀ * Cb) / (1 + n) ^ 2 := by gcongr; exact min_le_right _ _
    _ = c₀ / (Cb * (1 + n) ^ 2) / (2 * A₀) := by field_simp
    _ ≤ 𝒩.card * (2 * A₀ * u j) / (2 * A₀) := by gcongr
    _ = _ := by rw [mul_left_comm, mul_div_cancel_left₀ _ (by positivity : 2 * A₀ ≠ 0)]

end ChargeContinuity.R2
