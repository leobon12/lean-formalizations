import ChargeContinuity.P7Core
import ChargeContinuity.SkelP
import ChargeContinuity.P7NumB
import ChargeContinuity.P7Tube
import ChargeContinuity.P4

/-!
# `StP7`(b): exact end points without a hypothesis on `𝓗`, with a fixed constant

`N = ⌊κ₀n⌋`. The minimizing path `P` for `M_D` and its trimmed part `P*` (radius `e^{-N}`): by `StP4` the ends of `P*` are regular for `s` with a FIXED margin `δ₀` and depth `≤ C₁₀N`, and `P` has clearance `≥ e^{-C₁₀N}`. So `StP2` applies to `P*` (`near_ends`). Then `core_work` attaches the given end points.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.P7
variable {d : ℕ}

/-- a Hölder lower bound on `U`, from `StD1`(a): only to have minimizing paths -/
theorem low_ev [NeZero d] {K : NoiseKernel d} (hd : 2 ≤ d) (h7 : StB7 d K) (h1 : StD1 d) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ U : Set (Space d), Bornology.IsBounded U → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → ∀ t ∈ Icc a b, ∀ n : ℕ, 1 ≤ n → Off μ (C * Real.exp (-(c * n))) fun ω => ∃ l : ℝ, 0 < l ∧ A6.LowB (D t (g ω)).toExtMetric U l b₁ := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := h1 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ D a b β θ R hW => ?_⟩
  obtain ⟨b₁, c₁, hb₁, -, -, h⟩ := h a b (|χ a| + √(2 * d) * (b - a))
  refine ⟨b₁, hb₁, fun U hU => ?_⟩
  obtain ⟨ρ, hρ, hUρ⟩ := hU.subset_closedBall_lt 0 (0 : Space d)
  have h2 := fun ν : Nm d => h χ D β θ R hW (P4.chi_bound hd h7 hW.fam hW.pos) ν (pinA d) ρ 0 1 hρ le_rfl one_pos
  choose C c Φ hC hc _ h2 using h2
  have h00 := hC .sph
  have h01 := hC (.pin (pinA d))
  refine ⟨C .sph + C (.pin (pinA d)), min (c .sph) (c (.pin (pinA d))), by positivity, lt_min (hc _) (hc _), fun S g hg t ht n hn => ?_⟩
  obtain ⟨ν, hν, rfl⟩ := hg.exists_nf
  refine ((h2 ν S t ht n (by exact_mod_cast hn)).mono fun ω h3 => ⟨_, Real.exp_pos _, fun x hx y hy => h3.low x (hUρ hx) y (hUρ hy)⟩).le ?_
  rcases hν with rfl | rfl
  · gcongr
    · linarith
    · exact min_le_left _ _
  · gcongr
    · linarith
    · exact min_le_right _ _

/-- the conclusion of `StP2`, for one realization, one `n` -/
def P2Ev (E F : ExtMetric (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (q ρ C₀ c₀ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ) (V : Set (Space d)) (w : Space d → ℝ) (δ H k₀ : ℝ),
    IsPath E P u v → MapsTo P (Icc u v) (Metric.closedBall 0 ρ) → Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v) ⊆ V →
    0 < δ → δ ≤ 1 → 0 ≤ H → 0 ≤ k₀ → H + k₀ + Φ (1 / δ) ≤ c₀ * δ * n → RegPt φ g q δ H k₀ (P u) → RegPt φ g q δ H k₀ (P v) →
    (∀ x ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), 0 < w x ∧ |Real.log (w x)| ≤ c₀ * δ * n) →
    (∀ x ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), ∀ y ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), ‖x - y‖ ≤ Real.exp (-(c₀ * δ * n)) →
      |Real.log (w x) - Real.log (w y)| ≤ Real.exp (c₀ * δ * n) * ‖x - y‖) →
    wlen E w P u v ≤ ENNReal.ofReal (Real.exp (c₀ * δ * n)) →
      wdist F w V (P u) (P v) ≤ ENNReal.ofReal C₀ * wlen E w P u v + ENNReal.ofReal (Real.exp (-(c₀ * δ * n)))

/-- **`StP2` on the trimmed minimizing path**: near end points `x'`, `y'` with a fixed constant -/
theorem near_ends {E F : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {U Pl Kc : Set (Space d)} {w : Space d → ℝ} {p b₁ l q₁ q ρ C₀ c₀ δ₀ C₁₀ : ℝ} {Φ : ℝ → ℝ} {n N : ℕ} (hE : Tkt.Reg E) (hU : IsPen U w p Pl Kc) (hb : 0 ≤ b₁) (hbp : b₁ < p) (hl : 0 < l)
    (hlow : A6.LowB E U l b₁) (hUρ : U ⊆ Metric.closedBall 0 ρ) (h2 : P2Ev E F φ g q ρ C₀ c₀ Φ n) (h4 : P4.Ev φ g E U w Kc q₁ q δ₀ C₁₀ N) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hC₁₀ : 0 < C₁₀) (hthr : C₁₀ * N + Φ (1 / δ₀) ≤ c₀ * δ₀ * n)
    (htube : ∀ S : Set (Space d), IsCompact S → (∀ z ∈ S, Real.exp (-(C₁₀ * N)) ≤ Metric.infDist z Uᶜ) →
      Metric.cthickening (Real.exp (-(c₀ * δ₀ * n))) S ⊆ U ∧ (∀ x ∈ Metric.cthickening (Real.exp (-(c₀ * δ₀ * n))) S, 0 < w x ∧ |Real.log (w x)| ≤ c₀ * δ₀ * n) ∧
        ∀ x ∈ Metric.cthickening (Real.exp (-(c₀ * δ₀ * n))) S, ∀ y ∈ Metric.cthickening (Real.exp (-(c₀ * δ₀ * n))) S, ‖x - y‖ ≤ Real.exp (-(c₀ * δ₀ * n)) → |Real.log (w x) - Real.log (w y)| ≤ Real.exp (c₀ * δ₀ * n) * ‖x - y‖)
    {x y : Space d} (hx : x ∈ Kc) (hy : y ∈ Kc) (hM : wdist E w U x y ≤ ENNReal.ofReal (Real.exp N)) (hM' : wdist E w U x y ≤ ENNReal.ofReal (Real.exp (c₀ * δ₀ * n))) :
    ∃ x' y' : Space d, ‖x - x'‖ + ‖y - y'‖ ≤ 4 * Real.exp (-N) ∧ wdist F w U x' y' ≤ ENNReal.ofReal C₀ * wdist E w U x y + ENNReal.ofReal (Real.exp (-(c₀ * δ₀ * n))) := by
  have he := Real.exp_pos (-(N : ℝ))
  rcases le_or_gt ‖x - y‖ (4 * Real.exp (-N)) with hxy | hxy
  · refine ⟨x, x, by rwa [sub_self, norm_zero, zero_add, norm_sub_rev], ?_⟩
    rw [A6.wdist_self F w (hU.subset hx)]; exact zero_le
  obtain ⟨P, hP, rfl, rfl, u', v', ht⟩ := P4.exists_min_trim hU hb hbp hE hl hlow (hM.trans_lt ENNReal.ofReal_lt_top) N
  obtain ⟨hcl, hreg⟩ := h4 P 0 1 hP hx hy hM hxy
  have hreg := hreg u' v' ht
  have hsub : Icc u' v' ⊆ Icc 0 1 := Icc_subset_Icc ht.left ht.right
  have hS : IsCompact (P '' Icc u' v') := isCompact_Icc.image_of_continuousOn ((NonposCharge.Proofs.isCurve_continuousOn hE hP.curve).mono hsub)
  obtain ⟨t1, t2, t3⟩ := htube _ hS (by rintro _ ⟨r, hr, rfl⟩; exact hcl r (hsub hr))
  have hlen : wlen E w P u' v' ≤ wdist E w U (P 0) (P 1) := by
    rw [← hP.eq]; exact A6.wlen_sub_le hE (A6.bdy_cont hU.weight) (A6.bdy_pos hU.weight) hP.toIsPath hP.mapsTo ht.left ht.le ht.right
  have key := h2 P u' v' _ w δ₀ 0 (C₁₀ * N) (A7.isPath_sub hP.toIsPath ht.left ht.le ht.right) (fun r hr => hUρ (hP.mapsTo (hsub hr))) Subset.rfl hδ hδ1 le_rfl (by positivity) (by rwa [zero_add])
    (hreg u' (left_mem_Icc.2 ht.le)).2 (hreg v' (right_mem_Icc.2 ht.le)).2 t2 t3 (hlen.trans hM')
  refine ⟨P u', P v', ?_, (A6.wdist_anti t1 _ _).trans (key.trans (by gcongr))⟩
  have h5 := ht.near_left
  have h6 := ht.near_right
  rw [norm_sub_rev] at h5 h6
  linarith

/-- the given end points are attached, the error terms are collected -/
theorem last_step {F : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {U Kc : Set (Space d)} {w : Space d → ℝ} {q κ C₀ C₇ c₇ c τ n : ℝ} {Φ₇ : ℝ → ℝ} {X : ℝ≥0∞} (h : EndEv F w U Kc φ g q κ C₇ c₇ n Φ₇) (hC₀ : 0 ≤ C₀) (hC₇ : 0 ≤ C₇) (hn : 0 < n)
    (hC₇n : C₇ / n ≤ 1) (hc : 0 < c) (c3 : 2 * c ≤ τ) (c4 : 2 * c ≤ c₇) (hΦ : A1.InT Φ₇) {x y x' y' : Space d} (hx : x ∈ Kc) (hy : y ∈ Kc) (hnear : ‖x - x'‖ + ‖y - y'‖ ≤ Real.exp (-(κ * n))) (hM : wdist F w U x' y' ≤ ENNReal.ofReal C₀ * X + ENNReal.ofReal (Real.exp (-(τ * n))))
    {δ H k₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hH : 0 ≤ H) (hk : 0 ≤ k₀) (hsum : H + k₀ + (Φ₇ (1 / δ) + 2) ≤ c * δ * n) (hrx : RegPt φ g q δ H k₀ x) (hry : RegPt φ g q δ H k₀ y) :
    wdist F w U x y ≤ ENNReal.ofReal (2 * C₀) * X + ENNReal.ofReal (Real.exp (-(c * δ * n))) := by
  have b3 := hΦ.pos (one_le_one_div hδ hδ1)
  have hcm : c * δ * n ≤ c₇ * δ * n := by gcongr; linarith
  have hr0 : 0 ≤ C₇ / n := by positivity
  have h3 := h x hx y hy x' y' hnear δ H k₀ hδ hδ1 hH hk (by linarith) hrx hry
  exact (h3.trans (by gcongr)).trans (fin_num (a := C₀) (by positivity) (Real.exp_pos (-(τ * n))).le (Real.exp_pos _).le (mul_le_mul_of_nonneg_right (by linarith) hC₀) (err_num (by linarith) hc c3 c4 hδ hδ1 hn (by linarith)) X)

/-- **`StP7`(b)** -/
theorem main_b [NeZero d] {K : NoiseKernel d} (hd : 2 ≤ d) (h7 : StB7 d K) (h9 : StB9 d K) (h10 : StB10 d K) (h1 : StD1 d) (h2 : StP2 K) (h4 : StP4 K) : StP7b K := by
  obtain ⟨u₀, u₁, hu₀, hu₁, h2⟩ := h2
  obtain ⟨v₀, v₁, hv₀, hv₁, h4⟩ := h4
  obtain ⟨l₀, l₁, hl₀, hl₁, hl⟩ := low_ev (K := K) hd h7 h1
  obtain ⟨q₀, q₁, hq₀, hq₁, hc⟩ := core_work h7 h9 h10 h1 hd
  refine ⟨min (min u₀ v₀) (min l₀ q₀), min (min u₁ v₁) (min l₁ q₁), lt_min (lt_min hu₀ hv₀) (lt_min hl₀ hq₀), lt_min (lt_min hu₁ hv₁) (lt_min hl₁ hq₁), fun χ D a b β θ R hW => ?_⟩
  have h2 := h2 χ D a b β θ R (hW.mono ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨b₄, hb₄, h4⟩ := h4 χ D a b β θ R (hW.mono ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨bl, hbl, hl⟩ := hl χ D a b β θ R (hW.mono ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)))
  have hc := hc χ D a b β θ R (hW.mono ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max b₄ bl, lt_max_of_lt_left hb₄, fun φ U w p Pl Kc hU hp => ?_⟩
  have hp4 : b₄ < p := (le_max_left _ _).trans_lt hp
  have hpl : bl < p := (le_max_right _ _).trans_lt hp
  have hUb := (A6.isDom_isOpen hU.dom).2
  obtain ⟨ρ, hρ, hUρ⟩ := hUb.subset_closedBall_lt 0 (0 : Space d)
  obtain ⟨C₂, c₂, Φ₂, C₂', c₂', hC₂, hc₂, hΦ₂, hC₂', hc₂', h2⟩ := h2 φ ρ hρ
  obtain ⟨δ₀, C₁₀, C₄, c₄, hδ₀, hδ₀1, hC₁₀, hC₄, hc₄, h4⟩ := h4 φ U w p Pl Kc hU hp4
  obtain ⟨Cl, cl, hCl, hcl, hl⟩ := hl U hUb
  have hτ : 0 < c₂ * δ₀ := by positivity
  obtain ⟨η, n₀, hη, htube⟩ := tube_weight hU (hb₄.trans hp4) hτ
  set κ₀ : ℝ := min η (c₂ * δ₀ / 2) / C₁₀ with hκ₀
  have hκ0 : 0 < κ₀ := div_pos (lt_min hη (by positivity)) hC₁₀
  have hκC : C₁₀ * κ₀ = min η (c₂ * δ₀ / 2) := by rw [hκ₀]; field_simp
  have hκ1 : C₁₀ * κ₀ ≤ η := hκC.trans_le (min_le_left _ _)
  have hκ2 : C₁₀ * κ₀ ≤ c₂ * δ₀ / 2 := hκC.trans_le (min_le_right _ _)
  obtain ⟨C₇, c₇, Φ₇, hC₇, hc₇, hΦ₇, hcore⟩ := hc φ U w p Pl Kc hU (κ₀ / 2) (by positivity)
  have hΦδ : 0 < Φ₂ (1 / δ₀) := hΦ₂.pos (one_le_one_div hδ₀ hδ₀1)
  obtain ⟨c, hc0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := rate_num hκ0 hc₄ hτ hc₇ (mul_pos hc₄ hκ0) hc₂' hcl hc₂
  set M : ℝ := n₀ + 1 + 6 / κ₀ + 2 * Φ₂ (1 / δ₀) / (c₂ * δ₀) + C₇ with hM
  refine ⟨2 * C₂, fun x => Φ₇ x + 2, C₂' + C₄ * Real.exp c₄ + Cl + C₇ + Real.exp (c * M), c, by linarith, hΦ₇.add (A1.InT.const one_le_two), by positivity, hc0, ?_⟩
  intro t ht s hs n hts Ω _ μ S g hg
  have := S.isProbabilityMeasure
  rcases lt_or_ge (n : ℝ) M with hsmall | hlarge
  · refine off_of_one_le (num_small hc0 one_pos (by rwa [one_mul]) ?_) _
    rw [div_one]
    have : 0 < C₄ * Real.exp c₄ := by positivity
    linarith
  -- `n` is large
  obtain ⟨hn1, hnn, hκn, hΦn, hC₇n⟩ := large_num hκ0 hτ hΦδ hC₇ hlarge
  have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, (N : ℝ) ≤ κ₀ * n ∧ κ₀ * n - 1 ≤ N := ⟨⌊κ₀ * n⌋₊, Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (κ₀ * n)]⟩
  have hts0 : |t - s| ≤ c₄ := ((le_mul_of_one_le_right (abs_nonneg _) hn1).trans hts).trans c2
  have hCN1 : C₁₀ * N ≤ η * n := depth_num hC₁₀ hn0.le hκ1 hN1
  have hCN2 : C₁₀ * N ≤ c₂ * δ₀ / 2 * n := depth_num hC₁₀ hn0.le hκ2 hN1
  have hthr : C₁₀ * N + Φ₂ (1 / δ₀) ≤ c₂ * δ₀ * n := by linarith
  have hcN : c * n ≤ N := by
    have := mul_le_mul_of_nonneg_right c1 hn0.le
    linarith
  have hcτ : c * n ≤ c₂ * δ₀ * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have hreg := A7.ae_reg (hW.fam t (hW.pos_of_mem ht)) μ g (ST.isAdmissible_of_field (field_of_work hd S hg))
  have e2 : Off μ (C₂' * Real.exp (-(c₂' * n))) fun ω => P2Ev (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric φ (g ω) (chg χ s) ρ C₂ c₂ Φ₂ n := h2 S g hg t ht s hs n (hts.trans c8)
  have e4 : Off μ (C₄ * Real.exp (-(c₄ * N))) fun ω => P4.Ev φ (g ω) (D t (g ω)).toExtMetric U w Kc (chg χ t) (chg χ s) δ₀ C₁₀ N := h4 S g hg t ht s hs hts0 N
  have el := hl S g hg t ht n (by exact_mod_cast hn1)
  have e7 := hcore S g hg s hs n hn0
  refine (((((e2.and e4 (by positivity) (by positivity)).and el (by positivity) (by positivity)).and e7 (by positivity) (by positivity)).of_ae ?_).le ?_)
  · filter_upwards [hreg] with ω hE ⟨⟨⟨hω2, hω4⟩, l, hl0, hlow⟩, hω7⟩ x hx y hy hxy δ H k₀ hδ hδ1 hH hk hsum hrx hry
    obtain ⟨x', y', hnear, hM⟩ := near_ends hE hU hbl.le hpl hl0 hlow hUρ hω2 hω4 hδ₀ hδ₀1 hC₁₀ hthr
      (fun S hS hz => htube n hnn S hS fun z hzS => (Real.exp_le_exp.2 (neg_le_neg hCN1)).trans (hz z hzS)) hx hy
      (hxy.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hcN))) (hxy.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hcτ)))
    exact last_step hω7 (zero_le_one.trans (by linarith)) hC₇.le hn0 hC₇n hc0 c3 c4 hΦ₇ hx hy (hnear.trans (near_num hκn hN2)) hM hδ hδ1 hH hk hsum hrx hry
  · exact prob_num hC₂' hC₄ hCl hC₇ (Real.exp_pos _).le hc₄ hn0 hN2 c6 c5 c7 (by linarith)

end ChargeContinuity.P7
