import ChargeContinuity.P7Ends
import ChargeContinuity.SkelD
import ChargeContinuity.A6Ex
import ChargeContinuity.StatementCheckAssignment
import ChargeContinuity.P7Num

/-!
# `StP7`, part 4: exact end points, one event for all end points and all regularity data

`EndEv`: for all `x, y ∈ Kc` which are regular with the data `(δ,H,k₀)`, `H + k₀ + Φ(1/δ) ≤ cδm`, and all `x', y' ∈ U` within `e^{-κm}`: `M_E(x,y) ≤ (1 + C/m) M_E(x',y') + e^{-cδm}`.
`core`: this holds off probability `C e^{-cm}`, for every real `m > 0`. Suppliers `StB7`(a) (a bound for `χ` on `[a,b]`), `StB9`, `StB10`, `StD1`.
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

/-- **exact end points from near end points** -/
def EndEv (E : ExtMetric (Space d)) (w : Space d → ℝ) (U Kc : Set (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (q κ C c m : ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Kc, ∀ y ∈ Kc, ∀ x' y' : Space d, ‖x - x'‖ + ‖y - y'‖ ≤ Real.exp (-(κ * m)) → ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ H → 0 ≤ k₀ → H + k₀ + Φ (1 / δ) ≤ c * δ * m → RegPt φ g q δ H k₀ x → RegPt φ g q δ H k₀ y →
    wdist E w U x y ≤ ENNReal.ofReal (1 + C / m) * wdist E w U x' y' + ENNReal.ofReal (Real.exp (-(c * δ * m)))

theorem EndEv.mono {E : ExtMetric (Space d)} {w : Space d → ℝ} {U Kc : Set (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {q κ C C' c c' m : ℝ} {Φ Φ' : ℝ → ℝ} (h : EndEv E w U Kc φ g q κ C c m Φ) (hm : 0 < m) (hC : C ≤ C') (hc : c' ≤ c)
    (hΦ : ∀ x, 1 ≤ x → Φ x ≤ Φ' x) : EndEv E w U Kc φ g q κ C' c' m Φ' := fun x hx y hy x' y' hxy δ H k₀ hδ hδ1 hH hk hsum hrx hry => by
  have h1 : c' * δ * m ≤ c * δ * m := by gcongr
  refine (h x hx y hy x' y' hxy δ H k₀ hδ hδ1 hH hk (by linarith [hΦ _ (one_le_one_div hδ hδ1)]) hrx hry).trans ?_
  gcongr

theorem exists_msh_le {r : ℝ} (hr : 0 < r) : ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → 5 * msh J ≤ r := by
  have h1 : Tendsto (fun J : ℕ => 5 * msh J) atTop (𝓝 0) := by
    simpa [msh] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul 5
  exact eventually_atTop.1 (h1.eventually (Iic_mem_nhds hr))

theorem core [NeZero d] {K : NoiseKernel d} (h7 : StB7 d K) (h9 : StB9 d K) (h10 : StB10 d K) (h1 : StD1 d) (hd : 2 ≤ d) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
      ∀ (φ : PinDensity (Space d)) (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → ∀ κ : ℝ, 0 < κ → ∀ ν : Nm d, (ν = .sph ∨ ν = .pin (pinA d)) →
        ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ A1.InT Φ ∧
          ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), ∀ s ∈ Icc a b, ∀ m : ℝ, 0 < m → Off μ (C * Real.exp (-(c * m))) fun ω =>
            EndEv (D s (nf S ν ω)).toExtMetric w U Kc φ (nf S ν ω) (chg χ s) κ C c m Φ := by
  obtain ⟨pm, hpm, hB⟩ := good_bands h9 h10 hd
  obtain ⟨q₀, q₁, hq₀, hq₁, hD1⟩ := h1 K
  refine ⟨min pm q₀, min pm q₁, lt_min hpm hq₀, lt_min hpm hq₁, fun χ D a b β θ R hW φ U w p Pl Kc hU κ hκ ν hν => ?_⟩
  -- the constants
  obtain ⟨A, Cs, hA, hCs, hB⟩ := hB χ D a b β θ R (hW.mono (min_le_left _ _) (min_le_left _ _))
  have hb0 : 0 < b := hW.pos.trans_le hW.le
  have hχ : ∀ t ∈ Icc a b, |χ t| ≤ |χ a| + √(2 * d) * (b - a) := fun t ht => by
    have h3 := (h7 hd χ D hW.fam).1 a t hW.pos (hW.pos_of_mem ht)
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h3
    have h4 : √(2 * (d : ℝ)) * (t - a) ≤ √(2 * d) * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
    linarith [abs_sub_abs_le_abs_sub (χ t) (χ a)]
  obtain ⟨b₁, c₁, -, hc₁, -, hD1⟩ := hD1 a b (|χ a| + √(2 * d) * (b - a))
  obtain ⟨hUo, -⟩ := A6.isDom_isOpen hU.dom
  obtain ⟨r₀, hr₀, hthick⟩ := hU.compact.exists_cthickening_subset_open hUo hU.subset
  obtain ⟨W, hWb⟩ := (hU.compact.cthickening (r := r₀)).bddAbove_image ((A6.bdy_cont hU.weight).mono hthick)
  obtain ⟨ρ, hρ, hKρ⟩ := hU.compact.isBounded.subset_closedBall_lt 0 (0 : Space d)
  obtain ⟨CB, hCB, hB⟩ := hB ρ hρ.le
  obtain ⟨CD, cD, ΦD, hCD, hcD, hΦD, hD1⟩ := hD1 χ D β θ R (hW.mono (min_le_right _ _) (min_le_right _ _)) hχ ν φ ρ 0 1 hρ le_rfl one_pos
  obtain ⟨J₀, hJ₀⟩ := exists_msh_le hr₀
  set W₀ : ℝ := max 1 W with hW₀
  have hW0 : 0 < W₀ := one_pos.trans_le (le_max_left _ _)
  have hA0 : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  set c₄ : ℝ := κ / (4 * Real.log A) with hc₄
  have hc40 : 0 < c₄ := by positivity
  have hc4A : 4 * c₄ * Real.log A = κ := by rw [hc₄]; field_simp
  set M : ℝ := 1 + 2 * CD + J₀ with hM
  set c₅ : ℝ := min 1 (cD / (2 * CD)) with hc₅
  have hc50 : 0 < c₅ := lt_min one_pos (by positivity)
  set c : ℝ := min (c₅ * c₄) (min (c₁ * c₄ / (b + 2)) (c₄ / (2 * (CD + 1)))) with hc
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcc1 : c ≤ c₅ * c₄ := min_le_left _ _
  have hcc2 : (b + 2) * c ≤ c₁ * c₄ := by
    have h2 : c ≤ c₁ * c₄ / (b + 2) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at h2
  have hcc3 : (CD + 1) * c ≤ c₄ / 2 := by
    have h2 : c ≤ c₄ / (2 * (CD + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  set K₀ : ℝ := 4 * W₀ * (1 + Cs) * CD with hK₀
  have hK0 : 0 < K₀ := by positivity
  refine ⟨CB + CD + Real.exp (c * M / c₄) + 4 * W₀ * Cs / c₄, c, fun x => ΦD x + (1 + |Real.log K₀|), by positivity, hc0, hΦD.add (A1.InT.const (by linarith [abs_nonneg (Real.log K₀)])), ?_⟩
  intro Ω _ μ S s hs m hm
  have := S.isProbabilityMeasure
  -- small `m`: nothing to prove
  rcases lt_or_ge (c₄ * m) M with hsmall | hlarge
  · refine off_of_one_le (num_small hc0 hc40 hsmall ?_) _
    have : 0 ≤ 4 * W₀ * Cs / c₄ := by positivity
    linarith
  -- the number of levels
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, c₄ * m ≤ J ∧ (J : ℝ) ≤ 2 * (c₄ * m) := by
    refine ⟨⌊2 * (c₄ * m)⌋₊, ?_, Nat.floor_le (by positivity)⟩
    have h2 := Nat.lt_floor_add_one (2 * (c₄ * m))
    have h3 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    linarith
  have hJ₀0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hJ1' : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1'
  have hJJ : J₀ ≤ J := by
    have : (J₀ : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hCDJ : 1 ≤ (J : ℝ) / (2 * CD) := by rw [one_le_div (by positivity)]; linarith
  have hfield : IsWorkField S (nf S ν) := by rcases hν with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
  have hreg := A7.ae_reg (hW.fam s (hW.pos_of_mem hs)) μ (nf S ν) (ST.isAdmissible_of_field (field_of_work hd S hfield))
  refine (((hB S (nf S ν) hfield s hs J).and (hD1 S s hs (J / (2 * CD)) hCDJ) (by positivity) (by positivity)).of_ae ?_).le ?_
  swap
  · rw [add_assoc (CB + CD)]
    exact num_prob hCB hCD hcD hc40 hm (by positivity) hcc1 hJ1
  filter_upwards [hreg] with ω hE ⟨hbands, hloc⟩ x hx y hy x' y' hxy δ H k₀ hδ hδ1 hH hk hsum hrx hry
  have hx1 : (1 : ℝ) ≤ 1 / δ := one_le_one_div hδ hδ1
  have hΦ1 := hΦD.one_le _ hx1
  have hlogK := abs_nonneg (Real.log K₀)
  have hthr : CD * (J / (2 * CD) + k₀) + ΦD (1 / δ) ≤ J := num_thr hCD hc0 hm hδ1 (zero_le_one.trans hΦ1) hH hk hlogK hcc3 hJ1 hsum
  have hball : ∀ x ∈ Kc, Metric.ball x (5 * msh J) ⊆ Metric.cthickening r₀ Kc := fun x hx =>
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (hJ₀ J hJJ))).trans (Metric.closedBall_subset_cthickening hx r₀)
  have hz0 : 0 < CD * Real.exp (s * H - c₁ * δ * J) := by positivity
  have hclose : ‖x - x'‖ + ‖y - y'‖ ≤ A ^ (-(2 * J : ℤ)) := hxy.trans (num_close (by linarith) hc4A hJ2)
  have hmem : ∀ x ∈ Kc, ‖x‖ ≤ ρ := fun x hx => mem_closedBall_zero_iff.1 (hKρ hx)
  have key := ends_det (E := (D s (nf S ν ω)).toExtMetric) (w := w) hE (A6.bdy_cont hU.weight) hU.weight.one_le hA hCs hW0 hJ1' hz0 (fun x hx => (hball x hx).trans hthick)
    (fun x hx p hp => (hWb (mem_image_of_mem w (hball x hx hp))).trans (le_max_right _ _)) hx hy hclose (hbands x (hmem x hx)) (hbands y (hmem y hy))
    (hloc.reach δ H k₀ hδ hδ1 hk J hthr x (hKρ hx) hrx) (hloc.reach δ H k₀ hδ hδ1 hk J hthr y (hKρ hy) hry)
    (hloc.join δ H k₀ hδ hδ1 hk J hthr x (hKρ hx) y (hKρ hy) hrx hry)
  refine key.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)) _
    have e1 : 4 * W₀ * Cs / J ≤ 4 * W₀ * Cs / c₄ / m := by rw [div_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hJ1
    refine e1.trans (div_le_div_of_nonneg_right ?_ hm.le)
    have := Real.exp_pos (c * M / c₄)
    linarith
  · rw [show 4 * W₀ * (1 + Cs) * (CD * Real.exp (s * H - c₁ * δ * J)) = K₀ * Real.exp (s * H - c₁ * δ * J) by rw [hK₀]; ring]
    exact num_cost hK0 hc₁ hm hδ hb0.le hs.2 hH (le_abs_self _) hlogK hcc2 hJ1 (by linarith)

/-- **`core` for both work fields**, with one set of constants -/
theorem core_work [NeZero d] {K : NoiseKernel d} (h7 : StB7 d K) (h9 : StB9 d K) (h10 : StB10 d K) (h1 : StD1 d) (hd : 2 ≤ d) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
      ∀ (φ : PinDensity (Space d)) (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → ∀ κ : ℝ, 0 < κ →
        ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ A1.InT Φ ∧
          ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → ∀ s ∈ Icc a b, ∀ m : ℝ, 0 < m → Off μ (C * Real.exp (-(c * m))) fun ω =>
            EndEv (D s (g ω)).toExtMetric w U Kc φ (g ω) (chg χ s) κ C c m Φ := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := core h7 h9 h10 h1 hd
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ D a b β θ R hW φ U w p Pl Kc hU κ hκ => ?_⟩
  obtain ⟨C, c, Φ, hC, hc, hΦ, h2⟩ := h χ D a b β θ R hW φ U w p Pl Kc hU κ hκ .sph (Or.inl rfl)
  obtain ⟨C', c', Φ', hC', hc', hΦ', h3⟩ := h χ D a b β θ R hW φ U w p Pl Kc hU κ hκ (.pin (pinA d)) (Or.inr rfl)
  refine ⟨C + C', min c c', fun x => Φ x + Φ' x, by positivity, lt_min hc hc', hΦ.add hΦ', fun S g hg s hs m hm => ?_⟩
  obtain ⟨ν, hν, rfl⟩ := hg.exists_nf
  rcases hν with rfl | rfl
  · refine ((h2 S s hs m hm).mono fun ω h4 => h4.mono hm (by linarith) (min_le_left _ _) fun x hx => by linarith [hΦ'.pos hx]).le ?_
    gcongr
    · linarith
    · exact min_le_left _ _
  · refine ((h3 S s hs m hm).mono fun ω h4 => h4.mono hm (by linarith) (min_le_right _ _) fun x hx => by linarith [hΦ.pos hx]).le ?_
    gcongr
    · linarith
    · exact min_le_right _ _

end ChargeContinuity.P7
