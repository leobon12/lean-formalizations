import StrongConfluence.AttCurve
import StrongConfluence.SpnCube
import NonposCharge.Proofs.S11FinA

/-!
# The attachment, part 3: the attachment in a cubic shell

The shell is `B_R(z) \ B̄_r(z)` (sup norm), any center and radii (`Nrm.shl z r₀ a b` is the case
`r = r₀ a`, `R = r₀ b`); the radius of `x` is `supD z x`; `I` is the middle third of `[r, R]`;
level `k` has the mesh `ϱ 2^{-k}` (`ϱ` = scale of the template).
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric HigherDimLFPP.DGZ
open NonposCharge.Proofs (supD supD_le_iff supD_lt_iff)
open scoped ENNReal

namespace StrongConfluence.Att

variable {d : ℕ}

lemma continuous_supD (z : Space d) : Continuous (supD z) :=
  ((PiLp.continuous_ofLp 2 _).sub continuous_const).norm

lemma supD_triangle (z x y : Space d) : supD z y ≤ supD z x + supD x y := by
  have h : (fun i => y i - z i) = (fun i => x i - z i) + fun i => y i - x i := by
    ext i; simp
  rw [supD, h]
  exact norm_add_le _ _

/-- Euclidean distance against the sup norm. -/
lemma dist_le_of_mem_cbox {x y : Space d} {r : ℝ} (hr : 0 ≤ r) (h : y ∈ cbox x r) :
    dist y x ≤ √d * r := by
  rw [EuclideanSpace.dist_eq]
  have h1 : ∑ i, dist (y i) (x i) ^ 2 ≤ d * r ^ 2 := by
    calc ∑ i, dist (y i) (x i) ^ 2 ≤ ∑ _i : Fin d, r ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h i) 2
      _ = d * r ^ 2 := by simp
  calc √(∑ i, dist (y i) (x i) ^ 2) ≤ √(d * r ^ 2) := Real.sqrt_le_sqrt h1
    _ = √d * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

/-- The middle third `I` of the radii of the shell. -/
def midThird (r R : ℝ) : Set ℝ := Icc (r + (R - r) / 3) (r + 2 * (R - r) / 3)

/-- **The attachment, the statement.**  `m` with `10 ϱ 2^{-m} ≤ (R - r)/3`.  For all `k ≥ m` and all
`x` of the shell with radius in `I`:
* `hlink` = the links, the chaining, part (c): a curve from `rep k x` to `rep (k+1) x`, inside the open shell and inside
  `B̄_{η k}(x)` with `η k → 0` (`η k = Π(k) ϱ 2^{-k}`), of length `≤ 2^{σk} s_k(x)`;
* `hlow` = the lower bound at one level, the chaining, part (e): every curve in `B̄_{5ϱ2^{-k}}(x)` from `x` to the boundary of this cube
  has length `≥ 2^{-σk} s_k(x)`.
`P` runs from `B̄_r(z)` to the outside of `B_R(z)`.  Then there are a level `t ∈ I` and the first point
`x = P s` of radius `t`, and a curve in the open shell from `rep m x` to `x` of length
`≤ (10 ϱ / |I|) Σ_{k ≥ m} 2^{-(1-2σ)k} · len P`, where `|I| = (R - r)/3`. -/
theorem attachment_shell (D : LSCMetric (Space d)) {z : Space d} {r R ϱ σ : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (hϱ : 0 < ϱ) (hσ : σ < 1 / 2) {m : ℕ} (hm : 10 * (ϱ * (1 / 2) ^ m) ≤ (R - r) / 3)
    {s : ℕ → Space d → ℝ} {rep : ℕ → Space d → Space d} {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k)
    (hη : Tendsto η atTop (𝓝 0))
    (hlink : ∀ k ≥ m, ∀ x, supD z x ∈ midThird r R → ∃ (γ : ℝ → Space d) (a b : ℝ),
      Connects D.toExtMetric (obox z R \ cbox z r) (rep k x) (rep (k + 1) x)
        (ENNReal.ofReal ((2 : ℝ) ^ (σ * k) * s k x)) γ a b ∧ MapsTo γ (Icc a b) (cbox x (η k)))
    (hlow : ∀ k ≥ m, ∀ x, supD z x ∈ midThird r R → ∀ (Q : ℝ → Space d) (a b : ℝ),
      D.toExtMetric.IsCurve Q a b → ContinuousOn Q (Icc a b) → D.toExtMetric.len Q a b < ∞ →
      Q a = x → MapsTo Q (Icc a b) (cbox x (5 * (ϱ * (1 / 2) ^ k))) →
      Q b ∉ obox x (5 * (ϱ * (1 / 2) ^ k)) →
        ENNReal.ofReal ((2 : ℝ) ^ (-(σ * k)) * s k x) ≤ D.toExtMetric.len Q a b)
    {P : ℝ → Space d} {u v : ℝ} (hP : D.toExtMetric.IsCurve P u v) (hPc : ContinuousOn P (Icc u v))
    (hfin : D.toExtMetric.len P u v < ∞) (hu : P u ∈ cbox z r) (hv : P v ∉ obox z R) :
    ∃ t ∈ midThird r R, ∃ s ∈ Icc u v, supD z (P s) = t ∧
      (∀ q ∈ Ico u s, supD z (P q) < t) ∧
      ∃ γ : ℝ → Space d, ContinuousOn γ (Icc 0 1) ∧
        Connects D.toExtMetric (obox z R \ cbox z r) (rep m (P s)) (P s)
          (ENNReal.ofReal (10 * ϱ / ((R - r) / 3) *
            ∑' k : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + k : ℕ) : ℝ)))) *
              D.toExtMetric.len P u v) γ 0 1 := by
  have hw : 0 < (R - r) / 3 := by linarith
  have hR : 0 < R := hr.trans_lt hrR
  -- the mesh sizes
  have hrpos : ∀ k : ℕ, 0 < ϱ * (1 / 2 : ℝ) ^ k := fun k => by positivity
  have hrle : ∀ k : ℕ, ϱ * (1 / 2 : ℝ) ^ (m + k) ≤ ϱ * (1 / 2) ^ m := fun k =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hϱ.le
  have hP0 : supD z (P u) ≤ r := (supD_le_iff hr).2 hu
  have hP1 : R ≤ supD z (P v) := not_lt.1 fun h => hv ((supD_lt_iff hR).1 h)
  have hVmem : ∀ x, supD z x ∈ midThird r R → x ∈ obox z R \ cbox z r := fun x hx =>
    ⟨(supD_lt_iff hR).1 (by linarith [hx.2]), fun h => by
      linarith [(supD_le_iff hr).2 h, hx.1]⟩
  -- the weights
  set b : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((2 : ℝ) ^ (2 * σ * ((m + k : ℕ) : ℝ)))
  set low : ℕ → Space d → ℝ≥0∞ := fun k x =>
    ENNReal.ofReal ((2 : ℝ) ^ (-(σ * ((m + k : ℕ) : ℝ))) * s (m + k) x)
  have hb : ∀ k x, b k * low k x =
      ENNReal.ofReal ((2 : ℝ) ^ (σ * ((m + k : ℕ) : ℝ)) * s (m + k) x) := fun k x => by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add two_pos]
    congr 3; ring
  have hterm : ∀ k : ℕ, (2 : ℝ) ^ (2 * σ * ((m + k : ℕ) : ℝ)) *
      (10 * (ϱ * (1 / 2) ^ (m + k))) =
      10 * ϱ * (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + k : ℕ) : ℝ))) := fun k => by
    have h1 : (1 / 2 : ℝ) ^ (m + k) = (2 : ℝ) ^ (-((m + k : ℕ) : ℝ)) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    rw [h1, show -((1 - 2 * σ) * ((m + k : ℕ) : ℝ)) =
      2 * σ * ((m + k : ℕ) : ℝ) + -((m + k : ℕ) : ℝ) by ring, Real.rpow_add two_pos]
    ring
  have hsum0 : Summable fun k : ℕ => (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + k : ℕ) : ℝ))) := by
    have hq : (2 : ℝ) ^ (-(1 - 2 * σ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left
      ((2 : ℝ) ^ (-((1 - 2 * σ) * m)))).congr fun k => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have hsumE : ∑' k, b k * ENNReal.ofReal (10 * (ϱ * (1 / 2) ^ (m + k))) =
      ENNReal.ofReal (10 * ϱ * ∑' k : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + k : ℕ) : ℝ)))) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (hsum0.mul_left _)]
    exact tsum_congr fun k => by rw [← ENNReal.ofReal_mul (by positivity), hterm k]
  -- the lower bound for the pieces of `P`
  have H1 : ∀ k, ∀ a ∈ Icc u v, supD z (P a) ∈ Icc (r + (R - r) / 3) (r + 2 * (R - r) / 3) →
      ∀ a' ∈ Icc a v, supD z (P a) + 10 * (ϱ * (1 / 2) ^ (m + k)) ≤ supD z (P a') →
        low k (P a) ≤ D.toExtMetric.len P a a' := by
    intro k a ha hrad a' ha' hraise
    have hout : P a' ∉ obox (P a) (5 * (ϱ * (1 / 2) ^ (m + k))) := fun h => by
      have h1 := (supD_lt_iff (by linarith [hrpos (m + k)])).2 h
      linarith [supD_triangle z (P a) (P a'), hrpos (m + k)]
    have hsub : Icc a a' ⊆ Icc u v := Icc_subset_Icc ha.1 ha'.2
    obtain ⟨c, hc, -, hcf, hcin⟩ := Spn.exists_first_hit ha'.1 (hPc.mono hsub)
      (isOpen_obox (P a) (5 * (ϱ * (1 / 2) ^ (m + k)))).isClosed_compl
      (not_not.2 (mem_obox_self _ (by linarith [hrpos (m + k)]))) hout
    rw [frontier_compl] at hcf
    have hcf' := Spn.frontier_obox_subset _ hcf
    have hsub' : Icc a c ⊆ Icc a a' := Icc_subset_Icc le_rfl hc.2
    refine (hlow (m + k) (by omega) (P a) hrad P a c ⟨hc.1, hP.2.mono (hsub'.trans hsub)⟩
      (hPc.mono (hsub'.trans hsub)) ((eVariationOn.mono _ (hsub'.trans hsub)).trans_lt hfin) rfl
      (fun e he => ?_) hcf'.2).trans (eVariationOn.mono _ hsub')
    rcases he.2.eq_or_lt with rfl | hlt
    · exact hcf'.1
    · exact obox_subset_cbox _ _ (not_not.1 (hcin e ⟨he.1, hlt⟩))
  have H2 : Tendsto (fun k => √d * η (m + k)) atTop (𝓝 0) := by
    have := (hη.comp (tendsto_add_atTop_nat m)).const_mul √(d : ℝ)
    rw [mul_zero] at this
    exact this.congr fun k => by rw [Function.comp_apply, add_comm]
  have H3 : ∀ k, ∀ x ∈ obox z R \ cbox z r,
      supD z x ∈ Icc (r + (R - r) / 3) (r + 2 * (R - r) / 3) → ∃ (γ : ℝ → Space d) (a c : ℝ),
        Connects D.toExtMetric (obox z R \ cbox z r) (rep (m + k) x) (rep (m + (k + 1)) x)
          (b k * low k x) γ a c ∧ ∀ t ∈ Icc a c, dist (γ t) x ≤ √d * η (m + k) := by
    intro k x _ hx
    obtain ⟨γ, a, c, hγ, hnear⟩ := hlink (m + k) (by omega) x hx
    refine ⟨γ, a, c, ?_, fun e he => dist_le_of_mem_cbox (hη0 _) (hnear he)⟩
    rw [hb k x]
    exact hγ
  obtain ⟨t, ht, q, hq, h1, h2, γ, hγc, hγ⟩ := attachment D (V := obox z R \ cbox z r)
    (ρ := supD z) (α := r + (R - r) / 3) (β := r + 2 * (R - r) / 3)
    (h := fun k => 10 * (ϱ * (1 / 2) ^ (m + k))) (low := low) (b := b)
    (rep := fun k => rep (m + k)) (η := fun k => √d * η (m + k)) hP hfin.ne
    ((continuous_supD z).comp_continuousOn hPc) (by linarith) (fun k => by positivity)
    (by linarith) (fun k => by linarith [hrle k]) (fun a _ ha => hVmem _ ha) H1
    (by rw [hsumE]; exact ENNReal.ofReal_ne_top) H2 H3
  refine ⟨t, ht, q, hq, h1, h2, γ, hγc, ?_⟩
  have hcost : (∑' k, b k * ENNReal.ofReal (10 * (ϱ * (1 / 2) ^ (m + k)))) *
      D.toExtMetric.len P u v / ENNReal.ofReal (r + 2 * (R - r) / 3 - (r + (R - r) / 3)) =
      ENNReal.ofReal (10 * ϱ / ((R - r) / 3) *
        ∑' k : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + k : ℕ) : ℝ)))) *
          D.toExtMetric.len P u v := by
    rw [hsumE, show r + 2 * (R - r) / 3 - (r + (R - r) / 3) = (R - r) / 3 by ring,
      ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos hw]
    congr 2; ring
  rw [hcost] at hγ
  exact hγ

/-- **The attachment for an arm of the shell, in either direction** (`Spn.IsArm`): some point `x` of the arm with
radius in the middle third is joined in the open shell to its representative `rep m x`. -/
theorem attachment_arm (D : LSCMetric (Space d)) {z : Space d} {r R ϱ σ : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (hϱ : 0 < ϱ) (hσ : σ < 1 / 2) {m : ℕ} (hm : 10 * (ϱ * (1 / 2) ^ m) ≤ (R - r) / 3)
    {s : ℕ → Space d → ℝ} {rep : ℕ → Space d → Space d} {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k)
    (hη : Tendsto η atTop (𝓝 0))
    (hlink : ∀ k ≥ m, ∀ x, supD z x ∈ midThird r R → ∃ (γ : ℝ → Space d) (a b : ℝ),
      Connects D.toExtMetric (obox z R \ cbox z r) (rep k x) (rep (k + 1) x)
        (ENNReal.ofReal ((2 : ℝ) ^ (σ * k) * s k x)) γ a b ∧ MapsTo γ (Icc a b) (cbox x (η k)))
    (hlow : ∀ k ≥ m, ∀ x, supD z x ∈ midThird r R → ∀ (Q : ℝ → Space d) (a b : ℝ),
      D.toExtMetric.IsCurve Q a b → ContinuousOn Q (Icc a b) → D.toExtMetric.len Q a b < ∞ →
      Q a = x → MapsTo Q (Icc a b) (cbox x (5 * (ϱ * (1 / 2) ^ k))) →
      Q b ∉ obox x (5 * (ϱ * (1 / 2) ^ k)) →
        ENNReal.ofReal ((2 : ℝ) ^ (-(σ * k)) * s k x) ≤ D.toExtMetric.len Q a b)
    {P : ℝ → Space d} {u v : ℝ} (hP : Spn.IsArm D.toExtMetric (cbox z r) (obox z R) P u v) :
    ∃ s ∈ Icc u v, supD z (P s) ∈ midThird r R ∧
      ∃ γ : ℝ → Space d, ContinuousOn γ (Icc 0 1) ∧
        Connects D.toExtMetric (obox z R \ cbox z r) (rep m (P s)) (P s)
          (ENNReal.ofReal (10 * ϱ / ((R - r) / 3) *
            ∑' k : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + k : ℕ) : ℝ)))) *
              D.toExtMetric.len P u v) γ 0 1 := by
  rcases (hP.cube hrR).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hP' := hP.reverse
    obtain ⟨t, ht, q, hq, hqt, -, γ, hγc, hγ⟩ := attachment_shell D hr hrR hϱ hσ hm hη0 hη hlink
      hlow hP'.2.1 hP'.2.2.1 hP'.2.2.2.1 (by simpa using h2.1) (by simpa using h1.2)
    rw [D.toExtMetric.len_reverse P hP.1.le] at hγ
    exact ⟨u + v - q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, hqt ▸ ht, γ, hγc, hγ⟩
  · obtain ⟨t, ht, q, hq, hqt, -, γ, hγc, hγ⟩ := attachment_shell D hr hrR hϱ hσ hm hη0 hη hlink
      hlow hP.2.1 hP.2.2.1 hP.2.2.2.1 h1.1 h2.2
    exact ⟨q, hq, hqt ▸ ht, γ, hγc, hγ⟩

end StrongConfluence.Att
