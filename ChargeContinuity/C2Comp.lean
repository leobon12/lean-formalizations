import ChargeContinuity.C2Pen
import ChargeContinuity.C2Step
import ChargeContinuity.C3Meas
import ChargeContinuity.A6Defs

/-!
# `StC2`, part 4: the menu of targets, the choice of the target, the competitor (deterministic)

* `mt m c`: the targets of the menu, `c : Mn d (menuN d m)`, a finite type; `card_menu`: at most `K 2^{2dm}` of them.
* `exists_target`: a crossing of the shell of cost `≤ 1` gives a target of the menu and a path of length `≤ 2` with a cheap step at each of the two targets.
* `g_le`: seen from `v`, this path is a competitor; `g ≤ λp + 2 log 2` if both penalties are `≤ p`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs.Mean (Fld sh)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal NNReal

namespace ChargeContinuity.C2
open Skel Skel.Sec3
variable {d : ℕ}

/-! ### The menu -/

/-- the index set of the menu: integer coordinates of the two centres, the two coordinates, the two signs -/
abbrev Mn (d N : ℕ) : Type := (Fin 2 → Fin d → Finset.Icc (-(N : ℤ)) N) × (Fin 2 → Fin d) × (Fin 2 → Bool)

/-- the number of grid points in each direction -/
def menuN (d m : ℕ) : ℕ := 201 * d * 2 ^ m

/-- the target with the index `c` -/
def mt (m : ℕ) (c : Mn d (menuN d m)) : Tgt d := ⟨fun i => WithLp.toLp 2 fun k => msh m / (100 * d) * ((c.1 i k : ℤ) : ℝ), c.2.1, fun i => if c.2.2 i then 1 else -1⟩

theorem card_menu (hd : 0 < d) (m : ℕ) : (Fintype.card (Mn d (menuN d m)) : ℝ) ≤ (403 * d) ^ (2 * d) * (4 * d ^ 2) * 2 ^ (2 * d * m) := by
  have h1 : Fintype.card (Finset.Icc (-(menuN d m : ℤ)) (menuN d m)) = 2 * menuN d m + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]; omega
  have h2 : 2 * menuN d m + 1 ≤ 403 * d * 2 ^ m := by
    have : 1 ≤ d * 2 ^ m := Nat.mul_pos hd (by positivity)
    rw [menuN]; nlinarith
  have h3 : Fintype.card (Mn d (menuN d m)) ≤ ((403 * d * 2 ^ m) ^ d) ^ 2 * (d ^ 2 * 2 ^ 2) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, h1]
    gcongr
  calc _ ≤ (((403 * d * 2 ^ m) ^ d) ^ 2 * (d ^ 2 * 2 ^ 2) : ℝ) := by exact_mod_cast h3
    _ = _ := by rw [← pow_mul, mul_pow, ← pow_mul, mul_comm d 2, mul_comm m (2 * d)]; ring

theorem exists_index (hd : 0 < d) (m : ℕ) {x : Space d} (hx : x ∈ cbox (0 : Space d) 2) :
    ∃ n : Fin d → Finset.Icc (-(menuN d m : ℤ)) (menuN d m), rd (msh m / (100 * d)) x = WithLp.toLp 2 fun k => msh m / (100 * d) * ((n k : ℤ) : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmem : ∀ k, ⌊x k / (msh m / (100 * d))⌋ ∈ Finset.Icc (-(menuN d m : ℤ)) (menuN d m) := fun k => by
    have h1 : |x k| ≤ 2 := by simpa using hx k
    have h2 : x k / (msh m / (100 * d)) = x k * (100 * d * 2 ^ m) := by rw [msh, inv_pow]; field_simp
    have h3 : (1 : ℝ) ≤ d * 2 ^ m := one_le_mul_of_one_le_of_one_le hd' (one_le_pow₀ one_le_two)
    rw [abs_le] at h1
    rw [Finset.mem_Icc, h2]
    constructor
    · rw [Int.le_floor, menuN]; push_cast; nlinarith [h1.1]
    · refine Int.floor_le_iff.2 ?_
      rw [menuN]; push_cast; nlinarith [h1.2]
  exact ⟨fun k => ⟨_, hmem k⟩, rfl⟩

/-! ### The choice of the target -/

/-- **The target of a cheap crossing.** `hch` is the conclusion of `StB7`(c), `hex` the one of `StB2`(a) at all depths `≥ m`. -/
theorem exists_target {D : ExtMetric (Space d)} (hd : 0 < d) (hD : Reg D) {f : Fld d} {χ t η : ℝ} {m : ℕ} (hm : msh m ≤ 1 / 1000) (hT : TX D ≤ 1)
    (hch : ∀ (N : ℕ) (z : ℕ → Space d), (∀ i ≤ N, ‖z i‖ ≤ 2 * d + 1) → (∀ i < N, ‖z (i + 1) - z i‖ ≤ 4 * msh m) → 1 / 16 ≤ ‖z 0 - z N‖ → Real.exp (-η * m) ≤ ∑ i ∈ Finset.range (N + 1), un χ t f m (z i))
    (hex : ∀ l : ℕ, ∀ x ∈ cbox (0 : Space d) 2, ∀ (Q : ℝ → Space d) (s s' : ℝ), IsPath D Q s s' → Q s = x → msh (m + l) ≤ ‖Q s' - x‖ → ENNReal.ofReal (Real.exp (-η * ↑(m + l)) * un χ t f (m + l) x) ≤ D.len Q s s') :
    ∃ n : Mn d (menuN d m), (mt m n).Ok ∧ ∃ (P : ℝ → Space d) (u v : ℝ), IsPath D P u v ∧ ContinuousOn P (Icc u v) ∧ MapsTo P (Icc u v) (cbox 0 2) ∧ D.len P u v ≤ 2 ∧
      ∀ i, ∃ a b c, u ≤ a ∧ c ≤ v ∧ StepData D f χ t η m ((mt m n).z i) ((mt m n).j i) ((mt m n).s i) P a b c := by
  have hr := msh_pos m
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt : TX D < 2 := hT.trans_lt (by norm_num)
  rw [TX, Tkt.shCross, Tkt.cross_eq_iInf] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨P, u, v, hP, hL⟩ := hlt
  have hc : ContinuousOn P (Icc u v) := NonposCharge.Proofs.isCurve_continuousOn hD hP.curve
  have hbox : MapsTo P (Icc u v) (cbox 0 2) := fun s hs => by simpa using (hP.mapsTo hs).1
  have huv : u ≤ v := hP.curve.1
  obtain ⟨j₀, σ₀, hσ₀, hv⟩ : ∃ (j : Fin d) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ 2 ≤ σ * P v j := by
    have h1 : ¬ ∀ k, |P v k - (0 : Space d) k| < 1 * 2 := hP.right.2
    push Not at h1
    obtain ⟨j, hj⟩ := h1
    simp only [PiLp.zero_apply, sub_zero, one_mul] at hj
    rcases le_total 0 (P v j) with h | h
    · exact ⟨j, 1, Or.inl rfl, by rwa [one_mul, ← abs_of_nonneg h]⟩
    · exact ⟨j, -1, Or.inr rfl, by rwa [neg_one_mul, ← abs_of_nonpos h]⟩
  have hu : σ₀ * P u j₀ ≤ 1 := by
    have h1 : |P u j₀| ≤ 1 := by simpa using hP.left.1 j₀
    rw [abs_le] at h1
    rcases hσ₀ with rfl | rfl <;> linarith [h1.1, h1.2]
  have step : ∀ lo hi : ℝ, 1 ≤ lo → hi ≤ 2 → lo + 1 / 8 ≤ hi → ∃ (a b c σ : ℝ) (j : Fin d), u ≤ a ∧ a ≤ c ∧ c ≤ v ∧ lo ≤ σ₀ * P a j₀ ∧ σ₀ * P a j₀ ≤ hi ∧ StepData D f χ t η m (rd (msh m / (100 * d)) (P a)) j σ P a b c := by
    intro lo hi h1 h2 h3
    obtain ⟨a, c, ha, hac, hcv, h4, h5, h6, h7⟩ := exists_cheap hd huv hc hL.le hbox hσ₀ h3 (hu.trans h1) (h2.trans hv) hm (η := η) (U := un χ t f m) (fun x => by rw [un_exp]; exact Real.exp_pos _) hch
    have hsub : Icc a c ⊆ Icc u v := Icc_subset_Icc ha hcv
    have hpath : ∀ s ∈ Icc a c, ∀ s' ∈ Icc s c, IsPath D P s s' := fun s hs s' hs' =>
      ⟨⟨hs'.1, hP.curve.2.mono (Icc_subset_Icc (ha.trans hs.1) (hs'.2.trans hcv))⟩, ne_top_of_le_ne_top hP.finite (eVariationOn.mono _ (Icc_subset_Icc (ha.trans hs.1) (hs'.2.trans hcv)))⟩
    obtain ⟨j, σ, b, h8⟩ := exists_stepData hd (hpath a (left_mem_Icc.2 hac) c (right_mem_Icc.2 hac)) (hc.mono hsub) h6 h7
      fun l s hs s' hs' h => hex l (P s) (hbox (hsub hs)) P s s' (hpath s hs s' hs') rfl h
    exact ⟨a, b, c, σ, j, ha, hac, hcv, h4, h5, h8⟩
  obtain ⟨a₀, b₀, c₀, σ₁, j₁, h1, h2, h3, h4, h5, h6⟩ := step (9 / 8) (5 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a₁, b₁, c₁, σ₂, j₂, h1', h2', h3', h4', h5', h6'⟩ := step (7 / 4) (15 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hb : P a₀ ∈ cbox (0 : Space d) 2 := hbox ⟨h1, h2.trans h3⟩
  have hb' : P a₁ ∈ cbox (0 : Space d) 2 := hbox ⟨h1', h2'.trans h3'⟩
  obtain ⟨n₀, hn₀⟩ := exists_index hd m hb
  obtain ⟨n₁, hn₁⟩ := exists_index hd m hb'
  have hsg : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ b : Bool, σ = if b then 1 else -1 := fun σ h => by
    rcases h with rfl | rfl
    · exact ⟨true, by simp⟩
    · exact ⟨false, by simp⟩
  obtain ⟨s₀, hs₀⟩ := hsg σ₁ h6.sgn
  obtain ⟨s₁, hs₁⟩ := hsg σ₂ h6'.sgn
  have he0 : 0 < msh m / (100 * d) := by positivity
  have he : msh m / (100 * d) ≤ 1 / 1000 := (div_le_self hr.le (by linarith)).trans hm
  have hmem : ∀ x ∈ cbox (0 : Space d) 2, rd (msh m / (100 * d)) x ∈ cbox (0 : Space d) (5 / 2) := fun x hx k => by
    have h7 : |x k| ≤ 2 := by simpa using hx k
    have h8 := rd_coord he0 x k
    simp only [PiLp.zero_apply, sub_zero]
    rw [abs_le] at h7 h8 ⊢
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
  have hsep : 1 / 4 ≤ ‖rd (msh m / (100 * d)) (P a₀) - rd (msh m / (100 * d)) (P a₁)‖ := by
    refine le_trans ?_ (abs_coord_le _ j₀)
    rw [PiLp.sub_apply]
    have h7 := rd_coord he0 (P a₀) j₀
    have h8 := rd_coord he0 (P a₁) j₀
    rw [abs_le] at h7 h8
    rcases hσ₀ with rfl | rfl
    · exact le_abs.2 (Or.inr (by linarith [h7.1, h7.2, h8.1, h8.2]))
    · exact le_abs.2 (Or.inl (by linarith [h7.1, h7.2, h8.1, h8.2]))
  refine ⟨⟨![n₀, n₁], ![j₁, j₂], ![s₀, s₁]⟩, ⟨fun i => ?_, ?_, fun i => ?_⟩, P, u, v, ⟨hP.curve, hP.finite⟩, hc, hbox, hL.le, fun i => ?_⟩
  · fin_cases i
    · change WithLp.toLp 2 _ ∈ _; exact hn₀ ▸ hmem _ hb
    · change WithLp.toLp 2 _ ∈ _; exact hn₁ ▸ hmem _ hb'
  · rw [hn₀, hn₁] at hsep; exact hsep
  · change (if _ then (1 : ℝ) else -1) = 1 ∨ (if _ then (1 : ℝ) else -1) = -1
    split_ifs <;> simp
  · fin_cases i
    · refine ⟨a₀, b₀, c₀, h1, h3, ?_⟩
      rw [hn₀, hs₀] at h6; exact h6
    · refine ⟨a₁, b₁, c₁, h1', h3', ?_⟩
      rw [hn₁, hs₁] at h6'; exact h6'

/-! ### The competitor -/

/-- the path, seen from `v` -/
def trG (P : ℝ → Space d) (u v' : ℝ) (v : Space d) : Gr d := ⟨1, fun _ s => P s - v, fun _ => u, fun _ => v'⟩

theorem trG_im (P : ℝ → Space d) (u v' : ℝ) (v : Space d) : (trG P u v' v).im = (fun s => P s - v) '' Icc u v' := by
  ext y
  simp only [Gr.im, mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

theorem affE_sub (v : Space d) (P : ℝ → Space d) : NonposCharge.Proofs.affE 1 v ∘ (fun s => P s - v) = P := funext fun s => by
  simp [NonposCharge.Proofs.affE_apply]

/-- **the competitor**: `g ≤ λp + 2 log 2` at the state seen from `v` -/
theorem g_le {D : ExtMetric (Space d)} (hd : 0 < d) (hD : Reg D) {Q : Par d} {x : St d} {v : Space d} (hE : Q.E (shSt v x) = affMet 1 1 v D) (hv : ‖v‖ ≤ 1 / 100) (hw : ∀ y ∈ Pl3 d, Q.w y = 1)
    {P : ℝ → Space d} {u v' : ℝ} (hP : IsPath D P u v') (hc : ContinuousOn P (Icc u v')) (hbox : MapsTo P (Icc u v') (cbox 0 2)) (hL : D.len P u v' ≤ 2) (hl : 0 ≤ Q.lam) {p : ℝ} (hp : 0 ≤ p)
    (hpen : ∀ i, pen Q.al Q.m Q.T i (sh v x.2) ((fun s => P s - v) '' Icc u v') ≤ ENNReal.ofReal p) : Q.g (shSt v x) ≤ Q.lam * p + 2 * Real.log 2 := by
  have hd' : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hE' : Reg (Q.E (shSt v x)) := by rw [hE]; exact NonposCharge.Proofs.affMet_isLocallyRegular hD 1 1 v
  have hlen : (Q.E (shSt v x)).len (fun s => P s - v) u v' = D.len P u v' := by
    rw [hE, NonposCharge.Proofs.affMet_len, affE_sub, Positive.val_one, ENNReal.ofReal_one, one_mul]
  have hP' : IsPath (Q.E (shSt v x)) (fun s => P s - v) u v' :=
    ⟨by rw [hE]; exact NonposCharge.Proofs.affMet_isCurve (by rw [affE_sub]; exact hP.curve), by rw [hlen]; exact hP.finite⟩
  have hpl : ∀ s ∈ Icc u v', P s - v ∈ Pl3 d := fun s hs => by
    rw [Pl3, mem_closedBall_zero_iff]
    have h1 : ‖P s‖ ≤ 2 * √d := by
      rw [EuclideanSpace.norm_eq]
      have h2 : ∑ i, ‖P s i‖ ^ 2 ≤ 2 ^ 2 * d := by
        refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (show ‖P s i‖ ≤ 2 by simpa using hbox hs i) 2).trans_eq ?_
        simp [mul_comm]
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith [norm_sub_le (P s) v]
  have hG : IsGr (Q.E (shSt v x)) (V3 d) (trG P u v' v) := by
    refine ⟨fun _ => hP', fun _ => hc.sub continuousOn_const, ?_, ?_⟩
    · rw [trG_im]
      rintro _ ⟨s, hs, rfl⟩
      have := hpl s hs
      rw [Pl3, mem_closedBall_zero_iff] at this
      rw [V3, mem_ball_zero_iff]; linarith
    · rw [trG_im]
      exact (isConnected_Icc hP.curve.1).image _ (hc.sub continuousOn_const)
  have hmass : (trG P u v' v).mass (Q.E (shSt v x)) Q.w univ ≤ 2 := by
    rw [Gr.mass, Measure.coe_finsetSum, Finset.sum_apply]
    change ∑ i : Fin 1, pathMeas (Q.E (shSt v x)) Q.w (fun s => P s - v) u v' univ ≤ 2
    rw [Fin.sum_univ_one, C3.pathMeas_univ hE' hP']
    refine (A6.wlen_le hP' (c := 1) fun s hs => (hw _ (hpl s hs)).le).trans ?_
    rw [ENNReal.ofReal_one, one_mul, hlen]; exact hL
  have hF : Q.F (shSt v x) ≤ ENNReal.ofReal (4 * Real.exp (Q.lam * p)) := by
    refine (iInf₂_le _ hG).trans ?_
    have h1 : ∀ i : Fin 2, ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T i (shSt v x).2 (trG P u v' v).im).toReal)) ≤ ENNReal.ofReal (Real.exp (Q.lam * p)) := fun i => by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hp ?_) hl))
      rw [trG_im]; exact hpen i
    have h2 : (1 : ℝ) ≤ Real.exp (Q.lam * p) := Real.one_le_exp (mul_nonneg hl hp)
    rw [Par.obj, Fin.sum_univ_two]
    refine (add_le_add (hmass.trans (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.exp (Q.lam * p)) from ?_)) (add_le_add (h1 0) (h1 1))).trans_eq ?_
    · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h0 : min (Q.F (shSt v x)) (ENNReal.ofReal (Real.exp Q.cap)) ≠ 0 := (lt_min (two_pos.trans_le (Q.two_le_F hl _)) (ENNReal.ofReal_pos.2 (Real.exp_pos _))).ne'
  have h1 : min (Q.F (shSt v x)) (ENNReal.ofReal (Real.exp Q.cap)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  rw [Par.g, Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 h1)]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ((min_le_left _ _).trans (hF.trans_eq ?_))
  congr 1
  rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log two_pos]; ring

end ChargeContinuity.C2
