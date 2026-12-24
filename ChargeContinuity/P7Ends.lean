import ChargeContinuity.P7Band

/-!
# `StP7`, part 3: exact end points for one realization

`ends_det`: `x`, `y` have good bands and short exits; `x'`, `y'` are very near to `x`, `y`. Then `(w·E)(x,y;U) ≤ (1 + 4W₀Cs/J) (w·E)(x',y';U) + 4W₀(1+Cs)ζ₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.P7
variable {d : ℕ}

/-! ### The radii `A^{-j}` -/

section Radii
variable {A : ℝ} {J : ℕ}

theorem rad_pos (hA : 20 ≤ A) (j : ℤ) : 0 < A ^ (-j) := zpow_pos (by linarith) _

theorem rad_anti (hA : 20 ≤ A) {i j : ℤ} (h : i ≤ j) : A ^ (-j) ≤ A ^ (-i) := zpow_le_zpow_right₀ (by linarith) (by omega)

theorem rad_lt (hA : 20 ≤ A) {i j : ℤ} (h : i < j) : A ^ (-j) ≤ A ^ (-i) / 20 := by
  have hA0 : 0 < A := by linarith
  refine (rad_anti hA (show i + 1 ≤ j by omega)).trans ?_
  rw [neg_add, zpow_add₀ hA0.ne', zpow_neg_one, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hA) (rad_pos hA i).le

theorem rad_msh (hA : 20 ≤ A) (hJ : 1 ≤ J) : 10 * A ^ (-(J : ℤ)) ≤ msh J := by
  have hA0 : 0 < A := by linarith
  have h1 : A ^ (-(J : ℤ)) = A⁻¹ ^ J := by rw [zpow_neg, zpow_natCast, inv_pow]
  have h2 : A⁻¹ ^ J ≤ (2⁻¹ * 10⁻¹ : ℝ) ^ J := pow_le_pow_left₀ (by positivity) (by rw [← mul_inv]; exact inv_anti₀ (by norm_num) (by linarith)) _
  have h3 : (10⁻¹ : ℝ) ^ J ≤ 10⁻¹ := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [h1, msh]
  have h4 : (0 : ℝ) < 2⁻¹ ^ J := by positivity
  rw [mul_pow] at h2
  nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]

variable {G : Finset ℤ} {z : ℤ → Space d} {x : Space d}

theorem dist_shift (p a b : Space d) : ‖p - a‖ ≤ ‖p - b‖ + ‖a - b‖ := by
  have h := norm_sub_le (p - b) (a - b)
  rwa [sub_sub_sub_cancel_right] at h

theorem bands_disjoint (hA : 20 ≤ A) (hz : ∀ j ∈ G, ‖z j - x‖ ≤ A ^ (-j) / 1000) : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (cband .round (z i) (A ^ (-i)) 6 7) (cband .round (z j) (A ^ (-j)) 6 7) := by
  have key : ∀ i ∈ G, ∀ j ∈ G, i < j → Disjoint (cband .round (z i) (A ^ (-i)) 6 7) (cband .round (z j) (A ^ (-j)) 6 7) := fun i hi j hj hij => by
    refine disjoint_left.2 fun p hp hq => ?_
    have h1 : A ^ (-i) * 6 ≤ ‖p - z i‖ := hp.1
    have h2 : ‖p - z j‖ ≤ A ^ (-j) * 7 := hq.2
    have h3 := dist_shift p (z i) x
    have h4 := dist_shift p x (z j)
    rw [norm_sub_rev x] at h4
    linarith [hz i hi, hz j hj, rad_lt hA hij, rad_pos hA i]
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i hi j hj h
  · exact (key j hj i hi h).symm

theorem inside (hA : 20 ≤ A) (hG : G ⊆ Finset.Icc (J : ℤ) (2 * J)) (hz : ∀ j ∈ G, ‖z j - x‖ ≤ A ^ (-j) / 1000) {p : Space d} (hp : ‖p - x‖ ≤ A ^ (-(2 * J : ℤ))) : ∀ j ∈ G, ‖p - z j‖ ≤ A ^ (-j) * 6 := fun j hj => by
  linarith [dist_shift p (z j) x, hz j hj, rad_anti hA (Finset.mem_Icc.1 (hG hj)).2, rad_pos hA j]

theorem outside (hA : 20 ≤ A) (hJ : 1 ≤ J) (hG : G ⊆ Finset.Icc (J : ℤ) (2 * J)) (hz : ∀ j ∈ G, ‖z j - x‖ ≤ A ^ (-j) / 1000) {p : Space d} (hp : msh J - A ^ (-(2 * J : ℤ)) ≤ ‖p - x‖) : ∀ j ∈ G, A ^ (-j) * 7 ≤ ‖p - z j‖ := fun j hj => by
  have h1 := dist_shift p x (z j)
  rw [norm_sub_rev x] at h1
  linarith [hz j hj, rad_anti hA (Finset.mem_Icc.1 (hG hj)).2, rad_anti hA (Finset.mem_Icc.1 (hG hj)).1, rad_pos hA j, rad_msh hA hJ]

theorem buffer_subset (hA : 20 ≤ A) (hJ : 1 ≤ J) (hG : G ⊆ Finset.Icc (J : ℤ) (2 * J)) (hz : ∀ j ∈ G, ‖z j - x‖ ≤ A ^ (-j) / 1000) : ∀ j ∈ G, oband .round (z j) (A ^ (-j)) (11 / 2) 8 ⊆ Metric.ball x (5 * msh J) := fun j hj p hp => by
  have h1 : ‖p - z j‖ < A ^ (-j) * 8 := hp.2
  have h2 := dist_shift p x (z j)
  rw [norm_sub_rev x] at h2
  rw [mem_ball_iff_norm]
  linarith [hz j hj, rad_anti hA (Finset.mem_Icc.1 (hG hj)).1, rad_pos hA j, rad_msh hA hJ]

end Radii

/-! ### Costs -/

theorem end_num {W₀ ζ₀ Cs : ℝ} {J n : ℕ} (hW : 0 ≤ W₀) (hζ : 0 ≤ ζ₀) (hC : 0 ≤ Cs) (hJ : 1 ≤ J) (hn : (J : ℝ) / 2 < n) (L : ℝ≥0∞) :
    ENNReal.ofReal W₀ * (ENNReal.ofReal (2 * ζ₀) + ENNReal.ofReal Cs * (ENNReal.ofReal (2 * ζ₀) + L / n)) ≤ ENNReal.ofReal (2 * W₀ * (1 + Cs) * ζ₀) + ENNReal.ofReal (2 * W₀ * Cs / J) * L := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 : L / n ≤ ENNReal.ofReal (2 / J) * L := by
    rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_left ?_ L
    rw [show (2 : ℝ) / J = ((J : ℝ) / 2)⁻¹ by rw [inv_div], ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_le_inv, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hn.le
  calc _ ≤ ENNReal.ofReal W₀ * (ENNReal.ofReal (2 * ζ₀) + ENNReal.ofReal Cs * (ENNReal.ofReal (2 * ζ₀) + ENNReal.ofReal (2 / J) * L)) := by gcongr
    _ = _ := by
      rw [show 2 * W₀ * (1 + Cs) * ζ₀ = W₀ * (2 * ζ₀) + W₀ * (Cs * (2 * ζ₀)) by ring, show 2 * W₀ * Cs / J = W₀ * (Cs * (2 / J)) by ring, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hW, ENNReal.ofReal_mul hW, ENNReal.ofReal_mul hW,
        ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC]
      ring

/-! ### Both end points -/

/-- the good bands about `x` between the levels `J` and `2J` -/
def Bands (E : ExtMetric (Space d)) (A Cs : ℝ) (J : ℕ) (x : Space d) : Prop :=
  ∃ (z : ℤ → Space d) (G : Finset ℤ), G ⊆ Finset.Icc (J : ℤ) (2 * J) ∧ (J : ℝ) / 2 < G.card ∧ ∀ j ∈ G, ‖z j - x‖ ≤ A ^ (-j) / 1000 ∧ JoinsAt E (z j) (A ^ (-j)) Cs

variable {E : ExtMetric (Space d)} {U Kc : Set (Space d)} {w : Space d → ℝ} {A Cs W₀ ζ₀ : ℝ} {J : ℕ}

/-- one end point: `P` starts or ends very near to `x` and has its other end far away -/
theorem one_end (hE : Tkt.Reg E) (hw : ContinuousOn w U) (h1w : ∀ x ∈ U, 1 ≤ w x) (hA : 20 ≤ A) (hCs : 0 ≤ Cs) (hW : 0 < W₀) (hJ : 1 ≤ J) (hζ : 0 < ζ₀) {x : Space d} (hball : Metric.ball x (5 * msh J) ⊆ U) (hwb : ∀ p ∈ Metric.ball x (5 * msh J), w p ≤ W₀)
    (hb : Bands E A Cs J x) (hreach : ∃ y₀, msh J ≤ ‖y₀ - x‖ ∧ intDist E (Metric.ball x (5 * msh J)) x y₀ ≤ ENNReal.ofReal ζ₀) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath E P u v) (hPU : MapsTo P (Icc u v) U)
    (h : (‖P u - x‖ ≤ A ^ (-(2 * J : ℤ)) ∧ msh J - A ^ (-(2 * J : ℤ)) ≤ ‖P v - x‖) ∨ (msh J - A ^ (-(2 * J : ℤ)) ≤ ‖P u - x‖ ∧ ‖P v - x‖ ≤ A ^ (-(2 * J : ℤ)))) :
    ∃ q ∈ Icc u v, wdist E w U x (P q) ≤ ENNReal.ofReal (2 * W₀ * (1 + Cs) * ζ₀) + ENNReal.ofReal (2 * W₀ * Cs / J) * wlen E w P u v := by
  obtain ⟨z, G, hG, hcard, hz⟩ := hb
  obtain ⟨y₀, hy, hy'⟩ := hreach
  have hz' : ∀ j ∈ G, ‖z j - x‖ ≤ A ^ (-j) / 1000 := fun j hj => (hz j hj).1
  have hne : G.Nonempty := Finset.card_pos.1 (by
    have h1 : (0 : ℝ) < G.card := lt_of_le_of_lt (by positivity) hcard
    exact_mod_cast h1)
  have hsm := rad_pos hA (2 * J : ℤ)
  have hin := fun (p : Space d) (hp : ‖p - x‖ ≤ A ^ (-(2 * J : ℤ))) => inside hA hG hz' hp
  have hout := fun (p : Space d) (hp : msh J - A ^ (-(2 * J : ℤ)) ≤ ‖p - x‖) => outside hA hJ hG hz' hp
  obtain ⟨q, hq, h1⟩ := attach hE hw h1w hP hPU hne (fun j _ => rad_pos hA j) (bands_disjoint hA hz')
    (h.imp (fun h j hj => ⟨hin _ h.1 j hj, hout _ h.2 j hj⟩) fun h j hj => ⟨hout _ h.1 j hj, hin _ h.2 j hj⟩) hW hball hwb
    (fun j hj => ⟨hin x (by simpa using hsm.le) j hj, hout y₀ (by linarith) j hj⟩) (hy'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (show ζ₀ < 2 * ζ₀ by linarith))) (buffer_subset hA hJ hG hz') fun j hj => (hz j hj).2
  exact ⟨q, hq, h1.trans (end_num hW.le hζ.le hCs hJ hcard _)⟩

theorem ends_det (hE : Tkt.Reg E) (hw : ContinuousOn w U) (h1w : ∀ x ∈ U, 1 ≤ w x) (hA : 20 ≤ A) (hCs : 0 ≤ Cs) (hW : 0 < W₀) (hJ : 1 ≤ J) (hζ : 0 < ζ₀) (hball : ∀ x ∈ Kc, Metric.ball x (5 * msh J) ⊆ U) (hwb : ∀ x ∈ Kc, ∀ p ∈ Metric.ball x (5 * msh J), w p ≤ W₀)
    {x y x' y' : Space d} (hx : x ∈ Kc) (hy : y ∈ Kc) (hclose : ‖x - x'‖ + ‖y - y'‖ ≤ A ^ (-(2 * J : ℤ))) (hbx : Bands E A Cs J x) (hby : Bands E A Cs J y)
    (hrx : ∃ y₀, msh J ≤ ‖y₀ - x‖ ∧ intDist E (Metric.ball x (5 * msh J)) x y₀ ≤ ENNReal.ofReal ζ₀) (hry : ∃ y₀, msh J ≤ ‖y₀ - y‖ ∧ intDist E (Metric.ball y (5 * msh J)) y y₀ ≤ ENNReal.ofReal ζ₀)
    (hjoin : ‖x - y‖ ≤ msh J → intDist E (Metric.ball x (5 * msh J)) x y ≤ ENNReal.ofReal ζ₀) :
    wdist E w U x y ≤ ENNReal.ofReal (1 + 4 * W₀ * Cs / J) * wdist E w U x' y' + ENNReal.ofReal (4 * W₀ * (1 + Cs) * ζ₀) := by
  have hpos : ∀ x ∈ U, 0 < w x := fun x hx => one_pos.trans_le (h1w x hx)
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  rcases le_or_gt ‖x - y‖ (msh J) with hxy | hxy
  · refine ((wdist_le_mul hW (hball x hx) (hwb x hx) x y).trans (mul_le_mul_right (hjoin hxy) _)).trans (le_trans ?_ le_add_self)
    rw [← ENNReal.ofReal_mul hW.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ W₀ * Cs * ζ₀ := by positivity
    have h2 : 0 ≤ W₀ * ζ₀ := by positivity
    nlinarith
  rcases eq_or_ne (wdist E w U x' y') ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add]; exact le_top
  have key : ∀ L > wdist E w U x' y', wdist E w U x y ≤ ENNReal.ofReal (1 + 4 * W₀ * Cs / J) * L + ENNReal.ofReal (4 * W₀ * (1 + Cs) * ζ₀) := fun L hL => by
    obtain ⟨P, u, v, hP, hPU, hu, hv, hlen⟩ := A6.wdist_lt_iff.1 hL
    have hnx := norm_nonneg (x - x')
    have hny := norm_nonneg (y - y')
    have t1 := dist_shift x y y'
    have t1' := dist_shift y x x'
    have t2 := dist_shift x y' y
    rw [norm_sub_rev y' y] at t2
    have t3 := dist_shift y x' x
    rw [norm_sub_rev x' x, norm_sub_rev y x] at t3
    have t4 := dist_shift x y y'
    have t5 := dist_shift y x x'
    rw [norm_sub_rev y x] at t5
    have a1 := one_end hE hw h1w hA hCs hW hJ hζ (hball x hx) (hwb x hx) hbx hrx hP hPU (Or.inl ⟨by rw [hu, norm_sub_rev]; linarith, by rw [hv, norm_sub_rev]; linarith⟩)
    have a2 := one_end hE hw h1w hA hCs hW hJ hζ (hball y hy) (hwb y hy) hby hry hP hPU (Or.inr ⟨by rw [hu, norm_sub_rev]; linarith, by rw [hv, norm_sub_rev]; linarith⟩)
    refine (both_ends hE hw hpos hP hPU a1 a2).trans ?_
    calc _ = ENNReal.ofReal (1 + 4 * W₀ * Cs / J) * wlen E w P u v + ENNReal.ofReal (4 * W₀ * (1 + Cs) * ζ₀) := by
          rw [show 1 + 4 * W₀ * Cs / J = 1 + (2 * W₀ * Cs / J + 2 * W₀ * Cs / J) by ring, show 4 * W₀ * (1 + Cs) * ζ₀ = 2 * W₀ * (1 + Cs) * ζ₀ + 2 * W₀ * (1 + Cs) * ζ₀ by ring, ENNReal.ofReal_add zero_le_one (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
          ring
      _ ≤ _ := by gcongr
  have := nhdsGT_neBot_of_exists_gt ⟨∞, lt_top_iff_ne_top.2 htop⟩
  have hlim : Tendsto (fun L => ENNReal.ofReal (1 + 4 * W₀ * Cs / J) * L + ENNReal.ofReal (4 * W₀ * (1 + Cs) * ζ₀)) (𝓝[>] (wdist E w U x' y')) (𝓝 (ENNReal.ofReal (1 + 4 * W₀ * Cs / J) * wdist E w U x' y' + ENNReal.ofReal (4 * W₀ * (1 + Cs) * ζ₀))) :=
    (((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end ChargeContinuity.P7
