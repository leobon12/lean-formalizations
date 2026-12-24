import AlmostSureLFPP.PdiDet
import AlmostSureLFPP.LocMain
import AlmostSureLFPP.LczReg
import AlmostSureLFPP.StpMain

/-!
# Step D3, `d = 2`, part 5: the upper bound for one realization

`upper`: `T_n → D` in the setting `Lim` of J19. If the good events `Ev` hold at `n`, `n` large, then `T_n(0,e₁;B₂) ≤ D(0,e₁;B₂) + η`.
The chain: the short curve from the exact point (`meso`), the partner of a short piece of an almost optimal `D`-curve (B6), a partner of the whole `D`-curve (J19a), and the same two at the other end; consecutive ones are joined through `N` good shells (J1), `N → ∞`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP (e₁)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pdi

/-- **the good events** at the depth `v` for the cutoff metric `T` -/
structure Ev (T D : ExtMetric (Space 2)) (C C₀ : ℝ) (m₀ J : ℕ) (v : ℝ) : Prop where
  win : ∀ k : ℕ, m₀ ≤ k → 2 * (k : ℝ) ≤ v → ∀ z ∈ ({0, e₁ 2} : Set (Space 2)), Win T C z k
  part : AllPart D T 2 1 C₀ ((2 : ℝ) ^ (-(v / 100)))
  meso : ∀ z ∈ ({0, e₁ 2} : Set (Space 2)), NonposCharge.intDist T (obox z ((2 : ℝ) ^ (-(v / 500)))) z (z + ((2 : ℝ) ^ (-(v / 500))) • ((1 / 2 : ℝ) • e₁ 2)) ≤ ENNReal.ofReal (1 / ((J : ℝ) + 1))

theorem sup_pos {z x : Space 2} (h : x ≠ z) : 0 < Ort.sup z x := by
  refine norm_pos_iff.2 fun h0 => h ?_
  ext i
  have := congrFun h0 i
  simpa [sub_eq_zero] using this

theorem sup_e₁ (t : ℝ) : ‖fun i : Fin 2 => t * e₁ 2 i‖ = |t| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg t)).2 fun i => ?_) ?_
  · simp only [e₁]; split_ifs <;> simp
  · simpa [e₁] using norm_le_pi_norm (fun i : Fin 2 => t * e₁ 2 i) 0

theorem sup_zero_e₁ : Ort.sup (0 : Space 2) (e₁ 2) = 1 := by
  have := sup_e₁ 1
  simpa [Ort.sup] using this

theorem sup_add (z : Space 2) {r : ℝ} (hr : 0 < r) : Ort.sup z (z + r • ((1 / 2 : ℝ) • e₁ 2)) = r / 2 := by
  have h := sup_e₁ (r / 2)
  rw [abs_of_pos (by positivity)] at h
  rw [← h, Ort.sup]; congr 1; funext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]; ring

theorem ends_le {z : Space 2} (hz : z ∈ ({0, e₁ 2} : Set (Space 2))) : Ort.sup 0 z ≤ 1 := by
  rcases hz with rfl | rfl
  · simp [Ort.sup]
  · exact sup_zero_e₁.le

theorem obox_sub {z : Space 2} (hz : z ∈ ({0, e₁ 2} : Set (Space 2))) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : obox z r ⊆ obox 0 2 := fun x hx => by
  have h1 := (Ort.mem_obox_iff hr).1 hx
  have h2 := Ort.sup_triangle x z 0
  rw [Ort.mem_obox_iff two_pos]
  linarith [ends_le hz]

/-- a compact subset of the open cube has a neighbourhood in it -/
theorem exists_nb {K : Set (Space 2)} (hK : IsCompact K) (h : K ⊆ obox 0 2) : ∃ κ : ℝ, 0 < κ ∧ nb κ K ⊆ obox 0 2 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x ⟨y, hy, _⟩ => hy.elim⟩
  have hc : ContinuousOn (fun x : Space 2 => ‖WithLp.ofLp x‖) K := (PiLp.continuous_ofLp 2 _).norm.continuousOn
  have e : ∀ x : Space 2, ‖WithLp.ofLp x‖ = Ort.sup 0 x := fun x => by unfold Ort.sup; congr 1; funext i; simp
  obtain ⟨x₀, hx₀, hm⟩ := hK.exists_isMaxOn hne hc
  have h0 := (Ort.mem_obox_iff two_pos).1 (h hx₀)
  refine ⟨(2 - Ort.sup 0 x₀) / 2, by linarith, fun x ⟨y, hy, hx⟩ => ?_⟩
  have h1 := (Ort.mem_cbox_iff (by linarith)).1 hx
  have h2 : ‖WithLp.ofLp y‖ ≤ ‖WithLp.ofLp x₀‖ := hm hy
  rw [e, e] at h2
  have h3 := Ort.sup_triangle x y 0
  rw [Ort.mem_obox_iff two_pos]
  linarith

theorem rad_eq (j : ℕ) : (rad j : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := rfl

/-- the levels of a window -/
theorem two_rad_le {j m : ℕ} (h : m ≤ 2 * j + 1) : 2 * (rad j : ℝ) ≤ (2 : ℝ) ^ (2 - (m : ℝ) / 2) := by
  have h1 : (m : ℝ) ≤ 2 * j + 1 := by exact_mod_cast h
  rw [rad_eq]
  nth_rewrite 1 [← Real.rpow_one 2]
  rw [← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem upper {ψ : ℝ} {f : ℕ → C(Space 2, ℝ)} {D : LSCMetric (Space 2)} {φ : ℕ → C(Space 2, ℝ)} (h : Lim ψ 1 f D φ) (hX : NonposCharge.intDist D.toExtMetric (obox 0 2) 0 (e₁ 2) ≠ ∞) {C C₀ : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (m₀ : ℕ)
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, ∀ᶠ n in atTop, Ev (pathMet ψ (φ n)) D.toExtMetric C C₀ m₀ J (v n) → NonposCharge.intDist (pathMet ψ (φ n)) (obox 0 2) 0 (e₁ 2) ≤ NonposCharge.intDist D.toExtMetric (obox 0 2) 0 (e₁ 2) + ENNReal.ofReal η := by
  have h01 : (0 : Space 2) ≠ e₁ 2 := (HigherDimLFPP.e₁_ne_zero (by norm_num)).symm
  set U : Set (Space 2) := obox 0 2 with hU
  set L := (NonposCharge.intDist D.toExtMetric U 0 (e₁ 2)).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hXL : NonposCharge.intDist D.toExtMetric U 0 (e₁ 2) = ENNReal.ofReal L := (ENNReal.ofReal_toReal hX).symm
  set t := η / 10 with ht
  have ht0 : 0 < t := by positivity
  -- the number of shells, the accuracy at the exact points, the length of the end pieces
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C * (L + 8 * t) / t)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNt : 2 * C / N * (L + 8 * t) ≤ t := by
    rw [div_lt_iff₀ ht0] at hN
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0']; linarith
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt ht0
  set l₂ := min 1 (t / (C₀ + 1)) with hl₂
  have hl₂0 : 0 < l₂ := lt_min one_pos (by positivity)
  have hl₂C : C₀ * l₂ ≤ t := by
    have h1 : l₂ * (C₀ + 1) ≤ t := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  obtain ⟨P, a, b, hP, hPa, hPb, hPl, hnice⟩ := exists_nice h.cont h01 (ENNReal.lt_add_right hX (ENNReal.ofReal_pos.2 ht0).ne')
  obtain ⟨⟨τ, hτ, hτl, hτ0⟩, σ, hσ, hσl, hσ1⟩ := hnice l₂ hl₂0
  have hPc : ContinuousOn P (Icc a b) := h.cont P a b hP.curve hP.finite
  obtain ⟨κ, hκ, hκU⟩ := exists_nb (isCompact_Icc.image_of_continuousOn hPc) (image_subset_iff.2 hP.mapsTo)
  have hUC : U ⊆ cbox 0 2 := fun x hx i => (hx i).le
  -- the end pieces
  have hP₀ : FinCurve D.toExtMetric (cbox 0 2) P a τ := ⟨NonposCharge.Proofs.Bind.isCurve_sub hP.curve le_rfl hτ.1 hτ.2, (hτl.trans_lt ENNReal.ofReal_lt_top).ne, fun u hu => hUC (hP.mapsTo ⟨hu.1, hu.2.trans hτ.2⟩)⟩
  have hP₁' : FinCurve D.toExtMetric (cbox 0 2) P σ b := ⟨NonposCharge.Proofs.Bind.isCurve_sub hP.curve hσ.1 hσ.2 le_rfl, (hσl.trans_lt ENNReal.ofReal_lt_top).ne, fun u hu => hUC (hP.mapsTo ⟨hσ.1.trans hu.1, hu.2⟩)⟩
  obtain ⟨hP₁, hP₁l⟩ := finCurve_reverse hP₁'
  set P₁ : ℝ → Space 2 := fun u => P (σ + b - u) with hP₁d
  have hP₁a : P₁ σ = e₁ 2 := by rw [hP₁d]; simp only [add_sub_cancel_left]; exact hPb
  have hP₁b : P₁ b = P σ := by rw [hP₁d]; simp only [add_sub_cancel_right]
  have htr₀ : tr P a τ ⊆ tr P a b := image_mono (Icc_subset_Icc le_rfl hτ.2)
  have htr₁ : tr P₁ σ b ⊆ tr P a b := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨σ + b - u, ⟨by linarith [hσ.1, hu.2], by linarith [hu.1]⟩, rfl⟩
  set ρ := min (1 / 4) (min (Ort.sup 0 (P τ) / 2) (Ort.sup (e₁ 2) (P σ) / 2)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (lt_min (half_pos (sup_pos hτ0)) (half_pos (sup_pos hσ1)))
  have hρ4 : ρ ≤ 1 / 4 := min_le_left _ _
  have hρτ : 2 * ρ ≤ Ort.sup 0 (P τ) := by have := (min_le_right (1 / 4 : ℝ) _).trans (min_le_left (Ort.sup 0 (P τ) / 2) (Ort.sup (e₁ 2) (P σ) / 2)); linarith
  have hρσ : 2 * ρ ≤ Ort.sup (e₁ 2) (P σ) := by have := (min_le_right (1 / 4 : ℝ) _).trans (min_le_right (Ort.sup 0 (P τ) / 2) (Ort.sup (e₁ 2) (P σ) / 2)); linarith
  have hbuf : ∀ z ∈ ({0, e₁ 2} : Set (Space 2)), ∀ j : ℕ, 2 * (rad j : ℝ) ≤ ρ → buf z (rad j) ⊆ U := fun z hz j hj x hx =>
    obox_sub hz one_pos le_rfl fun i => (hx.1 i).trans_le (by linarith [rad_pos j])
  -- the window at a macroscopic scale
  have hpow : Tendsto (fun x : ℝ => (2 : ℝ) ^ (-x)) atTop (𝓝 0) := (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp tendsto_neg_atTop_atBot
  have hk1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ (2 - (k : ℝ) / 2)) atTop (𝓝 0) := by
    refine (hpow.comp (tendsto_atTop_add_const_right _ (-2) (tendsto_natCast_atTop_atTop.atTop_div_const two_pos))).congr fun k => ?_
    simp only [Function.comp]; congr 1; ring
  have hk2 : Tendsto (fun k : ℕ => (rad k : ℝ)) atTop (𝓝 0) := hpow.comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ((hk1.eventually (gt_mem_nhds hρ0)).and ((hk2.eventually (gt_mem_nhds (lt_min hκ hρ0))).and ((eventually_ge_atTop m₀).and (eventually_ge_atTop (8 * N))))).exists
  have hkκ : (rad k : ℝ) ≤ κ := hk2.le.trans (min_le_left _ _)
  have hkρ : (rad k : ℝ) ≤ ρ := hk2.le.trans (min_le_right _ _)
  have hloc := Loc.main_a 2 le_rfl ψ 1 f D φ h P a b (rad k) t (rad_pos k) ht0 ⟨hP.curve, hP.finite, mapsTo_univ _ _⟩
  -- the small scales
  have hv1 : ∀ c : ℝ, 0 < c → Tendsto (fun n => (2 : ℝ) ^ (-(v n / c))) atTop (𝓝 0) := fun c hc => hpow.comp (hv.atTop_div_const hc)
  have hv2 : Tendsto (fun n => (2 : ℝ) ^ (3 - v n / 400)) atTop (𝓝 0) := by
    refine (hpow.comp (tendsto_atTop_add_const_right _ (-3) (hv.atTop_div_const (show (0 : ℝ) < 400 by norm_num)))).congr fun n => ?_
    simp only [Function.comp]; congr 1; ring
  refine ⟨J, ?_⟩
  filter_upwards [hloc, hv.eventually_ge_atTop (2 * k), hv.eventually_ge_atTop 8000, hv.eventually_ge_atTop (200 * ((max m₀ (8 * N) : ℕ) + 1)), (hv1 100 (by norm_num)).eventually (gt_mem_nhds (rad_pos k)), hv2.eventually (gt_mem_nhds hρ0)]
    with n g1 g2 g3 g4 g5 g6 hE
  set T := pathMet ψ (φ n) with hT
  have hTc : EucCont T := Stp.eucCont_pathMet ψ (φ n)
  set δ := (2 : ℝ) ^ (-(v n / 100)) with hδ
  set r := (2 : ℝ) ^ (-(v n / 500)) with hr
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos two_pos _
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  set m := ⌊v n / 200⌋₊ with hm
  have m1 : (m : ℝ) ≤ v n / 200 := Nat.floor_le (by linarith)
  have m2 : v n / 200 < m + 1 := Nat.lt_floor_add_one _
  have m3 : max m₀ (8 * N) ≤ m := by
    have : ((max m₀ (8 * N) : ℕ) : ℝ) < m + 1 := by linarith
    have : max m₀ (8 * N) < m + 1 := by exact_mod_cast this
    omega
  -- one end
  have key : ∀ z ∈ ({0, e₁ 2} : Set (Space 2)), ∀ (Q : ℝ → Space 2) (s s' : ℝ), FinCurve D.toExtMetric (cbox 0 2) Q s s' → Q s = z → 2 * ρ ≤ Ort.sup z (Q s') → D.toExtMetric.len Q s s' ≤ ENNReal.ofReal l₂ → tr Q s s' ⊆ tr P a b →
      ∃ (A B : ℝ → Space 2) (s t' s' t'' : ℝ), FinCurve T U A s t' ∧ FinCurve T U B s' t'' ∧ A s = z ∧ Linked T C N U A s t' B s' t'' ∧ Linked T C N U B s' t'' (fun u => A (s + t' - u)) s t' ∧
        T.len A s t' + T.len B s' t'' ≤ ENNReal.ofReal (2 * t + C₀ * l₂) ∧ B s' ∈ cbox z δ ∧ B t'' ∉ obox z ρ := fun z hz Q s s' hQ hQz hQs hQl hQt => by
    obtain ⟨S, hS1, hS2⟩ := hE.win m ((le_max_left _ _).trans m3) (by linarith) z hz
    have hSc : 2 * N ≤ S.card := by have := (le_max_right m₀ (8 * N)).trans m3; omega
    refine endpart hTc hC₀ hρ0 hδ0.le (g5.le.trans hkρ) hr0 (by positivity) (obox_sub hz hr0 hr1) (lt_of_le_of_lt (hE.meso z hz) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))) (sup_add z hr0).ge hE.part hQ hQz hQs hl₂0.le (min_le_left _ _) hQl
      ((nb_mono (g5.le.trans hkκ) hQt).trans hκU) hSc fun j hj => ?_
    obtain ⟨j1, j2, j3⟩ := hS2 j hj
    have j2' : (j : ℝ) ≤ m := by exact_mod_cast j2
    have h2 := two_rad_le j1
    have h3 : 2 * (rad j : ℝ) ≤ ρ := (h2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))).trans g6.le
    refine ⟨Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith), le_min h3 (h2.trans ?_), hbuf z hz j h3, j3⟩
    have e : r / 2 = (2 : ℝ) ^ (-(v n / 500) - 1) := by rw [Real.rpow_sub_one two_ne_zero]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  obtain ⟨A₀, B₀, a₀, b₀, a₁, b₁, hA₀, hB₀, hA₀s, l0, -, hl0, hB₀1, hB₀2⟩ := key 0 (.inl rfl) P a τ hP₀ hPa hρτ hτl htr₀
  obtain ⟨A₁, B₁, a₄, b₄, a₃, b₃, hA₁, hB₁, hA₁s, -, l3, hl1, hB₁1, hB₁2⟩ := key (e₁ 2) (.inr rfl) P₁ σ b hP₁ hP₁a (by rw [hP₁b]; exact hρσ) (hP₁l.le.trans hσl) htr₁
  -- the middle
  obtain ⟨M, a₂, b₂, hM, hM1, hM2, hM3, hM4⟩ := g1
  rw [hPa] at hM1
  rw [hPb] at hM2
  have hMl : T.len M a₂ b₂ ≤ ENNReal.ofReal (L + 2 * t) := by
    refine hM4.trans ?_
    rw [ENNReal.ofReal_one, one_mul]
    refine (add_le_add_left hPl _).trans (le_of_eq ?_)
    rw [hXL, ← ENNReal.ofReal_add hL0 ht0.le, ← ENNReal.ofReal_add (by positivity) ht0.le]; congr 1; ring
  have hMf : FinCurve T U M a₂ b₂ := ⟨hM, (hMl.trans_lt ENNReal.ofReal_lt_top).ne, fun u hu => hκU (nb_mono hkκ Subset.rfl (hM3 (mem_image_of_mem M hu)))⟩
  have hin : ∀ {z x : Space 2}, x ∈ cbox z δ → x ∈ cbox z (rad k) := fun hx i => (hx i).trans g5.le
  have hlev : ∀ z ∈ ({0, e₁ 2} : Set (Space 2)), ∃ S : Finset ℕ, 2 * N ≤ S.card ∧ ∀ j ∈ S, (rad k : ℝ) ≤ rad j ∧ 2 * (rad j : ℝ) ≤ ρ ∧ buf z (rad j) ⊆ U ∧ Contact T z (rad j) C := fun z hz => by
    obtain ⟨S, hS1, hS2⟩ := hE.win k hk3 g2 z hz
    refine ⟨S, by omega, fun j hj => ?_⟩
    obtain ⟨j1, j2, j3⟩ := hS2 j hj
    have j2' : (j : ℝ) ≤ k := by exact_mod_cast j2
    have h3 : 2 * (rad j : ℝ) ≤ ρ := (two_rad_le j1).trans hk1.le
    exact ⟨Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith), h3, hbuf z hz j h3, j3⟩
  have far₀ : M b₂ ∉ obox 0 ρ := notMem_of_near hρ0 hM2 (rad_pos k).le hkρ (by rw [sup_zero_e₁]; linarith)
  have far₁ : M a₂ ∉ obox (e₁ 2) ρ := notMem_of_near hρ0 hM1 (rad_pos k).le hkρ (by rw [Ort.sup_comm, sup_zero_e₁]; linarith)
  have hl := left_mem_Icc.2 hM.1
  have hr' := right_mem_Icc.2 hM.1
  obtain ⟨S₀, hS₀, hS₀'⟩ := hlev 0 (.inl rfl)
  obtain ⟨S₁, hS₁, hS₁'⟩ := hlev (e₁ 2) (.inr rfl)
  have l1 : Linked T C N U B₀ a₁ b₁ M a₂ b₂ := link hTc hS₀ hS₀' hB₀.curve hB₀.finite hM hMf.finite ⟨a₁, left_mem_Icc.2 hB₀.curve.1, hin hB₀1⟩ ⟨b₁, right_mem_Icc.2 hB₀.curve.1, hB₀2⟩ ⟨a₂, hl, hM1⟩ ⟨b₂, hr', far₀⟩
  have l2 : Linked T C N U M a₂ b₂ B₁ a₃ b₃ := link hTc hS₁ hS₁' hM hMf.finite hB₁.curve hB₁.finite ⟨b₂, hr', hM2⟩ ⟨a₂, hl, far₁⟩ ⟨a₃, left_mem_Icc.2 hB₁.curve.1, hin hB₁1⟩ ⟨b₃, right_mem_Icc.2 hB₁.curve.1, hB₁2⟩
  obtain ⟨hR, hRl⟩ := finCurve_reverse hA₁
  have H := chain hN0 hC ht0 hA₀ hB₀ hMf hB₁ hR l0 l1 l2 l3
  rw [hA₀s, add_sub_cancel_right a₄ b₄, hA₁s, hRl] at H
  refine H.trans ?_
  have hsum : T.len A₀ a₀ b₀ + T.len B₀ a₁ b₁ + T.len M a₂ b₂ + T.len B₁ a₃ b₃ + T.len A₁ a₄ b₄ ≤ ENNReal.ofReal (L + 8 * t) := by
    calc _ = (T.len A₀ a₀ b₀ + T.len B₀ a₁ b₁) + T.len M a₂ b₂ + (T.len A₁ a₄ b₄ + T.len B₁ a₃ b₃) := by rw [add_assoc _ (T.len B₁ a₃ b₃), add_comm (T.len B₁ a₃ b₃)]
      _ ≤ ENNReal.ofReal (3 * t) + ENNReal.ofReal (L + 2 * t) + ENNReal.ofReal (3 * t) := by
        gcongr
        · exact hl0.trans (ENNReal.ofReal_le_ofReal (by linarith))
        · exact hl1.trans (ENNReal.ofReal_le_ofReal (by linarith))
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine (add_le_add_left (mul_le_mul_right hsum _) _).trans ?_
  rw [hXL, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) ht0.le, ← ENNReal.ofReal_add hL0 hη.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have : η = 10 * t := by rw [ht]; ring
  nlinarith

end AlmostSureLFPP.Pdi
