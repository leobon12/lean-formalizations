import AlmostSureLFPP.JonMain
import NonposCharge.Proofs.S11FinD

/-!
# Step B3s, deterministic part: near contact and many good small shells give mixed contact

`improve`: `F, G` extended metrics whose finite curves are Euclidean continuous, `NearContact F G C₁ δ₁` on `A_1(0)`, and near every point of `Q_2(0)` a centre `w` with `2N` good levels in `[M,2M)` and `2N` good levels in `[3M,4M)`
(contact for `G` and mixed contact from `F` to `G` with constant `C`, ratios `≤ K`). Then `MixedContact F G 1 0 1 (C₁ + (CK/N)(1+2C₁)) ρ`.
Two cases: the ends `z₁, z₂` of the near join are closer than `2^{-2M}`: the arms themselves cross the large shells; otherwise the near join crosses the small shells around `z₁` and around `z₂`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (intDist_triangle intDist_comm isCurve_sub len_mono intDist_le_len_sub cbox_symm cbox_trans cbox_le)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Stp
variable {d : ℕ}

/-! ### Levels -/

theorem rad_pow (j : ℕ) : (rad j : ℝ) = (2⁻¹ : ℝ) ^ j := by
  change (2 : ℝ) ^ (-(j : ℝ)) = _
  rw [inv_pow, Real.rpow_neg two_pos.le, Real.rpow_natCast]

/-- every second element of a set of levels -/
theorem pick {S : Finset ℕ} {N : ℕ} (h : 2 * N ≤ S.card) : ∃ g : Fin N → ℕ, (∀ i, g i ∈ S) ∧ ∀ i k, i < k → g i + 2 ≤ g k := by
  let f := S.orderEmbOfFin rfl
  refine ⟨fun i => f ⟨2 * i, by omega⟩, fun i => S.orderEmbOfFin_mem rfl _, fun i k hik => ?_⟩
  change f ⟨2 * i, by omega⟩ + 2 ≤ f ⟨2 * k, by omega⟩
  have h0 : i.1 < k.1 := hik
  have h1 : f ⟨2 * i, by omega⟩ < f ⟨2 * i + 1, by omega⟩ := f.strictMono (Fin.mk_lt_mk.2 (by omega))
  have h2 : f ⟨2 * i + 1, by omega⟩ < f ⟨2 * k, by omega⟩ := f.strictMono (Fin.mk_lt_mk.2 (by omega))
  omega

theorem disjoint_levels (w : Space d) {i k : ℕ} (h : i + 2 ≤ k) : Disjoint (buf w (rad i)) (buf w (rad k)) := by
  refine (disjoint_buf w ?_).symm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rad_pow, rad_pow, pow_add, pow_add]
  have h1 : (0 : ℝ) < 2⁻¹ ^ i := by positivity
  have h2 : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h2 h1.le]

/-! ### Arms -/

theorem hasArm_of {G : ExtMetric (Space d)} (hG : EucCont G) {Q : ℝ → Space d} {a b : ℝ} (hQ : G.IsCurve Q a b) (hL : G.len Q a b ≠ ∞) {w : Space d} {ρ : ℝ} (hρ : 0 < ρ)
    (h₁ : ∃ t ∈ Icc a b, Q t ∈ cbox w ρ) (h₂ : ∃ t ∈ Icc a b, Q t ∉ obox w (2 * ρ)) : HasArm G w ρ Q a b := by
  obtain ⟨s, hs, t, ht, hst, hin, hends⟩ := Proofs.exists_arm (hG Q a b hQ hL) w hρ (by linarith : ρ < 2 * ρ) h₁ h₂
  have hc : G.IsCurve Q s t := isCurve_sub hQ hs.1 hst.le ht.2
  have hl : G.len Q s t ≠ ∞ := ne_top_of_le_ne_top hL (len_mono G Q hs.1 ht.2)
  refine ⟨s, t, hs.1, hst.le, ht.2, ?_⟩
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨⟨hc, hl, hin⟩, h1, h2⟩
  · refine Or.inr ⟨⟨Bind.isCurve_reverse hc, by rwa [G.len_reverse Q hst.le], fun u hu => hin _ ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩, ?_, ?_⟩
    · simpa using h2
    · simpa using h1

/-- an arm of `A_1(0)` leaves every cube of radius `≤ 1/2` -/
theorem arm_leaves {F : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : IsArm F 0 1 P a b) (w : Space d) {s : ℝ} (hs : s ≤ 1 / 2) : ∃ t ∈ Icc a b, P t ∉ obox w s := by
  by_contra! h
  have hab := hP.curve.1
  refine hP.right.2 fun i => ?_
  have h1 := abs_lt.1 (h a (left_mem_Icc.2 hab) i)
  have h2 := abs_lt.1 (h b (right_mem_Icc.2 hab) i)
  have h3 := abs_le.1 (hP.left.1 i)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ### Joining around one centre -/

/-- the good levels `S` at the centre `w`: contact for `G`, mixed contact from `F` to `G` -/
def Good (F G : ExtMetric (Space d)) (κ : ℕ → ℝ) (C ρ : ℝ) (w : Space d) (S : Finset ℕ) : Prop :=
  ∀ j ∈ S, Contact G w (rad j) C ∧ MixedContact F G (κ j) w (rad j) C ρ

/-- J1 at the levels of `S`, all at one centre -/
theorem join {F G : ExtMetric (Space d)} (hF : EucCont F) (hG : EucCont G) {κ : ℕ → ℝ} {C K ρ : ℝ} {w : Space d} {S : Finset ℕ} {N : ℕ} {U : Set (Space d)} (hN : 0 < N) (hC : 0 ≤ C) (hS : 2 * N ≤ S.card)
    (hκ : ∀ j ∈ S, κ j ≤ K) (hU : ∀ j ∈ S, buf w (rad j) ⊆ U) (hM : ∀ j ∈ S, MixedContact F G (κ j) w (rad j) C ρ) {P : ℝ → Space d} {a b : ℝ} {A : ℝ → Space d} {a' b' : ℝ}
    (hP : F.IsCurve P a b) (hP' : F.len P a b ≠ ∞) (hA : G.IsCurve A a' b') (hA' : G.len A a' b' ≠ ∞)
    (h1 : ∀ j ∈ S, ∃ t ∈ Icc a b, P t ∈ cbox w (rad j)) (h2 : ∀ j ∈ S, ∃ t ∈ Icc a b, P t ∉ obox w (2 * rad j))
    (h3 : ∀ j ∈ S, ∃ t ∈ Icc a' b', A t ∈ cbox w (rad j)) (h4 : ∀ j ∈ S, ∃ t ∈ Icc a' b', A t ∉ obox w (2 * rad j)) :
    intSetDist G U (tr A a' b') (nb ρ (tr P a b)) ≤ ENNReal.ofReal (C / N) * (G.len A a' b' + ENNReal.ofReal K * F.len P a b) := by
  obtain ⟨g, hg, hg2⟩ := pick hS
  obtain ⟨i, hi⟩ := Jon.main_a F G N (fun _ => w) (fun i => rad (g i)) (fun i => κ (g i)) C K ρ hN hC (fun i => (rad (g i)).2) (fun i => hκ _ (hg i))
    (fun i k hik => by
      rcases lt_or_gt_of_ne hik with h | h
      · exact disjoint_levels w (hg2 i k h)
      · exact (disjoint_levels w (hg2 k i h)).symm)
    (fun i => hM _ (hg i)) P a b A a' b' (fun i => hasArm_of hF hP hP' (rad (g i)).2 (h1 _ (hg i)) (h2 _ (hg i))) fun i => hasArm_of hG hA hA' (rad (g i)).2 (h3 _ (hg i)) (h4 _ (hg i))
  exact (iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => Bind.intDist_anti G (hU _ (hg i)) _ _).trans hi

theorem nb_zero (A : Set (Space d)) : nb 0 A ⊆ A := by
  rintro x ⟨y, hy, hx⟩
  have : x = y := by ext i; have := hx i; rwa [abs_nonpos_iff, sub_eq_zero] at this
  exact this ▸ hy

/-- the same for two `G`-curves and contact -/
theorem join_self {G : ExtMetric (Space d)} (hG : EucCont G) {C : ℝ} {w : Space d} {S : Finset ℕ} {N : ℕ} {U : Set (Space d)} (hN : 0 < N) (hC : 0 ≤ C) (hS : 2 * N ≤ S.card)
    (hU : ∀ j ∈ S, buf w (rad j) ⊆ U) (hM : ∀ j ∈ S, Contact G w (rad j) C) {P : ℝ → Space d} {a b : ℝ} {A : ℝ → Space d} {a' b' : ℝ}
    (hP : G.IsCurve P a b) (hP' : G.len P a b ≠ ∞) (hA : G.IsCurve A a' b') (hA' : G.len A a' b' ≠ ∞)
    (h1 : ∀ j ∈ S, ∃ t ∈ Icc a b, P t ∈ cbox w (rad j)) (h2 : ∀ j ∈ S, ∃ t ∈ Icc a b, P t ∉ obox w (2 * rad j))
    (h3 : ∀ j ∈ S, ∃ t ∈ Icc a' b', A t ∈ cbox w (rad j)) (h4 : ∀ j ∈ S, ∃ t ∈ Icc a' b', A t ∉ obox w (2 * rad j)) :
    intSetDist G U (tr A a' b') (tr P a b) ≤ ENNReal.ofReal (C / N) * (G.len A a' b' + G.len P a b) := by
  have h := join hG hG (κ := fun _ => 1) (K := 1) (ρ := 0) hN hC hS (fun _ _ => le_rfl) hU (fun j hj => (hM j hj).mixed le_rfl) hP hP' hA hA' h1 h2 h3 h4
  rw [ENNReal.ofReal_one, one_mul] at h
  exact (intSetDist_mono_right _ _ _ (nb_zero _)).trans h

/-- Points of two sets which realize their distance up to `e`. -/
theorem exists_near {G : ExtMetric (Space d)} {U A B : Set (Space d)} {c : ℝ≥0∞} (h : intSetDist G U A B < c) : ∃ x ∈ A, ∃ y ∈ B, intDist G U x y < c := by
  simpa only [intSetDist, iInf_lt_iff, exists_prop] using h

theorem tri {x y z : Space d} {r s t : ℝ} (h : x ∈ cbox y r) (h' : y ∈ cbox z s) (hr : r + s ≤ t) : x ∈ cbox z t := cbox_le (cbox_trans h h') hr

/-- the buffers of small shells near a point of `A_1(0)` are in the buffer of `A_1(0)` -/
theorem buf_sub {x w : Space d} {r e : ℝ} (hx : x ∈ shl 0 1) (hw : x ∈ cbox w e) (h : 9 / 4 * r + e ≤ 1 / 4) : buf w r ⊆ buf 0 1 := fun y hy => by
  have h1 : y ∈ obox x (1 / 4) := fun i => by
    have h2 := abs_lt.1 (hy.1 i); have h3 := abs_le.1 (hw i)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨fun i => ?_, fun h' => hx.2 fun i => ?_⟩
  · have h2 := abs_lt.1 (h1 i); have h3 := abs_le.1 (hx.1 i)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have h2 := abs_lt.1 (h1 i); have h3 := abs_le.1 (h' i)
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ### The improvement -/

/-- the two groups of good levels near `x` -/
def Levels (F G : ExtMetric (Space d)) (κ : ℕ → ℝ) (C ρ : ℝ) (M N : ℕ) (x : Space d) : Prop :=
  ∃ w : Space d, x ∈ cbox w ((2⁻¹ : ℝ) ^ (4 * M) / 200) ∧ ∃ S L : Finset ℕ, 2 * N ≤ S.card ∧ 2 * N ≤ L.card ∧ (∀ j ∈ S, M ≤ j ∧ j < 2 * M) ∧ (∀ j ∈ L, 3 * M ≤ j ∧ j < 4 * M) ∧
    Good F G κ C ρ w S ∧ Good F G κ C ρ w L

theorem rad_bounds {j m n : ℕ} (h : m ≤ j) (h' : j < n) : 2 * (2⁻¹ : ℝ) ^ n ≤ rad j ∧ (rad j : ℝ) ≤ 2⁻¹ ^ m := by
  rw [rad_pow]
  refine ⟨?_, pow_le_pow_of_le_one (by norm_num) (by norm_num) h⟩
  have h1 : (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ (j + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h'
  rw [pow_succ] at h1
  linarith

theorem improve {F G : ExtMetric (Space d)} (hF : EucCont F) (hG : EucCont G) {κ : ℕ → ℝ} {C K ρ C₁ δ₁ : ℝ} {M N : ℕ} (hN : 0 < N) (hC : 0 ≤ C) (hK : 1 ≤ K) (hC₁ : 0 ≤ C₁) (hM : 4 ≤ M)
    (hδ : δ₁ ≤ (2⁻¹ : ℝ) ^ (4 * M) / 2) (hnear : NearContact F G C₁ δ₁) (hκ : ∀ j < 4 * M, κ j ≤ K) (hlev : ∀ x ∈ shl (0 : Space d) 1, Levels F G κ C ρ M N x) :
    MixedContact F G 1 0 1 (C₁ + C * K / N * (1 + 2 * C₁)) ρ := by
  intro P a b A a' b' hP hA
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ F.len P a b = ENNReal.ofReal p := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hP.finite).symm⟩
  obtain ⟨l, hl0, hl⟩ : ∃ l : ℝ, 0 ≤ l ∧ G.len A a' b' = ENNReal.ofReal l := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hA.finite).symm⟩
  have hD := hnear P a b A a' b' hP hA
  have hCN : 0 ≤ C / N := by positivity
  have hCK : C / N ≤ C * K / N := by gcongr; nlinarith
  rw [hp, hl, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add hl0 hp0, ← ENNReal.ofReal_mul (by positivity)]
  rw [hp, hl, ← ENNReal.ofReal_add hl0 hp0, ← ENNReal.ofReal_mul hC₁] at hD
  -- radii
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2⁻¹ ^ M := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 16 := by
    rw [ht]; exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hM).trans (by norm_num)
  have e2 : (2⁻¹ : ℝ) ^ (2 * M) = t ^ 2 := by rw [ht, ← pow_mul, mul_comm]
  have e3 : (2⁻¹ : ℝ) ^ (3 * M) = t ^ 3 := by rw [ht, ← pow_mul, mul_comm]
  have e4 : (2⁻¹ : ℝ) ^ (4 * M) = t ^ 4 := by rw [ht, ← pow_mul, mul_comm]
  have q2 : t ^ 2 ≤ t / 16 := by nlinarith
  have q3 : t ^ 3 ≤ t ^ 2 / 16 := by nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)]
  have q4 : t ^ 4 ≤ t ^ 3 / 16 := by nlinarith [mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0.le 3)]
  have q4' : 0 < t ^ 4 := by positivity
  simp only [Levels, e4] at hlev
  rw [e4] at hδ
  have hrS : ∀ j, M ≤ j ∧ j < 2 * M → 2 * t ^ 2 ≤ rad j ∧ (rad j : ℝ) ≤ t := fun j hj => by have := rad_bounds hj.1 hj.2; rwa [e2, ← ht] at this
  have hrL : ∀ j, 3 * M ≤ j ∧ j < 4 * M → 2 * t ^ 4 ≤ rad j ∧ (rad j : ℝ) ≤ t ^ 3 := fun j hj => by have := rad_bounds hj.1 hj.2; rwa [e4, e3] at this
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  set η : ℝ := ε / (1 + 2 * (C / N)) with hη
  have hη0 : 0 < η := by positivity
  have hηε : (1 + 2 * (C / N)) * η = ε := by rw [hη]; field_simp
  obtain ⟨x, ⟨z₂, ⟨s₂, hs₂, rfl⟩, hx⟩, y, ⟨z₁, ⟨s₁, hs₁, rfl⟩, hy⟩, hxy⟩ := exists_near (hD.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hη0).ne'))
  rw [← ENNReal.ofReal_add (by positivity) hη0.le] at hxy
  obtain ⟨Q, s, u, hQ, hQs, hQu, hQU, hQl⟩ := Jon.exists_curve hxy
  have hQf : G.len Q s u ≠ ∞ := (hQl.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ G.len Q s u = ENNReal.ofReal k := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hQf).symm⟩
  have hkl : k ≤ C₁ * (l + p) + η := by rw [hk] at hQl; exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hQl).le
  obtain ⟨w₁, hw₁, S₁, L₁, cS₁, cL₁, rS₁, rL₁, gS₁, gL₁⟩ := hlev _ (hP.mapsTo hs₁)
  obtain ⟨w₂, hw₂, S₂, L₂, cS₂, cL₂, rS₂, rL₂, gS₂, gL₂⟩ := hlev _ (hA.mapsTo hs₂)
  have hUb : ∀ {z w : Space d} {r : ℝ}, z ∈ shl 0 1 → z ∈ cbox w (t ^ 4 / 200) → r ≤ t → buf w r ⊆ buf 0 1 := fun hz hw hr => buf_sub hz hw (by linarith)
  by_cases hcase : P s₁ ∈ cbox (A s₂) (t ^ 2)
  · -- the arms cross the large shells around `w₁`
    have h := join hF hG hN hC cS₁ (fun j hj => hκ j (by have := rS₁ j hj; omega)) (fun j hj => hUb (hP.mapsTo hs₁) hw₁ (hrS j (rS₁ j hj)).2) (fun j hj => (gS₁ j hj).2) hP.curve hP.finite hA.curve hA.finite
      (fun j hj => ⟨s₁, hs₁, cbox_le hw₁ (by have := (hrS j (rS₁ j hj)).1; linarith)⟩) (fun j hj => arm_leaves hP _ (by have := (hrS j (rS₁ j hj)).2; linarith))
      (fun j hj => ⟨s₂, hs₂, tri (cbox_symm hcase) hw₁ (by have := (hrS j (rS₁ j hj)).1; linarith)⟩) (fun j hj => arm_leaves hA _ (by have := (hrS j (rS₁ j hj)).2; linarith))
    refine h.trans ?_
    rw [hp, hl, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hl0 (by positivity), ← ENNReal.ofReal_mul hCN]
    refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
    have h1 : C / N * (l + K * p) ≤ C * K / N * (l + p) := by
      have : C / N * (K * p) = C * K / N * p := by ring
      nlinarith [mul_le_mul_of_nonneg_right hCK hl0]
    have h2 : 0 ≤ C₁ * (l + p) := by positivity
    have h3 : 0 ≤ C * K / N * (2 * C₁) * (l + p) := by positivity
    nlinarith
  · -- the near join crosses the small shells around `w₁` and `w₂`
    have hQ1 : ∃ v ∈ Icc s u, Q v = y := ⟨u, right_mem_Icc.2 hQ.1, hQu⟩
    have hQ2 : ∃ v ∈ Icc s u, Q v = x := ⟨s, left_mem_Icc.2 hQ.1, hQs⟩
    have h1 := join hF hG hN hC cL₁ (fun j hj => hκ j (by have := rL₁ j hj; omega)) (fun j hj => hUb (hP.mapsTo hs₁) hw₁ (by have := (hrL j (rL₁ j hj)).2; linarith)) (fun j hj => (gL₁ j hj).2)
      hP.curve hP.finite hQ hQf
      (fun j hj => ⟨s₁, hs₁, cbox_le hw₁ (by have := (hrL j (rL₁ j hj)).1; linarith)⟩) (fun j hj => arm_leaves hP _ (by have := (hrL j (rL₁ j hj)).2; linarith))
      (fun j hj => by
        obtain ⟨v, hv, e⟩ := hQ1
        exact ⟨v, hv, by rw [e]; exact tri hy hw₁ (by have := (hrL j (rL₁ j hj)).1; linarith)⟩)
      (fun j hj => by
        obtain ⟨v, hv, e⟩ := hQ2
        refine ⟨v, hv, fun h' => hcase ?_⟩
        rw [e] at h'
        exact tri (tri hw₁ (cbox_symm fun i => (h' i).le) le_rfl) hx (by have := (hrL j (rL₁ j hj)).2; linarith))
    have h2 := join_self hG hN hC cL₂ (fun j hj => hUb (hA.mapsTo hs₂) hw₂ (by have := (hrL j (rL₂ j hj)).2; linarith)) (fun j hj => (gL₂ j hj).1)
      hQ hQf hA.curve hA.finite
      (fun j hj => by
        obtain ⟨v, hv, e⟩ := hQ2
        exact ⟨v, hv, by rw [e]; exact tri hx hw₂ (by have := (hrL j (rL₂ j hj)).1; linarith)⟩)
      (fun j hj => by
        obtain ⟨v, hv, e⟩ := hQ1
        refine ⟨v, hv, fun h' => hcase ?_⟩
        rw [e] at h'
        exact tri (cbox_symm hy) (tri (fun i => (h' i).le) (cbox_symm hw₂) le_rfl) (by have := (hrL j (rL₂ j hj)).2; linarith))
      (fun j hj => ⟨s₂, hs₂, cbox_le hw₂ (by have := (hrL j (rL₂ j hj)).1; linarith)⟩) (fun j hj => arm_leaves hA _ (by have := (hrL j (rL₂ j hj)).2; linarith))
    rw [hp, hk, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hk0 (by positivity), ← ENNReal.ofReal_mul hCN] at h1
    rw [hl, hk, ← ENNReal.ofReal_add hl0 hk0, ← ENNReal.ofReal_mul hCN] at h2
    have key : intSetDist G (buf 0 1) (tr A a' b') (nb ρ (tr P a b)) ≤ ENNReal.ofReal (C / N * (l + k)) + ENNReal.ofReal k + ENNReal.ofReal (C / N * (k + K * p)) := by
      refine ENNReal.le_of_forall_pos_le_add fun θ hθ _ => ?_
      have hθ2 : (θ : ℝ≥0∞) / 2 ≠ 0 := by simp [hθ.ne']
      obtain ⟨x₂, hx₂, _, ⟨v₂, hv₂, rfl⟩, g₂⟩ := exists_near (h2.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top hθ2))
      obtain ⟨_, ⟨v₁, hv₁, rfl⟩, x₁, hx₁, g₁⟩ := exists_near (h1.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top hθ2))
      calc intSetDist G (buf 0 1) (tr A a' b') (nb ρ (tr P a b)) ≤ intDist G (buf 0 1) x₂ x₁ := (iInf₂_le x₂ hx₂).trans (iInf₂_le x₁ hx₁)
        _ ≤ intDist G (buf 0 1) x₂ (Q v₂) + (intDist G (buf 0 1) (Q v₂) (Q v₁) + intDist G (buf 0 1) (Q v₁) x₁) := (Bind.intDist_triangle _ _ _ (Q v₂) _).trans (add_le_add_right (Bind.intDist_triangle _ _ _ _ _) _)
        _ ≤ (ENNReal.ofReal (C / N * (l + k)) + θ / 2) + (ENNReal.ofReal k + (ENNReal.ofReal (C / N * (k + K * p)) + θ / 2)) :=
            add_le_add g₂.le (add_le_add ((intDist_le_len_sub hQ (mapsTo_iff_image_subset.2 hQU) hv₂ hv₁).trans hk.le) g₁.le)
        _ = (ENNReal.ofReal (C / N * (l + k)) + ENNReal.ofReal k + ENNReal.ofReal (C / N * (k + K * p))) + ((θ : ℝ≥0∞) / 2 + θ / 2) := by ring
        _ = (ENNReal.ofReal (C / N * (l + k)) + ENNReal.ofReal k + ENNReal.ofReal (C / N * (k + K * p))) + θ := by rw [ENNReal.add_halves]
    refine key.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hk0, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) hε'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have g1 : C / N * (K * p) = C * K / N * p := by ring
    have g2 : (1 + 2 * (C / N)) * k ≤ (1 + 2 * (C / N)) * (C₁ * (l + p)) + ε := by
      rw [← hηε, ← mul_add]; exact mul_le_mul_of_nonneg_left hkl (by positivity)
    have g3 : C / N * (C₁ * (l + p)) ≤ C * K / N * (C₁ * (l + p)) := mul_le_mul_of_nonneg_right hCK (by positivity)
    have g4 := mul_le_mul_of_nonneg_right hCK hl0
    linarith

end AlmostSureLFPP.Stp
