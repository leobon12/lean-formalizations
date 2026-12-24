import AlmostSureLFPP.SkelB3
import NonposCharge.Proofs.S11BindMark

/-!
# Step B4, deterministic part: joining at small multiples of the lengths

An arm of `A_1(0)` crosses `K` thin shells, so near one of its points it has length `≤ len/K` (`thin`). There is a good shell `A_r(z)` close to this point.
A curve `Γ` of bounded length between small cubes about such points of the two arms crosses both good shells, so contact in them joins the arms through `Γ` (`tau_of`). For `Start` the curve `Γ` begins in the solid cube (`start_of`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace AlmostSureLFPP.Mix
open Skel
variable {d : ℕ}

/-! ### The maximum norm -/

/-- `|x - z|` in the maximum norm -/
def sup (z x : Space d) : ℝ := ‖fun i => x i - z i‖

theorem mem_cbox_iff {z x : Space d} {r : ℝ} (hr : 0 ≤ r) : x ∈ cbox z r ↔ sup z x ≤ r := by
  rw [sup, pi_norm_le_iff_of_nonneg hr]; rfl

theorem mem_obox_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ obox z r ↔ sup z x < r := by
  rw [sup, pi_norm_lt_iff hr]; rfl

theorem mem_lsph_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ lsph z r ↔ sup z x = r :=
  ⟨fun h => le_antisymm ((mem_cbox_iff hr.le).1 h.1) (not_lt.1 fun h' => h.2 ((mem_obox_iff hr).2 h')),
    fun h => ⟨(mem_cbox_iff hr.le).2 h.le, fun h' => ((mem_obox_iff hr).1 h').ne h⟩⟩

theorem mem_shl_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ shl z r ↔ r ≤ sup z x ∧ sup z x ≤ 2 * r := by
  rw [shl, Set.mem_sdiff, mem_cbox_iff (by linarith), mem_obox_iff hr, not_lt, and_comm]

theorem mem_buf_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ buf z r ↔ 3 / 4 * r < sup z x ∧ sup z x < 9 / 4 * r := by
  rw [buf, Set.mem_sdiff, mem_cbox_iff (by linarith), mem_obox_iff (by linarith), not_le, and_comm]

theorem mem_bufS_iff {x : Space d} : x ∈ bufS d ↔ 1 / 4 < sup 0 x ∧ sup 0 x < 9 / 4 := by
  rw [bufS, Set.mem_sdiff, mem_cbox_iff (by norm_num), mem_obox_iff (by norm_num), not_le, and_comm]

theorem continuousOn_sup {P : ℝ → Space d} {S : Set ℝ} (hP : ContinuousOn P S) (z : Space d) : ContinuousOn (fun t => sup z (P t)) S :=
  (continuousOn_pi.2 fun i => ((PiLp.continuous_apply 2 _ i).comp_continuousOn hP).sub continuousOn_const).norm

theorem sup_triangle (x y z : Space d) : sup z x ≤ sup y x + sup z y := by
  refine (norm_add_le (fun i => x i - y i) (fun i => y i - z i)).trans' (le_of_eq ?_)
  unfold sup; congr 1; funext i; simp

theorem sup_comm (x y : Space d) : sup x y = sup y x := by
  unfold sup; rw [← norm_neg]; congr 1; funext i; simp

theorem buf_subset_bufS : buf (0 : Space d) 1 ⊆ bufS d := fun x hx => by
  rw [mem_buf_iff one_pos] at hx; rw [mem_bufS_iff]; constructor <;> linarith [hx.1, hx.2]

/-- small shells near a point of `A_1(0)` have their buffer in the buffer of `A_1(0)` -/
theorem buf_subset {x z : Space d} {r : ℝ} (hx : x ∈ shl (0 : Space d) 1) (hr : 0 < r) (hr1 : 18 * r ≤ 1) (hz : sup z x ≤ r / 20) : buf z r ⊆ buf 0 1 := fun y hy => by
  rw [mem_buf_iff hr] at hy
  rw [mem_shl_iff one_pos] at hx
  rw [mem_buf_iff one_pos]
  have h1 := sup_triangle y z x
  have h2 := sup_triangle x y 0
  have h3 := sup_triangle y x 0
  have h4 := sup_comm x y
  have h5 := sup_comm x z
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-! ### Pieces of curves -/

theorem exists_crossing {g : ℝ → ℝ} {u v r₁ r₂ : ℝ} (hg : ContinuousOn g (Icc u v)) (huv : u ≤ v) (hr : r₁ < r₂) (h₁ : g u ≤ r₁) (h₂ : r₂ ≤ g v) :
    ∃ a b, u ≤ a ∧ a < b ∧ b ≤ v ∧ g a = r₁ ∧ g b = r₂ ∧ ∀ t ∈ Icc a b, r₁ ≤ g t ∧ g t ≤ r₂ := by
  -- `b` the first time at level `r₂`, `a` the last time before `b` at level `r₁`
  have hK : IsCompact (Icc u v ∩ g ⁻¹' Ici r₂) := isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨b, ⟨hb, hgb⟩, hbmin⟩ := hK.exists_isLeast ⟨v, ⟨huv, le_rfl⟩, h₂⟩
  have hg' : ContinuousOn g (Icc u b) := hg.mono (Icc_subset_Icc le_rfl hb.2)
  have hK' : IsCompact (Icc u b ∩ g ⁻¹' Iic r₁) := isCompact_Icc.of_isClosed_subset (hg'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a, ⟨ha, hga⟩, hamax⟩ := hK'.exists_isGreatest ⟨u, ⟨le_rfl, hb.1⟩, h₁⟩
  simp only [mem_preimage, mem_Ici, mem_Iic] at hgb hga
  have hab : a < b := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
  have hsub : Icc a b ⊆ Icc u b := Icc_subset_Icc ha.1 le_rfl
  have hivt := intermediate_value_Icc hab.le (hg'.mono hsub)
  have k₁ : ∀ t ∈ Icc a b, g t ≤ r₁ → t = a := fun t ht h => le_antisymm (hamax ⟨hsub ht, h⟩) ht.1
  have k₂ : ∀ t ∈ Icc a b, r₂ ≤ g t → t = b := fun t ht h => le_antisymm ht.2 (hbmin ⟨⟨(hsub ht).1, ht.2.trans hb.2⟩, h⟩)
  have ga : g a = r₁ := by
    obtain ⟨c, hc, hgc⟩ := hivt ⟨hga, by linarith⟩
    rw [← k₁ c hc hgc.le, hgc]
  have gb : g b = r₂ := by
    obtain ⟨c, hc, hgc⟩ := hivt ⟨by linarith, hgb⟩
    rw [← k₂ c hc hgc.ge, hgc]
  refine ⟨a, b, ha.1, hab, hb.2, ga, gb, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra h
    exact h (by rw [k₁ t ht (not_le.1 h).le, ga])
  · by_contra h
    exact h (by rw [k₂ t ht (not_le.1 h).le, gb])

/-- A curve of finite length from `Q_r(z)` to the outside of `Q_{2r}(z)` contains an arm of `A_r(z)`, run in the same direction. -/
theorem exists_arm {F : ExtMetric (Space d)} (hF : EucCont F) {P : ℝ → Space d} {a b r : ℝ} {z : Space d} (hr : 0 < r) (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞)
    (h₁ : sup z (P a) ≤ r) (h₂ : 2 * r ≤ sup z (P b)) : ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ IsArm F z r P s t := by
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := exists_crossing (continuousOn_sup (hF P a b hP hL) z) hP.1 (by linarith : r < 2 * r) h₁ h₂
  exact ⟨s, t, h1, h2.le, h3, ⟨⟨Bind.isCurve_sub hP h1 h2.le h3, ne_top_of_le_ne_top hL (Bind.len_mono F P h1 h3), fun u hu => (mem_shl_iff hr).2 (h6 u hu)⟩,
    (mem_lsph_iff hr).2 h4, (mem_lsph_iff (by linarith)).2 h5⟩⟩

/-- lengths over disjoint time intervals add up to at most the length -/
theorem sum_len_le (F : ExtMetric (Space d)) (P : ℝ → Space d) {ι : Type*} [DecidableEq ι] (s t : ι → ℝ) (a : ℝ) (S : Finset ι) :
    ∀ b, a ≤ b → (∀ i ∈ S, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b) → (∀ i ∈ S, ∀ k ∈ S, i ≠ k → Disjoint (Icc (s i) (t i)) (Icc (s k) (t k))) →
      ∑ i ∈ S, F.len P (s i) (t i) ≤ F.len P a b := by
  induction S using Finset.induction_on_max_value s with
  | empty => intro b _ _ _; simp
  | insert i S hi hmax ih =>
    intro b _ h hd
    obtain ⟨h1, h2, h3⟩ := h i (Finset.mem_insert_self _ _)
    have h4 : ∑ k ∈ S, F.len P (s k) (t k) ≤ F.len P a (s i) := by
      refine ih _ h1 (fun k hk => ?_) fun k hk l hl => hd k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl)
      obtain ⟨g1, g2, -⟩ := h k (Finset.mem_insert_of_mem hk)
      refine ⟨g1, g2, le_of_not_gt fun hlt => ?_⟩
      exact disjoint_left.1 (hd k (Finset.mem_insert_of_mem hk) i (Finset.mem_insert_self _ _) fun e => hi (e ▸ hk)) ⟨hmax k hk, hlt.le⟩ ⟨le_rfl, h2⟩
    rw [Finset.sum_insert hi, add_comm]
    exact (add_le_add_left h4 _).trans ((F.len_add P h1 h2).le.trans (Bind.len_mono F P le_rfl h3))

/-- **Thin shells**: an arm of `A_1(0)` has a point `P s`, with `|P s|` in a given interval `[c, c+1/3] ⊆ [1,2]`, such that every shell `A_r(z)`, `|z - P s| ≤ r/20`, `r ≤ 1/(18K)`, is crossed by a piece of the arm of length `≤ len/K`. -/
theorem thin {F : ExtMetric (Space d)} (hF : EucCont F) {P : ℝ → Space d} {a b : ℝ} (hP : IsArm F 0 1 P a b) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c + 1 / 3 ≤ 2) {K : ℕ} (hK : 0 < K) :
    ∃ s ∈ Icc a b, c ≤ sup 0 (P s) ∧ sup 0 (P s) ≤ c + 1 / 3 ∧ ∀ (z : Space d) (r : ℝ), 0 < r → 18 * K * r ≤ 1 → sup z (P s) ≤ r / 20 →
      ∃ s' t', a ≤ s' ∧ s' ≤ t' ∧ t' ≤ b ∧ IsArm F z r P s' t' ∧ F.len P s' t' ≤ F.len P a b / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hab := hP.curve.1
  have ha : sup 0 (P a) = 1 := (mem_lsph_iff one_pos).1 hP.left
  have hb : sup 0 (P b) = 2 := by simpa using (mem_lsph_iff (by norm_num)).1 hP.right
  have hcont := continuousOn_sup (hF P a b hP.curve hP.finite) 0
  set h : ℝ := 1 / (3 * K) with hh
  have hh0 : 0 < h := by positivity
  have hKh : K * h = 1 / 3 := by rw [hh]; field_simp
  have hi1 : ∀ i : Fin K, ((i : ℕ) : ℝ) * h + h ≤ 1 / 3 := fun i => by
    have : ((i : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast i.2
    nlinarith
  have hi0 : ∀ i : Fin K, 0 ≤ ((i : ℕ) : ℝ) * h := fun i => by positivity
  have key : ∀ i : Fin K, ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ sup 0 (P s) = c + i * h ∧ sup 0 (P t) = c + i * h + h / 2 ∧ ∀ u ∈ Icc s t, c + i * h ≤ sup 0 (P u) ∧ sup 0 (P u) ≤ c + i * h + h / 2 := fun i =>
    exists_crossing hcont hab (by linarith) (by rw [ha]; linarith [hi0 i]) (by rw [hb]; linarith [hi1 i])
  choose s t h1 h2 h3 h4 h5 h6 using key
  have hsum : ∑ i, F.len P (s i) (t i) ≤ ∑ _i : Fin K, F.len P a b / K := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_div_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)]
    refine sum_len_le F P s t a _ b hab (fun i _ => ⟨h1 i, (h2 i).le, h3 i⟩) fun i _ k _ hik => ?_
    have aux : ∀ i k : Fin K, i < k → ∀ u, u ∈ Icc (s i) (t i) → u ∈ Icc (s k) (t k) → False := fun i k hlt u hu hu' => by
      have g1 := (h6 i u hu).2
      have g2 := (h6 k u hu').1
      have g3 : ((i : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
    rcases lt_or_gt_of_ne hik with hlt | hlt
    · exact disjoint_left.2 fun u hu hu' => aux i k hlt u hu hu'
    · exact disjoint_left.2 fun u hu hu' => aux k i hlt u hu' hu
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi⟩ : ∃ i, F.len P (s i) (t i) ≤ F.len P a b / K := by
    by_contra! hcon
    exact absurd hsum (not_le.2 (ENNReal.sum_lt_sum_of_nonempty hne fun i _ => hcon i))
  refine ⟨s i, ⟨h1 i, (h2 i).le.trans (h3 i)⟩, by rw [h4]; linarith [hi0 i], by rw [h4]; linarith [hi1 i], fun z r hr hr1 hz => ?_⟩
  have hfin : F.len P (s i) (t i) ≠ ∞ := ne_top_of_le_ne_top hP.finite (Bind.len_mono F P (h1 i) (h3 i))
  have g1 : 6 * r ≤ h := by rw [hh, le_div_iff₀ (by positivity)]; linarith
  have g2 := sup_triangle (P (t i)) (P (s i)) 0
  have g3 := sup_triangle (P (t i)) z (P (s i))
  have g4 := sup_comm (P (s i)) z
  obtain ⟨s', t', k1, k2, k3, k4⟩ := exists_arm (z := z) hF hr (Bind.isCurve_sub hP.curve (h1 i) (h2 i).le (h3 i)) hfin (by linarith) (by linarith [h4 i, h5 i])
  exact ⟨s', t', (h1 i).trans k1, k2, k3.trans (h3 i), k4, (Bind.len_mono F P k1 k3).trans hi⟩

/-! ### Joining -/

theorem intSetDist_comm (F : ExtMetric (Space d)) (U A B : Set (Space d)) : intSetDist F U A B = intSetDist F U B A := by
  unfold intSetDist
  rw [iInf₂_comm]
  refine iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => Bind.intDist_comm F U y x

theorem intSetDist_anti (G : ExtMetric (Space d)) {U V : Set (Space d)} (h : U ⊆ V) (A B : Set (Space d)) : intSetDist G V A B ≤ intSetDist G U A B :=
  iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => Bind.intDist_anti G h _ _

theorem nb_zero (A : Set (Space d)) : nb 0 A = A := by
  refine Subset.antisymm ?_ (self_subset_nb le_rfl A)
  rintro x ⟨y, hy, h⟩
  have : x = y := by ext i; exact sub_eq_zero.1 (abs_nonpos_iff.1 (h i))
  exact this ▸ hy

/-- Below a bound larger than the distance of two sets there is a curve. -/
theorem exists_curve {G : ExtMetric (Space d)} {V A B : Set (Space d)} {c : ℝ≥0∞} (h : intSetDist G V A B < c) :
    ∃ (Q : ℝ → Space d) (s t : ℝ), G.IsCurve Q s t ∧ Q s ∈ A ∧ Q t ∈ B ∧ tr Q s t ⊆ V ∧ G.len Q s t < c := by
  simp only [intSetDist, iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  have e0 : (G.val ∘ γ.1.extend) 0 = x := congrArg G.val γ.1.extend_zero
  have e1 : (G.val ∘ γ.1.extend) 1 = y := congrArg G.val γ.1.extend_one
  refine ⟨G.val ∘ γ.1.extend, 0, 1, ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩, by rw [e0]; exact hx, by rw [e1]; exact hy, ?_, hγ⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨z, hz, hzt⟩ := γ.2 ⟨t, ht⟩
  change G.val (γ.1.extend t) ∈ V
  rw [γ.1.extend_apply ht, ← hzt]
  exact hz

/-- from `A` to `B` through a curve -/
theorem thru {G : ExtMetric (Space d)} {U A B : Set (Space d)} {Q : ℝ → Space d} {s t : ℝ} (hQ : G.IsCurve Q s t) (hU : tr Q s t ⊆ U) :
    intSetDist G U A B ≤ intSetDist G U A (tr Q s t) + G.len Q s t + intSetDist G U (tr Q s t) B := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have h1 : intSetDist G U A (tr Q s t) ≠ ∞ := fun e => by simp [e] at hfin
  have h2 : intSetDist G U (tr Q s t) B ≠ ∞ := fun e => by simp [e] at hfin
  have hε' : ((ε / 2 : NNReal) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (half_pos hε).ne'
  have h3 := ENNReal.lt_add_right h1 hε'
  have h4 := ENNReal.lt_add_right h2 hε'
  simp only [intSetDist, iInf_lt_iff] at h3 h4
  obtain ⟨x, hx, _, ⟨u, hu, rfl⟩, h3⟩ := h3
  obtain ⟨_, ⟨w, hw, rfl⟩, y, hy, h4⟩ := h4
  calc intSetDist G U A B ≤ intDist G U x y := Bind.intSetDist_le hx hy
    _ ≤ intDist G U x (Q u) + (intDist G U (Q u) (Q w) + intDist G U (Q w) y) := (Bind.intDist_triangle _ _ _ (Q u) _).trans (add_le_add_right (Bind.intDist_triangle _ _ _ _ _) _)
    _ ≤ (intSetDist G U A (tr Q s t) + (ε / 2 : NNReal)) + (G.len Q s t + (intSetDist G U (tr Q s t) B + (ε / 2 : NNReal))) :=
        add_le_add h3.le (add_le_add (Bind.intDist_le_len_sub hQ (mapsTo_iff_image_subset.2 hU) hu hw) h4.le)
    _ = intSetDist G U A (tr Q s t) + G.len Q s t + intSetDist G U (tr Q s t) B + ((ε / 2 : NNReal) + (ε / 2 : NNReal)) := by ring
    _ = _ := by rw [← ENNReal.coe_add, add_halves]

/-- **Hook**: a `G`-curve which enters or leaves `Q_r(z)` is joined to an `F`-curve which has an arm of `A_r(z)` of length `≤ ℓ`. -/
theorem hook {F G : ExtMetric (Space d)} (hG : EucCont G) {z : Space d} {r κ C ρ : ℝ} (hr : 0 < r) (hM : MixedContact F G κ z r C ρ) {P : ℝ → Space d} {a b s t : ℝ} (h1 : a ≤ s) (h3 : t ≤ b)
    (hP : IsArm F z r P s t) {ℓ : ℝ≥0∞} (hℓ : F.len P s t ≤ ℓ) {Q : ℝ → Space d} {c e : ℝ} (hQ : G.IsCurve Q c e) (hQf : G.len Q c e ≠ ∞)
    (h : (sup z (Q c) ≤ r ∧ 2 * r ≤ sup z (Q e)) ∨ (sup z (Q e) ≤ r ∧ 2 * r ≤ sup z (Q c))) :
    intSetDist G (buf z r) (tr Q c e) (nb ρ (tr P a b)) ≤ ENNReal.ofReal C * (G.len Q c e + ENNReal.ofReal κ * ℓ) := by
  have main : ∀ Q' : ℝ → Space d, G.IsCurve Q' c e → G.len Q' c e = G.len Q c e → tr Q' c e ⊆ tr Q c e → sup z (Q' c) ≤ r → 2 * r ≤ sup z (Q' e) →
      intSetDist G (buf z r) (tr Q c e) (nb ρ (tr P a b)) ≤ ENNReal.ofReal C * (G.len Q c e + ENNReal.ofReal κ * ℓ) := fun Q' k1 k2 k3 k4 k5 => by
    obtain ⟨s', t', g1, -, g3, g4⟩ := exists_arm hG hr k1 (k2 ▸ hQf) k4 k5
    calc _ ≤ intSetDist G (buf z r) (tr Q' s' t') (nb ρ (tr P s t)) :=
          (intSetDist_mono_left _ _ _ ((image_mono (Icc_subset_Icc g1 g3)).trans k3)).trans (intSetDist_mono_right _ _ _ (nb_mono le_rfl (image_mono (Icc_subset_Icc h1 h3))))
      _ ≤ _ := hM _ _ _ _ _ _ hP g4
      _ ≤ _ := by gcongr; exact (Bind.len_mono G Q' g1 g3).trans k2.le
  rcases h with h | h
  · exact main Q hQ rfl Subset.rfl h.1 h.2
  · refine main (fun u => Q (c + e - u)) (Bind.isCurve_reverse hQ) (G.len_reverse Q hQ.1) ?_ (by simpa using h.1) (by simpa using h.2)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨c + e - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩

/-- the good shells for the pair (source `F`, target `G`): near every point of `A_1(0)` there is a shell with `r₀ ≤ r ≤ 1/(18K)`, contact for `G` and mixed contact from `F` to `G` -/
def Shells (F G : ExtMetric (Space d)) (K : ℕ) (r₀ κ C ρ : ℝ) : Prop :=
  ∀ x ∈ shl (0 : Space d) 1, ∃ (z : Space d) (r : ℝ), r₀ ≤ r ∧ 18 * K * r ≤ 1 ∧ sup z x ≤ r / 20 ∧ Contact G z r C ∧ MixedContact F G κ z r C ρ

/-- a small number of steps in `ℝ≥0∞`: `C ℓ/K ≤ σ ℓ` if `C ≤ σ K` -/
theorem div_le {C σ : ℝ} {K : ℕ} (hK : 0 < K) (h : C ≤ σ * K) (ℓ : ℝ≥0∞) : ENNReal.ofReal C * (ℓ / K) ≤ ENNReal.ofReal σ * ℓ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ENNReal.ofReal C ≤ ENNReal.ofReal σ * K := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' hK'.le]; exact ENNReal.ofReal_le_ofReal h
  calc _ ≤ ENNReal.ofReal σ * K * (ℓ / K) := by gcongr
    _ = _ := by rw [mul_assoc, ENNReal.mul_div_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)]

theorem small_of {K : ℕ} (hK : 0 < K) {r : ℝ} (hr : 0 < r) (h : 18 * K * r ≤ 1) : 18 * r ≤ 1 := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith

/-- **Joining at small multiples of the lengths.** -/
theorem tau_of {F G : ExtMetric (Space d)} (hF : EucCont F) (hG : EucCont G) {K : ℕ} (hK : 0 < K) {r₀ κ C ρ η H₀ H τ σ : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hη0 : 0 ≤ η) (hη : 4 * η ≤ r₀)
    (hH₀ : 0 ≤ H₀) (hs : Shells F G K r₀ κ C ρ) (hsol : ∀ x ∈ shl (0 : Space d) 1, ∀ y ∈ shl (0 : Space d) 1, intSetDist G (buf 0 1) (cbox x η) (cbox y η) ≤ ENNReal.ofReal H₀)
    (hH : (1 + 2 * C) * (H₀ + 1) ≤ H) (hτ : C ≤ τ * K) (hσ : C * κ ≤ σ * K) : Tau F G H τ σ ρ := by
  intro P a b A a' b' hP hA
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := thin hG hA le_rfl (by norm_num) hK
  obtain ⟨s', hs1', hs2', hs3', hs4'⟩ := thin hF hP (c := 5 / 3) (by norm_num) (by norm_num) hK
  have hx := hA.mapsTo hs1
  have hy := hP.mapsTo hs1'
  obtain ⟨z, r, g1, g2, g3, g4, -⟩ := hs _ hx
  obtain ⟨z', r', g1', g2', g3', -, g5'⟩ := hs _ hy
  have hr : 0 < r := hr₀.trans_le g1
  have hr' : 0 < r' := hr₀.trans_le g1'
  have q1 := small_of hK hr g2
  have q2 := small_of hK hr' g2'
  obtain ⟨α, β, k1, -, k3, k4, k5⟩ := hs4 z r hr g2 g3
  obtain ⟨α', β', k1', -, k3', k4', k5'⟩ := hs4' z' r' hr' g2' g3'
  obtain ⟨Q, c, e, m1, m2, m3, m4, m5⟩ := exists_curve ((hsol _ hx _ hy).trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH₀ |>.2 (lt_add_one H₀)))
  have hQf : G.len Q c e ≠ ∞ := (m5.trans ENNReal.ofReal_lt_top).ne
  rw [mem_cbox_iff hη0] at m2 m3
  -- distances: `|A s| ≤ 4/3`, `|P s'| ≥ 5/3`
  have t1 := sup_triangle (P s') (A s) 0
  have t2 := sup_triangle (Q c) (A s) z
  have t3 := sup_triangle (P s') (Q e) (A s)
  have t4 := sup_triangle (Q e) z (A s)
  have t5 := sup_triangle (Q e) (P s') z'
  have t6 := sup_triangle (P s') z' (A s)
  have t7 := sup_triangle z' (Q c) (A s)
  have t8 := sup_comm (P s') (Q e)
  have t9 := sup_comm z (A s)
  have t10 := sup_comm z' (Q c)
  have l1 := hook hG hr (g4.mixed le_rfl) k1 k3 k4 k5 m1 hQf (Or.inl ⟨by linarith, by linarith⟩)
  have l2 := hook hG hr' g5' k1' k3' k4' k5' m1 hQf (Or.inr ⟨by linarith, by linarith⟩)
  rw [nb_zero, intSetDist_comm, ENNReal.ofReal_one, one_mul] at l1
  have l3 := thru (A := tr A a' b') (B := nb ρ (tr P a b)) m1 m4
  have j1 := (intSetDist_anti G (buf_subset hx hr q1 g3) _ _).trans l1
  have j2 := (intSetDist_anti G (buf_subset hy hr' q2 g3') _ _).trans l2
  refine l3.trans ?_
  have hc : ENNReal.ofReal ((1 + 2 * C) * (H₀ + 1)) = ENNReal.ofReal C * ENNReal.ofReal (H₀ + 1) + ENNReal.ofReal (H₀ + 1) + ENNReal.ofReal C * ENNReal.ofReal (H₀ + 1) := by
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  calc _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (H₀ + 1) + G.len A a' b' / K) + ENNReal.ofReal (H₀ + 1) + ENNReal.ofReal C * (ENNReal.ofReal (H₀ + 1) + ENNReal.ofReal κ * (F.len P a b / K)) := by
        refine add_le_add (add_le_add (j1.trans ?_) m5.le) (j2.trans ?_) <;> gcongr
    _ = ENNReal.ofReal ((1 + 2 * C) * (H₀ + 1)) + ENNReal.ofReal C * (G.len A a' b' / K) + ENNReal.ofReal (C * κ) * (F.len P a b / K) := by
        rw [hc, ENNReal.ofReal_mul hC]; ring
    _ ≤ _ := add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hH) (div_le hK hτ _)) (div_le hK hσ _)

theorem sup_halfPt : sup 0 (halfPt d) ≤ 1 / 2 := by
  refine (mem_cbox_iff (by norm_num)).1 fun i => ?_
  by_cases h : i.1 = 0 <;> simp [halfPt, h]

/-- **Start from the solid cube.** -/
theorem start_of {F G : ExtMetric (Space d)} (hF : EucCont F) (hG : EucCont G) {K : ℕ} (hK : 0 < K) {r₀ κ C ρ η H₀ H : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hη0 : 0 ≤ η) (hη : 4 * η ≤ r₀)
    (hH₀ : 0 ≤ H₀) (hs : Shells F G K r₀ κ C ρ) (hsol : ∀ y ∈ shl (0 : Space d) 1, intSetDist G (bufS d) (cbox (halfPt d) η) (cbox y η) ≤ ENNReal.ofReal H₀)
    (hH : (1 + 2 * C) * (H₀ + 1) ≤ H) (hσ : C * κ ≤ H * K) : Start F G H ρ := by
  intro P a b hP
  obtain ⟨s', hs1', hs2', hs3', hs4'⟩ := thin hF hP (c := 5 / 3) (by norm_num) (by norm_num) hK
  have hy := hP.mapsTo hs1'
  obtain ⟨z', r', g1', g2', g3', -, g5'⟩ := hs _ hy
  have hr' : 0 < r' := hr₀.trans_le g1'
  have q2 := small_of hK hr' g2'
  obtain ⟨α', β', k1', -, k3', k4', k5'⟩ := hs4' z' r' hr' g2' g3'
  obtain ⟨Q, c, e, m1, m2, m3, m4, m5⟩ := exists_curve ((hsol _ hy).trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH₀ |>.2 (lt_add_one H₀)))
  have hQf : G.len Q c e ≠ ∞ := (m5.trans ENNReal.ofReal_lt_top).ne
  have hmem : Q c ∈ cbox (halfPt d) (1 / 8) := fun i => (m2 i).trans (by linarith)
  rw [mem_cbox_iff hη0] at m2 m3
  have t0 := sup_halfPt (d := d)
  have t1 := sup_triangle (P s') (halfPt d) 0
  have t5 := sup_triangle (Q e) (P s') z'
  have t6 := sup_triangle (P s') z' (halfPt d)
  have t7 := sup_triangle z' (Q c) (halfPt d)
  have t10 := sup_comm z' (Q c)
  have l2 := hook hG hr' g5' k1' k3' k4' k5' m1 hQf (Or.inr ⟨by linarith, by linarith⟩)
  have j2 := (intSetDist_anti G ((buf_subset hy hr' q2 g3').trans buf_subset_bufS) _ _).trans l2
  have j1 : intSetDist G (bufS d) (cbox (halfPt d) (1 / 8)) (tr Q c e) = 0 := by
    have hc : c ∈ Icc c e := left_mem_Icc.2 m1.1
    refine le_antisymm ((Bind.intSetDist_le hmem (mem_image_of_mem Q hc)).trans (Bind.intDist_self G (m4 (mem_image_of_mem Q hc))).le) bot_le
  have l3 := thru (A := cbox (halfPt d) (1 / 8)) (B := nb ρ (tr P a b)) m1 m4
  rw [j1, zero_add] at l3
  refine l3.trans ?_
  have hc : ENNReal.ofReal ((1 + C) * (H₀ + 1)) = ENNReal.ofReal (H₀ + 1) + ENNReal.ofReal C * ENNReal.ofReal (H₀ + 1) := by
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  calc _ ≤ ENNReal.ofReal (H₀ + 1) + ENNReal.ofReal C * (ENNReal.ofReal (H₀ + 1) + ENNReal.ofReal κ * (F.len P a b / K)) := by
        refine add_le_add m5.le (j2.trans ?_); gcongr
    _ = ENNReal.ofReal ((1 + C) * (H₀ + 1)) + ENNReal.ofReal (C * κ) * (F.len P a b / K) := by
        rw [hc, ENNReal.ofReal_mul hC]; ring
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal (by nlinarith)) (div_le hK hσ _)

end AlmostSureLFPP.Mix
