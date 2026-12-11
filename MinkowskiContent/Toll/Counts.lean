import MinkowskiContent.Toll.Surgery

/-!
# Lemma 9.1 (a), (c) and the child-net inequality, for general closed sets (blueprint B §5.1–5.2; packet MB-3)

Source: [MC] §9 (Lemma 9.1, (9.3)); blueprint `blueprint/B.md` §5.1 (proofs of (a), (c)), §5.2 (child nets, (9.5)).

Deterministic statements about `N_ε(K; D^V) = internalCoverNum D V ε K` (closed internal balls, centres in `V`) for an
arbitrary continuous metric `D` (no length hypothesis), closed sets `F₁ ⊆ int F₂`, `F₂ ⊆ V`, and `K ⊆ int F₁`
(for a cube `C`: `K = C`, `F₁ = 2C`, `F₂ = (5/2)C`, `V = 3C`):

* **(a)** `internalCoverNum_le_add_cap`: if `0 < z ≤ D^V(∂F₁, ∂F₂)` then `N_ε(K; D^V) ≤ N_ε(K; D^U) + N_{z/4}(∂F₁; D^V)`;
* **(c)** `internalCoverNum_le_add_net` (`N_{r+2ρ}(K; D^V) ≤ N_r(K; D^U) + N_ρ(∂F₁; D^V)`),
  `internalCoverNum_le_of_diamIn_le` (`N_{r+L}(K; D^V) ≤ N_r(K; D^U)` when `diam(∂F₁; D^V) ≤ L`) and the combination
  `internalCoverNum_mul_le`: `N_{(1+η)r}(K; D^V) ≤ N_r(K; D^U) + 2 (N_{ηr/4}(∂F₁; D^V) − 1)`;
* **child nets** `sum_internalCoverNum_le_childNet`: for closed pieces `K_i ⊆ K` with pairwise disjoint interiors and
  frontiers in `S`: `Σ_i N_{r+2ρ}(K_i; D^U) ≤ N_r(K; D^U) + #pieces · N_ρ(S; D^U)`;
* **one large piece** `internalCoverNum_le_of_one_large`: if all pieces but `K_{i₀}` have small internal diameters and
  `S` (meeting every piece) is small, then `N_{ρ+δ₁+δ₂}(K; D^U) ≤ N_ρ(K_{i₀}; D^U)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (ContMetric diamIn setDistIn)
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (internalCoverNum)
open MinkowskiContent.Coarse (coverCount_le_encard exists_cover_of_coverCount_le internalCoverNum_eq_coverCount)

variable {d : ℕ}

/-! ## Optimal covers -/

/-- A cover realizing a finite internal covering number. -/
theorem exists_cover_le (D : ContMetric d) (U : Set (Rd d)) (ε : ℝ) (C : Set (Rd d))
    (h : internalCoverNum D U ε C ≠ ⊤) :
    ∃ S ⊆ U, (∀ x ∈ C, ∃ c ∈ S, D.internal U x c ≤ ENNReal.ofReal ε) ∧ S.encard ≤ internalCoverNum D U ε C := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
  rw [← hk]
  exact exists_cover_of_coverCount_le (by rw [← internalCoverNum_eq_coverCount, ← hk])

/-- Any cover bounds the covering number. -/
theorem internalCoverNum_le_encard {D : ContMetric d} {U C S : Set (Rd d)} {ε : ℝ} (hSU : S ⊆ U)
    (hS : ∀ x ∈ C, ∃ c ∈ S, D.internal U x c ≤ ENNReal.ofReal ε) : internalCoverNum D U ε C ≤ S.encard :=
  coverCount_le_encard hSU hS

/-- **Domain comparison**: for `V ⊆ U`, `N_ε(C; D^U) ≤ N_ε(C; D^V)` (`D^U ≤ D^V`, centres in `V ⊆ U`). -/
theorem internalCoverNum_le_of_subset (D : ContMetric d) {U V : Set (Rd d)} (hVU : V ⊆ U) (ε : ℝ)
    (C : Set (Rd d)) : internalCoverNum D U ε C ≤ internalCoverNum D V ε C :=
  le_iInf₂ fun S hSV => le_iInf fun hS => internalCoverNum_le_encard (hSV.trans hVU) fun x hx => by
    obtain ⟨c, hc, hxc⟩ := hS x hx
    exact ⟨c, hc, (D.internal_anti hVU x c).trans hxc⟩

/-! ## Lemma 9.1 (a) -/

/-- **Lemma 9.1 (a), general form.** For closed `F₁ ⊆ int F₂`, `F₂ ⊆ V`, `K ⊆ int F₁` and `0 < z ≤ D^V(∂F₁, ∂F₂)`:
`N_ε(K; D^V) ≤ N_ε(K; D^U) + N_{z/4}(∂F₁; D^V)` (no hypothesis relating `U` and `V`). -/
theorem internalCoverNum_le_add_cap (D : ContMetric d) {U V F₁ F₂ K : Set (Rd d)} (hF₁ : IsClosed F₁)
    (hF₂ : IsClosed F₂) (hK : K ⊆ interior F₁) (h12 : F₁ ⊆ interior F₂) (h2V : F₂ ⊆ V) {z : ℝ} (hz : 0 < z)
    (hZ : ENNReal.ofReal z ≤ setDistIn D V (frontier F₁) (frontier F₂)) (ε : ℝ) :
    internalCoverNum D V ε K ≤ internalCoverNum D U ε K + internalCoverNum D V (z / 4) (frontier F₁) := by
  by_cases h1 : internalCoverNum D U ε K = ⊤
  · rw [h1, top_add]; exact le_top
  by_cases h2 : internalCoverNum D V (z / 4) (frontier F₁) = ⊤
  · rw [h2, add_top]; exact le_top
  obtain ⟨S, hSU, hS, hSn⟩ := exists_cover_le D U ε K h1
  obtain ⟨T, hTV, hT, hTn⟩ := exists_cover_le D V (z / 4) (frontier F₁) h2
  refine (internalCoverNum_le_encard (S := (S ∩ V) ∪ T) (union_subset inter_subset_right hTV)
    fun x hx => ?_).trans
    ((encard_union_le _ _).trans (add_le_add ((encard_le_encard inter_subset_left).trans hSn) hTn))
  obtain ⟨c, hcS, hxc⟩ := hS x hx
  by_cases hgood : c ∈ V ∧ D.internal V x c ≤ ENNReal.ofReal ε
  · exact ⟨c, Or.inl ⟨hcS, hgood.1⟩, hgood.2⟩
  have hz2 : (0 : ℝ) < z / 2 := by positivity
  have hεlt : ENNReal.ofReal ε < ENNReal.ofReal ε + ENNReal.ofReal (z / 2) :=
    ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hz2).ne'
  have hUcx : D.internal U c x ≤ ENNReal.ofReal ε := by rw [D.internal_comm]; exact hxc
  have key : ∃ y ∈ frontier F₁, setDistIn D V (frontier F₁) (frontier F₂) + D.internal V y x <
      ENNReal.ofReal ε + ENNReal.ofReal (z / 2) := by
    by_cases hcV : c ∈ V
    · have hVlt : ENNReal.ofReal ε < D.internal V c x := by
        rw [D.internal_comm]; exact not_le.1 fun h => hgood ⟨hcV, h⟩
      obtain ⟨y, hy, hyx⟩ := exists_frontier_of_exit D (U := U) hF₁ hF₂ h12 h2V (hK hx)
        (e := min (ENNReal.ofReal ε + ENNReal.ofReal (z / 2)) (D.internal V c x))
        (lt_min (hUcx.trans_lt hεlt) (hUcx.trans_lt hVlt)) fun _ => min_le_right _ _
      exact ⟨y, hy, hyx.trans_le (min_le_left _ _)⟩
    · exact exists_frontier_of_exit D hF₁ hF₂ h12 h2V (hK hx) (hUcx.trans_lt hεlt) fun h => absurd h hcV
  obtain ⟨y, hy, hyx⟩ := key
  obtain ⟨σ, hσT, hyσ⟩ := hT y hy
  refine ⟨σ, Or.inr hσT, ?_⟩
  have hlt : ENNReal.ofReal (z / 2) + (ENNReal.ofReal (z / 2) + D.internal V y x) <
      ENNReal.ofReal (z / 2) + ENNReal.ofReal ε := by
    have hzz : ENNReal.ofReal z = ENNReal.ofReal (z / 2) + ENNReal.ofReal (z / 2) := by
      rw [← ENNReal.ofReal_add hz2.le hz2.le]; ring_nf
    calc ENNReal.ofReal (z / 2) + (ENNReal.ofReal (z / 2) + D.internal V y x)
        = ENNReal.ofReal z + D.internal V y x := by rw [hzz, add_assoc]
      _ ≤ setDistIn D V (frontier F₁) (frontier F₂) + D.internal V y x := add_le_add hZ le_rfl
      _ < ENNReal.ofReal ε + ENNReal.ofReal (z / 2) := hyx
      _ = ENNReal.ofReal (z / 2) + ENNReal.ofReal ε := add_comm _ _
  have hlt' := (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).1 hlt
  calc D.internal V x σ ≤ D.internal V x y + D.internal V y σ := D.internal_triangle V x y σ
    _ ≤ D.internal V y x + ENNReal.ofReal (z / 2) := by
        rw [D.internal_comm V x y]
        exact add_le_add le_rfl (hyσ.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    _ ≤ ENNReal.ofReal ε := by rw [add_comm]; exact hlt'.le

/-! ## Lemma 9.1 (c) -/

/-- **Lemma 9.1 (c), general inequality.** For closed `F₁ ⊆ V`, `K ⊆ int F₁`, `0 ≤ r`, `0 < ρ`:
`N_{r+2ρ}(K; D^V) ≤ N_r(K; D^U) + N_ρ(∂F₁; D^V)`. -/
theorem internalCoverNum_le_add_net (D : ContMetric d) {U V F₁ K : Set (Rd d)} (hF₁ : IsClosed F₁)
    (hK : K ⊆ interior F₁) (h1V : F₁ ⊆ V) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) :
    internalCoverNum D V (r + 2 * ρ) K ≤ internalCoverNum D U r K + internalCoverNum D V ρ (frontier F₁) := by
  by_cases h1 : internalCoverNum D U r K = ⊤
  · rw [h1, top_add]; exact le_top
  by_cases h2 : internalCoverNum D V ρ (frontier F₁) = ⊤
  · rw [h2, add_top]; exact le_top
  obtain ⟨S, hSU, hS, hSn⟩ := exists_cover_le D U r K h1
  obtain ⟨T, hTV, hT, hTn⟩ := exists_cover_le D V ρ (frontier F₁) h2
  refine (internalCoverNum_le_encard (S := (S ∩ F₁) ∪ T) (union_subset (inter_subset_right.trans h1V) hTV)
    fun x hx => ?_).trans
    ((encard_union_le _ _).trans (add_le_add ((encard_le_encard inter_subset_left).trans hSn) hTn))
  obtain ⟨c, hcS, hxc⟩ := hS x hx
  have hUcx : D.internal U c x < ENNReal.ofReal r + ENNReal.ofReal ρ := by
    rw [D.internal_comm]
    exact hxc.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hρ).ne')
  have hrad : ENNReal.ofReal (r + 2 * ρ) = ENNReal.ofReal r + ENNReal.ofReal ρ + ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_add hr hρ.le, ← ENNReal.ofReal_add (by positivity) hρ.le]; ring_nf
  rcases exists_frontier_or_inside D hF₁ h1V (hK hx) hUcx with ⟨hcF, hcx⟩ | ⟨y, hy, hyx⟩
  · refine ⟨c, Or.inl ⟨hcS, hcF⟩, ?_⟩
    rw [D.internal_comm, hrad]
    exact hcx.le.trans le_self_add
  · obtain ⟨σ, hσT, hyσ⟩ := hT y hy
    refine ⟨σ, Or.inr hσT, ?_⟩
    calc D.internal V x σ ≤ D.internal V x y + D.internal V y σ := D.internal_triangle V x y σ
      _ ≤ (ENNReal.ofReal r + ENNReal.ofReal ρ) + ENNReal.ofReal ρ := by
          rw [D.internal_comm V x y]; exact add_le_add hyx.le hyσ
      _ = ENNReal.ofReal (r + 2 * ρ) := hrad.symm

/-- **Lemma 9.1 (c), small frontier.** If `diam(∂F₁; D^V) ≤ L` (and `∂F₁ ≠ ∅`), then `N_{r+L}(K; D^V) ≤ N_r(K; D^U)`:
centres in `F₁` are kept, the others are replaced by one fixed point of `∂F₁`. -/
theorem internalCoverNum_le_of_diamIn_le (D : ContMetric d) {U V F₁ K : Set (Rd d)} (hF₁ : IsClosed F₁)
    (hK : K ⊆ interior F₁) (h1V : F₁ ⊆ V) (hSne : (frontier F₁).Nonempty) {r L : ℝ} (hr : 0 ≤ r) (hL0 : 0 ≤ L)
    (hL : diamIn D V (frontier F₁) ≤ ENNReal.ofReal L) :
    internalCoverNum D V (r + L) K ≤ internalCoverNum D U r K := by
  classical
  by_cases h1 : internalCoverNum D U r K = ⊤
  · rw [h1]; exact le_top
  obtain ⟨S, -, hS, hSn⟩ := exists_cover_le D U r K h1
  obtain ⟨σ₀, hσ₀⟩ := hSne
  set f : Rd d → Rd d := fun c => if c ∈ F₁ then c else σ₀ with hf
  have hfV : ∀ c, f c ∈ V := fun c => by
    simp only [hf]; split_ifs with h
    · exact h1V h
    · exact h1V (hF₁.frontier_subset hσ₀)
  refine (internalCoverNum_le_encard (S := f '' S) (by rintro _ ⟨c, -, rfl⟩; exact hfV c)
    fun x hx => ?_).trans ((encard_image_le f S).trans hSn)
  obtain ⟨c, hcS, hxc⟩ := hS x hx
  refine ⟨f c, mem_image_of_mem f hcS, ?_⟩
  rw [ENNReal.ofReal_add hr hL0]
  refine ENNReal.le_of_forall_pos_le_add fun o ho _ => ?_
  have hUcx : D.internal U c x < ENNReal.ofReal r + o := by
    rw [D.internal_comm]
    exact hxc.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (by exact_mod_cast ho.ne'))
  by_cases hcF : c ∈ F₁
  · have hfc : f c = c := by simp [hf, hcF]
    rw [hfc, D.internal_comm]
    calc D.internal V c x ≤ (ENNReal.ofReal r + o) + diamIn D V (frontier F₁) :=
          internal_le_add_diamIn D hF₁ h1V hcF (hK hx) hUcx
      _ ≤ (ENNReal.ofReal r + o) + ENNReal.ofReal L := add_le_add le_rfl hL
      _ = ENNReal.ofReal r + ENNReal.ofReal L + o := by ring
  · have hfc : f c = σ₀ := by simp [hf, hcF]
    rw [hfc]
    rcases exists_frontier_or_inside D hF₁ h1V (hK hx) hUcx with ⟨hcF', -⟩ | ⟨y, hy, hyx⟩
    · exact absurd hcF' hcF
    calc D.internal V x σ₀ ≤ D.internal V x y + D.internal V y σ₀ := D.internal_triangle V x y σ₀
      _ ≤ (ENNReal.ofReal r + o) + ENNReal.ofReal L := by
          rw [D.internal_comm V x y]
          exact add_le_add hyx.le ((MinkowskiContent.Scale.internal_le_diamIn D V hy hσ₀).trans hL)
      _ = ENNReal.ofReal r + ENNReal.ofReal L + o := by ring

/-- `2 ≤ n ⇒ n ≤ 2 (n − 1)` in `[0, ∞]`. -/
theorem le_two_mul_sub_one {n : ℝ≥0∞} (hn : 2 ≤ n) : n ≤ 2 * (n - 1) := by
  by_cases htop : n = ⊤
  · rw [htop]; simp
  have h1 : 1 ≤ n - 1 := by
    rw [ENNReal.le_sub_iff_add_le_right (by norm_num) (one_le_two.trans hn)]
    exact (by norm_num : (1 : ℝ≥0∞) + 1 = 2).le.trans hn
  calc n = (n - 1) + 1 := (tsub_add_cancel_of_le (one_le_two.trans hn)).symm
    _ ≤ (n - 1) + (n - 1) := add_le_add le_rfl h1
    _ = 2 * (n - 1) := (two_mul _).symm

/-- **Lemma 9.1 (c).** For closed `F₁ ⊆ V`, `K ⊆ int F₁`, `∂F₁ ≠ ∅`, `r, η > 0`:
`N_{(1+η)r}(K; D^V) ≤ N_r(K; D^U) + 2 (N_{ηr/4}(∂F₁; D^V) − 1)`. -/
theorem internalCoverNum_mul_le (D : ContMetric d) {U V F₁ K : Set (Rd d)} (hF₁ : IsClosed F₁)
    (hK : K ⊆ interior F₁) (h1V : F₁ ⊆ V) (hSne : (frontier F₁).Nonempty) {r η : ℝ} (hr : 0 < r)
    (hη : 0 < η) :
    (internalCoverNum D V ((1 + η) * r) K : ℝ≥0∞) ≤
      internalCoverNum D U r K + 2 * ((internalCoverNum D V (η * r / 4) (frontier F₁) : ℝ≥0∞) - 1) := by
  have hηr : 0 < η * r := mul_pos hη hr
  have hrad : (1 + η) * r = r + η * r := by ring
  by_cases hL : diamIn D V (frontier F₁) ≤ ENNReal.ofReal (η * r)
  · rw [hrad]
    refine (ENat.toENNReal_le.2 (internalCoverNum_le_of_diamIn_le D hF₁ hK h1V hSne hr.le hηr.le hL)).trans
      le_self_add
  · have hgen := internalCoverNum_le_add_net D (U := U) hF₁ hK h1V hr.le (half_pos hηr)
    rw [show r + 2 * (η * r / 2) = (1 + η) * r by ring] at hgen
    have hanti : internalCoverNum D V (η * r / 2) (frontier F₁) ≤ internalCoverNum D V (η * r / 4) (frontier F₁) :=
      MinkowskiContent.Coarse.internalCoverNum_anti_radius D V _ (by linarith)
    have htwo : (2 : ℝ≥0∞) ≤ (internalCoverNum D V (η * r / 4) (frontier F₁) : ℝ≥0∞) := by
      by_contra hlt
      have hle1 : internalCoverNum D V (η * r / 4) (frontier F₁) ≤ 1 := by
        have h' : (internalCoverNum D V (η * r / 4) (frontier F₁) : ℝ≥0∞) < 2 := not_le.1 hlt
        have h2 : internalCoverNum D V (η * r / 4) (frontier F₁) < 2 := by exact_mod_cast h'
        exact Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using h2)
      have hdiam := MinkowskiContent.Coarse.diamIn_le_of_internalCoverNum_le_one hle1
      apply hL
      calc diamIn D V (frontier F₁) ≤ 2 * ENNReal.ofReal (η * r / 4) := hdiam
        _ = ENNReal.ofReal (2 * (η * r / 4)) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (η * r) := ENNReal.ofReal_le_ofReal (by linarith)
    calc (internalCoverNum D V ((1 + η) * r) K : ℝ≥0∞)
        ≤ (internalCoverNum D U r K : ℝ≥0∞) + (internalCoverNum D V (η * r / 2) (frontier F₁) : ℝ≥0∞) := by
          have := ENat.toENNReal_le.2 hgen
          rwa [ENat.toENNReal_add] at this
      _ ≤ (internalCoverNum D U r K : ℝ≥0∞) + (internalCoverNum D V (η * r / 4) (frontier F₁) : ℝ≥0∞) :=
          add_le_add le_rfl (ENat.toENNReal_le.2 hanti)
      _ ≤ _ := add_le_add le_rfl (le_two_mul_sub_one htwo)

/-! ## Child nets and one large piece -/

/-- **Child-net inequality** (blueprint B §5.2). Closed pieces `K_i ⊆ K` (`i ∈ s`) with pairwise disjoint interiors and
`∂K_i ⊆ S`: `Σ_i N_{r+2ρ}(K_i; D^U) ≤ N_r(K; D^U) + #s · N_ρ(S; D^U)` (`0 ≤ r`, `0 < ρ`). Each piece is covered by the
centres of an optimal cover of `K` lying in its interior, and a `ρ`-net of `S`. -/
theorem sum_internalCoverNum_le_childNet (D : ContMetric d) {U K S : Set (Rd d)} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (Kc : ι → Set (Rd d)) (hKc : ∀ i ∈ s, IsClosed (Kc i)) (hsub : ∀ i ∈ s, Kc i ⊆ K)
    (hfr : ∀ i ∈ s, frontier (Kc i) ⊆ S)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (interior (Kc i)) (interior (Kc j))) {r ρ : ℝ} (hr : 0 ≤ r)
    (hρ : 0 < ρ) :
    ∑ i ∈ s, internalCoverNum D U (r + 2 * ρ) (Kc i) ≤
      internalCoverNum D U r K + s.card * internalCoverNum D U ρ S := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty]; exact zero_le
  by_cases h1 : internalCoverNum D U r K = ⊤
  · rw [h1, top_add]; exact le_top
  by_cases h2 : internalCoverNum D U ρ S = ⊤
  · rw [h2, ENat.mul_top (by exact_mod_cast hs.card_pos.ne'), add_top]; exact le_top
  obtain ⟨F, hFU, hF, hFn⟩ := exists_cover_le D U r K h1
  obtain ⟨T, hTU, hT, hTn⟩ := exists_cover_le D U ρ S h2
  have hrad : ENNReal.ofReal (r + 2 * ρ) = ENNReal.ofReal r + ENNReal.ofReal ρ + ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_add hr hρ.le, ← ENNReal.ofReal_add (by positivity) hρ.le]; ring_nf
  have hpiece : ∀ i ∈ s, internalCoverNum D U (r + 2 * ρ) (Kc i) ≤ (F ∩ interior (Kc i)).encard + T.encard := by
    intro i hi
    refine (internalCoverNum_le_encard (S := (F ∩ interior (Kc i)) ∪ T)
      (union_subset (inter_subset_left.trans hFU) hTU) fun x hx => ?_).trans (encard_union_le _ _)
    obtain ⟨c, hcF, hxc⟩ := hF x (hsub i hi hx)
    by_cases hci : c ∈ interior (Kc i)
    · refine ⟨c, Or.inl ⟨hcF, hci⟩, hxc.trans ?_⟩
      rw [hrad, add_assoc]; exact le_self_add
    have hUcx : D.internal U c x < ENNReal.ofReal r + ENNReal.ofReal ρ := by
      rw [D.internal_comm]
      exact hxc.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hρ).ne')
    obtain ⟨P, hPc, hP0, hP1, hPU, hlen⟩ := exists_curve_of_internal_lt D hUcx
    obtain ⟨t, ht, hPt⟩ := exists_hit_frontier hPc (hKc i hi) (by rw [hP0]; exact hci)
      (t₀ := 1) ⟨zero_le_one, le_rfl⟩ (by rw [hP1]; exact hx)
    obtain ⟨σ, hσT, hyσ⟩ := hT (P t) (hfr i hi hPt)
    refine ⟨σ, Or.inr hσT, ?_⟩
    have hyx : D.internal U (P t) x ≤ D.len P 0 1 := by
      have := internal_le_len_sub D hPc ht.1 ht.2 le_rfl (hPU.mono_left (Icc_subset_Icc ht.1 le_rfl))
      rw [hP1] at this
      exact this.trans (D.len_mono P ht.1 le_rfl)
    calc D.internal U x σ ≤ D.internal U x (P t) + D.internal U (P t) σ := D.internal_triangle U x (P t) σ
      _ ≤ (ENNReal.ofReal r + ENNReal.ofReal ρ) + ENNReal.ofReal ρ := by
          rw [D.internal_comm U x (P t)]; exact add_le_add (hyx.trans hlen.le) hyσ
      _ = ENNReal.ofReal (r + 2 * ρ) := hrad.symm
  calc ∑ i ∈ s, internalCoverNum D U (r + 2 * ρ) (Kc i)
      ≤ ∑ i ∈ s, ((F ∩ interior (Kc i)).encard + T.encard) := Finset.sum_le_sum hpiece
    _ = ∑ i ∈ s, (F ∩ interior (Kc i)).encard + s.card * T.encard := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ F.encard + s.card * T.encard := by
        refine add_le_add (sum_encard_le_of_disjoint s _ (fun i _ => inter_subset_left)
          fun i hi j hj hij => ?_) le_rfl
        exact (hdisj i hi j hj hij).mono inter_subset_right inter_subset_right
    _ ≤ internalCoverNum D U r K + s.card * internalCoverNum D U ρ S := add_le_add hFn (by gcongr)

/-- **One large piece** (blueprint B §5.2, (9.5)). Let `K ⊆ ⋃_{i ∈ s} K_i`, each `K_i` meeting `S`, `V_i ⊆ U`. If every
piece but `K_{i₀}` has `diam(K_i; D^{V_i}) ≤ δ₁` and `diam(S; D^U) ≤ δ₂`, then `N_{ρ+δ₁+δ₂}(K; D^U) ≤ N_ρ(K_{i₀}; D^U)`. -/
theorem internalCoverNum_le_of_one_large (D : ContMetric d) {U K S : Set (Rd d)} {ι : Type*} (s : Finset ι)
    (Kc Vc : ι → Set (Rd d)) (hcov : K ⊆ ⋃ i ∈ s, Kc i) (hVU : ∀ i ∈ s, Vc i ⊆ U)
    (hmeet : ∀ i ∈ s, (Kc i ∩ S).Nonempty) {i₀ : ι} (hi₀ : i₀ ∈ s) {ρ δ₁ δ₂ : ℝ} (hρ : 0 ≤ ρ) (hδ₁ : 0 ≤ δ₁)
    (hδ₂ : 0 ≤ δ₂) (hsmall : ∀ j ∈ s, j ≠ i₀ → diamIn D (Vc j) (Kc j) ≤ ENNReal.ofReal δ₁)
    (hS : diamIn D U S ≤ ENNReal.ofReal δ₂) :
    internalCoverNum D U (ρ + δ₁ + δ₂) K ≤ internalCoverNum D U ρ (Kc i₀) := by
  by_cases h1 : internalCoverNum D U ρ (Kc i₀) = ⊤
  · rw [h1]; exact le_top
  obtain ⟨F, hFU, hF, hFn⟩ := exists_cover_le D U ρ (Kc i₀) h1
  obtain ⟨p, hpK, hpS⟩ := hmeet i₀ hi₀
  obtain ⟨cp, hcpF, hpcp⟩ := hF p hpK
  have hrad : ENNReal.ofReal (ρ + δ₁ + δ₂) = ENNReal.ofReal ρ + ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ := by
    rw [ENNReal.ofReal_add (by positivity) hδ₂, ENNReal.ofReal_add hρ hδ₁]
  refine (internalCoverNum_le_encard hFU fun x hx => ?_).trans hFn
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hcov hx)
  by_cases hji : j = i₀
  · subst hji
    obtain ⟨c, hcF, hxc⟩ := hF x hxj
    refine ⟨c, hcF, hxc.trans ?_⟩
    rw [hrad, add_assoc]; exact le_self_add
  · obtain ⟨y, hyK, hyS⟩ := hmeet j hj
    refine ⟨cp, hcpF, ?_⟩
    have hxy : D.internal U x y ≤ ENNReal.ofReal δ₁ :=
      ((D.internal_anti (hVU j hj) x y).trans (MinkowskiContent.Scale.internal_le_diamIn D _ hxj hyK)).trans
        (hsmall j hj hji)
    have hyp : D.internal U y p ≤ ENNReal.ofReal δ₂ :=
      (MinkowskiContent.Scale.internal_le_diamIn D U hyS hpS).trans hS
    calc D.internal U x cp ≤ D.internal U x y + D.internal U y p + D.internal U p cp :=
          (D.internal_triangle U x p cp).trans (add_le_add (D.internal_triangle U x y p) le_rfl)
      _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ + ENNReal.ofReal ρ := add_le_add (add_le_add hxy hyp) hpcp
      _ = ENNReal.ofReal (ρ + δ₁ + δ₂) := by rw [hrad]; ring

end MinkowskiContent.Toll
