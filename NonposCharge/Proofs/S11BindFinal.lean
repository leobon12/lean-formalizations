import NonposCharge.Proofs.S11BindCases
import NonposCharge.Proofs.S11BindConst

/-!
# `prop:binding`, assembly, part 3: the last choices

`final_part`: the choices of `λ`, `j`, `ρ` and the profile, after all other choices of Step 4 (see `S11BindAsm` for the order).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

/-- `q : ℚ` with `0 < q < x`. -/
theorem exists_rat_pos_lt {x : ℝ} (hx : 0 < x) : ∃ q : ℚ, (0 : ℝ) < q ∧ (q : ℝ) < x := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx; exact ⟨q, h1, h2⟩

theorem factor_le {x m : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hm : m ≤ x) : (1 + x) / (1 + 2 * x) + x / 16 ≤ 1 - 13 / 48 * m := by
  have h1 : (1 + x) / (1 + 2 * x) ≤ 1 - x / 3 := by
    rw [div_le_iff₀ (by linarith [hx.1])]; nlinarith [hx.1, hx.2]
  linarith

theorem wall_le {h : ℝ} (hh : 0 < h) (hh8 : h < 1 / 8) {l : ℕ} (hlh : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32) : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ h / 2 := by
  have h1 : (2 : ℝ) ^ (5 - (l : ℝ)) = 32 * ((2 : ℝ) ^ (-(l : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(l : ℝ) / 2)) 2, ← Real.rpow_mul two_pos.le, Real.rpow_sub two_pos, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
    norm_num
  have h2 := pow_le_pow_left₀ (Real.rpow_pos_of_pos two_pos (-(l : ℝ) / 2)).le hlh 2
  rw [h1]; nlinarith

/-- the points `y_{i,l}^k` and the finite set `Θ ⊃ Θ₀` -/
theorem exists_theta {D E : ExtMetric (Space d)} {S : Skel d} (hS : IsSkel D E S) {R : ℕ} {h : ℝ} (ht : IsTube S R h) {Fin : Space d → Prop}
    (hFin : FinPts D E Fin) {Θ₀ : Set (Space d)} (hΘ₀ : Θ₀.Finite) (hΘ₀f : ∀ y ∈ Θ₀, Fin y) :
    ∃ (Θ : Set (Space d)) (y₁ y₂ : ℕ → ℕ → Space d), Θ₀ ⊆ Θ ∧ Θ.Finite ∧ (∀ y ∈ Θ, Fin y) ∧
      (∀ i ∈ Finset.Ioo 0 S.n, ∀ l < R, y₁ i l ∈ Θ ∧ (S.c₁ i).pt ((5 + (l : ℝ)) * h) ∈ (S.c₁ i).all ∧ y₁ i l ∈ obox ((S.c₁ i).pt ((5 + (l : ℝ)) * h)) (h / 2)) ∧
      ∀ i ∈ Finset.Ioo 0 S.n, ∀ l < R, y₂ i l ∈ Θ ∧ (S.c₂ i).pt ((5 + (l : ℝ)) * h) ∈ (S.c₂ i).all ∧ y₂ i l ∈ obox ((S.c₂ i).pt ((5 + (l : ℝ)) * h)) (h / 2) := by
  have hh := ht.pos
  have hh8 := ht.lt
  have hmidc : ∀ c : Conn d, (c.sg = 1 ∨ c.sg = -1) → (R + 12) * h ≤ c.len → ∀ l < R, c.pt ((5 + (l : ℝ)) * h) ∈ c.mid := fun c hs hlen l hl => by
    have h1 : ((l : ℝ) + 1) ≤ R := by exact_mod_cast hl
    have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    exact c.pt_mem_seg hs ⟨by positivity, by nlinarith⟩
  have hypt : ∀ (c : Conn d) (i : ℕ), i ∈ Finset.Ioo 0 S.n → c.mid ⊆ S.cell i → (c.sg = 1 ∨ c.sg = -1) → (R + 12) * h ≤ c.len → ∀ l < R,
      ∃ y ∈ obox (c.pt ((5 + (l : ℝ)) * h)) (h / 2), Fin y := fun c i hi hc hs hlen l hl => by
    refine hFin.dense _ (HigherDimLFPP.DGZ.isOpen_obox _ _) ⟨obox_nonempty _ (by positivity), (HigherDimLFPP.DGZ.convex_obox _ _).isPreconnected⟩
      (fun x hx => shell_sub_int ?_)
    exact IsSkel.shell_near (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hx) (IsSkel.cell_shell hS.cells (Finset.mem_Ioo.1 hi).2.le (hc (hmidc c hs hlen l hl)))
      (by linarith) (by linarith)
  have hy₁ : ∀ i l, ∃ y, i ∈ Finset.Ioo 0 S.n → l < R → y ∈ obox ((S.c₁ i).pt ((5 + (l : ℝ)) * h)) (h / 2) ∧ Fin y := fun i l => by
    by_cases hi : i ∈ Finset.Ioo 0 S.n ∧ l < R
    · have hc := (hS.fill i hi.1).conn₁
      obtain ⟨y, h1, h2⟩ := hypt _ i hi.1 (hc.mid_sub.trans hc.sub) hc.sg (ht.side₁ i hi.1).long l hi.2
      exact ⟨y, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  have hy₂ : ∀ i l, ∃ y, i ∈ Finset.Ioo 0 S.n → l < R → y ∈ obox ((S.c₂ i).pt ((5 + (l : ℝ)) * h)) (h / 2) ∧ Fin y := fun i l => by
    by_cases hi : i ∈ Finset.Ioo 0 S.n ∧ l < R
    · have hc := (hS.fill i hi.1).conn₂
      obtain ⟨y, h1, h2⟩ := hypt _ i hi.1 (hc.mid_sub.trans hc.sub) hc.sg (ht.side₂ i hi.1).long l hi.2
      exact ⟨y, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose y₁ hy₁ using hy₁
  choose y₂ hy₂ using hy₂
  set Θ : Set (Space d) := Θ₀ ∪ ⋃ i ∈ Finset.Ioo 0 S.n, ⋃ l ∈ Finset.range R, {y₁ i l, y₂ i l} with hΘdef
  have hΘfin : Θ.Finite := hΘ₀.union (Finset.finite_toSet _ |>.biUnion fun i _ => (Finset.finite_toSet _).biUnion fun l _ => by simp)
  have hΘ₁ : ∀ i ∈ Finset.Ioo 0 S.n, ∀ l < R, y₁ i l ∈ Θ := fun i hi l hl =>
    Or.inr (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨l, Finset.mem_range.2 hl, Or.inl rfl⟩⟩)
  have hΘ₂ : ∀ i ∈ Finset.Ioo 0 S.n, ∀ l < R, y₂ i l ∈ Θ := fun i hi l hl =>
    Or.inr (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨l, Finset.mem_range.2 hl, Or.inr rfl⟩⟩)
  have hΘf : ∀ y ∈ Θ, Fin y := by
    rintro y (hy | hy)
    · exact hΘ₀f y hy
    · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
      obtain ⟨l, hl, hy⟩ := mem_iUnion₂.1 hy
      rcases hy with rfl | rfl
      exacts [(hy₁ i l hi (Finset.mem_range.1 hl)).2, (hy₂ i l hi (Finset.mem_range.1 hl)).2]
  exact ⟨Θ, y₁, y₂, subset_union_left, hΘfin, hΘf,
    fun i hi l hl => ⟨hΘ₁ i hi l hl, (hS.fill i hi).conn₁.mid_sub (hmidc _ (hS.fill i hi).conn₁.sg (ht.side₁ i hi).long l hl), (hy₁ i l hi hl).1⟩,
    fun i hi l hl => ⟨hΘ₂ i hi l hl, (hS.fill i hi).conn₂.mid_sub (hmidc _ (hS.fill i hi).conn₂.sg (ht.side₂ i hi).long l hl), (hy₂ i l hi hl).1⟩⟩

/-- The last choices, from `λ` on, and the case distinction. -/
theorem final_part (s7 : Step07) (s8 : Step08) (s9 : Step09) (s10 : Step10) (s11 : Step11) (s12 : Step12) (s13 : Step13) (s14 : Step14)
    (s15 : Step15) [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ q : ℝ} (hξ : 0 < ξ) {b₀ : ℕ} {v : ℕ → TestNoise d} (hv : IsProfileList K ξ b₀ v)
    {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (hle : ∀ p, E p ≤ D p) {L : ℕ}
    {AP ε₀ ell0 As b₁ C₅ η₀ : ℝ} (hAP : 1 ≤ AP) (hAs : 1 ≤ As) (hb₁ : 0 < b₁) (hC₅ : 0 < C₅) (hη : 0 < η₀)
    (hηε : 6 * η₀ ≤ 1 / 2 * ε₀)
    (hrest : ∀ (f : Space d → ℝ) (P : ℝ → Space d) (T : ℝ), IsBump f → IsAdmissible ξ f D P T → ∀ τm τp : ℝ, IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τm →
      IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τp → ∃ σm ∈ Icc 0 τm, ∃ σp ∈ Icc τp T, P σm ∈ cbox 0 8 \ obox 0 7 ∧ P σp ∈ cbox 0 8 \ obox 0 7 ∧
        intDist E (cbox 0 8 \ obox 0 6.9) (P σm) (P σp) ≤ ENNReal.ofReal (1 / 4 * (σp - σm) + As) ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm τm ∧ P s ∈ cbox 0 7 \ obox 0 6.5} ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc τp σp ∧ P s ∈ cbox 0 7 \ obox 0 6.5})
    {S : Skel d} (hS : IsSkel D E S) (hN : InLevelClass D AP S.lN S.N) (hNl : IsLengthParam D S.N S.lN) (hell' : ell0 ≤ S.lN) (hstep : S.lN / S.n ≤ η₀)
    {T₀ : ℝ} {P₀ : ℝ → Space d} (hNV : MapsTo S.N (Icc 0 S.lN) (P₀ '' Icc 0 T₀))
    (hφ : ∃ φ : Space d → ℝ, (∀ r ∈ Icc 0 S.lN, φ (S.N r) = r) ∧ ∀ s ∈ Icc 0 T₀, ∀ s' ∈ Icc 0 T₀, |φ (P₀ s) - φ (P₀ s')| ≤ |s - s'|)
    {J₁ : ℕ} (hJ₁1 : 1 ≤ J₁) (hJ₁8 : (2 : ℝ) ^ (4 - (J₁ : ℝ)) ≤ 1 / 8) (hJ₁C : C₅ / J₁ * (4 * As + AP) ≤ η₀) (hcD₁ : ContactD C₅ J₁ D E)
    (hmod : ∀ r ∈ Icc 0 S.lN, ∀ r' ∈ Icc 0 S.lN, S.N r' ∈ cbox (S.N r) ((2 : ℝ) ^ (4 - (J₁ : ℝ))) → |r - r'| ≤ η₀)
    (hϱ : S.ϱ ≤ 2 ^ (-(2 * (J₁ : ℝ))) / 4) {R : ℕ} {h : ℝ} (ht : IsTube S R h) {e : ℕ → ℝ}
    (he0 : ∀ i ∈ Finset.Ioo 0 S.n, 0 < e i ∧ E.len (S.J i) (S.a i) (S.b i) = ENNReal.ofReal (e i))
    {i₁ i₂ : ℕ} (hi₁ : i₁ ∈ Finset.Ioo 0 S.n) (hi₂ : i₂ ∈ Finset.Ioo 0 S.n) (hemin : ∀ i ∈ Finset.Ioo 0 S.n, e i₁ ≤ e i) (hcmin : ∀ i ∈ Finset.Ioo 0 S.n, S.cm i₂ ≤ S.cm i)
    {Etot : ℝ} (hEt0 : 0 ≤ Etot) (heE : ∀ i ∈ Finset.Ioo 0 S.n, e i ≤ Etot)
    {l : ℕ} {mu : ℚ} (hlh : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32) (hmu : 0 < mu) (hmu4 : (mu : ℝ) ≤ 1 / 4) {hw w ε₁ : ℝ} (hhw : hw = (2 : ℝ) ^ (5 - (l : ℝ)))
    (hwpos : 0 < w) (hmuE : (mu : ℝ) * Etot ≤ w / 32) (hε₁0 : 0 < ε₁)
    (hgrow : 4 * As < (S.cm i₂ / 32 / ε₁) ^ R * (mu * e i₁))
    (hslab : ∀ (j : ℕ), l < j → ∀ (lam M : ℝ) (f : Space d → ℝ), 0 < lam → lam < 1 → IsBump f → (∀ x, lam ≤ Real.exp (-ξ * f x)) →
      lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j) ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) → 0 ≤ M → ∀ Θ : Set (Space d),
      (∀ y ∈ Θ, ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + 2 * L * gFun ξ q η ⊤ l y ≤ ENNReal.ofReal M) →
      SlabContact ξ f D E lam h hw ((2 : ℝ) ^ (-(j : ℝ))) (lam * M) ε₁ Θ)
    (hesc : ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x (hw / 2) → ENNReal.ofReal w ≤ D (x, y))
    {J₂ : ℕ} (hJ₂1 : 1 ≤ J₂) (hJ₂w : (2 : ℝ) ^ (4 - (J₂ : ℝ)) ≤ hw / 4) (hJ₂C : C₅ / J₂ * (4 * As + AP + Etot) ≤ w / 16)
    (hJ₂a : ∀ k ∈ Finset.range S.n, S.N (S.rm (k + 1)) ∉ obox (S.N (S.rp k)) ((2 : ℝ) ^ (5 - (J₂ : ℝ))))
    (hJ₂b : ∀ i ∈ Finset.Ioo 0 S.n, S.J i (S.b i) ∉ obox (S.J i (S.a i)) ((2 : ℝ) ^ (5 - (J₂ : ℝ)))) (hcD₂ : ContactD C₅ J₂ D E)
    {Θ : Set (Space d)} {y₁ y₂ : ℕ → ℕ → Space d} (hΘfin : Θ.Finite) (hΘf : ∀ y ∈ Θ, IsFinitePt ξ q η y) (hcC : ContactC C₅ J₂ D E Θ)
    (hy₁ : ∀ i ∈ Finset.Ioo 0 S.n, ∀ l < R, y₁ i l ∈ Θ ∧ (S.c₁ i).pt ((5 + (l : ℝ)) * h) ∈ (S.c₁ i).all ∧ y₁ i l ∈ obox ((S.c₁ i).pt ((5 + (l : ℝ)) * h)) (h / 2))
    (hy₂ : ∀ i ∈ Finset.Ioo 0 S.n, ∀ l < R, y₂ i l ∈ Θ ∧ (S.c₂ i).pt ((5 + (l : ℝ)) * h) ∈ (S.c₂ i).all ∧ y₂ i l ∈ obox ((S.c₂ i).pt ((5 + (l : ℝ)) * h)) (h / 2))
    (hlenN : D.len S.N 0 S.lN ≤ ENNReal.ofReal AP) {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hMnet : ∀ (ξ : ℝ) (f : Space d → ℝ) (lam mu ρ : ℝ), 0 < lam → lam ≤ mu → IsWeight ξ f lam mu ρ (S.core h) S.marks →
      (∀ x ∈ netPts S h Θ, ∀ y ∈ netPts S h Θ, intDist (discMet ξ f E) ringR x y ≤ ENNReal.ofReal (lam * M₀ + mu * Etot)) ∧
      ∀ i ∈ Finset.Ioo 0 S.n, ∀ x ∈ Θ, (∃ y ∈ (S.c₁ i).all, x ∈ obox y h) → ∀ x' ∈ Θ, (∃ y ∈ (S.c₂ i).all, x' ∈ obox y h) →
        intDist (discMet ξ f E) ringR x x' ≤ ENNReal.ofReal (lam * M₀ + mu * e i)) :
    ∃ (i : ℕ) (c b : ℝ), c ∈ Ioo (0 : ℝ) 1 ∧ 0 < b ∧ IsBinding ξ ((v i).T K) c b (1 / 2 * ε₀) D E ∧
      ∃ (A Ap V Vp : Set (Space d)) (lam mu : ℚ), IsProfileData A Ap V Vp lam mu ∧ IsProfile K ξ b₀ A Ap V Vp lam mu (v i) ∧
        ENNReal.ofReal (7 / 8 * ell0) ≤ volume {s | s ∈ Icc 0 T₀ ∧ P₀ s ∈ interior A} ∧ (lam : ℝ) ≤ 1 / 4 := by
  have hh := ht.pos
  have hh8 := ht.lt
  have hem := (he0 i₁ hi₁).1
  have hcm := (hS.fill i₂ hi₂).cm_mem
  have hw0 : 0 < hw := by rw [hhw]; exact Real.rpow_pos_of_pos two_pos _
  have hwh : hw ≤ h / 2 := by rw [hhw]; exact wall_le hh hh8 hlh
  have hpJ : (0 : ℝ) < 2 ^ (-(2 * (J₁ : ℝ))) := Real.rpow_pos_of_pos two_pos _
  have hϱ₂ : (0 : ℝ) < 2 ^ (4 - (J₂ : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hρ₂ : (0 : ℝ) < 2 ^ (-(2 * (J₂ : ℝ))) := Real.rpow_pos_of_pos two_pos _
  have hρ₂' : (2 : ℝ) ^ (-(2 * (J₂ : ℝ))) < 2 ^ (4 - (J₂ : ℝ)) := by
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    have : (0 : ℝ) ≤ J₂ := Nat.cast_nonneg _
    linarith
  have hJ₂h : (2 : ℝ) ^ (5 - (J₂ : ℝ)) ≤ h := by
    have h1 : (2 : ℝ) ^ (5 - (J₂ : ℝ)) = 2 * 2 ^ (4 - (J₂ : ℝ)) := by
      rw [show (5 - (J₂ : ℝ)) = (4 - J₂) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]; ring
    rw [h1]; linarith
  obtain ⟨G, hG, hGΘ⟩ := exists_bound_of_finite hΘfin (g := fun y => ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + 2 * L * gFun ξ q η ⊤ l y) fun y hy =>
    ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) ((gFun_le_zero ξ q η l y).trans_lt (hΘf y hy))⟩
  set M := M₀ + G with hMdef
  have hM0 : 0 < M := by positivity
  have hmu' : (0 : ℝ) < mu := by exact_mod_cast hmu
  have hcme : 0 < S.cm i₂ * (mu * e i₁) := mul_pos hcm.1 (mul_pos hmu' hem)
  obtain ⟨lam, hlam, hlam'⟩ := exists_rat_pos_lt (x := min mu (min (S.cm i₂ * (mu * e i₁)) (w / 16) / (4 * M))) (by positivity)
  have hlamu : (lam : ℝ) < mu := hlam'.trans_le (min_le_left _ _)
  have hlM : 4 * (lam * M) ≤ min (S.cm i₂ * (mu * e i₁)) (w / 16) := by
    have h1 := (hlam'.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hlM1 := hlM.trans (min_le_left _ _)
  have hlM2 := hlM.trans (min_le_right _ _)
  have ha₀ : 0 < (lam : ℝ) * M := mul_pos hlam hM0
  -- Step 4 (v)
  obtain ⟨j, hjl, hj⟩ : ∃ j : ℕ, l < j ∧ (lam : ℝ)⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j) ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) := by
    have hp : (0 : ℝ) < lam * 2 ^ (-(9 / 10 : ℝ) * l) := mul_pos hlam (Real.rpow_pos_of_pos two_pos _)
    obtain ⟨j, h1, h2⟩ := ((eventually_gt_atTop l).and (eventually_two_pow 0 (m := 9 / 10) (by norm_num) hp)).exists
    refine ⟨j, h1, ?_⟩
    rw [zero_sub, ← neg_mul] at h2
    rw [inv_mul_le_iff₀ hlam]; exact h2
  have hρ₁ : (0 : ℝ) < 2 ^ (-(j : ℝ)) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < min (min ((2 : ℝ) ^ (-(j : ℝ))) (h / 2)) (min ((2 : ℝ) ^ (-(2 * (J₂ : ℝ)))) (2 ^ (-(2 * (J₁ : ℝ))) / 2)) :=
    exists_between (lt_min (lt_min hρ₁ (by positivity)) (lt_min hρ₂ (by positivity)))
  have hρj := hρ'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρh := hρ'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρJ₂ := hρ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρJ₁ := hρ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hKc := hS.isCompact_core h
  have hJc := hS.isCompact_marks
  obtain ⟨T₁, T₂, hA1, hA2, hA3⟩ := s7 _ ρ hKc hρ
  obtain ⟨T₃, T₄, hV1, hV2, hV3⟩ := s7 _ ρ hJc hρ
  have hsh := hS.network_shell ht.le
  have hϱ16 := hS.cells.rho_le
  have hshell : ∀ x ∈ supNhd (S.core h ∪ S.marks) ρ, x ∈ obox (0 : Space d) 6.4 \ cbox 0 4.6 := fun x ⟨y, hy, hxy⟩ => by
    have h1 := IsSkel.shell_near (a' := 6.3) (b' := 4.7) hxy (hsh hy) (by linarith) (by linarith)
    exact ⟨cbox_subset_obox (by norm_num) h1.1, fun h' => h1.2 (cbox_subset_obox (by norm_num) h')⟩
  have hdata : IsProfileData (cubeUnion T₁) (cubeUnion T₂) (cubeUnion T₃) (cubeUnion T₄) (lam : ℝ) (mu : ℝ) :=
    { cubical := by
        intro B hB
        simp only [mem_insert_iff, mem_singleton_iff] at hB
        rcases hB with rfl | rfl | rfl | rfl
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
      core := hA2
      mark := hV2
      shell := union_subset (fun x hx => hshell x (supNhd_mono subset_union_left le_rfl (hA3 hx)))
        fun x hx => hshell x (supNhd_mono subset_union_right le_rfl (hV3 hx))
      pos := hlam
      lt := hlamu
      lt_one := by linarith }
  obtain ⟨i₀, hi₀⟩ := hv.1 _ _ _ _ lam mu hdata
  have hwt := isWeight_of_profile hξ hi₀ (hA1.trans interior_subset) (hV1.trans interior_subset) hA3 hV3 hKc hJc
  have hMG : ∀ (i : ℕ) (z : ℝ), 0 ≤ z → (lam : ℝ) * M₀ + z ≤ lam * M + z := fun _ z _ => by rw [hMdef, mul_add]; linarith [mul_pos hlam hG]
  obtain ⟨hnet, hcellnet⟩ := hMnet ξ _ lam mu ρ hlam hlamu.le hwt
  have hslab' := hslab j hjl lam M _ hlam (by linarith) hwt.bump hwt.lower hj hM0.le Θ
    fun y hy => (hGΘ y hy).trans (ENNReal.ofReal_le_ofReal (by rw [hMdef]; linarith))
  -- the growth condition for all marks
  have hgrow' : ∀ i ∈ Finset.Ioo 0 S.n, 4 * As < (S.cm i / 32 / ε₁) ^ R * (mu * e i) := fun i hi => by
    refine hgrow.trans_le (mul_le_mul (pow_le_pow_left₀ (by have := hcm.1; positivity) ?_ R) (mul_le_mul_of_nonneg_left (hemin i hi) hmu'.le)
      (mul_pos hmu' hem).le (by have := (hS.fill i hi).cm_mem.1; positivity))
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hcmin i hi) (by norm_num)) hε₁0.le
  have hmid : ∀ i ∈ Finset.Ioo 0 S.n, ∀ c : Conn d, c.mid ⊆ S.cell i → c.mid ⊆ cbox (0 : Space d) 6.5 \ obox 0 4.5 := fun i hi c hc x hx => by
    have h1 := IsSkel.cell_shell hS.cells (Finset.mem_Ioo.1 hi).2.le (hc hx)
    exact ⟨cbox_le h1.1 (by norm_num), fun h' => h1.2 (obox_mono (by norm_num) h')⟩
  refine ⟨i₀, max (1 / 2) (1 - 13 / 48 * S.cm i₂), min b₁ (min w (mu * e i₁)), ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith [hcm.1])⟩,
    lt_min hb₁ (lt_min hwpos (mul_pos hmu' hem)), ?_, cubeUnion T₁, cubeUnion T₂, cubeUnion T₃, cubeUnion T₄, lam, mu, hdata, hi₀, ?_, by linarith⟩
  swap
  · refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (s8 S hS.cells T₀ P₀ hNV hφ _ (subset_union_left.trans hA1))
  refine binding_cases s9 s11 s13 s14 s15 hd hξ hD hE hle hS ht hwt hAs
    (fun P T hPa τm τp h1 h2 => hrest _ P T hwt.bump hPa τm τp h1 h2) hN hNl hC₅ hη hJ₁1 hJ₁8
    hcD₁ hJ₁C hmod hstep (by linarith) hϱ₂ (by linarith) hwh hρ hρJ₂.le hρ₂' (by linarith) hwpos hesc
    (Net := netPts S h Θ) ?_ ?_ (e := e) (a₀ := lam * M) (y₁ := y₁) (y₂ := y₂) hmu' ha₀.le he0 ?_ ?_ ?_ ?_ (max_lt (by norm_num) (by linarith [hcm.1])) (le_max_left _ _) ?_
    (lt_min hb₁ (lt_min hwpos (mul_pos hmu' hem))) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) ?_ hηε
  · intro x₀ hx₀ Q a b h1 h2 h3 h4 h5
    obtain ⟨s, hs, ν, hν, h6⟩ := s10 hd D E hD hE S hS AP Etot (4 * As) C₅ hC₅ (by linarith) hEt0 hN.curve hlenN (by linarith)
      (fun i hi => (he0 i hi).2.le.trans (ENNReal.ofReal_le_ofReal (heE i hi))) R h ht J₂ Θ hJ₂1 hcC hcD₂ hJ₂h
      (fun k hk => hJ₂a k (Finset.mem_range.2 hk)) hJ₂b x₀ hx₀ Q a b h1 h2 h3 h4 h5
    exact ⟨s, hs, ν, hν, h6.trans (ENNReal.ofReal_le_ofReal hJ₂C)⟩
  · intro ν hν ν' hν'
    refine (hnet ν hν ν' hν').trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hMG 0 0 le_rfl
    have h2 : (mu : ℝ) * Etot ≤ w / 32 := hmuE
    linarith
  · intro i hi
    have hc := (hS.fill i hi).conn₁
    refine s12 hd ξ _ D E hD hE (S.c₁ i) (S.left i) (S.mark i) (S.rightP i) (S.core h) S.marks Θ R h hw ρ (2 ^ (-(j : ℝ))) lam mu (lam * M) ε₁ (S.cm i / 32) (mu * e i)
      (4 * As) (y₁ i) hc.sg hc.len_pos (hS.isCompact_left hi) (hS.isCompact_mark hi) (hS.isCompact_rightP hi) (hc.isCompact_inner (isCompact_cbox _ _)) hh hh8 (ht.side₁ i hi) hwt
      (fun x hx => hS.cover hi hh.le hx) (fun x hx => Or.inr (mem_iUnion₂.2 ⟨i, hi, Or.inl (supNhd_mono hc.mid_sub le_rfl hx)⟩)) (hmid i hi _ (hc.mid_sub.trans hc.sub))
      hw0 hwh hρ hρj hρh.le hslab' (fun l hl => ⟨(hy₁ i hi l hl).1, HigherDimLFPP.DGZ.obox_subset_cbox _ _ (hy₁ i hi l hl).2.2⟩) (mul_pos hmu' (he0 i hi).1) ha₀.le hε₁0
      (by have := (hS.fill i hi).cm_mem.1; positivity) (hgrow' i hi)
  · intro i hi
    have hc := (hS.fill i hi).conn₂
    refine s12 hd ξ _ D E hD hE (S.c₂ i) (S.right i) (S.mark i) (S.leftP i) (S.core h) S.marks Θ R h hw ρ (2 ^ (-(j : ℝ))) lam mu (lam * M) ε₁ (S.cm i / 32) (mu * e i)
      (4 * As) (y₂ i) hc.sg hc.len_pos (hS.isCompact_right hi) (hS.isCompact_mark hi) (hS.isCompact_leftP hi) (hc.isCompact_inner (isCompact_cbox _ _)) hh hh8 (ht.side₂ i hi) hwt
      (fun x hx => (hS.cover hi hh.le hx).elim (fun h1 => Or.inr (Or.inr h1)) fun h1 => h1.elim (fun h1 => Or.inr (Or.inl h1)) Or.inl)
      (fun x hx => Or.inr (mem_iUnion₂.2 ⟨i, hi, Or.inr (supNhd_mono hc.mid_sub le_rfl hx)⟩)) (hmid i hi _ (hc.mid_sub.trans hc.sub))
      hw0 hwh hρ hρj hρh.le hslab' (fun l hl => ⟨(hy₂ i hi l hl).1, HigherDimLFPP.DGZ.obox_subset_cbox _ _ (hy₂ i hi l hl).2.2⟩) (mul_pos hmu' (he0 i hi).1) ha₀.le hε₁0
      (by have := (hS.fill i hi).cm_mem.1; positivity) (hgrow' i hi)
  · intro i hi l hl l' hl'
    obtain ⟨a1, a2, a3⟩ := hy₁ i hi l hl
    obtain ⟨b1, b2, b3⟩ := hy₂ i hi l' hl'
    refine (hcellnet i hi _ a1 ⟨_, a2, obox_mono (by linarith) a3⟩ _ b1 ⟨_, b2, obox_mono (by linarith) b3⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    exact hMG i _ (mul_pos hmu' (he0 i hi).1).le
  · intro i hi
    have h1 : S.cm i₂ * (mu * e i₁) ≤ S.cm i * (mu * e i) := mul_le_mul (hcmin i hi) (mul_le_mul_of_nonneg_left (hemin i hi) hmu'.le) (mul_pos hmu' hem).le
      (hS.fill i hi).cm_mem.1.le
    linarith
  · intro i hi
    exact (factor_le (hS.fill i hi).cm_mem (hcmin i hi)).trans (le_max_right _ _)
  · intro i hi
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left (hemin i hi) hmu'.le)

end NonposCharge.Proofs.Bind
