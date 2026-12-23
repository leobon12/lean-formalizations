import NonposCharge.Proofs.S11BindFinal

/-!
# `prop:binding`, assembly, part 4

`binding_of_steps`: the four lemmas and `Step01` ... `Step15` give `exists_binding_profile`. The constants are chosen here in the order of Step 4 of the text:
`A₂ = 4A_*`, `η`, `n`, `J₁`, `ϱ`, marks and connectors, `R`, `h`, `l` (with `hw`, `w`, `ε₁`), `μ`, `J₂`, `Θ`, `M`, `λ`, `j`, `ρ`, and the profile.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

theorem binding_of_steps (hR : InRestoration) (hSl : InSlab) (hF : InFinite) (hM : InMark) (s1 : Step01) (s2 : Step02) (s3 : Step03) (s4 : Step04)
    (s5 : Step05) (s6 : Step06) (s7 : Step07) (s8 : Step08) (s9 : Step09) (s10 : Step10) (s11 : Step11) (s12 : Step12) (s13 : Step13) (s14 : Step14)
    (s15 : Step15) : Target := by
  intro d _ K ξ hd hξ _ b₀ _ v hv C₇ hC₇ κ η D E L₅ J₅ L hreg hcert AP ε₀ ell0 hAP hε₀ hell T₀ P₀ hP
  set q := charge K ξ
  have hD := hreg.regular_D
  have hE := hreg.regular_E
  have hle := hreg.le
  obtain ⟨As, b₁, hAs, hb₁, hrest⟩ := hR hd hξ q L
  obtain ⟨Cs, hCs, hslab⟩ := slabContact_of hSl hd hξ q
  obtain ⟨C₅, hC₅, hfin⟩ := hF hd hξ q L₅
  have hfD := hfin C₇ κ η D E J₅ L hC₇ hreg hcert D (Or.inl rfl)
  have hfE := hfin C₇ κ η D E J₅ L hC₇ hreg hcert E (Or.inr rfl)
  have hFin : FinPts D E (IsFinitePt ξ q η) :=
    { path := fun X hX Q a b hQ hl hm hne => by
        rcases hX with rfl | rfl
        exacts [hfD.1 Q a b hQ hl hm hne, hfE.1 Q a b hQ hl hm hne]
      join := fun Y h1 h2 h3 => (hfD.2.1 Y h1 h2 h3).1
      dense := fun Y h1 h2 h3 => (hfD.2.1 Y h1 h2 h3).2 Y h1 h2.nonempty Subset.rfl }
  -- Step 1
  obtain ⟨N, lN, hN, hNl, hNi, hNV, hφ⟩ := s1 hd D hD AP T₀ P₀ hP
  have hlN := hN.pos
  have hell' : ell0 ≤ lN := hell.2 η D E hreg.continuous hD hE hcert AP lN N hN
  have hNc := isCurve_continuousOn hD hN.curve
  set η₀ := ε₀ * ell0 / 12 with hη₀
  have hη : 0 < η₀ := by have := hε₀.1; have := hell.1.1; positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (max 2 (lN / η₀))
  have hn2 : 2 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hstep : lN / n ≤ η₀ := by
    rw [div_le_iff₀ hn0, mul_comm, ← div_le_iff₀ hη]; exact (le_max_right _ _).trans hn
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus hNc hNi hη
  obtain ⟨J₁, ⟨hJ₁5, hJ₁8, hJ₁δ⟩, hJ₁C⟩ : ∃ J₁ : ℕ, (J₅ ≤ J₁ ∧ (2 : ℝ) ^ (4 - (J₁ : ℝ)) ≤ 1 / 8 ∧ (2 : ℝ) ^ (4 - (J₁ : ℝ)) ≤ δ) ∧
      C₅ / J₁ * (4 * As + AP) ≤ η₀ :=
    (((eventually_ge_atTop J₅).and ((eventually_two_pow' 4 (by norm_num)).and (eventually_two_pow' 4 hδ))).and (eventually_div C₅ hη _)).exists
  -- Steps 2 and 3
  have hpJ : (0 : ℝ) < 2 ^ (-(2 * (J₁ : ℝ))) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨S, hS, e1, e2, e3, hϱ⟩ := exists_skel hM s2 s3 hd hD hE hreg.marks hlN hNc hNi hN.mapsTo hn2 (ϱ₀ := 2 ^ (-(2 * (J₁ : ℝ))) / 4) (by positivity)
  subst e1; subst e2; subst e3
  have hIne : (Finset.Ioo 0 S.n).Nonempty := ⟨1, Finset.mem_Ioo.2 ⟨one_pos, by omega⟩⟩
  -- Step 4 (i)
  obtain ⟨R, hRR⟩ := exists_nat_ge ((C₇ + 2) * (10 / 9))
  obtain ⟨h, ht⟩ := (s4 hd D E S hS R).exists
  have hh := ht.pos
  have hh8 := ht.lt
  -- the numbers of the marks
  set e : ℕ → ℝ := fun i => (E.len (S.J i) (S.a i) (S.b i)).toReal with he
  have he0 : ∀ i ∈ Finset.Ioo 0 S.n, 0 < e i ∧ E.len (S.J i) (S.a i) (S.b i) = ENNReal.ofReal (e i) := fun i hi =>
    ⟨ENNReal.toReal_pos (hS.fill i hi).len_pos.ne' (hS.fill i hi).len_fin.ne, (ENNReal.ofReal_toReal (hS.fill i hi).len_fin.ne).symm⟩
  obtain ⟨i₁, hi₁, hemin⟩ := Finset.exists_min_image _ e hIne
  obtain ⟨i₂, hi₂, hcmin⟩ := Finset.exists_min_image _ S.cm hIne
  have hem := (he0 i₁ hi₁).1
  have hcm := (hS.fill i₂ hi₂).cm_mem
  set Etot := 3 * ∑ i ∈ Finset.Ioo 0 S.n, e i with hEtot
  have hsum : ∀ i ∈ Finset.Ioo 0 S.n, e i ≤ ∑ i ∈ Finset.Ioo 0 S.n, e i := fun i hi =>
    Finset.single_le_sum (f := e) (fun j hj => (he0 j hj).1.le) hi
  have hEt0 : 0 ≤ Etot := by have := hsum i₁ hi₁; rw [hEtot]; linarith
  have heE : ∀ i ∈ Finset.Ioo 0 S.n, e i ≤ Etot := fun i hi => by have := hsum i hi; have := (he0 i hi).1; rw [hEtot]; linarith
  -- Step 4 (ii)
  obtain ⟨l₁, hl₁⟩ := hreg.lower
  obtain ⟨l, mu, hl0, hlh, hmu, hmu4, hmuE, heps, hgrow⟩ := s5 (C₇ + 1) Cs h (4 * As) Etot (e i₁) (S.cm i₂ / 32) R L (max L l₁) (by linarith)
    (by linarith) hCs hh hh8 (by linarith) hEt0 hem (by linarith [hcm.1]) hcert.one_le
  have hlL : L ≤ l := (le_max_left _ _).trans hl0
  have hll₁ : l₁ ≤ l := (le_max_right _ _).trans hl0
  set hw : ℝ := (2 : ℝ) ^ (5 - (l : ℝ)) with hhw
  have hw0 : 0 < hw := Real.rpow_pos_of_pos two_pos _
  have hwh : hw ≤ h / 2 := wall_le hh hh8 hlh
  set w : ℝ := (2 : ℝ) ^ (-((C₇ + 1) * l)) with hwdef
  have hwpos : 0 < w := Real.rpow_pos_of_pos two_pos _
  set ε₁ : ℝ := 2 * Cs * L ^ 2 / h * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) with hε₁
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hcert.one_le
  have hε₁0 : 0 < ε₁ := by have := Real.rpow_pos_of_pos two_pos (-(9 / 10 : ℝ) * l); positivity
  have hesc : ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x (hw / 2) → ENNReal.ofReal w ≤ D (x, y) := fun x hx y hy => by
    refine (hl₁ l hll₁ x hx y fun h' => hy (obox_mono ?_ h')).1
    have h1 : hw / 2 = (2 : ℝ) ^ (4 - (l : ℝ)) := by
      rw [hhw, show (5 - (l : ℝ)) = (4 - l) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]; ring
    rw [h1]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  -- Step 4 (iii)
  have hne1 : ∀ k ∈ Finset.range S.n, S.N (S.rp k) ≠ S.N (S.rm (k + 1)) := fun k hk h' => by
    have hk := Finset.mem_range.1 hk
    have h1 := hS.cells.rp_lt_rm (Nat.lt_succ_self k) hk
    have h2 := hS.cells.arc_sub hk
    exact h1.ne (hS.cells.inj (h2 (left_mem_Icc.2 h1.le)) (h2 (right_mem_Icc.2 h1.le)) h')
  obtain ⟨J₂, ⟨⟨hJ₂5, hJ₂w⟩, hJ₂C, hJ₂s⟩, hJ₂a, hJ₂b⟩ : ∃ J₂ : ℕ, ((J₅ ≤ J₂ ∧ (2 : ℝ) ^ (4 - (J₂ : ℝ)) ≤ hw / 4) ∧ C₅ / J₂ * (4 * As + AP + Etot) ≤ w / 16 ∧
      (2 : ℝ) ^ (-4 - 1 * (J₂ : ℝ)) ≤ 1 / 2) ∧
      (∀ k ∈ Finset.range S.n, S.N (S.rm (k + 1)) ∉ obox (S.N (S.rp k)) ((2 : ℝ) ^ (5 - (J₂ : ℝ)))) ∧
      ∀ i ∈ Finset.Ioo 0 S.n, S.J i (S.b i) ∉ obox (S.J i (S.a i)) ((2 : ℝ) ^ (5 - (J₂ : ℝ))) :=
    ((((eventually_ge_atTop J₅).and (eventually_two_pow' 4 (by positivity))).and ((eventually_div C₅ (by positivity) _).and
      (eventually_two_pow (-4) one_pos (by norm_num)))).and (((Finset.eventually_all _).2 fun k hk => eventually_notMem_obox (hne1 k hk) 5).and
        ((Finset.eventually_all _).2 fun i hi => eventually_notMem_obox (hS.fill i hi).ne 5))).exists
  -- the finite set `Θ`
  obtain ⟨Θ₀, hΘ₀, hΘ₀f, hΘc⟩ := hfD.2.2.1 J₂
  obtain ⟨Θ, y₁, y₂, hΘs, hΘfin, hΘf, hy₁, hy₂⟩ := exists_theta hS ht hFin hΘ₀ hΘ₀f
  have hcC : ContactC C₅ J₂ D E Θ := fun y₀ r h1 h2 x hx Q a b h3 h4 h5 h6 h7 => by
    obtain ⟨s, hs, y', hy', h8⟩ := hΘc hJ₂5 y₀ r h1 h2 x hx Q a b h3 h4 h5 h6 h7
    exact ⟨s, hs, y', ⟨hΘs hy'.1, hy'.2⟩, h8⟩
  have hcD : ∀ J, J₅ ≤ J → ContactD C₅ J D E := fun J hJ x hx X' hX' Q Q' a b a' b' => hfD.2.2.2 J hJ x hx X' hX' Q Q' a b a' b'
  -- Step 4 (iv)
  have hlenN : D.len S.N 0 S.lN ≤ ENNReal.ofReal AP :=
    (hN.len_le 0 S.lN le_rfl hlN.le le_rfl).trans (ENNReal.ofReal_le_ofReal (by linarith [hN.le]))
  obtain ⟨M₀, hM₀, hMnet⟩ := s6 hd D E hD hE hle _ hFin S hS hN.curve (hlenN.trans_lt ENNReal.ofReal_lt_top) R h ht Θ hΘfin hΘf
  exact final_part s7 s8 s9 s10 s11 s12 s13 s14 s15 hd hξ hv hD hE hle hAP hAs hb₁.1 hC₅ hη (by rw [hη₀]; nlinarith [hell.1.2, hε₀.1])
    (hrest η D E hreg.continuous hD hE hcert D (Or.inl rfl)) hS hN hNl hell' hstep hNV hφ (hreg.one_le.trans hJ₁5) hJ₁8 hJ₁C (hcD J₁ hJ₁5)
    (fun r hr r' hr' h' => hmod r hr r' hr' (cbox_le h' hJ₁δ)) hϱ ht he0 hi₁ hi₂ hemin hcmin hEt0 heE hlh hmu hmu4 hhw hwpos hmuE hε₁0 hgrow
    (fun j hj => hslab L η D E hreg.continuous hD hE hcert hle h hh hh8 l j hlL hj hlh) hesc (hreg.one_le.trans hJ₂5) hJ₂w hJ₂C hJ₂a hJ₂b (hcD J₂ hJ₂5) hΘfin hΘf hcC
    hy₁ hy₂ hlenN hM₀ hMnet

end NonposCharge.Proofs.Bind
