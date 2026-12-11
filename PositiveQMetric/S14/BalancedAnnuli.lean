import PositiveQMetric.S14.Geometry
import PositiveQMetric.S14.Balance

/-!
# Balanced annuli for literal arclength germs

SV-14.4, Lemma 13.3 and its trimming argument in Proposition 13.4,
paper text lines 2860–2896 (PDF pp. 54–55). First exits are obtained from
`LQGMetric.MetricGeometry.exists_first_hit`; their existence is proved before
any choice of an exit. Last inner contacts are maxima of compact hit sets.
The ambient norm is the supremum norm on `Fin d → ℝ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- A positive finite germ with its literal own-metric arclength parameter. -/
structure ArcLengthGerm {d : ℕ} (D : ExtMetric (Fin d → ℝ)) (x : Fin d → ℝ) where
  duration : ℝ
  duration_pos : 0 < duration
  curve : ℝ → (Fin d → ℝ)
  start : curve 0 = x
  metric_continuous : ContinuousOn (D.pt ∘ curve) (Icc 0 duration)
  euclidean_continuous : ContinuousOn curve (Icc 0 duration)
  arclength : ∀ s ∈ Icc (0 : ℝ) duration, ∀ t ∈ Icc (0 : ℝ) duration, s ≤ t →
    D.len curve s t = ENNReal.ofReal (t - s)

/-- A first radius exit carries its hit and its strict avoidance property. -/
structure FirstRadiusExit {d : ℕ} (P : ℝ → (Fin d → ℝ))
    (z : Fin d → ℝ) (R T : ℝ) where
  time : ℝ
  positive : 0 < time
  before_end : time < T
  hit : ‖P time - z‖ = R
  before : ∀ t ∈ Ico (0 : ℝ) time, ‖P t - z‖ < R

/-- Continuous paths starting strictly inside and reaching strictly outside
have a genuine first boundary contact, strictly before the terminal time. -/
theorem exists_firstRadiusExit {d : ℕ} {P : ℝ → (Fin d → ℝ)}
    {z : Fin d → ℝ} {R T : ℝ} (hT : 0 < T)
    (hP : ContinuousOn P (Icc 0 T))
    (hstart : ‖P 0 - z‖ < R) (hend : R < ‖P T - z‖) :
    Nonempty (FirstRadiusExit P z R T) := by
  let f : ℝ → ℝ := fun t => ‖P t - z‖
  have hf : ContinuousOn f (Icc 0 T) := (hP.sub continuousOn_const).norm
  obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc hT.le hf
    (show R ∈ Icc (f 0) (f T) from ⟨hstart.le, hend.le⟩)
  obtain ⟨a, ha, hfa, hbefore⟩ := exists_first_hit hf isClosed_Ici
    ⟨v, hv, show f v ∈ Ici R by exact hfv.ge⟩
  have ha0 : 0 < a := by
    by_contra h
    have : a = 0 := by linarith [ha.1]
    subst a
    exact (not_le.mpr hstart) hfa
  have hfaeq : f a = R := by
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ha.1
      (hf.mono (Icc_subset_Icc le_rfl ha.2))
      (show R ∈ Icc (f 0) (f a) from ⟨hstart.le, hfa⟩)
    have : u = a := by
      by_contra hne
      exact hbefore u ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩ hfu.ge
    simpa only [this] using hfu
  have haT : a < T := by
    apply lt_of_le_of_ne ha.2
    intro heq
    rw [heq] at hfaeq
    exact (ne_of_gt hend) hfaeq
  exact ⟨⟨a, ha0, haT, hfaeq, fun t ht => lt_of_not_ge (hbefore t ht)⟩⟩

/-- First exits occur no later than any subsequent outside point. -/
theorem FirstRadiusExit.le_of_outside {d : ℕ} {P : ℝ → (Fin d → ℝ)}
    {z : Fin d → ℝ} {R T t : ℝ} (a : FirstRadiusExit P z R T)
    (ht : 0 ≤ t) (hout : R ≤ ‖P t - z‖) : a.time ≤ t := by
  by_contra h
  exact (not_le.mpr (a.before t ⟨ht, lt_of_not_ge h⟩)) hout

/-- No positive initial portion of an arclength germ is constant. -/
theorem ArcLengthGerm.exists_initial_displacement {d : ℕ}
    {D : ExtMetric (Fin d → ℝ)} {x : Fin d → ℝ} (P : ArcLengthGerm D x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioc (0 : ℝ) (min δ P.duration), P.curve t ≠ x := by
  let t := min δ P.duration
  have ht : 0 < t := lt_min hδ P.duration_pos
  have htT : t ≤ P.duration := min_le_right _ _
  by_contra h
  have hconst : ∀ u ∈ Icc (0 : ℝ) t, P.curve u = x := by
    intro u hu
    by_cases hu0 : u = 0
    · simpa only [hu0] using P.start
    · by_contra hux
      exact h ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hu.2⟩, hux⟩
  have hzero : D.len P.curve 0 t = 0 := by
    apply eVariationOn.constant_on
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simp only [Function.comp_apply, hconst u hu, hconst v hv]
  rw [P.arclength 0 ⟨le_rfl, P.duration_pos.le⟩ t ⟨ht.le, htT⟩ ht.le,
    sub_zero, ENNReal.ofReal_eq_zero] at hzero
  exact (not_le.mpr ht) hzero

/-- The last inner hit before the first outer exit gives a closed-band arm.
The output records the last-hit property, not merely an arbitrary crossing. -/
theorem trim_first_outer_exit {d : ℕ} {P : ℝ → (Fin d → ℝ)}
    {z : Fin d → ℝ} {r T : ℝ} (hr : 0 < r)
    (hP : ContinuousOn P (Icc 0 T)) (hstart : ‖P 0 - z‖ < r)
    (a : FirstRadiusExit P z (2 * r) T) :
    ∃ l ∈ Icc (0 : ℝ) a.time, l < a.time ∧ ‖P l - z‖ = r ∧
      (∀ t ∈ Icc l a.time, P t ∈ testBand z r) ∧
      (∀ t ∈ Icc (0 : ℝ) a.time, ‖P t - z‖ = r → t ≤ l) := by
  let f : ℝ → ℝ := fun t => ‖P t - z‖
  have hf : ContinuousOn f (Icc 0 a.time) :=
    ((hP.mono (Icc_subset_Icc le_rfl a.before_end.le)).sub continuousOn_const).norm
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc a.positive.le hf
    (show r ∈ Icc (f 0) (f a.time) from ⟨hstart.le, by dsimp [f]; rw [a.hit]; linarith⟩)
  let S := Icc (0 : ℝ) a.time ∩ f ⁻¹' {r}
  have hSclosed : IsClosed S :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hScompact : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed inter_subset_left
  obtain ⟨l, hlS, hlmax⟩ := hScompact.exists_isGreatest ⟨b, hb, hfb⟩
  have hla : l < a.time := by
    apply lt_of_le_of_ne hlS.1.2
    intro heq
    have := hlS.2
    change f l = r at this
    dsimp [f] at this
    rw [heq, a.hit] at this
    linarith
  refine ⟨l, hlS.1, hla, hlS.2, ?_, fun t ht h => hlmax ⟨ht, h⟩⟩
  intro t ht
  have ht0 : 0 ≤ t := hlS.1.1.trans ht.1
  constructor
  · by_contra h
    have hft : f t < r := lt_of_not_ge h
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.2
      (hf.mono (Icc_subset_Icc ht0 le_rfl))
      (show r ∈ Icc (f t) (f a.time) from
        ⟨hft.le, by dsimp [f]; rw [a.hit]; linarith⟩)
    have hlu : l < u := by
      have htu : t < u := lt_of_le_of_ne hu.1 (by intro h; rw [h, hfu] at hft; exact (lt_irrefl r) hft)
      exact ht.1.trans_lt htu
    exact (not_le.mpr hlu) (hlmax ⟨⟨ht0.trans hu.1, hu.2⟩, hfu⟩)
  · by_cases hta : t = a.time
    · simp only [hta, a.hit, le_refl]
    · exact (a.before t ⟨ht0, lt_of_le_of_ne ht.2 hta⟩).le

/-- The two actual first exits of one germ from an annulus. -/
structure GermAnnulusExits {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x : Fin d → ℝ} (P : ArcLengthGerm D x) (z : Fin d → ℝ) (r : ℝ) where
  innerExit : FirstRadiusExit P.curve z r P.duration
  outerExit : FirstRadiusExit P.curve z (2 * r) P.duration
  ordered : innerExit.time ≤ outerExit.time

/-- A small annulus is crossed whenever one available initial point is outside
its closed outer cube. Neither first exit is assumed. -/
theorem exists_germAnnulusExits {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x z : Fin d → ℝ} (P : ArcLengthGerm D x) {r S : ℝ}
    (hr : 0 < r) (hS : 0 < S) (hST : S ≤ P.duration)
    (hhole : ‖x - z‖ < r) (hout : 2 * r < ‖P.curve S - z‖) :
    ∃ e : GermAnnulusExits P z r, e.outerExit.time < S := by
  have hcont := P.euclidean_continuous.mono (Icc_subset_Icc le_rfl hST)
  obtain ⟨b⟩ := exists_firstRadiusExit hS hcont (by rw [P.start]; exact hhole)
    (show r < ‖P.curve S - z‖ by linarith)
  obtain ⟨a⟩ := exists_firstRadiusExit hS hcont
    (show ‖P.curve 0 - z‖ < 2 * r by rw [P.start]; linarith) hout
  let b' : FirstRadiusExit P.curve z r P.duration :=
    ⟨b.time, b.positive, b.before_end.trans_le hST, b.hit, b.before⟩
  let a' : FirstRadiusExit P.curve z (2*r) P.duration :=
    ⟨a.time, a.positive, a.before_end.trans_le hST, a.hit, a.before⟩
  refine ⟨⟨b', a', ?_⟩, a.before_end⟩
  apply b.le_of_outside a.positive.le
  rw [a.hit]
  linarith

/-- Geometric nesting implies the exact ordering required by SV-14.3. -/
theorem nested_exit_order {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x z z' : Fin d → ℝ} {r r' : ℝ} {P : ArcLengthGerm D x}
    (e : GermAnnulusExits P z r) (e' : GermAnnulusExits P z' r')
    (hnest : ‖z' - z‖ + 2*r' ≤ r) :
    e'.outerExit.time ≤ e.innerExit.time := by
  apply e'.outerExit.le_of_outside e.innerExit.positive.le
  by_contra h
  have hlt : ‖P.curve e.innerExit.time - z'‖ < 2*r' := lt_of_not_ge h
  have htri := norm_sub_le_norm_sub_add_norm_sub (P.curve e.innerExit.time) z' z
  rw [e.innerExit.hit] at htri
  linarith

/-- The germ's metric displacement is bounded by elapsed arclength. -/
theorem ArcLengthGerm.metric_displacement_le {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x : Fin d → ℝ} (P : ArcLengthGerm D x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) P.duration) : D (x, P.curve t) ≤ ENNReal.ofReal t := by
  have h := increment_le_of_arclength D P.curve P.arclength
    ⟨le_rfl, P.duration_pos.le⟩ ht ht.1
  simpa only [P.start, sub_zero] using h

/-- Inverse Hölder control and the innermost boundary margin imply the exact
power lower bound used by the finite logarithmic budget. -/
theorem inner_exit_lower_bound {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x z : Fin d → ℝ} {r α C c : ℝ} {n : ℕ} {P : ArcLengthGerm D x}
    (e : GermAnnulusExits P z r) (hα : 0 < α) (hC : 0 < C) (hc : 0 < c)
    (hholder : ∀ t ∈ Icc (0 : ℝ) P.duration,
      ‖P.curve t - x‖ ≤ C * (D (x, P.curve t)).toReal ^ α)
    (hmargin : ∀ y : Fin d → ℝ, ‖y-z‖ = r →
      c * (2 : ℝ)^(-2*(n : ℝ)) ≤ ‖y-x‖) :
    (c * (2 : ℝ)^(-2*(n : ℝ)) / C) ^ (1/α) ≤ e.innerExit.time := by
  have hb : e.innerExit.time ∈ Icc (0 : ℝ) P.duration :=
    ⟨e.innerExit.positive.le, e.innerExit.before_end.le⟩
  have hdist := P.metric_displacement_le hb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal hb.1] at hreal
  have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hreal hα.le
  have hh := hholder _ hb
  have hm := hmargin _ e.innerExit.hit
  have hlow : c * (2 : ℝ)^(-2*(n : ℝ)) / C ≤ e.innerExit.time ^ α := by
    apply (div_le_iff₀ hC).mpr
    nlinarith
  rw [one_div]
  exact (Real.rpow_inv_le_iff_of_pos (by positivity) hb.1 hα).mpr hlow

/-- The literal trimmed interval and all contact bounds needed in the prefix
router. A contact is any parameter in this interval, including its endpoints. -/
theorem balanced_exits_trim_and_contact {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x z : Fin d → ℝ} {r θ : ℝ} {P : ArcLengthGerm D x}
    (e : GermAnnulusExits P z r) (hr : 0 < r) (hθ : 0 < θ)
    (hhole : ‖x-z‖ < r) (hbalance : θ * e.outerExit.time ≤ e.innerExit.time) :
    ∃ l ∈ Icc (0 : ℝ) e.outerExit.time,
      l < e.outerExit.time ∧ ‖P.curve l - z‖ = r ∧
      (∀ t ∈ Icc l e.outerExit.time, P.curve t ∈ testBand z r) ∧
      (∀ t ∈ Icc (0 : ℝ) e.outerExit.time,
        ‖P.curve t-z‖ = r → t ≤ l) ∧
      D.len P.curve l e.outerExit.time = ENNReal.ofReal (e.outerExit.time-l) ∧
      (∀ s ∈ Icc l e.outerExit.time,
        e.innerExit.time ≤ s ∧ e.outerExit.time ≤ s/θ ∧
        D.len P.curve l e.outerExit.time ≤ ENNReal.ofReal (s/θ)) := by
  obtain ⟨l, hl, hla, hhit, hband, hlast⟩ := trim_first_outer_exit hr
    P.euclidean_continuous (by rw [P.start]; exact hhole) e.outerExit
  have hbl : e.innerExit.time ≤ l := e.innerExit.le_of_outside hl.1 hhit.ge
  have hlen := P.arclength l ⟨hl.1, hl.2.trans e.outerExit.before_end.le⟩
    e.outerExit.time ⟨e.outerExit.positive.le, e.outerExit.before_end.le⟩ hl.2
  refine ⟨l, hl, hla, hhit, hband, hlast, hlen, ?_⟩
  intro s hs
  have hbs := hbl.trans hs.1
  have has : e.outerExit.time ≤ s/θ := (le_div_iff₀ hθ).mpr (by nlinarith)
  refine ⟨hbs, has, ?_⟩
  rw [hlen]
  exact ENNReal.ofReal_le_ofReal (by linarith [hl.1])

/-- Literal geometric data of a nested block, ordered outside to inside.
The center-distance inequality is closed-cube nesting in the supremum norm. -/
structure NestedAnnularBlock {d : ℕ} (x : Fin d → ℝ) where
  count : ℕ
  center : ℕ → (Fin d → ℝ)
  radius : ℕ → ℝ
  radius_pos : ∀ i < count, 0 < radius i
  hole : ∀ i < count, ‖x-center i‖ < radius i
  nested : ∀ i, i+1 < count → ‖center (i+1)-center i‖ + 2*radius (i+1) ≤ radius i

/-- SV-14.4 / Lemma 13.3. Arbitrarily large dense blocks of shrinking nested
successful annuli yield simultaneous balanced *first* exits, in any given
neighborhood and before any positive initial durations. The only metric input
is inverse Hölder control on the compact germ images. The scale labels and
individual radius comparability of the blueprint are unnecessary once its
explicit innermost boundary margin and shrinking outer cubes are available. -/
theorem balanced_annuli_for_germs {d : ℕ} {D E : ExtMetric (Fin d → ℝ)}
    {x : Fin d → ℝ} (PD : ArcLengthGerm D x) (PE : ArcLengthGerm E x)
    (κ αD αE cD cE CD CE : ℝ)
    (hκ : 0 < κ) (hαD : 0 < αD) (hαE : 0 < αE)
    (hcD : 0 < cD) (hcE : 0 < cE) (hCD : 0 < CD) (hCE : 0 < CE)
    (hholderD : ∀ t ∈ Icc (0 : ℝ) PD.duration,
      ‖PD.curve t-x‖ ≤ CD * (D (x, PD.curve t)).toReal ^ αD)
    (hholderE : ∀ t ∈ Icc (0 : ℝ) PE.duration,
      ‖PE.curve t-x‖ ≤ CE * (E (x, PE.curve t)).toReal ^ αE)
    (successful : (Fin d → ℝ) → ℝ → Prop) (blocks : ℕ → NestedAnnularBlock x)
    (hdensity : ∀ n₀ : ℕ, ∃ n ≥ n₀, κ * n ≤ (blocks n).count ∧
      ∀ i < (blocks n).count, successful ((blocks n).center i) ((blocks n).radius i))
    (hmarginD : ∀ n, 0 < (blocks n).count → ∀ y : Fin d → ℝ,
      ‖y-(blocks n).center ((blocks n).count-1)‖ = (blocks n).radius ((blocks n).count-1) →
      cD * (2 : ℝ)^(-2*(n : ℝ)) ≤ ‖y-x‖)
    (hmarginE : ∀ n, 0 < (blocks n).count → ∀ y : Fin d → ℝ,
      ‖y-(blocks n).center ((blocks n).count-1)‖ = (blocks n).radius ((blocks n).count-1) →
      cE * (2 : ℝ)^(-2*(n : ℝ)) ≤ ‖y-x‖)
    (hshrink : ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i < (blocks n).count,
      ∀ y : Fin d → ℝ, ‖y-(blocks n).center i‖ ≤ 2*(blocks n).radius i → ‖y-x‖ < ε) :
    ∀ ρ > (0 : ℝ), ∀ δD > (0 : ℝ), ∀ δE > (0 : ℝ),
      ∃ z : Fin d → ℝ, ∃ r : ℝ, 0 < r ∧
        testBand z r ⊆ {y | ‖y-x‖ < ρ} ∧ successful z r ∧
        ∃ eD : GermAnnulusExits PD z r, ∃ eE : GermAnnulusExits PE z r,
          eD.outerExit.time < δD ∧ eE.outerExit.time < δE ∧
          balanceTheta κ αD * eD.outerExit.time ≤ eD.innerExit.time ∧
          balanceTheta κ αE * eE.outerExit.time ≤ eE.innerExit.time := by
  classical
  intro ρ hρ δD hδD δE hδE
  obtain ⟨tD, htD, hneqD⟩ := PD.exists_initial_displacement hδD
  obtain ⟨tE, htE, hneqE⟩ := PE.exists_initial_displacement hδE
  have hnormD : 0 < ‖PD.curve tD-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneqD)
  have hnormE : 0 < ‖PE.curve tE-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneqE)
  let ε := min ρ (min ‖PD.curve tD-x‖ ‖PE.curve tE-x‖)
  have hε : 0 < ε := lt_min hρ (lt_min hnormD hnormE)
  obtain ⟨nS, hnS⟩ := hshrink ε hε
  obtain ⟨nB, hnB⟩ := exists_common_balanced_index κ αD αE cD cE CD CE
    PD.duration PE.duration hκ hαD hαE hcD hcE hCD hCE PD.duration_pos PE.duration_pos
  obtain ⟨n, hn, hcount, hsuccess⟩ := hdensity (max 1 (max nS nB))
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnS' : nS ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnB' : nB ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let B := blocks n
  have hNpos : 0 < B.count := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hR : (0 : ℝ) < (B.count : ℝ) := (mul_pos hκ hnR).trans_le hcount
    exact_mod_cast hR
  have hcrossD : ∀ i : Fin B.count, ∃ e : GermAnnulusExits PD (B.center i) (B.radius i),
      e.outerExit.time < tD := by
    intro i
    apply exists_germAnnulusExits PD (B.radius_pos i i.isLt) htD.1
      (htD.2.trans (min_le_right _ _)) (B.hole i i.isLt)
    by_contra h
    have hεD : ε ≤ ‖PD.curve tD-x‖ := (min_le_right _ _).trans (min_le_left _ _)
    have := hnS n hnS' i i.isLt (PD.curve tD) (le_of_not_gt h)
    linarith
  have hcrossE : ∀ i : Fin B.count, ∃ e : GermAnnulusExits PE (B.center i) (B.radius i),
      e.outerExit.time < tE := by
    intro i
    apply exists_germAnnulusExits PE (B.radius_pos i i.isLt) htE.1
      (htE.2.trans (min_le_right _ _)) (B.hole i i.isLt)
    by_contra h
    have hεE : ε ≤ ‖PE.curve tE-x‖ := (min_le_right _ _).trans (min_le_right _ _)
    have := hnS n hnS' i i.isLt (PE.curve tE) (le_of_not_gt h)
    linarith
  choose eD heD using hcrossD
  choose eE heE using hcrossE
  let aD : ℕ → ℝ := fun i => if hi : i < B.count then (eD ⟨i, hi⟩).outerExit.time else 0
  let bD : ℕ → ℝ := fun i => if hi : i < B.count then (eD ⟨i, hi⟩).innerExit.time else 0
  let aE : ℕ → ℝ := fun i => if hi : i < B.count then (eE ⟨i, hi⟩).outerExit.time else 0
  let bE : ℕ → ℝ := fun i => if hi : i < B.count then (eE ⟨i, hi⟩).innerExit.time else 0
  have haD : ∀ i (hi : i < B.count), aD i = (eD ⟨i, hi⟩).outerExit.time :=
    fun i hi => dite_eq_left hi
  have hbD : ∀ i (hi : i < B.count), bD i = (eD ⟨i, hi⟩).innerExit.time :=
    fun i hi => dite_eq_left hi
  have haE : ∀ i (hi : i < B.count), aE i = (eE ⟨i, hi⟩).outerExit.time :=
    fun i hi => dite_eq_left hi
  have hbE : ∀ i (hi : i < B.count), bE i = (eE ⟨i, hi⟩).innerExit.time :=
    fun i hi => dite_eq_left hi
  have hDtimes : ∀ i < B.count, 0 < bD i ∧ bD i ≤ aD i ∧ aD i ≤ PD.duration := by
    intro i hi
    rw [haD i hi, hbD i hi]
    exact ⟨(eD ⟨i,hi⟩).innerExit.positive, (eD ⟨i,hi⟩).ordered,
      (eD ⟨i,hi⟩).outerExit.before_end.le⟩
  have hEtimes : ∀ i < B.count, 0 < bE i ∧ bE i ≤ aE i ∧ aE i ≤ PE.duration := by
    intro i hi
    rw [haE i hi, hbE i hi]
    exact ⟨(eE ⟨i,hi⟩).innerExit.positive, (eE ⟨i,hi⟩).ordered,
      (eE ⟨i,hi⟩).outerExit.before_end.le⟩
  have hDnest : ∀ i, i+1 < B.count → aD (i+1) ≤ bD i := by
    intro i hi
    rw [haD (i+1) hi, hbD i (by omega)]
    exact nested_exit_order (eD ⟨i, by omega⟩) (eD ⟨i+1, hi⟩) (B.nested i hi)
  have hEnest : ∀ i, i+1 < B.count → aE (i+1) ≤ bE i := by
    intro i hi
    rw [haE (i+1) hi, hbE i (by omega)]
    exact nested_exit_order (eE ⟨i, by omega⟩) (eE ⟨i+1, hi⟩) (B.nested i hi)
  have hlast : B.count-1 < B.count := by omega
  have hDlower : (cD * (2 : ℝ)^(-2*(n : ℝ))/CD)^(1/αD) ≤ bD (B.count-1) := by
    rw [hbD _ hlast]
    exact inner_exit_lower_bound (eD ⟨_, hlast⟩) hαD hCD hcD hholderD (hmarginD n hNpos)
  have hElower : (cE * (2 : ℝ)^(-2*(n : ℝ))/CE)^(1/αE) ≤ bE (B.count-1) := by
    rw [hbE _ hlast]
    exact inner_exit_lower_bound (eE ⟨_, hlast⟩) hαE hCE hcE hholderE (hmarginE n hNpos)
  obtain ⟨i, hiD, hiE⟩ := hnB n hnB' B.count aD bD aE bE hcount
    hDtimes hEtimes hDnest hEnest hDlower hElower
  rw [haD i i.isLt, hbD i i.isLt] at hiD
  rw [haE i i.isLt, hbE i i.isLt] at hiE
  refine ⟨B.center i, B.radius i, B.radius_pos i i.isLt, ?_, hsuccess i i.isLt,
    eD i, eE i, (heD i).trans_le (htD.2.trans (min_le_left _ _)),
    (heE i).trans_le (htE.2.trans (min_le_left _ _)), hiD, hiE⟩
  intro y hy
  exact (hnS n hnS' i i.isLt y hy.2).trans_le (min_le_left _ _)

/-- Reparametrize the actual last-inner/first-outer subinterval as the shared
`RectArm`. Every arm contact is retained at its original germ parameter,
so the reverse-prefix and forward-geodesic bounds use the same elapsed time. -/
theorem balanced_exits_exists_trimmedArm {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x z : Fin d → ℝ} {r θ : ℝ} {P : ArcLengthGerm D x}
    (e : GermAnnulusExits P z r) (hr : 0 < r) (hθ : 0 < θ)
    (hhole : ‖x-z‖ < r) (hbalance : θ * e.outerExit.time ≤ e.innerExit.time) :
    ∃ l : ℝ, ∃ arm : RectArm D z r,
      0 ≤ l ∧ l < e.outerExit.time ∧
      arm.duration = e.outerExit.time-l ∧
      (∀ t : ℝ, arm.curve t = P.curve (t+l)) ∧
      (∀ t ∈ Icc (0 : ℝ) e.outerExit.time, ‖P.curve t-z‖ = r → t ≤ l) ∧
      D.len arm.curve 0 arm.duration = ENNReal.ofReal (e.outerExit.time-l) ∧
      (∀ t ∈ Icc (0 : ℝ) arm.duration,
        e.innerExit.time ≤ t+l ∧ e.outerExit.time ≤ (t+l)/θ ∧
        D.len arm.curve 0 arm.duration ≤ ENNReal.ofReal ((t+l)/θ)) := by
  obtain ⟨l, hl, hla, hhit, hband, hlast, hlen, hcontact⟩ :=
    balanced_exits_trim_and_contact e hr hθ hhole hbalance
  have hmap : MapsTo (fun t : ℝ => t+l) (Icc (0 : ℝ) (e.outerExit.time-l))
      (Icc l e.outerExit.time) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmapT : MapsTo (fun t : ℝ => t+l) (Icc (0 : ℝ) (e.outerExit.time-l))
      (Icc (0 : ℝ) P.duration) :=
    fun t ht => Icc_subset_Icc hl.1 e.outerExit.before_end.le (hmap ht)
  have hshift : D.len (fun t => P.curve (t+l)) 0 (e.outerExit.time-l) =
      D.len P.curve l e.outerExit.time := by
    apply curveLength_comp_of_monotoneOn (D.pt ∘ P.curve)
      (φ := fun t : ℝ => t+l) (fun s _ t _ hst => by dsimp; linarith)
    simp only [image_add_const_Icc, zero_add, sub_add_cancel]
  let arm : RectArm D z r := {
    duration := e.outerExit.time-l
    duration_pos := sub_pos.mpr hla
    curve := fun t => P.curve (t+l)
    metric_curve := ⟨(sub_pos.mpr hla).le,
      P.metric_continuous.comp (continuous_id.add continuous_const).continuousOn hmapT⟩
    euclidean_continuous :=
      P.euclidean_continuous.comp (continuous_id.add continuous_const).continuousOn hmapT
    contained := fun t ht => hband (t+l) (hmap ht)
    inner := by simpa only [zero_add] using hhit
    outer := by simpa only [sub_add_cancel] using e.outerExit.hit
    finite_length := by rw [hshift, hlen]; exact ENNReal.ofReal_lt_top }
  refine ⟨l, arm, hl.1, hla, rfl, fun _ => rfl, hlast, hshift.trans hlen, ?_⟩
  intro t ht
  obtain ⟨hb, ha, hcost⟩ := hcontact (t+l) (hmap ht)
  exact ⟨hb, ha, hshift ▸ hcost⟩

#print axioms balanced_annuli_for_germs
#print axioms balanced_exits_trim_and_contact
#print axioms balanced_exits_exists_trimmedArm

end PositiveQMetric.S14
