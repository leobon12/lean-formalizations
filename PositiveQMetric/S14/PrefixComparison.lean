import PositiveQMetric.S14.BalancedAnnuli
import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.S13.Geodesics

/-!
# The deterministic prefix comparison

SV-14.5, Proposition 13.4 and (13.3), paper text lines 2878–2900
(PDF p. 54). The initial seed is constructed using only a D-germ.
Subsequent extensions use the actual trimmed arms of SV-14.4. The
coincident-prefix case uses the terminal germ of a short out-and-back loop.
No all-point finiteness or comparison premise is imposed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- Actual connector paths, with their literal working-annulus constraint. -/
def ActualConnector {d : ℕ} (E : ExtMetric (Fin d → ℝ))
    (z : Fin d → ℝ) (r : ℝ) (u v : Fin d → ℝ) (cost : ℝ≥0∞) : Prop :=
  ∃ (σ : ℝ → (Fin d → ℝ)) (a b : ℝ), E.IsCurve σ a b ∧
    σ a = u ∧ σ b = v ∧ MapsTo σ (Icc a b) (workingAnnulus z r) ∧
    E.len σ a b ≤ cost

theorem ActualConnector.distance_le {d : ℕ} {E : ExtMetric (Fin d → ℝ)}
    {z u v : Fin d → ℝ} {r : ℝ} {cost : ℝ≥0∞}
    (h : ActualConnector E z r u v cost) : E (u,v) ≤ cost := by
  obtain ⟨σ,a,b,hσ,h0,h1,_,hcost⟩ := h
  simpa only [h0,h1] using (E.le_len σ hσ.1).trans hcost

/-- The exact finite-component geodesic interface: a positive finite pair
admits an ambient-continuous germ on its distance interval. This interface
is supplied, for example, by the proved `S13.exists_unit_geodesic`. -/
def FiniteGeodesics {d : ℕ} (D : ExtMetric (Fin d → ℝ)) : Prop :=
  ∀ x y, x ≠ y → D (x,y) < ∞ →
    ∃ P : ArcLengthGerm D x, P.duration = (D (x,y)).toReal ∧ P.curve P.duration = y

/-- Direct reuse of the proved finite-component geodesic theorem, without
assuming all-point finite distance. This is the canonical/strong-metric
geodesic adapter used at the source-facing application of Proposition 13.4. -/
theorem finiteGeodesics_of_bounded_balls {d : ℕ} (D : LSCMetric (Fin d → ℝ))
    (hL : D.toExtMetric.IsLength)
    (hballs : ∀ x (B : ℝ≥0∞), B < ∞ → Bornology.IsBounded {y | D (x,y) ≤ B}) :
    FiniteGeodesics D.toExtMetric := by
  intro x y hxy hfin
  obtain ⟨γ,h0,h1,hcont,hdist⟩ := S13.exists_unit_geodesic D hL hballs hfin
  have hpos : 0 < (D (x,y)).toReal := ENNReal.toReal_pos
    (fun hz => hxy ((D.toExtMetric.eq_zero_iff x y).mp hz)) hfin.ne
  have hunitdist : ∀ s ∈ Icc (0 : ℝ) (D (x,y)).toReal,
      ∀ t ∈ Icc (0 : ℝ) (D (x,y)).toReal,
        edist (D.toExtMetric.pt (γ s)) (D.toExtMetric.pt (γ t)) = edist s t := by
    intro s hs t ht
    change D (γ s,γ t) = edist s t
    rw [hdist s hs t ht,edist_dist,Real.dist_eq]
  obtain ⟨hgeodesic,hunit⟩ := isGeodesicCurve_of_edist_eq hpos.le hunitdist
  let P : ArcLengthGerm D.toExtMetric x := {
    duration := (D (x,y)).toReal
    duration_pos := hpos
    curve := γ
    start := h0
    metric_continuous := hgeodesic.2.1
    euclidean_continuous := hcont
    arclength := fun s hs t ht _ => curveLength_of_hasUnitSpeedOn hunit hs ht }
  exact ⟨P,rfl,h1⟩

/-- A forward restriction preserves actual arclength. -/
def ArcLengthGerm.forward {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x : Fin d → ℝ} (P : ArcLengthGerm D x) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) P.duration) : ArcLengthGerm D (P.curve t) where
  duration := P.duration-t
  duration_pos := sub_pos.mpr ht.2
  curve := fun s => P.curve (s+t)
  start := by simp
  metric_continuous := P.metric_continuous.comp
    (continuous_id.add continuous_const).continuousOn (by
      intro s hs; constructor <;> linarith [hs.1,hs.2,ht.1])
  euclidean_continuous := P.euclidean_continuous.comp
    (continuous_id.add continuous_const).continuousOn (by
      intro s hs; constructor <;> linarith [hs.1,hs.2,ht.1])
  arclength := by
    intro s hs u hu hsu
    have hshift : D.len (fun v => P.curve (v+t)) s u = D.len P.curve (s+t) (u+t) :=
      curveLength_comp_of_continuousOn_monotoneOn (D.pt ∘ P.curve) hsu
        (continuous_id.add continuous_const).continuousOn (fun _ _ _ _ h => by linarith)
    rw [hshift,P.arclength (s+t) (by constructor <;> linarith [hs.1,hs.2,ht.1])
      (u+t) (by constructor <;> linarith [hu.1,hu.2,ht.1]) (by linarith)]
    congr 1
    ring

/-- Reversing an arclength germ preserves its arclength parameter. -/
def ArcLengthGerm.reverse {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x : Fin d → ℝ} (P : ArcLengthGerm D x) :
    ArcLengthGerm D (P.curve P.duration) where
  duration := P.duration
  duration_pos := P.duration_pos
  curve := fun s => P.curve (P.duration-s)
  start := by simp
  metric_continuous := P.metric_continuous.comp
    (continuous_const.sub continuous_id).continuousOn (by
      intro s hs; constructor <;> linarith [hs.1,hs.2])
  euclidean_continuous := P.euclidean_continuous.comp
    (continuous_const.sub continuous_id).continuousOn (by
      intro s hs; constructor <;> linarith [hs.1,hs.2])
  arclength := by
    intro s hs u hu hsu
    have hreverse : D.len (fun v => P.curve (P.duration-v)) s u =
        D.len P.curve (P.duration-u) (P.duration-s) :=
      curveLength_comp_of_continuousOn_antitoneOn (D.pt ∘ P.curve) hsu
        (continuous_const.sub continuous_id).continuousOn (fun _ _ _ _ h => by linarith)
    rw [hreverse,P.arclength (P.duration-u) (by constructor <;> linarith [hu.1,hu.2])
      (P.duration-s) (by constructor <;> linarith [hs.1,hs.2]) (by linarith)]
    congr 1
    ring

/-- A positive initial restriction of a germ. -/
def ArcLengthGerm.initial {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {x : Fin d → ℝ} (P : ArcLengthGerm D x) {u : ℝ}
    (hu : 0 < u) (huP : u ≤ P.duration) : ArcLengthGerm D x where
  duration := u
  duration_pos := hu
  curve := P.curve
  start := P.start
  metric_continuous := P.metric_continuous.mono (Icc_subset_Icc le_rfl huP)
  euclidean_continuous := P.euclidean_continuous.mono (Icc_subset_Icc le_rfl huP)
  arclength := fun s hs t ht hst => P.arclength s
    (Icc_subset_Icc le_rfl huP hs) t (Icc_subset_Icc le_rfl huP ht) hst

/-- Reverse a finite geodesic prefix. If its endpoints coincide, the returned
germ is the terminal reversal of an out-and-back loop of length at most `b`.
The bound records the length of the prefix retained at every possible contact. -/
theorem affordable_reverse_germ {d : ℕ} {E : ExtMetric (Fin d → ℝ)}
    (hgeo : FiniteGeodesics E) {q w : Fin d → ℝ} (hq : E.Nonsingular q)
    {b : ℝ} (hb : 0 < b) (hqw : E (q,w) ≤ ENNReal.ofReal b) :
    ∃ p : ℝ, 0 < p ∧ p ≤ b ∧
      ∃ P : ArcLengthGerm E w, P.duration ≤ p ∧
        ∀ s ∈ Icc (0 : ℝ) P.duration, E (q,P.curve s) ≤ ENNReal.ofReal (p-s) := by
  by_cases hne : q = w
  · subst w
    obtain ⟨v,hvq,hfin⟩ := hq
    obtain ⟨P,hP,_⟩ := hgeo q v hvq.symm hfin
    let u := min P.duration (b/2)
    have hu : 0 < u := lt_min P.duration_pos (by linarith)
    refine ⟨2*u,by positivity,by dsimp [u]; linarith [min_le_right P.duration (b/2)],
      P.initial hu (min_le_left _ _),by dsimp [ArcLengthGerm.initial]; linarith,?_⟩
    intro s hs
    have hdist := (P.initial hu (min_le_left _ _)).metric_displacement_le hs
    exact hdist.trans (ENNReal.ofReal_le_ofReal (by
      have hsu : s ≤ u := hs.2; linarith))
  · have hfin : E (q,w) < ∞ := hqw.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨P,hP,hend⟩ := hgeo q w hne hfin
    have hbound : P.duration ≤ b := by
      rw [hP]
      simpa only [ENNReal.toReal_ofReal hb.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hqw
    rw [← hend]
    refine ⟨P.duration,P.duration_pos,hbound,P.reverse,le_rfl,?_⟩
    intro s hs
    have hdist := P.metric_displacement_le
      (show P.duration-s ∈ Icc (0 : ℝ) P.duration from
        ⟨by have hs0 : 0 ≤ s := hs.1; have hsT : s ≤ P.duration := hs.2; linarith,
          by have hs0 : 0 ≤ s := hs.1; linarith⟩)
    exact hdist

/-- Literal shrinking dense blocks around one point; these are the geometric
hypotheses of SV-14.4, with one common inner-boundary margin. -/
structure SuccessfulAnnularBlocks {d : ℕ}
    (successful : (Fin d → ℝ) → ℝ → Prop) (κ : ℝ) (x : Fin d → ℝ) where
  margin : ℝ
  margin_pos : 0 < margin
  blocks : ℕ → NestedAnnularBlock x
  density : ∀ n₀ : ℕ, ∃ n ≥ n₀, κ * n ≤ (blocks n).count ∧
    ∀ i < (blocks n).count, successful ((blocks n).center i) ((blocks n).radius i)
  boundary_margin : ∀ n, 0 < (blocks n).count → ∀ y : Fin d → ℝ,
    ‖y-(blocks n).center ((blocks n).count-1)‖ = (blocks n).radius ((blocks n).count-1) →
      margin * (2 : ℝ)^(-2*(n : ℝ)) ≤ ‖y-x‖
  shrink : ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i < (blocks n).count,
    ∀ y : Fin d → ℝ, ‖y-(blocks n).center i‖ ≤ 2*(blocks n).radius i → ‖y-x‖ < ε

/-- A single D-germ encounters arbitrarily small successful annuli. This
uses only the original block geometry, before any finite E-access is known. -/
theorem SuccessfulAnnularBlocks.single_germ {d : ℕ} [Nonempty (Fin d)]
    {D : ExtMetric (Fin d → ℝ)} {successful : (Fin d → ℝ) → ℝ → Prop}
    {κ C : ℝ} {x : Fin d → ℝ} (B : SuccessfulAnnularBlocks successful κ x)
    (hκ : 0 < κ) (hC : 0 ≤ C) (P : ArcLengthGerm D x)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ z r, 0 < r ∧ ‖x-z‖ < r ∧ successful z r ∧
      ‖x-z‖ + C*r < ρ ∧
      ∃ e : GermAnnulusExits P z r, e.outerExit.time < δ := by
  obtain ⟨t,ht,hneq⟩ := P.exists_initial_displacement hδ
  have hnorm : 0 < ‖P.curve t-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
  let ε := min (ρ/(C+2)) ‖P.curve t-x‖
  have hε : 0 < ε := lt_min (div_pos hρ (by linarith)) hnorm
  obtain ⟨n₀,hn₀⟩ := B.shrink ε hε
  obtain ⟨n,hn,hcount,hsuccess⟩ := B.density (max 1 n₀)
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn₀' : n₀ ≤ n := (le_max_right _ _).trans hn
  have hN : 0 < (B.blocks n).count := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hNR := (mul_pos hκ hnR).trans_le hcount
    exact_mod_cast hNR
  let z := (B.blocks n).center 0
  let r := (B.blocks n).radius 0
  have hi : 0 < (B.blocks n).count := hN
  have hr : 0 < r := (B.blocks n).radius_pos 0 hi
  have hhole : ‖x-z‖ < r := (B.blocks n).hole 0 hi
  let v : Fin d → ℝ := z + fun _ => 2*r
  have hv : ‖v-z‖ = 2*r := by
    simp only [v,add_sub_cancel_left,pi_norm_const,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*r)]
  have hvx : ‖v-x‖ < ε := hn₀ n hn₀' 0 hi v hv.le
  have hrε : r < ε := by
    have htri := norm_sub_le_norm_sub_add_norm_sub v x z
    rw [hv] at htri
    linarith
  have hnear : ‖x-z‖ + C*r < ρ := by
    have hbound : (C+2)*r < ρ :=
      by have h := (lt_div_iff₀ (by linarith : 0 < C+2)).mp (hrε.trans_le (min_le_left _ _)); nlinarith
    nlinarith
  have hout : 2*r < ‖P.curve t-z‖ := by
    by_contra h
    have := hn₀ n hn₀' 0 hi (P.curve t) (le_of_not_gt h)
    exact (not_lt_of_ge (min_le_right _ _)) this
  obtain ⟨e,he⟩ := exists_germAnnulusExits P hr ht.1
    (ht.2.trans (min_le_right _ _)) hhole hout
  exact ⟨z,r,hr,hhole,hsuccess 0 hi,hnear,e,
    he.trans_le (ht.2.trans (min_le_left _ _))⟩

/-- The balanced first-exit conclusion of the checked SV-14.4 theorem,
including the strict hole condition already present in its block hypotheses. -/
theorem SuccessfulAnnularBlocks.paired_germs {d : ℕ}
    {D E : ExtMetric (Fin d → ℝ)} {successful : (Fin d → ℝ) → ℝ → Prop}
    {κ αD αE : ℝ} {x : Fin d → ℝ} (B : SuccessfulAnnularBlocks successful κ x)
    (hκ : 0 < κ) (hαD : 0 < αD) (hαE : 0 < αE)
    (PD : ArcLengthGerm D x) (PE : ArcLengthGerm E x)
    (CD CE : ℝ) (hCD : 0 < CD) (hCE : 0 < CE)
    (hD : ∀ t ∈ Icc (0 : ℝ) PD.duration,
      ‖PD.curve t-x‖ ≤ CD * (D (x,PD.curve t)).toReal ^ αD)
    (hE : ∀ t ∈ Icc (0 : ℝ) PE.duration,
      ‖PE.curve t-x‖ ≤ CE * (E (x,PE.curve t)).toReal ^ αE) :
    ∃ z r, 0 < r ∧ ‖x-z‖ < r ∧ successful z r ∧
      ∃ eD : GermAnnulusExits PD z r, ∃ eE : GermAnnulusExits PE z r,
        balanceTheta κ αD * eD.outerExit.time ≤ eD.innerExit.time ∧
        balanceTheta κ αE * eE.outerExit.time ≤ eE.innerExit.time := by
  obtain ⟨z,r,hr,_,hs,eD,eE,_,_,hD',hE'⟩ := balanced_annuli_for_germs PD PE
    κ αD αE B.margin B.margin CD CE hκ hαD hαE B.margin_pos B.margin_pos hCD hCE
    hD hE successful B.blocks B.density B.boundary_margin B.boundary_margin B.shrink
    1 zero_lt_one PD.duration PD.duration_pos PE.duration PE.duration_pos
  have hhole := eD.innerExit.before 0 ⟨le_rfl,eD.innerExit.positive⟩
  rw [PD.start] at hhole
  exact ⟨z,r,hr,hhole,hs,eD,eE,hD',hE'⟩

/-- The literal all-arm connector hypothesis (13.3). Contacts lie on the
actual arms, and the connector is a path in the fixed working annulus. -/
def MixedArmConnectors {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    (successful : (Fin d → ℝ) → ℝ → Prop) (ε A : ℝ) : Prop :=
  ∀ z r, successful z r → ∀ AD : RectArm D z r, ∀ AE : RectArm E z r,
    ∃ u ∈ Icc (0 : ℝ) AD.duration, ∃ v ∈ Icc (0 : ℝ) AE.duration,
      ActualConnector E z r (AE.curve v) (AD.curve u)
        (ENNReal.ofReal ε * E.len AE.curve 0 AE.duration +
          ENNReal.ofReal A * D.len AD.curve 0 AD.duration)

/-- The separate nonsingular-seed hypothesis of Proposition 13.4. -/
def ArmSeeds {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    (successful : (Fin d → ℝ) → ℝ → Prop) (A C : ℝ) : Prop :=
  ∀ z r, successful z r → ∀ AD : RectArm D z r,
    ∃ q, E.Nonsingular q ∧ ‖q-z‖ ≤ C*r ∧
      ∃ u ∈ Icc (0 : ℝ) AD.duration,
        ActualConnector E z r q (AD.curve u)
          (ENNReal.ofReal A * D.len AD.curve 0 AD.duration)

/-- The numerical strict saving at a mixed contact. -/
theorem prefix_strict_saving {A ε θD θE t η p s Δ : ℝ}
    (_hθD : 0 < θD) (hθE : 0 < θE) (hε : ε < θE)
    (hs : 0 < s) (hp : p ≤ (A/θD)*t+η) :
    (p-s) + ε*(s/θE) + A*(Δ/θD) < (A/θD)*(t+Δ)+η := by
  have hsave : ε*(s/θE) < s := by
    have h := mul_lt_mul_of_pos_right hε (div_pos hs hθE)
    have heq : θE*(s/θE) = s := by field_simp
    rwa [heq] at h
  have heq : A*(Δ/θD) = (A/θD)*Δ := by ring
  rw [heq]
  nlinarith

/-- Initial E-access is produced from a D-only annulus. All contacts retain
 their original positive D-time, while the nonsingular seeds approach `x`. -/
theorem initial_seed_access {d : ℕ} [Nonempty (Fin d)]
    {D E : ExtMetric (Fin d → ℝ)} {successful : (Fin d → ℝ) → ℝ → Prop}
    {κ A C : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hseed : ArmSeeds D E successful A C) {x : Fin d → ℝ}
    (B : SuccessfulAnnularBlocks successful κ x) (P : ArcLengthGerm D x)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ q, E.Nonsingular q ∧ ‖q-x‖ < ρ ∧
      ∃ t ∈ Ioo (0 : ℝ) (min δ P.duration),
        E (q,P.curve t) ≤ ENNReal.ofReal (A*δ) := by
  obtain ⟨z,r,hr,hhole,hsuccess,hnear,e,heδ⟩ := B.single_germ hκ hC P hρ hδ
  let θ := e.innerExit.time/e.outerExit.time
  have hθ : 0 < θ := div_pos e.innerExit.positive e.outerExit.positive
  have hbalance : θ * e.outerExit.time ≤ e.innerExit.time := by
    dsimp [θ]
    rw [div_mul_cancel₀ _ e.outerExit.positive.ne']
  obtain ⟨l,AD,hl,hla,hT,hcurve,_,hlen,hcontact⟩ :=
    balanced_exits_exists_trimmedArm e hr hθ hhole hbalance
  obtain ⟨q,hq,hqz,u,hu,hconn⟩ := hseed z r hsuccess AD
  have hqnear : ‖q-x‖ < ρ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub q z x
    rw [norm_sub_rev z x] at htri
    linarith
  have hupos : 0 < u+l := e.innerExit.positive.trans_le (hcontact u hu).1
  have hule : u+l ≤ e.outerExit.time := by rw [hT] at hu; linarith [hu.2]
  have huδ : u+l < δ := hule.trans_lt heδ
  have huP : u+l < P.duration := hule.trans_lt e.outerExit.before_end
  have hlength : D.len AD.curve 0 AD.duration ≤ ENNReal.ofReal δ := by
    rw [hlen]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨q,hq,hqnear,u+l,⟨hupos,lt_min huδ huP⟩,?_⟩
  have hd := hconn.distance_le
  rw [hcurve u] at hd
  calc E (q,P.curve (u+l)) ≤ ENNReal.ofReal A * D.len AD.curve 0 AD.duration := hd
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal δ := mul_le_mul' le_rfl hlength
    _ = ENNReal.ofReal (A*δ) := (ENNReal.ofReal_mul hA).symm

/-- The prefix router on a fixed D-germ after one nonsingular seed has been
reached. Balanced annuli are precisely the output of SV-14.4; they are not
an extension or comparison hypothesis. -/
theorem prefix_reaches_endpoint {d : ℕ}
    {D E : ExtMetric (Fin d → ℝ)} {successful : (Fin d → ℝ) → ℝ → Prop}
    {A ε θD θE : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
    (hθD : 0 < θD) (hθE : 0 < θE) (hεθ : ε < θE)
    (hE : LowerSemicontinuous E.dist) (hgeo : FiniteGeodesics E)
    (hmixed : MixedArmConnectors D E successful ε A)
    (hsmall : ∀ x, ∀ PD : ArcLengthGerm D x, ∀ PE : ArcLengthGerm E x,
      ∃ z r, 0 < r ∧ ‖x-z‖ < r ∧ successful z r ∧
        ∃ eD : GermAnnulusExits PD z r, ∃ eE : GermAnnulusExits PE z r,
          θD * eD.outerExit.time ≤ eD.innerExit.time ∧
          θE * eE.outerExit.time ≤ eE.innerExit.time)
    {x q : Fin d → ℝ} (Γ : ArcLengthGerm D x) (hq : E.Nonsingular q)
    {t₀ η : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) Γ.duration)
    (hη : 0 < η) (hinit : E (q,Γ.curve t₀) ≤ ENNReal.ofReal η) :
    E (q,Γ.curve Γ.duration) ≤ ENNReal.ofReal ((A/θD)*Γ.duration+η) := by
  let K := A/θD
  have hK : 0 < K := div_pos hA hθD
  let T : Set ℝ := {t | t ∈ Icc t₀ Γ.duration ∧
    E (q,Γ.curve t) ≤ ENNReal.ofReal (K*t+η)}
  have hmap : ContinuousOn
      (fun t : ℝ => ((q,Γ.curve t),ENNReal.ofReal (K*t+η))) (Icc t₀ Γ.duration) :=
    (continuousOn_const.prodMk (Γ.euclidean_continuous.mono
      (Icc_subset_Icc ht₀.1 le_rfl))).prodMk
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id |>.add
          continuous_const)).continuousOn
  have hclosed : IsClosed T :=
    hmap.preimage_isClosed_of_isClosed isClosed_Icc hE.isClosed_epigraph
  have hne : T.Nonempty := by
    refine ⟨t₀,⟨⟨le_rfl,ht₀.2⟩,hinit.trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
    nlinarith [mul_nonneg hK.le ht₀.1]
  have hcompact : IsCompact T := isCompact_Icc.of_isClosed_subset hclosed
    (fun _ h => h.1)
  obtain ⟨t,ht,htmax⟩ := hcompact.exists_isGreatest hne
  have ht0 : 0 ≤ t := ht₀.1.trans ht.1.1
  have htL : t = Γ.duration := by
    by_contra hneq
    have htlt : t < Γ.duration := lt_of_le_of_ne ht.1.2 hneq
    let PD := Γ.forward ⟨ht0,htlt⟩
    have hb : 0 < K*t+η := add_pos_of_nonneg_of_pos (mul_nonneg hK.le ht0) hη
    obtain ⟨p,hp0,hp,PE,hPEp,hprefix⟩ := affordable_reverse_germ hgeo hq hb ht.2
    obtain ⟨z,r,hr,hhole,hsuccess,eD,eE,hbalD,hbalE⟩ := hsmall (Γ.curve t) PD PE
    obtain ⟨lD,AD,hlD,hlaD,hTD,hcurveD,_,_,hcontactD⟩ :=
      balanced_exits_exists_trimmedArm eD hr hθD hhole hbalD
    obtain ⟨lE,AE,hlE,hlaE,hTE,hcurveE,_,_,hcontactE⟩ :=
      balanced_exits_exists_trimmedArm eE hr hθE hhole hbalE
    obtain ⟨u,hu,v,hv,hconn⟩ := hmixed z r hsuccess AD AE
    let Δ := u+lD
    let s := v+lE
    have hΔpos : 0 < Δ := eD.innerExit.positive.trans_le (hcontactD u hu).1
    have hspos : 0 < s := eE.innerExit.positive.trans_le (hcontactE v hv).1
    have hΔle : Δ ≤ eD.outerExit.time := by dsimp [Δ]; rw [hTD] at hu; linarith [hu.2]
    have hsle : s ≤ eE.outerExit.time := by dsimp [s]; rw [hTE] at hv; linarith [hv.2]
    have hΔT : Δ < Γ.duration-t := hΔle.trans_lt eD.outerExit.before_end
    have hsPE : s ≤ PE.duration := hsle.trans eE.outerExit.before_end.le
    have hps : 0 ≤ p-s := by linarith
    have ht' : t+Δ ∈ Icc t₀ Γ.duration := ⟨by linarith [ht.1.1],by linarith⟩
    have hlenD := (hcontactD u hu).2.2
    have hlenE := (hcontactE v hv).2.2
    have hdist : E (PE.curve s,Γ.curve (t+Δ)) ≤
        ENNReal.ofReal ε * E.len AE.curve 0 AE.duration +
          ENNReal.ofReal A * D.len AD.curve 0 AD.duration := by
      have h := hconn.distance_le
      rw [hcurveE v,hcurveD u] at h
      change E (PE.curve s,Γ.curve (Δ+t)) ≤ _ at h
      simpa only [add_comm Δ t] using h
    have hsave := prefix_strict_saving hθD hθE hεθ hspos hp (Δ := Δ)
    have hnew : E (q,Γ.curve (t+Δ)) ≤ ENNReal.ofReal (K*(t+Δ)+η) := by
      calc E (q,Γ.curve (t+Δ))
          ≤ E (q,PE.curve s) + E (PE.curve s,Γ.curve (t+Δ)) := E.triangle _ _ _
        _ ≤ ENNReal.ofReal (p-s) +
            (ENNReal.ofReal ε * E.len AE.curve 0 AE.duration +
             ENNReal.ofReal A * D.len AD.curve 0 AD.duration) :=
          add_le_add (hprefix s ⟨hspos.le,hsPE⟩) hdist
        _ ≤ ENNReal.ofReal (p-s) +
            (ENNReal.ofReal ε * ENNReal.ofReal (s/θE) +
             ENNReal.ofReal A * ENNReal.ofReal (Δ/θD)) := by
          exact add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl hlenE)
            (mul_le_mul' le_rfl hlenD))
        _ = ENNReal.ofReal ((p-s)+ε*(s/θE)+A*(Δ/θD)) := by
          rw [← ENNReal.ofReal_mul hε,← ENNReal.ofReal_mul hA.le,
            ← ENNReal.ofReal_add (mul_nonneg hε (div_nonneg hspos.le hθE.le))
              (mul_nonneg hA.le (div_nonneg hΔpos.le hθD.le)),
            ← ENNReal.ofReal_add hps (by positivity)]
          congr 1
          ring
        _ ≤ ENNReal.ofReal (K*(t+Δ)+η) := ENNReal.ofReal_le_ofReal hsave.le
    have hmax := htmax (show t+Δ ∈ T from ⟨ht',hnew⟩)
    linarith
  simpa only [htL] using ht.2

/-- Compact-image inverse Hölder control, with a deterministic exponent and
an arbitrary finite positive constant for each actual germ. -/
def GermInverseHolder {d : ℕ} (D : ExtMetric (Fin d → ℝ)) (α : ℝ) : Prop :=
  ∀ x, ∀ P : ArcLengthGerm D x, ∃ C > (0 : ℝ),
    ∀ t ∈ Icc (0 : ℝ) P.duration,
      ‖P.curve t-x‖ ≤ C * (D (x,P.curve t)).toReal ^ α

/-- SV-14.5 / Proposition 13.4: the full all-pair extended-distance comparison.
The only local geometric premises are the literal successful shrinking dense
blocks, their inverse Hölder control, and the actual arm/seed hypotheses of
(13.3). Both the single-germ seed and the paired balanced annuli are proved
from those blocks. Infinite D-distance pairs remain in the conclusion. -/
theorem prefix_metric_comparison {d : ℕ} (hd : 3 ≤ d)
    (D E : ExtMetric (Fin d → ℝ))
    (successful : (Fin d → ℝ) → ℝ → Prop)
    (κ αD αE A ε C : ℝ)
    (hκ : 0 < κ) (hαD : 0 < αD) (hαE : 0 < αE)
    (hA : 0 < A) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hεθ : ε < balanceTheta κ αE)
    (hE : LowerSemicontinuous E.dist)
    (hgeoD : FiniteGeodesics D) (hgeoE : FiniteGeodesics E)
    (hholderD : GermInverseHolder D αD) (hholderE : GermInverseHolder E αE)
    (hblocks : ∀ x, Nonempty (SuccessfulAnnularBlocks successful κ x))
    (hmixed : MixedArmConnectors D E successful ε A)
    (hseed : ArmSeeds D E successful A C) :
    ∀ x y, E (x,y) ≤ ENNReal.ofReal (A/balanceTheta κ αD) * D (x,y) := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let θD := balanceTheta κ αD
  let θE := balanceTheta κ αE
  let K := A/θD
  have hθD : 0 < θD := (balanceTheta_mem_Ioo hκ hαD).1
  have hθE : 0 < θE := (balanceTheta_mem_Ioo hκ hαE).1
  have hK : 0 < K := div_pos hA hθD
  have hsmall : ∀ x, ∀ PD : ArcLengthGerm D x, ∀ PE : ArcLengthGerm E x,
      ∃ z r, 0 < r ∧ ‖x-z‖ < r ∧ successful z r ∧
        ∃ eD : GermAnnulusExits PD z r, ∃ eE : GermAnnulusExits PE z r,
          θD * eD.outerExit.time ≤ eD.innerExit.time ∧
          θE * eE.outerExit.time ≤ eE.innerExit.time := by
    intro x PD PE
    obtain ⟨CD,hCD,hD⟩ := hholderD x PD
    obtain ⟨CE,hCE,hE'⟩ := hholderE x PE
    exact (hblocks x).some.paired_germs hκ hαD hαE PD PE CD CE hCD hCE hD hE'
  intro x y
  by_cases hxy : x = y
  · subst y
    simp
  by_cases htop : D (x,y) = ∞
  · rw [htop,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hK))]
    exact le_top
  obtain ⟨Γ,hΓT,hΓend⟩ := hgeoD x y hxy (lt_top_iff_ne_top.mpr htop)
  let δ : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hδpos : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have haccess : ∀ n, ∃ q, E.Nonsingular q ∧ ‖q-x‖ < δ n ∧
      ∃ t ∈ Ioo (0 : ℝ) (min (δ n) Γ.duration),
        E (q,Γ.curve t) ≤ ENNReal.ofReal (A*δ n) := by
    intro n
    exact initial_seed_access hκ hA.le hC hseed (hblocks x).some Γ (hδpos n) (hδpos n)
  choose q hq hqnear t ht haccess using haccess
  have hterminal : ∀ n, E (q n,y) ≤ ENNReal.ofReal (K*Γ.duration+A*δ n) := by
    intro n
    have htΓ : t n ∈ Icc (0 : ℝ) Γ.duration :=
      ⟨(ht n).1.le,((ht n).2.trans_le (min_le_right _ _)).le⟩
    have h := prefix_reaches_endpoint hA hε hθD hθE hεθ hE hgeoE hmixed hsmall
      Γ (hq n) htΓ (mul_pos hA (hδpos n)) (haccess n)
    simpa only [hΓend] using h
  have hqlim : Tendsto q atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg (q n-x)) (fun n => (hqnear n).le) hδlim
  have hboundlim : Tendsto (fun n => ENNReal.ofReal (K*Γ.duration+A*δ n))
      atTop (𝓝 (ENNReal.ofReal (K*Γ.duration))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [mul_zero,add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hδlim)
  have hpairlim := (hqlim.prodMk_nhds (tendsto_const_nhds (x := y))).prodMk_nhds hboundlim
  have hfinal : E (x,y) ≤ ENNReal.ofReal (K*Γ.duration) :=
    hE.isClosed_epigraph.mem_of_tendsto hpairlim (Eventually.of_forall hterminal)
  rw [hΓT,ENNReal.ofReal_mul hK.le,ENNReal.ofReal_toReal htop] at hfinal
  exact hfinal

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.finiteGeodesics_of_bounded_balls
#print axioms PositiveQMetric.S14.affordable_reverse_germ
#print axioms PositiveQMetric.S14.SuccessfulAnnularBlocks.single_germ
#print axioms PositiveQMetric.S14.SuccessfulAnnularBlocks.paired_germs
#print axioms PositiveQMetric.S14.initial_seed_access
#print axioms PositiveQMetric.S14.prefix_reaches_endpoint
#print axioms PositiveQMetric.S14.prefix_metric_comparison
