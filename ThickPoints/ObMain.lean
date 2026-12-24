import ThickPoints.ObGeom

/-! Step E3a: routes and chains at one outcome, from E2 (`StE2`). The form `routes_of_E2` has any final cutoff `N ≥ n`; `main_E3a` is `N = 2n`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Ob

open ThickPoints.RT3
open NonposCharge.Proofs (goodLevel_of_depth_le)
open NonposCharge.Proofs.Sha (two_rpow_pos pt_mem pt_mem_edgeDom vtx_mem_edgeDom one_le_rOne edgeDom_sub thr_lt joined_of_dist_lt cbox_sub_dom
  exists_poly_le)

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The tube of the paper's bands at the outcome `ω`, final cutoff `N`, error `N/ξ`. -/
abbrev T (S : Setup K P) (ξ C : ℝ) (q N : ℕ) (ω : Ω) (k : ℕ) (x : Space d) : Set (Space d) :=
  Tube (fun m z => -S.H 0 m z ω) (-charge K ξ) (N / ξ) C q N k x

/-- The conclusion of E2 at the level `k` and the point `x`. -/
def EdgeOK (S : Setup K P) (ξ : ℝ) (P₀ : Polynomial ℝ) (C₁ : ℝ) (N : ℕ) (ω : Ω) (k : ℕ) (x : Space d) : Prop :=
  ∀ (Q : ℝ → Space d) (p p' : Space d), NonposCharge.IsPolygonal Q p p' → MapsTo Q (Icc 0 1) (cbox x (P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)))) →
    (∃ i, 3 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |p i - p' i|) →
    weightedLength ξ (fun y => S.H k N y ω) Q ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(k : ℝ)) * S.a ξ ((N : ℝ≥0) - k)) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : ℕ, k ≤ j → j ≤ N →
      S.H 0 j (Q s) ω ≤ S.H 0 k x ω + charge K ξ * ((j - k : ℝ) * Real.log 2) + N / ξ

variable {S : Setup K P} {P₀ : Polynomial ℝ} {C : ℝ} {q N k : ℕ} {ω : Ω} {x : Space d}

/-- One good edge is in the tube. -/
theorem edge_joined {C₁ : ℝ} (hE : EdgeOK S ξ P₀ C₁ N ω k x) (hkN : k ≤ N)
    (hC : ∀ (k : ℕ) (x z : Space d), z ∈ cbox x (P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) → ‖z - x‖ ≤ disp C q k)
    {z p p' : Space d} (hz : cbox z (rOne d * (2 : ℝ) ^ (-(k : ℝ))) ⊆ cbox x (P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))))
    (hsep : ∃ i, 3 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |p i - p' i|)
    (hc : weightedDistanceIn ξ (fun y => S.H k N y ω) (cbox z (rOne d * (2 : ℝ) ^ (-(k : ℝ)))) p p' <
      ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(k : ℝ)) * S.a ξ ((N : ℝ≥0) - k))) :
    JoinedIn (T S ξ C q N ω k x) p p' := by
  have hr : 0 < rOne d * (2 : ℝ) ^ (-(k : ℝ)) := mul_pos (by linarith [one_le_rOne d]) (two_rpow_pos _)
  obtain ⟨Q, h1, h2, h3⟩ := joined_of_dist_lt (S.continuous_H (by exact_mod_cast hkN) ω) hr hc
  have h2' := h2.mono_right hz
  refine joinedIn_of_polygonal h1 fun s hs => ⟨hC k x _ (h2' hs), fun j hj => ?_⟩
  have := hE Q p p' h1 h2' hsep h3 s hs j hj.1 hj.2
  dsimp only
  linarith

/-- The cube at the last level is in the last tube. -/
theorem cbox_sub_tube {D : DepthParam d} (hξ : 0 < ξ) (hP : 0 ≤ D.P₀.eval (N : ℝ))
    (hC : ∀ (k : ℕ) (x z : Space d), z ∈ cbox x (D.P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) → ‖z - x‖ ≤ disp C q k)
    (hO : S.eventO ξ D (N : ℝ≥0) N ω) (hx : x ∈ D.geo.dom) (hV : cbox x (D.P₀.eval (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ))) ⊆ D.geo.dom) :
    cbox x (D.P₀.eval (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ))) ⊆ T S ξ C q N ω N x := fun z hz => by
  refine ⟨hC N x z hz, fun j hj => ?_⟩
  obtain rfl : j = N := le_antisymm hj.2 hj.1
  have hplus : ∀ y ∈ D.geo.dom, y ∈ D.geo.domPlus := fun y hy => ⟨y, hy, fun i => by simp⟩
  have h0 : 0 ≤ D.P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := mul_nonneg hP (two_rpow_pos _).le
  have h := hO.1 z (hplus z (hV hz)) x (hplus x hx) fun i => (hz i).trans (by linarith)
  have h1 := (abs_le.1 h).2
  have h2 : Real.log 2 / (200 * ξ) * j ≤ j / ξ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hξ]
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h4 : 0 ≤ (j : ℝ) * ξ := by positivity
    nlinarith
  dsimp only
  rw [sub_self, zero_mul, mul_zero]
  linarith

/-- E3a for every final cutoff `N ≥ n` with `depth_N ≤ n`, error `N/ξ`; `p x` is the random point of any admissible vertex. -/
theorem routes_of_E2 (hE2 : StE2) (hd : 3 ≤ d) (hP₀ : IsRoutePoly d P₀)
    (hC : ∀ (k : ℕ) (x z : Space d), z ∈ cbox x (P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) → ‖z - x‖ ≤ disp C q k)
    (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) {C₀ Cb : ℝ} (hC₀ : 0 < C₀) (hCb : 0 < Cb) :
    ∃ m₁ : ℕ, ∀ m₀ : ℕ, m₁ ≤ m₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (X : MeshPoints S ξ) (ω : Ω) (n N : ℕ), n ≤ N →
      (∀ j : ℕ, j ≤ N → ∀ y, S.H 0 N y ω = S.H 0 j y ω + S.H j N y ω) →
      X.depth ⟨G, C₀, P₀, m₀, fun t => Cb * S.a ξ t⟩ (N : ℝ≥0) ω ≤ n →
      ∀ x ∈ G.core, (∃ w, (X.labels ⟨G, C₀, P₀, m₀, fun t => Cb * S.a ξ t⟩ (N : ℝ≥0) ω).IsNear n x w) ∧
        ∀ w, (X.labels ⟨G, C₀, P₀, m₀, fun t => Cb * S.a ξ t⟩ (N : ℝ≥0) ω).IsNear n x w →
        ‖X.pt N n w ω - x‖ ≤ disp C q n ∧
        (∀ y ∈ G.core, ‖x - y‖ ≤ 4 * (2 : ℝ)⁻¹ ^ n → ∀ w', (X.labels ⟨G, C₀, P₀, m₀, fun t => Cb * S.a ξ t⟩ (N : ℝ≥0) ω).IsNear n y w' →
          JoinedIn (T S ξ C q N ω n x) (X.pt N n w ω) (X.pt N n w' ω)) ∧
        JoinedIn (⋃ k ∈ Icc n N, T S ξ C q N ω k x) x (X.pt N n w ω) := by
  obtain ⟨N₁, hN₁⟩ := hE2 hd K hξ hq P₀ hP₀ (2 * C₀ * Cb) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_poly_le P₀ one_pos G.rad_pos
  refine ⟨max N₁ m₂, fun m₀ hm₀ Ω _ P S X ω n N hnN hsplit hdep x hx => ?_⟩
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, fun t => Cb * S.a ξ t⟩ with hD
  set L := X.labels D (N : ℝ≥0) ω with hL
  have hd0 : 0 < d := by omega
  have htop : L.top = N := Nat.floor_natCast N
  have hgood : ∀ j, n ≤ j → j ≤ N → m₀ ≤ j ∧ X.GoodLevel D N j ω := fun j hj hjN =>
    goodLevel_of_depth_le X D N ω (hdep.trans (by exact_mod_cast hj)) (by exact_mod_cast hjN)
  have hPnn : ∀ j : ℕ, 0 ≤ P₀.eval (j : ℝ) := fun j => by
    have := hP₀.le_eval j j.cast_nonneg; have := one_le_rOne d; linarith
  have hdom : ∀ j, n ≤ j → j ≤ N → cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ⊆ G.dom := fun j hj hjN => by
    refine cbox_sub_dom G hx ?_
    have h1 := hm₂ j (((le_max_right _ _).trans hm₀).trans (hgood j hj hjN).1)
    have h2 : (2 : ℝ) ^ (1 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) = 1 := by rw [← Real.rpow_add two_pos]; simp
    calc P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) ≤ G.rad * (2 : ℝ) ^ (1 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (two_rpow_pos _).le
      _ = G.rad := by rw [mul_assoc, h2, mul_one]
  have hNN : N₁ ≤ N := ((le_max_left _ _).trans hm₀).trans ((hgood n le_rfl hnN).1.trans hnN)
  have hEdge : ∀ j, n ≤ j → j ≤ N → EdgeOK S ξ P₀ (2 * C₀ * Cb) N ω j x := fun j hj hjN =>
    hN₁ S D ω N j rfl hNN hjN hsplit (fun i hi hiN => (hgood i (hj.trans hi) hiN).2.2) x (hdom j hj hjN)
  -- the cost of a good edge
  have hthr : ∀ j : ℕ, L.thr j < ENNReal.ofReal (2 * C₀ * Cb * (2 : ℝ) ^ (-(j : ℝ)) * S.a ξ ((N : ℝ≥0) - j)) := fun j => by
    have h := thr_lt X (D := D) (t := (N : ℝ≥0)) (ω := ω) (j := j) hC₀ (mul_pos hCb (S.a_pos hξ _))
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    change 2 * C₀ * (2 : ℝ) ^ (-(j : ℝ)) * (Cb * S.a ξ ((N : ℝ≥0) - j)) = _
    ring
  -- the interlevel edge
  have hinter : ∀ j, n ≤ j → j < N → ∀ v, L.IsNear j x v → JoinedIn (T S ξ C q N ω j x) (X.pt N j v ω) (X.pt N (j + 1) (child v) ω) :=
    fun j hj hjN v hv => by
    have hsub := edgeDom_sub (D := D) hP₀ hv
    have hle : X.interCost N j v ω ≤ L.thr j := (hv.1.1.2 (htop ▸ hjN)).1 (hdom j hj hjN.le (hsub (vtx_mem_edgeDom j v)))
    exact edge_joined (hEdge j hj hjN.le) hjN.le hC hsub (sep_inter hd0 (pt_mem X N j v ω) (pt_mem X N (j + 1) (child v) ω)) (hle.trans_lt (hthr j))
  have hxV : x ∈ cbox x (P₀.eval (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ))) := fun i => by
    rw [sub_self, abs_zero]; exact mul_nonneg (hPnn N) (two_rpow_pos _).le
  have hlast : cbox x (P₀.eval (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ))) ⊆ T S ξ C q N ω N x :=
    cbox_sub_tube (D := D) hξ (hPnn N) hC (hgood N hnN le_rfl).2.2.2 (G.core_subset hx) (hdom N hnN le_rfl)
  -- the random points of admissible vertices are in the tubes
  have hptV : ∀ j v, L.IsNear j x v → X.pt N j v ω ∈ cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) := fun j v hv =>
    edgeDom_sub (D := D) hP₀ hv (pt_mem_edgeDom X N j v ω)
  have hmem : ∀ j, n ≤ j → j ≤ N → ∀ v, L.IsNear j x v → X.pt N j v ω ∈ T S ξ C q N ω j x := fun j hj hjN v hv => by
    rcases hjN.lt_or_eq with hlt | rfl
    · exact (hinter j hj hlt v hv).source_mem
    · exact hlast (hptV j v hv)
  -- the routes
  have hroute : ∀ j, n ≤ j → j ≤ N → ∀ (M : ℝ) (u v : Zd d) (γ : List (Zd d)),
      L.IsRoute j M (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) u v γ → (u = v → X.pt N j u ω ∈ T S ξ C q N ω j x) →
      JoinedIn (T S ξ C q N ω j x) (X.pt N j u ω) (X.pt N j v ω) := fun j hj hjN M u v γ hγ huv => by
    obtain ⟨h1, h2, h3, -, h5⟩ := hγ
    refine joinedIn_chain (g := fun a => X.pt N j a ω) γ u v h1 h2 h3 huv fun a ha b _ hab => ?_
    have hle : X.levelCost N j a b ω ≤ L.thr j := (h5 a ha).1 (hdom j hj hjN ((h5 a ha).2 (vtx_mem_edgeDom j a))) b hab
    exact edge_joined (hEdge j hj hjN) hjN hC (h5 a ha).2 (sep_level hd0 hab (pt_mem X N j a ω) (pt_mem X N j b ω)) (hle.trans_lt (hthr j))
  have hnear : ∀ j, n ≤ j → j ≤ N → ∃ v, L.IsNear j x v := fun j hj hjN =>
    (hP₀.component L j G.isBounded_dom (htop ▸ hjN) (hgood j hj hjN).2.1).2 x
  refine ⟨hnear n le_rfl hnN, fun w hw => ⟨hC n x _ (hptV n w hw), fun y _ hxy w' hw' => ?_, ?_⟩⟩
  · have hxy' : ∀ i, |x i - y i| ≤ 4 * (2 : ℝ) ^ (-(n : ℝ)) := fun i => by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow]
      exact (by simpa using PiLp.norm_apply_le (x - y) i : |x i - y i| ≤ ‖x - y‖).trans hxy
    obtain ⟨γ, hγ⟩ := hP₀.route_level L n G.isBounded_dom (htop ▸ hnN) (hgood n le_rfl hnN).2.1 x y w w' hxy' hw hw'
    exact hroute n le_rfl hnN _ w w' γ hγ fun _ => hmem n le_rfl hnN w hw
  · have hsub : ∀ j, n ≤ j → j ≤ N → T S ξ C q N ω j x ⊆ ⋃ k ∈ Icc n N, T S ξ C q N ω k x := fun j hj hjN =>
      subset_biUnion_of_mem (u := fun k => T S ξ C q N ω k x) (show j ∈ Icc n N from ⟨hj, hjN⟩)
    have hchain : ∀ j, n ≤ j → j ≤ N → ∀ v, L.IsNear j x v →
        JoinedIn (⋃ k ∈ Icc n N, T S ξ C q N ω k x) (X.pt N n w ω) (X.pt N j v ω) := fun j hj => by
      induction j, hj using Nat.le_induction with
      | base =>
        intro _ v hv
        obtain ⟨γ, hγ⟩ := hP₀.route_level L n G.isBounded_dom (htop ▸ hnN) (hgood n le_rfl hnN).2.1 x x w v
          (fun i => by rw [sub_self, abs_zero]; exact mul_nonneg (by norm_num) (two_rpow_pos _).le) hw hv
        exact (hroute n le_rfl hnN _ w v γ hγ fun _ => hmem n le_rfl hnN w hw).mono (hsub n le_rfl hnN)
      | succ i hi ih =>
        intro hiN v hv
        obtain ⟨u, hu⟩ := hnear i hi (by omega)
        obtain ⟨γ, hγ⟩ := hP₀.route_up L i G.isBounded_dom (by rw [htop]; omega) (hgood i hi (by omega)).2.1 (hgood (i + 1) (by omega) hiN).2.1 x u v hu hv
        have e1 : (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
        have e2 : -(i : ℝ) - 1 = -((i + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [e2, e1] at hγ
        exact ((ih (by omega) u hu).trans ((hinter i hi (by omega) u hu).mono (hsub i hi (by omega)))).trans
          ((hroute (i + 1) (by omega) hiN _ _ v γ hγ fun h => h ▸ hmem (i + 1) (by omega) hiN v hv).mono (hsub (i + 1) (by omega) hiN))
    obtain ⟨v, hv⟩ := hnear N hnN le_rfl
    have hseg : JoinedIn (T S ξ C q N ω N x) (X.pt N N v ω) x :=
      JoinedIn.of_segment_subset (((PositiveQMetric.convex_cbox' _ _).segment_subset (hptV N v hv) hxV).trans hlast)
    exact ((hchain N hnN le_rfl v hv).trans (hseg.mono (hsub N hnN le_rfl))).symm

/-- **E3a** from E2. -/
theorem main_E3a_of (hE2 : StE2) : StE3a := by
  intro d _ hd P₀ hP₀
  obtain ⟨C, q, hC⟩ := exists_disp (d := d) hP₀.coeff_nonneg
  refine ⟨C, q, fun K ξ hξ hq G C₀ Cb hC₀ hCb => ?_⟩
  obtain ⟨m₁, h⟩ := routes_of_E2 hE2 hd hP₀ hC K hξ hq G hC₀ hCb
  refine ⟨m₁, fun m₀ hm₀ Ω _ P S X ω n _ hsplit hdep => ?_⟩
  have h' := h m₀ hm₀ S X ω n (2 * n) (by omega) (fun j hj y => by push_cast; exact hsplit j hj y) hdep
  choose! w hw using fun x hx => (h' x hx).1
  refine ⟨fun x => X.pt ((2 * n : ℕ) : ℝ≥0) n (w x) ω, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (h' x hx).2 (w x) (hw x hx)
  have e : ((2 * n : ℕ) : ℝ) / ξ = 2 * n / ξ := by push_cast; ring
  simp only [T, e] at h2 h3
  exact ⟨h1, fun y hy hxy => h2 y hy (hxy.trans (by linarith [pow_pos (inv_pos.2 (two_pos : (0 : ℝ) < 2)) n])) (w y) (hw y hy), h3⟩

end ThickPoints.Ob
