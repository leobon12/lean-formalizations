import SubcriticalLimit.SkelDef
import PositiveQMetric.S03.FilledHoles
import HigherDimLQGMetric.DGZ.FreeSites

/-!
# Two configurations meet (deterministic)

* `core`: the generic form. If two sets of vertices have finite complements and small holes, their infinite clusters have a common vertex near every point `x`.

The statement for the clusters of two configurations is in `A05Skel.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Relation
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (latPt latPt_apply cbox obox isOpen_obox convex_obox)
open HigherDimLFPP.Perc (Zd LAdj StepIn ConnIn)
open HigherDimLQGMetric.DGZ
open SubcriticalLimit.Skel

namespace SubcriticalLimit.A05

variable {d : ℕ}

/-- Everything which is joined in `T` to a vertex of the infinite cluster belongs to it. -/
theorem mem_infCluster_of_reach {T : Set (Zd d)} {u w : Zd d} (hu : u ∈ infCluster T) (hw : w ∈ T) (h : ReflTransGen (StepIn T LAdj) w u) :
    w ∈ infCluster T :=
  ⟨hw, fun R => let ⟨v, hv, huv⟩ := hu.2 R; ⟨v, hv, h.trans huv⟩⟩

theorem ladj_symm {x y : Zd d} (h : LAdj x y) : LAdj y x := by
  rw [LAdj] at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

/-- The vertices of a nearest-neighbour chain form a connected set. -/
theorem connIn_of_chain {γ : List (Zd d)} (h : γ.IsChain LAdj) : ConnIn {y | y ∈ γ} LAdj := by
  induction γ with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons a t ih =>
    have hmono : ∀ {p q : Zd d}, ReflTransGen (StepIn {y | y ∈ t} LAdj) p q → ReflTransGen (StepIn {y | y ∈ a :: t} LAdj) p q := fun {p q} hpq =>
      ReflTransGen.mono (fun _ _ hh => ⟨List.mem_cons_of_mem _ hh.1, List.mem_cons_of_mem _ hh.2.1, hh.2.2⟩) p q hpq
    have key : ∀ y ∈ t, ReflTransGen (StepIn {y | y ∈ a :: t} LAdj) a y ∧ ReflTransGen (StepIn {y | y ∈ a :: t} LAdj) y a := by
      cases t with
      | nil => intro y hy; exact absurd hy List.not_mem_nil
      | cons b t' =>
        intro y hy
        obtain ⟨hab, ht⟩ := List.isChain_cons_cons.1 h
        have hb : b ∈ b :: t' := List.mem_cons_self
        exact ⟨(ReflTransGen.single ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb, hab⟩).trans (hmono (ih ht b hb y hy)),
          (hmono (ih ht y hy b hb)).trans (ReflTransGen.single ⟨List.mem_cons_of_mem _ hb, List.mem_cons_self, ladj_symm hab⟩)⟩
    intro x hx y hy
    have hx' : ReflTransGen (StepIn {y | y ∈ a :: t} LAdj) x a := by
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ReflTransGen.refl, (key x hx).2]
    have hy' : ReflTransGen (StepIn {y | y ∈ a :: t} LAdj) a y := by
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [ReflTransGen.refl, (key y hy).1]
    exact hx'.trans hy'

/-- **Generic form of `StA05`.** `T`, `T'` are any two sets of vertices with finite complements, whose holes have diameters `≤ L`, `≤ L'` (lattice units). If these are small against
`M` at the mesh `s`, then the two infinite clusters have a common vertex within `M/10` of any given point `x`. Nothing relates `T` to `T'`: a connected set which avoids
`infCluster T'` is short, whether its vertices are in `T'` or not. -/
theorem core (hd : 3 ≤ d) {T T' : Set (Zd d)} (hf : Tᶜ.Finite) (hf' : T'ᶜ.Finite) {s M L L' : ℝ} (hs : 0 < s) (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hT : SmallHoles T L) (hT' : SmallHoles T' L') (h1 : (L + 3) * s ≤ M / 80) (h2 : L' * s ≤ M / 80) (x : Space d) :
    ∃ w ∈ infCluster T ∩ infCluster T', latPt s w ∈ cbox x (M / 10) := by
  have hsm := smallClusters_of_bad_diameter hf hT
  have hM : 0 < M := by nlinarith [mul_pos (show (0 : ℝ) < L + 3 by linarith) hs]
  have hD : ((⌈L⌉₊ : ℝ) + 2) * s ≤ M / 80 := (mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hL]) hs.le).trans h1
  let i₀ : Fin d := ⟨0, by omega⟩
  let x₁ : Space d := WithLp.toLp 2 fun i => x i + M / 20
  obtain ⟨u, hu, hux⟩ := exists_infCluster_near_point hd hf hsm hs x
  obtain ⟨v, hv, hvx⟩ := exists_infCluster_near_point hd hf hsm hs x₁
  have hv1 : ∀ i, |latPt s v i - (x i + M / 20)| < M / 80 := fun i => (hvx i).trans_le hD
  have hu1 : ∀ i, |latPt s u i - x i| < M / 80 := fun i => (hux i).trans_le hD
  have hj : JoinedIn (obox x (M / 15)) (latPt s u) (latPt s v) := by
    refine ((convex_obox x (M / 15)).isPathConnected ⟨latPt s u, ?_⟩).joinedIn _ ?_ _ ?_ <;> intro i
    · linarith [hu1 i]
    · linarith [hu1 i]
    · have := abs_lt.1 (hv1 i)
      rw [abs_lt]; constructor <;> linarith
  obtain ⟨γ, -, hch, hhead, hlast, hmem⟩ := good_route_near hd hf hsm hs (isOpen_obox x (M / 15)) hu hv hj
  have huγ : u ∈ γ := List.mem_of_mem_head? hhead
  have hvγ : v ∈ γ := List.mem_of_mem_getLast? hlast
  have hbox : ∀ y ∈ γ, latPt s y ∈ cbox x (M / 10) := fun y hy i => by
    obtain ⟨-, w, hw, hyw⟩ := hmem y hy
    have h3 := (hyw i).trans_le hD
    have h4 := hw i
    have h5 := abs_sub_le (latPt s y i) (w i) (x i)
    linarith
  have hconn := connIn_of_chain hch
  -- the route meets the second cluster, otherwise its diameter would be too small
  obtain ⟨w, hwγ, hw'⟩ : ∃ w ∈ γ, w ∈ infCluster T' := by
    by_contra hno
    push Not at hno
    have h3 := filled_hole_diameter_le hd hf' hL' hT' hconn (fun y hy => hno y hy) v hvγ u huγ i₀
    have h4 : |s * ((v i₀ : ℝ) - u i₀)| ≤ M / 80 := by
      rw [abs_mul, abs_of_pos hs, mul_comm]
      exact (mul_le_mul_of_nonneg_right h3 hs.le).trans h2
    have h5 := abs_lt.1 (hv1 i₀)
    have h6 := abs_lt.1 (hu1 i₀)
    rw [latPt_apply] at h5 h6
    have h7 := (abs_le.1 h4).2
    linarith
  refine ⟨w, ⟨mem_infCluster_of_reach hu (hmem w hwγ).1 ?_, hw'⟩, hbox w hwγ⟩
  exact ReflTransGen.mono (fun a b hab => ⟨(hmem a hab.1).1, (hmem b hab.2.1).1, hab.2.2⟩) _ _ (hconn w hwγ u huγ)

end SubcriticalLimit.A05
