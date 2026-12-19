import RelationLoop

/-!
# Moving one test across a disjoint test

On disjoint chart balls the two wall replacements commute pointwise.
We transport the supporting wall, its derivative and the access paths
to the immersion obtained after the other replacement.
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology Mount
open WallSwitch (distSq Wall patch branch coords)
open SphereQ.Access (outside entry)
open TestSpheres (Scale)

variable {f g : Map} {x y : S} {u : U} {a : Y} {r : ℝ}

def zone (W : Window f x u) := {Z | distSq 0 (W.C.toLocal Z) ≤ (20*W.L)^2}

def Protected (W : Window f x u) (g : Map) :=
  ∀ z, f z ∈ zone W ∨ g z ∈ zone W → g z = f z

def SafeEntry (W : Window f x u) (V : Window f y u) (a : Y) :=
  ∀ Z, distSq 0 (Z - entry W.side W.L) ≤ (W.L/2)^2 →
    JoinedIn (outside f W.C W.L ∩ (zone V)ᶜ) a (W.C.toWorld Z)

variable {W : Window f x u} {V : Window f y u}

theorem SafeEntry.entry (h : SafeEntry W V a) : W.Entry a :=
  fun _ hz => (h _ hz).mono inter_subset_left

theorem chart_member (W : Window f x u) {p : P} (hp : ‖p‖ ≤ 20*W.L) :
    f (patch x p) ∈ zone W := by
  change distSq 0 _ ≤ _
  rw [W.wall.chart hp,W.C.left,WallSwitch.wall_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith [W.pos])).mpr hp

theorem chamber_near (W : Window f x u) {Z : Y} (hZ : distSq 0 Z ≤ (20*W.L)^2) :
    ‖WallSwitch.transverse Z‖ ≤ 20*W.L := by
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith [W.pos])).mp
  rw [MarkedDisks.plane_norm]
  change Z.2.1^2 + Z.2.2^2 ≤ _
  unfold distSq at hZ
  linarith [sq_nonneg (Z.1-0)]

theorem Protected.wall (h : Protected W g) : Wall g x u W.C W.L := by
  have hx : g x = f x := h x (.inl (by
    have ht := chart_member W (p := 0) (by rw [norm_zero]; linarith [W.pos])
    simpa using ht))
  have he : branch g x =ᶠ[𝓝 0] branch f x := by
    have h0 : ‖(0:P)‖ < 20*W.L := by rw [norm_zero]; linarith [W.pos]
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const h0] with p hp
    exact h _ (.inl (chart_member W hp.le))
  refine ⟨W.pos,W.wall.center.trans hx.symm,?_,?_,W.wall.inside⟩
  · intro Z hZ
    rw [W.wall.frame _ hZ,h _ (.inl (chart_member W (chamber_near W hZ)))]
    unfold WallSwitch.normal
    rw [he.fderiv_eq]
  · intro Z hZ z hz
    have hg : g z ∈ zone W := by
      change distSq 0 _ ≤ _
      rw [hz,W.C.left]
      exact hZ
    exact W.wall.unique Z hZ z ((h _ (.inr hg)).symm.trans hz)

def transplant (W : Window f x u) (g : Map) (h : Protected W g) : Window g x u :=
  ⟨W.C,W.L,W.side,h.wall⟩

theorem four_support (W : Window f x u) (h : Scale r) (b : Signs) {z : S}
    (hne : W.four r b r z ≠ f z) : f z ∈ zone W ∧ W.four r b r z ∈ zone W := by
  have hd := W.changed (ready_stage (h.four_ready r) 0 4).config.valid b hne
  change distSq 0 (W.C.toLocal (f z)) ≤ _ ∧
    distSq 0 (W.C.toLocal (W.four r b r z)) ≤ _
  unfold coords at hd
  change distSq 0 _ < _ ∧ distSq 0 (W.C.toLocal (W.four r b r z)) ≤ _ at hd
  constructor <;> nlinarith

theorem protect_four (hd : Disjoint (zone W) (zone V)) (h : Scale r) (b : Signs) :
    Protected W (V.four r b r) := by
  intro z hz
  by_contra he
  have hv := four_support V h b he
  exact hz.elim (fun h' => disjoint_left.mp hd h' hv.1) (fun h' => disjoint_left.mp hd h' hv.2)

theorem SafeEntry.transfer (hs : SafeEntry W V a) (h : Scale r) (b : Signs)
    (hp : Protected W (V.four r b r)) : (transplant W (V.four r b r) hp).Entry a := by
  intro Z hZ
  apply (hs Z hZ).mono
  rintro Y ⟨⟨hy,hd⟩,hn⟩
  refine ⟨?_,hd⟩
  rintro ⟨z,rfl⟩
  exact hn (four_support V h b (z := z) fun he => hy ⟨z,he.symm⟩).2

theorem transplant_at (hp : Protected W g) (b : Signs) (r : ℝ) {z : S} (he : g z = f z) :
    (transplant W g hp).four r b r z = W.four r b r z := by
  simp only [Window.four,Window.run,Window.slice,Window.mounted,WallSwitch.graft,
    WallSwitch.code,coords,transplant,he]
  rfl

theorem same_outside (W : Window f x u) (b : Signs) (r : ℝ) {z : S} (hz : f z ∉ zone W) :
    W.four r b r z = f z := by
  change ¬distSq 0 (W.C.toLocal (f z)) ≤ _ at hz
  exact W.outside _ _ _ (by unfold coords; nlinarith)

theorem order_independent (hd : Disjoint (zone W) (zone V)) (h : Scale r) (b c : Signs) :
    (transplant W (V.four r c r) (protect_four hd h c)).four r b r =
    (transplant V (W.four r b r) (protect_four hd.symm h b)).four r c r := by
  funext z
  by_cases hw : W.four r b r z = f z
  · rw [transplant_at _ _ _ hw]
    by_cases hv : V.four r c r z = f z
    · rw [transplant_at _ _ _ hv,hw,hv]
    apply same_outside
    exact fun hz => disjoint_left.mp hd hz (four_support V h c hv).2
  · have hh := four_support W h b hw
    have hv : V.four r c r z = f z :=
      same_outside V c r (fun hz => disjoint_left.mp hd hh.1 hz)
    rw [transplant_at _ _ _ hv]
    symm
    apply same_outside
    exact fun hz => disjoint_left.mp hd hh.2 hz

end SphereQ.Insertion
