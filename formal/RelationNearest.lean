import RelationWindows
import Mathlib.Analysis.Convex.PathConnected

/-!
# Two distinct accessible ordinary feet

Move the observation point a short distance along a tangent direction
at its nearest wall. A nearest point for the moved observation point
cannot be the old one. Both open normal segments avoid the original
image, and return to the same chamber by a path through a small ball.
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology Metric Mount
open Access (Nearest Pairs N)
open TestSpheres (orientation)
open scoped RealInnerProductSpace

variable {f : Map} {x y : S} {a p : Y}

theorem second_nearest (hf : Imm f) (ha : a ∉ range f) (hx : Nearest f a x) :
    ∃ (p : Y) (y : S), JoinedIn (range f)ᶜ a p ∧ Nearest f p y ∧ y ≠ x := by
  let D := Access.derivAt f x 0
  have hD : Function.Injective D := by
    have h := (inj_iff _ x (hf.1 x)).mp (hf.2 x)
    change Function.Injective (fderiv ℝ (f ∘ param x) (ctr x)) at h
    rw [center_zero] at h
    exact h
  let v := D Mount.e₁
  have hv : v ≠ 0 := by
    intro he
    have h0 := hD (he.trans (map_zero D).symm)
    have h1 : (1:ℝ) = 0 := congrArg (fun w : P => w 0) h0
    exact one_ne_zero h1
  have ho : IsOpen (range f)ᶜ := (isCompact_range hf.1.continuous).isClosed.isOpen_compl
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  let t := ε / (2*‖v‖)
  have htp : 0 < t := div_pos hε (by positivity)
  let p := a + t • v
  have hp : p ∈ ball a ε := by
    rw [mem_ball,show p = _ from rfl,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg htp.le]
    have hh : t * ‖v‖ = ε / 2 := by unfold t; field_simp
    rw [hh]; exact half_lt_self hε
  have hj : JoinedIn (range f)ᶜ a p :=
    JoinedIn.of_segment_subset (((convex_ball a ε).segment_subset (mem_ball_self hε) hp).trans hb)
  obtain ⟨y,hy⟩ := Access.nearest_exists hf p
  refine ⟨p,y,hj,hy,?_⟩
  intro he
  subst y
  have h1 : ⟪vector (f x-a),vector v⟫ = 0 :=
    hx.perp hf (c := x) (p := 0) (by rw [at_center]) Mount.e₁
  have h2 : ⟪vector (f x-p),vector v⟫ = 0 :=
    hy.perp hf (c := x) (p := 0) (by rw [at_center]) Mount.e₁
  have hn : vector v ≠ 0 := fun hh => hv (vec_inj (hh.trans (map_zero vector).symm))
  unfold p at h2
  rw [← sub_sub,map_sub,map_smul,inner_sub_left,real_inner_smul_left,h1] at h2
  exact (mul_pos htp (real_inner_self_pos.mpr hn)).ne' (by linarith)

structure Track (f : Map) (a : Y) (x : S) where
  p : Y
  path : JoinedIn (range f)ᶜ a p
  near : Nearest f p x
  d : ℝ
  pos : 0 < d
  side : Bool
  axis : p = f x + (orientation side * d) • N f x

theorem track (hf : Imm f) (hj : JoinedIn (range f)ᶜ a p) (hx : Nearest f p x) :
    Nonempty (Track f a x) := by
  obtain ⟨d,hd,he⟩ := hx.normal_line hf hj.target_mem
  rcases hd.lt_or_gt with hn|hp
  · exact ⟨⟨p,hj,hx,-d,neg_pos.mpr hn,true,by simpa [orientation] using he⟩⟩
  exact ⟨⟨p,hj,hx,d,hp,false,by simpa [orientation] using he⟩⟩

theorem pair_of_tracks (hf : Imm f) (hg : Pairs f) (ha : a ∉ range f) :
    ∃ (x y : S) (_A : Track f a x) (_B : Track f a y), f x ≠ f y := by
  obtain ⟨x,hx⟩ := Access.nearest_exists hf a
  obtain ⟨p,y,hj,hy,hn⟩ := second_nearest hf ha hx
  obtain ⟨A⟩ := track hf (JoinedIn.refl (show a ∈ (range f)ᶜ from ha)) hx
  obtain ⟨B⟩ := track hf hj hy
  exact ⟨x,y,A,B,fun he => hn (hx.unique hf hg ha y he.symm)⟩

namespace Track
variable (T : Track f a x)

def normal (s : ℝ) := f x + (orientation T.side * s) • N f x
def pathSet := range T.path.somePath
def route := T.pathSet ∪ T.normal '' Icc 0 T.d

theorem path_compact : IsCompact T.pathSet := isCompact_range T.path.somePath.continuous

theorem normal_continuous : Continuous T.normal := by unfold normal; fun_prop

theorem route_compact : IsCompact T.route :=
  T.path_compact.union (isCompact_Icc.image T.normal_continuous)

theorem path_avoids : T.pathSet ⊆ (range f)ᶜ := by
  rintro _ ⟨t,rfl⟩
  exact T.path.somePath_mem t

theorem path_connected : JoinedIn T.pathSet a T.p :=
  ⟨T.path.somePath,fun t => ⟨t,rfl⟩⟩

theorem normal_clear (hf : Imm f) {s : ℝ} (hs : s ∈ Ioc 0 T.d) :
    T.normal s ∉ range f := by
  apply T.near.clear T.axis _ hf
  rw [← mul_sub,(Mount.orient T.side).abs,(Mount.orient T.side).abs,
    abs_of_nonpos (sub_nonpos.mpr hs.2),abs_of_pos T.pos]
  linarith [hs.1]

theorem excludes (hf : Imm f) (h : f y ≠ f x) : f y ∉ T.route := by
  rintro (hy|⟨s,hs,he⟩)
  · exact T.path_avoids hy ⟨y,rfl⟩
  rcases hs.1.eq_or_lt with hz|hp
  · subst s
    exact h (by simpa [normal] using he.symm)
  exact T.normal_clear hf ⟨hp,hs.2⟩ ⟨y,he.symm⟩

end Track
end SphereQ.Insertion
