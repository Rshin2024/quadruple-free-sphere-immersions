import OrientationKit
import PlacementCompare

/-! # Relabeling the three ordinary fingers and their transverse coordinates -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open Sleeves (Euclidean Port Straight)
open WallSwitch (Ambient)

structure Axes where
  π : Equiv.Perm J
  bubble : π 3 = 3
  linear : Y ≃L[ℝ] Y
  norm : ∀ v, normSq (linear v) = normSq v
  axis : ∀ i, linear (direction i) = direction (π i)

structure Angles where
  turn : J → P ≃L[ℝ] P
  norm : ∀ i p, ‖turn i p‖ = ‖p‖

def Angles.along (U : Angles) (i : J) : Section ≃L[ℝ] Section :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (U.turn i)

def Axes.room (A : Axes) (C : Ambient) : Ambient where
  toWorld := C.toWorld ∘ A.linear
  toLocal := A.linear.symm ∘ C.toLocal
  smooth := C.smooth.comp A.linear.contDiff
  inverse_smooth := A.linear.symm.contDiff.comp C.inverse_smooth
  left z := by simp [C.left _]
  right z := by simp [C.right _]

def Kit.rename (K : Kit) (A : Axes) (U : Angles) : Kit where
  foot i := K.foot (A.π i) ∘ U.turn i
  tube i := K.tube (A.π i) ∘ U.along i
  room := A.room K.room
  stop := K.stop ∘ A.π
  rim := K.rim ∘ A.π

variable {u : SphereQ.U} {f : Map} {K : Kit} {j : Width} {x : Classes u}
  {r : ℝ} {i : J}

@[simp] theorem Kit.rename_center (K : Kit) (A : Axes) (U : Angles) :
    (K.rename A U).center = K.center := by simp [Kit.rename,Kit.center,Axes.room]

theorem Axes.linear_norm (A : Axes) (v : Y) : normSq (A.linear.symm v) = normSq v := by
  simpa using (A.norm (A.linear.symm v)).symm

theorem rename_straight (A : Axes) (U : Angles)
    (h : Straight K.room (direction (A.π i)) r (K.tube (A.π i))) :
    Straight (K.rename A U).room (direction i) r ((K.rename A U).tube i) := by
  obtain ⟨T,hT,ht⟩ := h
  refine ⟨((U.along i).trans T).trans A.linear.symm,⟨?_,?_⟩,?_⟩
  · intro z
    change normSq (A.linear.symm (T (z.1,U.turn i z.2))) = _
    rw [A.linear_norm,hT.length]
    simp [U.norm]
  · intro q
    change A.linear.symm (T (q,U.turn i 0)) = _
    rw [map_zero,hT.axis,← A.axis,map_smul,A.linear.symm_apply_apply]
  intro z hz hv
  change K.tube (A.π i) (z.1,U.turn i z.2) =
    K.room.toWorld (A.linear (A.linear.symm (T (z.1,U.turn i z.2))))
  rw [A.linear.apply_symm_apply]
  exact ht _ hz (by simpa only [U.norm] using hv)

theorem comp_rank {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Y} {x : X} {T : X ≃L[ℝ] X} (h : ContDiff ℝ ∞ g)
    (hi : Injective (fderiv ℝ g (T x))) : Injective (fderiv ℝ (g ∘ T) x) := by
  rw [fderiv_comp x (h.differentiable (by simp) _) T.differentiableAt,T.fderiv]
  exact hi.comp T.injective

def Axes.reindex (A : Axes) (d : Width) (z : Stations (d ∘ A.π)) : Stations d :=
  ⟨(A.π z.val.1,z.val.2),z.property⟩

theorem Axes.reindex_inj (A : Axes) (d : Width) : Injective (A.reindex d) := by
  intro x y he
  obtain ⟨h1,h2⟩ := Prod.mk.inj (congrArg (fun z : Stations d => z.val) he)
  exact Subtype.ext (Prod.ext (A.π.injective h1) h2)

theorem Kit.axis_rename (K : Kit) (A : Axes) (U : Angles) :
    (K.rename A U).axis = K.axis ∘ A.reindex K.stop := by
  funext z
  change K.tube _ (z.val.2,U.turn z.val.1 0) = K.tube _ (z.val.2,0)
  rw [map_zero]; rfl

theorem Valid.rename (h : Valid u f K) (hf : Imm f) (A : Axes) (U : Angles) :
    Valid u f (K.rename A U) := by
  refine ⟨fun i => h.stop_pos (A.π i),fun i => h.rim_pos (A.π i),
    fun i => (h.smooth_foot _).comp (U.turn i).contDiff.contMDiff,?_,?_,
    fun i => (h.smooth _).comp (U.along i).contDiff,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i p hp
    exact comp_rank (g:=f ∘ K.foot (A.π i)) (T:=U.turn i)
      (hf.1.comp (h.smooth_foot _)).contDiff
      (h.regular_foot _ _ (by rw [U.norm]; exact hp))
  · intro i p k q hp hq he
    obtain ⟨h1,h2⟩ := h.disjoint (A.π i) (U.turn i p) (A.π k) (U.turn k q)
      (by rw [U.norm];exact hp) (by rw [U.norm];exact hq) he
    have hi := A.π.injective h1
    subst k
    exact ⟨rfl,(U.turn i).injective h2⟩
  · intro i q hq
    apply comp_rank (T:=U.along i) (h.smooth (A.π i))
    change Injective (fderiv ℝ _ (q,U.turn i 0))
    rw [map_zero]
    exact h.rank _ _ hq
  · intro i p hp
    exact h.base (A.π i) (U.turn i p) (by rw [U.norm];exact hp)
  · obtain ⟨s,hs,he⟩ := h.straight
    exact ⟨s,hs,fun _ => rename_straight A U (he _)⟩
  · rw [Kit.rename_center]; exact h.center
  · rw [Kit.rename_center]; exact h.clear
  · rw [Kit.axis_rename,Kit.rename_center]
    exact fun _ => h.away _
  · rw [Kit.axis_rename];exact fun _ => h.inside _
  rw [Kit.axis_rename]
  exact h.compatible.restrict injective_id (A.reindex_inj _)

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Valid.rename
