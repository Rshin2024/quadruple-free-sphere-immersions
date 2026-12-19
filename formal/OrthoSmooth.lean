import OrthoCompletion
import OrthoQR

/-!
# Smooth fields in the completion and orthogonalization

Normalization uses the smooth norm only at nonzero vectors. Positivity
of the completed determinant gives both nonvanishing assertions.
-/
noncomputable section
open Set Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace SphereQ
namespace Orthogonalize


abbrev VecField (a : S → V) := ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ a
abbrev Scalar (a : S → ℝ) := ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ a

variable {A : S → Mat} {a b c : S → V} {r s t : S → ℝ}

theorem column_smooth (hA : field A) (i : Fin 3) : VecField (fun x => A x (basis i)) :=
  ContMDiff.clm_apply hA contMDiff_const

theorem coord_smooth (ha : VecField a) (i : Fin 3) : Scalar (fun x => a x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contMDiff.comp ha

theorem scale_smooth (hr : Scalar r) (ha : VecField a) : VecField (fun x => r x • a x) :=
  hr.smul ha

theorem product_smooth (hr : Scalar r) (hs : Scalar s) : Scalar (fun x => r x * s x) :=
  hr.smul hs

theorem triple_smooth (hr : Scalar r) (hs : Scalar s) (ht : Scalar t) :
    VecField (fun x => triple (r x) (s x) (t x)) :=
  ((scale_smooth hr (contMDiff_const (c:=basis 0))).add
    (scale_smooth hs (contMDiff_const (c:=basis 1)))).add
    (scale_smooth ht (contMDiff_const (c:=basis 2)))

theorem wedge_smooth (ha : VecField a) (hb : VecField b) :
    VecField (fun x => wedge (a x) (b x)) := by
  have h (i j : Fin 3) : Scalar (fun x => a x i * b x j - a x j * b x i) :=
    (product_smooth (coord_smooth ha i) (coord_smooth hb j)).sub
      (product_smooth (coord_smooth ha j) (coord_smooth hb i))
  exact triple_smooth (h 1 2) (h 2 0) (h 0 1)

theorem inner_smooth (ha : VecField a) (hb : VecField b) : Scalar (fun x => ⟪a x,b x⟫) := by
  have h : ContDiff ℝ ∞ (fun p : V × V => ⟪p.1,p.2⟫) := contDiff_fst.inner ℝ contDiff_snd
  exact h.contMDiff.comp (ha.prodMk_space hb)

theorem norm_smooth (ha : VecField a) (hn : ∀ x, a x ≠ 0) : Scalar (fun x => ‖a x‖) := by
  intro x
  have h : ContDiffAt ℝ ∞ (fun v : V => ‖v‖) (a x) :=
    contDiffAt_id.norm ℝ (hn x)
  exact h.contMDiffAt.comp x (ha x)

theorem normalize_smooth (ha : VecField a) (hn : ∀ x, a x ≠ 0) :
    VecField (fun x => normalize (a x)) :=
  scale_smooth ((norm_smooth ha hn).inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))) ha

theorem cols_smooth (ha : VecField a) (hb : VecField b) (hc : VecField c) :
    field (fun x => cols (a x) (b x) (c x)) :=
  (((put 0).contMDiff.comp ha).add ((put 1).contMDiff.comp hb)).add
    ((put 2).contMDiff.comp hc)

theorem identity_smooth : VecField Subtype.val := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_coe_sphere

theorem normal_smooth (hA : field A) : VecField (fun x => normal (A x) x.val) := by
  have h (i j l : Fin 3) :
      VecField (fun x => x.val i • wedge (A x (basis j)) (A x (basis l))) :=
    scale_smooth (coord_smooth identity_smooth i)
      (wedge_smooth (column_smooth hA j) (column_smooth hA l))
  exact ((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)

theorem complete_smooth (hA : field A) : field (fun x => complete (A x) x.val) := by
  have h (i : Fin 3) : VecField (fun x => A x (basis i) + x.val i • normal (A x) x.val) :=
    (column_smooth hA i).add (scale_smooth (coord_smooth identity_smooth i) (normal_smooth hA))
  exact cols_smooth (h 0) (h 1) (h 2)

theorem qr_smooth (hA : field A) (hd : ∀ x, 0 < (A x).det) : field (fun x => qr (A x)) := by
  have h (x : S) : 0 < volume (A x (basis 0)) (A x (basis 1)) (A x (basis 2)) := by
    rw [← det_formula]; exact hd x
  have ha := normalize_smooth (column_smooth hA 0) (fun x => first_ne (h x))
  have hb : VecField (fun x => reject (A x (basis 0)) (A x (basis 1))) :=
    (column_smooth hA 1).sub (scale_smooth (inner_smooth ha (column_smooth hA 1)) ha)
  have hc := normalize_smooth hb (fun x => reject_ne (h x))
  exact cols_smooth ha hc (wedge_smooth ha hc)

end Orthogonalize
end SphereQ
end
