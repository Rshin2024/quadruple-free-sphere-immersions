import PlaceRename

/-! # The renamed assembly is exactly the same parametrized map -/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)

variable {u : U} {f : Map} {K : Kit} {j : Width} {x : Classes u}
  {r : ℝ} {i : J}

theorem Axes.is_bubble (A : Axes) (i : J) : A.π i = 3 ↔ i = 3 :=
  by simpa only [A.bubble] using (A.π.injective.eq_iff (a:=i) (b:=3))

theorem Axes.shift (A : Axes) (L : ℝ) (i : J) :
    Tubes.shift L (A.π i) = Tubes.shift L i := by simp [Tubes.shift,A.is_bubble]

theorem Axes.rad (A : Axes) (L : ℝ) (i : J) :
    Tubes.rad L (A.π i) = Tubes.rad L i := by simp [Tubes.rad,A.is_bubble]

theorem rename_disk (K : Kit) (A : Axes) (U : Angles)
    (j : Width) (a η : ℝ) (i : J) (p : P) :
    (K.rename A U).onDisk (j ∘ A.π) a η i p = K.onDisk j a η (A.π i) (U.turn i p) := by
  let M := Tubes.meridian a K.stop j (fun _ => η) (A.π i)
  have hm : Tubes.meridian a (K.rename A U).stop (j ∘ A.π) (fun _ => η) i = M := by
    simp [M,Tubes.meridian,Kit.rename,A.shift,A.rad]
  unfold Kit.onDisk Tubes.disk Tubes.parameters
  rw [hm,A.shift]
  change K.tube (A.π i) (_,U.turn i (revolve M p).1) =
    K.tube (A.π i) ((revolve M (U.turn i p)).2 - _,(revolve M (U.turn i p)).1)
  simp only [revolve,U.norm,map_smul]; rfl

theorem Valid.renamed_map (h : Valid u f K) (hf : Imm f) (A : Axes) (U : Angles)
    (j : Width) (a η : ℝ) :
    (K.rename A U).apply f (j ∘ A.π) a η = K.apply f j a η := by
  have h' := h.rename hf A U
  funext z
  by_cases he : ∃ i p, ‖p‖ < (K.rename A U).rim i ∧ (K.rename A U).foot i p = z
  · obtain ⟨i,p,hp,rfl⟩ := he
    rw [h'.on_foot hp,rename_disk]
    exact (h.on_foot (i:=A.π i) (p:=U.turn i p) (by rw [U.norm];exact hp) j a η).symm
  rw [Kit.off (K:=K.rename A U) (fun i p hp e => he ⟨i,p,hp,e⟩)]
  symm
  apply Kit.off
  intro i p hp e
  obtain ⟨k,rfl⟩ := A.π.surjective i
  obtain ⟨q,rfl⟩ := (U.turn k).surjective p
  rw [U.norm] at hp
  exact he ⟨k,q,hp,e⟩

theorem Fits.rename (hj : Fits K j) (A : Axes) (U : Angles) :
    Fits (K.rename A U) (j ∘ A.π) := fun i => hj (A.π i)

theorem Represents.rename (hx : Represents u f K j x)
    (h : Valid u f K) (hf : Imm f) (A : Axes) (U : Angles) :
    Represents u f (K.rename A U) (j ∘ A.π) x := by
  filter_upwards [hx] with a ha
  filter_upwards [ha] with η hη
  rwa [h.renamed_map hf]

theorem rename_velocity (K : Kit) (A : Axes) (U : Angles) (i : J) :
    (K.rename A U).velocity i = K.velocity (A.π i) := by
  have hh : (fun q => (K.rename A U).tube i (q,0)) = fun q => K.tube (A.π i) (q,0) := by
    funext q
    change K.tube _ (q,U.turn i 0) = _
    rw [map_zero]
  rw [Kit.velocity,hh];rfl

theorem Valid.rename_bits (h : Valid u f K) (hf : Imm f) (A : Axes) (U : Angles) :
    Kit.bits f (K.rename A U) = Kit.bits f K ∘ A.π := by
  funext i
  apply Signed.eq
  apply ((h.rename hf A U).signed_iff hf i (h.smooth_foot (A.π i)) (h.polar_ne hf _)
    (by simp [Kit.rename])).mpr
  rw [rename_velocity]
  exact h.truth hf (A.π i)

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Valid.renamed_map
#print axioms SphereQ.Attachments.Valid.rename_bits
