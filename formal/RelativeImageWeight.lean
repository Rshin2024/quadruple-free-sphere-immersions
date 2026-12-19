import RelativeImageSign

/-!
# Signed weight comparison for unparametrized rims

All signs changing with a reparametrization are computed here, including
the choice of side of the fourth disk. The comparison uses only regular
embedded endpoint images on the closed disks.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative.Model

structure Related (R u : ℝ) (f : TripleMap) (g : Plane → Pt)
    (f' : TripleMap) (g' : Plane → Pt) (r : Fin 3 → Plane → Plane) (s : Plane → Plane)
    (μ : Fin 3 → ℝ) (ν : ℝ) : Prop where
  first : ∀ i, Signed (footprint R 0) (f i) (f' i) (r i) (μ i)
  last : Signed (footprint R u) g g' s ν

variable {R u : ℝ} {a : Fin 3 → ℝ} {f f' : TripleMap} {g g' : Plane → Pt}
  {r : Fin 3 → Plane → Plane} {s : Plane → Plane} {μ : Fin 3 → ℝ} {ν : ℝ}
  {F : TripleFilm} {G : Params → Pt} {h : ℝ → ℝ} {t : ℝ}

theorem relate (H : Motion (sphereBall R) (disks R) (closedDisks R) F
    (domain R h) (closedDomain R h) G) (ht : t ∈ time) (hu : h t = u) (hb : |u| < R)
    (M : ModelEnd R u a f' g') (P : SameImages R u (sheets F t) (slice G t) f' g') :
    ∃ r s μ ν, Related R u (sheets F t) (slice G t) f' g' r s μ ν := by
  subst u
  have hf (i) : ∃ r μ, Signed (footprint R 0) (sheets F t i) (f' i) r μ := by
    have h₀ := (H.first i).at_time ht
    rw [disks,closedDisks,disc_slice,closed_slice _ _ ht] at h₀
    refine (P.first i).signed h₀ (M.first i) ?_
    simpa using (abs_nonneg _).trans_lt hb
  choose r μ hr using hf
  have h₁ := H.last.at_time ht
  rw [disc_slice,closed_slice _ _ ht] at h₁
  obtain ⟨s,ν,hs⟩ := P.last.signed h₁ M.last hb
  exact ⟨r,s,μ,ν,hr,hs⟩

variable {p : TripleSource} {x : Pt}

theorem Related.jacobians (h : Related R u f g f' g' r s μ ν)
    (hp : p ∈ places (firstDomains R)) (c : Fin 3 → ℝ) :
    sgn (ordered f c p).det = κ μ * sgn (ordered f' c (change3 r p)).det := by
  let v := fun i => (fderiv ℝ (r i) (p i)).det
  have hn (i) : normal f i (p i) = v i • normal f' i (change3 r p i) := by
    rw [normal,(h.first i).derivative _ (hp i),ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,orient_comp]
    rfl
  have he : ordered f c p =
      Matrix.of (fun i j => v i * ordered f' c (change3 r p) i j) := by
    simp only [ordered,rows,hn]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hv (i) : sgn (v i) = μ i := (h.first i).det _ (hp i)
  rw [he,Matrix.det_mul_column,Fin.prod_univ_three]
  simp only [MarkedAdditional.product_sgn,hv,κ]

theorem Related.factor (h : Related R u f g f' g' r s μ ν) : κ μ ≠ 0 :=
  fun he => (sgn_nonzero μ (fun i => MarkedAdditional.sign_ne (h.first i).sign))
    (by rw [he];norm_num [sgn])

theorem Related.hit (h : Related R u f g f' g' r s μ ν)
    (hp : p ∈ places (firstDomains R)) (hz : difference f p = 0) :
    change3 r p ∈ places (firstDomains R) ∧ Hit f' (change3 r p) (image3 f p) :=
  ⟨fun i => (h.first i).bij.1 (hp i),
    fun i => ((h.first i).values _ (hp i)).symm.trans ((difference_zero _ _).mp hz i)⟩

theorem Related.transfer (h : Related R u f g f' g' r s μ ν) (M : ModelEnd R u a f' g')
    (P : SameImages R u f g f' g') : Transverse R u f g := by
  refine ⟨fun i => (P.first i).embedded,P.last.embedded,P.last.rank,?_⟩
  intro p hp hz hn
  obtain ⟨hm,ht⟩ := h.hit hp hz
  have he := h.jacobians hp (fun _ => 1)
  rw [hn,show sgn 0 = 0 by norm_num [sgn]] at he
  exact (mul_ne_zero h.factor (sign_ne (M.regular.det _ hm ht.difference))) he.symm

theorem Related.common (h : Related R u f g f' g' r s μ ν) (x : Pt) :
    Common (firstDomains R) f x ↔ Common (firstDomains R) f' x :=
  forall_congr' fun i => by unfold firstDomains; rw [(h.first i).images]

theorem Related.weight_eq (h : Related R u f g f' g' r s μ ν)
    (M : ModelEnd R u a f' g') (P : SameImages R u f g f' g') (c : Fin 3 → ℝ) (ε : ℝ) :
    diskWeight R u f g c ε = κ μ * diskWeight R u f' g' c (ν*ε) := by
  classical
  unfold diskWeight Relative.weight
  rw [← smul_eq_mul,smul_finsum]
  apply finsum_congr
  intro z
  rw [smul_eq_mul]
  by_cases hx : Common (firstDomains R) f z
  · obtain ⟨p,hp,hz,he⟩ := (common_iff _ _ _).mp hx
    obtain ⟨hm,ht⟩ := h.hit hp hz
    have h₁ := term_at (h.transfer M P).first hp hz (sphereBall R) (footprint R u) g c ε
    have h₂ := term_at M.regular.first hm ht.difference (sphereBall R) (footprint R u) g' c (ν*ε)
    rw [he,h.jacobians hp,h.last.indicator] at h₁
    rw [show image3 f' (change3 r p) = image3 f p from ht 2,he] at h₂
    unfold firstDomains
    rw [h₁,h₂,mul_assoc]
  rw [term,if_neg hx,term,if_neg ((h.common z).not.mp hx),mul_zero]

end SphereQ.Relative.Model
end
