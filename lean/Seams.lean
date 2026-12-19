import Pasting
import FarTriples
import Sleeves

/-!
# Sufficient chart hypotheses for the local substitution, including seams

Work after the ambient straightening. S may be any source with coordinate
parametrizations; no quotient by sheet labels is taken. A code on a source
point is a label and the plane coordinates of that point in its own sheet.
On the transition locus the coding must be *locally smooth* in the source
coordinates and time. Pointwise recovery of the old image is insufficient.

The input consists of the old family, its isolated event data, smooth codes,
and coverage of the original chart. The output gives regularity of the
replacement, absence of quadruples and exact multiplicities in the ball.
This is conditional on such coordinates, not a chart existence theorem.
-/
noncomputable section
open Set Filter Metric MarkedDisks
open scoped ContDiff Topology
namespace ChartMovie.Pasting
variable {L η t : ℝ} {a : Fin 3 → ℝ} {S : Type*} {F : Event}

def code : Option (Fin 3) → Plane → Planes
  | some i, p => .inl (i,p)
  | none, p => .inr p

def piece (F : Event) (i : Option (Fin 3)) (t : ℝ) (p : Plane) :=
  F t (code i p)

theorem piece_regular (hF : LocalComparison a L η F) (i : Option (Fin 3)) :
    RegularSheet (piece F i) := by
  cases i with
  | none => exact hF.added
  | some i => exact hF.retained i

def substitute (f : ℝ → S → Pt) (c : ℝ → S → Option Planes) (F : Event) (t : ℝ) :=
  paste (f t) id (c t) (F t)

def RegularAt (g : ℝ → S → Pt) (φ : Plane → S) (z : ℝ × Plane) : Prop :=
  ContDiffAt ℝ ∞ (fun u : ℝ × Plane => g u.1 (φ u.2)) z ∧
  Function.Injective (fderiv ℝ (g z.1 ∘ φ) z.2)

def SmoothCodeAt (c : ℝ → S → Option Planes) (φ : Plane → S) (z : ℝ × Plane) : Prop :=
  ∃ (i : Option (Fin 3)) (u : ℝ → Plane → Plane),
    ContDiffAt ℝ ∞ (fun w : ℝ × Plane => u w.1 w.2) z ∧
    Function.Injective (fderiv ℝ (u z.1) z.2) ∧
    ∀ᶠ w in 𝓝 z, c w.1 (φ w.2) = some (code i (u w.1 w.2))

variable {f : ℝ → S → Pt} {c : ℝ → S → Option Planes}
  {φ : Plane → S} {p : Plane}

theorem congr_regular {g : ℝ → S → Pt} {G : ℝ → Plane → Pt}
    (heq : ∀ᶠ w in 𝓝 (t,p), g w.1 (φ w.2) = G w.1 w.2)
    (hs : ContDiffAt ℝ ∞ (fun w : ℝ × Plane => G w.1 w.2) (t,p))
    (hi : Function.Injective (fderiv ℝ (G t) p)) : RegularAt g φ (t,p) := by
  refine ⟨hs.congr_of_eventuallyEq heq,?_⟩
  have hc : Tendsto (fun x => (t,x)) (𝓝 p) (𝓝 (t,p)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hh : g t ∘ φ =ᶠ[𝓝 p] G t := hc.eventually heq
  change Function.Injective (fderiv ℝ (g t ∘ φ) p)
  rw [hh.fderiv_eq]
  exact hi

theorem at_code (hF : LocalComparison a L η F)
    (hc : SmoothCodeAt c φ (t,p)) :
    RegularAt (substitute f c F) φ (t,p) := by
  obtain ⟨i,u,hu,hi,heq⟩ := hc
  have hr := piece_regular hF i
  have hs : ContDiffAt ℝ ∞ (fun w : ℝ × Plane => piece F i w.1 (u w.1 w.2)) (t,p) :=
    hr.smooth.contDiffAt.comp (t,p) (f:=fun w : ℝ × Plane => (w.1,u w.1 w.2))
      (contDiffAt_fst.prodMk hu)
  have hu' : ContDiffAt ℝ ∞ (u t) p :=
    hu.comp p (f:=fun x => (t,x)) (contDiffAt_const.prodMk contDiffAt_id)
  have hd : ContDiff ℝ ∞ (piece F i t) :=
    hr.smooth.comp (f:=fun x => (t,x)) (contDiff_const.prodMk contDiff_id)
  apply congr_regular (G:=fun t => piece F i t ∘ u t) _ hs
  · rw [fderiv_comp p (hd.differentiable (by simp) _) (hu'.differentiableAt (by simp))]
    exact (hr.rank _ _).comp hi
  · filter_upwards [heq] with w hw
    simp [substitute,paste,hw,piece]

/-- The original images up to radius 60L are covered sheet by sheet.
The coding can change discontinuously at the edges of large charts. -/
structure Chart (f : ℝ → S → Pt) (c : ℝ → S → Option Planes) (a : Fin 3 → ℝ) (L : ℝ) :
    Prop where
  iso : ∀ t, Isolated (f t) id (c t) a L t
  cover : ∀ t p, normSq (baseline a L t p) ≤ (60*L)^2 → ∃ x, c t x = some p
  only : ∀ t x, c t x = none → (60*L)^2 < normSq (f t x)

theorem ns_cont : Continuous normSq := by
  exact ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
    ((continuous_snd.comp continuous_snd).pow 2)

theorem fixed_at (H : Chart f c a L) (hF : LocalComparison a L η F)
    (x : S) (hx : (21*L)^2 < normSq (f t x)) :
    substitute f c F t x = f t x := by
  by_contra ne
  obtain ⟨X,hX,he⟩ := (changed (H.iso t) hF x ne).1
  change X = f t x at he
  rw [he] at hX
  exact hx.not_ge hX

/-- Near a seam we do not differentiate the coding. Both formulas agree
on an open neighborhood because the old image lies beyond the support. -/
theorem seam (H : Chart f c a L) (hF : LocalComparison a L η F)
    (hold : RegularAt f φ (t,p)) (hout : (21*L)^2 < normSq (f t (φ p))) :
    RegularAt (substitute f c F) φ (t,p) := by
  have hs : ContinuousAt (fun w : ℝ × Plane => normSq (f w.1 (φ w.2))) (t,p) :=
    ns_cont.continuousAt.comp hold.1.continuousAt
  refine congr_regular (G:=fun t => f t ∘ φ) ?_ hold.1 hold.2
  filter_upwards [hs.eventually (lt_mem_nhds hout)] with w hw
  exact fixed_at H hF _ hw

theorem regular_at (H : Chart f c a L) (hF : LocalComparison a L η F)
    (hold : RegularAt f φ (t,p))
    (hc : normSq (f t (φ p)) ≤ (21*L)^2 → SmoothCodeAt c φ (t,p)) :
    RegularAt (substitute f c F) φ (t,p) := by
  rcases le_or_gt (normSq (f t (φ p))) ((21*L)^2) with h|h
  · exact at_code hF (hc h)
  · exact seam H hF hold h

theorem sub_at {x : S} {q : Planes} (hc : c t x = some q) :
    substitute f c F t x = F t q := by
  simp [substitute,paste,hc]

theorem multiplicity (H : Chart f c a L) (hF : LocalComparison a L η F)
    (t : ℝ) (n : ℕ) (X : Pt) (hx : normSq X ≤ (60*L)^2) :
    (∃ u : Fin n → S, Function.Injective u ∧ ∀ i, substitute f c F t (u i) = X) ↔
    (∃ v : Fin n → Planes, Function.Injective v ∧ ∀ i, F t (v i) = X) := by
  constructor
  · rintro ⟨u,hu,he⟩
    have data (i) : ∃ p, c t (u i) = some p ∧ F t p = X := by
      cases hv : c t (u i) with
      | none =>
        have hh := H.only t _ hv
        have he' : f t (u i) = X := by simpa [substitute,paste,hv] using he i
        rw [he'] at hh
        exact (hh.not_ge hx).elim
      | some p => exact ⟨p,rfl,(sub_at hv).symm.trans (he i)⟩
    choose v hv hi using data
    refine ⟨v,?_,hi⟩
    intro i j hij
    exact hu ((H.iso t).unique _ _ _ (hv i) (by rw [hv,hij]))
  · rintro ⟨v,hv,he⟩
    have small (i) : normSq (baseline a L t (v i)) ≤ (60*L)^2 := by
      by_cases hh : F t (v i) = baseline a L t (v i)
      · rw [←hh,he];exact hx
      · exact (hF.support _ _ hh).1.trans (by nlinarith [sq_nonneg L])
    choose u hu using fun i => H.cover t _ (small i)
    refine ⟨u,?_,fun i => (sub_at (hu i)).trans (he i)⟩
    intro i j hij
    apply hv
    exact Option.some.inj ((hu i).symm.trans (by rw [hij,hu]))

theorem chart_eight (H : Chart f c a L) (hF : LocalComparison a L η F)
    (hL : 0 < L) (ht : 2 ≤ t) :
    {X | normSq (X - pole L) ≤ (L/3)^2 ∧
      MarkedRound.ThreeAt (substitute f c F t) X}.ncard = 8 := by
  rw [← hF.count t ht]
  congr 1
  ext X
  refine and_congr_right fun hx => multiplicity H hF t 3 X ?_
  exact (small_near_pole hL hx).le.trans (by nlinarith [sq_nonneg L])

theorem pre_event (H : Chart f c a L) (hF : LocalComparison a L η F)
    (ht : t ≤ -2) : substitute f c F t = f t := by
  funext x
  cases hc : c t x with
  | none => simp [substitute,paste,hc]
  | some p => rw [sub_at hc,hF.start t ht,(H.iso t).original x p hc];rfl

theorem post_event (H : Chart f c a L) (hF : LocalComparison a L η F)
    (ht : 2 ≤ t) (q : Planes) (hq : normSq (target a L η q) ≤ (60*L)^2) :
    ∃! x, c t x = some q ∧ substitute f c F t x = target a L η q := by
  have hb : normSq (baseline a L t q) ≤ (60*L)^2 := by
    by_cases hh : F t q = baseline a L t q
    · rw [← hh,hF.finish t ht];exact hq
    · exact (hF.support _ _ hh).1.trans (by nlinarith [sq_nonneg L])
  obtain ⟨x,hx⟩ := H.cover t q hb
  exact ⟨x,⟨hx,by rw [sub_at hx,hF.finish t ht]⟩,fun y hy => (H.iso t).unique _ _ _ hy.1 hx⟩

/-- With an isolated chart, local smooth source coordinates and the
original family regular, the concrete replacement is regular on each
source chart, has no four distinct preimages, agrees at the beginning,
and realizes all labelled target points in the event ball at the end. -/
theorem smooth_substitution (H : Chart f c a L) (hL : 0 < L)
    (he : widthOK L η) (ha : signOK a) :
    let G := substitute f c (complete hL he a)
    (∀ t X, NoFourAt (G t) X) ∧
    (∀ (φ : Plane → S) t p, RegularAt f φ (t,p) →
      (normSq (f t (φ p)) ≤ (21*L)^2 → SmoothCodeAt c φ (t,p)) →
      RegularAt G φ (t,p)) ∧
    (∀ t ≤ -2, G t = f t) ∧
    (∀ t ≥ 2, ∀ q, normSq (target a L η q) ≤ (60*L)^2 →
      ∃! x, c t x = some q ∧ G t x = target a L η q) ∧
    (∀ t ≥ 2, {X | normSq (X - pole L) ≤ (L/3)^2 ∧ MarkedRound.ThreeAt (G t) X}.ncard = 8) := by
  have hF := local_comparison hL he ha
  exact ⟨fun t => avoids (H.iso t) hF,
    fun _ _ _ hold hc => regular_at H hF hold hc,
    fun _ ht => pre_event H hF ht,
    fun _ ht => post_event H hF ht,
    fun _ ht => chart_eight H hF hL ht⟩

/-- The full terminal count is local to the event chart. Other parts
of the original immersion may have further triples. -/
theorem chart_twelve (H : Chart f c a L) (hL : 0 < L) (he : widthOK L η) (ha : signOK a)
    (ht : 2 ≤ t) :
    {X | normSq X ≤ (60*L)^2 ∧
      MarkedRound.ThreeAt (substitute f c (complete hL he a) t) X} = twelvePoints a L ∧
    (twelvePoints a L).ncard = 12 := by
  have h := explicit_twelve ha hL he ht
  refine ⟨Eq.trans ?_ h.1,h.2⟩
  ext X
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hs,hx⟩
    exact (multiplicity H (local_comparison hL he ha) t 3 X hs).mp hx
  intro hx
  have hh : X ∈ {Y | MarkedRound.ThreeAt (complete hL he a t) Y} := hx
  rw [full_locus ha hL he ht] at hh
  exact ⟨hh.1,(multiplicity H (local_comparison hL he ha) t 3 X hh.1).mpr hx⟩

/-- The four prescribed circles survive on the original source with
their labels and without extra preimages. -/
theorem chart_ports (H : Chart f c a L) (hL : 0 < L) (he : widthOK L η) (ha : signOK a)
    (ht : 2 ≤ t) (i : Fin 4) (X : Pt) :
    let g := substitute f c (complete hL he a)
    Sleeves.circle a L η (Sleeves.cutDistance L η) i X ↔
      normSq (X - pole L) = (L/3)^2 ∧
      ∃ x q, c t x = some q ∧ label q = i ∧ g t x = X ∧ ∀ y, g t y = X → y = x := by
  have hF := local_comparison hL he ha
  constructor
  · intro hc
    have hs := ((Sleeves.port_iff ha hL he ht i X).mpr hc).1
    have hb : normSq X ≤ (60*L)^2 :=
      (small_near_pole hL hs.le).le.trans (by nlinarith [sq_nonneg L])
    obtain ⟨q,hq,_,heq,hu⟩ := Sleeves.unique_preimage ha hL he ht
      (Sleeves.cut_band hL he) hc
    obtain ⟨x,⟨hx,hg⟩,_⟩ := post_event H hF ht q (by rw [←hF.finish t ht,heq];exact hb)
    rw [← hF.finish t ht,heq] at hg
    refine ⟨hs,x,q,hx,hq,hg,?_⟩
    intro y hy
    cases hcy : c t y with
    | none =>
      have hold : f t y = X := by simpa [substitute,paste,hcy] using hy
      have hk := H.only t y hcy
      rw [hold] at hk
      exact (hk.not_ge hb).elim
    | some r =>
      have hr : r = q := hu r ((sub_at hcy).symm.trans hy)
      exact (H.iso t).unique _ _ _ (by rw [hcy,hr]) hx
  · rintro ⟨hs,x,q,hc,hq,hg,_⟩
    exact (Sleeves.port_iff ha hL he ht i X).mp ⟨hs,q,hq,(sub_at hc).symm.trans hg⟩

/-- The hypotheses can in particular be realized by the straightened
planes with their original coordinates. -/
theorem identity_chart (hL : 0 < L) (he : widthOK L η) (ha : signOK a) :
    Chart (baseline a L) (fun _ => some) a L := by
  constructor
  · intro t
    refine ⟨Function.injective_id,?_,?_,?_,?_⟩
    · intro x y p hx hy
      exact Option.some.inj (hx.trans hy.symm)
    · intro x p hx
      rw [Option.some.inj hx]
      rfl
    · intro x h
      contradiction
    · intro y hy p hdiff hp
      apply no_four ha hL he t p hdiff y
      intro i
      by_cases h : complete hL he a t (p i) = baseline a L t (p i)
      · exact h.trans (hp i)
      exact (hy ⟨_,(compact_change ha hL he t (p i) h).1,hp i⟩).elim
  · exact fun _ p _ => ⟨p,rfl⟩
  · intro _ _ h
    contradiction

theorem identity_smooth (i : Option (Fin 3)) (t : ℝ) (p : Plane) :
    SmoothCodeAt (fun _ => some) (code i) (t,p) := by
  refine ⟨i,fun _ => id,contDiffAt_snd,?_,Eventually.of_forall fun _ => rfl⟩
  change Function.Injective (fderiv ℝ (id : Plane → Plane) p)
  rw [fderiv_id]
  exact Function.injective_id

/-- The port is also a regular level in every genuine smooth source
chart. An ambient coordinate change need not preserve round spheres. -/
theorem source_transverse (H : Chart f c a L) (hL : 0 < L) (he : widthOK L η)
    (ha : signOK a) (ht : 2 ≤ t)
    (hc : normSq (f t (φ p)) ≤ (21*L)^2 → SmoothCodeAt c φ (t,p))
    (hs : normSq (substitute f c (complete hL he a) t (φ p) - pole L) = (L/3)^2) :
    Function.Surjective (fderiv ℝ
      (fun x => normSq (substitute f c (complete hL he a) t (φ x) - pole L)) p) := by
  let F := complete hL he a
  have hF := local_comparison hL he ha
  have hsmall : normSq (f t (φ p)) ≤ (21*L)^2 := by
    by_contra! hh
    rw [fixed_at H hF _ hh] at hs
    nlinarith only [hh,small_near_pole hL hs.le,sq_nonneg L]
  obtain ⟨i,u,hu,hi,hev⟩ := hc hsmall
  have hm : c t (φ p) = some (code i (u t p)) := hev.self_of_nhds
  rw [sub_at hm] at hs
  let G := fun v => normSq (piece F i t v - pole L)
  have hg : Function.Surjective (fderiv ℝ G (u t p)) := by
    have h := Sleeves.port_regular ha hL he ht hs
    cases i <;> exact h
  have hd : DifferentiableAt ℝ G (u t p) := by
    by_contra hne
    rw [fderiv_zero_of_not_differentiableAt hne] at hg
    obtain ⟨x,hx⟩ := hg 1
    simp at hx
  have hu' : ContDiffAt ℝ ∞ (u t) p :=
    hu.comp p (f:=fun x => (t,x)) (contDiffAt_const.prodMk contDiffAt_id)
  have hc' : Tendsto (fun x => (t,x)) (𝓝 p) (𝓝 (t,p)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hp : (fun x => normSq (substitute f c F t (φ x) - pole L)) =ᶠ[𝓝 p] G ∘ u t := by
    filter_upwards [hc'.eventually hev] with x hx
    rw [sub_at (show c t (φ x) = some (code i (u t x)) from hx)]
    rfl
  have hi' : Function.Surjective (fderiv ℝ (u t) p) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ (u t) p).toLinearMap)).mp hi
  change Function.Surjective (fderiv ℝ
    (fun x => normSq (substitute f c F t (φ x) - pole L)) p)
  rw [hp.fderiv_eq,fderiv_comp p hd (hu'.differentiableAt (by simp))]
  exact hg.comp hi'

end ChartMovie.Pasting
end
#print axioms ChartMovie.Pasting.seam
#print axioms ChartMovie.Pasting.regular_at
#print axioms ChartMovie.Pasting.multiplicity
#print axioms ChartMovie.Pasting.smooth_substitution
#print axioms ChartMovie.Pasting.chart_twelve
#print axioms ChartMovie.Pasting.chart_ports
#print axioms ChartMovie.Pasting.identity_chart
#print axioms ChartMovie.Pasting.identity_smooth
#print axioms ChartMovie.Pasting.source_transverse
