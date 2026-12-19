import EventCoverage

/-!
# Actual codes for the isolated comparison movie

The old image determines two plane coordinates once its source patch
is known. Choosing codes up to radius 60L gives locally constant labels
on the whole affected region, with no regularity assumption on the
choice function.
-/

noncomputable section
open Set Filter MarkedDisks ChartMovie.Pasting
open scoped Topology
namespace ChartMovie.Crossing

variable {S : Type*} {f : ℝ → S → Pt} {U : Fin 4 → Set S} {a : Fin 3 → ℝ}
  {L t : ℝ} {x : S} {q : Planes}

def Assign (f : ℝ → S → Pt) (U : Fin 4 → Set S) (a : Fin 3 → ℝ) (L t : ℝ)
    (x : S) (q : Planes) : Prop :=
  normSq (f t x) ≤ (60*L)^2 ∧ x ∈ U (label q) ∧ baseline a L t q = f t x

open Classical in
def codes (f : ℝ → S → Pt) (U : Fin 4 → Set S) (a : Fin 3 → ℝ) (L t : ℝ)
    (x : S) : Option Planes :=
  if h : ∃ q, Assign f U a L t x q then some h.choose else none

def patchIndex (i : Fin 4) : Option (Fin 3) :=
  Fin.lastCases (motive := fun _ => Option (Fin 3)) none some i

theorem code_label (q : Planes) : ∃ p : Plane, q = code (patchIndex (label q)) p := by
  rcases q with ⟨i,p⟩|p
  · exact ⟨p,by rw [label,patchIndex,Fin.lastCases_castSucc]; rfl⟩
  · exact ⟨p,by rw [label,patchIndex,Fin.lastCases_last]; rfl⟩

variable [TopologicalSpace S]

theorem Patches.patch_eq (h : Patches U) {i j : Fin 4} (hi : x ∈ U i) (hj : x ∈ U j) :
    i = j := by
  by_contra hn
  exact disjoint_left.mp (h.disjoint i j hn) hi hj

theorem Covered.code_iff (h : Covered f U a L) :
    codes f U a L t x = some q ↔ Assign f U a L t x q := by
  unfold codes
  split
  · rename_i he
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact he.choose_spec
    · intro hq
      have hr := he.choose_spec
      exact baseline_unique h.signs (h.patches.patch_eq hr.2.1 hq.2.1)
        (hr.2.2.trans hq.2.2.symm)
  · rename_i he
    exact iff_of_false (by simp) (fun hq => he ⟨q,hq⟩)

theorem Covered.code_in_patch (h : Covered f U a L) {i : Fin 4} (hi : x ∈ U i)
    (hx : normSq (f t x) ≤ (60*L)^2) :
    ∃ p : Plane, codes f U a L t x = some (code (patchIndex i) p) := by
  have hb := (h.fibres t (f t x) hx).2 i
  obtain ⟨q,hq,he⟩ := hb.iff.mpr ⟨x,hi,rfl⟩
  obtain ⟨p,hp⟩ := code_label q
  rw [hq] at hp
  refine ⟨p,?_⟩
  rw [← hp,h.code_iff]
  exact ⟨hx,hq.symm ▸ hi,he⟩

theorem Covered.only (h : Covered f U a L) (hx : codes f U a L t x = none) :
    (60*L)^2 < normSq (f t x) := by
  by_contra! he
  obtain ⟨i,hi⟩ := (h.fibres t (f t x) he).1 x rfl
  obtain ⟨p,hp⟩ := h.code_in_patch hi he
  rw [hx] at hp
  contradiction

theorem Covered.chart (h : Covered f U a L) : Chart f (codes f U a L) a L := by
  constructor
  · intro t
    refine ⟨Function.injective_id,?_,?_,?_,?_⟩
    · intro x y q hx hy
      have h₁ := h.code_iff.mp hx
      have h₂ := h.code_iff.mp hy
      exact ((h.fibres t (f t x) h₁.1).2 (label q)).unique x h₁.2.1 y h₂.2.1 rfl
        (h₂.2.2.symm.trans h₁.2.2)
    · intro x q hx
      exact (h.code_iff.mp hx).2.2.symm
    · intro x hx
      rintro ⟨X,hX,he⟩
      change X = f t x at he
      rw [he] at hX
      exact (h.only hx).not_ge (hX.trans (by nlinarith [sq_nonneg L]))
    · intro X hX
      apply h.exterior
      intro hz
      exact hX ⟨0,by simp [normSq]; positivity,hz.symm⟩
  · intro t q hq
    have hb := (h.fibres t (baseline a L t q) hq).2 (label q)
    obtain ⟨x,hx,he⟩ := hb.iff.mp ⟨q,rfl,rfl⟩
    change f t x = baseline a L t q at he
    exact ⟨x,h.code_iff.mpr ⟨by rw [he]; exact hq,hx,he.symm⟩⟩
  · exact fun _ _ hx => h.only hx

/-- Patch membership is open and independent of time. The strict gap
between the two radii keeps the label constant locally in both variables. -/
theorem Covered.local_labels (h : Covered f U a L) :
    ∀ t x, normSq (f t x) ≤ (21*L)^2 →
      ∃ i, ∀ᶠ z in 𝓝 (t,x), ∃ p : Plane,
        codes f U a L z.1 z.2 = some (code i p) := by
  intro t x hx
  have hl : normSq (f t x) < (60*L)^2 := by nlinarith [sq_pos_of_pos h.positive]
  obtain ⟨i,hi⟩ := (h.fibres t (f t x) hl.le).1 x rfl
  have ht : Continuous (fun z : ℝ × S => normSq (f z.1 z.2)) := ns_cont.comp h.continuous
  have hsmall : ∀ᶠ z in 𝓝 (t,x), normSq (f z.1 z.2) < (60*L)^2 :=
    (ht.tendsto (t,x)).eventually (gt_mem_nhds hl)
  have hpatch : ∀ᶠ z in 𝓝 (t,x), z.2 ∈ U i :=
    (continuous_snd.tendsto (t,x)).eventually ((h.patches.open_sets i).eventually_mem hi)
  refine ⟨patchIndex i,?_⟩
  filter_upwards [hpatch,hsmall] with z hz hs
  exact h.code_in_patch hz hs.le

end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.Covered.chart
#print axioms ChartMovie.Crossing.Covered.local_labels
