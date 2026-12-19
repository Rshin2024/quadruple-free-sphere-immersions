import ReadSwitch

/-!
# Evaluating the signed models in the two chamber cases

At a prescribed comparison scale we choose a positive width on the
constant tail of the placement class. The inner comparison uses the
omitted fifth sphere as a wall and switches the specified ordinary
finger before reading the result in the chamber of the puncture.
-/

noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace SphereQ.Insertion
open Attachments (Kit Valid Fits Represents twist)
open TestSpheres (Param Ready)
open Mount (Window Signs air)
open SphereQ.Convert (Converted)

variable {a : Y} {D : Operations a} {F : Map} {G : ℝ → Map} {K : Kit} {L : ℝ}
  {Y₀ : Y} {c d : FourBits} {j k : Fin 4}

theorem read_converted (h : Converted ({a}ᶜ) F G Y₀ c k L K)
    (heval : ∀ x z : Pointed a, At ({a}ᶜ) F x →
      Represents ({a}ᶜ) F K (Convert.join L) z → z = D (count d) (d k) x) :
    ∃ η, ChartMovie.widthOK L η ∧ Evaluated D d k F (G η) := by
  have hw := Convert.widths h.sized.positive
  by_cases hm : ∃ x, At ({a}ᶜ) F x
  · obtain ⟨x,hx⟩ := hm
    obtain ⟨z,hz⟩ := h.valid.represents hx.good isClosed_singleton.isOpen_compl h.fits
    obtain ⟨η,hη,ha⟩ := (hw.and
      (h.sized.original_class h.valid hx.good isClosed_singleton.isOpen_compl hz)).exists
    rw [h.apply _ hη] at ha
    exact ⟨η,hη,fun y hy => (heval y z hy hz) ▸ ha⟩
  · obtain ⟨η,hη⟩ := hw.exists
    exact ⟨η,hη,fun x hx => (hm ⟨x,hx⟩).elim⟩

theorem read_exterior (hD : Reads D) (h : Converted ({a}ᶜ) F G Y₀ c k L K)
    (hpath : JoinedIn (range F)ᶜ a Y₀) :
    ∃ η, ChartMovie.widthOK L η ∧ Evaluated D c k F (G η) := by
  rw [← h.center] at hpath
  apply read_converted h
  intro x z hx hz
  rw [← h.signs,← h.bubble]
  exact hD hx h.valid hpath h.fits hz

variable {f : Map} {x : S} {W : Window f x ({a}ᶜ)} {b : Signs} {i : Fin 5}
  {q : Param} {X : Y} {t : ℝ}

theorem read_interior (hD : Reads D) (hU : LocalUnique a)
    (hf : Imm f) (hq : Ready q) (hair : air X)
    (h : Converted ({a}ᶜ) (W.slice 0 5 q b) G (W.world X)
      (assign twist x b ∘ i.succAbove) k L K)
    (he : W.WallExit a q b i X t) (hne : j ≠ k) (hop : b (i.succAbove j) ≠ b i) :
    ∃ η, ChartMovie.widthOK L η ∧
      Evaluated D (flip (assign twist x b ∘ i.succAbove) j) k (W.slice 0 5 q b) (G η) := by
  apply read_converted h
  intro c z hc hz
  let F := W.slice 0 5 q b
  obtain ⟨y,hy,hy'⟩ := he.single
  have hsingle : ∀ w, F w = F y → w = y := fun w hw => hy' w (hw.trans hy)
  obtain ⟨C,R,hR,hwall⟩ := WallSwitch.wall_exists hc.good.imm hsingle
    (isClosed_singleton.isOpen_compl.mem_nhds (hc.good.inside y))
  have H := hwall (R/2) ⟨half_pos hR,half_lt_self hR⟩
  refine read_across hD hU hc h.valid h.fits hz h.signs h.bubble hne H ?_
  intro s
  have hbit : (assign twist x b ∘ i.succAbove) j = !(assign twist x b i) := by
    have hh := assign_ne twist x hop
    rw [comp_apply]
    revert hh
    cases assign twist x b (i.succAbove j) <;> cases assign twist x b i <;> decide
  rw [h.center,hbit,Bool.not_not]
  exact exit_sides hf hc.good.imm hq hair he hy H s

end SphereQ.Insertion
end
#print axioms SphereQ.Insertion.read_interior
#print axioms SphereQ.Insertion.read_exterior
