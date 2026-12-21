module

public import Progression344

@[expose] public section

/-! A progression chart for all but two positions of a critical
product, including any given additional rank-one functional. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]


def distinguishes (X : Code K I) (S : Set I) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ x ∈ X, x i = 0 ∧ x j ≠ 0

structure Table (X Y : Code K I) (S : Set I) (p s l : Reader K I) : Prop where
  critical : Critical X Y
  pos : Position X Y p s l
  liveX : ∀ i ∈ S, active X i
  liveY : ∀ i ∈ S, active Y i
  separate : distinguishes X S
  extra : ∀ i ∈ S, ∃ x ∈ X, x i = 0 ∧ p x ≠ 0

structure Chart (X : Code K I) (S : Set I) (r : Sequence K I) : Prop where
  span : Spans X r
  coords : ∀ i ∈ S, ∃ t : K, Moments r (LinearMap.proj i) t

variable {X Y : Code K I} {p s l : Reader K I} {S : Set I}
variable (q : Table X Y S p s l)
include q

theorem Table.shorten (i : I) (hi : i ∈ S) (two : 2 ≤ finrank K Y) :
    Table X (cut Y i) (S \ {i}) p s l := by
  have lx := q.liveX i hi
  have ly := q.liveY i hi
  refine ⟨(cut_pair q.critical lx ly two).1,
    keep_position q.critical lx ly two q.pos (q.extra i hi),
    fun j hj => q.liveX j hj.1,?_,
    fun x hx y hy => q.separate x hx.1 y hy.1,fun j hj => q.extra j hj.1⟩
  intro j hj
  exact keep_active q.critical lx ly two j (q.liveX j hj.1) (q.liveY j hj.1)
    (q.separate i hi j hj.1 (fun e => hj.2 (Set.mem_singleton_iff.mpr e.symm)))

theorem Table.live [Infinite K] : ∃ y : Y, s y.val ≠ 0 ∧ ∀ i ∈ S, y.val i ≠ 0 := by
  let G : Option (↥S) → Submodule K Y
    | none => (s.domRestrict Y).ker
    | some i => (coordinateEval Y i.val).ker
  have proper (i) : G i ≠ ⊤ := by
    intro e
    cases i with
    | none =>
      obtain ⟨w,hw,nz⟩ := q.pos.right
      exact nz (show (⟨w,hw⟩ : Y) ∈ G none by rw [e];exact Submodule.mem_top)
    | some j =>
      obtain ⟨w,hw,nz⟩ := q.liveY _ j.property
      exact nz (show (⟨w,hw⟩ : Y) ∈ G (some j) by rw [e];exact Submodule.mem_top)
  obtain ⟨y,hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top G proper
  exact ⟨y,hy none,fun i hi => hy (some ⟨i,hi⟩)⟩

theorem Table.chart [IsAlgClosed K] (dx : finrank K X = 6) (dy : finrank K Y = 2) :
    ∃ r, Chart X S r ∧ ∃ t, Moments r p t := by
  obtain ⟨y,ne,live⟩ := q.live
  have yn : y ≠ 0 := by
    intro h
    exact ne (by rw [h,Submodule.coe_zero,map_zero])
  obtain ⟨r,w,span,step⟩ := progression q.critical dx dy y yn
  refine ⟨r,⟨span,?_⟩,_,moments span y w step q.pos ne⟩
  intro i hi
  exact ⟨_,moments span y w step (coord_position (q.liveX i hi) (q.liveY i hi)) (live i hi)⟩

theorem Table.double_cut [IsAlgClosed K] (dx : finrank K X = 6) (dy : finrank K Y = 4)
    (i j : I) (hi : i ∈ S) (hj : j ∈ S) (ne : j ≠ i) :
    ∃ r, Chart X ((S \ {i}) \ {j}) r ∧ ∃ t, Moments r p t := by
  have t := q.shorten i hi (by omega)
  have d := cut_dim (q.liveY i hi)
  have jh : j ∈ S \ {i} := ⟨hj,ne⟩
  have e := cut_dim (t.liveY j jh)
  exact (t.shorten j jh (by omega)).chart dx (by omega)

end
end Rect33.Two

#print axioms Rect33.Two.Table.double_cut

