module

public import Defect344
public import PlaneNZ344
public import PlaneSeparate344
public import ManyWindows344

@[expose] public section

/-! Choosing the second column and obtaining a contradiction to the
crossed rank sum if every generic first column has high conductor. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

theorem crossed (h : Good a η) (hr : Fintype.card I = 32)
    (reg : regularLines a η θ)
    (minors : ∀ u v i, rectWord a η u i * rectWord a θ v i =
      rectWord a θ u i * rectWord a η v i) : False := by
  have low := Rank334.cross_sum a
  have small (i : I) : (a.U i).rank ≤ 1 := by
    obtain ⟨_,⟨u,rfl⟩,ne⟩ := h.live i
    let c := rectWord a θ u i / rectWord a η u i
    have eq : c • points a η i = points a θ i := by
      funext j
      have z := minors u (Pi.single j 1) i
      rw [rectWord_value a θ (Pi.single j 1) i,rectWord_value a η (Pi.single j 1) i,
        single_dotProduct,single_dotProduct,one_mul,one_mul] at z
      change c * points a η i j = points a θ i j
      apply mul_left_cancel₀ ne
      rw [← mul_assoc,show rectWord a η u i * c = _ from mul_div_cancel₀ _ ne]
      exact z.symm
    have top := reg i (Submodule.mem_span_singleton.mpr ⟨c,eq⟩)
    have sub : (a.U i).mulVecLin.range ≤ Submodule.span K {points a η i} := by
      rintro _ ⟨v,rfl⟩
      exact (show v ∈ lineTest a η i by rw [top];exact Submodule.mem_top)
    have pn : points a η i ≠ 0 := by
      intro e
      apply ne
      rw [rectWord_value,e,dotProduct_zero]
    change finrank K (a.U i).mulVecLin.range ≤ 1
    exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton pn)
  have total := low.trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => small i))
  simp [hr] at total

theorem first_choice [Infinite K] (f : MvPolynomial (Fin 4) K) (hf : f ≠ 0) :
    ∃ y, MvPolynomial.eval y f ≠ 0 ∧ initialSafe a y ∧
      ∀ G, y ∈ absent a G → absent a G = ⊤ := by
  obtain ⟨g,hg,gen⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) (absent a)
  obtain ⟨y,hy,safe⟩ := first_point a (f*g) (mul_ne_zero hf hg)
  rw [map_mul,mul_ne_zero_iff] at hy
  refine ⟨y,hy.1,safe,?_⟩
  intro G mem
  apply top_unique
  intro v _
  have e := gen y hy.2 G () (by rw [one_mulVec];exact mem) v
  rwa [one_mulVec] at e

theorem choose_plane [Infinite K] (hr : Fintype.card I = 32)
    (hn : a.toCoefficients.NonzeroTerms)
    (h : Good a η) (safe : initialSafe a η)
    (first_good : ∀ G, η ∈ absent a G → absent a G = ⊤) :
    ∃ y, Window a η y ∧ regularLines a η y ∧ distinguishes (plane a η y) Set.univ ∧
      ∀ i, active (sharedB a η y) i := by
  obtain ⟨L,proper,gate⟩ := common_gate a η hr h
  have ex (i : I) : ∃ u, rectWord a η u i ≠ 0 := by
    obtain ⟨_,⟨u,rfl⟩,ne⟩ := h.live i
    exact ⟨u,ne⟩
  choose r ne using ex
  let H := Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Submodule.span K {η})
    (Sum.elim (fun G => absent a G ⊔ Submodule.span K {η})
      (fun p : I × I => firstGate a η r p.1 p.2)))
  obtain ⟨g,hg,gen⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) H
  obtain ⟨y,hy,next,_,lines⟩ := second_point a η g hg
  have ok (j) (mem : y ∈ H j) : H j = ⊤ := by
    apply top_unique
    intro v _
    have e := gen y hy j () (by rw [one_mulVec];exact mem) v
    rwa [one_mulVec] at e
  have out : y ∉ Submodule.span K {η} := by
    intro mem
    have eq : Submodule.span K {η} = ⊤ := ok (.inr (.inl ())) mem
    have d : finrank K (Submodule.span K {η}) = 1 := finrank_span_singleton h.nonzero
    rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    omega
  have nz := plane_nz a η y first_good (fun G => ok (.inr (.inr (.inl G))))
  have q : Window a η y := ⟨h.nonzero,out,h.live,nz,gate y
    (fun mem => proper (ok (.inl ()) mem)),h.high,h.low y⟩
  have live := active_shared a η y safe next hn
  have sep := live_directions a η y hr q live safe next r ne
    (fun i j => ok (.inr (.inr (.inr (i,j)))))
  exact ⟨y,q,lines,sep,live⟩

theorem not_generically_good [IsAlgClosed K] (hr : Fintype.card I = 32)
    (hn : a.toCoefficients.NonzeroTerms)
    (g : MvPolynomial (Fin 4) K) (hg : g ≠ 0)
    (all : ∀ y, MvPolynomial.eval y g ≠ 0 → Good a y) : False := by
  obtain ⟨x,hx,safe,first⟩ := first_choice a g hg
  obtain ⟨y,q,reg,sep,live⟩ := choose_plane a x hr hn (all _ hx) safe first
  have many : Set.Infinite {t : K | Good a (x+t • y)} :=
    (infinitely_good x y g hx).mono (fun _ h => all _ h)
  exact crossed a x y (all _ hx) hr reg (rank_one_on_plane hr q sep live many)

end
end Rect33.Two

#print axioms Rect33.Two.not_generically_good

