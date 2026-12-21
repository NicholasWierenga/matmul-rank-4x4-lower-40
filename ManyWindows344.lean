module

public import WindowShift344

@[expose] public section

/-! Quadratic propagation along twelve directions in the same
two-column plane forces every original label to have rank one there. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable [IsAlgClosed K] {a : Rect K I} {η θ : V K}

omit [IsAlgClosed K] in
theorem compare_slots (P : Fin 12 → Reader K I) (t : Fin 12 → K)
    (live : ∀ j, ∃ x ∈ plane a η θ, P j x ≠ 0)
    (zero : ∀ j u, P j (rectWord a (η + t j • θ) u) = 0)
    (inj : Function.Injective t) : ∀ i j, i ≠ j → different (plane a η θ) (P i) (P j) := by
  have val (i : Fin 12) (u : Three K) :
      P i (rectWord a η u) = -(t i * P i (rectWord a θ u)) := by
    have h := zero i u
    rw [change_word,map_add,map_smul,smul_eq_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  intro i j ne
  have ex : ∃ u, P j (rectWord a θ u) ≠ 0 := by
    by_contra! h
    obtain ⟨_,hx,non⟩ := live j
    obtain ⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    exact non (by rw [map_add,val,h,h,mul_zero,neg_zero,zero_add])
  obtain ⟨u,hu⟩ := ex
  refine ⟨rectWord a (η + t i • θ) u,?_,zero i u,?_⟩
  · rw [← change_plane a η θ (t i)]
    exact Submodule.mem_sup_left ⟨u,rfl⟩
  rw [change_word,map_add,map_smul,smul_eq_mul,val,add_comm,← sub_eq_add_neg,← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (fun e => ne (inj e))) hu

theorem rank_one_on_plane (hr : Fintype.card I = 32) (q : Window a η θ)
    (sep : distinguishes (plane a η θ) Set.univ) (live : ∀ i, active (sharedB a η θ) i)
    (many : Set.Infinite {t : K | Good a (η + t • θ)}) (u v : Three K) (i : I) :
    rectWord a η u i * rectWord a θ v i = rectWord a θ u i * rectWord a η v i := by
  let F := Set.Infinite.natEmbedding _ many
  let t := fun j : Fin 12 => (F j.val).val
  have inj : Function.Injective t := by
    intro x y h
    exact Fin.ext (F.injective (Subtype.ext h))
  have ex (j : Fin 12) : ∃ p : Reader K I,
      (∀ u, p (rectWord a (η + t j • θ) u) = 0) ∧
      ∃ Y s l, Table (plane a η θ) Y Set.univ p s l ∧ finrank K Y = 4 := by
    have q' := q.shift (t j) (F j.val).property
    obtain ⟨p,s,l,table,off⟩ := q'.table (by rw [change_plane];exact sep)
      (by rw [change_shared];exact live)
    rw [change_plane] at table
    exact ⟨p,off,_,s,l,table,q'.critical.2.1⟩
  choose P zero table using ex
  have nz (j) : ∃ x ∈ plane a η θ, P j x ≠ 0 := by
    obtain ⟨_,_,_,d,_⟩ := table j
    exact d.pos.left
  have dif := compare_slots P t nz zero inj
  have val (j) (v : Three K) : P j (rectWord a η v) = -(t j * P j (rectWord a θ v)) := by
    have h := zero j v
    rw [change_word,map_add,map_smul,smul_eq_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have l (v : Three K) : rectWord a η v ∈ plane a η θ := Submodule.mem_sup_left ⟨v,rfl⟩
  have r (v : Three K) : rectWord a θ v ∈ plane a η θ := Submodule.mem_sup_right ⟨v,rfl⟩
  refine many_tables (plane_size a η θ q.nonzero q.out) P table dif hr (l u) (r v) (r u) (l v) ?_ i
  intro j
  unfold agrees
  rw [val,val]
  ring

end
end Rect33.Two

#print axioms Rect33.Two.rank_one_on_plane

