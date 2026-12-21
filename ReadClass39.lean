module

public import ZeroSupport39

@[expose] public section

/-! In a five-dimensional full response, no more than three
blocked labels can lie outside any chosen direction class. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


def same (a : Square K I) (η : V K) (i j : I) : Prop :=
  ∀ u, words a η u i = words a η u j

def outsideClass (a : Square K I) (η r : V K) (i : I) :=
  {j | words a η r j = 0 ∧ ¬same a η i j}

theorem common_cut [Infinite K] (prep : Prepared a η) (i : I) :
    ∃ s : V K, words a η s i = 0 ∧ ∀ j, ¬same a η i j → words a η s j ≠ 0 := by
  classical
  obtain ⟨p,hp⟩ := unit_row prep
  let B := {j | ¬same a η i j}
  let D : B → V K →ₗ[K] K := fun j =>
    (LinearMap.proj j.val).comp (words a η) - (LinearMap.proj i).comp (words a η)
  have proper (j : B) : (D j).ker ≠ ⊤ := by
    intro ht
    apply j.property
    intro u
    have h : words a η u j.val - words a η u i = 0 :=
      LinearMap.mem_ker.mp (show u ∈ (D j).ker by rw [ht];trivial)
    exact (sub_eq_zero.mp h).symm
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun j => (D j).ker) proper
  have e (k : I) : words a η (u - words a η u i • p) k = words a η u k - words a η u i := by
    rw [map_sub,map_smul,hp,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact ⟨_,(e i).trans (sub_self _),fun j h hz => hu ⟨j,h⟩ ((e j).symm.trans hz)⟩

theorem outside_small [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (many : 7 ≤ finrank K (fullZ a η)) (d : finrank K (planeValues a η) = 5)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i)
    (i : I) (zi : words a η r i = 0) : (outsideClass a η r i).ncard ≤ 3 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  obtain ⟨s,si,live⟩ := common_cut prep i
  let L := coordinateOrthogonal (nextImage a η r s).ker
  have low : finrank K L ≤ 1 := by
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    have e := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
      (V₂:=planeValues a η ⧸ (normalizedRead a η r).range) (nextImage a η r s)
    rw [show finrank K (V K) = 4 by simp [V]] at e
    have h := next_rank prep many d rn i (read i zi) zi si
    exact (show ∀ k j : ℕ, k + j = 4 → k ≤ 1 → 4-j ≤ 1 by omega) _ _ e h
  obtain ⟨H,hH,dh⟩ := extend_line L low
  apply off_line prep hr rn (fun _ h => h.1) H dh
  intro j hj
  apply (mem_matricesInto _ _).mpr
  exact le_trans ((mem_matricesInto _ _).mp (in_line j (read j hj.1) hj.1 (live j hj.2))) hH

end
end Length39
