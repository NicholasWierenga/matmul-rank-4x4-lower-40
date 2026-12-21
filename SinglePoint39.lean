module

public import Pure39

@[expose] public section

/-! In a one-dimensional extension of the base space, every
nonzero conductor word killed by a nonzero multiplier is a
point word. All such words belong to one line. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


variable (M N : Submodule K (I → K))

theorem single_point (dm : finrank K M = 4) (small : VeryShort M N) :
    finrank K (points M N) ≤ 1 := by
  by_contra! big
  have h := Submodule.exists_fun_fin_finrank_span_eq K {w | w ∈ N ∧ IsPointWord M w}
  obtain ⟨u,hu,_,hi⟩ := h
  let w := u ∘ Fin.castLE (show 2 ≤ finrank K (points M N) from big)
  have ind : LinearIndependent K w := hi.comp _ (Fin.castLE_injective _)
  have live (j : Fin 2) : (w j) ∈ N ∧ IsPointWord M (w j) := hu _
  have ex (j : Fin 2) : ∃ i, w j i ≠ 0 := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp (live j).2.1
    exact ⟨i,h⟩
  choose i act using ex
  let T : M →ₗ[K] (Fin 2 → K) := LinearMap.pi fun j => coordinateEval M (i j)
  have ne : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [dm])
  obtain ⟨m,hm,mn⟩ := T.ker.ne_bot_iff.mp ne
  have sub : Submodule.span K (Set.range w) ≤ lost N m.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨(live j).1,?_⟩
    change m.val * w j = 0
    obtain ⟨c,hc⟩ := (live j).2.2 _ m.property
    have ez : m.val (i j) * w j (i j) = c * w j (i j) := congrFun hc (i j)
    have h0 : m.val (i j) = 0 := congrFun (LinearMap.mem_ker.mp hm) j
    rw [h0,zero_mul] at ez
    rw [hc,(mul_eq_zero.mp ez.symm).resolve_right (act j),zero_smul]
  have bad := (Submodule.finrank_mono sub).trans
    (small m.val m.property (fun e => mn (Subtype.ext e)))
  rw [finrank_span_eq_card ind,Fintype.card_fin] at bad
  omega

theorem dead_point (small : VeryShort M N)
    {m y : I → K} (hm : m ∈ M) (mn : m ≠ 0)
    (hy : y ∈ conductor N M) (yn : y ≠ 0) (one : (1 : I → K) ∈ M) (zero : m * y = 0) :
    IsPointWord M y := by
  have sub : Submodule.span K {y} ≤ lost N m := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    have yn' : y ∈ N := by simpa only [one_mul] using mem_conductor.mp hy _ one
    exact ⟨yn',zero⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub
    ((small m hm mn).trans_eq (finrank_span_singleton yn).symm)
  refine ⟨yn,?_⟩
  intro t ht
  have h : t * y ∈ lost N m := by
    refine ⟨mem_conductor.mp hy t ht,?_⟩
    change m * (t*y) = 0
    rw [mul_left_comm,zero,mul_zero]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge h)
  exact ⟨c,hc.symm⟩

end
end Length39.Section
