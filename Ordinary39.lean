module

public import Exception39

@[expose] public section

/-! A quiet nonzero component on a multiplier class forces all
its first coefficients to share a column line. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


variable {G : Set I} {E : Submodule K (I → K)}

theorem ordinary (prep : Prepared a η) (hr : Fintype.card I = 39)
    (same : High39.Last.Class a η G) (q : E ≤ quiet a η)
    (nz : coordinateSection K E G ≠ ⊥) (i : I) (hi : i ∈ G) :
    pts a η i ≠ 0 ∧ ∀ j ∈ G, (a.U j).transpose ∈
      matricesInto (S:=Fin 4) (Submodule.span K {pts a η i}) := by
  have different : ¬ ∀ j ∈ G, a.U j = a.U i := by
    intro all
    obtain ⟨y,hy,yn⟩ := (Submodule.ne_bot_iff _).mp nz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp yn
    obtain ⟨ey,supp⟩ := mem_coordinateSection.mp hy
    have act (k) (hk : y k ≠ 0) : k ∈ G := by_contra (fun e => hk (supp k e))
    obtain ⟨p,hp⟩ := unit_row prep
    have zero : gammaOut a (words a η p * y) = 0 := quiet_iff.mp (q ey) p
    rw [hp,one_mul] at zero
    exact Length39.no_redundancy hr y zero j hj (fun k hk =>
      (all _ (act k hk)).trans (all _ (act j hj)).symm)
  push Not at different
  obtain ⟨j,hj,hne⟩ := different
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η prep.hη prep.h1
  have hp : pts a η i ≠ 0 := by
    intro h
    have h' := hu i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at h'
    exact zero_ne_one h'
  let L := Submodule.span K {pts a η i}
  have col (k) (hk : k ∈ G) (hne : a.U k ≠ a.U i) :
      (a.U k).transpose ∈ matricesInto (S := Fin 4) L ∧
      (a.U i).transpose ∈ matricesInto (S := Fin 4) L := by
    have h := same.columns hk hi
    have pair := prep.hdir k i (by
      intro r s
      rw [show a.U k *ᵥ η = a.U i *ᵥ η from h,mul_comm])
    exact common_columns _ _ η _ hp h rfl hne pair
  have cols : ∀ k ∈ G, (a.U k).transpose ∈ matricesInto (S := Fin 4) L := by
    intro k hk
    by_cases he : a.U k = a.U i
    · rw [he]; exact (col j hj hne).2
    exact (col k hk he).1

  exact ⟨hp,cols⟩

theorem ordinary_size [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (same : High39.Last.Class a η G) (q : E ≤ quiet a η)
    (nz : coordinateSection K E G ≠ ⊥) (i : I) (hi : i ∈ G) : G.ncard ≤ 4 := by
  obtain ⟨pn,col⟩ := ordinary prep hr same q nz i hi
  exact Length39.line_count a prep.hn hr.le G _ (finrank_span_singleton pn) col

theorem component_ne {i : I} (live : active E i) :
    coordinateSection K E (coordinateComponent E i) ≠ ⊥ := by
  classical
  obtain ⟨x,hx,xi⟩ := live
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨coordinateProjection K (coordinateComponent E i) x,?_,?_⟩
  · rw [← coordinateProjection_map_eq_section E _ (coordinateComponent_stable E i)]
    exact ⟨_,hx,rfl⟩
  intro zero
  exact xi (by simpa [mem_coordinateComponent_self E i] using congrFun zero i)

end
end Length39
