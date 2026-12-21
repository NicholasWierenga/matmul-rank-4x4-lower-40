module

public import TwoRowsFull40

@[expose] public section

/-! A space of at least four full maps has a generic projected image of dimension at least four. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I] {a : Square K I} {η f : V K}
variable {J : Chart K} {Q : Test K} {c : I → Kˣ}

variable {S : Set (V K)} {p q : V K}
open Length39.Section Length39.Three DefectRatio


omit [Fintype I] in
theorem same_line {D : Submodule K (Maps K)}
    (high : 2 ≤ finrank K (D.map (restrict f))) (pn : p ≠ 0) (fp : f ⬝ᵥ p = 0)
    (small : ∀ r : V K, r ≠ 0 → f ⬝ᵥ r = 0 → finrank K (evalAt D r).range ≤ 1) :
    ∃ r : V K, r ∉ Submodule.span K {p} ∧ ∃ L : Submodule K (V K),
      finrank K L = 1 ∧ (evalAt D p).range ≤ L ∧ (evalAt D r).range ≤ L := by
  have find : ∃ F ∈ D, F p = 0 ∧ restrict f F ≠ 0 := by
    by_contra! bad
    let E : Maps K →ₗ[K] V K := LinearMap.applyₗ p
    have sub : D ⊓ E.ker ≤ D ⊓ (restrict f).ker :=
      fun F h => ⟨h.1,bad F h.1 h.2⟩
    have cost := count_kernel (restrict f) D
    have other := count_kernel E D
    have lo : finrank K (D.map E) ≤ 1 := by rw [← LinearMap.range_domRestrict];exact small p pn fp
    exact (show ∀ a b c d e : ℕ, 2 ≤ a → c ≤ 1 → d ≤ b → a+b=e → c+d=e → False by omega)
      _ _ _ _ _ high lo (Submodule.finrank_mono sub) cost other
  obtain ⟨F,hF,z,nz⟩ := find
  obtain ⟨r,hr⟩ := DFunLike.ne_iff.mp nz
  have nzr : F r.val ≠ 0 := hr
  have out : r.val ∉ Submodule.span K {p} := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    exact nzr (by rw [← hc,map_smul,z,smul_zero])
  let L := Submodule.span K {F r.val}
  have line (x : V K) (fx : f ⬝ᵥ x = 0) (eq : F x = F r.val) : (evalAt D x).range ≤ L := by
    have xn : x ≠ 0 := fun h => nzr (eq.symm.trans (by rw [h,map_zero]))
    have le : L ≤ (evalAt D x).range :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨F,hF⟩,eq⟩
    exact (Submodule.eq_of_le_of_finrank_le le
      ((small x xn fx).trans_eq (finrank_span_singleton nzr).symm)).ge
  have right := line r.val r.property rfl
  have left : (evalAt D p).range ≤ L := by
    rintro _ ⟨G,rfl⟩
    have h := line (r.val+p)
      (by rw [dotProduct_add,show f ⬝ᵥ r.val = 0 from r.property,fp,zero_add])
      (by rw [map_add,z,add_zero])
    have e : G.val (r.val+p) ∈ L := h ⟨G,rfl⟩
    rw [map_add] at e
    exact (Submodule.add_mem_iff_right L (show G.val r.val ∈ L from right ⟨G,rfl⟩)).mp e
  exact ⟨r.val,out,L,finrank_span_singleton nzr,left,right⟩

theorem four_attained [IsAlgClosed K] (A : Data a η S 4)
    (full : finrank K (fullZ a η) = 3) (big : 4 ≤ finrank K (fullMaps a η)) :
    ∃ f ∈ S, 4 ≤ finrank K (standard a η f) := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  change 4 ≤ finrank K D at big
  by_contra! no
  have upper (f : V K) (hf : f ∈ S) : finrank K (D.map (restrict f)) ≤ 3 :=
    Nat.le_of_lt_succ (no f hf)
  have ex : ∃ f ∈ S, 2 ≤ finrank K (D.map (restrict f)) := by
    by_contra! low
    obtain ⟨f,hf⟩ := A.win.live
    obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.win A.size hf
    have h := loss_budget D A.win.line hf pn ((dotProduct_comm _ _).trans pf) 1
      (fun g hg => Nat.le_of_lt_succ (low g hg))
    exact (show ∀ d k : ℕ, 4 ≤ d → 3*(d-1)+k ≤ d → False by omega) _ _ big h
  obtain ⟨f,hf,high⟩ := ex
  have small (r : V K) (rn : r ≠ 0) (rf : f ⬝ᵥ r = 0) :
      finrank K (evalAt D r).range ≤ 1 :=
    (show ∀ d k : ℕ, 4 ≤ d → 3*(d-3)+k ≤ d → k ≤ 1 by omega) _ _ big
      (loss_budget D A.win.line hf rn rf 3 upper)
  obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.win A.size hf
  have fp := (dotProduct_comm f p).trans pf
  obtain ⟨r,out,L,d,left,right⟩ := same_line high pn fp small
  exact not_same_line A.win.prep full pn out L d left right

end
end Length39.Four
