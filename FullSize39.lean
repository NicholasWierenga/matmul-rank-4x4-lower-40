module

public import FourFamily
public import KernelLoss39

@[expose] public section

/-! A full column space with dimension at least five would
lose at least one dimension at every center. Three incident
losses are incompatible with evaluation at the common row. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

namespace Family
variable (A : Family a η S n v)
include A

theorem lower_three [IsAlgClosed K] : 3 ≤ finrank K (fullMaps a η) := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_contra! low
  have small : finrank K D ≤ 2 := Nat.le_of_lt_succ low
  have regular (u : V K) (un : u ≠ 0) : Function.Injective (evalAt D u) := by
    have dim := (evalAt D u).finrank_range_add_finrank_ker
    have high : 2 ≤ finrank K (evalAt D u).range := A.two un
    apply LinearMap.ker_eq_bot.mp
    exact Submodule.finrank_eq_zero.mp (by omega)
  have nd : ∀ u x, D.subtype.flip u x = 0 → u = 0 ∨ x = 0 := by
    intro u x e
    by_cases un : u = 0
    · exact Or.inl un
    exact Or.inr (regular u un (e.trans (map_zero (evalAt D u)).symm))
  have lim := finrank_right_le_one_of_nonsingular_bilinear
    (K:=K) (T:=V K) (U:=D) (V:=V K) rfl D.subtype.flip nd
  obtain ⟨u,un⟩ := exists_ne (0 : V K)
  exact (by decide : ¬(2:ℕ) ≤ 1) ((A.two un).trans ((evalAt D u).finrank_range_le.trans lim))



theorem full_size [Infinite K] (seven : n = 7) : finrank K (fullMaps a η) ≤ 4 := by
  by_contra! bad
  let D := fullMaps a η
  have high (g : V K) (hg : g ∈ S) : finrank K (D.map (restrict g)) ≤ 4 :=
    (Submodule.finrank_mono (mapped_full _ _ _)).trans (A.upper g hg)
  have three (f : V K) (hf : f ∈ S) : finrank K (D.map (restrict f)) ≤ 3 := by
    by_contra! four
    have same : D.map (restrict f) = projectedMaps a η f :=
      Submodule.eq_of_le_of_finrank_le (mapped_full _ _ _) ((A.upper f hf).trans four)
    obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.window A.size hf
    have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
    let w : coordinateHyperplane f := ⟨p,fp⟩
    let U := (LinearMap.applyₗ w : (coordinateHyperplane f →ₗ[K] V K) →ₗ[K] V K).domRestrict
      (projectedMaps a η f)
    have sub : U.range ≤ (evalAt D p).range := by
      rintro _ ⟨F,rfl⟩
      obtain ⟨G,hG,e⟩ := same.ge F.property
      exact ⟨⟨G,hG⟩,DFunLike.congr_fun e w⟩
    have lo := (A.projected_three seven hf w (fun e => pn (congrArg Subtype.val e))).trans
      (Submodule.finrank_mono sub)
    have cap := loss_budget D A.window.line hf pn fp 4 high
    exact (show ∀ m k : ℕ, 4 < m → 3 ≤ k → 3*(m-4)+k ≤ m → False by omega) _ _ bad lo cap
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.window A.size hf
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have cap := loss_budget D A.window.line hf pn fp 3 three
  exact (show ∀ m k : ℕ, 4 < m → 3*(m-3)+k ≤ m → False by omega) _ _ bad cap

end Family
end
end Length39.Section
