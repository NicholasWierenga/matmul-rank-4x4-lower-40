module

public import Varying39

@[expose] public section

/-! Four strict axis extensions leave no silent lift outside
the base. Centers incident to one live row then give three
independent kernel directions for evaluation at that row. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


open High39.Last.Setting
namespace Varying
variable [Infinite K] (A : Varying a η S v)
include A

theorem kernel_base : along a η S v ⊥ = B0 a η := by
  obtain ⟨P,dp,rise⟩ := A.toJump.axis_step A.speaks ⊥ (by rw [finrank_bot];decide)
  rw [finrank_bot,zero_add] at dp
  have hi := A.toJump.axis_cap A.speaks le_rfl P dp
  have low := Submodule.finrank_lt_finrank_of_lt rise
  exact (Submodule.eq_of_le_of_finrank_le (along_base A.window.prep _)
    (by rw [b_dim _ _ A.window.prep.hη];omega)).symm

theorem strict (P : Submodule K (V K)) (hf : f ∈ S) (out : f ∉ P) :
    along a η S v P < along a η S v (P ⊔ Submodule.span K {f}) := by
  let R := P ⊔ Submodule.span K {f}
  have le : P ≤ R := le_sup_left
  apply lt_of_le_not_ge (fun x hx => ⟨hx.1,fun u hu => hx.2 u (fun g hg => hu _ (le hg))⟩)
  intro back
  have empty : values (globalDefect a η) v f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨z,hz,rfl⟩
    have h : words a η v * z ∈ along a η S v P :=
      back ⟨lift_in hf hz,fun u hu => kill A.window.prep hz v u
        (hu f (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))⟩
    have q := off_axis A.window.prep out hz h
    have sub : words a η v * z ∈ B0 a η :=
      A.kernel_base.le ⟨h.1,fun u _ => quiet_iff.mp q u⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr sub
  have d := A.band.values_dim f hf
  rw [empty,finrank_bot] at d
  contradiction

theorem inside_axis (H : Submodule K (V K)) (hf : f ∈ S) (fh : f ∈ H)
    (k : ℕ) (le : k ≤ finrank K H) :
    ∃ P ≤ H, finrank K P = k ∧ 12 + k ≤ finrank K (along a η S v P) := by
  induction k with
  | zero => exact ⟨⊥,bot_le,finrank_bot _ _,by rw [A.kernel_base,b_dim _ _ A.window.prep.hη]⟩
  | succ k ih =>
    obtain ⟨P,sub,d,big⟩ := ih (Nat.le_of_succ_le le)
    have small : P < H := lt_of_le_not_ge sub (fun back => by
      have h := Submodule.finrank_mono back
      omega)
    obtain ⟨y,hy,out⟩ := IsConcreteLE.exists_of_lt small
    have ex : ∃ g ∈ S, g ∈ H ∧ g ∉ P := by
      by_cases fp : f ∈ P
      · obtain ⟨c,cn,hc⟩ := A.window.line.line f hf y
        exact ⟨_,hc,H.add_mem fh (H.smul_mem _ hy),fun e => out ((Submodule.smul_mem_iff P cn).mp
          ((Submodule.add_mem_iff_right P fp).mp e))⟩
      exact ⟨_,hf,fh,fp⟩
    obtain ⟨g,hg,gh,gp⟩ := ex
    have rise := Submodule.finrank_lt_finrank_of_lt (A.strict P hg gp)
    refine ⟨_,sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr gh),?_,?_⟩
    · rw [Submodule.finrank_sup_span_singleton gp,d]
    omega

theorem rank_one (hf : f ∈ S) (rn : r ≠ 0) (fr : f ⬝ᵥ r = 0) :
    finrank K ((lifted a η S v).map (answer a η r)) ≤ 1 := by
  let H := coordinateHyperplane r
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ rn)
  obtain ⟨P,sub,_,big⟩ := A.inside_axis H hf ((dotProduct_comm _ _).trans fr) 3 dh.ge
  let L := lifted a η S v
  have le : along a η S v P ≤ L ⊓ (answer a η r).ker := fun _ h =>
    ⟨h.1,h.2 r (fun g hg => (dotProduct_comm _ _).trans (sub hg))⟩
  have low := big.trans (Submodule.finrank_mono le)
  have d := count_kernel (answer a η r) L
  have hi : finrank K L ≤ 16 := A.sixteen
  change finrank K (L.map _) ≤ 1
  omega

end Varying
end
end Length39
