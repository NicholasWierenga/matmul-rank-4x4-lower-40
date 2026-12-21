module

public import ComponentDescent40
public import InsideSupport40

@[expose] public section

/-! Two component estimates rule out four independent lifts supported on a second column direction. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn
variable {H : Submodule K (V K)} {θ : V K}
variable {M L W : Submodule K (I → K)}

theorem source_eight (out : θ ∉ Submodule.span K {η}) (prep : Prepared a η) : finrank K (pairSource a η θ).range = 8 := by
  obtain ⟨x,hx,xe⟩ := unit_separate θ η out
  have inj : Function.Injective (pairSource a η θ) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    change a.toCoefficients.alpha (vecMulVec η u) + a.toCoefficients.alpha (vecMulVec θ v) = 0 at h
    rw [← map_add] at h
    have eq := a.alpha_injective (h.trans (map_zero _).symm)
    have zero := congrArg (fun B => x ᵥ* B) eq
    simp only [vecMul_add,vecMul_vecMulVec,hx,xe,one_smul,zero_smul,zero_add,vecMul_zero] at zero
    rw [zero,vecMulVec_zero,add_zero] at eq
    exact Prod.ext (((outerProduct_eq_zero_iff _ _).mp eq).resolve_left prep.hη) zero
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod]
  simp [V]


theorem source_contains (a : Square K I) (θ : V K) (hn : η ≠ 0) :
    Rank344.M a η ≤ (pairSource a η θ).range := by
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨u,he⟩ := hyperplaneInput_surjective η hn ⟨B,hB⟩
  refine ⟨(u,0),?_⟩
  change words a η u + words a θ 0 = a.toCoefficients.alpha B
  rw [map_zero,add_zero]
  exact congrArg a.toCoefficients.alpha (congrArg Subtype.val he)

theorem shrink_once {N : Submodule K (I → K)} (one : (1 : I → K) ∈ M)
    (big : 4 ≤ finrank K W)
    (sub : M * W ≤ L) (σ : Dual K (I → K))
    (gap : finrank K L + 2 < 4 + finrank K M)
    (localize : ∀ m ∈ M, m ≠ 0 → ∀ z ∈ L, σ z = 0 → m * z = 0 → z ∈ N) :
    M * W ⊓ σ.ker ≤ N ∧ finrank K (M*W) ≤ finrank K N + 1 := by
  have le := (mul_le_iff_le_conductor _ _ _).mp sub
  have hi := big.trans (Submodule.finrank_mono le)
  have into : M * W ⊓ σ.ker ≤ N := by
    have inc : M * W ≤ M * conductor L M := Submodule.mul_le.mpr
      (fun _ hm _ hw => Submodule.mul_mem_mul hm (le hw))
    apply le_trans (inf_le_inf_right _ inc)
    apply component_descent one σ (gap.trans_le (Nat.add_le_add_right hi _)) localize
  refine ⟨into,?_⟩
  have cost := count_kernel σ (M * W)
  have bound : finrank K ((M * W).map σ) ≤ 1 :=
    Submodule.finrank_le _ |>.trans_eq (finrank_self K)
  exact cost.ge.trans ((Nat.add_le_add bound (Submodule.finrank_mono into)).trans_eq (Nat.add_comm _ _))

theorem collapse (pr : Prepared a η) (hd : finrank K H = 3) (mem : η ∈ H)
    (out : θ ∉ Submodule.span K {η}) (chosen : Selects a η θ H)
    (G : Gap a η) (big : 4 ≤ finrank K W)
    (sub : (pairSource a η θ).range * W ≤ L)
    (small : finrank K L ≤ 9) (base : L ⊓ G.σ.ker ≤ B0 a η) : False := by
  let M := (pairSource a η θ).range
  have first : Rank344.M a η ≤ M := source_contains _ _ pr.hη
  have dm : finrank K M = 8 := source_eight out pr
  have localize (m) (hm : m ∈ M) (mn : m ≠ 0) (z) (hz : z ∈ L) (s : G.σ z = 0)
      (zero : m*z = 0) : z ∈ lastRow a H :=
    chosen.killed pr m hm mn z (base ⟨hz,s⟩) zero
  have low := shrink_once (M:=M) (first pr.h1) big sub G.σ (by omega) localize
  have small' := low.2.trans_eq (congrArg (fun n => n+1) (lastRow_dim a hd))
  have dm' : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ pr.hη),Fintype.card_fin]
  have vanish (m) (hm : m ∈ Rank344.M a η) (mn : m ≠ 0) (z) (hz : z ∈ M * W) (s : G.σ z = 0)
      (zero : m*z = 0) : z ∈ (⊥ : Submodule K (I → K)) :=
    (pr.hnz m hm z (lastRow_le a mem (low.1 ⟨hz,s⟩)) zero).resolve_left mn
  have inc : Rank344.M a η * W ≤ M * W := Submodule.mul_le.mpr
    (fun _ hm _ hw => Submodule.mul_mem_mul (first hm) hw)
  have final := (shrink_once pr.h1 big inc G.σ (by omega) vanish).2
  rw [finrank_bot] at final
  exact (by decide : ¬(4:ℕ) ≤ 1) ((big.trans (Submodule.finrank_mono
    (le_mul_of_one_mem (Rank344.M a η) W pr.h1))).trans final)

end
end Length39.Four
