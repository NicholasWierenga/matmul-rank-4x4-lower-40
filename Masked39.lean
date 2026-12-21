module

public import MatchTwo39

@[expose] public section

/-! Keep only second-factor words supported on live labels.
They still generate all outputs after multiplication because
one base word can correct all missing coordinates. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


open scoped Classical
variable {E L : Submodule K (I → K)}

def masked (a : Square K I) (E : Submodule K (I → K)) :=
  coordinateSection K a.toCoefficients.beta.range {i | active E i}

def enlarged (a : Square K I) (η : V K) (E : Submodule K (I → K)) :=
  E ⊔ Rank344.M a η * masked a E

theorem missing_correction (prep : Prepared a η) (base : B0 a η ≤ L)
    (sub : E ≤ L) (near : finrank K L ≤ finrank K E + 1) (tr : Triples a η)
    (B : M4 K) : ∃ b ∈ B0 a η, a.toCoefficients.beta B - b ∈ masked a E := by
  by_cases act : ∀ i, active E i
  · refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [sub_zero]
    exact mem_coordinateSection.mpr ⟨⟨_,rfl⟩,fun i h => (h (act i)).elim⟩
  push Not at act
  obtain ⟨i,missing⟩ := act
  let P := L ⊓ (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have le : E ≤ P := fun x hx => ⟨sub hx,show x i = 0 from by_contra
    (fun ne => missing ⟨x,hx,ne⟩)⟩
  obtain ⟨y,hy,yn⟩ := all_active prep i
  have lt : P < L := lt_of_le_not_ge inf_le_left (fun back => yn (back (base hy)).2)
  have low := Submodule.finrank_lt_finrank_of_lt lt
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  obtain ⟨b,hb,hi,_,_⟩ := tr i i i B
  refine ⟨b,hb,mem_coordinateSection.mpr ⟨Submodule.sub_mem _ ⟨B,rfl⟩ (beta_sub _ _ hb),?_⟩⟩
  intro j hj
  obtain ⟨x,hx,xi,xj,_⟩ := tr i j j B
  have inP : x-b ∈ P := ⟨base (Submodule.sub_mem _ hx hb),show x i-b i = 0 from
    sub_eq_zero.mpr (xi.trans hi.symm)⟩
  by_contra bad
  apply hj
  exact ⟨_,eq.ge inP,by rw [Pi.sub_apply,xj];exact bad⟩

theorem all_outputs (prep : Prepared a η) (base : B0 a η ≤ L)
    (sub : E ≤ L) (near : finrank K L ≤ finrank K E + 1) (tr : Triples a η) :
    (enlarged a η E).map (gammaOut a) = ⊤ := by
  apply top_unique
  intro C hC
  clear hC
  induction C using Matrix.induction_on with
  | h_add A B hA hB => exact Submodule.add_mem _ hA hB
  | h_std_basis i j c =>
    have ec : Matrix.single i j c = c • Matrix.single i j (1 : K) := by simp
    rw [ec]
    apply Submodule.smul_mem
    let r : V K := Pi.single j 1
    obtain ⟨B,hB⟩ := exists_mulVec_eq η prep.hη (Pi.single i 1 : V K)
    obtain ⟨b,hb,good⟩ := missing_correction prep base sub near tr B
    refine ⟨_,Submodule.mem_sup_right (Submodule.mul_mem_mul (words_mem a η r) good),?_⟩
    have z : gammaOut a (words a η r * b) = 0 := quiet_iff.mp (base_quiet prep hb) _
    rw [mul_sub,map_sub,z,sub_zero]
    change gammaOut a (a.toCoefficients.alpha (vecMulVec η r) * a.toCoefficients.beta B) = _
    rw [gammaOut_mul,mul_vecMulVec,hB,Matrix.single_eq_single_vecMulVec_single]

end
end Length39
