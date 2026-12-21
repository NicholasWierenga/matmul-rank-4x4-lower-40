module

public import SmallChart40
public import Multiplicity39

@[expose] public section

/-! If physical projection loses four dimensions, the first conductor
is active at every label. Multiplicity at most three leaves enough
points to apply the shortened pencil argument. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {n : ℕ}

theorem plane_missing [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (G : Set I)
    (same : ∀ i ∈ G, ∀ j ∈ G, ∀ m ∈ M3 a η J, m i = m j) :
    G.ncard ≤ 3 := by
  classical
  have eq (i) (hi : i ∈ G) (j) (hj : j ∈ G) : pts a η i = pts a η j := by
    exact equal_points a η J rd.core.hg i j (same i hi j hj)
  rcases G.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  by_cases all : ∀ j ∈ G, a.U j = a.U i
  · have := multiplicity_of_rect a η rect rd.nonzero rd.core.hη (M_sub _ _ _ rd.core.h1) hr G _ all
    omega
  push Not at all
  obtain ⟨j,hj,hne⟩ := all
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η rd.core.hη (M_sub _ _ _ rd.core.h1)
  have hp : pts a η i ≠ 0 := by
    intro h
    have h' := hu i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at h'
    exact zero_ne_one h'
  let L := Submodule.span K {pts a η i}
  have col (k) (hk : k ∈ G) (hne : a.U k ≠ a.U i) :
      (a.U k).transpose ∈ matricesInto (S := Fin 4) L ∧
      (a.U i).transpose ∈ matricesInto (S := Fin 4) L := by
    have h := eq k hk i hi
    have pair := rd.hdir k i (by
      intro r s
      rw [show a.U k *ᵥ η = a.U i *ᵥ η from h,mul_comm])
    exact common_columns _ _ η _ hp h rfl hne pair
  have cols : ∀ k ∈ G, (a.U k).transpose ∈ matricesInto (S := Fin 4) L := by
    intro k hk
    by_cases he : a.U k = a.U i
    · rw [he]; exact (col j hj hne).2
    exact (col k hk he).1
  exact (Length39.line_two a rect rd.nonzero hr.le G L (finrank_span_singleton hp) cols).trans (by decide)

theorem many_directions [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) : 13 ≤ (Set.range (evalLabel a η J)).ncard := by
  classical
  let y := evalLabel a η J
  let P := Finset.univ.image y
  have dim : P.card = (Set.range y).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [P]
  have cap : (Finset.univ : Finset I).card ≤ 3 * P.card := by
    have maps : ∀ i ∈ (Finset.univ : Finset I), y i ∈ P :=
      fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _v ∈ P, 3 := by
        apply Finset.sum_le_sum
        intro v _
        rw [← Set.ncard_coe_finset]
        have small := plane_missing rect rd hr {i | y i = v} (by
          intro i hi j hj m hm
          exact congrFun ((show y i = v from hi).trans (show y j = v from hj).symm) ⟨m,hm⟩)
        simpa using small
      _ = _ := by simp [mul_comm]
  rw [Finset.card_univ,dim,hr] at cap
  change 13 ≤ (Set.range y).ncard
  omega

variable (a η J)

theorem kernel_inside_all (R : Test K) (hR : J*R=1)
    (he : finrank K (E3 a η J) = finrank K (projected a η J) + 4) :
    (mulLeftLinearMap (Fin 4) K J).ker ≤ physical a η J := by
  let f := mulLeftLinearMap (Fin 4) K J
  let S := physical a η J
  let U := (f.domRestrict S).ker.map S.subtype
  have sub : U ≤ f.ker := by rintro _ ⟨X,hx,rfl⟩; exact hx
  have sur : Function.Surjective f := by
    intro C
    refine ⟨R*C,?_⟩
    change J * (R*C) = C
    rw [← Matrix.mul_assoc,hR,Matrix.one_mul]
  have hk : finrank K f.ker ≤ 4 := by
    have ht := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top] at ht
    simp only [Module.finrank_matrix,Fintype.card_fin,finrank_self,Nat.mul_one] at ht
    exact Nat.le_of_add_le_add_left (a := 12) ht.le
  have dim : finrank K S = finrank K (projected a η J) + 4 := (finrank_conductorPhysicalSpace _ a.gamma_injective _).trans he
  have du : finrank K U = 4 := by
    have ht := (f.domRestrict S).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict,dim] at ht
    change finrank K (projected a η J) + finrank K (f.domRestrict S).ker = finrank K (projected a η J) + 4 at ht
    rw [show U = (f.domRestrict S).ker.map S.subtype from rfl,Submodule.finrank_map_subtype_eq]
    exact Nat.add_left_cancel ht
  have eq := Submodule.eq_of_le_of_finrank_le sub (hk.trans_eq du.symm)
  change f.ker ≤ S
  rw [← eq]
  rintro _ ⟨X,_,rfl⟩
  exact X.property

theorem support_all (R : Test K) (hR : J*R=1)
    (he : finrank K (E3 a η J) = finrank K (projected a η J) + 4)
    (f : V K) (hk : J *ᵥ f = 0) (hf : ∀ i, a.W i *ᵥ f ≠ 0) :
    ∀ i, active (D3 a η J) i := by
  intro i
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ (hf i)
  have mem : vecMulVec f s ∈ physical a η J := by
    apply kernel_inside_all a η J R hR he
    change J * vecMulVec f s = 0
    rw [mul_vecMulVec,hk,zero_vecMulVec]
  by_contra h
  have hz : E3 a η J ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro x _ y hy
    have hy0 : y i = 0 := by_contra (fun h' => h ⟨y,hy,h'⟩)
    change x i * y i = 0
    rw [hy0,mul_zero]
  have heq : trace (a.W i * vecMulVec f s) = 0 := hz mem
  rw [mul_vecMulVec,trace_vecMulVec] at heq
  simp [hs,dotProduct_comm (a.W i *ᵥ f) s] at heq


end
end Length39.Small

