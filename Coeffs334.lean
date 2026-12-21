module

public import Coordinates334

@[expose] public section

/-! The four atom directions give a decomposition of each second
coefficient. On the conductor, comparison of the three first coordinates
produces a system of four linear forms in the dual second conductor. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)
    (f : LastFrame a t) (e : FirstFrame a t) (η : P K)

def Residual (i : I) := ∀ j, i ∉ (t j).support

theorem expand_second (B : Test K) :
    (∑ j, vecMulVec (f.y j) ((t j).last ᵥ* B)) = B := by
  ext r c
  have h := congrArg (fun s : S K => (s ᵥ* B) c) (f.expansion (Pi.single r 1))
  simpa [Matrix.sum_apply,sum_vecMul,smul_vecMul,vecMulVec] using h

def part (i : I) (j : Fin 4) : Module.Dual K (coordinateHyperplane η) :=
  (dotProductBilin K K (a.V i *ᵥ f.y j)).domRestrict _

def pos (i : I) (j : Fin 4) : Module.Dual K (Z a η) :=
  (part a t f η i j).comp (atomWord a η (t j))

def place (i : I) : Module.Dual K (Z a η) := (LinearMap.proj i).domRestrict _

theorem part_active (w : Window a η) (i : I) :
    ∃ j, part a t f η i j ≠ 0 := by
  by_contra! none
  obtain ⟨_,⟨B,hB,rfl⟩,ne⟩ := live a η w i
  apply ne
  conv_lhs => rw [← expand_second a t f B,map_sum]
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hm : (t j).last ᵥ* B ∈ coordinateHyperplane η :=
    (mem_matricesInto _ _).mp hB ⟨_,rfl⟩
  change trace (a.V i * vecMulVec (f.y j) _) = 0
  rw [mul_vecMulVec,trace_vecMulVec]
  exact DFunLike.congr_fun (none j) ⟨_,hm⟩

theorem position_eq (w : Window a η) (i : I) (u : P K) :
    (∑ j, firstAt a (t j) u • pos a t f η i j) = word a η u i • place a η i := by
  apply LinearMap.ext
  intro z
  have b := congrFun (second_beta a η z u) i
  rw [← expand_second a t f (second a η z u),map_sum,Finset.sum_apply] at b
  rw [LinearMap.sum_apply]
  refine Eq.trans ?_ b
  apply Finset.sum_congr rfl
  intro j _
  change firstAt a (t j) u * pos a t f η i j z =
    trace (a.V i * vecMulVec (f.y j) ((t j).last ᵥ* second a η z u))
  have eq : (t j).last ᵥ* second a η z u = firstAt a (t j) u • (atomWord a η (t j) z).val := by
    rw [eval_second]
    have h := congrArg Subtype.val (atom_rule a η w (t j) z u)
    simp only [ExactAlgorithm.coe_secondConductorIntoFamily, ExactAlgorithm.hyperplaneSecondConductorFamily,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,ExactAlgorithm.secondConductorLinearFamily_apply,
      Matrix.vecMulLinear_apply] at h
    exact h
  rw [mul_vecMulVec,trace_vecMulVec,eq,dotProduct_smul,smul_eq_mul]
  rfl

def adj (i : I) (j : Fin 4) : Module.Dual K (Z a η) :=
  (if j = 3 then 1 else firstAt a (t j) (e.v ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩)) •
    pos a t f η i j

theorem system_eq (w : Window a η) (i : I) (j : Fin 3) :
    adj a t f e η i j.castSucc + adj a t f e η i 3 =
      word a η (e.v j) i • place a η i := by
  have eq := position_eq a t f η w i (e.v j)
  rw [Fin.sum_univ_four,e.fourth] at eq
  fin_cases j
  · erw [e.pair 1 0 (by decide),e.pair 2 0 (by decide),zero_smul,zero_smul,
      add_zero,add_zero] at eq
    exact eq
  · erw [e.pair 0 1 (by decide),e.pair 2 1 (by decide),zero_smul,zero_smul,
      zero_add,add_zero] at eq
    exact eq
  erw [e.pair 0 2 (by decide),e.pair 1 2 (by decide),zero_smul,zero_smul,
    zero_add,zero_add] at eq
  exact eq

end
end Rank334

#print axioms Rank334.system_eq
