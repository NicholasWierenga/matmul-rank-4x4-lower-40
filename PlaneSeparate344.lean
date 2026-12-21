module

public import Independent344
public import WindowShift344

@[expose] public section

/-! Separation of first coordinates on a generic two-column plane.
The argument lifting second coordinates is adapted from CodeIntersection. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

theorem middle_pair (hη : initialSafe a η) (hθ : nextSafe a η θ)
    (i j : I) (c : K) (hc : ∀ x ∈ sharedB a η θ, x j = c*x i) :
    a.V j = c • a.V i := by
  have col (k : Fin 4) : a.V j *ᵥ Pi.single k 1 - c • (a.V i *ᵥ Pi.single k 1) = 0 := by
    let x : V K := Pi.single k (1 : K)
    apply transverse η θ (twoColumns a i j x) (hη i j k) (hθ i j k)
    · exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))))
    · rw [← coordinateOrthogonal_involutive (Submodule.span K {η} ⊔ Submodule.span K {θ})]
      intro y hy
      have h1 : y ⬝ᵥ η = 0 := by
        rw [dotProduct_comm]
        exact hy _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
      have h2 : y ⬝ᵥ θ = 0 := by
        rw [dotProduct_comm]
        exact hy _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      have test := hc (a.toCoefficients.beta (vecMulVec x y))
        ⟨test_rect a η x y h1,test_rect a θ x y h2⟩
      change trace (a.V j * vecMulVec x y) = c * trace (a.V i * vecMulVec x y) at test
      rw [mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec] at test
      change y ⬝ᵥ (a.V j *ᵥ x - c • (a.V i *ᵥ x)) = 0
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm y,dotProduct_comm y]
      exact sub_eq_zero.mpr test
  ext r k
  simpa using congrFun (sub_eq_zero.mp (col k)) r


theorem active_shared (hη : initialSafe a η) (hθ : nextSafe a η θ)
    (hn : a.toCoefficients.NonzeroTerms) (i : I) :
    active (sharedB a η θ) i := by
  by_contra h
  apply (hn i).2.1
  have eq := middle_pair a η θ hη hθ i i 0 (fun x hx => by
    rw [zero_mul]
    exact by_contra fun e => h ⟨x,hx,e⟩)
  exact eq.trans (zero_smul _ _)

def firstGate (r : I → Three K) (i j : I) :=
  (a.U j - (rectWord a η (r i) j / rectWord a η (r i) i) • a.U i).mulVecLin.ker

theorem first_pair (r : I → Three K) (hn : ∀ i, rectWord a η (r i) i ≠ 0)
    (hg : ∀ i j, θ ∈ firstGate a η r i j → firstGate a η r i j = ⊤)
    (i j : I) (c : K) (hc : ∀ x ∈ plane a η θ, x j = c*x i) : a.U j = c • a.U i := by
  have eq : rectWord a η (r i) j / rectWord a η (r i) i = c :=
    (div_eq_iff (hn i)).mpr (hc _ (Submodule.mem_sup_left ⟨r i,rfl⟩))
  have mem : θ ∈ firstGate a η r i j := by
    unfold firstGate
    rw [eq,LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,smul_mulVec,sub_eq_zero]
    funext k
    have e := hc (rectWord a θ (Pi.single k 1)) (Submodule.mem_sup_right ⟨_,rfl⟩)
    rw [rectWord_value,rectWord_value,single_dotProduct,single_dotProduct,one_mul,one_mul] at e
    exact e
  have top := hg i j mem
  unfold firstGate at top
  rw [eq] at top
  apply sub_eq_zero.mp
  ext k s
  have e : (a.U j - c • a.U i) *ᵥ Pi.single s 1 = 0 :=
    LinearMap.mem_ker.mp (show (Pi.single s 1 : V K) ∈ (a.U j - c • a.U i).mulVecLin.ker
      by rw [top];exact Submodule.mem_top)
  simpa using congrFun e k

theorem live_directions (hr : Fintype.card I = 32) (q : Window a η θ)
    (live : ∀ i, active (sharedB a η θ) i)
    (hη : initialSafe a η) (hθ : nextSafe a η θ)
    (r : I → Three K) (hn : ∀ i, rectWord a η (r i) i ≠ 0)
    (hg : ∀ i j, θ ∈ firstGate a η r i j → firstGate a η r i j = ⊤) :
    distinguishes (plane a η θ) Set.univ := by
  let X := plane a η θ
  let Y := quiet a η θ
  obtain ⟨k,_,sub⟩ := q.critical
  have swap : Critical Y X :=
    ⟨fun y hy x hx h => (k.nz x hx y hy ((mul_comm _ _).trans h)).symm,
      by rw [mul_comm,Nat.add_comm (finrank K Y)];exact k.dim⟩
  intro i _ j _ ne
  by_contra! bad
  obtain ⟨c,hc⟩ := pair_prop X i j bad
  have same := first_pair a η θ r hn hg i j c hc
  have z : cut X i * Y ≤ (LinearMap.proj j : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro x hx y _
    change x j * y j = 0
    rw [bad x hx.1 hx.2,zero_mul]
  obtain ⟨w,hw,wn⟩ := live i
  have ly : active Y i := active_before X Y _ rfl i ⟨w,sub hw,wn⟩
  have lx : active X i := ⟨_,Submodule.mem_sup_left ⟨r i,rfl⟩,hn i⟩
  have dx : 2 ≤ finrank K X := by unfold X;rw [plane_size _ _ _ q.nonzero q.out];decide
  rw [mul_comm,(cut_pair swap ly lx dx).2,mul_comm Y X] at z
  obtain ⟨d,hd⟩ := pair_prop (sharedB a η θ) i j
    (fun _ hx h => z ⟨sub hx,h⟩)
  exact combined a hr i j ne c d same (middle_pair a η θ hη hθ i j d hd)

end
end Rect33.Two

#print axioms Rect33.Two.live_directions

