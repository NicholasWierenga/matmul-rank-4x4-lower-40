module

public import Incidence334
public import Separate334

@[expose] public section

/-! Atom intersections give the individual edge labels. All these
facts are symmetric under the reflection interchanging the two
three-dimensional indices. -/
namespace Rank334.Six
open MMRank Matrix Module Rank344
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Alg K I} (s : Six a) (t : Six a.reflect) (A : Matrix (Fin 3) (Fin 3) K)

def Active (i k : J) : Prop :=
  ∃ l, l ∈ s.supp i ∧ l ∈ t.supp k ∧ a.toCoefficients.alpha A l ≠ 0

theorem alpha_flip (l : I) :
    a.reflect.toCoefficients.alpha A.transpose l = a.toCoefficients.alpha A l :=
  trace_transpose_mul (a.U l) A

theorem active_flip : Function.swap (s.Active t A) = t.Active s A.transpose := by
  funext i k
  apply propext
  change s.Active t A k i ↔ _
  constructor
  · rintro ⟨l,hk,hi,hn⟩
    exact ⟨l,hi,hk,by rwa [alpha_flip]⟩
  rintro ⟨l,hi,hk,hn⟩
  exact ⟨l,hk,hi,by rwa [← alpha_flip]⟩

theorem active_edge (i k : J) (h : s.Active t A i k) : k ∈ s.row t i := by
  obtain ⟨l,hi,hk,_⟩ := h
  exact (s.meet t i k).mpr ⟨l,hi,hk⟩

theorem out_row (i : J) (l : I) (hi : l ∈ s.supp i) (x : P K) :
    x ᵥ* a.V l ∈ Submodule.span K {s.b i} :=
  (mem_matricesInto _ _).mp ((s.t i).V_mem hi) ⟨x,rfl⟩

theorem out_col (k : J) (l : I) (hk : l ∈ t.supp k) (x : P K) :
    a.W l *ᵥ x ∈ Submodule.span K {t.b k} := by
  rw [← vecMul_transpose]
  exact t.out_row k l hk x

theorem active_nonzero (i k : J) (h : s.Active t A i k) :
    t.p k ⬝ᵥ (A *ᵥ s.p i) ≠ 0 := by
  obtain ⟨l,hi,hk,hn⟩ := h
  obtain ⟨q,hq⟩ := (s.t i).U_mem hi
  obtain ⟨p,hp⟩ := (t.t k).U_mem hk
  change vecMulVec (s.p i) q = a.U l at hq
  change vecMulVec (t.p k) p = (a.U l).transpose at hp
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (s.pn i)
  have eq : q = (x ⬝ᵥ p) • t.p k := by
    rw [← hq,transpose_vecMulVec] at hp
    have e := congrArg (fun B : Matrix (Fin 3) (Fin 3) K => B *ᵥ x) hp
    simp only [vecMulVec_mulVec,dotProduct_comm (s.p i) x,hx] at e
    funext j
    have ev : t.p k j * (p ⬝ᵥ x) = q j * 1 := congrFun e j
    rw [mul_one] at ev
    rw [← ev,Pi.smul_apply,smul_eq_mul,dotProduct_comm x p,mul_comm]
  intro z
  apply hn
  change trace (a.U l * A) = 0
  rw [← hq,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec,eq,
    smul_dotProduct,z,smul_zero]

variable [IsAlgClosed K] (hr : Fintype.card I = 26)
include hr

theorem shared (i : J) (l : I) (hl : l ∈ s.supp i) : ∃ k, l ∈ t.supp k := by
  obtain ⟨e,he⟩ := s.enumeration t hr i
  obtain ⟨k,hk⟩ := e.surjective ⟨l,hl⟩
  exact ⟨k.val,by simpa only [hk] using he k⟩

theorem unique (i k : J) (l m : I) (hi : l ∈ s.supp i) (hk : l ∈ t.supp k)
    (mi : m ∈ s.supp i) (mk : m ∈ t.supp k) : l = m := by
  obtain ⟨e,he⟩ := s.enumeration t hr i
  have eq (r : I) (ri : r ∈ s.supp i) (rk : r ∈ t.supp k) :
      (e.symm ⟨r,ri⟩).val = k := by
    by_contra ne
    exact Set.disjoint_left.mp (t.dis _ _ ne) (he (e.symm ⟨r,ri⟩))
      (by simpa only [Equiv.apply_symm_apply] using rk)
  exact congrArg Subtype.val (e.symm.injective (Subtype.ext ((eq l hi hk).trans (eq m mi mk).symm)))

theorem covers_flip (h : s.Covers A) : t.Covers A.transpose := by
  intro l hl
  rw [alpha_flip] at hl
  obtain ⟨i,hi⟩ := h l hl
  exact s.shared t hr i l hi

end
end Rank334.Six

#print axioms Rank334.Six.active_nonzero
#print axioms Rank334.Six.unique
