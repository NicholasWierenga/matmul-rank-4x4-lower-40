module

public import ThreeChain344
public import TraceEigen344

@[expose] public section

/-! Square directions avoiding finitely many forms and the
singular locus of a commuting three-space. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {U Y : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

open Polynomial

theorem finite_trinomial [CharZero K] (a b d : K) (ne : ¬(a = 0 ∧ b = 0 ∧ d = 0)) :
    Set.Finite {c : K | a + 2 * c * b + c ^ 2 * d = 0} := by
  let p : K[X] := C a + C (2*b) * X + C d * X ^ 2
  have pn : p ≠ 0 := by
    intro e
    apply ne
    have h0 := congrArg (fun f : K[X] => f.coeff 0) e
    have h1 := congrArg (fun f : K[X] => f.coeff 1) e
    have h2 := congrArg (fun f : K[X] => f.coeff 2) e
    simp [p] at h0 h1 h2
    exact ⟨h0,h1,h2⟩
  apply (finite_setOfPred_isRoot pn).subset
  intro c hc
  change p.eval c = 0
  change a + 2*c*b + c ^ 2*d = 0 at hc
  simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_pow]
  rw [mul_right_comm (2 : K),mul_comm d,hc]

omit [FiniteDimensional K U] in
def Triple.shift (t : Triple K U) (c : K) : Triple K U where
  p := t.p + (2*c) • t.q + c^2 • t.r
  q := t.q + c • t.r
  r := t.r
  span := by
    intro v
    obtain ⟨x,y,z,e⟩ := t.span v
    refine ⟨x,y-2*c*x,z-c*y+c^2*x,?_⟩
    rw [e]
    module

omit [FiniteDimensional K U] in
theorem Triple.avoid [CharZero K] (t : Triple K U) (l : U →ₗ[K] K) (ln : l ≠ 0) :
    Set.Finite {c : K | l (t.shift c).p = 0} := by
  have ne : ¬ (l t.p = 0 ∧ l t.q = 0 ∧ l t.r = 0) := by
    rintro ⟨hp,hq,hr⟩
    apply ln
    apply LinearMap.ext
    intro v
    obtain ⟨x,y,z,rfl⟩ := t.span v
    simp [hp,hq,hr]
  simpa only [shift,map_add,map_smul,smul_eq_mul] using finite_trinomial _ _ _ ne

omit [FiniteDimensional K U] in
theorem Triple.avoid_singular [IsAlgClosed K] [CharZero K] (t : Triple K U)
    (A : U →ₗ[K] End K Y) (e : U) (ae : A e = 1)
    (comm : ∀ x y v, A x (A y v) = A y (A x v)) :
    Set.Finite {c : K | ¬ Function.Injective (A (t.shift c).p)} := by
  let S := fun a b d : K => {c : K | ¬ (a = 0 ∧ b = 0 ∧ d = 0) ∧ a + 2*c*b + c^2*d = 0}
  have small (a b d) : (S a b d).Finite := by
    by_cases h : a = 0 ∧ b = 0 ∧ d = 0
    · simp [S,h]
    exact (finite_trinomial _ _ _ h).subset fun _ he => he.2
  apply ((A t.p).finite_hasEigenvalue.biUnion fun a _ =>
    (A t.q).finite_hasEigenvalue.biUnion fun b _ =>
      (A t.r).finite_hasEigenvalue.biUnion fun d _ => small a b d).subset
  intro c hc
  let W := (A (t.shift c).p).ker
  have nz : W ≠ ⊥ := fun h => hc (LinearMap.ker_eq_bot.mp h)
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr nz
  have stable (x : U) (v : W) : A x v.val ∈ W := by
    apply LinearMap.mem_ker.mpr
    rw [comm,LinearMap.mem_ker.mp v.property,map_zero]
  let F (x : U) : End K W := ((A x).domRestrict W).codRestrict W (stable x)
  obtain ⟨v,vn,b,d,hb,hd⟩ := Commuting.common (K:=K) (W:=W) (F t.q) (F t.r)
    (fun y => Subtype.ext (comm _ _ _))
  have non : v.val ≠ 0 := fun h => vn (Subtype.ext h)
  have qb : A t.q v.val = b • v.val := congrArg Subtype.val hb
  have rd : A t.r v.val = d • v.val := congrArg Subtype.val hd
  let a := -(2*c*b + c^2*d)
  have pa : A t.p v.val = a • v.val := by
    have h := LinearMap.mem_ker.mp v.property
    simp only [shift,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,qb,rd] at h
    rw [add_assoc] at h
    rw [eq_neg_of_add_eq_zero_left h]
    unfold a
    module
  have eigen (u : U) (x : K) (h : A u v.val = x • v.val) : (A u).HasEigenvalue x :=
    End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨v.val,End.mem_eigenspace_iff.mpr h,non⟩)
  refine Set.mem_iUnion₂.mpr ⟨a,eigen _ _ pa,Set.mem_iUnion₂.mpr
    ⟨b,eigen _ _ qb,Set.mem_iUnion₂.mpr ⟨d,eigen _ _ rd,?_,by unfold a;ring⟩⟩⟩
  rintro ⟨az,bz,dz⟩
  obtain ⟨x,y,z,h⟩ := t.span e
  apply non
  have e' : A e v.val = 0 := by
    rw [h]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,pa,qb,rd,
      az,bz,dz,zero_smul,smul_zero,add_zero]
  rwa [ae,End.one_apply] at e'

end
end Rect33.Low
#print axioms Rect33.Low.Triple.avoid_singular
