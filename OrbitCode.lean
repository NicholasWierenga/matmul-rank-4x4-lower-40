module

public import OperatorGrowth
public import TwoCodes

@[expose] public section

/-! A subspace with no zero divisors cannot be invariant under
evaluation at a changing affine coordinate. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


variable (t w : I → K)
abbrev times := LinearMap.mulLeft K t

omit [Fintype I] in
theorem strict_growth (B : Submodule K (I → K))
    (no : ∀ i : I, ∀ x ∈ B, t*x - t i • x = 0 → x = 0)
    (A : Submodule K (I → K)) (sub : A ≤ B) (hn : A ≠ ⊥) [FiniteDimensional K A] :
    A < grow (times t) A := by
  obtain ⟨x,hx,hx0⟩ := A.ne_bot_iff.mp hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx0
  apply lt_of_le_of_ne le_sup_left
  intro eq
  have into (y : A) : t*y.val - t i • y.val ∈ A := by
    apply A.sub_mem
    · have h : t*y.val ∈ grow (times t) A := Submodule.mem_sup_right ⟨y.val,y.property,rfl⟩
      exact eq.ge h
    · exact A.smul_mem _ y.property
  let T : Module.End K A := (((times t) - t i • LinearMap.id).domRestrict A).codRestrict _ into
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    exact Subtype.ext (no i _ (sub y.property) (congrArg Subtype.val hy))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj ⟨x,hx⟩
  have e : t i * y.val i - t i * y.val i = x i := congrFun (congrArg Subtype.val hy) i
  exact hi (e.symm.trans (sub_self _))

omit [Fintype I] in
theorem orbit_values (n : ℕ) (x : I → K) (hx : x ∈ orbit (times t) w n) :
    ∃ p : K[X], p.natDegree ≤ n ∧ values t w p = x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨C c,by simp,?_⟩
    funext i
    rw [read_value,eval_C,Pi.smul_apply,smul_eq_mul,mul_comm]
  | succ n ih =>
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨p,hp,rfl⟩ := ih u hu
    obtain ⟨q,hq,rfl⟩ := ih v hv
    refine ⟨p+X*q,?_,?_⟩
    · have hd := natDegree_mul_le_of_le natDegree_X.le hq
      exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    · funext i
      change values t w (p+X*q) i = values t w p i + t i * values t w q i
      rw [read_value,read_value,read_value,eval_add,eval_mul,eval_X]
      ring

theorem orbit_code (B A : Submodule K (I → K))
    (ha : finrank K A = 10) (hb : finrank K B = 12)
    (sub : grow (times t) (grow (times t) A) ≤ B)
    (no : ∀ i : I, ∀ x ∈ B, t*x - t i • x = 0 → x = 0)
    (live : ∀ i, ∃ x ∈ B, x i ≠ 0) :
    ∃ w : I → K, (∀ i, w i ≠ 0) ∧ carries t w B := by
  obtain ⟨w,e⟩ := extremal_orbit _ _ _ ha hb sub (fun _ h hn => strict_growth t B no _ h hn)
  have rep : carries t w B := by
    intro x hx
    rw [← e] at hx
    obtain ⟨p,hp,he⟩ := orbit_values t w 11 _ hx
    exact ⟨p,polynomial_mem (show p.natDegree < 12 by omega),he⟩
  refine ⟨w,?_,rep⟩
  intro i hi
  obtain ⟨x,hx,hn⟩ := live i
  obtain ⟨p,_,rfl⟩ := rep _ hx
  exact hn (by rw [read_value,hi,zero_mul])

end
end Rank39
