module

public import Commuting40
public import Mathlib.LinearAlgebra.Trace
public import SymmetrySize40

@[expose] public section

/-! The image of a rank-one commutator is killed by the commutator after either of its generators acts once or twice. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


abbrev bracket (A B : End K (V K)) := A*B-B*A

theorem trace_on_line (T : End K (V K)) {z : V K} (nz : z ≠ 0)
    (line : ∀ w, T w ∈ Submodule.span K {z}) (F : End K (V K))
    (low : LinearMap.trace K _ (T*F) = 0) : T (F z) = 0 := by
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ nz
  let ℓ := (dotProductBilin K K x).comp (T*F)
  have eq : T*F = ℓ.smulRight z := by
    apply LinearMap.ext
    intro v
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (line (F v))
    change T (F v) = (x ⬝ᵥ T (F v)) • z
    rw [← e,dotProduct_smul,hx,smul_eq_mul,mul_one]
  rw [eq,LinearMap.trace_smulRight] at low
  change (T*F) z = 0
  rw [eq,LinearMap.smulRight_apply,low,zero_smul]

theorem pair_trace (A B : End K (V K)) :
    LinearMap.trace K _ (bracket A B * A) = 0 ∧
    LinearMap.trace K _ (bracket A B * (A*A)) = 0 := by
  constructor
  · rw [bracket,sub_mul,map_sub,LinearMap.trace_mul_cycle K B A A,sub_self]
  rw [bracket,sub_mul,map_sub,← mul_assoc (A*B) A A,← mul_assoc (B*A) A A,
    LinearMap.trace_mul_cycle K (B*A) A A,← mul_assoc A B A,sub_self]

theorem bracket_words [CharZero K] (A B : End K (V K)) {z : V K} (nz : z ≠ 0)
    (line : ∀ w, bracket A B w ∈ Submodule.span K {z}) :
    bracket A B z = 0 ∧ bracket A B (A z) = 0 ∧ bracket A B (B z) = 0 ∧
    bracket A B (A (A z)) = 0 ∧ bracket A B (B (B z)) = 0 ∧
    bracket A B (A (B z)) = 0 ∧ bracket A B (B (A z)) = 0 := by
  let C := bracket A B
  have h : C z = 0 := trace_on_line C nz line 1
    (by rw [mul_one];unfold C bracket;rw [map_sub,LinearMap.trace_mul_comm,sub_self])
  have p := pair_trace B A
  have rev (M : End K (V K)) : bracket B A * M = -(C*M) := by
    unfold C bracket
    rw [sub_mul,sub_mul,neg_sub]
  rw [rev,rev,map_neg,map_neg,neg_eq_zero,neg_eq_zero] at p
  have q := pair_trace (A+B) B
  have e : bracket (A+B) B = C := by unfold C bracket;rw [add_mul,mul_add];abel
  rw [e] at q
  have aa : C (A (A z)) = 0 := trace_on_line C nz line _ (pair_trace A B).2
  have bb : C (B (B z)) = 0 := trace_on_line C nz line _ p.2
  have d : A (B z) = B (A z) := sub_eq_zero.mp h
  have cc : C ((A+B) ((A+B) z)) = 0 := trace_on_line C nz line _ q.2
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,map_add,map_add,map_add,
    aa,bb,d,zero_add,add_zero] at cc
  rw [← two_smul K] at cc
  have he := (smul_eq_zero.mp cc).resolve_left two_ne_zero
  exact ⟨h,trace_on_line C nz line _ (pair_trace A B).1,
    trace_on_line C nz line _ p.1,aa,bb,by rw [d];exact he,he⟩

end
end Length39.Four.Relations
