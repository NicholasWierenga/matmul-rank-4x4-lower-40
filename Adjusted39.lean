module

public import Consistent39
public import FixedFour39

@[expose] public section

/-! A common correction gives actual matrix-valued maps representing
the product up to one fixed word. Its columns lie in the same four-space. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


abbrev Table (K : Type*) [Field K] := V K →ₗ[K] M4 K

def evaluate (b : V K) : Table K →ₗ[K] Maps K :=
  ((mulVecBilin K K).flip b).compRight K

def modify (C : Common a η) (B : M4 K) : Common.Domain a η →ₗ[K] Table K :=
  (block a η).comp C.merge - (tensor.flip B).comp (LinearMap.snd K _ _)

variable {C : Common a η} {B : M4 K} {q : I → K}

theorem modify_column (C : Common a η) (B : M4 K) (w : Common.Domain a η) (b : V K) :
    evaluate b (modify C B w) = C.adjusted b (B *ᵥ b) w := by
  apply LinearMap.ext
  intro u
  change (block a η (C.merge w) u - (w.2 ⬝ᵥ u) • B) *ᵥ b =
    block a η (C.merge w) u *ᵥ b - (w.2 ⬝ᵥ u) • (B *ᵥ b)
  rw [sub_mulVec,smul_mulVec]

theorem modify_law (hq : (B0 a η).mkQ q = C.q) (B : M4 K) (w : Common.Domain a η) (u : V K) :
    words a η u * C.merge w = a.toCoefficients.beta (modify C B w u) +
      (w.2 ⬝ᵥ u) • (q - a.toCoefficients.beta (a.toCoefficients.beta.leftInverse q - B)) ∧
    modify C B w u *ᵥ η = (w.2 ⬝ᵥ u) • ((a.toCoefficients.beta.leftInverse q - B) *ᵥ η) := by
  let t := w.2 ⬝ᵥ u
  let β := a.toCoefficients.beta
  let x := words a η u * C.merge w
  have h : x - t • q ∈ B0 a η := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (B0 a η).mkQ (x - t • q) = 0
    rw [map_sub,map_smul,hq,C.merge_law,sub_self]
  obtain ⟨L,hL,e⟩ := h
  have lin : β.leftInverse x - t • β.leftInverse q = L := by
    rw [← map_smul,← map_sub,← e]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective) L
  have eq : modify C B w u = L + t • (β.leftInverse q - B) := by
    change β.leftInverse x - t • B = _
    rw [← lin,smul_sub]
    abel
  rw [eq]
  constructor
  · change x = β (L + t • (β.leftInverse q - B)) + t • (q - β (β.leftInverse q - B))
    change β L = x - t • q at e
    rw [map_add,map_smul,e,smul_sub]
    abel
  rw [add_mulVec,base_zero hL,zero_add,smul_mulVec]

structure Representation (C : Common a η) (D : Submodule K (Maps K)) where
  T : Common.Domain a η →ₗ[K] Table K
  q : I → K
  law : ∀ w u, words a η u * C.merge w =
            a.toCoefficients.beta (T w u) + (w.2 ⬝ᵥ u) • q
  cols : ∀ w b, evaluate b (T w) ∈ D
  nil : ∀ w u, T w u *ᵥ η = 0

end
end Length39.Section
