module

public import SeparatingColumns

@[expose] public section

/-! The joint trace of a product in the base quotient and two
corrected columns must lie on a line. Its inverse image has
dimension at most five. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

variable {b c y t : V K}

def readColumn (a : Square K I) (b : V K) : (I → K) →ₗ[K] V K :=
  ((mulVecBilin K K).flip b).comp a.toCoefficients.beta.leftInverse

def signal (a : Square K I) (η b c : V K) :
    (I → K) →ₗ[K] QuotB a η × V K × V K :=
  (B0 a η).mkQ.prod ((readColumn a b).prod (readColumn a c))

theorem read_base (a : Square K I) (b : V K) (B : M4 K) :
    readColumn a b (a.toCoefficients.beta B) = B *ᵥ b := by
  change a.toCoefficients.beta.leftInverse (a.toCoefficients.beta B) *ᵥ b = _
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]

omit [Fintype I] in
theorem base_zero {B : M4 K} (hB : B ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η)) :
    B *ᵥ η = 0 := by
  funext i
  have e : η ⬝ᵥ (Pi.single i 1 ᵥ* B) = 0 := (mem_matricesInto _ _).mp hB ⟨_,rfl⟩
  rwa [dotProduct_comm,← dotProduct_mulVec,single_dotProduct,one_mul] at e

theorem signal_small (a : Square K I) (sep : Separating η y b c) :
    finrank K (signal a η b c).ker ≤ 4 := by
  let T := (readColumn a y).domRestrict (signal a η b c).ker
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨z,hz⟩ zero
    have h := LinearMap.mem_ker.mp hz
    have base : z ∈ B0 a η := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst h)
    have by' : readColumn a y z = 0 := zero
    have bb : readColumn a b z = 0 := congrArg (fun p => p.2.1) h
    have bc : readColumn a c z = 0 := congrArg (fun p => p.2.2) h
    obtain ⟨B,hB,e⟩ := base
    rw [← e,read_base] at by' bb bc
    have eq := sep B (base_zero hB) by' bb bc
    apply Subtype.ext
    exact e.symm.trans (by rw [eq,map_zero];rfl)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (by simp [V])

namespace Common
variable (C : Common a η)

def box (b s c t : V K) : Submodule K (I → K) :=
  (Submodule.span K {(C.q,s,t)}).comap (signal a η b c)

theorem box_small (s t : V K) (sep : Separating η y b c) :
    finrank K (C.box b s c t) ≤ 5 := by
  let F := signal a η b c
  let H := C.box b s c t
  have sub : H.map F ≤ Submodule.span K {(C.q,s,t)} := Submodule.map_comap_le _ _
  have nz : (C.q,s,t) ≠ (0 : QuotB a η × V K × V K) := fun e => C.nonzero (congrArg Prod.fst e)
  have hi := (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton nz)
  have low : finrank K ↥(H ⊓ F.ker : Submodule K (I → K)) ≤ 4 :=
    (Submodule.finrank_mono inf_le_right).trans (signal_small a sep)
  have sum := count_kernel F H
  change finrank K H ≤ 5
  omega

theorem box_le (b s c t : V K) : C.box b s c t ≤
    extensionBy a η (Submodule.span K {C.q}) := by
  intro x hx
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (show signal a η b c x ∈
    Submodule.span K {(C.q,s,t)} from hx)
  exact Submodule.mem_span_singleton.mpr ⟨d,congrArg Prod.fst hd⟩

end Common
end
end High39.Last
