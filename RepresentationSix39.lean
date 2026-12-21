module

public import PanelMap39
public import FixedSix39

@[expose] public section

/-! The adjusted tables annihilate the common input column.
One good center already determines this correction. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


theorem Panel.representation [IsAlgClosed K] (A : Panel a η S v D) (C : Common a η) :
    Nonempty (Representation C D) := by
  obtain ⟨B,hB⟩ := A.simultaneous C
  obtain ⟨q,hq⟩ := (B0 a η).mkQ_surjective C.q
  have cols (w : Common.Domain a η) (b : V K) : evaluate b (modify C B w) ∈ D := by
    rw [modify_column]
    change columns a η (w.1.val + C.σ w.2) b - tensor w.2 (B *ᵥ b) ∈ D
    rw [map_add,LinearMap.add_apply,add_sub_assoc]
    exact Submodule.add_mem _ (A.sub (full_in w.1.property b)) (hB b w.2)
  refine ⟨modify C B,_,fun w u => (modify_law hq B w u).1,cols,?_⟩
  let s := (a.toCoefficients.beta.leftInverse q - B) *ᵥ η
  obtain ⟨f,hf⟩ := A.base.window.live
  have mem : tensor f s ∈ D := by
    have eq : evaluate η (modify C B (0,f)) = tensor f s :=
      LinearMap.ext (fun u => (modify_law hq B (0,f) u).2)
    exact eq ▸ cols (0,f) η
  have e : tensor f s = 0 := congrArg Subtype.val (A.detect hf
    (show ((restrict f).domRestrict D) ⟨_,mem⟩ = ((restrict f).domRestrict D) 0 from
      (restrict_tensor f s).trans (map_zero _).symm))
  obtain ⟨u,h⟩ := exists_dotProduct_eq_one _ (A.base.window.center _ hf).1
  have z : (f ⬝ᵥ u) • s = 0 := DFunLike.congr_fun e u
  rw [dotProduct_comm,h,one_smul] at z
  intro w p
  rw [(modify_law hq B w p).2]
  change (w.2 ⬝ᵥ p) • s = 0
  rw [z,smul_zero]


theorem setup_representation [IsAlgClosed K] (A : Data a η S 6)
    (five : finrank K (fullZ a η) = 5) :
    ∃ D : Submodule K (Maps K), finrank K D = 4 ∧
      ∃ C : Common a η, Nonempty (Representation C D) := by
  obtain ⟨v,⟨D,T,F,maps,sub,dim⟩,⟨C⟩⟩ := fixed_six_setup A five
  obtain ⟨U,op,ne,le,cap⟩ := F.preserve sub dim.le
  have P : Panel a η U v D := ⟨F.narrow op ne le,fun f hf => maps f (le hf),
    fun f hf => (cap f hf).trans dim,sub,dim⟩
  exact ⟨D,dim,C,P.representation C⟩

end
end Length39.Section
#print axioms Length39.Section.setup_representation
