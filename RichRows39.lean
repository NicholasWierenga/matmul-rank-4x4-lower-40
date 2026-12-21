module

public import TwoRows39

@[expose] public section

/-! Vary the incident rows inside the anchor hyperplane.
Joint injectivity persists on an open set of centers. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

namespace System

def pencilTest (D : Submodule K (Maps K)) (b p q : V K) :
    V K →ₗ[K] D →ₗ[K] V K × V K where
  toFun g := pair D (rowProject b g p) (rowProject b g q)
  map_add' := by
    intro f g
    unfold pair
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add]
    rfl
  map_smul' := by
    intro c g
    unfold pair
    rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul]
    rfl

theorem rich [IsAlgClosed K] (A : System a η S v D) (hf : f ∈ S) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ g ∈ T, ∃ p q b : V K, f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧ g ⬝ᵥ p = 0 ∧ g ⬝ᵥ q = 0 ∧
        Function.Injective (pair D p q) ∧ f ⬝ᵥ b = 0 ∧ g ⬝ᵥ b ≠ 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨p,q,pn,qn,fp,fq,inj⟩ := A.two_rows hf
  obtain ⟨g,hg,out,gp,gq⟩ := second_center A.base.window hf p q pn qn fp fq
  obtain ⟨b,bg,bf⟩ := unit_separate g f out
  let U := pencilTest D b p q
  let V₀ := {h : V K | finrank K (U h).ker ≤ 0}
  let T := (S ∩ {h | h ∉ coordinateHyperplane b}) ∩ V₀
  have op : OpenLine K T := (A.base.window.line.inter (outside_open _)).inter
    (kernel_open (K:=K) (X:=D) (Y:=V K × V K) U 0)
  have same (x : V K) (gx : g ⬝ᵥ x = 0) : rowProject b g x = x := by
    change (b ⬝ᵥ g) • x - (g ⬝ᵥ x) • b = x
    rw [bg,gx,one_smul,zero_smul,sub_zero]
  have gv : g ∈ V₀ := by
    change finrank K (pair D (rowProject b g p) (rowProject b g q)).ker ≤ 0
    rw [same p gp,same q gq,LinearMap.ker_eq_bot.mpr inj,finrank_bot]
  refine ⟨T,op,⟨g,⟨hg,fun h => zero_ne_one ((show b ⬝ᵥ g = 0 from h).symm.trans bg)⟩,gv⟩,
    fun _ h => h.1.1,?_⟩
  intro h hh
  have nz : b ⬝ᵥ h ≠ 0 := hh.1.2
  have stay (x : V K) (fx : f ⬝ᵥ x = 0) : f ⬝ᵥ rowProject b h x = 0 := by
    change f ⬝ᵥ ((b ⬝ᵥ h) • x - (h ⬝ᵥ x) • b) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,fx,dotProduct_comm f b,bf,smul_zero,smul_zero,sub_zero]
  have inside (x : V K) : h ⬝ᵥ rowProject b h x = 0 :=
    (row_range b h nz).le ⟨x,rfl⟩
  exact ⟨_,_,b,stay p fp,stay q fq,inside p,inside q,
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hh.2)),
    (dotProduct_comm _ _).trans bf,fun e => nz ((dotProduct_comm _ _).trans e)⟩

end System
end
end Length39.Section
