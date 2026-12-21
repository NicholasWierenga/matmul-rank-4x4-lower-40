module

public import SplitAgain
public import NoGlobal

@[expose] public section

/-! A failure of agreement is necessary. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

omit [Fintype I] in
theorem join_two {Y : Type*} [AddCommGroup Y] [Module K Y]
    (out : g ∉ Submodule.span K {f}) (F G : V K →ₗ[K] Y)
    (same : ∀ v, f ⬝ᵥ v = 0 → g ⬝ᵥ v = 0 → F v = G v) :
    ∃ P : V K →ₗ[K] Y, (∀ v, f ⬝ᵥ v = 0 → P v = F v) ∧
      (∀ v, g ⬝ᵥ v = 0 → P v = G v) := by
  obtain ⟨x,nz,hx⟩ := separate_row _ _ out
  have fx : f ⬝ᵥ x = 0 := hx _ (Submodule.subset_span (Set.mem_singleton _))
  let φ := (g ⬝ᵥ x)⁻¹ • dotProductBilin K K g
  let P := G + φ.smulRight (F x - G x)
  refine ⟨P,?_,?_⟩
  · intro v hv
    let c := φ v
    have cg : g ⬝ᵥ (v-c • x) = 0 := by
      change g ⬝ᵥ (v - ((g ⬝ᵥ x)⁻¹ * (g ⬝ᵥ v)) • x) = 0
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_comm (g ⬝ᵥ x)⁻¹,
        ← div_eq_mul_inv,div_mul_cancel₀ _ nz,sub_self]
    have cf : f ⬝ᵥ (v-c • x) = 0 := by rw [dotProduct_sub,dotProduct_smul,hv,fx,smul_zero,sub_self]
    have e := same _ cf cg
    rw [map_sub,map_sub,map_smul,map_smul] at e
    change G v + c • (F x - G x) = F v
    rw [smul_sub,← sub_add_cancel (F v) (c • F x),e]
    abel
  intro v hv
  change G v + ((g ⬝ᵥ x)⁻¹ * (g ⬝ᵥ v)) • (F x - G x) = G v
  rw [hv,mul_zero,zero_smul,add_zero]

namespace Anchor
variable [IsAlgClosed K] (A : Anchor a η r S)
include A

def Consistent (a : Square K I) (η r : V K) (S : Set (V K)) : Prop :=
  ∀ f g, Here S r f → Here S r g → ∀ (D : Located a η f) (E : Located a η g),
    D.row = r → E.row = r → ∀ x, f ⬝ᵥ x = 0 → g ⬝ᵥ x = 0 → D.ops x = E.ops x

theorem inconsistent (same : Consistent a η r S) : False := by
  obtain ⟨f,fs,fr⟩ := A.live
  have hf : Here S r f := ⟨fs,fr⟩
  obtain ⟨g,hg,out,_⟩ := A.over _ hf _ fr
  obtain ⟨F,ef⟩ := A.locate _ fs fr
  obtain ⟨G,eg⟩ := A.locate _ hg.1 hg.2
  obtain ⟨P,pf,pg⟩ := join_two (Y:=End K (V K)) out F.ops G.ops
    (same _ _ hf hg F G ef eg)
  obtain ⟨z,zn,fz,gz⟩ := choose_axis A.rn (A.win.center _ fs).1 (A.win.center _ hg.1).1
  have hits (k : V K) (hk : Here S r k) (nz : k ⬝ᵥ z ≠ 0)
      (K' : Located a η k) (ek : K'.row = r) (x : V K) (hx : k ⬝ᵥ x = 0) : P x = K'.ops x := by
    obtain ⟨u,w,fu,gw,ku,kw,e⟩ := split_again out fz gz nz hx
    rw [← e,map_add,map_add,pf _ fu,pg _ gw,
      same _ _ hf hk F K' ef ek _ fu ku,same _ _ hg hk G K' eg ek _ gw kw]
  apply A.no_extension P
  intro h hh
  obtain ⟨H,eh⟩ := A.locate _ hh.1 hh.2
  refine ⟨H,eh,?_⟩
  intro x hx
  by_cases fx : f ⬝ᵥ x = 0
  · exact (pf _ fx).trans (same _ _ hf hh F H ef eh _ fx hx)
  obtain ⟨k,hk,kx,nz⟩ := change_center A.win.line hh hx fr fz fx zn
  obtain ⟨K',ek⟩ := A.locate _ hk.1 hk.2
  exact (hits _ hk nz K' ek _ kx).trans (same _ _ hk hh K' H ek eh _ kx hx)

end Anchor
end
end Five39
