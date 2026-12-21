module

public import Compatible39
public import RichRows39

@[expose] public section

/-! Lifted column readings admit fixed corrections whenever the
projected family is fixed. A partial inverse chooses all corrections
simultaneously and linearly. -/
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
variable [IsAlgClosed K] (A : System a η S v D)
include A

theorem uniform (F : V K →ₗ[K] Maps K)
    (valid : ∀ f ∈ S, restrict f (F f) ∈ projectedMaps a η f) :
    ∃ x : V K, ∀ g, F g - tensor g x ∈ D := by
  have choose (g : V K) (hg : g ∈ S) : ∃ x, F g - tensor g x ∈ D := by
    have m := (A.fixed _ hg).ge (valid _ hg)
    obtain ⟨x,hx⟩ := (simple_iff D (A.base.window.center _ hg).1 (F g)).mpr m
    refine ⟨x,(Submodule.Quotient.mk_eq_zero _).mp ?_⟩
    change D.mkQ (F g - tensor g x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hx.symm
  obtain ⟨f,hf⟩ := A.base.window.live
  obtain ⟨x,hx⟩ := choose f hf
  obtain ⟨T,op,ne,le,good⟩ := A.rich hf
  have on_T (g : V K) (hg : g ∈ T) : F g - tensor g x ∈ D := by
    obtain ⟨p,q,b,fp,fq,gp,gq,inj,fb,gb⟩ := good g hg
    obtain ⟨c,cn,hc⟩ := A.base.window.line.line f hf g
    obtain ⟨y,hy⟩ := choose g (le hg)
    obtain ⟨z,hz⟩ := choose _ hc
    have e := compatible F (A.base.window.center _ hf).1 fp fq gp gq inj fb gb cn hx hy hz
    rwa [e] at hy
  obtain ⟨p,hp⟩ := ne
  refine ⟨x,?_⟩
  intro g
  obtain ⟨t,tn,ht⟩ := op.line p hp g
  let L := F - tensor.flip x
  have h : L (p + t • g) ∈ D := on_T _ ht
  rw [map_add,map_smul] at h
  exact (Submodule.smul_mem_iff D tn).mp ((Submodule.add_mem_iff_right D
    (show L p ∈ D from on_T p hp)).mp h)

theorem simultaneous (C : Common a η) :
    ∃ B : M4 K, ∀ b f, C.read b f - tensor f (B *ᵥ b) ∈ D := by
  let F : V K →ₗ[K] V K →ₗ[K] Maps K := ((High39.Last.columns a η).comp C.σ).flip
  let U := (D.mkQ.compRight K).comp F
  let X := (simpleClass D).flip
  obtain ⟨L,hL⟩ := partial_inverse (K:=K) (X:=V K) (Y:=Maps K ⧸ D) X
  let B := LinearMap.toMatrix' (L.comp U)
  refine ⟨B,?_⟩
  intro b f
  have mem : U b ∈ X.range := by
    obtain ⟨s,hs⟩ := A.uniform (C.read b) (fun g _ => C.read_in g b)
    refine ⟨s,?_⟩
    apply LinearMap.ext
    intro g
    have z := (Submodule.Quotient.mk_eq_zero D).mpr (hs g)
    change D.mkQ (C.read b g - tensor g s) = 0 at z
    rw [map_sub] at z
    exact (sub_eq_zero.mp z).symm
  have e : B *ᵥ b = L (U b) := DFunLike.congr_fun (Matrix.toLin'_toMatrix' (L.comp U)) b
  apply (Submodule.Quotient.mk_eq_zero D).mp
  change D.mkQ (C.read b f - tensor f (B *ᵥ b)) = 0
  rw [e,map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (hL _ mem) f).symm

end System
end
end Length39.Section
#print axioms Length39.Section.System.simultaneous
