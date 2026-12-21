module

public import RegularAnchor40

@[expose] public section

/-! Gluing the chart operators on overlaps, possibly modulo a common kernel line. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}

namespace RegularField
variable (A : RegularField a η r S) [Infinite K]
include A

theorem over (f : V K) (hf : Here S r f) (v : V K) (hv : f ⬝ᵥ v = 0) :
    ∃ g, Here S r g ∧ g ∉ Submodule.span K {f} ∧ g ⬝ᵥ v = 0 := by
  by_cases vn : v = 0
  · obtain ⟨g,hg,out,h,_⟩ := second_center A.win hf.1 r r A.rn A.rn hf.2 hf.2
    exact ⟨g,⟨hg,h⟩,out,by rw [vn,dotProduct_zero]⟩
  obtain ⟨g,hg,out,h,hv⟩ := second_center A.win hf.1 r v A.rn vn hf.2 hv
  exact ⟨g,⟨hg,h⟩,out,hv⟩

theorem split (x : V K) :
    ∃ f g y z, Here S r f ∧ Here S r g ∧ f ⬝ᵥ y = 0 ∧ g ⬝ᵥ z = 0 ∧ y+z=x := by
  obtain ⟨f,h,rf⟩ := A.meet
  obtain ⟨g,hg,out,_⟩ := A.over f ⟨h,rf⟩ r rf
  obtain ⟨y,z,hy,hz,e⟩ := split_rows out x
  exact ⟨f,g,y,z,⟨h,rf⟩,hg,hy,hz,e⟩

theorem bilinear_fill (P : V K → V K → Prop)
    (addl : ∀ u v w, P u w → P v w → P (u+v) w)
    (addr : ∀ u v w, P u v → P u w → P u (v+w))
    (local' : ∀ f, Here S r f → ∀ u v, f ⬝ᵥ u = 0 → f ⬝ᵥ v = 0 → P u v)
    (x y : V K) : P x y := by
  have all (f : V K) (hf : Here S r f) (u : V K) (hu : f ⬝ᵥ u = 0) : P u y := by
    obtain ⟨g,hg,out,h⟩ := A.over f hf u hu
    obtain ⟨v,w,hv,hw,e⟩ := split_rows out y
    rw [← e]
    exact addr _ _ _ (local' _ hf _ _ hu hv) (local' _ hg _ _ h hw)
  obtain ⟨f,g,u,v,hf,hg,hu,hv,e⟩ := A.split x
  rw [← e]
  exact addl _ _ _ (all _ hf _ hu) (all _ hg _ hv)


theorem join {Y : Type*} [AddCommGroup Y] [Module K Y] (F : V K → V K →ₗ[K] Y)
    (same : ∀ f g, Here S r f → Here S r g → ∀ x, f ⬝ᵥ x = 0 → g ⬝ᵥ x = 0 → F f x = F g x) :
    ∃ Q : V K →ₗ[K] Y, ∀ f, Here S r f → ∀ x, f ⬝ᵥ x = 0 → Q x = F f x := by
  obtain ⟨f,fs,fr⟩ := A.meet
  have hf : Here S r f := ⟨fs,fr⟩
  obtain ⟨g,hg,out,_⟩ := A.over _ hf _ fr
  obtain ⟨P,pf,pg⟩ := join_two out (F f) (F g) (same _ _ hf hg)
  obtain ⟨z,zn,fz,gz⟩ := choose_axis A.rn (A.win.center _ fs).1 (A.win.center _ hg.1).1
  have hits (k : V K) (hk : Here S r k) (nz : k ⬝ᵥ z ≠ 0)
      (x : V K) (hx : k ⬝ᵥ x = 0) : P x = F k x := by
    obtain ⟨u,w,fu,gw,ku,kw,e⟩ := split_again out fz gz nz hx
    rw [← e,map_add,map_add,pf _ fu,pg _ gw,
      same _ _ hf hk _ fu ku,same _ _ hg hk _ gw kw]
  refine ⟨P,?_⟩
  intro h hh x hx
  by_cases fx : f ⬝ᵥ x = 0
  · exact (pf _ fx).trans (same _ _ hf hh _ fx hx)
  obtain ⟨k,hk,kx,nz⟩ := change_center A.win.line hh hx fr fz fx zn
  exact (hits _ hk nz _ kx).trans (same _ _ hk hh _ kx hx)

end RegularField

namespace RegularField
variable (T : RegularField a η r S)

def Consistent : Prop :=
  ∀ f g, Here S r f → Here S r g → ∀ x, f ⬝ᵥ x = 0 → g ⬝ᵥ x = 0 → T.op f x = T.op g x

theorem common_difference (hf : Here S r f) (hg : Here S r g)
    (fx : f ⬝ᵥ x = 0) (gx : g ⬝ᵥ x = 0) (y : V K) :
    T.op f x y - T.op g x y ∈ hidden a η f r := by
  apply hidden_iff.mpr
  intro z hz
  have mem := (atZ_iff _ _ _ _).mp hz
  rw [sub_vecMul,T.pair f hf x fx z (mem _ hf.2) (mem _ fx),
    T.pair g hg x gx z (mem _ hf.2) (mem _ fx),sub_self]

theorem discrepancy (hf : Here S r f) (hg : Here S r g)
    (fx : f ⬝ᵥ x = 0) (gx : g ⬝ᵥ x = 0) (ne : T.op f x y ≠ T.op g x y) :
    finrank K (hidden a η f r) = 1 ∧ hidden a η f r = hidden a η g r := by
  let b := T.op f x y - T.op g x y
  have bn : b ≠ 0 := sub_ne_zero.mpr ne
  have le : Submodule.span K {b} ≤ hidden a η f r :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (T.common_difference hf hg fx gx y)
  have eq := Submodule.eq_of_le_of_finrank_le le
    ((T.small _ hf.1).trans_eq (finrank_span_singleton bn).symm)
  have sub : Submodule.span K {b} ≤ hidden a η g r := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    rw [show b = -(T.op g x y - T.op f x y) by rw [neg_sub]]
    exact Submodule.neg_mem _ (T.common_difference hg hf gx fx y)
  rw [← eq,finrank_span_singleton bn]
  exact ⟨rfl,Submodule.eq_of_le_of_finrank_le sub
    ((T.small _ hg.1).trans_eq (finrank_span_singleton bn).symm)⟩

theorem witness [Infinite K] (bad : ¬ T.Consistent) :
    ∃ f g x y, Here S r f ∧ Here S r g ∧ g ∉ Submodule.span K {f} ∧
      f ⬝ᵥ x = 0 ∧ g ⬝ᵥ x = 0 ∧ T.op f x y ≠ T.op g x y := by
  unfold Consistent at bad
  push Not at bad
  obtain ⟨f,g,hf,hg,x,fx,gx,ne⟩ := bad
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp ne
  by_cases out : g ∉ Submodule.span K {f}
  · exact ⟨f,g,x,y,hf,hg,out,fx,gx,hy⟩
  obtain ⟨k,hk,ko,kx⟩ := T.over _ hf _ fx
  by_cases e : T.op f x y = T.op k x y
  · have sub : Submodule.span K {g} ≤ Submodule.span K {f} :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (not_not.mp out)
    exact ⟨g,k,x,y,hg,hk,fun h => ko (sub h),gx,kx,fun h => hy (e.trans h.symm)⟩
  exact ⟨f,k,x,y,hf,hk,ko,fx,kx,e⟩

def shrink (U : Set (V K)) (sub : U ⊆ S) (opU : OpenLine K U) (ne : ∃ g, Here U r g) :
    RegularField a η r U where
  win := ⟨T.win.prep,opU,⟨ne.choose,ne.choose_spec.1⟩,
    fun g h => T.win.center g (sub h),fun g h => T.win.dim g (sub h)⟩
  rn := T.rn
  live := T.live
  meet := ne
  op := T.op
  unit := fun g h => T.unit g ⟨sub h.1,h.2⟩
  pair := fun g h => T.pair g ⟨sub h.1,h.2⟩
  commute := fun g h => T.commute g ⟨sub h.1,h.2⟩
  small := fun g h => T.small g (sub h)
  den := T.den
  alg := T.alg
  nz := fun g h => T.nz g (sub h)
  N := T.N
  num := T.num
  agree := fun g h => T.agree g (sub h)

end RegularField

namespace RegularField
variable (T : RegularField a η r S)

theorem shrink_line [Infinite K] (bad : ¬ T.Consistent) :
    ∃ U, ∃ A : RegularField a η r U, ¬ A.Consistent ∧
      ∃ L : Submodule K (V K), finrank K L = 1 ∧ ∀ h, Here U r h → hidden a η h r = L := by
  obtain ⟨f,g,x,y,hf,hg,go,fx,gx,e⟩ := T.witness bad
  obtain ⟨v,gv,F⟩ := separate_row _ _ go
  have fv : f ⬝ᵥ v = 0 := F _ (Submodule.mem_span_singleton_self _)
  let z := fun h => rowProject v h x
  let B := fun h => T.den h • T.op f (z h) y - T.N h (z h) y
  have alg : Algebraic B := by
    have poly : Algebraic z := (Algebraic.linear (rowProject v)).apply_map (Algebraic.const x)
    exact (T.alg.smul ((poly.map (T.op f)).apply_map (Algebraic.const y))).sub
      ((T.num.apply_map poly).apply_map (Algebraic.const y))
  let U := S ∩ {h | B h ≠ 0}
  have op := T.win.line.inter alg.outside
  have val (h) (hs : h ∈ S) : B h = T.den h • (T.op f (z h) y - T.op h (z h) y) := by
    unfold B
    rw [← T.agree h hs,LinearMap.smul_apply,LinearMap.smul_apply,smul_sub]
  have gu : g ∈ U := by
    refine ⟨hg.1,?_⟩
    change B g ≠ 0
    rw [val _ hg.1,show z g = (v ⬝ᵥ g) • x by
      change (v ⬝ᵥ g) • x - (g ⬝ᵥ x) • v = _;rw [gx,zero_smul,sub_zero],
      map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,← smul_sub]
    exact smul_ne_zero (T.nz _ hg.1) (smul_ne_zero ((dotProduct_comm _ _).trans_ne gv)
      (sub_ne_zero.mpr e))
  let A := T.shrink U (fun _ h => h.1) op ⟨g,gu,hg.2⟩
  refine ⟨U,A,?_,hidden a η f r,(T.discrepancy hf hg fx gx e).1,?_⟩
  · intro same
    let C := fun h => T.den h • T.op g x y - T.N h x y
    have alg' : Algebraic C := (T.alg.smul (Algebraic.const _)).sub
      ((T.num.apply_map (Algebraic.const _)).apply_map (Algebraic.const _))
    have fn : C f ≠ 0 := by
      unfold C
      rw [← T.agree _ hf.1,LinearMap.smul_apply,LinearMap.smul_apply,← smul_sub]
      exact smul_ne_zero (T.nz _ hf.1) (sub_ne_zero.mpr (Ne.symm e))
    have inj : Function.Injective (fun c : K => 1-c) := by
      intro a b h
      exact sub_right_inj.mp h
    have exc := (op g gu (f-g)).union ((alg'.outside f fn (g-f)).preimage inj.injOn)
    obtain ⟨c,hc⟩ := exc.exists_notMem
    let h := g+c • (f-g)
    have hu : h ∈ U := by_contra (fun h => hc (Or.inl h))
    have hn : C h ≠ 0 := by
      rw [show h = f+(1-c) • (g-f) by unfold h;module]
      exact by_contra (fun k => hc (Or.inr k))
    have hkill (u : V K) (a : f ⬝ᵥ u = 0) (b : g ⬝ᵥ u = 0) : h ⬝ᵥ u = 0 := by
      unfold h;rw [add_dotProduct,smul_dotProduct,sub_dotProduct,a,b,sub_self,smul_zero,zero_add]
    have eq : T.op g x = T.op h x := same g h ⟨gu,hg.2⟩ ⟨hu,hkill r hf.2 hg.2⟩ x gx (hkill x fx gx)
    apply hn
    unfold C
    rw [← T.agree h hu.1,LinearMap.smul_apply,LinearMap.smul_apply,eq,sub_self]
  intro h hh
  have fz : f ⬝ᵥ z h = 0 := by
    change f ⬝ᵥ ((v ⬝ᵥ h) • x - (h ⬝ᵥ x) • v) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,fx,fv,smul_zero,smul_zero,sub_zero]
  have hz : h ⬝ᵥ z h = 0 := by
    change h ⬝ᵥ ((v ⬝ᵥ h) • x - (h ⬝ᵥ x) • v) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm v h,mul_comm,sub_self]
  have hn : T.op f (z h) y ≠ T.op h (z h) y := by
    intro k
    apply hh.1.2
    rw [val _ hh.1.1,k,sub_self,smul_zero]
  exact (T.discrepancy hf ⟨hh.1.1,hh.2⟩ fz hz hn).2.symm

end RegularField

end
end Length39.Three

#print axioms Length39.Three.RegularField.shrink_line

