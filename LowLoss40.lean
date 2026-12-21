module

public import LowComm40
public import LowOperators40

@[expose] public section

/-! Rank loss from a commuting invariant subspace of the operator pencil. -/
namespace Length39.LowComm
open Module MMRank Matrix Projection44 Square39
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- Two operators together with the identity generate the whole pencil. -/
private theorem directions (p : P3 K) (pn : p ≠ 0) :
    ∃ a b : P3 K, ∀ u, ∃ r s t : K, u = r • p + (s • a + t • b) := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K pn
  have on : Function.Surjective f := by
    intro c
    exact ⟨c • p, by rw [map_smul,hf,smul_eq_mul,mul_one]⟩
  have dim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr on, finrank_top, finrank_self, show finrank K (P3 K) = 3 by simp [P3]] at dim
  let b := finBasisOfFinrankEq K f.ker (show finrank K f.ker = 2 by omega)
  refine ⟨b 0,b 1,?_⟩
  intro u
  let y : f.ker := ⟨u - (f u) • p, by
    rw [LinearMap.mem_ker, map_sub, map_smul, hf, smul_eq_mul, mul_one, sub_self]⟩
  have eq := congrArg f.ker.subtype (b.sum_repr y)
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul] at eq
  refine ⟨f u,b.repr y 0,b.repr y 1,?_⟩
  rw [← sub_eq_iff_eq_add']
  exact eq.symm

omit [FiniteDimensional K X] in
private theorem stable_all (T : P3 K →ₗ[K] End K X) (p a b : P3 K) (unit : T p = LinearMap.id)
    (gen : ∀ u, ∃ r s t : K, u = r • p + (s • a + t • b))
    (Y : Submodule K X) (ha : ∀ x ∈ Y, T a x ∈ Y) (hb : ∀ x ∈ Y, T b x ∈ Y) :
    ∀ u x, x ∈ Y → T u x ∈ Y := by
  intro u x hx
  obtain ⟨r,s,t,rfl⟩ := gen u
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,unit,LinearMap.id_apply]
  exact Y.add_mem (Y.smul_mem r hx) (Y.add_mem (Y.smul_mem _ (ha x hx)) (Y.smul_mem _ (hb x hx)))

private theorem cut_three [IsAlgClosed K] (Y : Submodule K X) (dim : 3 ≤ finrank K Y)
    (A B : End K X) (ha : ∀ x ∈ Y, A x ∈ Y) (hb : ∀ x ∈ Y, B x ∈ Y)
    (hc : ∀ x ∈ Y, A (B x) = B (A x)) :
    ∃ W : Submodule K X, W ≤ Y ∧ finrank K W = 3 ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) := by
  obtain ⟨W,dw,hA,hB,_⟩ := three (A:=A.restrict ha) (B:=B.restrict hb) (⊤ : Submodule K Y)
    (by rw [finrank_top]; exact dim) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun x _ => Subtype.ext (hc _ x.property))
  refine ⟨W.map Y.subtype, Y.map_subtype_le W, (Y.finrank_map_subtype_eq W).trans dw, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hA x hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hB x hx,rfl⟩

private theorem large_orbit (L : P3 K →ₗ[K] X →ₗ[K] V K)
    (p : P3 K) (T : P3 K →ₗ[K] End K X) (k : X) (nz : k ≠ 0)
    (zero : L p k = 0) (rank : 2 ≤ finrank K (L.flip k).range)
    (base : ∀ u x, L p (T u x) = L u x)
    (Y : Submodule K X) (hy : k ∈ Y) (stable : ∀ u x, x ∈ Y → T u x ∈ Y) :
    3 ≤ finrank K Y := by
  let F := (L p).domRestrict Y
  have lower : 2 ≤ finrank K F.range := by
    refine rank.trans (Submodule.finrank_mono ?_)
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨T u k,stable u k hy⟩,base u k⟩
  have pos : 1 ≤ finrank K F.ker := by
    refine Submodule.one_le_finrank_iff.mpr (F.ker.ne_bot_iff.mpr ?_)
    exact ⟨⟨k,hy⟩,zero,fun h => nz (congrArg Subtype.val h)⟩
  have sum := F.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional K X] in
private def observe (U : V K →ₗ[K] X →ₗ[K] V K) (d : V K) : V K →ₗ[K] X →ₗ[K] K :=
  (((dotProductBilin K K).flip d).compRight K (M:=X)).comp U

/-- On a three-dimensional invariant subspace one nonzero parameter can always
kill a given component. Even a three-dimensional parameter plane suffices if
all the resulting functionals have a common nonzero kernel vector. -/
private theorem silence (U : V K →ₗ[K] X →ₗ[K] V K) (d : V K)
    (W : Submodule K X) (dw : finrank K W = 3)
    (P : Submodule K (V K))
    (test : 4 ≤ finrank K P ∨ (finrank K P = 3 ∧
      ∃ k ∈ W, k ≠ 0 ∧ ∀ v ∈ P, U v k ⬝ᵥ d = 0)) :
    ∃ v ∈ P, v ≠ 0 ∧ ∀ x ∈ W, U v x ⬝ᵥ d = 0 := by
  let F : P →ₗ[K] W →ₗ[K] K := ((observe U d).compl₂ W.subtype).domRestrict P
  have dim : finrank K (W →ₗ[K] K) = 3 := by rw [finrank_linearMap,finrank_self,mul_one,dw]
  have bad : ¬ Function.Injective F := by
    intro inj
    rcases test with big | ⟨size,k,hk,nz,kill⟩
    · have le := LinearMap.finrank_le_finrank_of_injective inj
      omega
    · have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (size.trans dim.symm)).mp inj
      let z : W := ⟨k,hk⟩
      obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one K (show z ≠ 0 from fun h => nz (congrArg Subtype.val h))
      obtain ⟨v,rfl⟩ := onto g
      exact zero_ne_one ((show F v z = 0 from kill _ v.property).symm.trans hg)
  obtain ⟨v,hv,nv⟩ := F.ker.ne_bot_iff.mp (fun h => bad (LinearMap.ker_eq_bot.mp h))
  refine ⟨v,v.property,fun h => nv (Subtype.ext h),?_⟩
  intro x hx
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hv) ⟨x,hx⟩

/-- When all parameters in a plane kill the second component on Y,
making that component vanish for every parameter costs at most one dimension. -/
private theorem still_large (U : V K →ₗ[K] X →ₗ[K] V K) (z : V K)
    (Y : Submodule K X) (big : 4 ≤ finrank K Y) (P : Submodule K (V K))
    (size : finrank K P = 3) (kill : ∀ v ∈ P, ∀ x ∈ Y, U v x ⬝ᵥ z = 0) :
    3 ≤ finrank K ↥(Y ⊓ (observe U z).flip.ker) := by
  let F := (observe U z).flip
  have into : (F.domRestrict Y).range ≤ P.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (fun v hv => kill v hv _ x.property)
  have le := Submodule.finrank_mono into
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  rw [size,show finrank K (V K) = 4 by simp [V]] at d
  have small : finrank K (F.domRestrict Y).range ≤ 1 :=
    le.trans (Nat.add_left_cancel (show 3 + finrank K P.dualAnnihilator = 3 + 1 from d)).le
  have sum := (F.domRestrict Y).finrank_range_add_finrank_ker
  change 3 ≤ finrank K ↥(Y ⊓ F.ker)
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq,
    ← LinearMap.ker_domRestrict]
  omega

private theorem finish (U : V K →ₗ[K] X →ₗ[K] V K) (D E : ColMap K)
    (p : P3 K) (T : P3 K →ₗ[K] End K X) (full : D.range ⊔ E.range = ⊤)
    (d : ∀ v u x, U v x ⬝ᵥ D u = U v (T u x) ⬝ᵥ D p)
    (e : ∀ v u x, U v x ⬝ᵥ E u = U v (T u x) ⬝ᵥ E p)
    (W : Submodule K X) (dw : finrank K W = 3)
    (stable : ∀ u x, x ∈ W → T u x ∈ W) (v : V K)
    (dd : ∀ x ∈ W, U v x ⬝ᵥ D p = 0) (ee : ∀ x ∈ W, U v x ⬝ᵥ E p = 0) :
    3 ≤ finrank K (U v).ker := by
  refine dw.ge.trans (Submodule.finrank_mono ?_)
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply dotProduct_eq_zero_iff.mp
  intro z
  have hz : z ∈ D.range ⊔ E.range := by rw [full]; trivial
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [dotProduct_add, d, e, dd _ (stable _ _ hx), ee _ (stable _ _ hx), add_zero]

/-- A nonzero parameter loses at least three domain dimensions. When the second
column lies in the range of the first, stability propagates a single vanishing
component. For a one-dimensional second column space, first remove that
component on the parameter plane, then use the remaining orbit dimension. -/
theorem loss [IsAlgClosed K] [CharZero K]
    (L : P3 K →ₗ[K] X →ₗ[K] V K) (U : V K →ₗ[K] X →ₗ[K] V K)
    (D E : ColMap K) (p : P3 K) (T : P3 K →ₗ[K] End K X) (k : X)
    (dim : finrank K X = 5) (nz : k ≠ 0)
    (ker : (L p).ker = Submodule.span K {k}) (rank : 2 ≤ finrank K (L.flip k).range)
    (unit : T p = LinearMap.id) (symm : ∀ u v x, L u (T v x) = L v (T u x))
    (full : D.range ⊔ E.range = ⊤)
    (pair : E p ∈ D.range ∨ E.range ≤ Submodule.span K {E p})
    (lD : ∀ u x, L u x ⬝ᵥ D p = L p x ⬝ᵥ D u)
    (lE : ∀ u x, L u x ⬝ᵥ E p = L p x ⬝ᵥ E u)
    (d : ∀ v u x, U v x ⬝ᵥ D u = U v (T u x) ⬝ᵥ D p)
    (e : ∀ v u x, U v x ⬝ᵥ E u = U v (T u x) ⬝ᵥ E p)
    (plane : ∃ P : Submodule K (V K), finrank K P = 3 ∧ ∀ v ∈ P, ∃ u, U v = L u) :
    ∃ v : V K, v ≠ 0 ∧ 3 ≤ finrank K (U v).ker := by
  have zero : L p k = 0 :=
    LinearMap.mem_ker.mp (ker.symm ▸ Submodule.subset_span (Set.mem_singleton k))
  have base (u x) : L p (T u x) = L u x := by rw [symm, unit, LinearMap.id_apply]
  have pn : p ≠ 0 := by
    intro hp
    have h : k = 0 := by
      calc
        k = T p k := by rw [unit,LinearMap.id_apply]
        _ = 0 := by rw [hp,map_zero,LinearMap.zero_apply]
    exact nz h
  obtain ⟨a,b,gen⟩ := directions p pn
  have commuting (x : X) : T a (T b x) - T b (T a x) ∈ Submodule.span K {k} := by
    rw [← ker,LinearMap.mem_ker,map_sub,base,base,symm,sub_self]
  obtain ⟨Y,hk,ha,hb,comm⟩ := orbit dim (T a) (T b) k nz commuting
  have sy := stable_all T p a b unit gen Y ha hb
  have big := large_orbit L p T k nz zero rank base Y hk sy
  have whole : 4 ≤ finrank K ↥(⊤ : Submodule K (V K)) := by simp [V]
  rcases pair with early | line
  · obtain ⟨c,hc⟩ := early
    obtain ⟨W,_,dw,wa,wb⟩ := cut_three Y big _ _ ha hb comm
    have sw := stable_all T p a b unit gen W wa wb
    obtain ⟨v,_,vn,dd⟩ := silence U (D p) W dw ⊤ (Or.inl whole)
    refine ⟨v,vn,finish U D E p T full d e W dw sw v dd ?_⟩
    intro x hx
    rw [← hc, d]
    exact dd _ (sw c x hx)
  obtain ⟨P,dp,onP⟩ := plane
  have scales (u : P3 K) : ∃ t : K, t • E p = E u :=
    Submodule.mem_span_singleton.mp (line ⟨u,rfl⟩)
  let zE : X →ₗ[K] K := ((dotProductBilin K K).flip (E p)).comp (L p)
  let H := Y ⊓ zE.ker
  have hkH : k ∈ H := by
    refine ⟨hk,?_⟩
    change L p k ⬝ᵥ E p = 0
    rw [zero,zero_dotProduct]
  have sh (u x) (hx : x ∈ H) : T u x ∈ H := by
    refine ⟨sy u x hx.1,?_⟩
    obtain ⟨t,ht⟩ := scales u
    change L p (T u x) ⬝ᵥ E p = 0
    rw [base,lE,← ht,dotProduct_smul,show L p x ⬝ᵥ E p = 0 from hx.2,smul_zero]
  have dimH := large_orbit L p T k nz zero rank base H hkH sh
  have kill (v) (hv : v ∈ P) (x) (hx : x ∈ H) : U v x ⬝ᵥ E p = 0 := by
    obtain ⟨u,hu⟩ := onP v hv
    obtain ⟨t,ht⟩ := scales u
    rw [hu,lE,← ht,dotProduct_smul,show L p x ⬝ᵥ E p = 0 from hx.2,smul_zero]
  rcases dimH.eq_or_lt with exactH | wide
  · have dk (v) (hv : v ∈ P) : U v k ⬝ᵥ D p = 0 := by
      obtain ⟨u,hu⟩ := onP v hv
      rw [hu,lD,zero,zero_dotProduct]
    obtain ⟨v,hv,vn,dd⟩ := silence U (D p) H exactH.symm P
      (Or.inr ⟨dp,k,hkH,nz,dk⟩)
    exact ⟨v,vn,finish U D E p T full d e H exactH.symm sh v dd (kill v hv)⟩
  let Z := H ⊓ (observe U (E p)).flip.ker
  have dimZ : 3 ≤ finrank K Z := still_large U (E p) H wide P dp kill
  have sz (u x) (hx : x ∈ Z) : T u x ∈ Z := by
    refine ⟨sh u x hx.1, LinearMap.mem_ker.mpr ?_⟩
    obtain ⟨t,ht⟩ := scales u
    apply LinearMap.ext
    intro v
    change U v (T u x) ⬝ᵥ E p = 0
    have h : U v x ⬝ᵥ E p = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hx.2) v
    rw [← e,← ht,dotProduct_smul,h,smul_zero]
  obtain ⟨W,sub,dw,wa,wb⟩ := cut_three Z dimZ (T a) (T b) (sz a) (sz b)
    (fun x hx => comm x hx.1.1)
  have sw := stable_all T p a b unit gen W wa wb
  obtain ⟨v,_,vn,dd⟩ := silence U (D p) W dw ⊤ (Or.inl whole)
  refine ⟨v,vn,finish U D E p T full d e W dw sw v dd ?_⟩
  intro x hx
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp (sub hx).2) v

end
end Length39.LowComm

#print axioms Length39.LowComm.loss
