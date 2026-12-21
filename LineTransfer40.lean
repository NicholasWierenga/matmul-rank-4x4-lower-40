module

public import ProjectedNormal40

@[expose] public section

/-! Column maps modulo a missing row direction. Every nonzero
symmetrizer modulo that direction will have to be injective. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open Length39.Small
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
variable {E : P3 K →ₗ[K] H →ₗ[K] V K} {L : Submodule K (V K)}
variable {G F : P3 K →ₗ[K] V K}

def Balances (E : P3 K →ₗ[K] H →ₗ[K] V K) (G : P3 K →ₗ[K] V K) : Prop :=
  ∀ (C : H) (u v : P3 K), E u C ⬝ᵥ G v = E v C ⬝ᵥ G u

structure FlatRows (E : P3 K →ₗ[K] H →ₗ[K] V K) (L : Submodule K (V K)) : Prop where
  line : finrank K L = 1
  small : ∀ u, u ≠ 0 → finrank K (missingRows E u) ≤ 2
  sub : ∀ u, L ≤ missingRows E u
  hit : ∃ u, missingRows E u = L

namespace FlatRows
variable (A : FlatRows E L)
include A

theorem cost {u : P3 K} (un : u ≠ 0) :
    finrank K ((missingRows E u).map L.mkQ) ≤ 1 := by
  let Q := L.mkQ.domRestrict (missingRows E u)
  have lo : L ≤ Q.ker.map (missingRows E u).subtype := by
    intro x hx
    exact ⟨⟨x,A.sub _ hx⟩,(Submodule.Quotient.mk_eq_zero _).mpr hx,rfl⟩
  have high := Submodule.finrank_mono lo
  rw [Submodule.finrank_map_subtype_eq,A.line] at high
  have eq := Q.finrank_range_add_finrank_ker
  change finrank K Q.range + finrank K Q.ker = finrank K (missingRows E u) at eq
  have low := A.small _ un
  rw [← LinearMap.range_domRestrict]
  change finrank K Q.range ≤ 1
  omega

theorem balanced_range (ok : Balances E G) {u : P3 K} (zero : L.mkQ (G u) = 0) :
    G.range ≤ missingRows E u := by
  rintro _ ⟨v,rfl⟩ _ ⟨C,rfl⟩
  change E u C ⬝ᵥ G v = 0
  rw [ok]
  exact A.sub _ ((Submodule.Quotient.mk_eq_zero _).mp zero) _ ⟨C,rfl⟩

theorem singular_small (ok : Balances E G) (bad : ¬ Function.Injective (L.mkQ.comp G)) :
    finrank K (L.mkQ.comp G).range ≤ 1 ∧ 2 ≤ finrank K (L.mkQ.comp G).ker := by
  obtain ⟨u,hu,un⟩ := (L.mkQ.comp G).ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp bad)
  have lim := (Submodule.finrank_mono (Submodule.map_mono (f:=L.mkQ)
    (A.balanced_range ok (u:=u) hu))).trans (A.cost un)
  rw [← LinearMap.range_comp] at lim
  have eq := (L.mkQ.comp G).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at eq
  exact ⟨lim,by omega⟩

theorem pull_hit (ok : Balances E G) (sym : Balances E F)
    (bad : ¬ Function.Injective (L.mkQ.comp G)) (nz : L.mkQ.comp G ≠ 0) :
    ¬ Function.Injective (L.mkQ.comp F) := by
  intro inj
  let Q := L.mkQ.comp G
  let P := L.mkQ.comp F
  have dim : finrank K (P3 K) = finrank K ((V K) ⧸ L) := by
    rw [Submodule.finrank_quotient,A.line]
    simp [P3,V]
  have onto : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨_,⟨v,rfl⟩,vn⟩ := Q.range.ne_bot_iff.mp (mt LinearMap.range_eq_bot.mp nz)
  obtain ⟨x,hx⟩ := onto (Q v)
  have xn : x ≠ 0 := fun h => vn (hx.symm.trans (by rw [h,map_zero]))
  have sub : (P.domRestrict Q.ker).range ≤ (missingRows E x).map L.mkQ := by
    rintro _ ⟨u,rfl⟩
    refine ⟨F u.val,?_,rfl⟩
    rintro _ ⟨C,rfl⟩
    change E x C ⬝ᵥ F u.val = 0
    rw [sym]
    have eq : F x - G v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp (by
      rw [← Submodule.mkQ_apply,map_sub]
      exact sub_eq_zero.mpr hx)
    have mem := (missingRows E u.val).add_mem (A.sub _ eq)
      (A.balanced_range ok (u:=u.val) u.property (show G v ∈ G.range from ⟨_,rfl⟩))
    rw [sub_add_cancel] at mem
    exact mem _ ⟨C,rfl⟩
  have low := (Submodule.finrank_mono sub).trans (A.cost xn)
  have pi : Function.Injective (P.domRestrict Q.ker) := fun _ _ e => Subtype.ext (inj e)
  rw [LinearMap.finrank_range_of_inj pi] at low
  exact (by decide : ¬(2:ℕ) ≤ 1) ((A.singular_small ok bad).2.trans low)

theorem kernel_shared (ok : Balances E G) (sym : Balances E F)
    (bad : ¬ Function.Injective (L.mkQ.comp G)) (nz : L.mkQ.comp G ≠ 0) :
    (L.mkQ.comp G).ker ≤ (L.mkQ.comp F).ker := by
  let Q := L.mkQ.comp G
  let P := L.mkQ.comp F
  have qd : 2 ≤ finrank K Q.ker := (A.singular_small ok bad).2
  have pd : 2 ≤ finrank K P.ker := (A.singular_small sym (A.pull_hit ok sym bad nz)).2
  have top := (Q.ker ⊔ P.ker).finrank_le
  rw [show finrank K (P3 K) = 3 by simp [P3]] at top
  have dim := Submodule.finrank_sup_add_finrank_inf_eq Q.ker P.ker
  obtain ⟨u,hu,un⟩ := (Q.ker ⊓ P.ker : Submodule K _).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  have eq : Q.range = (missingRows E u).map L.mkQ := by
    have sub := Submodule.map_mono (f:=L.mkQ) (A.balanced_range ok (u:=u) hu.1)
    rw [← LinearMap.range_comp] at sub
    apply Submodule.eq_of_le_of_finrank_le sub
    exact (A.cost un).trans (Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp nz))
  obtain ⟨x,hx⟩ := A.hit
  have mem : P x ∈ Q.range := eq.ge
    ⟨_,A.balanced_range sym (u:=u) hu.2 (show F x ∈ F.range from ⟨_,rfl⟩),rfl⟩
  obtain ⟨v,hv⟩ := mem
  have shift : G v - F x ∈ L := (Submodule.Quotient.mk_eq_zero L).mp (by
    rw [← Submodule.mkQ_apply,map_sub]
    exact sub_eq_zero.mpr hv)
  intro w hw
  have m : F x ∈ missingRows E w := by
    have q := (missingRows E w).sub_mem
      (A.balanced_range ok (u:=w) hw (show G v ∈ G.range from ⟨_,rfl⟩)) (A.sub _ shift)
    rwa [sub_sub_cancel] at q
  apply LinearMap.mem_ker.mpr
  apply (Submodule.Quotient.mk_eq_zero L).mpr
  change F w ∈ L
  rw [← hx]
  rintro _ ⟨C,rfl⟩
  change E x C ⬝ᵥ F w = 0
  rw [sym]
  exact m _ ⟨C,rfl⟩

end FlatRows
end
end Length39.Three
#print axioms Length39.Three.FlatRows.kernel_shared

/-! The line of missing values on a three-dimensional chart gives
a unique direction of column maps modulo that line. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {L : Submodule K (V K)} {c : I → Kˣ}

theorem one_image [IsAlgClosed K] (fr : Frame a η J R) (dim : finrank K (Z3 a η J) = 3)
    (P : Submodule K (P3 K)) (dl : finrank K L = 1)
    (fixed : ∀ z : Z3 a η J, ∀ y, ∀ v ∈ P, second a η J z v *ᵥ y ∈ L) :
    finrank K P ≤ 1 := by
  obtain ⟨x,hx,xn⟩ := L.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp dl.ge)
  have line : Submodule.span K {x} = L := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (by rw [finrank_span_singleton xn,dl])
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ xn
  let A : Z3 a η J →ₗ[K] P →ₗ[K] coordinateHyperplane η :=
    { toFun := fun z => ((family a η J z).flip s).domRestrict P
      map_add' := by intro z w; rw [map_add]; rfl
      map_smul' := by intro t z; rw [map_smul]; rfl }
  let _ : Nontrivial (Z3 a η J) := Module.nontrivial_of_finrank_pos (show 0 < finrank K (Z3 a η J) by omega)
  apply finrank_right_le_one_of_nonsingular_bilinear (by rw [dim];exact (Nat.add_right_cancel (hyper_dim η fr.hη)).symm) A
  intro z u h
  have zero : s ᵥ* second a η J z u.val = 0 := congrArg Subtype.val h
  have kill : second a η J z u.val = 0 := by
    apply Full.matrix_ext
    intro y
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (line.ge (fixed z y _ u.property))
    have eq : s ⬝ᵥ (t • x) = 0 := by
      rw [ht,dotProduct_mulVec,zero,zero_dotProduct]
    rw [dotProduct_smul,hs,smul_eq_mul,mul_one] at eq
    rw [← ht,eq,zero_smul,zero_mulVec]
  have eq : family a η J z u.val = 0 := by
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    change r ᵥ* second a η J z u.val = 0
    rw [kill,vecMul_zero]
  exact (family_nz a η J fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz _ _ eq).imp_right
    fun h => Subtype.ext h

theorem flat_regular [IsAlgClosed K] (fr : Frame a η J R)
    (dim : finrank K (Z3 a η J) = 3)
    (A : FlatRows (chartEval a η J) L)
    (G : P3 K →ₗ[K] V K) (ok : Square39.compatible a η J G)
    (nz : L.mkQ.comp G ≠ 0) : Function.Injective (L.mkQ.comp G) := by
  have bal (F : P3 K →ₗ[K] V K) (h : Square39.compatible a η J F) :
      Balances (chartEval a η J) F := fun C u v => h _ C.property u v
  by_contra bad
  have big := (A.singular_small (bal _ ok) bad).2
  have cap : finrank K (L.mkQ.comp G).ker ≤ 1 := by
    apply one_image fr dim _ A.line
    intro z y u hu
    have zero := A.kernel_shared (bal _ ok)
      (bal _ (column_compatible a η J fr.hη z y)) bad nz hu
    exact (Submodule.Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp zero)
  omega

def ModLine (a : Square K I) (η f : V K) (L : Submodule K (V K)) : Prop :=
  ∀ G ∈ projectedMaps a η f, L.mkQ.comp G ≠ 0 → Function.Injective (L.mkQ.comp G)

theorem mod_line [IsAlgClosed K] (fn : f ≠ 0)
    (G : Good (a.rescale c) η J R f 3) (A : FlatRows (chartEval (a.rescale c) η J) L) :
    ModLine a η f L := by
  let P := J.vecMulLinear.codRestrict (coordinateHyperplane f) (by
    intro u
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero])
  have cover : Function.Surjective P := by
    intro x
    have mem : x.val ∈ J.vecMulLinear.range := by
      rw [chart_image _ fn _ _ G.rd.core.hR G.rd.hf]
      exact x.property
    obtain ⟨v,hv⟩ := mem
    exact ⟨v,Subtype.ext hv⟩
  intro F hF nz
  have ok := column_pair fn G.rd P (fun _ => rfl) _ hF
  have non : L.mkQ.comp (F.comp P) ≠ 0 := by
    intro e
    apply nz
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := cover x
    exact DFunLike.congr_fun e v
  have inj := flat_regular G.rd.core G.dim A _ ok non
  intro x y h
  obtain ⟨v,rfl⟩ := cover x
  obtain ⟨w,rfl⟩ := cover y
  exact congrArg P (inj (show L.mkQ.comp (F.comp P) v = L.mkQ.comp (F.comp P) w from h))

theorem flat_extract [IsAlgClosed K] (fn : f ≠ 0)
    (G : Good (a.rescale c) η J R f 3)
    (cap : ∀ v, v ≠ 0 → 2 ≤ finrank K (evalH (a.rescale c) η J v).range)
    (u : P3 K) (eq : finrank K (evalH (a.rescale c) η J u).range = 3)
    (sub : ∀ v, (evalH (a.rescale c) η J v).range ≤ (evalH (a.rescale c) η J u).range) :
    ∃ L : Submodule K (V K), finrank K L = 1 ∧ ModLine a η f L ∧
      ∀ v, L ≤ missingRows (chartEval (a.rescale c) η J) v := by
  let E := chartEval (a.rescale c) η J
  let L := missingRows E u
  have dim (v : P3 K) : finrank K (missingRows E v) =
      4 - finrank K (evalH (a.rescale c) η J v).range := by
    unfold missingRows
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    rfl
  have A : FlatRows E L := by
    refine ⟨show finrank K (missingRows E u) = 1 by rw [dim,eq],?_,?_,⟨u,rfl⟩⟩
    · intro v vn
      rw [dim]
      have := cap v vn
      omega
    · exact fun v x hx y hy => hx y (sub v hy)
  exact ⟨L,A.line,mod_line fn G A,A.sub⟩

theorem mod_line_rank [IsAlgClosed K] (fn : f ≠ 0) (dim : finrank K L = 1)
    (A : ModLine a η f L) :
    finrank K ((projectedMaps a η f).map (LinearMap.compRight K L.mkQ)) ≤ 1 := by
  let M := (projectedMaps a η f).map (LinearMap.compRight K L.mkQ)
  let _ : AddCommGroup M := Submodule.addCommGroup (R:=K) _
  have dx : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  let _ : Nontrivial (coordinateHyperplane f) := Module.nontrivial_of_finrank_pos
    (show 0 < finrank K (coordinateHyperplane f) by omega)
  have d : finrank K (coordinateHyperplane f) = finrank K ((V K) ⧸ L) := by
    rw [dx,Submodule.finrank_quotient,dim]
    simp [V]
  apply finrank_right_le_one_of_nonsingular_bilinear (U:=M) d M.subtype.flip
  rintro x ⟨_,F,hF,rfl⟩ zero
  by_cases eq : L.mkQ.comp F = 0
  · exact Or.inr (Subtype.ext eq)
  exact Or.inl (A F hF eq (zero.trans (map_zero _).symm))

end
end Length39.Three
#print axioms Length39.Three.flat_extract
#print axioms Length39.Three.mod_line_rank

/-! A line shared across charts. If a full column map takes values on
the missing line on one chart, it does so on every chart of the same
type, by comparison on the plane of intersection. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f g u : V K} {S : Set (V K)} {n : ℕ}
variable {L M : Submodule K (V K)} {F : Maps K}

def FlatAt (a : Square K I) (η f : V K) (L : Submodule K (V K)) : Prop :=
  f ≠ 0 ∧ finrank K L = 1 ∧ ModLine a η f L

theorem FlatAt.tiny [IsAlgClosed K] (A : FlatAt a η f L)
    (big : 2 ≤ finrank K (fullMaps a η)) :
    ∃ F ∈ fullMaps a η, F ≠ 0 ∧ (restrict f F).range ≤ L := by
  let P := fullMaps a η
  let Q := (LinearMap.compRight K L.mkQ).comp ((restrict f).domRestrict P)
  have sub : Q.range ≤ (projectedMaps a η f).map (LinearMap.compRight K L.mkQ) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,mapped_full _ _ _ ⟨x.val,x.property,rfl⟩,rfl⟩
  have small := (Submodule.finrank_mono sub).trans (mod_line_rank A.1 A.2.1 A.2.2)
  have d := Q.finrank_range_add_finrank_ker
  change 2 ≤ finrank K P at big
  change _ + _ = finrank K P at d
  obtain ⟨F,hF,fn⟩ := Q.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  refine ⟨F.val,F.property,fun h => fn (Subtype.ext h),?_⟩
  rintro _ ⟨v,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp hF) v)

omit [Fintype I] in
theorem intersection_two (fn : f ≠ 0) (gn : g ≠ 0) :
    2 ≤ finrank K ↥(coordinateHyperplane f ⊓ coordinateHyperplane g : Submodule K _) := by
  have cost := (coordinateHyperplane f ⊔ coordinateHyperplane g).finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at cost
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane f) (coordinateHyperplane g)
  have d := hyper_dim _ fn
  have e := hyper_dim _ gn
  omega

theorem FlatAt.pass (A : FlatAt a η f L) (B : FlatAt a η g M) (hF : F ∈ fullMaps a η)
    (tiny : (restrict f F).range ≤ L) : (restrict g F).range ≤ M := by
  let P := coordinateHyperplane f ⊓ coordinateHyperplane g
  let R := (M.mkQ.comp F).domRestrict P
  have low : 2 ≤ finrank K P := intersection_two A.1 B.1
  have sub : R.range ≤ L.map M.mkQ := by
    rintro _ ⟨x,rfl⟩
    exact ⟨F x.val,tiny ⟨⟨_,x.property.1⟩,rfl⟩,rfl⟩
  have cap := (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans A.2.1.le)
  have van : M.mkQ.comp (restrict g F) = 0 := by
    by_contra nz
    have inj := B.2.2 _ (mapped_full _ _ _ ⟨F,hF,rfl⟩) nz
    have ri : Function.Injective R := by
      intro x y e
      have h : (⟨_,x.property.2⟩ : coordinateHyperplane g) = ⟨_,y.property.2⟩ := inj e
      exact Subtype.ext (congrArg (fun p : coordinateHyperplane g => p.val) h)
    rw [LinearMap.finrank_range_of_inj ri] at cap
    exact (by decide : ¬ (2:ℕ) ≤ 1) (low.trans cap)
  rintro _ ⟨x,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero M).mp (DFunLike.congr_fun van x)

omit [Fintype I] in
theorem skip_kernel {X : Type*} [AddCommGroup X] [Module K X] (B : V K →ₗ[K] X)
    (kill : B u = 0) (avoid : g ∉ coordinateHyperplane u) :
    (B.domRestrict (coordinateHyperplane g)).range = B.range := by
  refine le_antisymm (by rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩) ?_
  rintro _ ⟨x,rfl⟩
  let c := (g ⬝ᵥ x) / (g ⬝ᵥ u)
  have gn : g ⬝ᵥ u ≠ 0 := fun e => avoid ((dotProduct_comm _ _).trans e)
  have mem : x - c • u ∈ coordinateHyperplane g := by
    change g ⬝ᵥ (x - c • u) = 0
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ gn,sub_self]
  refine ⟨⟨_,mem⟩,?_⟩
  change B (x - c • u) = _
  rw [map_sub,map_smul,kill,smul_zero,sub_zero]

theorem FlatAt.choose_line [IsAlgClosed K] (A : FlatAt a η f L)
    (big : 2 ≤ finrank K (fullMaps a η)) :
    ∃ u : V K, u ≠ 0 ∧ ∃ F ∈ fullMaps a η, F ≠ 0 ∧
      ∀ g, g ∉ coordinateHyperplane u → ∀ M, FlatAt a η g M → M = F.range := by
  obtain ⟨F,hF,fn,tiny⟩ := A.tiny big
  have cost := (Submodule.finrank_mono tiny).trans A.2.1.le
  have d := (restrict f F).finrank_range_add_finrank_ker
  have dim := hyper_dim f A.1
  obtain ⟨x,hx,xn⟩ := (restrict f F).ker.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  have kill : F x.val = 0 := hx
  refine ⟨x.val,fun e => xn (Subtype.ext e),F,hF,fn,?_⟩
  intro g guard M B
  have sub : F.range ≤ M := (skip_kernel F kill guard).ge.trans (A.pass B hF tiny)
  have nz := Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp fn)
  exact (Submodule.eq_of_le_of_finrank_le sub (B.2.1.le.trans nz)).symm

end
end Length39.Three
#print axioms Length39.Three.FlatAt.choose_line

namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f g u : V K} {S : Set (V K)} {n : ℕ}
variable {L : Submodule K (V K)} {F : Maps K}

def Often (P : V K → Prop) : Prop :=
  ∀ U, OpenLine K U → U.Nonempty → ∃ f ∈ U, P f

omit [Fintype I] in
theorem Often.get {P : V K → Prop} (o : Often P) : ∃ f, P f := by
  obtain ⟨f,_,h⟩ := o Set.univ (by intro x _ v; simp) Set.univ_nonempty
  exact ⟨_,h⟩

omit [Fintype I] in
theorem Often.avoid [Infinite K] {P : V K → Prop} (o : Often P) {u : V K} (un : u ≠ 0) :
    Often (fun f => f ∉ coordinateHyperplane u ∧ P f) := by
  intro U op live
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ un
  have nz : v ∉ coordinateHyperplane u :=
    fun h => zero_ne_one ((show u ⬝ᵥ v = 0 from h).symm.trans ((dotProduct_comm _ _).trans hv))
  obtain ⟨f,⟨hf,out⟩,h⟩ := o _ (op.inter (outside_open _))
    (meet_open _ _ op (outside_open _) live ⟨v,nz⟩)
  exact ⟨_,hf,out,h⟩

theorem common_flat [IsAlgClosed K] {P : V K → Prop}
    (many : Often (fun f => P f ∧ ∃ L, FlatAt a η f L))
    (big : 2 ≤ finrank K (fullMaps a η)) :
    ∃ L : Submodule K (V K), finrank K L = 1 ∧ Often (fun f => P f ∧ FlatAt a η f L) := by
  obtain ⟨f,_,M,A⟩ := many.get
  obtain ⟨u,un,D,_,dn,pass⟩ := A.choose_line big
  have every : Often (fun f => P f ∧ FlatAt a η f D.range) := by
    intro U op live
    obtain ⟨g,hg,avoid,p,L,B⟩ := many.avoid un U op live
    exact ⟨g,hg,p,(pass _ avoid _ B) ▸ B⟩
  obtain ⟨_,_,B⟩ := every.get
  exact ⟨_,B.2.1,every⟩

theorem full_outside (prep : Prepared a η) (pos : 1 ≤ finrank K (fullZ a η))
    (dl : finrank K L = 1) : ∃ F ∈ fullMaps a η, L.mkQ.comp F ≠ 0 := by
  by_contra! all
  obtain ⟨x,hx,xn⟩ := (fullZ a η).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  let z : fullZ a η := ⟨x,hx⟩
  have inj : Function.Injective (realize a η z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have eq := beta_realize a η z u
    rw [hu,map_zero] at eq
    have e := (prep.hnz _ (words_mem _ _ u) _ (conductor_le_of_one_mem _ _ prep.h1 hx)
      eq.symm).resolve_right xn
    exact words_injective a η prep.hη (e.trans (map_zero _).symm)
  have kill (v : V K) (s : V K) (hs : s ∈ coordinateOrthogonal L) :
      s ᵥ* realize a η z v = 0 := by
    apply blocked_matrix
    intro y
    have eq := DFunLike.congr_fun (all _ (full_in hx y)) v
    exact hs _ ((Submodule.Quotient.mk_eq_zero L).mp eq)
  have bound := image_bound prep.hη (realize a η z) inj (realize_mem _ _ z)
    (coordinateOrthogonal L) kill
  rw [finrank_coordinateOrthogonal,Fintype.card_fin,dl,
    show finrank K (V K) = 4 by simp [V]] at bound
  contradiction

omit [Fintype I] in
theorem quotient_kernel (F : Maps K) (dl : finrank K L = 1) :
    ∃ u : V K, u ≠ 0 ∧ L.mkQ (F u) = 0 := by
  let Q := L.mkQ.comp F
  have d := Q.finrank_range_add_finrank_ker
  have cap := Q.range.finrank_le
  rw [Submodule.finrank_quotient,dl,show finrank K (V K) = 4 by simp [V]] at cap
  rw [show finrank K (V K) = 4 by simp [V]] at d
  obtain ⟨u,hu,un⟩ := Q.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  exact ⟨u,un,hu⟩

theorem FlatAt.all_rows [Infinite K] (A : FlatAt a η f L)
    (many : Often (fun g => FlatAt a η g L))
    (hF : F ∈ fullMaps a η) (tiny : (restrict f F).range ≤ L) :
    F.range ≤ L := by
  obtain ⟨u,un,kill⟩ := quotient_kernel F A.2.1
  obtain ⟨g,avoid,B⟩ := (many.avoid un).get
  have test := A.pass B hF tiny
  rintro _ ⟨x,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero L).mp
  obtain ⟨z,eq⟩ := (skip_kernel (L.mkQ.comp F) kill avoid).ge
    (show L.mkQ (F x) ∈ (L.mkQ.comp F).range from ⟨x,rfl⟩)
  exact eq.symm.trans ((Submodule.Quotient.mk_eq_zero L).mpr (test ⟨z,rfl⟩))

theorem FlatAt.proportional [IsAlgClosed K] (A : FlatAt a η f L)
    (many : Often (fun g => FlatAt a η g L))
    (hF : F ∈ fullMaps a η) (nz : L.mkQ.comp F ≠ 0)
    (D : coordinateHyperplane f →ₗ[K] V K) (hD : D ∈ projectedMaps a η f) :
    ∃ c : K, L.mkQ.comp D = c • L.mkQ.comp (restrict f F) := by
  let Q := L.mkQ.comp (restrict f F)
  have non : Q ≠ 0 := by
    intro van
    have tiny : (restrict f F).range ≤ L := by
      rintro _ ⟨v,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun van v)
    apply nz
    exact LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero L).mpr
      (A.all_rows many hF tiny (show F x ∈ F.range from ⟨x,rfl⟩))
  let T := (projectedMaps a η f).map (LinearMap.compRight K L.mkQ)
  have mem : Q ∈ T := ⟨_,mapped_full _ _ _ ⟨F,hF,rfl⟩,rfl⟩
  have eq : Submodule.span K {Q} = T := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem))
    ((mod_line_rank A.1 A.2.1 A.2.2).trans_eq (finrank_span_singleton non).symm)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (eq.ge (show L.mkQ.comp D ∈ T from ⟨_,hD,rfl⟩))
  exact ⟨c,hc.symm⟩

theorem FlatAt.special [IsAlgClosed K] (A : FlatAt a η f L)
    (many : Often (fun g => FlatAt a η g L))
    (hF : F ∈ fullMaps a η) (nz : L.mkQ.comp F ≠ 0)
    (kill : L.mkQ (F u) = 0) : ∀ D ∈ fullMaps a η, D u ∈ L := by
  intro D hD
  obtain ⟨c,hc⟩ := A.proportional many hF nz _ (mapped_full _ _ _ ⟨D,hD,rfl⟩)
  have mem := (fullMaps a η).sub_mem hD ((fullMaps a η).smul_mem c hF)
  have tiny : (restrict f (D - c • F)).range ≤ L := by
    rintro _ ⟨v,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (D v.val - c • F v.val) = 0
    rw [map_sub,map_smul]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hc v)
  have m := A.all_rows many mem tiny (show (D - c • F) u ∈ (D - c • F).range from ⟨u,rfl⟩)
  rw [LinearMap.sub_apply,LinearMap.smul_apply] at m
  exact (L.sub_mem_iff_left (L.smul_mem _ ((Submodule.Quotient.mk_eq_zero L).mp kill))).mp m

end
end Length39.Three
#print axioms Length39.Three.FlatAt.special
