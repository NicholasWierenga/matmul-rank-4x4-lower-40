module

public import BoundaryRows40

@[expose] public section

/-! The scalar quadrics of the full first product have no rank-one
member when the total row span is a plane. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


abbrev annih (a : Square K I) (η : V K) := coordinateOrthogonal (rowSpace a η)

def forms (a : Square K I) (η : V K) (d : Rank344.D a η) : V K →ₗ[K] Maps K :=
  ((Matrix.mulVecBilin K K).comp (Cubic.matrix a η d)).flip

variable {d : Rank344.D a η} {y z : V K} {M : Maps K}

theorem forms_apply (d : Rank344.D a η) (y x : V K) :
    forms a η d y x = Cubic.matrix a η d x *ᵥ y := rfl

theorem forms_sym (hn : η ≠ 0) (d : Rank344.D a η) (y u v : V K) :
    u ⬝ᵥ forms a η d y v = v ⬝ᵥ forms a η d y u := by
  rw [forms_apply,forms_apply,dotProduct_mulVec,dotProduct_mulVec,Cubic.symmetric _ _ hn]

theorem annih_iff (a : Square K I) (η y : V K) :
    y ∈ annih a η ↔ ∀ C ∈ Rank344.Phys a η, C *ᵥ y = 0 := by
  constructor
  · intro h C hc
    funext i
    have eq : (Pi.single i 1 ᵥ* C) ⬝ᵥ y = 0 := h _ (into_rows hc _)
    rwa [← dotProduct_mulVec,single_dotProduct,one_mul] at eq
  intro h
  change rowSpace a η ≤ ((dotProductBilin K K).flip y).ker
  apply iSup_le
  intro u
  rintro _ ⟨C,rfl⟩
  change (u ᵥ* C.val) ⬝ᵥ y = 0
  rw [← dotProduct_mulVec,h _ C.property,dotProduct_zero]

namespace Boundary
variable (A : Boundary a η S)
include A

theorem forms_ker (dn : d ≠ 0) : (forms a η d).ker = annih a η := by
  ext y
  rw [annih_iff,A.full_form dn]
  constructor
  · rintro e _ ⟨x,rfl⟩
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp e) x
  intro h
  exact LinearMap.mem_ker.mpr (LinearMap.ext fun x => h _ ⟨x,rfl⟩)

theorem forms_dim (dn : d ≠ 0) :
    finrank K (forms a η d).range = finrank K (rowSpace a η) := by
  have eq := (forms a η d).finrank_range_add_finrank_ker
  rw [A.forms_ker dn,annih,finrank_coordinateOrthogonal,Fintype.card_fin,
    show finrank K (V K) = 4 by simp [V]] at eq
  have hi := (rowSpace a η).finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at hi
  change finrank K (forms a η d).range + (4 - finrank K (rowSpace a η)) = 4 at eq
  omega

variable [IsAlgClosed K]

theorem no_radical (rect : RectBound K 3 33) (dn : d ≠ 0) (un : u ≠ 0) :
    ∃ Q ∈ (forms a η d).range, Q u ≠ 0 := by
  by_contra! h
  have kill : Cubic.matrix a η d u = 0 := by
    apply Full.matrix_ext
    intro y
    rw [zero_mulVec]
    exact h _ ⟨y,rfl⟩
  exact un (full_injection rect A.data.win.prep A.data.size d dn
    (kill.trans (map_zero _).symm))

theorem no_square (rect : RectBound K 3 33) (dn : d ≠ 0)
    (h : finrank K (rowSpace a η) = 2) (mem : M ∈ (forms a η d).range) (nz : M ≠ 0) :
    2 ≤ finrank K M.range := by
  obtain ⟨y,rfl⟩ := mem
  let Q := forms a η d y
  have ny : y ∉ annih a η := fun m => nz
    (LinearMap.mem_ker.mp ((A.forms_ker dn).ge m))
  let W := rowSpace a η ⊓ coordinateHyperplane y
  have lt : W < rowSpace a η := by
    apply lt_of_le_not_ge inf_le_left
    intro sub
    apply ny
    intro x hx
    change x ⬝ᵥ y = 0
    rw [dotProduct_comm]
    exact (sub hx).2
  have small := Submodule.finrank_lt_finrank_of_lt lt
  by_contra! low
  have dim := Q.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  change finrank K Q.range < 2 at low
  apply A.no_part rect Q.ker W (by omega) (by omega)
  intro C hc v hv
  refine ⟨into_rows hc _,?_⟩
  rw [A.full_form dn] at hc
  obtain ⟨u,rfl⟩ := hc
  change y ⬝ᵥ (v ᵥ* Cubic.matrix a η d u) = 0
  rw [dotProduct_comm,Cubic.symmetric _ _ A.data.win.prep.hη,
    ← dotProduct_mulVec,← forms_apply]
  change u ⬝ᵥ Q v = 0
  rw [LinearMap.mem_ker.mp hv,dotProduct_zero]

end Boundary
end
end Length39.Three
#print axioms Length39.Three.Boundary.no_square

/-! A pencil of symmetric matrices without a common kernel and without
rank one still has rank at least two after restriction to a suitable
open family of hyperplanes. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {M : Submodule K (Maps K)} {P Q : Maps K}

omit [Fintype I] in
theorem pair_span (dim : finrank K M = 2) (pm : P ∈ M) (pn : P ≠ 0) (qm : Q ∈ M)
    (out : Q ∉ Submodule.span K {P}) :
    M = Submodule.span K {P} ⊔ Submodule.span K {Q} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (sup_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr pm))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr qm)))
  rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton pn,dim]

omit [Fintype I] in
theorem kernel_pick (P : Maps K) (low : finrank K P.range ≤ 2) :
    ∃ x, x ≠ 0 ∧ P x = 0 := by
  have d := P.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  obtain ⟨x,hx,xn⟩ := P.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  exact ⟨x,xn,hx⟩

omit [Fintype I] in
theorem separate_images (dim : finrank K M = 2)
    (faith : ∀ x, x ≠ 0 → ∃ R ∈ M, R x ≠ 0)
    (sym : ∀ R ∈ M, ∀ x y, x ⬝ᵥ R y = y ⬝ᵥ R x)
    (pm : P ∈ M) (pn : P ≠ 0) (dp : finrank K P.range ≤ 2)
    (qm : Q ∈ M) (out : Q ∉ Submodule.span K {P}) (dq : finrank K Q.range ≤ 2) :
    Disjoint P.ker Q.ker ∧ Disjoint P.range Q.range := by
  have dis : Disjoint P.ker Q.ker := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    by_contra xn
    obtain ⟨R,hR,xr⟩ := faith x xn
    rw [pair_span dim pm pn qm out] at hR
    obtain ⟨X,hX,Y,hY,rfl⟩ := Submodule.mem_sup.mp hR
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hX
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hY
    exact xr (by rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.mem_ker.mp hx,LinearMap.mem_ker.mp hy,smul_zero,smul_zero,add_zero])
  have cover : P.ker ⊔ Q.ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have d := P.finrank_range_add_finrank_ker
    have e := Q.finrank_range_add_finrank_ker
    have h := Submodule.finrank_sup_add_finrank_inf_eq P.ker Q.ker
    rw [dis.eq_bot,finrank_bot] at h
    have four : finrank K (V K) = 4 := by simp [V]
    have up := (P.ker ⊔ Q.ker).finrank_le
    omega
  refine ⟨dis,?_⟩
  rw [Submodule.disjoint_def]
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  funext i
  obtain ⟨u,hu,v,hv,w⟩ := Submodule.mem_sup.mp
    (show Pi.single i 1 ∈ P.ker ⊔ Q.ker by rw [cover]; trivial)
  have h : (u+v) ⬝ᵥ P x = 0 := by
    rw [add_dotProduct,sym P pm,LinearMap.mem_ker.mp hu,dotProduct_zero,← e,sym Q qm,
      LinearMap.mem_ker.mp hv,dotProduct_zero,zero_add]
  rwa [w,single_dotProduct,one_mul] at h

omit [Fintype I] in
theorem pencil_pick (dim : finrank K M = 2)
    (faith : ∀ x, x ≠ 0 → ∃ R ∈ M, R x ≠ 0)
    (sym : ∀ R ∈ M, ∀ x y, x ⬝ᵥ R y = y ⬝ᵥ R x) :
    ∃ x y : V K, x ≠ 0 ∧ y ≠ 0 ∧
      ∀ R ∈ M, finrank K R.range ≤ 2 → R x = 0 ∨ R y = 0 := by
  by_cases h : ∃ P ∈ M, P ≠ 0 ∧ finrank K P.range ≤ 2
  · obtain ⟨P,pm,pn,dp⟩ := h
    obtain ⟨x,xn,px⟩ := kernel_pick P dp
    by_cases k : ∃ Q ∈ M, Q ∉ Submodule.span K {P} ∧ finrank K Q.range ≤ 2
    · obtain ⟨Q,qm,out,dq⟩ := k
      obtain ⟨y,yn,qy⟩ := kernel_pick Q dq
      obtain ⟨dk,dr⟩ := separate_images dim faith sym pm pn dp qm out dq
      refine ⟨x,y,xn,yn,?_⟩
      intro R hr low
      rw [pair_span dim pm pn qm out] at hr
      obtain ⟨X,hX,Y,hY,rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hX
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hY
      by_cases bn : b = 0
      · exact Or.inr (by rw [bn,zero_smul,zero_add,LinearMap.smul_apply,qy,smul_zero])
      by_cases cn : c = 0
      · exact Or.inl (by rw [cn,zero_smul,add_zero,LinearMap.smul_apply,px,smul_zero])
      obtain ⟨z,zn,eq⟩ := kernel_pick _ low
      rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply] at eq
      have kill : b • P z = 0 := by
        apply Submodule.disjoint_def.mp dr
        · exact P.range.smul_mem b ⟨_,rfl⟩
        rw [eq_neg_of_add_eq_zero_left eq]
        exact Q.range.neg_mem (Q.range.smul_mem c ⟨_,rfl⟩)
      rw [kill,zero_add] at eq
      exact False.elim (zn (Submodule.disjoint_def.mp dk z
        ((smul_eq_zero.mp kill).resolve_left bn) ((smul_eq_zero.mp eq).resolve_left cn)))
    refine ⟨x,x,xn,xn,?_⟩
    intro Q hQ dq
    have mem : Q ∈ Submodule.span K {P} := by_contra fun out => k ⟨Q,hQ,out,dq⟩
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp mem
    exact Or.inl (by rw [LinearMap.smul_apply,px,smul_zero])
  obtain ⟨x,xn⟩ := exists_ne (0 : V K)
  refine ⟨x,x,xn,xn,fun R hR low => ?_⟩
  have eq : R = 0 := by_contra fun n => h ⟨R,hR,n,low⟩
  exact Or.inl (by rw [eq];rfl)

end
end Length39.Three
#print axioms Length39.Three.pencil_pick

/-! A rank-two image for the full first product forces the projected
second-conductor columns into its orthogonal complement. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {d : Rank344.D a η}
variable [IsAlgClosed K]

omit [Fintype I] [IsAlgClosed K] in
theorem drop_one (fn : f ≠ 0) (M : Maps K) :
    finrank K M.range ≤ finrank K (restrict f M).range + 1 := by
  have sub : coordinateHyperplane f ⊓ M.ker ≤ M.ker := inf_le_right
  have lo := Submodule.finrank_mono sub
  have eq := count_kernel M (coordinateHyperplane f)
  change _ + finrank K ↥(coordinateHyperplane f ⊓ M.ker : Submodule K _) = _ at eq
  change finrank K ↥(coordinateHyperplane f ⊓ M.ker : Submodule K _) ≤ finrank K M.ker at lo
  have hd : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  rw [hd] at eq
  have d := M.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  change finrank K M.range + finrank K M.ker = 4 at d
  rw [show restrict f M = M.domRestrict (coordinateHyperplane f) from rfl,
    LinearMap.range_domRestrict]
  omega

namespace Boundary
variable (A : Boundary a η S)
include A

theorem pencil_open (rect : RectBound K 3 33) (dn : d ≠ 0)
    (h : finrank K (rowSpace a η) = 2) :
    ∃ U : Set (V K), OpenLine K U ∧ U.Nonempty ∧
      ∀ f ∈ U, f ≠ 0 ∧ ∀ Q ∈ (forms a η d).range,
        Q ≠ 0 → 2 ≤ finrank K (restrict f Q).range := by
  have dim := (A.forms_dim dn).trans h
  obtain ⟨x,y,xn,yn,all⟩ := pencil_pick dim (fun _ => A.no_radical rect dn)
    (by rintro _ ⟨v,rfl⟩;exact forms_sym A.data.win.prep.hη _ _)
  have ne (t : V K) (tn : t ≠ 0) : {f : V K | f ∉ coordinateHyperplane t}.Nonempty := by
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ tn
    exact ⟨v,fun h => zero_ne_one ((show t ⬝ᵥ v = 0 from h).symm.trans
      ((dotProduct_comm _ _).trans hv))⟩
  refine ⟨_,(outside_open (coordinateHyperplane x)).inter (outside_open (coordinateHyperplane y)),
    meet_open _ _ (outside_open _) (outside_open _) (ne _ xn) (ne _ yn),?_⟩
  rintro f ⟨fx,fy⟩
  have fn : f ≠ 0 := fun e => fx (by rw [e];exact Submodule.zero_mem _)
  refine ⟨fn,?_⟩
  intro Q hQ nz
  have full := A.no_square rect dn h hQ nz
  by_contra! small
  have cost := drop_one fn Q
  have eq : (restrict f Q).range = Q.range := by
    rcases all _ hQ (by omega) with eq|eq
    · exact skip_kernel Q eq fx
    exact skip_kernel Q eq fy
  rw [eq] at small
  exact small.not_ge full

theorem in_plane (rect : RectBound K 3 33) (dn : d ≠ 0)
    (h : finrank K (rowSpace a η) = 2) (fn : f ≠ 0)
    (ok : ∀ Q ∈ (forms a η d).range, Q ≠ 0 → 2 ≤ finrank K (restrict f Q).range)
    (z : I → K) (hz : z ∈ atZ a η f) (v : V K) (hv : f ⬝ᵥ v = 0)
    (y : V K) : block a η z v *ᵥ y ∈ annih a η := by
  let Z := coordinateHyperplane f
  let D := (High39.Last.column a η z y).domRestrict Z
  let P := (forms a η d).comp D
  have comm (s t : Z) : P s t.val = P t s.val := by
    change Cubic.matrix a η d t.val *ᵥ (block a η z s.val *ᵥ y) =
      Cubic.matrix a η d s.val *ᵥ (block a η z t.val *ᵥ y)
    rw [mulVec_mulVec,Second.switch d hz _ _ t.property s.property,← mulVec_mulVec]
  have cap : P.range ≤ (forms a η d).range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨D u,rfl⟩
  have small : finrank K P.range ≤ 1 := by
    by_contra! big
    have eq := Submodule.eq_of_le_of_finrank_le cap (((A.forms_dim dn).trans h).le.trans big)
    have dim : finrank K P.range = 2 := by rw [eq,A.forms_dim dn,h]
    have cost := P.finrank_range_add_finrank_ker
    change finrank K P.range + finrank K P.ker = finrank K Z at cost
    have size : finrank K Z = 3 := Nat.add_right_cancel (hyper_dim _ fn)
    obtain ⟨x,hx,xn⟩ := P.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    obtain ⟨_,⟨u,rfl⟩,nz⟩ := (show ∃ Q ∈ P.range, Q x.val ≠ 0 by
      rw [eq]
      exact A.no_radical rect dn (fun e => xn (Subtype.ext e)))
    exact nz ((comm u x).trans (DFunLike.congr_fun (LinearMap.mem_ker.mp hx) u.val))
  let x : Z := ⟨v,hv⟩
  rw [← A.forms_ker dn]
  apply LinearMap.mem_ker.mpr
  change P x = 0
  by_contra nz
  let R : Maps K →ₗ[K] V K := LinearMap.applyₗ x.val
  have sub : (restrict f (P x)).range ≤ P.range.map R := by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,comm u x⟩
  have lo := ok _ (cap ⟨x,rfl⟩) nz
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (lo.trans ((Submodule.finrank_mono sub).trans
    ((Submodule.finrank_map_le _ _).trans small)))

end Boundary
end
end Length39.Three
#print axioms Length39.Three.Boundary.in_plane

/-! The full output matrices of the projected first conductor have
the same two-row restriction as the full product. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {W : Submodule K (V K)}

theorem two_switch (a : Square K I) (η : V K) (J : Chart K)
    (w : D3 a η J) (z : Z3 a η J) (u v : P3 K) :
    first a η J w u * second a η J z v = first a η J w v * second a η J z u := by
  rw [a.rotate.exact_formula,a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (second a η J z v) i *
    a.toCoefficients.gamma (first a η J w u) i) • a.U i =
    (a.toCoefficients.beta (second a η J z u) i *
    a.toCoefficients.gamma (first a η J w v) i) • a.U i
  rw [beta_second,beta_second,gamma_first,gamma_first]
  simp only [Pi.mul_apply]
  congr 1
  ring

theorem plane_sym [IsAlgClosed K] (fr : Frame a η J R) (sz : finrank K (Z3 a η J) = 3)
    (dim : finrank K W = 2)
    (sub : ∀ (z : Z3 a η J) (u : P3 K) (x : V K),
      second a η J z u *ᵥ x ∈ coordinateOrthogonal W)
    (w : D3 a η J) (u : P3 K) (x : V K) :
    x ᵥ* first a η J w u ∈ W := by
  let T : P3 K →ₗ[K] V K := (Full.rowEval x).comp (first a η J w)
  let L := W ⊔ T.range
  let P := (W.mkQ.comp T).ker
  have size : finrank K P + finrank K L = 5 := by
    have e := count_kernel W.mkQ T.range
    rw [Submodule.ker_mkQ] at e
    have k := (W.mkQ.comp T).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp,show finrank K (P3 K) = 3 by simp [P3]] at k
    have t := Submodule.finrank_sup_add_finrank_inf_eq T.range W
    rw [sup_comm] at t
    unfold P L
    omega
  have kill (z : Z3 a η J) (v : P3 K) (hv : v ∈ P) (y : V K) :
      second a η J z v *ᵥ y ∈ coordinateOrthogonal L := by
    change L ≤ ((dotProductBilin K K).flip (second a η J z v *ᵥ y)).ker
    apply sup_le (show W ≤ _ from sub _ _ _)
    rintro _ ⟨t,rfl⟩
    change (x ᵥ* first a η J w t) ⬝ᵥ (second a η J z v *ᵥ y) = 0
    have hm : T v ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hv
    rw [dotProduct_mulVec,vecMul_vecMul,two_switch,← vecMul_vecMul,← dotProduct_mulVec]
    exact sub z t y _ hm
  have bot : finrank K (coordinateOrthogonal L) ≠ 0 := by
    intro d
    have eq := Submodule.finrank_eq_zero.mp d
    have cap := L.finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at cap
    obtain ⟨v,hv,vn⟩ := P.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    obtain ⟨z,hz,zn⟩ := (Z3 a η J).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    have zero : second a η J ⟨z,hz⟩ v = 0 := by
      apply Full.matrix_ext
      intro y
      rw [zero_mulVec]
      exact eq.le (kill _ _ hv _)
    have van : family a η J ⟨z,hz⟩ v = 0 := by
      apply LinearMap.ext
      intro r
      apply Subtype.ext
      change r ᵥ* second a η J ⟨z,hz⟩ v = 0
      rw [zero,vecMul_zero]
    exact vn ((family_nz _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz _ _ van).resolve_left
      (fun e => zn (congrArg Subtype.val e)))
  have val : finrank K (coordinateOrthogonal L) = 4 - finrank K L := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
  have cap : finrank K L ≤ 2 := by
    by_contra! h
    have lim := one_image fr sz P (show finrank K (coordinateOrthogonal L) = 1 by omega)
      (fun z y v hv => kill z v hv y)
    omega
  have equal : W = L := Submodule.eq_of_le_of_finrank_le le_sup_left (cap.trans dim.ge)
  exact equal.ge (Submodule.mem_sup_right (show T u ∈ T.range from ⟨u,rfl⟩))

theorem plane_columns [IsAlgClosed K] (A : Boundary a η S)
    (rect : RectBound K 3 33) (h : finrank K (rowSpace a η) = 2) :
    ∃ U : Set (V K), OpenLine K U ∧ U.Nonempty ∧
      ∀ f ∈ U, ∀ c J R, Good (a.rescale c) η J R f 3 →
      ∀ w : D3 (a.rescale c) η J, ∀ u : P3 K, first (a.rescale c) η J w u ∈ rowBlock (rowSpace a η) := by
  obtain ⟨d,dn⟩ := A.element
  obtain ⟨U,op,live,ok⟩ := A.pencil_open rect dn h
  refine ⟨_,op,live,?_⟩
  intro f hf c J R G w u
  obtain ⟨fn,free⟩ := ok f hf
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  apply plane_sym G.rd.core G.dim h _ w u x
  intro z v y
  obtain ⟨b,hb⟩ := (coordinateScale c).surjective z.val
  have mem : b ∈ atZ a η f := by
    rw [← mem_rescaled a η c f b,hb,atZ_chart _ _ _ fn J R G.rd.core.hR G.rd.hf]
    exact z.property
  have eq : changeWords a η f c J R fn G.rd ⟨b,mem⟩ = z := Subtype.ext hb
  have off : f ⬝ᵥ (v ᵥ* J) = 0 := by
    rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero]
  rw [← eq,block_chart]
  exact A.in_plane rect dn h fn free _ mem _ off y

end
end Length39.Three
#print axioms Length39.Three.plane_columns
