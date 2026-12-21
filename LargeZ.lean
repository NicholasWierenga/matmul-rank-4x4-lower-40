module

public import NoModule
public import Ternary

@[expose] public section

/-! The projected symmetric families place strong restrictions on a
second conductor of dimension seven or more. -/
namespace Rank38
open MMRank Matrix Module Projection44 Rank344
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem no_common37 [IsAlgClosed K] (hn : a.toCoefficients.NonzeroTerms) (R : Test K) (fr : Frame a η J R)
    (hlen : Fintype.card I ≤ 37) (hz : 7 ≤ finrank K (Z3 a η J))
    (hd : 4 ≤ finrank K (D3 a η J)) (L : Submodule K (V K)) (hL : finrank K L = 1) :
    ¬∀ u, L ≤ blocked (family a η J) u := by
  intro common
  have hu : finrank K (P3 K) = 3 := by simp [P3]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η fr.hη
    omega
  have hi := rows_inj J R fr.hR
  have cap := capacity _ (family_nz a η J fr.hη hi fr.h1 fr.hnz) hs hf hz
  have line : ∀ u, u ≠ 0 → L = blocked (family a η J) u :=
    fun u h => Submodule.eq_of_le_of_finrank_le (common u) ((cap u h).trans_eq hL.symm)
  have proj (d : D3 a η J) (u v : P3 K) : (v ᵥ* J) ᵥ* first a η J d u ∈ L := by
    have h := common_sym_zero hu hs (family a η J) L hL line (pencil a η J d)
      (fun w => joint a η J fr.hη (pencil_into a η J _ ⟨d,rfl⟩ w))
      (pencil_sym a η J fr.hη _ ⟨d,rfl⟩) u v
    change rowLinearEquiv (J * first a η J d u) v ∈ L at h
    rwa [rowLinearEquiv_apply,Matrix.vecMulLinear_apply,← vecMul_vecMul] at h
  obtain ⟨x,hx⟩ := extra_row J hi
  let f := (moduloLine (P3 K) L).comp (rowLift a η J x)
  have sub : f.range ≤ (jointSymmetrizer (family a η J)).map (moduloLine (P3 K) L) := by
    rintro _ ⟨d,rfl⟩
    exact ⟨_,rowLift_mem a η J x d,rfl⟩
  have dim := (Submodule.finrank_mono sub).trans (common_quotient hu hs _ L hL line).1
  let N := f.ker.map (D3 a η J).subtype
  have nd : 3 ≤ finrank K N := by
    unfold N
    rw [Submodule.finrank_map_subtype_eq]
    have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D3 a η J))
      (V₂ := P3 K →ₗ[K] ((V K) ⧸ L)) f
    omega
  have prod : M3 a η J * N ≤ (matricesInto (S := Fin 4) L).map a.toCoefficients.gamma := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,rfl⟩ _ ⟨d,hker,rfl⟩
    refine ⟨_,(mem_matricesInto L _).mpr ?_,gamma_first a η J d u⟩
    rintro _ ⟨v,rfl⟩
    have hm : v ∈ J.vecMulLinear.range ⊔ Submodule.span K {x} := by rw [hx]; trivial
    obtain ⟨_,⟨w,rfl⟩,_,hg,rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hg
    have hv : x ᵥ* first a η J d u ∈ L :=
      (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp hker) u)
    rw [map_add,map_smul]
    exact L.add_mem (proj d u w) (L.smul_mem c hv)
  have upper := (Submodule.finrank_mono prod).trans (Submodule.finrank_map_le _ _)
  rw [finrank_matricesInto,hL,Fintype.card_fin] at upper
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη hi)]
    exact hu
  have hle : N ≤ D3 a η J := by rintro _ ⟨d,_,rfl⟩; exact d.property
  have lower := coordinate_product_growth_of_noZeroDivisors (M3 a η J) N
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun m hm d hd => projected_nozero37 a η J hn fr.hη fr.hgen hi fr.hg fr.h1 hlen m hm d (hle hd))
  omega


section Pencil
variable [IsAlgClosed K]

theorem has_singular (Y : P3 K →ₗ[K] P3 K →ₗ[K] V K)
    (hn : Y ≠ 0) (sym : ∀ u v, Y u v = Y v u) :
    ∃ x y : P3 K, Y x ≠ 0 ∧ y ≠ 0 ∧ Y x y = 0 := by
  obtain ⟨u,v,hu,hv,hzero⟩ := symmetric_zero Y sym
  by_cases h : Y u = 0
  · have hex : ∃ x, Y x ≠ 0 := by
      by_contra! hz
      exact hn (LinearMap.ext hz)
    obtain ⟨x,hx⟩ := hex
    exact ⟨x,u,hx,hu,by rw [sym x u,h]; rfl⟩
  · exact ⟨u,v,h,hv,hzero⟩

theorem at_nine (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 37) (hz : 9 ≤ finrank K (Z3 a η J)) :
    finrank K (Z3 a η J) = 10 := by
  have hi := rows_inj J R fr.hR
  obtain ⟨lo,cap⟩ := budget a η J fr.hη hi fr.h1 fr.hnz
  suffices he : D3 a η J = ⊥ by rw [he,finrank_bot] at lo; omega
  by_contra h
  obtain ⟨d,hd,hd0⟩ := (D3 a η J).ne_bot_iff.mp h
  let t : D3 a η J := ⟨d,hd⟩
  have hp : pencil a η J t ≠ 0 := fun e => hd0 (congrArg Subtype.val
    ((pencil_injective a η J fr.hη R fr.hR fr.hs fr.h1 fr.hnz hr.le)
      (e.trans (map_zero _).symm)))
  obtain ⟨x,y,hx,hy,hz'⟩ := has_singular _ hp (pencil_sym a η J fr.hη _ ⟨t,rfl⟩)
  have hu : finrank K (P3 K) = 3 := by simp [P3]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have h' := hyper_dim η fr.hη
    omega
  have nz := family_nz a η J fr.hη hi fr.h1 fr.hnz
  exact (hx (Rank344.no_singular _ nz hu hs hf hz
    (joint a η J fr.hη (pencil_into a η J _ ⟨t,rfl⟩ x)) hy hz')).elim

theorem large_fixed (R : Test K) (fr : Frame a η J R) (hr : Fintype.card I = 37)
    (hz : 7 ≤ finrank K (Z3 a η J)) (hd : 2 ≤ finrank K (D3 a η J)) :
    ∃ L : Submodule K (V K), finrank K L = 1 ∧ ∀ u, L ≤ blocked (family a η J) u := by
  classical
  by_contra! hfree
  have free : ∀ L : Submodule K (V K), finrank K L = 1 →
      ¬∀ u, L ≤ blocked (family a η J) u := by
    intro L hL h
    obtain ⟨u,hu⟩ := hfree L hL
    exact hu (h u)
  have hi := rows_inj J R fr.hR
  have hu : finrank K (P3 K) = 3 := by simp [P3]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have h' := hyper_dim η fr.hη
    omega
  have nz := family_nz a η J fr.hη hi fr.h1 fr.hnz
  have cap := capacity _ nz hs hf hz
  have hj : H a η J ≤ jointSymmetrizer (family a η J) := joint a η J fr.hη
  have inj := pencil_injective a η J fr.hη R fr.hR fr.hs fr.h1 fr.hnz hr.le
  let : Nontrivial (D3 a η J) := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K (D3 a η J))
  obtain ⟨t,ht⟩ := exists_ne (0 : D3 a η J)
  have hp : pencil a η J t ≠ 0 := fun e => ht (inj (e.trans (map_zero _).symm))
  obtain ⟨x,y,hx,hy,hzero⟩ := has_singular _ hp (pencil_sym a η J fr.hη _ ⟨t,rfl⟩)
  let X := pencil a η J t x
  have hX : X ∈ H a η J := pencil_into a η J _ ⟨t,rfl⟩ x
  have hdim : finrank K X.range = 1 := (singular_line cap (hj hX) hx hy hzero).2
  have line := one_singular_line hu _ cap free _ hj X hX hdim
  let L := Submodule.span K {X}
  have each (d : D3 a η J) (u : P3 K) : pencil a η J d u ∈ L := by
    obtain ⟨p,q,hp',hq',he⟩ := symmetric_zero _ (pencil_sym a η J fr.hη _ ⟨d,rfl⟩)
    have hm := line _ (pencil_into a η J _ ⟨d,rfl⟩ p) q hq' he
    exact crosses_line hu _ X hx hdim line _ (pencil_into a η J _ ⟨d,rfl⟩)
      (pencil_sym a η J fr.hη _ ⟨d,rfl⟩) p hp' hm u
  have ex : ∃ u, X u ≠ 0 := by
    by_contra! hh
    exact hx (LinearMap.ext hh)
  obtain ⟨u,hxu⟩ := ex
  let ev : D3 a η J →ₗ[K] P3 K →ₗ[K] V K := (LinearMap.applyₗ u).comp (pencil a η J)
  have hi' : Function.Injective ev := by
    intro d e he
    apply inj
    apply LinearMap.ext
    intro v
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (each d v)
    obtain ⟨r,hr'⟩ := Submodule.mem_span_singleton.mp (each e v)
    have h : c = r := by
      apply smul_left_injective K hxu
      change (c • X) u = (r • X) u
      rw [hc,hr',pencil_sym a η J fr.hη _ ⟨d,rfl⟩ v u,pencil_sym a η J fr.hη _ ⟨e,rfl⟩ v u]
      exact DFunLike.congr_fun he v
    rw [← hc,← hr',h]
  have sub : ev.range ≤ L := by rintro _ ⟨d,rfl⟩; exact each d u
  have small := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hi',show finrank K L = 1 from finrank_span_singleton hx] at small
  omega

theorem top_cases (hn : a.toCoefficients.NonzeroTerms) (R : Test K)
    (fr : Frame a η J R) (hr : Fintype.card I = 37) :
    finrank K (Z3 a η J) ≤ 6 ∨
    (finrank K (Z3 a η J) = 7 ∧ finrank K (D3 a η J) = 3 ∧
      ∃ L : Submodule K (V K), finrank K L = 1 ∧ ∀ u, L ≤ blocked (family a η J) u) ∨
    finrank K (Z3 a η J) = 10 := by
  by_cases h : finrank K (Z3 a η J) ≤ 6
  · exact Or.inl h
  right
  by_cases h9 : 9 ≤ finrank K (Z3 a η J)
  · exact Or.inr (at_nine a η J R fr hr h9)
  left
  have hi := rows_inj J R fr.hR
  obtain ⟨lo,_⟩ := budget a η J fr.hη hi fr.h1 fr.hnz
  obtain ⟨L,hL,hb⟩ := large_fixed a η J R fr hr (by omega) (by omega)
  have h7 : finrank K (Z3 a η J) = 7 := by
    by_contra he
    exact no_fixed_line a η J fr.hη hi fr.h1 fr.hnz (by omega) L hL hb
  have h3 : finrank K (D3 a η J) = 3 := by
    by_contra he
    exact no_common37 a η J hn R fr hr.le (by omega) (by omega) L hL hb
  exact ⟨h7,h3,L,hL,hb⟩

end Pencil
end
end Rank38
