module

public import HankelDone40

@[expose] public section

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

variable {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
variable {W R : Submodule K (F →ₗ[K] Chart K)} {A : Submodule K (F →ₗ[K] V K)}

abbrev block (F : Type*) [AddCommGroup F] [Module K F] (B : Submodule K (Chart K)) :=
  ⨅ x : F, B.comap (LinearMap.applyₗ x)

abbrev row (F : Type*) [AddCommGroup F] [Module K F] (u : P3 K) :
    (F →ₗ[K] Chart K) →ₗ[K] (F →ₗ[K] V K) := (Rank38.rowEval u).compRight K

omit [FiniteDimensional K F] in
theorem block_mem {Q : F →ₗ[K] Chart K} : Q ∈ block F B ↔ ∀ x, Q x ∈ B :=
  Submodule.mem_iInf _

theorem large_kernel (df : finrank K F = 3) {u : P3 K} (g : good B u) :
    6 ≤ finrank K (block F B ⊓ (row F u).ker : Submodule K (F →ₗ[K] Chart K)) := by
  let Z := ((Rank38.rowEval u).domRestrict B).ker
  let _ : AddCommGroup B := Submodule.addCommGroup (R:=K) (M:=Chart K) B
  let _ : AddCommGroup Z := Submodule.addCommGroup (R:=K) (M:=↥B) Z
  let T : Z →ₗ[K] Chart K := B.subtype.comp Z.subtype
  let L : (F →ₗ[K] Z) →ₗ[K] F →ₗ[K] Chart K := T.compRight K
  have inj : Function.Injective L := by
    intro q r h
    exact LinearMap.ext (fun x => Subtype.ext (Subtype.ext (DFunLike.congr_fun h x)))
  have sub : L.range ≤ block F B ⊓ (row F u).ker := by
    rintro _ ⟨q,rfl⟩
    exact ⟨block_mem.mpr (fun x => (q x).val.property),LinearMap.ext (fun x => (q x).property)⟩
  have h := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,finrank_linearMap K K F ↥Z,df] at h
  exact (Nat.mul_le_mul_left 3 g.2).trans h

theorem small_at [IsAlgClosed K] (blk : Blocks d e)
    (reg : ∀ C ∈ B, Blocks.regular (d:=d) (e:=e) C)
    (small : finrank K A ≤ 3) (inc : R ≤ block F B)
    (ev : ∀ Q ∈ R, ∀ u, (Rank38.rowEval u).comp Q ∈ A) :
    finrank K R ≤ finrank K A := by
  induction bound : finrank K A using Nat.strong_induction_on generalizing R A with
  | h n ih =>
    by_cases z : A = ⊥
    · have blank : R = ⊥ := by
        apply eq_bot_iff.mpr
        intro Q hQ
        change Q = 0
        apply LinearMap.ext
        intro x
        change Q x = 0
        ext i j
        have eq : (Rank38.rowEval (Pi.single i 1)).comp Q = 0 := by
          simpa [z] using ev Q hQ (Pi.single i 1)
        have val : (Pi.single i 1 : P3 K) ᵥ* Q x = 0 := DFunLike.congr_fun eq x
        simpa using congrFun val j
      rw [blank,finrank_bot]
      omega
    obtain ⟨q,hq,qn⟩ := A.ne_bot_iff.mp z
    obtain ⟨x,xn⟩ : ∃ x, q x ≠ 0 := by_contra (fun h =>
      qn (LinearMap.ext (fun x => by_contra (fun g => h ⟨x,g⟩))))
    let P : (F →ₗ[K] V K) →ₗ[K] V K := LinearMap.applyₗ x
    let T : (F →ₗ[K] Chart K) →ₗ[K] Chart K := LinearMap.applyₗ x
    have a := count_kernel P A
    have b := count_kernel T R
    have pos := Submodule.one_le_finrank_iff.mpr
      (show A.map P ≠ ⊥ from (A.map P).ne_bot_iff.mpr ⟨_,⟨q,hq,rfl⟩,xn⟩)
    have h := ih (finrank K (A ⊓ P.ker : Submodule K (F →ₗ[K] V K))) (by omega)
      (R:=R ⊓ T.ker) (A:=A ⊓ P.ker) (by omega) (inf_le_left.trans inc)
      (fun Q hz u => ⟨ev _ hz.1 u,show Rank38.rowEval u (Q x) = 0 from
        (congrArg (Rank38.rowEval u) (show Q x = 0 from hz.2)).trans (map_zero _)⟩) rfl
    have sub : R.map T ≤ B ⊓ matricesInto (S:=Fin 3) (A.map P) := by
      rintro _ ⟨Q,hQ,rfl⟩
      refine ⟨block_mem.mp (inc hQ) x,(mem_matricesInto _ _).mpr ?_⟩
      rintro _ ⟨u,rfl⟩
      exact ⟨_,ev _ hQ u,rfl⟩
    have c := (Submodule.finrank_mono sub).trans (strip blk reg (A.map P) (by omega))
    omega

end
end Length39.Hankel

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

variable {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
variable {W R : Submodule K (F →ₗ[K] Chart K)} {A : Submodule K (F →ₗ[K] V K)}

structure Packet (B : Submodule K (Chart K)) (W R : Submodule K (F →ₗ[K] Chart K))
    (A : Submodule K (F →ₗ[K] V K)) : Prop where
  df : finrank K F = 3
  onto : ∀ u : P3 K, u ≠ 0 → W.map (row F u) = ⊤
  sub : block F B ≤ W
  inc : R ≤ W
  ev : ∀ u, R.map (row F u) ≤ A
  size : finrank K (R ⊓ block F B : Submodule K (F →ₗ[K] Chart K)) ≤ finrank K A

namespace Packet
variable (P : Packet B W R A) {u : P3 K}
include P

theorem at_row (g : good B u) :
    18 ≤ finrank K W ∧ finrank K R + 18 ≤ 2 * finrank K A + finrank K W ∧
    (finrank K W = 18 → finrank K R = 2 * finrank K A →
      finrank K (R ⊓ block F B : Submodule K (F →ₗ[K] Chart K)) = finrank K A) := by
  let N := (row F u).ker
  let U := R ⊓ block F B
  let H := block F B ⊓ N
  have low : 6 ≤ finrank K H := large_kernel P.df g
  have dim := count_kernel (row F u) W
  rw [P.onto u g.1,finrank_top,finrank_linearMap K K F (V K),P.df,
    show finrank K (V K) = 4 by simp [V]] at dim
  have hi := Submodule.finrank_mono (P.ev u)
  have dr := count_kernel (row F u) R
  have h := Submodule.finrank_sup_add_finrank_inf_eq (R ⊓ N) H
  have top := Submodule.finrank_mono (show (R ⊓ N) ⊔ H ≤ W ⊓ N from
    sup_le (inf_le_inf_right _ P.inc) (inf_le_inf_right _ P.sub))
  have inter := Submodule.finrank_mono
    (show (R ⊓ N) ⊓ H ≤ U from inf_le_inf inf_le_left inf_le_left)
  have ub := Submodule.finrank_mono (show H ≤ W ⊓ N from inf_le_inf_right _ P.sub)
  have t : finrank K U ≤ finrank K A := P.size
  unfold N at top h ub inter
  unfold U at inter t
  omega

theorem exact_row (g : good B u) (dw : finrank K W = 18) (dr : finrank K R = 2 * finrank K A) :
    W ⊓ (row F u).ker ≤ block F B ∧ R ⊓ block F B ≤ (row F u).ker ∧ R.map (row F u) = A := by
  let N := (row F u).ker
  have dim := count_kernel (row F u) W
  rw [P.onto u g.1,finrank_top,finrank_linearMap K K F (V K),P.df,
    show finrank K (V K) = 4 by simp [V]] at dim
  have exactker := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right N P.sub)
    ((show finrank K (W ⊓ N : Submodule K (F →ₗ[K] Chart K)) ≤ 6 from by unfold N;omega).trans (large_kernel P.df g))
  have sub : W ⊓ N ≤ block F B := exactker.ge.trans inf_le_left
  have incl : R ⊓ N ≤ R ⊓ block F B :=
    le_inf inf_le_left ((inf_le_inf_right _ P.inc).trans sub)
  have count := count_kernel (row F u) R
  have lo := Submodule.finrank_mono incl
  have hi := Submodule.finrank_mono (P.ev u)
  have lim := P.size
  unfold N at lo
  refine ⟨sub,?_,Submodule.eq_of_le_of_finrank_le (P.ev u) (by omega)⟩
  have eq := Submodule.eq_of_le_of_finrank_le incl (by unfold N;omega)
  exact eq.ge.trans inf_le_right

end Packet

end
end Length39.Hankel

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

variable {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
variable {W R : Submodule K (F →ₗ[K] Chart K)} {A : Submodule K (F →ₗ[K] V K)}

namespace Packet
variable (P : Packet B W R A) {u : P3 K}
include P

theorem no_hit (g : good B u) (dw : finrank K W = 18) (dr : finrank K R = 2 * finrank K A)
    (Q : F →ₗ[K] V K) (mem : Q ∈ A)
    (hit : ∀ x, Q x ∈ ((Rank38.rowEval u).domRestrict B).range) : Q = 0 := by
  obtain ⟨ker,all,onto⟩ := P.exact_row g dw dr
  let T := (Rank38.rowEval u).domRestrict B
  obtain ⟨Z,hZ⟩ := T.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict T)
  let Y := B.subtype.comp (Z.comp (Q.codRestrict T.range hit))
  have y : Y ∈ block F B := block_mem.mpr (fun x => (Z ⟨Q x,hit x⟩).property)
  have v : row F u Y = Q := by
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (DFunLike.congr_fun hZ ⟨Q x,hit x⟩)
  obtain ⟨L,hL,e⟩ := onto.ge mem
  have cut := ker (show L - Y ∈ W ⊓ (row F u).ker from
    ⟨W.sub_mem (P.inc hL) (P.sub y),LinearMap.mem_ker.mpr (by rw [map_sub,e,v,sub_self])⟩)
  exact e.symm.trans (LinearMap.mem_ker.mp (all ⟨hL,((block F B).sub_mem_iff_left y).mp cut⟩))

theorem strict [IsAlgClosed K] (blk : Blocks d e)
    (reg : ∀ C ∈ B, Blocks.regular (d:=d) (e:=e) C)
    (big : 3 ≤ finrank K (prol B)) (dw : finrank K W = 18) (pos : 1 ≤ finrank K A)
    (dr : finrank K R = 2 * finrank K A) : False := by
  let U := R ⊓ block F B
  let L := ⨆ x : F, U.map (LinearMap.applyₗ x : (F →ₗ[K] Chart K) →ₗ[K] Chart K)
  have sub : L ≤ B := by
    apply iSup_le
    rintro x _ ⟨Q,hQ,rfl⟩
    exact block_mem.mp hQ.2 x
  have inc (Q) (hQ : Q ∈ U) (x) : Q x ∈ L := Submodule.mem_iSup_of_mem x ⟨Q,hQ,rfl⟩
  have nz : L ≠ ⊥ := by
    intro zero
    obtain ⟨u,g⟩ := exists_good blk reg big
    have eq : finrank K U = finrank K A := (P.at_row g).2.2 dw dr
    obtain ⟨Q,hQ,n⟩ := U.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (pos.trans_eq eq.symm))
    exact n (LinearMap.ext (fun x => zero.le (inc _ hQ x)))
  have kill (v : P3 K) (g : good B v) : ∀ C ∈ L, v ᵥ* C = 0 := by
    change L ≤ (Rank38.rowEval v).ker
    apply iSup_le
    rintro x _ ⟨Q,hQ,rfl⟩
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp ((P.exact_row g dw dr).2.1 hQ)) x
  obtain ⟨u,g,v,⟨C,hC,ne⟩,all⟩ := overlap blk reg big L sub nz kill
  apply ne
  have zero : L ≤ (Rank38.rowEval v).ker := by
    apply iSup_le
    rintro x _ ⟨Q,hQ,rfl⟩
    refine DFunLike.congr_fun (P.no_hit g dw dr (row F v Q) (P.ev v ⟨Q,hQ.1,rfl⟩) ?_) x
    intro y
    obtain ⟨Z,hZ,e⟩ := all _ (inc _ hQ y)
    exact ⟨⟨Z,hZ⟩,e.symm⟩
  exact zero hC

end Packet

end
end Length39.Hankel

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

variable {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
variable {W R : Submodule K (F →ₗ[K] Chart K)} {A : Submodule K (F →ₗ[K] V K)}

theorem budget [IsAlgClosed K] (blk : Blocks d e)
    (reg : ∀ C ∈ B, Blocks.regular (d:=d) (e:=e) C) (big : 3 ≤ finrank K (prol B))
    (W R : Submodule K (F →ₗ[K] Chart K)) (A : Submodule K (F →ₗ[K] V K))
    (df : finrank K F = 3) (small : finrank K A ≤ 3)
    (onto : ∀ u : P3 K, u ≠ 0 → ∀ Z : F →ₗ[K] V K, ∃ Q ∈ W, (Rank38.rowEval u).comp Q = Z)
    (sub : ∀ Q : F →ₗ[K] Chart K, (∀ x, Q x ∈ B) → Q ∈ W)
    (inc : R ≤ W) (ev : ∀ Q ∈ R, ∀ u, (Rank38.rowEval u).comp Q ∈ A) :
    18 ≤ finrank K W ∧ finrank K R + 18 ≤ 2 * finrank K A + finrank K W ∧
      (finrank K W = 18 → 1 ≤ finrank K A → finrank K A ≤ 2 → finrank K R < 2 * finrank K A) := by
  have P : Packet B W R A := by
    refine ⟨df,fun u un => top_unique (fun Z _ => onto u un Z),
      fun Q h => sub Q (block_mem.mp h),inc,?_,?_⟩
    · rintro u _ ⟨Q,h,rfl⟩
      exact ev _ h _
    exact small_at blk reg small inf_le_right (fun Q h => ev _ h.1)
  obtain ⟨_,g⟩ := exists_good blk reg big
  obtain ⟨a,b,_⟩ := P.at_row g
  refine ⟨a,b,?_⟩
  intro d pos _
  by_contra! bad
  exact P.strict blk reg big d pos (by omega)

end
end Length39.Hankel
#print axioms Length39.Hankel.budget
