module

public import WideSingular40
public import StarNozero40

@[expose] public section

/-! A pencil from dimension four to dimension three with trivial
common kernel and no common proper image has a surjective member. -/
namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem onto_pencil (W : Submodule K (X →ₗ[K] Y)) (x4 : finrank K X = 4)
    (y3 : finrank K Y = 3) (small : finrank K W ≤ 2)
    (common : ∀ x, (∀ F ∈ W, F x = 0) → x = 0)
    (fills : ∀ L : Submodule K Y, (∀ F ∈ W, F.range ≤ L) → L = ⊤) :
    ∃ F ∈ W, F.range = ⊤ := by
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (R:=K)
    (by rw [x4];decide)
  obtain ⟨x,xn⟩ := exists_ne (0 : X)
  obtain ⟨F,hf,fx⟩ : ∃ F ∈ W, F x ≠ 0 := by
    by_contra! no
    exact xn (common _ no)
  have fn : F ≠ 0 := fun e => fx (e ▸ LinearMap.zero_apply x)
  have large : ¬W ≤ Submodule.span K {F} := by
    intro sub
    obtain ⟨u,hu,un⟩ := F.ker.ne_bot_iff.mp
      (LinearMap.ker_ne_bot_of_finrank_lt (by omega))
    apply un (common _ ?_)
    intro R hR
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (sub hR)
    rw [LinearMap.smul_apply,LinearMap.mem_ker.mp hu,smul_zero]
  obtain ⟨G,hg,out⟩ := Set.not_subset.mp large
  have eq : Submodule.span K {F} ⊔ Submodule.span K {G} = W :=
    Submodule.eq_of_le_of_finrank_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hf)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hg))
      (by rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton fn];exact small)
  have both {L : Submodule K Y} (u) (e : F u ∈ L) (g : G u ∈ L) (R) (hR : R ∈ W) :
      R u ∈ L := by
    obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp (eq.ge hR)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hA
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hB
    exact L.add_mem (L.smul_mem _ e) (L.smul_mem _ g)
  have zero : F.ker ⊓ G.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    exact common u (both (L:=⊥) u hu.1 hu.2)
  by_contra! no
  have cap (A : X →ₗ[K] Y) (ha : A ∈ W) : 2 ≤ finrank K A.ker := by
    have hi := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (no A ha))
    rw [finrank_top,y3] at hi
    have := A.finrank_range_add_finrank_ker
    omega
  have top : F.ker ⊔ G.ker = ⊤ := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq F.ker G.ker
    rw [zero,finrank_bot] at e
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (by have := cap _ hf;have := cap _ hg;omega)
  apply no (F+G) (W.add_mem hf hg)
  apply fills
  intro R hR
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp (top.ge (show u ∈ ⊤ from trivial))
  apply both u _ _ R hR
  · exact ⟨w,by rw [← e,map_add,LinearMap.add_apply,LinearMap.mem_ker.mp hv,
      LinearMap.mem_ker.mp hw,add_zero,zero_add]⟩
  exact ⟨v,by rw [← e,map_add,LinearMap.add_apply,LinearMap.mem_ker.mp hv,
    LinearMap.mem_ker.mp hw,add_zero,zero_add]⟩

end


variable {I : Type*} [Fintype I] {a : Square K I} {η s : V K} {S : Set (V K)}

theorem columns_bound (a : Square K I) (η : V K) :
    finrank K (fullMaps a η) ≤ finrank K (planeValues a η) := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let Y := V K × V K
  let R : Maps K →ₗ[K] (Y → K) := LinearMap.pi fun p =>
    (dotProductBilin K K p.2).comp (LinearMap.applyₗ p.1)
  have inj : Function.Injective R := by
    intro P Q h
    apply LinearMap.ext
    intro z
    funext j
    have e : Pi.single j 1 ⬝ᵥ P z = Pi.single j 1 ⬝ᵥ Q z :=
      congrFun h (z, Pi.single j 1)
    simpa using e
  let T : Dual K (planeValues a η) →ₗ[K] (Y → K) := LinearMap.pi fun p =>
    LinearMap.applyₗ (normalizedRead a η p.1 p.2)
  have sub : (fullMaps a η).map R ≤ T.range := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,x,rfl⟩
    let L : Dual K (planeValues a η) :=
      (dotProductBilin K K x).comp ((LinearMap.applyₗ (⟨z,hz⟩ : fullZ a η)).domRestrict (planeValues a η))
    refine ⟨L,?_⟩
    funext p
    change x ⬝ᵥ (p.2 ᵥ* block a η z p.1) = p.2 ⬝ᵥ (block a η z p.1 *ᵥ x)
    rw [dotProduct_mulVec,dotProduct_comm]
  have h := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le T)
  rw [Subspace.dual_finrank_eq,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (fun u v h => Subtype.ext (inj h))] at h
  exact h

abbrev line (s : V K) := Submodule.span K {s}
abbrev cut (s : V K) : Maps K →ₗ[K] (V K →ₗ[K] (V K ⧸ line s)) :=
  (line s).mkQ.compRight K

theorem cut_two (B : WideFour.Box a η S) (sn : s ≠ 0)
    (H : Submodule K (V K)) (dh : finrank K H = 2)
    (sub : ∀ x ∈ H, tensor x s ∈ fullMaps a η) :
    finrank K ((fullMaps a η).map (cut s)) ≤ 2 := by
  let _ : AddCommGroup (Maps K) := LinearMap.addCommGroup
  let _ : AddCommGroup (V K →ₗ[K] (V K ⧸ line s)) := LinearMap.addCommGroup
  let T : V K →ₗ[K] Maps K := tensor.flip s
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra xn
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ xn
    have e : (x ⬝ᵥ u) • s = 0 := DFunLike.congr_fun hx u
    rw [dotProduct_comm,hu,one_smul] at e
    exact sn e
  have inc : H.map T ≤ fullMaps a η ⊓ (cut s).ker := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨sub _ hx,LinearMap.mem_ker.mpr (LinearMap.ext fun u => ?_)⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton.mpr ⟨x ⬝ᵥ u,rfl⟩)
  have high := Submodule.finrank_mono inc
  rw [← (Submodule.equivMapOfInjective _ inj H).finrank_eq,dh] at high
  have cap := (columns_bound a η).trans_eq B.dim
  have k := count_kernel (X:=Maps K) (Z:=V K →ₗ[K] (V K ⧸ line s)) (cut s) (fullMaps a η)
  exact (show ∀ i j k : ℕ, 2 ≤ j → k ≤ 4 → i+j=k → i≤2 by omega) _ _ _ high cap k


theorem blind {u b : V K} (off : ∀ F ∈ fullMaps a η, F u ⬝ᵥ b = 0) :
    response a η u b = 0 := by
  apply LinearMap.ext
  intro z
  funext i
  have e : realize a η z u *ᵥ Pi.single i 1 ⬝ᵥ b = 0 :=
    off _ (full_in z.property (Pi.single i 1))
  rw [dotProduct_comm,dotProduct_mulVec,dotProduct_single,mul_one] at e
  exact e

theorem common_zero (B : WideFour.Box a η S) (sn : s ≠ 0)
    (x : V K) (all : ∀ F ∈ (fullMaps a η).map (cut s), F x = 0) : x = 0 := by
  by_contra xn
  have sub : coordinateHyperplane s ≤ (response a η x).ker := by
    intro b hb
    apply LinearMap.mem_ker.mpr
    apply blind
    intro F hF
    have mem : F x ∈ line s :=
      (Submodule.Quotient.mk_eq_zero _).mp (all (cut s F) ⟨F,hF,rfl⟩)
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp mem
    rw [← e,smul_dotProduct,show s ⬝ᵥ b = 0 from hb,smul_zero]
  have high := Submodule.finrank_mono sub
  rw [show finrank K (coordinateHyperplane s) = 3 from Nat.add_right_cancel (hyper_dim _ sn)] at high
  have lo := response_two B.data.win.prep B.full.ge x xn
  have k := (response a η x).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at k
  exact (show ∀ m n : ℕ, 2 ≤ m → 3 ≤ n → m+n=4 → False by omega) _ _ lo high k

theorem fills
    (none : ∀ b : V K, b ≠ 0 → (∀ u, response a η u b = 0) → False)
    (L : Submodule K (V K ⧸ line s))
    (inc : ∀ F ∈ (fullMaps a η).map (cut s), F.range ≤ L) : L = ⊤ := by
  let D := L.comap (line s).mkQ
  have full : D = ⊤ := by
    by_contra bad
    have high := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
    rw [finrank_top,show finrank K (V K) = 4 by simp [V]] at high
    obtain ⟨b,hb,bn⟩ := (coordinateOrthogonal D).ne_bot_iff.mp
      (Submodule.one_le_finrank_iff.mp (by rw [finrank_coordinateOrthogonal,Fintype.card_fin];exact (show ∀ m : ℕ,m<4 → 1 ≤ 4-m by omega) _ high))
    apply none b bn
    intro u
    apply blind
    intro F hF
    exact hb _ (inc (cut s F) ⟨_,hF,rfl⟩ ⟨u,rfl⟩)
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := (line s).mkQ_surjective y
  exact full.ge (show x ∈ ⊤ from trivial)

theorem commute (d : Rank344.D a η) (u v : V K) {F : Maps K} (hF : F ∈ fullMaps a η) :
    Cubic.matrix a η d u *ᵥ F v = Cubic.matrix a η d v *ᵥ F u := by
  unfold fullMaps High39.Last.physical at hF
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨z,hz,y,rfl⟩ := h
    change Cubic.matrix a η d u *ᵥ (block a η z v *ᵥ y) =
      Cubic.matrix a η d v *ᵥ (block a η z u *ᵥ y)
    rw [mulVec_mulVec,Second.switch d (to_atZ a η 0 hz) _ _ (zero_dotProduct _)
      (zero_dotProduct _),← mulVec_mulVec]
  | zero => simp
  | add _ _ _ _ hp hq => simp only [LinearMap.add_apply,mulVec_add,hp,hq]
  | smul c _ _ hp => simp only [LinearMap.smul_apply,mulVec_smul,hp]

theorem no_full_word [IsAlgClosed K] [CharZero K]
    (B : WideFour.Box a η S) (s : V K) (sn : s ≠ 0) (H : Submodule K (V K))
    (dh : finrank K H = 2) (sub : ∀ x ∈ H, tensor x s ∈ fullMaps a η)
    (none : ∀ b : V K, b ≠ 0 → (∀ u, response a η u b = 0) → False)
    (d : Rank344.D a η) (kill : ∀ u, Cubic.matrix a η d u *ᵥ s = 0) : d = 0 := by
  let _ : AddCommGroup (V K →ₗ[K] (V K ⧸ line s)) := LinearMap.addCommGroup
  have x4 : finrank K (V K) = 4 := by simp [V]
  have y3 : finrank K (V K ⧸ line s) = 3 := by
    rw [Submodule.finrank_quotient,line,finrank_span_singleton sn,x4]
  obtain ⟨_,⟨F,hF,rfl⟩,onto⟩ := onto_pencil _ x4 y3 (cut_two B sn H dh sub)
    (common_zero B sn) (fills none)
  obtain ⟨u,hu,un⟩ := (cut s F).ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by omega))
  have from_line (v y : V K) (hy : y ∈ line s) : Cubic.matrix a η d v *ᵥ y = 0 := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [mulVec_smul,kill,smul_zero]
  have mem : F u ∈ line s := (Submodule.Quotient.mk_eq_zero _).mp hu
  have all (y) : Cubic.matrix a η d u *ᵥ y = 0 := by
    obtain ⟨v,hv⟩ := onto.ge (show (line s).mkQ y ∈ ⊤ from trivial)
    have inL : F v - y ∈ line s := (Submodule.Quotient.mk_eq_zero _).mp
      ((map_sub (line s).mkQ _ _).trans (sub_eq_zero.mpr hv))
    have e := from_line u _ inL
    rw [mulVec_sub,commute d _ _ hF,from_line v _ mem,zero_sub,neg_eq_zero] at e
    exact e
  have zero : Cubic.matrix a η d u = 0 := by
    ext i j
    simpa using congrFun (all (Pi.single j 1)) i
  by_contra dn
  exact un (Three.full_injection B.rect B.data.win.prep B.data.size d dn
    (zero.trans (map_zero _).symm))

end
end Length39.QuotientPencil
#print axioms Length39.QuotientPencil.no_full_word
