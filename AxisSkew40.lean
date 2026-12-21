module

public import SimpleAxis40

@[expose] public section

/-! Two independent symmetrizers vanishing at a rank-two point force a
    nonzero operator with image in its evaluation plane. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart Length39.Three
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

variable {T : H →ₗ[K] Rect K} {r : P3 K} {b : V K}

theorem complete_point (rn : r ≠ 0) : ∃ p q : P3 K, ∀ x : P3 K,
    ∃ a d e : K, x = a • r + d • p + e • q := by
  have d : finrank K (P3 K) = 3 := by simp [P3]
  let M := Submodule.span K {r}
  have m : finrank K M = 1 := finrank_span_singleton rn
  obtain ⟨p,_,hp⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr
    (show M ≠ ⊤ from by intro h;rw [h,finrank_top,d] at m;contradiction))
  let N := M ⊔ Submodule.span K {p}
  have n : finrank K N = 2 := by
    unfold N
    rw [Submodule.finrank_sup_span_singleton hp,m]
  obtain ⟨q,_,hq⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr
    (show N ≠ ⊤ from by intro h;rw [h,finrank_top,d] at n;contradiction))
  have top : N ⊔ Submodule.span K {q} = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [Submodule.finrank_sup_span_singleton hq,n,d])
  refine ⟨p,q,?_⟩
  intro x
  obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ N ⊔ Submodule.span K {q} from top.ge trivial)
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨e,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,c,e,rfl⟩

def skewRows (T : H →ₗ[K] Rect K) (Y : Submodule K (V K)) (p q : P3 K) :
    H →ₗ[K] Dual K (Y × Y) where
  toFun h := (((dotProductBilin K K (T h q)).domRestrict Y).comp (LinearMap.fst K Y Y)) -
    (((dotProductBilin K K (T h p)).domRestrict Y).comp (LinearMap.snd K Y Y))
  map_add' := by
    intro i j
    apply LinearMap.ext
    intro a
    change T (i+j) q ⬝ᵥ a.1.val - T (i+j) p ⬝ᵥ a.2.val =
      (T i q ⬝ᵥ a.1.val - T i p ⬝ᵥ a.2.val) + (T j q ⬝ᵥ a.1.val - T j p ⬝ᵥ a.2.val)
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,add_dotProduct,add_dotProduct]
    abel
  map_smul' := by
    intro c i
    apply LinearMap.ext
    intro a
    change T (c • i) q ⬝ᵥ a.1.val - T (c • i) p ⬝ᵥ a.2.val =
      c • (T i q ⬝ᵥ a.1.val - T i p ⬝ᵥ a.2.val)
    rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_dotProduct,smul_dotProduct,smul_sub]

theorem Axis.plane (P : Axis T r b) (hd : finrank K H = 3)
    (size : 3 ≤ finrank K (symmSpace T)) :
    ∃ i : H, i ≠ 0 ∧ ∀ x, T i x ∈ (T.flip r).range := by
  obtain ⟨p,q,all⟩ := complete_point P.rn
  let L := (T.flip r).range
  let Y := coordinateOrthogonal L
  let W := symmSpace T ⊓ (eval r).ker
  have high : 2 ≤ finrank K W := by
    have e := count_kernel (eval r) (symmSpace T)
    have sub : (symmSpace T).map (eval r) ≤ Submodule.span K {b} := by
      rintro _ ⟨C,hC,rfl⟩
      exact P.one C hC
    have lo := (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton P.bn)
    unfold W
    omega
  have inside (u : P3 K) (C : W) : C.val u ∈ Y := by
    intro _ ht
    obtain ⟨h,rfl⟩ := ht
    have zero : C.val r = 0 := C.property.2
    change T h r ⬝ᵥ C.val u = 0
    rw [dotProduct_comm,C.property.1 h u r,zero,zero_dotProduct]
  let F (u : P3 K) := ((eval u).domRestrict W).codRestrict Y (inside u)
  let G := (F p).prod (F q)
  have inj : Function.Injective G := by
    apply (injective_iff_map_eq_zero _).mpr
    intro C hC
    have zp : C.val p = 0 := congrArg (fun z : Y × Y => z.1.val) hC
    have zq : C.val q = 0 := congrArg (fun z : Y × Y => z.2.val) hC
    have zr : C.val r = 0 := C.property.2
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change C.val x = 0
    obtain ⟨a,d,e,rfl⟩ := all x
    simp only [map_add,map_smul,zp,zq,zr,smul_zero,add_zero]
  let R := skewRows T Y p q
  have sub : R.range ≤ G.range.dualAnnihilator := by
    rintro _ ⟨i,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨C,rfl⟩
    change T i q ⬝ᵥ C.val p - T i p ⬝ᵥ C.val q = 0
    rw [dotProduct_comm,dotProduct_comm (T i p),C.property.1 i p q,sub_self]
  have le := Submodule.finrank_mono sub
  have gap := Subspace.finrank_add_finrank_dualAnnihilator_eq G.range
  have dy : finrank K Y = 2 := by
    unfold Y L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,P.price]
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,dy] at gap
  have cap : finrank K R.range ≤ 2 := le.trans
    ((show ∀ a b : ℕ, 2 ≤ a → a+b=4 → b≤2 by omega) _ _ high gap)
  have count := R.finrank_range_add_finrank_ker
  obtain ⟨i,hi,ni⟩ := R.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have test (a c : Y) : T i q ⬝ᵥ a.val - T i p ⬝ᵥ c.val = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hi) (a,c)
  have left : T i p ∈ L := by
    rw [← coordinateOrthogonal_involutive L]
    intro x hx
    have z := test 0 ⟨x,hx⟩
    change T i q ⬝ᵥ (0 : V K) - T i p ⬝ᵥ x = 0 at z
    rw [dotProduct_zero,zero_sub,neg_eq_zero] at z
    exact (dotProduct_comm _ _).trans z
  have right : T i q ∈ L := by
    rw [← coordinateOrthogonal_involutive L]
    intro x hx
    have z := test ⟨x,hx⟩ 0
    change T i q ⬝ᵥ x - T i p ⬝ᵥ (0 : V K) = 0 at z
    rw [dotProduct_zero,sub_zero] at z
    exact (dotProduct_comm _ _).trans z
  refine ⟨i,ni,?_⟩
  intro x
  obtain ⟨a,d,e,rfl⟩ := all x
  simp only [map_add,map_smul]
  exact L.add_mem (L.add_mem (L.smul_mem _ ⟨i,rfl⟩) (L.smul_mem _ left)) (L.smul_mem _ right)

end
end Length39.Four.Relations
