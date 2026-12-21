module

public import Preimages39

@[expose] public section

/-! The table kernel has dimension at most one. If nonzero,
every represented table vanishing at any nonzero input already
belongs to that kernel. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


namespace Representation
variable {C : Common a η} (L : Representation C D)
variable {N : Submodule K (I → K)} (P : Reduction (Rank344.M a η) N)
  (inside : C.merge.range ≤ conductor N (Rank344.M a η)) (prep : Prepared a η)

theorem value {w : Common.Domain a η} {p : V K} (h : L.T w p = 0) :
    words a η p * C.merge w = (w.2 ⬝ᵥ p) • L.q := by
  rw [L.law,h,map_zero,zero_add]

include inside prep in
theorem vanishes {w : Common.Domain a η} {p : V K} (pn : p ≠ 0)
    (h : L.T w p = 0) (z : P.π L.q = 0) : P.π (C.merge w) = 0 := by
  have pn' : words a η p ≠ 0 := fun e => pn (words_injective a η prep.hη
    (e.trans (map_zero _).symm))
  have hm := words_mem a η p
  have eq : words a η p * P.π (C.merge w) = 0 := by
    rw [← P.comm _ hm,L.value h,map_smul,z,smul_zero]
  exact (P.good _ hm _ ⟨_,inside ⟨w,rfl⟩,rfl⟩ eq).resolve_left pn'

include inside prep in
theorem vanishes_q {w : Common.Domain a η} (wn : w ≠ 0) (zero : L.T w = 0) :
    P.π L.q = 0 := by
  obtain ⟨p,hp⟩ := unit_row prep
  have prod (u : V K) := L.value (w:=w) (p:=u) (by rw [zero];rfl)
  have e := prod p
  rw [hp,one_mul] at e
  have live : w.2 ⬝ᵥ p ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact wn (C.merge_inj (e.trans (map_zero _).symm))
  have fn : w.2 ≠ 0 := fun h => live (by rw [h,zero_dotProduct])
  have ne : coordinateHyperplane w.2 ≠ ⊥ := by
    intro h
    have d := hyper_dim _ fn
    rw [h,finrank_bot] at d
    contradiction
  obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp ne
  have mn : words a η u ≠ 0 := fun e => un (words_injective a η prep.hη
    (e.trans (map_zero _).symm))
  have hm := words_mem a η u
  have z : words a η u * P.π (C.merge w) = 0 := by
    rw [← P.comm _ hm,prod,show w.2 ⬝ᵥ u = 0 from hu,zero_smul,map_zero]
  have killed := (P.good _ hm _ ⟨_,inside ⟨w,rfl⟩,rfl⟩ z).resolve_left mn
  rw [e,map_smul] at killed
  exact (smul_eq_zero.mp killed).resolve_left live

include P inside prep in
theorem kernel (nontrivial : L.T.ker ≠ ⊥) :
    finrank K L.T.ker ≤ 1 ∧
    ∀ w u, u ≠ 0 → L.T w u = 0 → L.T w = 0 := by
  obtain ⟨w,hw,wn⟩ := (Submodule.ne_bot_iff _).mp nontrivial
  have q0 := L.vanishes_q P inside prep wn (LinearMap.mem_ker.mp hw)
  have sub : L.T.ker ≤ (P.π.comp C.merge).ker := by
    intro x hx
    obtain ⟨p,pn⟩ := exists_ne (0 : V K)
    exact L.vanishes P inside prep pn (by rw [LinearMap.mem_ker.mp hx];rfl) q0
  have tiny := P.lost C.merge C.merge_inj
  have dim := Submodule.one_le_finrank_iff.mpr nontrivial
  have eq := Submodule.eq_of_le_of_finrank_le sub (tiny.trans dim)
  exact ⟨(Submodule.finrank_mono sub).trans tiny,fun _ _ un h =>
    LinearMap.mem_ker.mp (eq.ge (L.vanishes P inside prep un h q0))⟩

end Representation
end
end Length39.Section
