module

public import SimpleSupport
public import WidePair

@[expose] public section

/-! A plane with no omitted labels and product dimension at most fifteen
has first conductor dimension at most ten. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K) (u v : P3 K)

theorem plane_strict [IsAlgClosed K] (R : Test K) (f : V K)
    (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (ind : Independent u v) (ha : finrank K (A2 a η J u v) ≤ 15)
    (om : omitted a η J u v = ∅) : finrank K (D2 a η J u v) ≤ 10 := by
  let G := rowPairs a η J u v
  let L := bothRows a η J u v
  let x := u ᵥ* J
  let y := v ᵥ* J
  have hi := rows_inj J R rd.core.hR
  have xn : x ≠ 0 := fun h => ind.nx (hi (h.trans (map_zero _).symm))
  have out : y ∉ Submodule.span K {x} := by
    intro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    apply ind.out
    exact Submodule.mem_span_singleton.mpr ⟨t,hi (by rw [map_smul];exact ht)⟩
  obtain ⟨s,t,wide⟩ := wide_choice _ _ _ _ _ R rd.core hr ind ha om
  obtain ⟨bound,cap⟩ := skew_dimension G x y xn out s t wide
  have sub : L.range ≤ (skew G x y).ker := image_sub _ _ _ _ _ rd.core.hη
  have le : finrank K L.range ≤ 3 * finrank K G := (Submodule.finrank_mono sub).trans cap
  have loss := rows_ker a η J u v
  rw [om,Set.ncard_empty] at loss
  change finrank K L.ker ≤ 0 at loss
  have dim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D2 a η J u v))
    (V₂ := V K →ₗ[K] G) L
  change finrank K L.range + finrank K L.ker = finrank K (D2 a η J u v) at dim
  by_contra! large
  have bad : ¬ NoPairZero G := fun h => by have := pair_dim G h;omega
  unfold NoPairZero at bad
  push Not at bad
  obtain ⟨p,c,d,nz,rel,pn⟩ := bad
  let w := c • u+d • v
  have wn : w ≠ 0 := ind.combo c d nz
  have un : c • x+d • y ≠ 0 := by
    have he : J.vecMulLinear w = c • x+d • y := by unfold w;rw [map_add,map_smul,map_smul];rfl
    intro h
    exact wn (hi (he.trans (h.trans (map_zero _).symm)))
  have sd : finrank K (coordinateHyperplane (c • x+d • y)) = 3 := by
    have e := hyper_dim _ un
    omega
  let S := {i | word a η J w i = 0}
  have mn : word a η J w ≠ 0 := fun e =>
    wn (word_injective _ _ _ rd.core.hη hi (e.trans (map_zero _).symm))
  have small := small_core a η J R rd.core rd.nonzero hr S _ ⟨w,rfl⟩ mn (fun _ h => h)
  have h : finrank K L.range ≤ 10 := small_intersection p _ sd L.range sub (skew_mem p x y c d nz rel) pn _ small
    (simple_support a η J u v p pn c d rel) (by omega)
  omega

end
end Square39
