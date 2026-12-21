module

public import GlobalDefect

@[expose] public section

/-! On the three-space of centers through a live row the defects
are linear in their center with a single common value space. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {n : ℕ}

abbrev extensionBy (a : Square K I) (η : V K) (W : Submodule K (QuotB a η)) :=
  W.comap (B0 a η).mkQ

theorem extend_upper (hn : η ≠ 0) (W : Submodule K (QuotB a η)) :
    finrank K (extensionBy a η W) ≤ 12 + finrank K W := by
  let L := extensionBy a η W
  let q := (B0 a η).mkQ.domRestrict L
  have range : q.range ≤ W := by rintro _ ⟨x,rfl⟩;exact x.property
  have sub : q.ker.map L.subtype ≤ B0 a η := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx)
  have cap := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq,b_dim a η hn] at cap
  have hi := Submodule.finrank_mono range
  have sz := q.finrank_range_add_finrank_ker
  exact (sz.symm.le.trans (Nat.add_le_add hi cap)).trans_eq (Nat.add_comm _ _)

theorem local_target (prep : Prepared a η) (live : Live a η r)
    (W : Submodule K (QuotB a η)) (all : ∀ u, ((localDefect a η r).flip u).range ≤ W) :
    finrank K (allProducts a η) ≤ 12 + finrank K W := by
  let L := extensionBy a η W
  have sub : allProducts a η ≤ L.map (LinearMap.mulLeft K (words a η r)) := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨A,hA,rfl⟩ y hy
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η prep.hη ⟨A,hA⟩
    have hval : (hyperplaneInput η u).val = A := congrArg Subtype.val hu
    obtain ⟨z,hz,h⟩ := (incoming_eq live).ge hy
    have eq : words a η r * z = y := h
    rw [← hval]
    refine ⟨words a η u * z,all u ⟨⟨z,hz⟩,rfl⟩,?_⟩
    change words a η r * (words a η u * z) = words a η u * y
    rw [mul_left_comm,eq]
  exact (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans
    (extend_upper prep.hη W))

structure Case (n d : ℕ) : Prop where
  low : 6 ≤ n
  high : n ≤ 8
  pos : d < n
  two : n ≤ d + 2
  enough : 12 + 2*d ≤ 3*n + 2

theorem local_constant [Infinite K] (G : Window a η S n)
    (hr : Fintype.card I = 38) (cond : Case n (finrank K (fullZ a η)))
    (live : Live a η r) (rn : r ≠ 0)
    (hf : f ∈ S) (rf : r ⬝ᵥ f = 0)
    (v : V K) (vg : ∀ x ∈ S, x ⬝ᵥ v ≠ 0) :
    BroadSlice (localDefect a η r) v (S ∩ (coordinateHyperplane r : Set (V K))) n
      (finrank K (fullZ a η)) := by
  let P := coordinateHyperplane r
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim r rn)
  have line (x : V K) (hx : x ∈ S ∩ (P : Set (V K))) (g : V K) (hg : g ∈ P) :
      Set.Finite {t : K | x+t • g ∉ S ∩ (P : Set (V K))} :=
    (G.line x hx.1 g).subset (fun t ht h => ht ⟨h,P.add_mem hx.2 (P.smul_mem _ hg)⟩)
  refine ⟨fun x hx y hy => line x hx y hy.2,
    covers_slice S G.line P dp ⟨f,hf,rf⟩,fun x hx => vg x hx.1,?_,local_core G.prep.hη r,
    cond.enough,cond.pos,incoming_dim G.prep.hη live,?_⟩
  · intro x hx
    rw [← Submodule.finrank_map_subtype_eq (incoming a η r),
      local_fibre a η ((dotProduct_comm _ _).trans hx.2),G.dim x hx.1]
  intro W hW eq
  have cap := local_target G.prep live W hW
  have low := full_product_lower G.prep
  obtain ⟨_,_,_,_,_⟩ := cond
  by_cases few : finrank K (fullZ a η) ≤ 4
  · have := Growth.if_four G.prep hr few
    omega
  omega

end
end High39
