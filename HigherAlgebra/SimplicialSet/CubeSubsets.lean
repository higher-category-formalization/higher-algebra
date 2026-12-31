module

public import HigherAlgebra.SimplicialSet.ProductSimplices
public import HigherToposTheory.Chapter1.FullSubcategory
public import LeanFormalizations.Quasicategories.PosetNerveSubsets

/-!
# Punctured cubes and nerves of subsets

The support of a binary vector identifies the product of intervals in HA 1.2.4.13
with the subset nerve of HA 6.1.1.1–2, using inclusion as the order. This works for
any type of coordinates, without choosing an enumeration.

Omitting the initial or terminal vertex gives the nerve of the nonempty or proper
subsets, respectively. Deletion gives the union of the opposite coordinate faces
exactly at an extremal vertex. For a mixed vertex the long diagonal witnesses
strict inclusion.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (nerveSubsetInclusion nerveSubsetInclusion_app_obj)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet.CubeSubsets

noncomputable section

variable {S : Type u} {d : ℕ}

/-- The product of simplicial intervals indexed by `S`. -/
abbrev intervalPower (S : Type u) : SSet.{u} := ∏ᶜ fun _ : S ↦ (Δ[1] : SSet.{u})

/-- A possibly mixed vertex. Constant families specialize to the two HA vertices. -/
def corner (v : S → Fin 2) : (Δ[0] : SSet.{u}) ⟶ intervalPower S :=
  Pi.lift fun j ↦ SSet.const (stdSimplex.obj₀Equiv.symm (v j))

/-- Delete every simplex with the indicated vertex. -/
def deleted (v : S → Fin 2) : (intervalPower S).Subcomplex :=
  HigherToposTheory.fullSubcategory (intervalPower S) fun x ↦
    HomotopyCategory.objEquiv x ≠ yonedaEquiv (corner v)

/-- The union of the codimension-one faces opposite the chosen vertex. -/
def oppositeFaces (v : S → Fin 2) : (intervalPower S).Subcomplex :=
  ⨆ j : S, (stdSimplex.face {v j}ᶜ).preimage
    (Pi.π (fun _ : S ↦ (Δ[1] : SSet.{u})) j)

/-- The projection of a simplex to its `j`th coordinate. -/
abbrev coord (x : (intervalPower S) _⦋d⦌) (j : S) : (Δ[1] : SSet.{u}) _⦋d⦌ :=
  (Pi.π (fun _ : S ↦ (Δ[1] : SSet.{u})) j).app _ x

private theorem coord_corner (v : S → Fin 2) (j : S) :
    coord (yonedaEquiv (corner.{u} v)) j = stdSimplex.obj₀Equiv.symm (v j) := by
  unfold coord corner
  rw [← yonedaEquiv_comp, limit.lift_π]
  rfl

private theorem coord_vertex (x : (intervalPower S) _⦋d⦌) (j : S) (k : Fin (d + 1)) :
    stdSimplex.obj₀Equiv (coord ((intervalPower S).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op x) j) =
      coord x j k := by
  unfold coord
  rw [NatTrans.naturality_apply]
  rfl

/-- To avoid the vertex, each row of the chain must differ in some coordinate. -/
theorem mem_deleted (v : S → Fin 2) (x : (intervalPower S) _⦋d⦌) :
    x ∈ (deleted v).obj (op ⦋d⦌) ↔ ∀ k : Fin (d + 1), ∃ j, coord x j k ≠ v j := by
  rw [deleted, HigherToposTheory.mem_fullSubcategory_obj]
  constructor
  · intro h k
    by_contra! he
    apply h (SimplexCategory.const ⦋0⦌ ⦋d⦌ k)
    change (intervalPower S).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op x = yonedaEquiv (corner v)
    apply SSet.piMk_ext
    intro j
    change coord ((intervalPower S).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op x) j =
      coord (yonedaEquiv (corner v)) j
    apply stdSimplex.obj₀Equiv.injective
    rw [coord_corner, Equiv.apply_symm_apply]
    exact (coord_vertex x j k).trans (he j)
  · intro h f
    obtain ⟨k, rfl⟩ : ∃ k, f = SimplexCategory.const ⦋0⦌ ⦋d⦌ k :=
      ⟨f 0, SimplexCategory.eq_const_of_zero f⟩
    obtain ⟨j, hj⟩ := h k
    intro he
    change (intervalPower S).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op x =
      yonedaEquiv (corner v) at he
    apply hj
    rw [← coord_vertex x j k, he, coord_corner, Equiv.apply_symm_apply]

/-- Belonging to the union requires one coordinate that works for every row. -/
theorem mem_oppositeFaces (v : S → Fin 2) (x : (intervalPower S) _⦋d⦌) :
    x ∈ (oppositeFaces v).obj (op ⦋d⦌) ↔ ∃ j, ∀ k, coord x j k ≠ v j := by
  simp only [oppositeFaces, Subfunctor.iSup_obj, Set.mem_iUnion, Subcomplex.preimage_obj,
    Set.mem_preimage, stdSimplex.mem_face_iff, Finset.mem_compl, Finset.mem_singleton, coord]

/-- The coordinate faces always avoid the chosen vertex. -/
theorem oppositeFaces_le_deleted (v : S → Fin 2) :
    oppositeFaces.{u} v ≤ deleted v := by
  rintro ⟨⟨d⟩⟩ x hx
  obtain ⟨j, hj⟩ := (mem_oppositeFaces v x).mp hx
  exact (mem_deleted v x).mpr fun k ↦ ⟨j, hj k⟩

/-- One coordinate equal to 1 at the first vertex stays 1 along the whole simplex. -/
theorem mem_delete_zero (x : (intervalPower S) _⦋d⦌) :
    x ∈ (deleted (fun _ ↦ 0)).obj (op ⦋d⦌) ↔ ∃ j, ∀ k, coord x j k = 1 := by
  rw [mem_deleted]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h 0
    refine ⟨j, fun k ↦ ?_⟩
    have hle : coord x j 0 ≤ coord x j k := stdSimplex.monotone_apply _ (Fin.zero_le k)
    exact (show ∀ a b : Fin 2, a ≠ 0 → a ≤ b → b = 1 by decide) _ _ hj hle
  · rintro ⟨j, hj⟩ k
    exact ⟨j, by rw [hj k]; decide⟩

/-- Dually, a zero at the last vertex stays zero along the entire simplex. -/
theorem mem_delete_one (x : (intervalPower S) _⦋d⦌) :
    x ∈ (deleted (fun _ ↦ 1)).obj (op ⦋d⦌) ↔ ∃ j, ∀ k, coord x j k = 0 := by
  rw [mem_deleted]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h (Fin.last d)
    refine ⟨j, fun k ↦ ?_⟩
    have hle : coord x j k ≤ coord x j (Fin.last d) := stdSimplex.monotone_apply _ (Fin.le_last k)
    exact (show ∀ a b : Fin 2, b ≠ 1 → a ≤ b → a = 0 by decide) _ _ hj hle
  · rintro ⟨j, hj⟩ k
    exact ⟨j, by rw [hj k]; decide⟩

/-- Omitting the initial vertex gives the union of faces with one coordinate fixed at one. -/
theorem delete_zero_eq (S : Type u) :
    deleted.{u} (fun _ : S ↦ 0) = oppositeFaces (fun _ ↦ 0) := by
  refine le_antisymm ?_ (oppositeFaces_le_deleted _)
  rintro ⟨⟨d⟩⟩ x hx
  obtain ⟨j, hj⟩ := (mem_delete_zero x).mp hx
  exact (mem_oppositeFaces _ x).mpr ⟨j, fun k ↦ by rw [hj k]; decide⟩

/-- Omitting the terminal vertex gives the union of faces with one coordinate fixed at zero. -/
theorem delete_one_eq (S : Type u) :
    deleted.{u} (fun _ : S ↦ 1) = oppositeFaces (fun _ ↦ 1) := by
  refine le_antisymm ?_ (oppositeFaces_le_deleted _)
  rintro ⟨⟨d⟩⟩ x hx
  obtain ⟨j, hj⟩ := (mem_delete_one x).mp hx
  exact (mem_oppositeFaces _ x).mpr ⟨j, fun k ↦ by rw [hj k]; decide⟩

/-- The 1-simplex with the identity in every coordinate. -/
private def diagonal (S : Type u) : (intervalPower S) _⦋1⦌ :=
  piMk (K := fun _ : S ↦ (Δ[1] : SSet.{u})) fun _ ↦
    stdSimplex.objMk (m := op ⦋1⦌) .id

private theorem coord_diagonal (j : S) (k : Fin 2) : coord (diagonal.{u} S) j k = k := by
  unfold coord diagonal
  rw [π_app_piMk]
  rfl

private theorem diagonal_notMem_oppositeFaces (v : S → Fin 2) :
    diagonal.{u} S ∉ (oppositeFaces v).obj (op ⦋1⦌) := by
  intro h
  obtain ⟨j, hj⟩ := (mem_oppositeFaces v _).mp h
  exact hj (v j) (coord_diagonal j (v j))

/-- Only the extremal vertices give equality, including when the product is empty. -/
theorem deleted_eq_iff (v : S → Fin 2) :
    deleted.{u} v = oppositeFaces v ↔ v = (fun _ ↦ 0) ∨ v = (fun _ ↦ 1) := by
  constructor
  · intro he
    have h : diagonal.{u} S ∉ (deleted v).obj (op ⦋1⦌) := by
      rw [he]
      exact diagonal_notMem_oppositeFaces v
    rw [mem_deleted] at h
    push Not at h
    obtain ⟨k, hk⟩ := h
    have hv : v = (fun _ ↦ k) := by
      funext j
      exact (hk j).symm.trans (coord_diagonal j k)
    have : k = 0 ∨ k = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) k
    rcases this with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv
  · rintro (rfl | rfl)
    · exact delete_zero_eq S
    · exact delete_one_eq S

/-! ## Comparison with the subset indexing in HA 6.1.1.1–2 -/

/-- A simplex determines the increasing chain of supports of its vertices. -/
def support (x : (intervalPower S) _⦋d⦌) (k : Fin (d + 1)) : Set S :=
  {j | coord x j k = 1}

/-- Along a simplex the supports form an increasing chain. -/
theorem support_mono (x : (intervalPower S) _⦋d⦌) : Monotone (support x) := by
  intro a b hab j hj
  have h : coord x j a ≤ coord x j b := stdSimplex.monotone_apply _ hab
  exact (show ∀ r s : Fin 2, r = 1 → r ≤ s → s = 1 by decide) _ _ hj h

open Classical in
/-- The jth coordinate of a chain is the characteristic function of membership of j. -/
def fromChain (s : (nerve (Set S)) _⦋d⦌) : (intervalPower S) _⦋d⦌ :=
  piMk (K := fun _ : S ↦ (Δ[1] : SSet.{u})) fun j ↦
    stdSimplex.objMk (m := op ⦋d⦌) (n := ⦋1⦌)
      ⟨fun k ↦ if j ∈ s.obj k then 1 else 0, by
        intro a b hab
        by_cases ha : j ∈ s.obj a
        · have hb : j ∈ s.obj b := s.monotone hab ha
          simp [ha, hb]
        · simp only [ite_eq_right ha]
          exact Fin.zero_le _⟩

/-- Each coordinate recovers the corresponding membership test. -/
theorem coord_fromChain (s : (nerve (Set S)) _⦋d⦌) (j : S) (k : Fin (d + 1)) :
    coord (fromChain s) j k = 1 ↔ j ∈ s.obj k := by
  classical
  unfold coord fromChain
  rw [π_app_piMk]
  change (if j ∈ s.obj k then (1 : Fin 2) else 0) = 1 ↔ _
  split <;> simp_all

/-- In degree `d`, simplices are chains of `d + 1` subsets. -/
def chainEquiv (S : Type u) (d : ℕ) : (intervalPower S) _⦋d⦌ ≃ (nerve (Set S)) _⦋d⦌ where
  toFun x := (support_mono x).functor
  invFun := fromChain
  left_inv x := by
    apply SSet.piMk_ext
    intro j
    apply stdSimplex.ext
    intro k
    have h := coord_fromChain (d := d) (S := S) (support_mono x).functor j k
    exact (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide) _ _ h
  right_inv s := by
    change (support_mono (fromChain s)).functor = (s : Fin (d + 1) ⥤ Set S)
    exact CategoryTheory.Functor.ext (fun k ↦ Set.ext fun j ↦ coord_fromChain s j k)

/-- A simplicial isomorphism, including all restriction and degeneracy operators. -/
def cubeIso (S : Type u) : intervalPower S ≅ nerve (Set S) :=
  NatIso.ofComponents (fun d ↦ (chainEquiv S d.unop.len).toIso) (by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    ext x k j
    change coord ((intervalPower S).map f x) j k = 1 ↔ coord x j (f.unop.toOrderHom k) = 1
    unfold coord
    rw [NatTrans.naturality_apply]
    rfl)

/-- Membership in the subset at vertex `k` is read off from coordinate `j`. -/
theorem mem_cubeIso (x : (intervalPower S) _⦋d⦌) (k : Fin (d + 1)) (j : S) :
    j ∈ (((cubeIso S).hom.app (op ⦋d⦌) x).obj k) ↔ coord x j k = 1 := Iff.rfl

private theorem mem_inclusion_range (Q : Set (Set S)) (s : (nerve (Set S)) _⦋d⦌) :
    s ∈ (Subcomplex.range (nerveSubsetInclusion Q)).obj (op ⦋d⦌) ↔ ∀ k, s.obj k ∈ Q := by
  constructor
  · rintro ⟨y, rfl⟩ k
    rw [nerveSubsetInclusion_app_obj]
    exact (y.obj k).property
  · intro h
    let g : Fin (d + 1) → ↥Q := fun k ↦ ⟨s.obj k, h k⟩
    have hg : Monotone g := fun _ _ hab ↦ s.monotone hab
    let y : (nerve (↥Q)) _⦋d⦌ := hg.functor
    refine ⟨y, ?_⟩
    exact ComposableArrows.ext (fun k ↦ nerveSubsetInclusion_app_obj Q y k)
      (fun _ _ ↦ Subsingleton.elim _ _)

/-- Under the comparison the puncture at zero is the punctured indexing poset. -/
theorem nonempty_preimage (S : Type u) :
    (Subcomplex.range (nerveSubsetInclusion {T : Set S | T.Nonempty})).preimage
      (cubeIso S).hom = deleted (fun _ ↦ 0) := by
  ext ⟨⟨d⟩⟩ x
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_inclusion_range, mem_deleted]
  change (∀ k, ∃ j, coord x j k = 1) ↔ _
  exact forall_congr' fun k ↦ exists_congr fun j ↦
    (show ∀ a : Fin 2, a = 1 ↔ a ≠ 0 by decide) _

/-- Dually, deleting the terminal corner corresponds to restricting to proper subsets. -/
theorem proper_preimage (S : Type u) :
    (Subcomplex.range (nerveSubsetInclusion {T : Set S | T ≠ Set.univ})).preimage
      (cubeIso S).hom = deleted (fun _ ↦ 1) := by
  ext ⟨⟨d⟩⟩ x
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_inclusion_range, mem_deleted]
  exact forall_congr' fun k ↦ Set.ne_univ_iff_exists_notMem (support x k)

end

end HigherAlgebra.SimplicialSet.CubeSubsets
