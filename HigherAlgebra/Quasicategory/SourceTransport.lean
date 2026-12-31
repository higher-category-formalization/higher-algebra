module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative

/-!
# Replacing the source of edges along an equivalence

Let `p : X ⟶ S` be a categorical fibration of quasicategories, let `y` be an object of `X`, and let
`u : s ⟶ p(y)` be an equivalence. Then there is an equivalence `k : y₁ ⟶ y` in `X` with
`p(y₁) = s` such that every edge `d` with source `y` has a composite with `k` over each prescribed
composite of `u` and `p(d)` (`exists_source_transport`).

For a categorical fibration `X ⟶ C ⊗ D` we also state the case of an equivalence of `C`
(`exists_source_transport_prod`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (isIso_homMk_iff_nonempty_invStruct)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {S X : SSet.{u}}

variable [X.Quasicategory] [S.Quasicategory] {p : X ⟶ S}

/-- **Transport of the source.** Let `p` be a categorical fibration and let `u : s ⟶ p(y)` be an
equivalence. There is an equivalence `k : y₁ ⟶ y` over `u`, and every edge `d` with source
`y` has a composite with `k` over each composite of `u` and `p(d)`. -/
theorem exists_source_transport (hp : IsCategoricalFibration p) {y : X _⦋0⦌} {s : S _⦋0⦌}
    (u : Edge s (p.app _ y)) (hu : Nonempty u.InvStruct) :
    ∃ (y₁ : X _⦋0⦌) (k : Edge y₁ y), Nonempty k.InvStruct ∧ p.app _ y₁ = s ∧
      p.app _ k.edge = u.edge ∧
      ∀ (z : X _⦋0⦌) (d : Edge y z) (v : Edge s (p.app _ z)),
        Nonempty (Edge.CompStruct u (d.map p) v) →
          ∃ d₁ : Edge y₁ z, Nonempty (Edge.CompStruct k d d₁) ∧ p.app _ d₁.edge = v.edge := by
  obtain ⟨ip, lift⟩ := (isCategoricalFibration_iff_exists_edge p).1 hp
  obtain ⟨I⟩ := hu
  have hu : IsIso (homMk u) := (isIso_homMk_iff_nonempty_invStruct u).2 ⟨I⟩
  have hI : homMk I.inv ≫ homMk u = 𝟙 _ := by
    rw [homMk_comp_homMk I.invHomId, HomotopyCategory.homMk_id]
  have hv : IsIso (homMk I.inv) := ⟨homMk u, hI, by
    rw [homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id]⟩
  obtain ⟨y₁, l, hl, hl'⟩ := lift y s I.inv ((isEquivalenceEdge_edge_iff _).2 hv)
  obtain rfl : p.app _ y₁ = s :=
    (l.map p).tgt_eq.symm.trans ((congrArg (S.δ 0) hl').trans I.inv.tgt_eq)
  have hl : IsIso (homMk l) := (isEquivalenceEdge_edge_iff l).1 hl
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Edge y₁ y, homMk k₀ = inv (homMk l) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (inv (homMk l))
  obtain ⟨k, hk, hk'⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration p k₀ u (by
      have h : homMk (l.map p) = homMk I.inv := congrArg homMk (Edge.ext hl')
      have h' : homMk (l.map p) ≫ homMk (k₀.map p) = 𝟙 _ := by
        obtain ⟨τ⟩ := nonempty_compStruct_iff.2 (show homMk l ≫ homMk k₀ = homMk (Edge.id y) by
          rw [hk₀, IsIso.hom_inv_id, HomotopyCategory.homMk_id])
        rw [homMk_comp_homMk (τ.map p), Edge.map_id, HomotopyCategory.homMk_id]
      rw [h] at h'
      exact (cancel_epi (homMk I.inv)).1 (h'.trans hI.symm))
  have hkk : IsIso (homMk k) := by
    rw [hk', hk₀]
    infer_instance
  refine ⟨y₁, k, (isIso_homMk_iff_nonempty_invStruct k).1 hkk, rfl,
    congrArg Edge.edge hk, fun z d v ⟨τ⟩ ↦ ?_⟩
  subst hk
  exact exists_compStruct_map_eq p k d τ

/-- **Transport of one component of the source.** Let `p : X ⟶ C ⊗ D` be a categorical fibration and
let `u : c ⟶ c'` be an equivalence whose target is the component of `p(y)` in `C`. There is an
equivalence `k : y₁ ⟶ y` over `u` and over a degenerate edge of `D`. Every edge `d` with source `y`
has a composite with `k` whose component in `C` is a prescribed composite and whose component in `D`
is that of `d`. -/
theorem exists_source_transport_prod {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {p : X ⟶ C ⊗ D} (hp : IsCategoricalFibration p) {y : X _⦋0⦌} {c : C _⦋0⦌}
    (u : Edge c ((p ≫ fst C D).app _ y)) (hu : Nonempty u.InvStruct) :
    ∃ (y₁ : X _⦋0⦌) (k : Edge y₁ y), Nonempty k.InvStruct ∧ (p ≫ fst C D).app _ y₁ = c ∧
      (p ≫ snd C D).app _ k.edge = D.σ 0 ((p ≫ snd C D).app _ y) ∧
      ∀ (z : X _⦋0⦌) (d : Edge y z) (v : Edge c ((p ≫ fst C D).app _ z)),
        Nonempty (Edge.CompStruct u (d.map (p ≫ fst C D)) v) →
          ∃ d₁ : Edge y₁ z, Nonempty (Edge.CompStruct k d d₁) ∧
            (p ≫ fst C D).app _ d₁.edge = v.edge ∧
            (p ≫ snd C D).app _ d₁.edge = (p ≫ snd C D).app _ d.edge := by
  obtain ⟨I⟩ := hu
  let m := (p ≫ snd C D).app _ y
  let U : Edge (X := C ⊗ D) (c, m) (p.app _ y) := u.tensor (Edge.id m)
  have hU : Nonempty U.InvStruct :=
    ⟨⟨I.inv.tensor (Edge.id m), I.homInvId.tensor (Edge.CompStruct.idCompId m),
      I.invHomId.tensor (Edge.CompStruct.idCompId m)⟩⟩
  have : (C ⊗ D).Quasicategory := quasicategory_of_innerFibration (snd C D)
  obtain ⟨y₁, k, hk, hy, hk', H⟩ := exists_source_transport hp U hU
  refine ⟨y₁, k, hk, congrArg Prod.fst hy, congrArg Prod.snd hk', fun z d v ⟨τ⟩ ↦ ?_⟩
  let V : Edge (X := C ⊗ D) (c, m) (p.app _ z) := v.tensor (d.map (p ≫ snd C D))
  obtain ⟨d₁, hd₁, h⟩ := H z d V
    ⟨τ.tensor (Edge.CompStruct.idComp (d.map (p ≫ snd C D)))⟩
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact ⟨d₁, hd₁, h₁, h₂⟩

end HigherAlgebra.Quasicategory
