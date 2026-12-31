module

public import HASpec.Ch01.S03.S05.I024
import HigherAlgebra.GrothendieckAbelian.BoundedDerivedEmbedding

/-! # Proof of Higher Algebra, Proposition 1.3.5.24 -/

public section

open CategoryTheory HigherAlgebra HigherAlgebra.DGCategory HigherAlgebra.GrothendieckAbelian
open scoped Simplicial ZeroObject

universe w v u

/-- Higher Algebra, Proposition 1.3.5.24. For a Grothendieck abelian category `A` with enough
projective objects and a left adjoint `L : N_dg(Ch(A)) ⟶ D(A)` to the inclusion
`j : D(A) ↪ N_dg(Ch(A))`, the composite `F : D⁻(A) ↪ N_dg(Ch(A)) ⟶ D(A)` is fully faithful with
essential image consisting of the complexes whose homology vanishes below `-n` for some `n : ℕ`. -/
theorem HABook.grothendieckDerivedBoundedEmbedding :
    HASpec.grothendieckDerivedBoundedEmbedding.{w, v, u} := by
  intro A _ _ _ _ trivialCofibrations Fibrant ChAll ChMinus incl Map d comp IsSub Fam Eqn op
    NerveData NMinus eMinus NAll eAll N e IsInclMinus IsInclFib i j L hi hj hAdj
  have htriv : trivialCofibrations =
      MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _ := by
    ext X Y f
    exact and_congr_left' ⟨fun hf => HomologicalComplex.mono_of_mono_f f hf,
      fun (_ : Mono f) _ => inferInstance⟩
  have hF : Fibrant = fun K : ChainComplex A ℤ =>
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : K ⟶ 0) := by
    funext K
    exact congrArg (fun P => P.rlp (0 : K ⟶ 0)) htriv
  dsimp only [IsInclMinus] at hi
  dsimp only [IsInclFib] at hj
  let model {B : Type u} [Category.{v} B] [Preadditive B]
      (Q : ObjectProperty (ChainComplex B ℤ)) {S : SSet.{max u v}} (eQ : NerveData Q S) :
      (fullChainComplexDGCategory Q).NerveModel :=
    ⟨S, fun n => (eQ.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (eQ.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (eQ.1 n s).1).symm⟩
  have hmain : ∀ (P : ObjectProperty (ChainComplex A ℤ))
      (_ : P = fun K : ChainComplex A ℤ =>
        (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
          (0 : K ⟶ 0))
      (eP : NerveData P N)
      (_ : ∀ (n : ℕ) (s : N _⦋n⦌),
        (eAll.1 n (j.app (.op ⦋n⦌) s)).1 =
          ⟨fun k => ⟨((eP.1 n s).1.1 k).obj, trivial⟩,
            fun I _ _ _ h k => (eP.1 n s).1.2 I h k⟩),
      let F : NMinus ⟶ N := i ≫ L
      HigherToposTheory.SimplicialMap.IsFullyFaithful F ∧
      ∀ y : N _⦋0⦌,
        (∃ x : NMinus _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk (F.app (.op ⦋0⦌) x) ≅
          SSet.HomotopyCategory.mk y)) ↔
        ∃ n : ℕ, ∀ k : ℤ, k < -(n : ℤ) →
          Limits.IsZero (((eP.1 0 y).1.1 0).obj.homology k) := by
    rintro _ rfl eP hjP
    exact boundedDerivedEmbedding.{w, v, u} (A := A) (ChAll := ChAll) (fun _ => trivial)
      (model ChMinus eMinus) (model ChAll eAll) (model _ eP) i j L hi hjP hAdj
  exact hmain Fibrant hF e hj
