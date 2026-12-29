module

public import HASpec.Ch01.S02.S03.I027
import HigherAlgebra.Additive.FiniteFreeModule
import HigherAlgebra.Additive.FreeOnObjectAction
import HigherAlgebra.DoldKan.AlexanderWhitney.BifunctorAssociativity
import HigherAlgebra.DoldKan.QuasiInverse
import HigherAlgebra.Homology.BifunctorTotalMathlib

/-!
# Proof of Higher Algebra, Example 1.2.3.27

The category of finitely generated free abelian groups is free on `ℤ` as an additive category. This
gives the action on an additive category together with its uniqueness and its associativity. The
square of normalized Alexander–Whitney maps is the associativity of these maps for biadditive
functors.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.FlatModuleIndCompletion (isFiniteFree)
open scoped DoldKan
open HigherAlgebra HigherAlgebra.DoldKan
open HigherToposTheory.ChainComplexMappingComposition (seg)

universe v u

/-- Higher Algebra, Example 1.2.3.27. -/
theorem HABook.latticeTensorAlexanderWhitney : HASpec.latticeTensorAlexanderWhitney.{v, u} := by
  intro Lat hLat Z pow coord front back
  obtain rfl : Lat = isFiniteFree ℤ :=
    funext fun M => propext ((hLat M).trans (isFiniteFree_iff M).symm)
  have hz : IsFreeAdditiveOn Z := isFreeAdditiveOn_isFiniteFree_int
  let t := tensor (isFiniteFree ℤ).FullSubcategory
  have ht : IsBiadditive t := isBiadditive_tensor _
  let rt : Prod.sectR Z _ ⋙ t ≅ 𝟭 _ := NatIso.ofComponents (fun L => λ_ L) fun {L L'} f =>
    (congrArg (· ≫ (λ_ L').hom) (id_tensorHom (𝟙_ _) f)).trans (leftUnitor_naturality f)
  have hadd {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
      (T : (isFiniteFree ℤ).FullSubcategory × A ⥤ A) :=
    IsBiadditive.iff_preservesFiniteCoproducts (T := T)
  refine ⟨inferInstance, inferInstance, t, Iso.refl _, rt,
    (IsBiadditive.iff_preservesFiniteCoproducts.1 ht).1,
    (IsBiadditive.iff_preservesFiniteCoproducts.1 ht).2, fun L => (Category.id_comp _).symm, ?_⟩
  clear_value rt t
  intro A _ _ _
  refine ⟨?_, fun T r hT₁ hT₂ => ?_⟩
  · obtain ⟨T, hT, hr⟩ := hz.exists_action A
    exact ⟨T, ((hadd T).1 hT).1, ((hadd T).1 hT).2, hr⟩
  have hT : IsBiadditive T := (hadd T).2 ⟨hT₁, hT₂⟩
  obtain ⟨α, hα⟩ := hz.exists_associator hT r ht rt
  refine ⟨fun n => IsFreeAdditiveOn.nonempty_isColimit_action hT r
      (isBilimitFiniteFreeBicone ℤ n (pow n).property),
    fun T' r' h₁ h₂ => hz.existsUnique_action_iso hT r ((hadd T').2 ⟨h₁, h₂⟩) r', α, hα, ?_⟩
  intro _ TC ι c₁ c₂ c₃ tC ιt d₁ d₂ d₃
  let s : BifunctorTotalData T TC := ⟨ι, fun K M m => (c₁ K M m).some, c₂, c₃⟩
  let st : BifunctorTotalData t tC := ⟨ιt, fun K M m => (d₁ K M m).some, d₂, d₃⟩
  choose k hk using BifunctorTotalData.exists_isAssociator st s s s ht hT hT hT α
  let κ : tC.prod (𝟭 (ChainComplex A ℕ)) ⋙ TC ≅ prod.associator _ _ _ ⋙ (𝟭 _).prod TC ⋙ TC :=
    NatIso.ofComponents (fun X => k X.1.1 X.1.2 X.2) fun f =>
      (hk _ _ _).naturality (hk _ _ _) hT f.1.1 f.1.2 f.2
  have hf (p q m : ℕ) (h : p + q = m) : seg 0 p (by omega) = front p q m h :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.ext (Nat.zero_add _)))
  refine ⟨κ, hk, fun NL eL NA eA => ?_⟩
  let nL := Normalization.ofQuasiInverse eL
  let nA := Normalization.ofQuasiInverse eA
  refine ⟨Normalization.projection eL, Normalization.projection eA,
    Normalization.ofQuasiInverse_r_f eL, Normalization.ofQuasiInverse_r_f eA,
    s.alexanderWhitney hT, fun L X => s.normalizedAlexanderWhitney hT (nL L) (nA X) (nA _),
    st.alexanderWhitney ht, fun L' L => st.normalizedAlexanderWhitney ht (nL L') (nL L) (nL _),
    fun L X m => ?_, fun L X => s.r_comp_normalizedAlexanderWhitney hT _ _ _, fun L' L m => ?_,
    fun L' L => st.r_comp_normalizedAlexanderWhitney ht _ _ _, fun L' L X => ?_⟩
  · refine (s.alexanderWhitney_f hT L X m).trans (Finset.sum_congr rfl fun x _ => ?_)
    have h := Finset.mem_antidiagonal.1 x.2
    exact congrArg (fun φ => map₂ T (L.map φ.op) (X.map (back x.1.1 x.1.2 m h).op) ≫
      ι K[L] K[X] x.1.1 x.1.2 m h) (hf _ x.1.2 m h)
  · refine (st.alexanderWhitney_f ht L' L m).trans (Finset.sum_congr rfl fun x _ => ?_)
    have h := Finset.mem_antidiagonal.1 x.2
    exact congrArg (fun φ => map₂ t (L'.map φ.op) (L.map (back x.1.1 x.1.2 m h).op) ≫
      ιt K[L'] K[L] x.1.1 x.1.2 m h) (hf _ x.1.2 m h)
  · exact (hk _ _ _).normalizedAlexanderWhitney ht hT hT hT (nL L') (nL L) (nA X) (nL _) (nA _)
      (nA _) (nA _) (hk _ _ _) ((Normalization.projection eA).naturality _)
