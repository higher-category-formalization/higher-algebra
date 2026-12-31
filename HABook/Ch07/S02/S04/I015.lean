module

public import HASpec.Ch07.S02.S04.I015
import HigherAlgebra.Module.LeftCoherent

open HigherAlgebra.LeftCoherent

universe u v w

/-- Higher Algebra, Lemma 7.2.4.15 (pp. 1267–1268). Over a left coherent ring,
finitely generated submodules of finite free or finitely presented left modules
are finitely presented, as are kernels and cokernels between finitely presented
left modules. -/
public theorem HABook.finitePresentationOverLeftCoherent :
    HASpec.finitePresentationOverLeftCoherent.{u, v, w} := by
  intro R _ hR
  exact ⟨finitePresentation_fin hR,
    fun _ _ _ _ => finitePresentation_submodule hR,
    fun _ _ _ _ _ _ _ _ f => ⟨finitePresentation_ker hR f, finitePresentation_coker f⟩⟩
