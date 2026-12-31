module

public import HASpec.Ch05.S01.S01.I002
import HigherAlgebra.Topology.ConfigurationSpace

public section

universe u v

namespace HABook

/-- Higher Algebra, Definition 5.1.1.2. Basic structural properties of the configuration space
`Conf(I; M)` for a Hausdorff topological `d`-manifold `M`. -/
theorem configurationSpace : HASpec.configurationSpace.{u, v} :=
  fun _ M _ _ _ ↦ HigherAlgebra.Topology.configurationSpace_structural_properties.{u, v} M

end HABook
