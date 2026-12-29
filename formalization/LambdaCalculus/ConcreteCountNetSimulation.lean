import LambdaCalculus.CountExecutionSimulation
import LambdaCalculus.CountNetPathCompleteness

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
A valid initial concrete configuration and its count projection have exactly
the same bounded execution frontier, modulo the concrete-to-count refinement
relation. The explicit runtime-identity assumption is the condition required
by the multi-input count abstraction.
-/
theorem initial_runFuel_refines_countRunFuel
    (program : Program) (fuel : Nat)
    (initialInvariant :
      RuntimeIdentityInvariant (initialConfiguration program).state) :
    List.Forall₂ RefinesCountConfiguration
      (runFuel program fuel [initialConfiguration program])
      (countRunFuel program fuel
        [countConfigurationView (initialConfiguration program)]) := by
  have initialRelation :
      List.Forall₂ RefinesCountConfiguration
        [initialConfiguration program]
        [countConfigurationView (initialConfiguration program)] := by
    exact List.Forall₂.cons
      ⟨rfl, (fun _ => rfl), initialInvariant⟩
      List.Forall₂.nil
  exact runFuel_refines_countRunFuel
    program fuel [initialConfiguration program]
    [countConfigurationView (initialConfiguration program)]
    initialRelation

/--
Every finite bounded frontier produced from a valid initial concrete seed is
paired with its count-only frontier. Control states are preserved exactly, so
the distinctions between ready, blocked, and completed paths are retained;
artifact pools are represented by exact per-artifact counts.
-/
theorem concrete_initial_frontier_has_exact_count_frontier
    (program : Program) (fuel : Nat)
    (initialInvariant :
      RuntimeIdentityInvariant (initialConfiguration program).state) :
    List.Forall₂ RefinesCountConfiguration
      (runFuel program fuel [initialConfiguration program])
      (countRunFuel program fuel
        [countConfigurationView (initialConfiguration program)]) :=
  initial_runFuel_refines_countRunFuel program fuel initialInvariant

/--
A phase-net path between invocation phases reflects a finite graph path.
Combined with initial frontier refinement, this connects bounded concrete
Tect execution to the exact finite-path count-net model.
-/
theorem concrete_frontier_count_model_supports_path_correspondence
    (program : Program) (wellFormed : Program.WellFormed program)
    (source target : CountConfiguration)
    (sourceId targetId : FunctionId)
    (sourceReady : source.control = .ready sourceId)
    (targetReady : target.control = .ready targetId)
    (netPath : CountNetPath program
      { phase := .invoke sourceId, supply := source.supply }
      { phase := .invoke targetId, supply := target.supply }) :
    CountGraphReadyPath program source target :=
  (countGraphReadyPath_iff_countNetPath
    program wellFormed source target sourceId targetId
    sourceReady targetReady).mpr netPath

end Tect.Universality
