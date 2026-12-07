/- Negative control, pass direction: the negation of the false claim is kernel-proved. -/
import HappyQEC.GreedyNeg
namespace HappyQEC.GreedyHappy
example : ¬ HappyQEC.MinCut.IsMinCut (HappyQEC.MinCut.interval 0 6)
    (happyNet.cutSize (HappyQEC.MinCut.interval 0 6) (greedyS happyNet (HappyQEC.MinCut.interval 0 6))) :=
  strict_not_mincut
#print axioms strict_not_mincut
#print axioms strict_count
end HappyQEC.GreedyHappy
