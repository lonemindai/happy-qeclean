/- `#print axioms` for every inventoried headline theorem (see multikernel/INVENTORY.md). -/
import HappyQEC.Tile
import HappyQEC.RTAll
import HappyQEC.Network
import HappyQEC.Entropy
import HappyQEC.Support
import HappyQEC.Rank
import HappyQEC.Signs
import HappyQEC.Symmetry
import HappyQEC.MinCut
import HappyQEC.RT
import HappyQEC.Boundary
import HappyQEC.TN
import HappyQEC.HappyState
import HappyQEC.Boundary.Certs
import HappyQEC.Codespace
import HappyQEC.Pure
import HappyQEC.Spectral
import HappyQEC.Family
import HappyQEC.PartialTrace
import HappyQEC.StabProjector
import HappyQEC.VonNeumann
import HappyQEC.HappyVN
import HappyQEC.Tiling.Statement
import HappyQEC.Tiling.Patch
import HappyQEC.Tiling.Partition
import HappyQEC.Tiling.Order
import HappyQEC.Tiling.InstrumentMatch
import HappyQEC.Pushing
import HappyQEC.TilePush
import HappyQEC.NetPush
import HappyQEC.PushCount
import HappyQEC.Greedy
import HappyQEC.GreedyHappy
import HappyQEC.GreedyAll
import HappyQEC.GreedyNeg

-- first round
#print axioms HappyQEC.Tile.mulVec_opOfMask
-- first round
#print axioms HappyQEC.rt_all_contiguous
-- first round
#print axioms HappyQEC.happy_rt
-- first round
#print axioms HappyQEC.legs_partition
-- first round
#print axioms HappyQEC.tileRows_layout
-- first round
#print axioms HappyQEC.contracted_from_tiles
-- first round
#print axioms HappyQEC.Tile.T513_is_stabilizer_state
-- first round
#print axioms HappyQEC.Tile.T513_perfect
-- first round
#print axioms HappyQEC.Tile.T513_perfectC
-- first round
#print axioms HappyQEC.Tile.tile_matches_fiveQubit
-- first round
#print axioms HappyQEC.Tile.tile_code_distance
-- first round
#print axioms HappyQEC.Tile.Bell3_not_perfect
-- first round
#print axioms HappyQEC.card_regionSet
-- first round
#print axioms HappyQEC.card_regionSet_presentation
-- first round
#print axioms HappyQEC.stabEntropy_presentation
-- first round
#print axioms HappyQEC.regionSet_eq_support
-- first round
#print axioms HappyQEC.stabEntropy_eq_support
-- first round
#print axioms HappyQEC.rank_of_certRankB
-- first round
#print axioms HappyQEC.stabEntropy_any_phases
-- first round
#print axioms HappyQEC.stabEntropy_boundary_any_phases
-- first round
#print axioms HappyQEC.stabEntropy_compl
-- first round
#print axioms HappyQEC.sympImage_lagrangian
-- first round
#print axioms HappyQEC.MinCut.paths_le_cut
-- first round
#print axioms HappyQEC.MinCut.cutCertOK_sound
-- first round
#print axioms HappyQEC.regionOK_sound
-- signed generators
#print axioms HappyQEC.Boundary.happyGroup_entropy
-- signed generators
#print axioms HappyQEC.TN.contract_W
-- signed generators
#print axioms HappyQEC.TN.contract_fixed
-- signed generators
#print axioms HappyQEC.HappyState.maskOK_fixes
-- signed generators
#print axioms HappyQEC.HappyState.mulVec_opOfMask_all
-- signed generators
#print axioms HappyQEC.Boundary.certs
-- signed generators
#print axioms HappyQEC.Boundary.psiH_zero
-- signed generators
#print axioms HappyQEC.Boundary.vecH_ne_zero
-- signed generators
#print axioms HappyQEC.Boundary.trueGens_no_neg
-- signed generators
#print axioms HappyQEC.Boundary.happy_rt_contracted
-- signed generators
#print axioms HappyQEC.finrank_codespace_mul_card
-- signed generators
#print axioms HappyQEC.Pure.card_elems_happyGroup
-- signed generators
#print axioms HappyQEC.Pure.happy_codespace_dim_one
-- signed generators
#print axioms HappyQEC.Pure.happy_state_unique
-- signed generators
#print axioms HappyQEC.Spectral.vnEntropy_eq_stabEntropy
-- signed generators
#print axioms HappyQEC.Spectral.vnEntropy_of_sq
-- signed generators
#print axioms HappyQEC.Family.rt_one_tile
-- signed generators
#print axioms HappyQEC.Family.stabEntropy_one_tile
-- von Neumann entropy
#print axioms HappyQEC.PartialTrace.trace_ptrace
-- von Neumann entropy
#print axioms HappyQEC.PartialTrace.ptrace_isHermitian
-- von Neumann entropy
#print axioms HappyQEC.PartialTrace.ptrace_add
-- von Neumann entropy
#print axioms HappyQEC.PartialTrace.ptrace_smul
-- von Neumann entropy
#print axioms HappyQEC.PartialTrace.ptrace_sum
-- von Neumann entropy
#print axioms HappyQEC.PartialTrace.ptrace_pauli
-- von Neumann entropy
#print axioms HappyQEC.PartialTrace.restrict_mul
-- von Neumann entropy
#print axioms HappyQEC.StabProjector.pureDensity_eq_stabilizerSum
-- von Neumann entropy
#print axioms HappyQEC.VonNeumann.vnEntropy_reducedState
-- von Neumann entropy
#print axioms HappyQEC.VonNeumann.vnEntropy_reducedState'
-- von Neumann entropy
#print axioms HappyQEC.VonNeumann.ptrace_stabProj
-- von Neumann entropy
#print axioms HappyQEC.VonNeumann.regionSum_sq
-- von Neumann entropy
#print axioms HappyQEC.HappyVN.happy_rt_vonNeumann
-- von Neumann entropy
#print axioms HappyQEC.HappyVN.happy_rt_vonNeumann_mincut
-- von Neumann entropy
#print axioms HappyQEC.HappyVN.happy_vn_off_by_one
-- von Neumann entropy
#print axioms HappyQEC.HappyVN.happy_vn_wrong_cut
-- every-radius tiling
#print axioms HappyQEC.Tiling.happyRTAt_zero
-- every-radius tiling
#print axioms HappyQEC.Tiling.step_counts
-- every-radius tiling
#print axioms HappyQEC.Tiling.patch_counts
-- every-radius tiling
#print axioms HappyQEC.Tiling.bLen_rec
-- every-radius tiling
#print axioms HappyQEC.Tiling.bLen_values
-- every-radius tiling
#print axioms HappyQEC.Tiling.patch_bnd_k
-- every-radius tiling
#print axioms HappyQEC.Tiling.patch_succ_extends
-- every-radius tiling
#print axioms HappyQEC.Tiling.legsPartition_all
-- every-radius tiling
#print axioms HappyQEC.Tiling.legsPartition_0
-- every-radius tiling
#print axioms HappyQEC.Tiling.earlierCount_le_three
-- every-radius tiling
#print axioms HappyQEC.Tiling.tilesOK_patch
-- every-radius tiling
#print axioms HappyQEC.Tiling.patch_1_eq_instrument
-- every-radius tiling
#print axioms HappyQEC.Tiling.patch_2_eq_instrument
-- every-radius tiling
#print axioms HappyQEC.Tiling.patch_3_eq_instrument
-- every-radius tiling
#print axioms HappyQEC.Tiling.patch_one_matches_parent
-- operator pushing
#print axioms HappyQEC.Pushing.sympOrthogonal_sympImage
-- operator pushing
#print axioms HappyQEC.Pushing.sympOrthogonal_supp
-- operator pushing
#print axioms HappyQEC.Pushing.push_iff_commute
-- operator pushing
#print axioms HappyQEC.Pushing.push_iff_vec
-- operator pushing
#print axioms HappyQEC.Pushing.trivial_iff_allPush
-- operator pushing
#print axioms HappyQEC.Pushing.trivial_iff_stabEntropy
-- operator pushing
#print axioms HappyQEC.Pushing.trivial_iff_reducedState
-- operator pushing
#print axioms HappyQEC.Pushing.perfect_push
-- operator pushing
#print axioms HappyQEC.Pushing.perfect_iff_reducedState
-- operator pushing
#print axioms HappyQEC.Pushing.perfect_iff_vnEntropy
-- operator pushing
#print axioms HappyQEC.Pushing.perfect_push_unique
-- operator pushing
#print axioms HappyQEC.Pushing.perfect_iff_allPush
-- operator pushing
#print axioms HappyQEC.TilePush.card_elems_tileGroup
-- operator pushing
#print axioms HappyQEC.TilePush.vecT513_mem_codespace
-- operator pushing
#print axioms HappyQEC.TilePush.tile_perfect
-- operator pushing
#print axioms HappyQEC.TilePush.tile_push
-- operator pushing
#print axioms HappyQEC.TilePush.tile_push_unique
-- operator pushing
#print axioms HappyQEC.TilePush.tile_reducedState
-- operator pushing
#print axioms HappyQEC.TilePush.tile_vnEntropy
-- operator pushing
#print axioms HappyQEC.NetPush.net_push_iff
-- operator pushing
#print axioms HappyQEC.NetPush.net_push_stab
-- operator pushing
#print axioms HappyQEC.NetPush.net_allPush_iff_mincut
-- operator pushing
#print axioms HappyQEC.NetPush.net_isometry_iff_mincut
-- operator pushing
#print axioms HappyQEC.NetPush.net_isometric_count
-- operator pushing
#print axioms HappyQEC.NetPush.net_short_regions
-- operator pushing
#print axioms HappyQEC.NetPush.net_long_regions
-- operator pushing
#print axioms HappyQEC.NetPush.card_regions
-- operator pushing
#print axioms HappyQEC.PushCount.net_push_count
-- operator pushing
#print axioms HappyQEC.PushCount.card_pushSpace_mul
-- operator pushing
#print axioms HappyQEC.PushCount.pushSpace_eq_map
-- operator pushing
#print axioms HappyQEC.PushCount.mem_pushSpace_iff
-- operator pushing
#print axioms HappyQEC.NetPush.cutVal_isMinCut
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.step_wf
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.greedy_reach
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.greedy_stuck
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.stuck_unique
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.greedy_eq_of_run
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.greedy_least
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.greedy_closed
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.cut_separates
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.cutSize_step
-- greedy algorithm
#print axioms HappyQEC.Greedy.Net.greedy_cut_le
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.happyNet_internal'
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.happyNet_bdy'
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.cut_eq
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.greedyOK_sound
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.greedy_eq_mincut
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.greedy_partition_min
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.greedy_any_order
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.greedy_entropy
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.greedy_rows
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.strict_not_mincut
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.strict_count
-- greedy algorithm
#print axioms HappyQEC.GreedyHappy.strictBad_iff
-- every-radius tiling
#print axioms HappyQEC.Tiling.legsPartition_1
-- every-radius tiling
#print axioms HappyQEC.Tiling.legsPartition_2
