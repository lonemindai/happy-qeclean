-- #print axioms for every headline theorem (run: lake env lean Axioms.lean)
import HappyQEC
open Quantum

-- Bridges (bitmask ↔ QECLean definitions)
#print axioms HappyQEC.rowMask_opOfMask                 -- Bridge 1
#print axioms HappyQEC.toSymplectic_opOfMask            -- Bridge 2
#print axioms HappyQEC.symplecticInner_opOfMask         -- Bridge 3
#print axioms HappyQEC.commute_iff_sympB                -- Bridge 4
#print axioms HappyQEC.pairwise_commute_of_allCommuteB  -- Bridge 5
#print axioms HappyQEC.checkMatrix_map_elemOfMask       -- Bridge 6
#print axioms HappyQEC.rowsLinearIndependent_of_check   -- Bridge 7
#print axioms HappyQEC.zeroColsMat_map_elemOfMask       -- Bridge 8
-- Certified GF(2) rank (gap 3b)
#print axioms HappyQEC.rank_ofRows_of_rankCheck
#print axioms HappyQEC.rank_of_certRankB
-- Stabilizer entropy rank fact (gap 3a)
#print axioms HappyQEC.card_regionSet
#print axioms HappyQEC.card_regionSet_presentation
#print axioms HappyQEC.stabEntropy_presentation
#print axioms HappyQEC.regionSet_eq_support
#print axioms HappyQEC.stabEntropy_eq_support
-- The contracted network as a QECLean [[42,0]] presentation
#print axioms HappyQEC.contracted_zero_syndrome
#print axioms HappyQEC.presentation
#print axioms HappyQEC.contracted_from_tiles          -- meaning of the contraction certificate
#print axioms HappyQEC.legs_partition                 -- network geometry is a gluing (78 legs)
#print axioms HappyQEC.tileRows_layout                -- tile rows bit by bit
-- RT headline
#print axioms HappyQEC.MinCut.paths_le_cut
#print axioms HappyQEC.MinCut.cutCertOK_sound
#print axioms HappyQEC.stabEntropy_of_certRankB
#print axioms HappyQEC.regionOK_sound
#print axioms HappyQEC.rt_all_contiguous
#print axioms HappyQEC.happy_rt                       -- RT tied to the tile products
-- Signs (gap 3c)
#print axioms HappyQEC.stabEntropy_any_phases
#print axioms HappyQEC.stabEntropy_boundary_any_phases
-- Generic pure-state symmetry (gap 3d, partial)
#print axioms HappyQEC.sympImage_lagrangian
#print axioms HappyQEC.stabEntropy_compl
#print axioms HappyQEC.stabEntropy_compl_presentation
-- Tile: perfect tensor, integer and complex (gap 3c, entries)
#print axioms HappyQEC.Tile.perfectB_iff
#print axioms HappyQEC.Tile.T513_perfect
#print axioms HappyQEC.Tile.Bell3_not_perfect
#print axioms HappyQEC.Tile.perfectC_of_perfect
#print axioms HappyQEC.Tile.perfectC_smul
#print axioms HappyQEC.Tile.T513_perfectC
#print axioms HappyQEC.Tile.tile_matches_fiveQubit
#print axioms HappyQEC.Tile.mulVec_opOfMask          -- Bridge 9
#print axioms HappyQEC.Tile.T513_fixed_int
#print axioms HappyQEC.Tile.T513_is_stabilizer_state
#print axioms HappyQEC.Tile.tile_code_distance
-- Helpers equal QECLean's F2Mask dictionary
#print axioms HappyQEC.vecOf_eq_chainOfMask
#print axioms HappyQEC.ofRows_row_eq_chainOfMask
#print axioms HappyQEC.popc_eq_bitCount
