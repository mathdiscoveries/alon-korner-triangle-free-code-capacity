module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import TriangleFreeCodeCap.PaperMaxLean

-- Historical 108-query axiom audit subset across TriangleFreeCodeCap.LinearDual (26),
-- TriangleFreeCodeCap.DualCapacity (74), and TriangleFreeCodeCap.PaperMaxLean (8).
-- Note: this historical subset omits six later theorem/lemma declarations in
-- LinearDual.lean and paper_weights_sym in PaperMaxLean.lean; all seven are queried
-- by the broader reports TriangleFreeCodeCap/VerifyDraft2.lean (348 queries) and
-- TriangleFreeCodeCap/Verify.lean (351 queries).
-- Each line must report only a subset of [propext, Classical.choice, Quot.sound].

-- LinearDual.lean (26 declarations)
#print axioms TriangleFreeCodeCap.card_edgeSet
#print axioms TriangleFreeCodeCap.mem_edgeSet_iff
#print axioms TriangleFreeCodeCap.mem_edgeSet_mkEdge_iff
#print axioms TriangleFreeCodeCap.edgeSet_indicatorGraph
#print axioms TriangleFreeCodeCap.indicatorGraph_edgeSet
#print axioms TriangleFreeCodeCap.edgeSet_injective
#print axioms TriangleFreeCodeCap.mem_nbrs_iff
#print axioms TriangleFreeCodeCap.four_mul_le_sq_of_add
#print axioms TriangleFreeCodeCap.mul_le_sq_div_four
#print axioms TriangleFreeCodeCap.eq_half_or_half_of_mul_eq_sq_div_four
#print axioms TriangleFreeCodeCap.sum_deg_subset_eq_edges_add_inside
#print axioms TriangleFreeCodeCap.mantel_structural
#print axioms TriangleFreeCodeCap.mantel_theorem
#print axioms TriangleFreeCodeCap.mantel_equality
#print axioms TriangleFreeCodeCap.zmod2_fin3_cocycle
#print axioms TriangleFreeCodeCap.mem_familySupport_iff
#print axioms TriangleFreeCodeCap.le_supportSubspace_familySupport
#print axioms TriangleFreeCodeCap.linearTriangleFree_triangle_cocycle
#print axioms TriangleFreeCodeCap.exists_triangleFree_inj_coords
#print axioms TriangleFreeCodeCap.finrank_le_of_isLinearTriangleFreeFamily
#print axioms TriangleFreeCodeCap.linearDual_extremal_iff_ne_three
#print axioms TriangleFreeCodeCap.mem_evenWeightSubspace_iff
#print axioms TriangleFreeCodeCap.evenWeightSubspace_three_isLinearTriangleFree
#print axioms TriangleFreeCodeCap.finrank_evenWeightSubspace_three
#print axioms TriangleFreeCodeCap.evenWeightSubspace_three_ne_crossSubspace
#print axioms TriangleFreeCodeCap.linearDual_extremal_n3_iff

-- DualCapacity.lean (74 declarations)
#print axioms TriangleFreeCodeCap.isTriangleFreeDiffFamily_of_isOddCycleFreeDiffFamily
#print axioms TriangleFreeCodeCap.not_hasTriangle_zero
#print axioms TriangleFreeCodeCap.adj_symm_iff
#print axioms TriangleFreeCodeCap.isTriangleFreeDiffFamily_iff_all
#print axioms TriangleFreeCodeCap.isLinearTriangleFreeFamily_iff_isTriangleFreeDiffFamily
#print axioms TriangleFreeCodeCap.card_le_D_K3
#print axioms TriangleFreeCodeCap.card_le_D_Codd
#print axioms TriangleFreeCodeCap.D_Codd_le_D_K3
#print axioms TriangleFreeCodeCap.exists_triangleFreeDiffFamily_card_eq_D_K3
#print axioms TriangleFreeCodeCap.exists_oddCycleFreeDiffFamily_card_eq_D_Codd
#print axioms TriangleFreeCodeCap.two_pow_le_D_Codd
#print axioms TriangleFreeCodeCap.card_graph
#print axioms TriangleFreeCodeCap.M_K3_mul_D_K3_le
#print axioms TriangleFreeCodeCap.M_Codd_mul_D_Codd_le
#print axioms TriangleFreeCodeCap.isSubgraph_iff_edgeSet
#print axioms TriangleFreeCodeCap.isSubgraph_adj
#print axioms TriangleFreeCodeCap.mem_triIndepFinset_iff
#print axioms TriangleFreeCodeCap.isTriangleFreeDiffFamily_triIndepFinset
#print axioms TriangleFreeCodeCap.triIndepCount_le_D_K3
#print axioms TriangleFreeCodeCap.dropEdge_apply_self
#print axioms TriangleFreeCodeCap.dropEdge_apply_ne
#print axioms TriangleFreeCodeCap.edgeSet_dropEdge
#print axioms TriangleFreeCodeCap.graphWeight_dropEdge_lt
#print axioms TriangleFreeCodeCap.dropEdge_add_dropEdge
#print axioms TriangleFreeCodeCap.dropEdge_add_of_one
#print axioms TriangleFreeCodeCap.isSubgraph_dropEdge_add_of_zero
#print axioms TriangleFreeCodeCap.compressOne_injOn
#print axioms TriangleFreeCodeCap.card_compressFamily
#print axioms TriangleFreeCodeCap.isTriangleFreeDiffFamily_compressFamily
#print axioms TriangleFreeCodeCap.familyWeight_compressFamily_lt
#print axioms TriangleFreeCodeCap.mem_of_isSubgraph_of_dropClosed
#print axioms TriangleFreeCodeCap.exists_triIndepCount_ge_of_isTriangleFreeDiffFamily
#print axioms TriangleFreeCodeCap.D_K3_eq_sup_triIndepCount
#print axioms TriangleFreeCodeCap.adj_graphOfRel_iff
#print axioms TriangleFreeCodeCap.adj_zeroUV_iff
#print axioms TriangleFreeCodeCap.adj_symmetrize_of_not_adj
#print axioms TriangleFreeCodeCap.zeroUV_symmetrize
#print axioms TriangleFreeCodeCap.nbrs_symmetrize_left
#print axioms TriangleFreeCodeCap.nbrs_symmetrize_right
#print axioms TriangleFreeCodeCap.triIndepCount_factor
#print axioms TriangleFreeCodeCap.two_mul_triIndepCount_le_symmetrize
#print axioms TriangleFreeCodeCap.max_triIndepCount_symmetrize
#print axioms TriangleFreeCodeCap.symmetrize_nonNbrs_step
#print axioms TriangleFreeCodeCap.exists_completeMultipartite_max_triIndepCount
#print axioms TriangleFreeCodeCap.mem_partOf_self
#print axioms TriangleFreeCodeCap.partOf_eq_iff_not_adj
#print axioms TriangleFreeCodeCap.parts_pairwiseDisjoint
#print axioms TriangleFreeCodeCap.biUnion_parts_eq_univ
#print axioms TriangleFreeCodeCap.sum_card_parts
#print axioms TriangleFreeCodeCap.card_pos_of_mem_parts
#print axioms TriangleFreeCodeCap.adj_delVert_iff
#print axioms TriangleFreeCodeCap.delVert_mem_triIndep
#print axioms TriangleFreeCodeCap.triIndepCount_le_deletion
#print axioms TriangleFreeCodeCap.two_pow_sub_one_superadd
#print axioms TriangleFreeCodeCap.sum_two_pow_sub_one_le
#print axioms TriangleFreeCodeCap.two_pow_sub_one_mul_le
#print axioms TriangleFreeCodeCap.weighted_g_mono
#print axioms TriangleFreeCodeCap.succ_pow_mul_sub_le
#print axioms TriangleFreeCodeCap.two_mul_le_two_pow
#print axioms TriangleFreeCodeCap.add_two_le_two_pow
#print axioms TriangleFreeCodeCap.k1kk_arith_bound
#print axioms TriangleFreeCodeCap.two_pow_convex_pair
#print axioms TriangleFreeCodeCap.sum_powerset_pow_sub
#print axioms TriangleFreeCodeCap.edgeSet_card_le_of_triIndep_complete
#print axioms TriangleFreeCodeCap.triIndepCount_complete3_le
#print axioms TriangleFreeCodeCap.triIndepCount_complete5_le
#print axioms TriangleFreeCodeCap.card_k1kk_half_le
#print axioms TriangleFreeCodeCap.triIndepCount_k1kk_le
#print axioms TriangleFreeCodeCap.sq_div_four_succ
#print axioms TriangleFreeCodeCap.triIndepCount_le_two_pow_sq_div_four
#print axioms TriangleFreeCodeCap.D_K3_eq
#print axioms TriangleFreeCodeCap.D_Codd_eq
#print axioms TriangleFreeCodeCap.lemma1_iff_bipartiteBound_K3
#print axioms TriangleFreeCodeCap.lemma1_iff_bipartiteBound_Codd

-- PaperMaxLean.lean (8 declarations)
#print axioms TriangleFreeCodeCap.card_crossEdges_eq_sq_div_four_iff_isBalancedPart
#print axioms TriangleFreeCodeCap.paper_dual
#print axioms TriangleFreeCodeCap.paper_lindual
#print axioms TriangleFreeCodeCap.paper_lindual_n3
#print axioms TriangleFreeCodeCap.paper_compression
#print axioms TriangleFreeCodeCap.paper_zykov
#print axioms TriangleFreeCodeCap.paper_deletion
#print axioms TriangleFreeCodeCap.paper_cor_lemma1
