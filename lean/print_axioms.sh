#!/bin/sh
# Run from the Lean project root after lake build.
set -eu
export LEAN_NUM_THREADS=1
lake env lean -j1 --stdin <<'LEAN'
import KaplanskyLean

-- Basic.lean
#print axioms Kaplansky.OrderData.State.sub
#print axioms Kaplansky.OrderData.State.pull
#print axioms Kaplansky.OrderData.convex_states
#print axioms Kaplansky.restriction_pure
#print axioms Kaplansky.unique_extension

-- StateCompact.lean
#print axioms Kaplansky.OrderData.state_bound
#print axioms Kaplansky.OrderData.closed_states
#print axioms Kaplansky.OrderData.compact_states

-- Concrete.lean
#print axioms Kaplansky.saPart_isClosed
#print axioms Kaplansky.eq_top_of_saPart
#print axioms Kaplansky.one_sub_pow_mem
#print axioms Kaplansky.saPart_unit_gap
#print axioms Kaplansky.cstar_unit_bound
#print axioms Kaplansky.cstar_order_upper
#print axioms Kaplansky.cstar_order_bound
#print axioms Kaplansky.saPart_pos_sub

-- ComplexStates.lean
#print axioms Kaplansky.restrictSA_extendSA
#print axioms Kaplansky.extendSA_state
#print axioms Kaplansky.restrictSA_state
#print axioms Kaplansky.extendSA_restrictSA
#print axioms Kaplansky.extendSA_pure_iff
#print axioms Kaplansky.extendSA_agree
#print axioms Kaplansky.complex_separation

-- Unit.lean
#print axioms Kaplansky.annihilating_state
#print axioms Kaplansky.unit_of_separation

-- Recovery.lean
#print axioms Kaplansky.Rep.target_continuous
#print axioms Kaplansky.Rep.rigid
#print axioms Kaplansky.Rep.cluster_map
#print axioms Kaplansky.Rep.ofr
#print axioms Kaplansky.Rep.bicommutant_eq
#print axioms Kaplansky.Rep.vector_limit
#print axioms Kaplansky.common_net_separation

-- GNS.lean
#print axioms Kaplansky.localized_positive
#print axioms Kaplansky.CyclicData.quad_bound
#print axioms Kaplansky.CyclicData.vector_state
#print axioms Kaplansky.CyclicData.toPENData

-- Norming.lean
#print axioms Kaplansky.pen_localize
#print axioms Kaplansky.pen_ratio_limit
#print axioms Kaplansky.PENData.cyclic_test
#print axioms Kaplansky.PENData.localized_vectors
#print axioms Kaplansky.PENData.localized_add
#print axioms Kaplansky.pen

-- Ensembles.lean
#print axioms Kaplansky.pen_norm
#print axioms Kaplansky.AnalysisData.bound
#print axioms Kaplansky.AnalysisData.compact
#print axioms Kaplansky.AnalysisData.norming
#print axioms Kaplansky.AnalysisData.recover
#print axioms Kaplansky.AnalysisData.recover_algebra
#print axioms Kaplansky.AnalysisData.separates_outer
#print axioms Kaplansky.choquet_outer
#print axioms Kaplansky.separable_case

-- Product.lean
#print axioms Kaplansky.finite_separation
#print axioms Kaplansky.countable_saturation
#print axioms Kaplansky.support_lift
#print axioms Kaplansky.bop_measure

-- ProductExistence.lean
#print axioms Kaplansky.exists_radon_lift
#print axioms Kaplansky.map_eq_of_integral_eq
#print axioms Kaplansky.product_measurable_of_continuous
#print axioms Kaplansky.exists_radon_product

-- Barycenter.lean
#print axioms Kaplansky.TensorSum.continuous
#print axioms Kaplansky.TensorSum.integral_eval
#print axioms Kaplansky.tensorTests_of_dense
#print axioms Kaplansky.tensor_barycenter

-- Purity.lean
#print axioms Kaplansky.TensorEffects.normalize
#print axioms Kaplansky.TensorEffects.factor
#print axioms Kaplansky.TensorEffects.word_eval
#print axioms Kaplansky.TensorEffects.unique
#print axioms Kaplansky.tensor_pure

-- Blocks.lean
#print axioms Kaplansky.state_lipschitz
#print axioms Kaplansky.bop

-- CutDensity.lean
#print axioms Kaplansky.CutDensity.distance
#print axioms Kaplansky.CutDensity.dense

-- Approximation.lean
#print axioms Kaplansky.MatrixMaps.common
#print axioms Kaplansky.MatrixMaps.cpap_of_dense
#print axioms Kaplansky.CutMaps.range_back
#print axioms Kaplansky.cut_cpap

-- Clustering.lean
#print axioms Kaplansky.ftc
#print axioms Kaplansky.ftc_scaled

-- Lifting.lean
#print axioms Kaplansky.NFA.backward
#print axioms Kaplansky.NFA.select
#print axioms Kaplansky.BFL.move
#print axioms Kaplansky.BFL.finiteTests
#print axioms Kaplansky.compactAgreement
#print axioms Kaplansky.bfl

-- Assembly.lean
#print axioms Kaplansky.lift_agreement
#print axioms Kaplansky.fsr
#print axioms Kaplansky.cut_full
#print axioms Kaplansky.unital

-- Main.lean
#print axioms Kaplansky.contains_unit
#print axioms Kaplansky.selfadjoint_main
#print axioms Kaplansky.theoremN
LEAN
