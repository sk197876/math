(** MK2, Lemma 7.6. Use the scalar compact test approximants of
    the minimizer as actual vector-valued tests. Their first
    derivatives have exactly the original scalar coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanDistributionMeasureContext
  FiniteCoordinates Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  SmoothCompactSet SmoothTestRepresentation CurrentMapDifferential EllipticTestExtension.
From GT2001 Require Import SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletVectorTestAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVectorTestAssembly.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ex := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation vv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (vv theta)).
Local Notation VS := (@distribution_smooth_space R X Y NX NY GX GY U hU).
Local Notation ve := (@distribution_smooth_value R X Y NX NY GX GY U hU).
Local Notation hV := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation diff i theta := (sv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).

Theorem mk2_7_6_assemble_vector_dirichlet_test (phi : 'I_k -> ST) :
  exists theta : VT,
    (forall x j, vv theta x j = sv (phi j) x) /\
    forall x i j, U x -> grad theta x (ex i) j = diff i (phi j) x.
Proof.
pose f := @giusti_10_61_assemble_vector_test R m k U hU phi.
have hTest := @giusti_10_61_assemble_vector_test_compact R m k U hU phi.
have [hSmooth [K [hK [hKU hOff]]]] := hTest.
have hComp := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hComp.
rewrite image_id in hComp.
pose C := @Build_smooth_compact_set R X NX GX U K hKU hComp.
have [theta hTheta] := @smooth_test_represents_compact_function R X Y NX NY GX GY U VS ve hV C f
  hSmooth hOff.
have e : vv theta=f.
  apply: funext=> x; case: (pselect (U x))=> hx; first exact: hTheta.
  have hKx : ~ K x by move=> hxK; exact: hx (hKU x hxK).
  change (smooth_test_value hV theta x = f x).
  by rewrite (smooth_test_value_outside hV theta hx) /f (hOff x hKx).
exists theta; split.
- by move=> x j; rewrite e /f /giusti_10_61_assemble_vector_test ffunE.
move=> x i j hx; rewrite e.
have hSame := (@elliptic_test_restricted_gradient R m k U f hTest).1 x hx.
rewrite -hSame.
exact: (@giusti_10_61_assembled_gradient_entry R m k U hU phi x i j hx).
Qed.
End DirichletVectorTestAssembly.
