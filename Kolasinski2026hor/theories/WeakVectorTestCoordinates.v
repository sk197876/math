(** MK2, Lemma 6.11, p. 18. The scalar weak derivative
    identities can be evaluated on the component tests of the
    original vector test in the distribution equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP NormClassOneUP NormDifferentialLocal
  Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  SmoothCompactSet SmoothTestSpaces SmoothFunctionSupport
  EuclideanDistributionMeasureContext CurrentMapDifferential
  EllipticSystemForms EllipticScalarTestValues EllipticScalarGradient.
From GT2001 Require Import SobolevClassicalDerivative SobolevFirstOrderTest
  SobolevTraceGradientApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakVectorTestCoordinates.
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
Local Notation ex := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation DP v := (@distribution_test_directional_derivative R X R^o NX NS GX GS U hU E ev hE D hD v).
Local Notation diff i theta := (sv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation vv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation hV := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (vv theta)).

Theorem mk2_6_11_weak_vector_test_coordinates (theta : VT) :
  exists phi : 'I_k -> ST,
    (forall x j, U x -> sv (phi j) x = vv theta x j) /\
    forall (i : 'I_m) x j, U x -> diff i (phi j) x = grad theta x (ex i) j.
Proof.
have [K hSupp] := smooth_test_support_bound hV theta.
pose C := smooth_compact_carrier K.
have hCompact := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) (smooth_compact_is_compact K).
change (@compact T ((fun x : X => x) @` C)) in hCompact.
rewrite image_id in hCompact.
have hTest : is_elliptic_system_test U (vv theta).
  split; first by move=> i; exact: smooth_test_value_smooth hV theta i.
  exists C; split=> //; split; first exact: smooth_compact_in_domain K.
  exact: (smooth_function_compact_support_iff hV K (smooth_test_inclusion hV theta)).1 hSupp.
have [phi [hPhi hGrad]] := @elliptic_system_test_scalar_coordinates R m k U hU (vv theta) hTest.
exists phi; split=> // i x j hx.
have [Cj [A [_ [_ hAj]]]] := @gt_7_22_smooth_test_whole_extension R m U hU (phi j).
have hAjx : has_norm_differential NX NS U (sv (phi j)) x (A x).
  apply: (@norm_differential_restrict R X R^o NX NS setT U
    (sv (phi j)) x (A x) (fun _ _ => Logic.I) (@hU x hx)).
  exact: (norm_class_one_differential hAj (a:=x) Logic.I).
have e : sv (DP (ex i) (phi j)) x = A x (ex i).
  exact: (eq_trans (@elliptic_test_directional_gradient R m U hU (phi j) x (ex i) hx)
    (congr1 (fun F : Hom X R^o => F (ex i)) (elliptic_scalar_gradient_correct hAjx))).
rewrite (@gt_7_22_first_test_derivative R m U hU (phi j) i x (A x) hx hAjx) -e.
exact: (@hGrad x j (ex i) hx).
Qed.
End WeakVectorTestCoordinates.
