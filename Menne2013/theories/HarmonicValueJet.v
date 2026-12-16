(** Menne (2013), proof of Theorem 3.4, p. 724. Identify
    the order-zero Hilbert jet in the centred harmonic estimate
    with the actual value in the L1 lower-order term. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions FiniteCoordinates
  InnerNorm InnerMetric InnerOwnNormTopology HomeomorphismUP HilbertFormCompactness
  RealMetricBackground NormMetric NormRegularity NormClassZeroTopology
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  NormHigherDifferentialUP EllipticJetBallNorm EllipticJetFields
  SobolevHilbertDifferential SobolevHilbertContinuity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HarmonicValueJet.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation ex := (@coordinate_basis R m).
Variables (U : set X) (f : X -> Y).
Hypothesis hF : norm_class_all_orders GX GY U f.
Local Notation J q := (@elliptic_jet R m k U f q).
Local Notation L q := (@elliptic_jet_ball_length R m k U f q).

Lemma menne_3_4_harmonic_zero_jet_length x : U x -> L 0%N x = NY (f x).
Proof.
move=> hx.
have hValue := (@elliptic_jet_actual R m k U f 0%N x hF hx).2.
have hArgs (w : {ffun 'I_0 -> 'I_m}) : [ffun j => ex (w j)] = [ffun _ : 'I_0 => (0:X)].
  by apply/ffunP=> j; move: (ltn_ord j); rewrite ltn0.
have hVoid (j : 'I_0) : False by move: (ltn_ord j); rewrite ltn0.
pose a := [ffun j : 'I_0 => False_rect 'I_m (hVoid j)].
have hUnique (w : {ffun 'I_0 -> 'I_m}) : w=a.
  by apply/ffunP=> j; case: (hVoid j).
rewrite /elliptic_jet_ball_length /sobolev_hilbert_differential_length /= fact0 invr1 mul1r.
rewrite (bigD1 a) //= hArgs hValue [X in _+X]big1 ?addr0.
- by rewrite sqrtr_sqr ger0_norm ?inner_norm_nonnegative.
- by move=> i; rewrite (hUnique i) eqxx.
Qed.

Lemma menne_3_4_harmonic_zero_jet_continuous (x : T) : U x ->
  {for x, continuous (fun y : T => (L 0%N y : RT))}.
Proof.
move=> hx.
have h0 := @elliptic_jet_operator_class_zero R m k U f hF 0%N.
pose G := continuous_multilinear_norm_is_norm GY (hZ 0%N).
have hAt := @norm_class_zero_continuous_at R X (Z 0%N) NX (ZN 0%N) GX G U (J 0%N) x h0 hx.
have hId : continuous (fun y : T => (y : real_norm_metric_space GX)).
  exact: homeomorphism_continuous (inner_own_norm_homeomorphism hX).
have hComp := continuous_comp (hId x) hAt.
exact: (continuous_comp hComp
  (@sobolev_hilbert_differential_length_continuous R X Y (Z 0%N) NX GX (@euclidean_inner_product R k)
    hY m 0%N ex (ev 0%N) (ZN 0%N) (hZ 0%N) (J 0%N x))).
Qed.
End HarmonicValueJet.
