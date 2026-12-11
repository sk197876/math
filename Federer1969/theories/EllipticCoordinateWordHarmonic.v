(** Federer (1969), 5.2.5, p. 539. Each coordinate
    derivative word of a harmonic map is again harmonic. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm HilbertFormCompactness
  NormRegularity NormRegularityOperations NormDifferentialLocal
  NormHigherDifferentialUP ContinuousMultilinearUP ContinuousMultilinearSealed
  MultilinearSuccessorArguments
  CurrentMapDifferential SymmetricForms EllipticSystemForms RealSubsetIntegralAgreement
  ConstantEllipticHarmonic EllipticDirectionalDerivative EllipticJetFields
  EllipticCoordinateWordDerivatives.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HarmonicWords.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation e := (@coordinate_basis R m).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Variable A : S_m H R^o 2.
Local Notation harmonic f := (is_constant_elliptic_harmonic U A f).
Local Notation D f := (@current_map_differential R m k U f).

(** Source for [elliptic_harmonic_domain_agreement]: the
    harmonicity definition of Federer 5.2.5, p. 538,
    uses only values and derivatives on the open domain. *)
Lemma elliptic_harmonic_domain_agreement (f g : X -> Y) :
  (forall x, U x -> f x = g x) -> harmonic f -> harmonic g.
Proof.
move=> hEq [hf hWeak].
split; first by move=> i; exact: (norm_class_domain_agreement hEq (hf i)).
move=> theta hTheta.
apply: (@real_subset_integral_agreement R T mu [set x : T | U x] _ _ _
  _ (hWeak theta hTheta))=> x hx.
have hDf := @current_map_differential_actual R m k U f hf x hx.
have hDg := @norm_differential_domain_agreement R X Y NX NY GX U f g x
  (D f x) hEq hDf.
by rewrite (@current_map_differential_unique R m k U g x _ hDg).
Qed.

Variable f : X -> Y.

(** Source for [elliptic_coordinate_word]: the coordinate
    derivatives in the energy sum of Federer 5.2.5, p. 539. *)
Definition elliptic_coordinate_word i (s : {ffun 'I_i -> 'I_m}) (x : X) :=
  ev i [ffun j => e (s j)] (@elliptic_jet R m k U f i x).

(** Source for [elliptic_coordinate_word_harmonic]: iteration
    of stability under partial differentiation in Federer 5.2.5,
    p. 539. Appending a direction evaluates the actual higher
    derivative of order i+1. *)
Lemma elliptic_coordinate_word_harmonic :
  (forall (g : X -> Y) (v : X), harmonic g ->
    harmonic (@elliptic_directional_derivative R m k U v g)) ->
  harmonic f -> forall i (s : {ffun 'I_i -> 'I_m}), harmonic (elliptic_coordinate_word s).
Proof.
move=> hStable hf i; elim: i=> [|i hi] s.
- apply: (@elliptic_harmonic_domain_agreement f (elliptic_coordinate_word s) _ hf)=> x hx.
  have h := (@elliptic_jet_actual R m k U f 0%N x hf.1 hx).2.
  have hEmpty : [ffun j : 'I_0 => e (s j)] = [ffun j : 'I_0 => (0 : X)].
    apply/ffunP=> j.
    by move: (ltn_ord j); rewrite ltn0.
  by rewrite /elliptic_coordinate_word hEmpty h.
- have [t [j ->]] := multilinear_successor_arguments_surjective s.
  apply: (@elliptic_harmonic_domain_agreement
    (@elliptic_directional_derivative R m k U (e j) (elliptic_coordinate_word t))
    _ _ (hStable _ (e j) (hi t)))=> x hx.
  rewrite elliptic_directional_derivativeE //.
  exact: (@elliptic_coordinate_word_derivative_value R m k Z ev ZN hZ U f i
    (@elliptic_jet R m k U f i) x (@elliptic_jet R m k U f i.+1 x)
    (fun y hy => @elliptic_jet_actual R m k U f i y hf.1 hy)
    (@elliptic_jet_actual R m k U f i.+1 x hf.1 hx) t j).
Qed.
End HarmonicWords.
