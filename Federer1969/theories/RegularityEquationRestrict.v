(** Federer (1969), 5.2.15, pp. 556–557: the weak equations used in
    the proof hold on every open subset V of the open set W on which
    they are given. A test in D(V, R^(n-m)) is a test in
    D(W, R^(n-m)) by 4.1.1, p. 345; the integrals over V and W of
    the energy and source pairings agree since D theta vanishes
    off V. The ball form uses the pairing (eta, G)_{b,r} of 5.2.1,
    p. 532. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext MeasureUP MeasureSubsetIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP PartialFunctionUP
  PartialFunctionBasic CoveringFamilyUP SymmetricForms CurrentMapDifferential
  EllipticL2 EllipticSystemForms EllipticTestExtension FrozenTestIntegrals
  Federer5214Lemmas DifferenceQuotientBasics.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityEquationRestrict.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).

(** The weak equation of Federer 5.2.15, p. 556, with source S on an
    open set W: B(Dg, D theta) = int_W S . D theta for tests theta. *)
Definition regularity_weak_equation (W : set X) (A : X -> S_m H R^o 2)
    (S : X -> H) (g : X -> Y) :=
  forall theta, is_elliptic_system_test W theta ->
  exists a : R,
    is_elliptic_energy W A (D W g) (D W theta) a /\
    is_measure_subset_integral mu W
      (real_total_integrand (fun x => Q (S x) (D W theta x))) a%:E.

(** Source for [regularity_weak_equation_restrict]: Federer 4.1.1,
    p. 345, and 3.1.1, p. 209, as used in 5.2.15, p. 556: the weak
    equation on W holds on each open subset V of W. *)
Lemma regularity_weak_equation_restrict (V W : set X)
    (A : X -> S_m H R^o 2) (S : X -> H) (g : X -> Y) :
  V `<=` W -> (forall y, V y -> norm_domain_interior NX V y) ->
  (forall y, W y -> norm_domain_interior NX W y) ->
  norm_class GX GY W g 1%N ->
  regularity_weak_equation W A S g -> regularity_weak_equation V A S g.
Proof.
move=> hVW hV hW hg hEq th hT.
have [a [ha hp]] := hEq th (elliptic_test_enlarge hVW hW hT).
have hOff x : ~ V x -> D setT th x = 0.
  exact: (elliptic_test_restricted_gradient hT).2.
have hAgree x : V x -> D V g x = D W g x.
  by move=> hx; exact: current_map_differential_open_subset hg hVW (hV x hx).
have hform x L : elliptic_form_value (A x) L 0 = 0.
  exact: (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
have hQ0 x : Q (S x) 0 = 0 by exact: (bil0r (inner_bilinear hH)).
exists a; split.
  pose G x := elliptic_form_value (A x) (D W g x) (D setT th x).
  apply/(@real_subset_integral_total R T mu _ _ G).
  - move=> x hx; rewrite /G (hAgree x hx).
    by rewrite (elliptic_test_open_gradient hT hV hx).
  - by move=> x hx; rewrite /G hOff.
  have hW1 x : W x -> G x =
      elliptic_form_value (A x) (D W g x) (D W th x).
    by move=> hx; rewrite /G (elliptic_test_open_gradient hT hW hx).
  have hW0 x : ~ W x -> G x = 0.
    by move=> hx; rewrite /G hOff // => hVx; exact: hx (hVW x hVx).
  exact: (@real_subset_integral_total R T mu W _ G _ hW1 hW0).1 ha.
apply/(elliptic_test_total_integral (Phi := fun x v => Q (S x) v) _ hT
  (fun x hx => hx) hV hQ0).
exact: (elliptic_test_total_integral (Phi := fun x v => Q (S x) v) _ hT
  hVW hW hQ0).1 hp.
Qed.

(** Source for [regularity_ball_weak_equation]: Federer 5.2.1,
    p. 532, the pairing (S, D theta)_{b,r} is the integral over
    U(b, r) of S . D theta; this is the form of the equations in
    5.2.14, p. 552. *)
Lemma regularity_ball_weak_equation (A : X -> S_m H R^o 2) (S : X -> H)
    (g : X -> Y) (b : T) (r : R) :
  regularity_weak_equation (U b r) A S g <->
  (forall theta, is_elliptic_system_test (U b r) theta ->
    exists a : R,
      is_elliptic_energy (U b r) A (D (U b r) g) (D (U b r) theta) a /\
      elliptic_ball_l2_pairing Q b r (Ht S) (Ht (D (U b r) theta)) a%:E).
Proof.
split=> hEq th hT; have [a [ha hp]] := hEq th hT; exists a; split=> //.
  exact: (elliptic_ball_pairing_subset_integral S (D (U b r) th) b r _).2.
exact: (elliptic_ball_pairing_subset_integral S (D (U b r) th) b r _).1.
Qed.
End RegularityEquationRestrict.
