(** Federer (1969), 5.2.3, p. 537: the original energy
    equation is the integral of the printed finite coordinate
    array. The two source fields keep their common domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner HomInnerCoordinates EuclideanStiefelInnerSplitting InnerMetric
  EuclideanLebesgueDimensions CurrentMapDifferential SymmetricForms
  PartialFunctionUP PartialFunctionBasic PartialFunctionPair PartialFunctionSourcePostcomposition
  PartialExtendedArithmetic PartialFunctionPostcomposition
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAddition MeasureIntegralNegation MeasureIntegralNegationLaw MeasureIntegralUniqueness
  RestrictedIntegralIdentity SummableRealFunctionUP SummableRealArithmetic
  EllipticL2 EllipticSystemForms EllipticWeakSystems EllipticCoordinateEnergy
  EllipticPairingGraphs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakCoordinateEquation.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation e := (fun i : I => euclidean_rank_one_hom (ex i.1) (ey i.2)).
Local Notation entry := (fun (L : H) (i : I) => L (ex i.1) i.2).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation nu := (measure_restrict mu S).
Local Notation D := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.
Variable lambda : R.
Variables (Omega : partial_function T H) (chi : partial_function T Y).
Variable f : X -> Y.

(** Source for [elliptic_weak_coordinate_integrand]: the
    complete finite coordinate expression in Federer 5.2.3,
    p. 537, with an index pair for each matrix entry. *)
Definition elliptic_weak_coordinate_integrand (theta : X -> Y) :=
  partial_function_source_postcompose (partial_function_pair Omega chi)
    (fun x h =>
      ((\sum_(i : I) \sum_(j : I)
          entry (D f x) i * entry (D theta x) j * elliptic_form_value (A x) (e i) (e j))
       + lambda * (\sum_(j < k) f x j * theta x j)
       - (\sum_(i < m) \sum_(j < k) h.1 (ex i) j * D theta x (ex i) j)
       - (\sum_(j < k) h.2 j * theta x j))%:E).

(** Source for [elliptic_weak_coordinate_test_equivalence]:
    the equivalence between the two tested equations in
    Federer 5.2.3, p. 537. Four original finite integrals
    witness the terms in the differential equation. *)
Theorem elliptic_weak_coordinate_test_equivalence
    (theta : X -> Y) (b a p q : R) :
  measure_measurable mu S ->
  is_elliptic_energy U A (D f) (D theta) b ->
  elliptic_l2_pairing nu J (partial_function_total f) (partial_function_total theta) a%:E ->
  elliptic_l2_pairing nu Q Omega (partial_function_total (D theta)) p%:E ->
  elliptic_l2_pairing nu J chi (partial_function_total theta) q%:E ->
  (b + lambda * a = p + q <->
   is_measure_integral nu (elliptic_weak_coordinate_integrand theta) 0%E).
Proof.
move=> hS hb ha hp hq.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
pose L (x : T) := elliptic_form_value (A x) (D f x) (D theta x) + lambda*J (f x) (theta x).
pose G := elliptic_inner_product_field Q Omega (partial_function_total (D theta)).
pose H0 := elliptic_inner_product_field J chi (partial_function_total theta).
have hB := (@restricted_integral_zero_extension_iff R T mu hm S _
  b%:E hS).2 hb.
have hD := (@elliptic_total_pairing_integral_iff R T Y J nu f theta a%:E).1 ha.
have hL : is_measure_integral nu (real_total_integrand L) (b+lambda*a)%:E :=
  real_total_integral_add hn hB (real_total_integral_scale hn lambda hD).
have hG := @measure_integral_negation R T nu hn G p%:E hp.
have hH := @measure_integral_negation R T nu hn H0 q%:E hq.
pose S1 := partial_extended_function_add (real_total_integrand L)
  (partial_extended_function_negate G).
pose S2 := partial_extended_function_add S1 (partial_extended_function_negate H0).
have hP : is_measure_integral nu S1 (b+lambda*a-p)%:E.
  exact: (@measure_integral_add R T nu hn _ _ _ _ _ hL hG erefl).
have hQ : is_measure_integral nu S2 (b+lambda*a-p-q)%:E.
  exact: (@measure_integral_add R T nu hn _ _ _ _ _ hP hH erefl).
have hQcoord (u v : H) : Q u v = \sum_(i < m) \sum_(j < k)
    u (ex i) j * v (ex i) j.
  rewrite /euclidean_hom_inner_product (@hom_inner_orthonormal_sum R X Y
    (@euclidean_inner_product R m) J (@euclidean_inner_productP R m)
    (@euclidean_inner_productP R k) m ex (@coordinate_basisP R m)
    m ex (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)).
  reflexivity.
have hCoord (x : T) (u : H) (v : Y) :
    partial_function_graph Omega x u -> partial_function_graph chi x v ->
    partial_function_graph (elliptic_weak_coordinate_integrand theta) x
      (L x - Q u (D theta x) - J v (theta x))%:E.
  move=> hu hv.
  exists (u,v); split; first by split.
  rewrite /L elliptic_coordinate_energy hQcoord.
  reflexivity.
have hEq x z : partial_function_graph S2 x z <->
    partial_function_graph (elliptic_weak_coordinate_integrand theta) x z.
  rewrite /S2 partial_extended_function_add_graph.
  split.
  - move=> [y [v [hy [hv hAdd]]]].
    have [r [u [hr [hu hSub]]]] :=
      (@partial_extended_function_add_graph R T (real_total_integrand L)
        (partial_extended_function_negate G) x y).1 hy.
    have hR : (L x)%:E = r by apply/real_total_integrand_graph.
    subst r.
    case: hu=> u0 [hu0 hNegU].
    case: hv=> v0 [hv0 hNegV].
    have [U0 [hU0 hEvalU]] := (elliptic_right_total_pairing_graph Q Omega (D theta) x u0).1 hu0.
    have [V0 [hV0 hEvalV]] := (elliptic_right_total_pairing_graph J chi theta x v0).1 hv0.
    subst u0 v0 u v.
    have hY : (L x - Q U0 (D theta x))%:E = y by case: hSub.
    subst y.
    have hZ : (L x - Q U0 (D theta x) - J V0 (theta x))%:E = z by case: hAdd.
    by rewrite -hZ; exact: hCoord x U0 V0 hU0 hV0.
  move=> [[u v] [[hu hv] hz]].
  have hY := hCoord x u v hu hv.
  have <- := partial_function_single_valued hY
    (ex_intro _ (u,v) (conj (conj hu hv) hz)).
  exists (L x - Q u (D theta x))%:E, (- J v (theta x))%:E; split.
  - apply/partial_extended_function_add_graph.
    exists (L x)%:E, (- Q u (D theta x))%:E; split.
    + by apply/real_total_integrand_graph.
    + split; last by [].
      exists (Q u (D theta x))%:E; split; last by rewrite EFinN.
      apply/(elliptic_right_total_pairing_graph Q Omega (D theta) x _).
      by exists u.
  split; last by [].
  exists (J v (theta x))%:E; split; last by rewrite EFinN.
  apply/(elliptic_right_total_pairing_graph J chi theta x _); by exists v.
have hI := @measure_integral_graph_equivalent R T nu _ _ _ hEq hQ.
split.
- move=> he.
  have hZ : b+lambda*a-p-q=0 by lra.
  by rewrite hZ in hI.
- move=> hZ.
  have hE := EFin_inj (measure_integral_unique hI hZ).
  lra.
Qed.

(** Source for [is_elliptic_weak_coordinate_equation]: the
    coordinate test formulation of Federer 5.2.3, p. 537,
    retaining the four finite test-integral witnesses. *)
Definition is_elliptic_weak_coordinate_equation :=
  forall theta, is_elliptic_system_test U theta ->
  exists (b a p q : R),
    is_elliptic_energy U A (D f) (D theta) b /\
    elliptic_l2_pairing nu J (partial_function_total f) (partial_function_total theta) a%:E /\
    elliptic_l2_pairing nu Q Omega (partial_function_total (D theta)) p%:E /\
    elliptic_l2_pairing nu J chi (partial_function_total theta) q%:E /\
    is_measure_integral nu (elliptic_weak_coordinate_integrand theta) 0%E.

(** Source for [elliptic_weak_equation_coordinates_iff]:
    the coordinate characterization of the weak system
    in Federer 5.2.3, p. 537. *)
Theorem elliptic_weak_equation_coordinates_iff :
  measure_measurable mu S ->
  (is_elliptic_weak_equation U A lambda Omega chi f <->
    is_elliptic_weak_coordinate_equation).
Proof.
move=> hS; split=> hWeak theta hTheta;
  have [b [a [p [q [hb [ha [hp [hq hEnd]]]]]]]] := hWeak theta hTheta;
  exists b,a,p,q; split=> //; split=> //; split=> //; split=> //.
- exact: (elliptic_weak_coordinate_test_equivalence hS hb ha hp hq).1 hEnd.
- exact: (elliptic_weak_coordinate_test_equivalence hS hb ha hp hq).2 hEnd.
Qed.
End WeakCoordinateEquation.
