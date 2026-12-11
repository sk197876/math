(** Federer (1969), 5.2.3, p. 537: the coordinate equations
    in divergence form. The negative transpose of the test
    derivative gives the interpretation for continuous coefficients
    and square-summable source fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanRankOneInner EuclideanHomInnerCharts InnerMetric EuclideanLebesgueDimensions
  CurrentMapDifferential SymmetricForms PartialFunctionUP PartialFunctionBasic PartialFunctionPair
  PartialFunctionSourcePostcomposition MeasureUP MeasureRestriction MeasureIntegralUP
  EllipticL2 EllipticSystemForms EllipticWeakSystems
  EllipticWeakCoordinateEquation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DivergenceForm.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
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

(** Source for [elliptic_coordinate_flux]: the two quantities under
    the derivative in the last display of Federer 5.2.3, p. 537.
    The coordinate of the source is subtracted from the coefficient
    contraction, so the equation is minus the divergence of the flux. *)
Definition elliptic_coordinate_flux (x : X) (u : H) (j : I) : R :=
  (\sum_(i : I) entry (D f x) i * elliptic_form_value (A x) (e i) (e j)) - entry u j.

(** Source for [elliptic_weak_divergence_integrand]: the last display of
    Federer 5.2.3, p. 537, tested using the negative transpose convention
    of 4.1.1, p. 346. Both source fields retain their actual domains. *)
Definition elliptic_weak_divergence_integrand (theta : X -> Y) :=
  partial_function_source_postcompose (partial_function_pair Omega chi)
    (fun x h =>
      (\sum_(j : I) elliptic_coordinate_flux x h.1 j * entry (D theta x) j
       + \sum_(l < k) (lambda * f x l - h.2 l) * theta x l)%:E).

(** Source for [elliptic_weak_divergence_integrandE]: comparing the two
    displays of Federer 5.2.3, p. 537, after passing the derivatives from
    coefficients to tests. The equality uses a finite sum over both
    pairs of matrix indices. *)
Lemma elliptic_weak_divergence_integrandE (theta : X -> Y) :
  elliptic_weak_divergence_integrand theta =
    @elliptic_weak_coordinate_integrand R m k U A lambda Omega chi f theta.
Proof.
rewrite /elliptic_weak_divergence_integrand /elliptic_weak_coordinate_integrand.
apply: (congr1 (partial_function_source_postcompose (partial_function_pair Omega chi))).
apply: funext=> x; apply: funext=> -[u v].
pose a (i j : I) := entry (D f x) i * elliptic_form_value (A x) (e i) (e j).
pose b (j : I) := entry (D theta x) j.
have hFlux : (\sum_(j : I) elliptic_coordinate_flux x u j * b j) =
    (\sum_(i : I) \sum_(j : I) a i j * b j) - (\sum_(j : I) entry u j * b j).
  transitivity (\sum_(j : I) ((\sum_(i : I) a i j * b j) - entry u j * b j)).
  - apply: eq_bigr=> j _.
    change (((\sum_(i : I) a i j) - entry u j) * b j =
      (\sum_(i : I) a i j * b j) - entry u j * b j).
    by rewrite mulrBl mulr_suml.
  by rewrite sumrB [\sum_(j : I) \sum_(i : I) a i j * b j]exchange_big.
have hB : (\sum_(i : I) \sum_(j : I) a i j * b j) =
    \sum_(i : I) \sum_(j : I)
      entry (D f x) i * entry (D theta x) j * elliptic_form_value (A x) (e i) (e j).
  apply: eq_bigr=> i _; apply: eq_bigr=> j _.
  have hSwap (r s t : R) : r*s*t = r*t*s by ring.
  exact: hSwap.
have hOmega : (\sum_(i : I) entry u i * b i) =
    \sum_(i < m) \sum_(j < k) u (ex i) j * D theta x (ex i) j.
  symmetry; rewrite pair_bigA.
  by apply: eq_bigr=> -[i j] _.
have hZeroOrder : (\sum_(l < k) (lambda * f x l - v l) * theta x l) =
    lambda * (\sum_(l < k) f x l * theta x l) - (\sum_(l < k) v l * theta x l).
  rewrite mulr_sumr -sumrB; apply: eq_bigr=> l _.
  rewrite mulrBl mulrA; reflexivity.
apply: (congr1 (@EFin R)).
rewrite hFlux hB hOmega hZeroOrder.
have hArrange (r s t w : R) : r-s+(t-w) = r+t-s-w by ring.
exact: hArrange.
Qed.

(** Source for [elliptic_weak_divergence_form_iff]: the tested
    divergence expression zero is equivalent to the weak equation
    on p. 536 of Federer 5.2.3. The finite witnesses come from the
    original pairings and are part of the coordinate test specification. *)
Theorem elliptic_weak_divergence_form_iff :
  measure_measurable mu S ->
  (is_elliptic_weak_equation U A lambda Omega chi f <->
   forall theta, is_elliptic_system_test U theta ->
   exists b a p q : R,
     is_elliptic_energy U A (D f) (D theta) b /\
     elliptic_l2_pairing nu (@euclidean_inner_product R k)
       (partial_function_total f) (partial_function_total theta) a%:E /\
     elliptic_l2_pairing nu (@euclidean_hom_inner_product R m k)
       Omega (partial_function_total (D theta)) p%:E /\
     elliptic_l2_pairing nu (@euclidean_inner_product R k)
       chi (partial_function_total theta) q%:E /\
     is_measure_integral nu (elliptic_weak_divergence_integrand theta) 0%E).
Proof.
move=> hS.
apply: (iff_trans (@elliptic_weak_equation_coordinates_iff R m k U A lambda Omega chi f hS)).
split=> hTest theta hTheta;
  have [b [a [p [q [hb [ha [hp [hq hEq]]]]]]]] := hTest theta hTheta;
  exists b,a,p,q; split=> //; split=> //; split=> //; split=> //.
- by rewrite elliptic_weak_divergence_integrandE.
- by rewrite elliptic_weak_divergence_integrandE in hEq.
Qed.
End DivergenceForm.
