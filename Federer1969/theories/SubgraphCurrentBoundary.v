(** Federer (1969), 4.5.9, p. 482: the current
      S = (-1)^n boundary(E^(n+1) restricted G)
    of the statement head, in the space of n dimensional currents in
    R^(n+1) of 4.5.8, p. 481.  E^(n+1) restricted G is the
    characteristic current of 4.1.8, p. 362, of the L^(n+1) measurable
    set G (SubgraphCurrentRegionBorel.v), carried to the domain R^(n+1)
    of 4.5.8 (the two descriptions of the open set R^(n+1) differ only
    in the proof that it is open) and to the degree n.+1 = n + 1
    (4.1.7, p. 356).  Proved: the defining value of S. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  AlternatingForms AlternatingPairing CurrentSpaces CurrentDensityUP
  CurrentTestExteriorDerivative CurrentBoundary CurrentDegreeTransport
  CurrentPointEvaluation EuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP
  MeasureSubsetIntegral SummableRealFunctionUP NormalTopSlab
  NormalTopSlabForm SubgraphCurrentHead SubgraphCurrentRegionBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCurrentBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C h m := (@current_space R h2 (n + 1) setT h m).
Local Notation DT h m := (@current_test_space R h2 (n + 1) setT h m).
Local Notation action h m := (@current_value R h2 (n + 1) setT h m).
Local Notation tv h m := (@current_test_value R h2 (n + 1) setT h m).
Local Notation LebX := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation top := (e_lambda (@coordinate_basis R (n + 1))
  (ord_tuple (n + 1))).

(** Source for [subgraph_current_characteristic_cast]: E^(n+1)
    restricted A (4.1.8, p. 362) as a current on the domain R^(n+1)
    described by a proof h that it is open, Federer 4.5.8, p. 481, as
    used for E^(n+1) restricted G in 4.5.9, p. 482.  Definition. *)
Definition subgraph_current_characteristic_cast h (e : hFull = h)
    (A : set X) (hA : measure_measurable LebX A) : C h (n + 1) :=
  eq_rect hFull (fun h => C h (n + 1))
    (@euclidean_characteristic_current R h2 (n + 1) A hA) h e.

(** Source for [subgraph_current_characteristic_cast_action]: the cast
    keeps the action phi |-> int_A <e_1 ^ ... ^ e_(n+1), phi(x)> dL^(n+1)
    x of 4.1.8, p. 362, as used in Federer 4.5.9, p. 482.  Supporting
    lemma. *)
Lemma subgraph_current_characteristic_cast_action h (e : hFull = h)
    (A : set X) (hA : measure_measurable LebX A) (phi : DT h (n + 1)) :
  is_measure_subset_integral LebX A
    (real_total_integrand (fun x => pairing top (tv h (n + 1) phi x)))
    (action h (n + 1) (subgraph_current_characteristic_cast e hA) phi)%:E.
Proof.
case: h / e phi => phi.
exact: euclidean_characteristic_current_action.
Qed.

(** Source for [subgraph_current_characteristic]: E^(n+1) restricted A
    in the space of currents in R^(n+1) of Federer 4.5.8, p. 481
    (4.1.8, p. 362), as used for G in 4.5.9, p. 482.  Definition. *)
Definition subgraph_current_characteristic (A : set X)
    (hA : measure_measurable LebX A) : C hU (n + 1) :=
  subgraph_current_characteristic_cast (Prop_irrelevance hFull hU) hA.

(** Source for [subgraph_current_characteristic_action]: (E^(n+1)
    restricted A)(phi) = int_A <e_1 ^ ... ^ e_(n+1), phi(x)> dL^(n+1) x,
    Federer 4.1.8, p. 362, as used in 4.5.9, p. 482.  Supporting
    lemma. *)
Lemma subgraph_current_characteristic_action (A : set X)
    (hA : measure_measurable LebX A) (phi : DT hU (n + 1)) :
  is_measure_subset_integral LebX A
    (real_total_integrand (fun x => pairing top (tv hU (n + 1) phi x)))
    (action hU (n + 1) (subgraph_current_characteristic hA) phi)%:E.
Proof. exact: subgraph_current_characteristic_cast_action. Qed.

Variable f : R_n R n -> R.

(** Source for [subgraph_current_region_current]: E^(n+1) restricted G,
    Federer 4.5.9, p. 482 (G is L^(n+1) measurable,
    [subgraph_current_region_measurable]).  Definition. *)
Definition subgraph_current_region_current : C hU (n + 1) :=
  subgraph_current_characteristic (subgraph_current_region_measurable f).1.

(** Source for [subgraph_current_boundary]: "S = (-1)^n boundary
    (E^(n+1) restricted G)", Federer 4.5.9, p. 482 (boundary of 4.1.7,
    p. 356, after the identification of the degrees n + 1 = n.+1).
    Definition. *)
Definition subgraph_current_boundary : C hU n :=
  (-1) ^+ n *: @current_boundary R h2 (n + 1) n setT hU
    (@current_degree_transport R h2 (n + 1) setT hU (n + 1) n.+1 (addn1 n)
      subgraph_current_region_current).

(** Source for [subgraph_current_boundary_value]: S(psi) = (-1)^n
    (E^(n+1) restricted G)(d psi) for psi in D^n(R^(n+1)), Federer 4.5.9,
    p. 482 (4.1.7, p. 356).  Supporting lemma (defining value). *)
Lemma subgraph_current_boundary_value (psi : DT hU n) :
  action hU n subgraph_current_boundary psi = (-1) ^+ n *
    action hU (n + 1) subgraph_current_region_current
      (@current_test_degree_transport R h2 (n + 1) setT hU n.+1 (n + 1)
        (esym (addn1 n))
        (@current_test_exterior_derivative R h2 (n + 1) n setT hU psi)).
Proof.
rewrite /subgraph_current_boundary current_value_scale.
by rewrite current_boundary_evaluation current_degree_transport_evaluation.
Qed.

End SubgraphCurrentBoundary.
