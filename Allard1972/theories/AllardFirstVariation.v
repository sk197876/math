(** Allard (1972), 4.2, printed pp. 434–435; blueprint labels al:4.2 and
    al:4.2:lem, specialised to open subsets of R^n. This module specifies
    compactly supported smooth test fields, the two first-variation
    integrands, integral-value relations, and zero first variation. It proves
    the Euclidean identity from Allard 2.3(5). No value is assigned when an
    integral is undefined, and no total variation or mean curvature object is
    introduced. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  LinearBasis FiniteCoordinates Hom HomInner TensorUP NormDifferentialUP NormClassOneUP NormRegularity
  NormMetric HilbertFormCompactness SummableRealFunctionUP
  HilbertFormCompactness SummableRealFunctionUP
  ExtendedRealOrderTopology PartialFunctionUP MeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence RealMetricBackground.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardHomInnerProduct
  AllardVarifolds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section FirstVariation.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hBn).
Local Notation hNX := (inner_norm_real_norm hBn).
Local Notation RM := (real_norm_metric_space hNX).
Local Notation GB := (grassmann_bundle R n k).

(** Source for [first_variation_support]: Allard 2.5, p. 423, defines compact
    support on a submanifold; on open W this is W intersected with the closure
    of the nonzero locus, as in Federer 4.1.1, p. 344. Definition. *)
Definition first_variation_support (W : set Rn) (g : Rn -> Rn) : set Rn :=
  [set x | W x /\ closure [set y : RM | g y <> (0 : Rn)%R] x].

(** Source for [is_first_variation_test_field]: Allard 2.5, p. 423, and 4.2,
    p. 434: a smooth R^n valued field on an open W with compact support in W.
    The candidate derivative is required to be its actual continuous class-one
    differential on W; no finiteness or integrability condition on a varifold
    is included. Definition. *)
Record is_first_variation_test_field (W : set Rn) (g : Rn -> Rn)
    (Dg : Rn -> Hom Rn Rn) : Prop := {
  (** Source for [first_variation_test_open]: Allard 4.2, pp. 434–435: W is
      open in R^n. *)
  first_variation_test_open : @open RM W;
  (** Source for [first_variation_test_smooth]: Allard 2.5, p. 423: the test
      field is smooth on W. *)
  first_variation_test_smooth : norm_class_all_orders hNX hNX W g;
  (** Source for [first_variation_test_differential]: Allard 2.5, p. 422: Dg
      denotes the differential of g, here specified on the open domain W. *)
  first_variation_test_differential : is_norm_class_one_field NX NX W g Dg;
  (** Source for [first_variation_test_compact]: Allard 2.5, p. 423: the test
      field has compact support in W. *)
  first_variation_test_compact : compact [set x : RM | first_variation_support W g x]
}.

(** Source for [first_variation_integrand]: Allard 4.2(1), p. 434:
    (Dg(x) o S) bullet S, with bullet the inner product on Hom(R^n,R^n) of
    Allard 2.2. Definition. *)
Definition first_variation_integrand (Dg : Rn -> Hom Rn Rn) (z : GB) : R :=
  hom_inner hBn hBn hbn
    (hom_comp (Dg z.1) (set_val z.2 : Hom Rn Rn)) (set_val z.2).

(** Source for [simplified_first_variation_integrand]: Allard 4.2, pp.
    434–435; blueprint al:4.2:lem: on an open Euclidean domain the integrand
    simplifies to Dg(x) bullet S. Definition. *)
Definition simplified_first_variation_integrand (Dg : Rn -> Hom Rn Rn) (z : GB) : R :=
  hom_inner hBn hBn hbn (Dg z.1) (set_val z.2).

(** Source for [has_first_variation_value]: Allard 4.2(1), p. 434; blueprint
    al:4.2: the first variation on a test field is the value of its integral
    against V. The relation permits infinite or undefined integrals and adds
    no varifold, measurability, finiteness or summability hypothesis.
    Definition. *)
Definition has_first_variation_value (V : set GB -> \bar R)
    (Dg : Rn -> Hom Rn Rn) (a : \bar R) : Prop :=
  is_measure_integral V (real_total_integrand (first_variation_integrand Dg)) a.

(** Source for [has_simplified_first_variation_value]: Allard 4.2, pp.
    434–435; blueprint al:4.2:lem: the same integral-value relation using
    Dg(x) bullet S, without an added finiteness hypothesis. Definition. *)
Definition has_simplified_first_variation_value (V : set GB -> \bar R)
    (Dg : Rn -> Hom Rn Rn) (a : \bar R) : Prop :=
  is_measure_integral V (real_total_integrand (simplified_first_variation_integrand Dg)) a.

(** Source for [allard_4_2_lem]: Allard 4.2, pp. 434–435; blueprint
    al:4.2:lem: for every linear map A and orthogonal projector S,
    (A o S) bullet S = A bullet S. The proof uses Allard 2.3(5) and S o S = S.
    Direct formalisation. *)
Theorem allard_4_2_lem (A : Hom Rn Rn) (S : projection_grassmann R n k) :
  hom_inner hBn hBn hbn (hom_comp A (set_val S : Hom Rn Rn)) (set_val S) =
    hom_inner hBn hBn hbn A (set_val S).
Proof.
pose P := (set_val S : Hom Rn Rn).
have hP : is_orthogonal_projector hBn hbn k P := projection_grassmannP S.
have hIdem : hom_comp (hom_comp A P) P = hom_comp A P.
  apply: hom_ext=> x; by rewrite !hom_compE (orthogonal_projector_idempotent hP).
have hAS := (allard_2_3_5 hP (hom_comp A P)).2.
have hA := (allard_2_3_5 hP A).2.
by rewrite hIdem in hAS; rewrite hAS hA.
Qed.

(** Source for [first_variation_integrand_simplified]: Allard 4.2, pp.
    434–435; blueprint al:4.2:lem: the Euclidean simplification evaluated at
    (x,S) in G_k(R^n). Direct consequence of [allard_4_2_lem]. *)
Theorem first_variation_integrand_simplified (Dg : Rn -> Hom Rn Rn) (z : GB) :
  first_variation_integrand Dg z = simplified_first_variation_integrand Dg z.
Proof. exact: (allard_4_2_lem (Dg z.1) z.2). Qed.

(** Source for [first_variation_value_simplified_iff]: Allard 4.2, pp.
    434–435; blueprint al:4.2:lem: the original and simplified integrals have
    the same value relation for every candidate extended-real value. Graph
    equivalence preserves undefined and infinite cases. Direct formalisation. *)
Theorem first_variation_value_simplified_iff (V : set GB -> \bar R)
    (Dg : Rn -> Hom Rn Rn) (a : \bar R) :
  has_first_variation_value V Dg a <-> has_simplified_first_variation_value V Dg a.
Proof.
have hGraph z y : partial_function_graph
    (real_total_integrand (first_variation_integrand Dg)) z y <->
    partial_function_graph
      (real_total_integrand (simplified_first_variation_integrand Dg)) z y.
  by rewrite !real_total_integrand_graph first_variation_integrand_simplified.
split=> h.
- exact: (measure_integral_graph_equivalent hGraph h).
- by apply: (measure_integral_graph_equivalent _ h)=> x y; split=> hh; apply/hGraph.
Qed.

(** Source for [is_stationary_first_variation]: Allard 4.2, p. 435; blueprint
    al:4.2: V is stationary when its first variation vanishes on every
    compactly supported smooth vector field on R^n. Requiring the integral
    relation at zero does not assign a value to an undefined integral.
    Definition. *)
Definition is_stationary_first_variation (V : set GB -> \bar R) : Prop :=
  forall g Dg, is_first_variation_test_field setT g Dg ->
    has_first_variation_value V Dg 0.

(** Source for [is_stationary_simplified_first_variation]: Allard 4.2, p. 435,
    with the Euclidean formula of al:4.2:lem: stationarity expressed using
    Dg(x) bullet S and the same zero integral-value requirement. Definition. *)
Definition is_stationary_simplified_first_variation (V : set GB -> \bar R) : Prop :=
  forall g Dg, is_first_variation_test_field setT g Dg ->
    has_simplified_first_variation_value V Dg 0.

(** Source for [stationary_first_variation_simplified_iff]: Allard 4.2, pp.
    434–435; blueprint al:4.2:lem: the two Euclidean formulations of
    stationarity are equivalent, without any added finiteness hypothesis.
    Direct formalisation. *)
Theorem stationary_first_variation_simplified_iff (V : set GB -> \bar R) :
  is_stationary_first_variation V <-> is_stationary_simplified_first_variation V.
Proof.
split=> h g Dg hField.
- exact: ((first_variation_value_simplified_iff V Dg 0).1 (h g Dg hField)).
- exact: ((first_variation_value_simplified_iff V Dg 0).2 (h g Dg hField)).
Qed.

End FirstVariation.
