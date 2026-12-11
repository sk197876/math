(** Federer (1969), 4.2.29, p. 434. The original holomorphic
    chain uses the real current in paired Euclidean
    coordinates, the complex ideal depth of the transported
    support, and the original positivity of 1.6.6. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates
  RealNormUP NormMetric InnerNorm NormDifferentialUP NormBoundedLinearTopology
  HolomorphicCoordinateNorm ComplexNormUP ComplexEuclideanCoordinates
  ComplexEuclideanCoordinateTopology HolomorphicSetLocalDepth
  ExteriorGrading ExteriorMaps ComplexOrientation
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  IntegralCurrentClassesUP NormalisedCurrentSealed MeasureAlmostUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChain.
Variable R : realType.
Variable n : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R
  (n+n))).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).

(** Source for [holomorphic_chain_real_domain]: identify
    the ambient open set of Federer 4.2.29, p. 434 with
    its actual real coordinates as in 3.4.12. *)
Definition holomorphic_chain_real_domain (U : set CX) : set X :=
  [set x | U (unpair x)].
Local Notation realU := holomorphic_chain_real_domain.

(** Source for [holomorphic_chain_real_domain_open]: the
    ambient open domain in Federer 4.2.29, p. 434
    transfers by the continuous inverse coordinate map. *)
Lemma holomorphic_chain_real_domain_open (U : set CX) :
  @open CT U -> @open XT (realU U).
Proof.
move=> hU.
exact: ((@continuousP XT CT (fun x => unpair x)).1
  (@complex_from_real_coordinate_hom_continuous R n) U hU).
Qed.

(** Source for [holomorphic_chain_real_domain_interior]:
    the original Euclidean current domain for
    Federer 4.2.29, p. 434 uses the norm interior
    of the paired open set. *)
Lemma holomorphic_chain_real_domain_interior (U : set CX) :
  @open CT U -> forall x, realU U x -> norm_domain_interior NX (realU U) x.
Proof.
move=> hU x hx.
apply: (@norm_domain_interior_neighbourhood R X NX hNX _ x).2.
exact: open_nbhs_nbhs (conj (holomorphic_chain_real_domain_open hU) hx).
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Variable W : set CX.
Hypothesis hW : forall x, realU W x -> norm_domain_interior NX (realU W) x.
Local Notation Cur d := (@current_space R h2 (n+n) (realU W) hW d).
Local Notation support d := (@current_support R h2 (n+n) (realU W) hW d).
Local Notation UT := (current_domain R (n+n) (realU W)).

(** Source for [holomorphic_chain_complex_support]: Federer
    4.2.29, p. 434 uses the actual support in the complex
    ambient set, carried back from its paired coordinates. *)
Definition holomorphic_chain_complex_support d (T : Cur d) : set CX :=
  [set x | support d T (pair x)].

(** Source for [holomorphic_chain_boundary_free]: the
    boundary of the original current has no support in
    U, as in Federer 4.2.29, p. 434. In degree zero
    the condition is void by 4.1.1. *)
Definition holomorphic_chain_boundary_free (U : set CX) d : Cur d -> Prop :=
  match d as k return Cur k -> Prop with
  | 0%N => fun _ => True
  | j.+1 => fun T => forall x, realU U x ->
      ~ support j (@current_boundary R h2 (n+n) j (realU W) hW T) x
  end.

(** Source for [is_holomorphic_chain]: the complex
    m-dimensional holomorphic chains of W in U, Federer
    4.2.29, p. 434, use genuine locally rectifiable
    currents of real degree 2m. *)
Definition is_holomorphic_chain (U : set CX) m (T : Cur (m+m)) : Prop :=
  @open CT U /\ U `<=` W /\
  @is_locally_rectifiable_current R h2 (n+n) (realU W) hW (m+m) T /\
  holomorphic_chain_boundary_free U T /\
  forall a, U a -> holomorphic_chain_complex_support T a ->
    (@holomorphic_set_local_depth R n (holomorphic_chain_complex_support T) a
      <= m)%N.

(** Source for [is_holomorphic_chain_positive]: positivity
    in U for Federer 4.2.29, p. 434 is the actual complex
    positivity of the original unit orientation for
    almost every point of the variation in U. *)
Definition is_holomorphic_chain_positive (U : set CX) m (T : Cur (m+m)) :
  Prop :=
  exists hT : @is_integration_representable_current
      R h2 (n+n) (m+m) (realU W) hW T,
    let mu := @NormalisedCurrent.measure R h2 (n+n) (m+m) (realU W) hW T hT in
    let eta := @NormalisedCurrent.auxiliary_density
      R h2 (n+n) (m+m) (realU W) hW T hT in
    measure_almost_everywhere mu
      [set x : UT | realU U (set_val x) ->
        @positive_complex_vector R CX (m+m)
          (@exterior_power_map R X XR (hom_as_linear unpair) (m+m) (eta x))].
End HolomorphicChain.
