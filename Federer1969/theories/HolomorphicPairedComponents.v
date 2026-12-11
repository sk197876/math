(** Federer (1969), 4.2.29, p. 435. Connected components
    and their finiteness are retained by translation and the
    actual paired coordinates of 3.4.12. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets cardinality reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness
  NormClosureLaws ComplexNormUP HolomorphicCoordinateNorm
  StandardHermitianCoordinates ComplexEuclideanCoordinates
  ComplexEuclideanCoordinateTopology
  ContinuousSectionComponents LocalComponentInverseTransport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [homeomorphism_finite_components_preimage]:
    the finite component family in Federer 4.2.29, p. 435
    is preserved by the genuine changes of coordinates. *)
Lemma homeomorphism_finite_components_preimage (X Y : topologicalType)
    (u : X -> Y) (v : Y -> X) (A : set Y) :
  continuous u -> continuous v -> cancel u v -> cancel v u ->
  finite_set (connected_component A @` A) ->
  finite_set (connected_component (u @^-1` A) @` (u @^-1` A)).
Proof.
move=> hu hv huv hvu hFinite.
have e : v @^-1` (u @^-1` A) = A.
  apply/seteqP; split=> x.
  - by change (A (u (v x)) -> A x); rewrite hvu.
  by change (A x -> A (u (v x))); rewrite hvu.
have h := @local_component_inverse_transport Y X v u (u @^-1` A) setT
  hv hu hvu huv.
rewrite e setIT in h.
have et : u @^-1` setT = setT by [].
by rewrite et setIT in h; exact: h hFinite.
Qed.

Section HolomorphicPairedComponents.
Variable R : realType.
Variable n : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation NX := (@holomorphic_coordinate_norm R n).
Local Notation hNX := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R (n+n)))).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).

(** Source for [holomorphic_paired_component]: a regular
    component in Federer 4.2.29, p. 435 is the same subset
    under the original coordinate map and its inverse. *)
Lemma holomorphic_paired_component (S : set CX) a :
  S a -> @connected_component XT (unpair @^-1` S) (pair a) =
    unpair @^-1` @connected_component CT S a.
Proof.
move=> ha.
have hCan : cancel pair unpair := @complex_real_coordinatesK R n.
have hInv : cancel unpair pair := @complex_from_real_coordinatesK R n.
have hPre (A : set CX) : pair @` A = unpair @^-1` A.
  apply/seteqP; split.
  - move=> y [x hx <-]; by change (A (unpair (pair x))); rewrite hCan.
  move=> y hy; by exists (unpair y); [exact hy | exact: hInv y].
have h := (@continuous_section_component_image XT CT unpair S pair
  (@complex_from_real_coordinate_hom_continuous R n)
  (fun x _ => @complex_real_coordinate_hom_continuous R n x)
  (fun x _ => hCan x) a ha).1.
by rewrite !hPre in h.
Qed.

(** Source for [holomorphic_paired_translated_finite_components]:
    finiteness of the original stratum's components from
    3.4.12 on the ball used in Federer 4.2.29, p. 435. *)
Lemma holomorphic_paired_translated_finite_components (S : set CX) (a : CX) :
  finite_set (@connected_component CT S @` S) ->
  let D : set X := [set x | S (-a + unpair x)] in
  finite_set (@connected_component XT D @` D).
Proof.
move=> hC D.
pose A : set CX := [set z | S (-a+z)].
have hA : finite_set (@connected_component CT A @` A).
  have hUV : cancel (fun z : CT => -a + z) (fun z : CT => a + z).
    by move=> z; rewrite addrA addrN add0r.
  have hVU : cancel (fun z : CT => a + z) (fun z : CT => -a + z).
    by move=> z; rewrite addrA addNr add0r.
  exact: (@homeomorphism_finite_components_preimage CT CT (fun z => -a + z)
    (fun z => a + z) S (@real_norm_metric_translate_continuous R XR NX hNX (-a))
    (@real_norm_metric_translate_continuous R XR NX hNX a)
    hUV hVU hC).
exact: (@homeomorphism_finite_components_preimage XT CT unpair pair A
  (@complex_from_real_coordinate_hom_continuous R n)
  (@complex_real_coordinate_hom_continuous R n)
  (@complex_from_real_coordinatesK R n) (@complex_real_coordinatesK R n) hA).
Qed.
End HolomorphicPairedComponents.
