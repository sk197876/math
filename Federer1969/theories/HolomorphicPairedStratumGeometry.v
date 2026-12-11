(** Federer (1969), 4.2.29, p. 435. The translated frontier
    inclusions and Hausdorff bounds of 3.4.12 use the same
    exact paired real coordinates as the currents. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormClosureLaws HermitianRealImaginary StandardHermitian
  StandardHermitianCoordinates HolomorphicCoordinateNorm ComplexNormUP
  ComplexEuclideanCoordinates ComplexEuclideanCoordinateTopology
  HolomorphicGrowthRepresentative ContinuousAtClosureValue
  HausdorffMeasure InnerOwnNormTopology HausdorffIsometricBijection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicPairedStratumGeometry.
Variable R : realType.
Variable n : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation NC := (@holomorphic_coordinate_norm R n).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation CI := (inner_metric_space (hermitian_real_inner_product
  (@standard_hermitian_productP R n))).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation XI := (inner_metric_space hB).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Variable a : CX.
Local Notation u x := (-a + unpair x).
Local Notation v x := (pair (a+x)).
Local Notation lift D := ([set x : X | D (u x)]).

(** Source for [holomorphic_paired_translate_hausdorff]:
    the exact Hausdorff measure transport in the common
    ball in Federer 4.2.29, p. 435. *)
Lemma holomorphic_paired_translate_hausdorff k (D : set CX) :
  @hausdorff_measure R XI k (lift D) = @hausdorff_measure R CI k D.
Proof.
have hCan : cancel pair unpair := @complex_real_coordinatesK R n.
have hInv : cancel unpair pair := @complex_from_real_coordinatesK R n.
have hVU : cancel (fun x : X => u x) (fun y : CX => v y).
  by move=> x; rewrite addrA addrN add0r hInv.
have hUV : cancel (fun y : CX => v y) (fun x : X => u x).
  by move=> y; rewrite hCan addrA addNr add0r.
have hDist (x y : XI) : @mdist R CI (u x) (u y) = @mdist R XI x y.
  rewrite -(@complex_paired_metric_isometry R n x y) !inner_metric_distanceE.
  by rewrite opprD addrACA subrr add0r.
have e : (fun x : X => u x) @` (lift D) = D.
  apply/seteqP; split.
  - by move=> y [x hx <-].
  move=> y hy; exists (v y); last exact: hUV y.
  by change (D (u (v y))); rewrite hUV.
rewrite -{2}e; symmetry.
exact: (@hausdorff_bijective_isometry_invariance R XI CI
  (fun x => u x) (fun y => v y) hVU hUV hDist k (lift D)).
Qed.

(** Source for [holomorphic_paired_translate_closure]: the
    original paired-coordinate point of a real stratum
    closure lies in the corresponding complex closure,
    preserving the frontier inclusion in Federer 4.2.29, p. 435. *)
Lemma holomorphic_paired_translate_closure (D : set CX) :
  @closure XT (lift D) `<=` lift (@closure CT D).
Proof.
have hU : continuous (fun x : XT => (u x : CT)).
  move=> x.
  exact: (continuous_comp (@complex_from_real_coordinate_hom_continuous R n x)
    (@real_norm_metric_translate_continuous R XR NC hNC (-a) (unpair x))).
move=> x hx.
exact: (@continuous_at_closure_closed_value XT CT (fun x => u x) (lift D) x
  (@closure CT D) (hU x) (@closed_closure CT D)
  (fun y hy => @subset_closure CT D (u y) hy) hx).
Qed.
End HolomorphicPairedStratumGeometry.
