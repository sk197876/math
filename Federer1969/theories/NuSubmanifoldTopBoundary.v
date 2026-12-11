(** Federer (1969), 4.2.26, p. 432. In top degree, the
    ordinary boundary of the odd-modulus representative
    cannot meet the complement of the modular boundary support. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness MetricOpenShrinking MetricClosedBalls
  CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentOpenConstantDensity
  OpenEuclideanFundamentalBoundary IntegralCurrentUnionInclusions
  FlatChainsModNuCongruence NuRepresentativeDefinition
  NuDeformationApproximationSupportTube NuSubmanifoldConstancyBall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldTopBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables j nu : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull n).
Local Notation Balanced := (@nu_representative R h2 n Full hFull nu n).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu n).
Local Notation sptBd := (@current_support R h2 n Full hFull j).
Local Notation sptNu := (@nu_support R h2 n Full hFull nu j).
Local Notation bd := (@current_boundary R h2 n j Full hFull).
Local Notation Fundamental :=
  (@euclidean_fundamental_current_open R h2 n Full hFull).
Hypothesis hUnique : forall T S : C,
  Balanced T -> Balanced S -> Cong T S -> T = S.

(** Source for [nu_submanifold_top_boundary_avoidance]: the
    top-dimensional constancy on a ball in the extension on
    p. 432, together with the vanishing boundary of E^n from
    Federer 4.1.7, p. 357. *)
Theorem nu_submanifold_top_boundary_avoidance (T : C) (a : X) :
  (0 < nu)%N -> Balanced T -> ~ sptNu (bd T) a -> ~ sptBd (bd T) a.
Proof.
move=> hNu hRep ha.
have hTI := rectifiable_current_is_integral_flat hRep.1.
have hTF := integral_flat_current_is_flat hTI.
have hBI := nu_global_boundary_integral_flat hTI.
have hK := @nu_deformation_support_compact R h2 n Full hFull nu j (bd T) hBI.
have hW : @open XT (~` sptNu (bd T)) := closed_openC
  (compact_closed (@metric_hausdorff R XT) hK).
have [r [hr hB]] := @metric_open_contains_closed_ball R XT
  (~` sptNu (bd T)) a hW ha.
have hOff x (hx : NX (x - a) <= r) : ~ sptNu (bd T) x.
  apply: hB.
  change (is_true (@mdist R XT a x <= r)).
  by rewrite real_norm_metric_distanceE
    (@real_seminorm_subtract R X NX hNX.1 a x).
have [c hS] := @nu_submanifold_constancy_ball R h2 j nu hUnique
  T hTF a r hNu hRep hr hOff.
have eE : bd Fundamental = 0 :=
  @euclidean_fundamental_current_open_boundary_zero R h2 j Full hFull.
have eBd : bd (T - c *: Fundamental) = bd T.
  by rewrite (linB (hom_linear bd)) (linZ (hom_linear bd))
    eE scaler0 subr0.
have hSupp := @current_boundary_support_subset R h2 n j Full hFull
  (T - c *: Fundamental).
rewrite eBd in hSupp.
move=> hx; apply: (hS a (hSupp a hx)).
change (is_true (NX (a - a) < r / 4)).
by rewrite subrr inner_norm0 divr_gt0 ?ltr0n.
Qed.
End NuSubmanifoldTopBoundary.
