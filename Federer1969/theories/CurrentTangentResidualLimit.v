(** Federer (1969), 4.3.17(1), p. 458. The local flat limit
    persists after adding back an ordinary error whose upper
    density at the original base point is zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal lra topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  IntegralCurrentClassesUP IntegralCurrentLocalClasses MetricDensities
  CurrentTangentLocalFlat CurrentTangentRescaling CurrentTangentZeroDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentResidualLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation Gamma T hT := (@CurrentOpenAmbientVariation.value R h2 n m
  Full hFull T hT).
Local Notation Exc T hT := [set x : XT |
  (0 < @upper_metric_density R XT m (Gamma T hT) x)%E].
Local Notation Rescale b r hr T :=
  (@current_tangent_rescale R h2 n m b r hr T).
Local Notation Limit := (@is_current_local_flat_limit_at_infinity R h2 n m).

(** Source for [current_tangent_add_vanishing_error]: the
    additive local flat comparison of Federer 4.3.17(1), p. 458. *)
Lemma current_tangent_add_vanishing_error (T Q A : C) (b : X) :
  Limit (fun r hr => Rescale b r hr (T - Q)) 0 ->
  Limit (fun r hr => Rescale b r hr Q) A ->
  Limit (fun r hr => Rescale b r hr T) A.
Proof.
move=> hZ hL W hW hC delta hd.
have hSum := @current_local_flat_limit_add R h2 n m
  (fun r hr => Rescale b r hr Q) (fun r hr => Rescale b r hr (T - Q))
  A 0 hL hZ.
rewrite addr0 in hSum.
have [L [hR hE]] := hSum W hW hC delta hd.
exists L; split=> // r hr hRL.
have h := hE r hr hRL.
by rewrite current_tangent_rescale_sub
  (addrC (Rescale b r hr Q) (Rescale b r hr T - Rescale b r hr Q)) subrK in h.
Qed.

(** Source for [current_tangent_add_zero_density_error]: the last
    step of the local flat argument in Federer 4.3.17(1), p. 458,
    using the actual zero-density conclusion of 4.3.17(2). *)
Lemma current_tangent_add_zero_density_error (T Q A : C) (b : X)
    (hD : Rep (T - Q)) :
  Rect (T - Q) -> ~ Exc (T - Q) hD b ->
  Limit (fun r hr => Rescale b r hr Q) A ->
  Limit (fun r hr => Rescale b r hr T) A.
Proof.
move=> hDR h0.
have hLocal := @global_rectifiable_current_is_local R h2 n m Full hFull
  (T - Q) hDR.
apply: current_tangent_add_vanishing_error.
exact: (@federer_4_3_17_2 R h2 n m b (T - Q) hD hLocal h0).
Qed.

End CurrentTangentResidualLimit.
