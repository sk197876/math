(** Federer (1969), 4.3.16, pp. 456–457. A quantitative lower
    distance bound for the centred chart makes its actual image
    proper on every current support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates FiniteNormEquivalence
  EuclideanDistributionMeasureContext TopDifferentialJetFamily
  CurrentSpaces CurrentProperSupport CurrentProperSupportRestriction
  CurrentWholeSupportClosed SmoothCompactSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_tangent_coercive_proper]: the global lower
    estimate that bounds the chart's inverse images on p. 457
    also yields the properness required in 4.1.14, p. 371. *)
Lemma current_tangent_centred_coercive_proper (R : realType)
    (h2 : (1 + 1 : R) != 0) n p m (f : R_n R n -> R_n R p)
    (b : R_n R n) (a : R) :
  let NX := inner_norm (@euclidean_inner_productP R n) in
  let NY := inner_norm (@euclidean_inner_productP R p) in
  let hNX := inner_norm_real_norm (@euclidean_inner_productP R n) in
  let hNY := inner_norm_real_norm (@euclidean_inner_productP R p) in
  let UX := @setT (R_n R n) in
  let UY := @setT (R_n R p) in
  let hX := fun (x : R_n R n) (_ : True) =>
    @norm_full_domain_interior R (R_n R n) NX x in
  continuous (f : real_norm_metric_space hNX -> real_norm_metric_space hNY) ->
  0 < a -> (forall x, a * NX (x-b) <= NY (f x)) ->
  forall T : @current_space R h2 n UX hX m,
    @is_current_proper_on_support R h2 n p m UX hX UY T f
      (fun _ _ => Logic.I).
Proof.
move=> NX NY hNX hNY UX UY hX hCont ha hLow T.
pose XT := real_norm_metric_space hNX.
pose YT := real_norm_metric_space hNY.
pose IT := inner_metric_space (@euclidean_inner_productP R p).
pose spt := @current_support R h2 n UX hX m T.
apply: (@current_proper_support_compact_loci R h2 n p UX hX UY f
  (fun _ _ => Logic.I) m T).2=> K.
pose A := smooth_compact_carrier K.
have hAK : @compact IT A.
  have hC := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R p))
    (smooth_compact_is_compact K).
  by rewrite image_id in hC.
have [c hB] := @compact_norm_bounded R p A hAK.
pose V := [set x : XT | NX (x - b) <= c / a].
have hV := @finite_norm_closed_ball_compact R (R_n R n) n
  (@coordinate_basis R n) (@coordinate_basisP R n) NX hNX b (c / a).
have hA : @closed YT A :=
  compact_closed (@metric_hausdorff R YT) (smooth_compact_is_compact K).
have hPre : @closed XT (f @^-1` A) := (@continuous_closedP XT YT f).1
  hCont A hA.
have hSupport : @closed XT spt := @current_whole_support_closed R h2 n m hX T.
change (@compact XT (spt `&` (f @^-1` A))).
apply: (@subclosed_compact XT _ V (closedI hSupport hPre) hV).
move=> x [_ hx].
rewrite /V /= (ler_pdivlMr _ _ ha) mulrC.
exact: le_trans (hLow x) (hB (f x) hx).
Qed.

(** Source for [current_tangent_coercive_proper]: the global
    lower norm bound makes the whole chart proper for the
    pushforward in the proof of Federer 4.3.17(1), p. 457. *)
Lemma current_tangent_coercive_proper (R : realType)
    (h2 : (1 + 1 : R) != 0) n p m (f : R_n R n -> R_n R p) (a : R) :
  let NX := inner_norm (@euclidean_inner_productP R n) in
  let NY := inner_norm (@euclidean_inner_productP R p) in
  let hNX := inner_norm_real_norm (@euclidean_inner_productP R n) in
  let hNY := inner_norm_real_norm (@euclidean_inner_productP R p) in
  let UX := @setT (R_n R n) in
  let UY := @setT (R_n R p) in
  let hX := fun (x : R_n R n) (_ : True) =>
    @norm_full_domain_interior R (R_n R n) NX x in
  continuous (f : real_norm_metric_space hNX -> real_norm_metric_space hNY) ->
  0 < a -> (forall x, a * NX x <= NY (f x)) ->
  forall T : @current_space R h2 n UX hX m,
    @is_current_proper_on_support R h2 n p m UX hX UY T f
      (fun _ _ => Logic.I).
Proof.
move=> NX NY hNX hNY UX UY hX hCont ha hLow.
apply: (@current_tangent_centred_coercive_proper R h2 n p m f 0 a hCont ha).
by move=> x; rewrite subr0; exact: hLow.
Qed.
