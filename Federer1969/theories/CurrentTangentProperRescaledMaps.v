(** Federer (1969), 4.3.16, pp. 456–457. The rescaled maps
    are proper, and the differential is proper by its lower
    norm bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  TopDifferentialJetFamily EuclideanDistributionMeasureContext
  EuclideanNormClosedBalls MetricClosedBalls FiniteCoordinates
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  ProperMapUP ProperMapComposition CurrentProperOnContainingSet CurrentDomain
  IsotropyGroupTopology HomeomorphismUP EquivariantPushforward
  CurrentTangentRescalingMap CurrentTangentChartScaling.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentProperRescaledMaps.
Variable R : realType.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation I i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).

(** Source for [current_whole_proper_domain]: the whole-space
    proper map of Federer 4.3.16, p. 456, on the full current
    domains. The full subtype has the original relative topology. *)
Lemma current_whole_proper_domain n p (f : X n -> X p) :
  @is_proper_map (T n) (T p) f ->
  is_proper_map (@current_map_on_containing_set R n p (Full n) (Full p) (Full n)
    (fun _ hx => hx) f (fun _ _ => Logic.I)).
Proof.
move=> hf.
pose CT := current_domain R n (Full n).
pose DT := current_domain R p (Full p).
pose inc (x : CT) : T n := set_val x.
pose lift (y : T p) : DT := exist _ y (mem_set Logic.I).
have hInc : is_proper_map inc := @set_type_val_proper (T n) (Full n) closedT.
have hLift : is_proper_map lift.
  move=> A hA.
  have eA : lift @^-1` A = set_val @` A :> set (T p).
    apply/seteqP; split=> y.
    - by move=> hy; exists (lift y).
    - move=> [z hz <-].
      change (A (lift (set_val z))).
      have -> : lift (set_val z) = z by apply: val_inj.
      exact: hz.
  rewrite eA.
  apply: continuous_compact hA.
  exact: continuous_subspaceT (@set_type_val_continuous (T p) (Full p)).
exact: (@proper_map_composition CT (T p) DT (f \o inc) lift
  (@proper_map_composition CT (T n) (T p) inc f hInc hf) hLift).
Qed.

(** Source for [current_tangent_rescale_map_whole_proper]: the
    affine rescaling in Federer 4.3.16, p. 456, is a homeomorphism
    with inverse y mapped to b+r^-1 y. *)
Lemma current_tangent_rescale_map_whole_proper n (b : X n) r : 0 < r ->
  @is_proper_map (T n) (T n) (fun x => r*:(x-b)).
Proof.
move=> hr.
pose s (x : T n) : T n := r*:(x-b).
pose t (y : T n) : T n := b+r^-1*:y.
have hS := @current_tangent_rescale_map_local R n b r hr.
have hrI : 0 < r^-1 by rewrite invr_gt0.
have hT : @is_locally_metric_lipschitz R (T n) (T n) (Full n) t.
  have eT : t = (fun y : T n => r^-1*:(y-(-(r*:b)))).
    by apply: funext=> y; rewrite /t opprK scalerDr scalerA mulVf ?gt_eqF // scale1r addrC.
  rewrite eT; exact (@current_tangent_rescale_map_local R n (-(r*:b)) r^-1 hrI).
apply: (@homeomorphism_with_inverse_proper (T n) (T n) s t).
constructor.
- exact: (@metric_local_lipschitz_continuous_whole R (T n) (T n) s hS).
- exact: (@metric_local_lipschitz_continuous_whole R (T n) (T n) t hT).
- by move=> x; rewrite /t /s scalerA mulVf ?gt_eqF // scale1r addrC subrK.
- by move=> x; rewrite /s /t [b+_]addrC addrK scalerA mulfV ?gt_eqF // scale1r.
Qed.

(** Source for [current_tangent_rescaled_map_proper]: the actual
    rescaled map of Federer 4.3.16, p. 456, is a composition
    of the proper f with two affine homeomorphisms. *)
Lemma current_tangent_rescaled_map_proper n p (f : X n -> X p) (b : X n) r :
  @is_proper_map (T n) (T p) f -> 0 < r ->
  @is_proper_map (T n) (T p) (@current_tangent_chart_rescale R n p f b r).
Proof.
move=> hF hr.
have hrI : 0 < r^-1 by rewrite invr_gt0.
pose a (x : T n) : T n := b+r^-1*:x.
pose s (y : T p) : T p := r*:(y-f b).
have hA : is_proper_map a.
  have eA : a = (fun x : T n => r^-1*:(x-(-(r*:b)))).
    by apply: funext=> x; rewrite /a opprK scalerDr scalerA mulVf ?gt_eqF // scale1r addrC.
  rewrite eA; exact (@current_tangent_rescale_map_whole_proper n (-(r*:b)) r^-1 hrI).
exact: (@proper_map_composition (T n) (T p) (T p) (f \o a) s
  (@proper_map_composition (T n) (T n) (T p) a f hA hF)
  (@current_tangent_rescale_map_whole_proper p (f b) r hr)).
Qed.

(** Source for [current_tangent_radially_bounded_map_proper]: the
    inverse-image estimate in Federer 4.3.16, p. 457, applied
    to the limiting linear map with its lower bound. *)
Lemma current_tangent_radially_bounded_map_proper n p (f : X n -> X p) a :
  continuous (f : T n -> T p) -> 0 < a ->
  (forall x, a*N n x <= N p (f x)) -> @is_proper_map (T n) (T p) f.
Proof.
move=> hF ha hA K hK.
have hKI : @compact (I p) K.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R p)) hK.
  by rewrite image_id in h.
have [s hS] := @compact_norm_bounded R p K hKI.
pose B := @metric_closed_ball R [the metricType R of T n] (0 : T n) (s/a).
have hCl := (@continuous_closedP (T n) (T p) f).1 hF K (compact_closed (@metric_hausdorff R (T p)) hK).
apply: (@subclosed_compact (T n) (f @^-1` K) B hCl (@euclidean_norm_closed_ball_compact R n 0 (s/a))).
move=> x hx.
change (is_true (mdist (0 : T n) x <= s/a)).
rewrite real_norm_metric_distanceE sub0r inner_normN (ler_pdivlMr _ _ ha) mulrC.
exact: le_trans (hA x) (hS (f x) hx).
Qed.
End CurrentTangentProperRescaledMaps.
