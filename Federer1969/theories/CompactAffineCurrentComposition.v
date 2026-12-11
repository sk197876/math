(** Federer (1969), 4.1.32, p. 393: combine
    the original affine maps used in the cell witnesses.
    This is the preceding compact pushforward composition
    from 4.1.7 and 4.1.11, pp. 359 and 365–366,
    stated for the existing affine-current abbreviation.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import CurrentCartesianMapPullback
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth
  CurrentSpaces CurrentCartesianMapClass CurrentJoinAffineSourcePushforward
  CurrentCompactPushforwardAlgebra CurrentCompactPushforwardImages
  CurrentPushforwardDataIndependence SmoothFormPullbackComposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section CompactAffineCurrentComposition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables v n q:nat.
Local Notation Full:=(fun d=>fun _:R_n R d=>True).
Local Notation hFull:=(fun (d:nat) (x:R_n R d) (_:True)=>
  @norm_full_domain_interior R (R_n R d)
    (inner_norm (@euclidean_inner_productP R d)) x).
Variables (f:R_n R v->R_n R n) (g:R_n R n->R_n R q).
Hypothesis hF:is_affine_map f.
Hypothesis hG:is_affine_map g.
Hypothesis hGF:is_affine_map (fun x=>g (f x)).
Variable m:nat.
Variable T:@current_space R h2 v (Full v) (hFull v) m.
Hypothesis hT:@compact (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R v)))
  (@current_support R h2 v (Full v) (hFull v) m T).
Local Notation S:=(@current_join_affine_current R h2 v n f hF m T hT).
Hypothesis hS:@compact (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n)))
  (@current_support R h2 n (Full n) (hFull n) m S).

(** Source for [current_join_affine_composition]: the
    actual image under g after f is the image
    under their composite, supporting orientation changes
    of the literal cells in 4.1.32, p. 393.
    Both original currents may be arbitrary compact
    currents; all affine and compactness evidence remains
    arbitrary. No mass or representation premise is added. *)
Theorem current_join_affine_composition:
  @current_join_affine_current R h2 v q (fun x=>g (f x)) hGF m T hT=
    @current_join_affine_current R h2 n q g hG m S hS.
Proof.
pose hFS:=@current_cartesian_factor_open_class R v n (Full v) (hFull v) f
  (@euclidean_affine_map_smooth R v n (Full v) (hFull v) f hF).
pose hGS:=@current_cartesian_factor_open_class R n q (Full n) (hFull n) g
  (@euclidean_affine_map_smooth R n q (Full n) (hFull n) g hG).
have hCompose:=@current_compact_map_images_compose R h2 v n q
  (Full v) (Full n) (Full q) (hFull v) (hFull n) (hFull q)
  f g (fun _ _=>Logic.I) (fun _ _=>Logic.I) hFS hGS m T hT hS.
apply:(eq_trans _ hCompose).
unfold current_join_affine_current,current_compact_map_pushforward.
exact:current_pushforward_data_independent.
Qed.
End CompactAffineCurrentComposition.
