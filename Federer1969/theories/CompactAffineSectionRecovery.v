(** Federer (1969), 4.1.32, p. 393: recover
    a flat current carried by a containing
    affine plane from its coordinate image.
    This is the original section equality of
    4.1.15, p. 373, followed by the
    preceding compact smooth-image agreement.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth LipschitzUP
  NormClassOneUP NormLocalLipschitzScalarProduct CurrentSpaces CurrentSupportGeometry
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzSection
  CurrentFlatLipschitzPushforwardBasic CurrentJoinAffineSourcePushforward
  FlatCompactAffineImages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactAffineSectionRecovery.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables v n m:nat.
Local Notation Full:=(fun d=>fun _:R_n R d=>True).
Local Notation hFull:=(fun (d:nat) (x:R_n R d) (_:True)=>
  @norm_full_domain_interior R (R_n R d)
    (inner_norm (@euclidean_inner_productP R d)) x).
Variables (f:R_n R v->R_n R n) (g:R_n R n->R_n R v).
Hypotheses (hF:is_affine_map f) (hG:is_affine_map g).
Hypothesis hCancel:cancel f g.
Variable T:@current_space R h2 n (Full n) (hFull n) m.
Hypothesis hFlat:@is_flat_current R h2 n m (Full n) (hFull n) T.
Hypothesis hT:@compact (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n)))
  (@current_support R h2 n (Full n) (hFull n) m T).
Local Notation S:=(@current_join_affine_current R h2 n v g hG m T hT).
Local Notation hS:=(@current_join_affine_current_compact R h2 n v g hG m T hT).

(** Source for [compact_affine_section_support_recovery]:
    a current supported in the section image
    equals the original compact image of its
    coordinate current, supporting the final decomposition
    in 4.1.32, p. 393. There is
    no mass, normality or full-support flat
    index premise. *)
Theorem compact_affine_section_support_recovery:
  @current_support R h2 n (Full n) (hFull n) m T `<=` f @` (Full v)->
  T=@current_join_affine_current R h2 v n f hF m S hS.
Proof.
move=>hImageSupport.
pose hFSmooth:=@euclidean_affine_map_smooth R v n (Full v) (hFull v) f hF.
pose hGSmooth:=@euclidean_affine_map_smooth R n v (Full n) (hFull n) g hG.
pose hFLocal:=@norm_class_one_locally_metric_lipschitz R (R_n R v) (R_n R n)
  (inner_norm (@euclidean_inner_productP R v))
  (inner_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R v))
  (inner_norm_real_norm (@euclidean_inner_productP R n)) (Full v) f
  ((@norm_class_firstP R (R_n R v) (R_n R n)
    (inner_norm (@euclidean_inner_productP R v))
    (inner_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R v))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) (Full v) f).1
      (hFSmooth 1%N)).
pose hGLocal:=@norm_class_one_locally_metric_lipschitz R (R_n R n) (R_n R v)
  (inner_norm (@euclidean_inner_productP R n))
  (inner_norm (@euclidean_inner_productP R v))
  (inner_norm_real_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R v)) (Full n) g
  ((@norm_class_firstP R (R_n R n) (R_n R v)
    (inner_norm (@euclidean_inner_productP R n))
    (inner_norm (@euclidean_inner_productP R v))
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R v)) (Full n) g).1
      (hGSmooth 1%N)).
pose G:=@CurrentFlatLipschitzPushforward.value R h2 n v m (Full n) (Full v)
  (hFull n) (hFull v) g (fun _ _=>I) hGLocal T hFlat.
pose hGFlat:=proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n v m
  (Full n) (Full v) (hFull n) (hFull v) g (fun _ _=>I) hGLocal T hFlat).
have hGEqual:G=S:=@flat_current_compact_affine_image R h2 n v m g hG hGLocal
  T hFlat hT.
have hSFlat:@is_flat_current R h2 v m (Full v) (hFull v) S by rewrite -hGEqual.
have hRecover:=@current_flat_lipschitz_section_supported_fixed R h2 v n m
  (Full v) (Full n) (hFull v) (hFull n) f g (fun _ _=>I) (fun _ _=>I)
  hFLocal hGLocal (fun x (_:True)=>hCancel x) T hFlat hImageSupport.
have hReplace:=@current_flat_lipschitz_pushforward_congruence R h2 v n m
  (Full v) (Full n) (hFull v) (hFull n) f (fun _ _=>I) hFLocal
  G S hGFlat hSFlat hGEqual.
have hFEqual:=@flat_current_compact_affine_image R h2 v n m f hF hFLocal
  S hSFlat hS.
exact:eq_trans hRecover (eq_trans hReplace hFEqual).
Qed.
End CompactAffineSectionRecovery.
