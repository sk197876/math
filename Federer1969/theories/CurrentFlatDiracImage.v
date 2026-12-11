(** Federer (1969), 4.1.32, p. 392: the
    degree-zero projective simplex assertion is the
    original point-image identity. Compare the given
    locally Lipschitz map with the constant map at
    the support point by 4.1.15, p. 373,
    then use the preceding smooth Dirac law.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations NormLocalLipschitzScalarProduct
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP CurrentSpaces CurrentSupportGeometry CurrentDirac DiracCurrentBounds
  NormalCurrentsUP FlatCurrentsUP CurrentNormalOriginalFlat CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra CurrentCompactElementaryPushforwards
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzSupportAgreement
  CurrentFlatSmoothPushforward CurrentPushforwardDataIndependence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_flat_dirac_image]: the actual
    flat image of delta_x is delta_f(x), the
    m=0 case in Federer 4.1.32, p. 392.
    Both ambient dimensions are independent; f needs
    only its original local Lipschitz hypothesis. *)
Theorem current_flat_dirac_image (R:realType) (h2:(1+1:R)!=0) n nu
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (f:R_n R n->R_n R nu)
    (hLocal:@is_locally_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U f)
    (x:R_n R n) (hx:U x)
    (hFlat:@is_flat_current R h2 n 0%N U hU (@dirac_current R h2 n U hU x)):
  @CurrentFlatLipschitzPushforward.value R h2 n nu 0%N U (fun _=>True) hU
    (fun (y:R_n R nu) (_:True)=>@norm_full_domain_interior R (R_n R nu)
      (inner_norm (@euclidean_inner_productP R nu)) y)
    f (fun y hy=>I) hLocal (@dirac_current R h2 n U hU x) hFlat=
  @dirac_current R h2 nu (fun _=>True)
    (fun (y:R_n R nu) (_:True)=>@norm_full_domain_interior R (R_n R nu)
      (inner_norm (@euclidean_inner_productP R nu)) y) (f x).
Proof.
pose X:=R_n R n;pose Y:=R_n R nu.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose NY:=inner_norm (@euclidean_inner_productP R nu).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R nu).
pose Full:set Y:=fun _=>True.
pose hFull:=fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y.
pose hImage:=fun (y:X) (_:U y)=>I.
pose c:=fun _:X=>f x.
pose hSmooth:=fun k=>@norm_class_constant R X Y NX NY hNX hNY U (f x) k hU.
pose hConstantLocal:=@norm_class_one_locally_metric_lipschitz R X Y NX NY hNX hNY
  U c ((@norm_class_firstP R X Y NX NY hNX hNY U c).1 (hSmooth 1%N)).
pose D:=@dirac_current R h2 n U hU x.
have hAgree:forall y,@current_support R h2 n U hU 0%N D y->f y=c y.
  move=>y hy;have hyx:=@dirac_current_support_subset R h2 n U hU x hx y hy.
  by rewrite hyx.
rewrite (@current_flat_lipschitz_support_agreement R h2 n nu 0%N U Full hU hFull
  f c hImage hImage hLocal hConstantLocal D hFlat hAgree).
pose hCompact:=(@dirac_current_normal R h2 n U hU x hx).2.
pose hProper:=@current_compact_map_proper R h2 n nu 0%N U Full hU D c
  hImage (norm_class_continuous (hSmooth 0%N)) hCompact.
rewrite (@current_flat_lipschitz_pushforward_smooth R h2 n nu 0%N U Full hU hFull
  c hImage hConstantLocal D hFlat hSmooth hProper).
have hDirac:=@current_compact_map_dirac_image R h2 n nu U Full hU hFull
  c hImage hSmooth x hx hCompact.
apply:(eq_trans _ hDirac).
exact:current_pushforward_data_independent.
Qed.
