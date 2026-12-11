(** Federer (1969), 4.3.1, p. 435, first display: "If f is of class
    infinity and phi in D^n(R^n), then [T restricted f^# phi](psi) =
    (-1)^(n(m-n)) [f#(T restricted psi)](phi) whenever psi in
    D^(m-n)(U)."  Here the left side is the classical contraction of
    4.1.7, p. 355, of T by the smooth form f^# phi in E^n(U) of 4.1.6,
    p. 353, and f# is the smooth image of 4.1.7, p. 359.  This file
    proves the display, and that the current [map_slice_form_contraction]
    of the general definition coincides with the classical contraction
    when f is of class infinity and phi in D^n(R^n).  With m = k + n,
    the classical contraction by an n-form acts on currents of degree
    n + k, so T is first transported from degree k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorHomogeneousProducts
  AlternatingForms ComassWedgeSymmetry LipschitzUP SmoothTestSpaces
  SmoothTestEvaluation SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentEvaluation CurrentContraction CurrentContractionSupport
  CurrentTestFormProduct CurrentDegreeTransport
  CurrentTestNearSupportAgreement SmoothFormPullbackSealed
  CurrentProperSupport CurrentPushforwardUP CurrentPushforwardSealed
  CurrentProperPullbackTests CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra FlatCurrentsUP
  FlatCurrentSmoothContraction CurrentLipschitzCompactImage
  CurrentCompactLipschitzPushforwardSealed
  CurrentCompactLipschitzPushforwardSmooth
  CurrentFlatLipschitzPushforwardSealed
  MapSliceTopAction MapSliceImage MapSliceCurrent MapSliceSmoothAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [map_slice_form_reindex_scale]: identification of equal
    degrees in the interchange (-1)^(n(m-n)) of factors, Federer 1.4.2,
    p. 18, used in 4.3.1, p. 435.  Supporting lemma. *)
Lemma map_slice_form_reindex_scale (R:realType) (V:lmodType R) p q
    (h:p=q) (c:R) (a:A_m V R^o p):
  form_reindex (esym h) (c*:form_reindex h a)=c*:a.
Proof. by case:q / h. Qed.

Section MapSliceSmoothContraction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Hypothesis hf:norm_class_all_orders hNX hNY U f.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation DY:=(@current_test_space R h2 n Full hFull n).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation hEY:=(@current_smooth_space_laws R h2 n Full hFull n).
Local Notation pull:=(@SmoothFormPullback.operator R h2 N n n U Full hU
  hFull f hImage hf).
Local Notation transport:=(@current_degree_transport R h2 N U hU (k+n)
  (n+k) (addnC k n)).
Local Notation classical phi T:=(@current_contraction R h2 N n k U hU
  (pull (smooth_test_inclusion hEY phi)) (transport T)).
Local Notation contract psi T:=
  (@current_contraction R h2 N k n U hU (inc k psi) T).

(** Source for [federer_4_3_1_smooth_display]: "If f is of class
    infinity and phi in D^n(R^n), then [T restricted f^# phi](psi) =
    (-1)^(n(m-n)) [f#(T restricted psi)](phi) whenever psi in
    D^(m-n)(U)", Federer 4.3.1, p. 435.  Direct formalisation with the
    classical contraction by f^# phi on the left (4.1.7, p. 355) and
    the smooth image f# of 4.1.7, p. 359, on the right; m = k + n. *)
Theorem federer_4_3_1_smooth_display (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:DY) (psi:DT k)
    (hProper:@is_current_proper_on_support R h2 N n n U hU Full
      (contract psi T) f hImage):
  @current_value R h2 N U hU k (classical phi T) psi=
  (-1)^+(n*k)*@current_value R h2 n Full hFull n
    (@CurrentPushforward.value R h2 N n n U Full hU hFull (contract psi T)
      f hImage hf hProper) phi.
Proof.
have[K hK]:=hT.
have hCompact:=@flat_supported_current_compact R h2 N (k+n) U hU K T hK.
have hTProper:=@current_compact_map_proper R h2 N n (k+n) U Full hU T f
  hImage (norm_class_continuous (hf 0%N)) hCompact.
have[KY hKY]:=smooth_test_support_bound hEY phi.
have[Q [_ [W [hW [hTW [hWU hQ]]]]]]:=@current_proper_pullback_tests R h2
  N n n (k+n) U Full hU hFull T f hImage hf hTProper KY.
pose alpha:=Q (smooth_test_inclusion hEY phi).
have hAlpha x:W x->@current_test_value R h2 N U hU n alpha x=
    @current_smooth_value R h2 N U hU n (pull (smooth_test_inclusion hEY phi))
      x.
  exact:hQ (smooth_test_inclusion hEY phi) hKY x.
have hPush:@current_value R h2 n Full hFull n
    (@CurrentPushforward.value R h2 N n n U Full hU hFull (contract psi T)
      f hImage hf hProper) phi=
    @current_value R h2 N U hU n (contract psi T) alpha.
  apply:(@CurrentPushforward.laws R h2 N n n U Full hU hFull
    (contract psi T) f hImage hf hProper).
  exists W;split;first exact:hW.
  split.
    move=>x hx;apply:hTW.
    exact:(@current_contraction_support_subset R h2 N k n U hU (inc k psi)
      T x hx).
  split;[exact:hWU|exact:hAlpha].
rewrite hPush !current_contraction_evaluation.
rewrite current_degree_transport_evaluation.
pose c:=(-1:R)^+(n*k).
have hScale:c*@current_value R h2 N U hU (k+n) T
    (@current_test_form_product R h2 N k n U hU (inc k psi) alpha)=
  @current_value R h2 N U hU (k+n) T
    (c*:@current_test_form_product R h2 N k n U hU (inc k psi) alpha).
  by rewrite linearZ.
rewrite hScale.
apply:(@current_test_near_support_values_equal R h2 N (k+n) U hU T _ _ W
  hW hTW)=>x hx.
have hxU:=hWU x hx.
rewrite current_test_degree_transport_values.
rewrite (current_test_form_product_values _ _ hxU).
have hValue:@current_test_value R h2 N U hU (k+n)
    (c*:@current_test_form_product R h2 N k n U hU (inc k psi) alpha) x=
  c*:@current_test_value R h2 N U hU (k+n)
    (@current_test_form_product R h2 N k n U hU (inc k psi) alpha) x.
  change (smooth_test_values_hom (hE (k+n))
      (c*:@current_test_form_product R h2 N k n U hU (inc k psi) alpha) x=
    c*:smooth_test_values_hom (hE (k+n))
      (@current_test_form_product R h2 N k n U hU (inc k psi) alpha) x).
  by rewrite linearZ.
rewrite hValue (current_test_form_product_values _ _ hxU) (hAlpha x hx).
rewrite form_wedge_reindex_swap.
exact:map_slice_form_reindex_scale.
Qed.

(** Source for [federer_4_3_1_smooth_contraction]: for f of class
    infinity and phi in D^n(R^n) the current T restricted f^# phi
    defined by "the above equation" is the contraction of T by the
    smooth form f^# phi, Federer 4.3.1, p. 435.  Direct formalisation:
    [map_slice_form_contraction] equals the classical contraction of
    4.1.7, p. 355, with the 4.1.14 image identified with the smooth
    image by 4.1.14, p. 371. *)
Theorem federer_4_3_1_smooth_contraction (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:DY):
  @map_slice_form_contraction R h2 N n k U hU f hLocal T hT
    (@current_test_value R h2 n Full hFull n phi)=classical phi T.
Proof.
have hValues:forall psi:DT k,
    @current_value R h2 N U hU k (classical phi T) psi=
    @map_slice_functional R h2 N n k U hU f hLocal T hT
      (@current_test_value R h2 n Full hFull n phi) psi.
  move=>psi.
  rewrite federer_4_3_1_test_agreement.
  have[K hK]:=hT.
  pose hFlat:=@flat_current_smooth_contraction_supported R h2 N k n U hU K
    (inc k psi) T hK.
  pose hCompact:=@flat_supported_current_compact R h2 N n U hU K
    (contract psi T) hFlat.
  pose hProper:=@current_compact_map_proper R h2 N n n U Full hU
    (contract psi T) f hImage (norm_class_continuous (hf 0%N)) hCompact.
  rewrite (federer_4_3_1_smooth_display hT phi hProper).
  congr (_*_).
  rewrite /map_slice_image.
  rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 N n n U Full
    hU hFull f hImage hLocal (contract psi T)
    (map_slice_contraction_flat psi hT) K hFlat).
  by rewrite (@current_compact_lipschitz_pushforward_smooth R h2 N n n U Full
    hU hFull f hImage hLocal K (contract psi T) hFlat hf).
have hS:=@xgetPex _ 0 [set S:C k|forall psi:DT k,
  @current_value R h2 N U hU k S psi=
  @map_slice_functional R h2 N n k U hU f hLocal T hT
    (@current_test_value R h2 n Full hFull n phi) psi]
  (ex_intro _ (classical phi T) hValues).
apply:(@current_values_extensional R h2 N k U hU)=>psi.
by rewrite /map_slice_form_contraction hS hValues.
Qed.
End MapSliceSmoothContraction.
