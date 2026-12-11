(** Federer (1969), 4.3.8, p. 444: the action of G#(H^m ^ xi) on a test
    form of U x R^n, in the proof of 4.3.8 (1):
      G#(H^m ^ xi)(omega) = int <[/\_m ap Dg] xi, omega o g> dH^m
                          = int <(/\_m E_x) xi(x), omega(G(x))> dH^m x,
    where g = G|W and E_x(v) = (v, ap Df(x) v).
    The flat image G# of 4.3.7 has the target U x R^n, while 4.1.30
    (current_rectifiable_lipschitz_image_action) is stated for the
    target R^(N+n).  Proof detail supplied: the image into U x R^n is
    the restriction of the image into R^(N+n)
    (current_flat_lipschitz_target_neighbourhood_restriction, 4.1.14,
    p. 371), and the restriction evaluates the zero extension of the
    test form, whose values agree with those of the form
    (current_open_test_extension_values). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations
  EuclideanInnerProduct HausdorffMeasure MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureIntegralUP MeasureIntegralAlmostEquality
  ExteriorGrading
  AlternatingForms AlternatingPairing ExteriorMaps LipschitzUP
  SmoothCompactSet SummableRealFunctionUP CurrentSpaces FlatCurrentsUP
  CurrentOpenRestriction CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzTargetNeighbourhood
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiablePairedIntegrands
  CurrentRectifiableLipschitzImageAction
  EuclideanBlockLinearMaps SliceGraphMaps SliceGraphCurrents
  SliceRectifiableDifferential SliceRectifiableImageIntegrand.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableGraphAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n m:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) m).
Local Notation Full:=(fun _:Z=>True).
Local Notation hFull:=(fun (z:Z) (_:True)=>norm_full_domain_interior NZ z).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X m.
Hypothesis hXi:@is_current_rectifiable_field R h2 N m U K xi.
Variable T:@current_space R h2 N U hU m.
Hypothesis hT:@is_current_rectifiable_source R h2 N m U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation V:=(@slice_graph_domain R N n U).
Local Notation hV:=(@slice_graph_domain_open R N n U hU).
Local Notation G:=(@slice_graph_map R N n F).
Local Notation hGI:=(@slice_graph_image R N n U F).
Local Notation hGL:=(@slice_graph_lipschitz R N n U hU F hF).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N m U hU
  K xi T hXi hT).
Local Notation S:=(@CurrentFlatLipschitzPushforward.value R h2 N (N+n) m
  U V hU hV G hGI hGL T hTF).
Local Notation E x:=(hom_as_linear (slice_rectifiable_graph_hom
  (slice_rectifiable_differential xi F x))).

(** Source for [slice_rectifiable_graph_action]: "[p#[G#(H^m ^ xi)
    restricted q^# phi]](psi) = G#(H^m ^ xi)[q^# phi ^ p^# psi] =
    int_W <[/\_m ap Dg] xi, [q^# phi ^ p^# psi] o g> dH^m", Federer
    4.3.8, p. 444, by 4.1.30, p. 388: the action of G#(H^m ^ xi) in
    U x R^n on any test form omega is the H^m integral of
    <(/\_m E_x) xi(x), omega(G(x))>.  Supporting lemma. *)
Lemma slice_rectifiable_graph_action
    (omega:@current_test_space R h2 (N+n) V hV m):
  is_measure_integral Hm (real_total_integrand (fun x=>
    pairing (exterior_power_map (E x) m (xi x))
      (@current_test_value R h2 (N+n) V hV m omega (G x))))
    (@current_value R h2 (N+n) V hV m S omega)%:E.
Proof.
have hm:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) m.
pose hWV:=fun (z:Z) (_:V z)=>Logic.I.
pose ext:=@current_open_test_extension R h2 (N+n) m V Full hV hFull hWV.
have hRes:=@current_flat_lipschitz_target_neighbourhood_restriction R h2 N
  (N+n) m U V Full hU hV hFull G hGI (fun _ _=>Logic.I) hWV hGL T hTF.
rewrite -hRes current_open_restriction_evaluation.
have hA:=@current_rectifiable_lipschitz_image_action R h2 N (N+n) m U hU K
  xi T hXi hT G hGL (ext omega).
under eq_fun do rewrite -(@current_open_test_extension_values R h2 (N+n) m
  V Full hV hFull hWV).
exact:(measure_integral_almost_equal hm hA
  (@slice_rectifiable_action_integrand_almost R h2 N n m U hU K xi hXi F hF
    (@current_test_value R h2 (N+n) Full hFull m (ext omega)))).
Qed.
End SliceRectifiableGraphAction.
